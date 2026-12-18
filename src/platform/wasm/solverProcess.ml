(* This file is part of the Kind 2 model checker.

   Copyright (c) 2026 by the Board of Trustees of the University of Iowa

   Licensed under the Apache License, Version 2.0 (the "License"); you
   may not use this file except in compliance with the License.  You
   may obtain a copy of the License at

   http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing
   permissions and limitations under the License.

*)


(* In WebAssembly a solver is a library in the same program, which
   behaves as the process would. The page that runs Kind 2 provides each
   solver it has as a global object, [kind2Cvc5] for cvc5 and [kind2Z3]
   for Z3:

     { create(options) -> id,      options: one per line, as on the command line
       eval(id, text, ms) -> answer,
       delete(id),
       version() -> what the binary prints for its version }

   [eval] runs commands, and returns what the binary would print for them.
   A check-sat in them may take [ms] milliseconds, 0 for no limit, and
   answers "unknown (TIMEOUT)" when it runs out; other commands that may
   take long, such as get-qe of cvc5, stop then too.

   Commands are run when their answer is first read from [lexbuf], all
   those sent since the last ones. *)

open Js_of_ocaml

(* The global object of each solver, by the name of its executable *)
let bridges = [ ("cvc5", "kind2Cvc5") ; ("z3", "kind2Z3") ]

(* The object of the solver with this executable, if the page has it *)
let bridge bin =
  match List.assoc_opt (Filename.basename bin) bridges with
  | None -> None
  | Some name ->
    let b = Js.Unsafe.get Js.Unsafe.global name in
    if Js.Optdef.test b && Js.Opt.test b then Some b else None

let call bridge name args = Js.Unsafe.meth_call bridge name args

let in_process bin = bridge bin <> None

let in_process_version bin =
  match bridge bin with
  | Some b -> Js.to_string (call b "version" [||] : Js.js_string Js.t)
  | None -> raise Not_found

(* As a process: running, exited but not waited for, and reaped *)
type state = Running | Exited of Unix.process_status | Reaped

type t = {
  bridge : Js.Unsafe.any ;      (* The solver *)
  id : int ;                    (* The instance, for the solver *)
  pid : int ;                   (* The instance, for Kind 2 *)
  pending : Buffer.t ;          (* Commands not run yet *)
  mutable answer : string ;     (* What the solver printed for them *)
  mutable read : int ;          (* How much of it was read *)
  mutable state : state ;
  mutable lexbuf : Lexing.lexbuf ;
}

(* The wall clock timeout of Kind 2, as a time of day; 0 for none.

   A call to a solver holds the only thread until it returns: each is given
   the time left, and answers unknown when it runs out. Kind 2 then finds
   its timeout passed. *)
let deadline = ref 0.

let set_timeout seconds =
  deadline := if seconds > 0. then Unix.gettimeofday () +. seconds else 0.

(* Milliseconds left, at least 1; 0 for no limit *)
let time_left () =
  if !deadline = 0. then 0
  else max 1 (int_of_float ((!deadline -. Unix.gettimeofday ()) *. 1000.))

let eval p text ms : string =
  Js.to_string
    (call p.bridge "eval"
       [| Js.Unsafe.inject p.id ; Js.Unsafe.inject (Js.string text) ;
          Js.Unsafe.inject ms |] : Js.js_string Js.t)

(* The instance ends, as the process would exit *)
let terminate p status =
  if p.state = Running then (
    p.state <- Exited status ;
    ignore (call p.bridge "delete" [| Js.Unsafe.inject p.id |]))

(* The time a command of an engine takes at first, in milliseconds.

   Natively the engines run in parallel. Here they take turns, and a command
   holds the only thread until the solver returns: a hard check or
   quantifier elimination of one engine would starve the others, one of
   which may have the answer at once. So one that takes longer is stopped,
   the other engines run, and it runs again for twice as long: at most twice
   the time it takes alone. *)
let first_slice = 1000

(* The commands that may run for long, and whether one ran out of time [ms]
   after it took [elapsed]: a check answers "unknown (TIMEOUT)". A
   quantifier elimination, get-qe of cvc5 or apply of Z3, gives no sign of
   it: cvc5 returns the formula as it is, quantifiers and all. It ran out if
   it took its time, and then runs again, which only costs time if it was
   done: it does not change the state of the solver. *)
let sliced_command text =
  if String.starts_with ~prefix:"(check-sat" text then
    Some (fun answer _ _ -> String.starts_with ~prefix:"unknown (TIMEOUT)" answer)
  else if String.starts_with ~prefix:"(get-qe" text
       || String.starts_with ~prefix:"(apply" text then
    Some (fun _ elapsed ms -> elapsed >= 0.9 *. float_of_int ms /. 1000.)
  else None

(* Run the commands sent *)
let run p =
  let text = Buffer.contents p.pending in
  Buffer.clear p.pending ;
  let sliced = if Fibers.in_fiber () then sliced_command text else None in
  let rec attempt slice =
    let left = time_left () in
    let limit =
      if sliced <> None && (left = 0 || slice < left) then slice else left
    in
    let start = Unix.gettimeofday () in
    let answer = eval p text limit in
    let elapsed = Unix.gettimeofday () -. start in
    match sliced with
    | Some timed_out when limit = slice && timed_out answer elapsed limit ->
      Fibers.yield () ;
      (* The instance may have been killed meanwhile *)
      if p.state = Running then attempt (2 * slice) else ""
    | _ -> answer
  in
  let answer = attempt first_slice in
  p.answer <-
    (* "unknown (TIMEOUT)" is two answers to Kind 2: "unknown", as the
       binary prints without a time limit *)
    (if String.starts_with ~prefix:"unknown (" answer then "unknown\n"
     (* The binary ends what it prints with a newline. Without one, the
        lexer would read the end of the answer as the end of the output,
        and then for good: as from a solver that has exited *)
     else if answer <> "" && not (String.ends_with ~suffix:"\n" answer)
     then answer ^ "\n"
     else answer) ;
  p.read <- 0

(* For [Lexing.from_function]. 0 is the end of the output, as from the
   pipe of a process that has exited. *)
let refill p bytes n =
  if p.state <> Running then 0
  else (
    if p.read >= String.length p.answer && Buffer.length p.pending > 0 then
      run p ;
    let k = min n (String.length p.answer - p.read) in
    Bytes.blit_string p.answer p.read bytes 0 k ;
    p.read <- p.read + k ;
    k)

(* Instances of different solvers may have the same identifier *)
let next_pid = ref 1

let create cmd =
  match bridge cmd.(0) with
  | None -> raise (Unix.Unix_error (Unix.ENOENT, "create_process", cmd.(0)))
  | Some bridge ->
  let options =
    Array.to_list cmd |> List.tl |> String.concat "\n" |> Js.string
  in
  let id : Js.number Js.t = call bridge "create" [| Js.Unsafe.inject options |] in
  let pid = !next_pid in
  incr next_pid ;
  let p =
    { bridge ; id = int_of_float (Js.float_of_number id) ; pid ;
      pending = Buffer.create 256 ; answer = "" ; read = 0 ;
      state = Running ; lexbuf = Lexing.from_string "" }
  in
  p.lexbuf <- Lexing.from_function (refill p) ;
  p

let pid p = p.pid

let lexbuf p = p.lexbuf

let send p command =
  if p.state <> Running then raise (Sys_error "Broken pipe")
  else if String.trim command = "(exit)" then terminate p (Unix.WEXITED 0)
  else (
    Buffer.add_string p.pending command ;
    Buffer.add_char p.pending '\n')

(* A command sent without reading its answer is run, and what is left
   unread is dropped, so that it is not taken for the answer to the next
   command: both what [refill] has not handed out yet and what the lexer
   has taken but not read. Then the other engines run after a check, as they would run in
   parallel, if this one has run for a while (Fibers.share). *)
let answered p command =
  if p.state = Running then (
    if Buffer.length p.pending > 0 then run p ;
    p.read <- String.length p.answer ;
    Lexing.flush_input p.lexbuf ;
    if Fibers.in_fiber () && String.starts_with ~prefix:"(check-sat" command
    then Fibers.share ())

(* Errors are in the answers *)
let stderr_size _ = 0

let read_stderr _ _ _ _ = 0

let waitpid flags p =
  match p.state with
  | Exited status -> p.state <- Reaped ; (p.pid, status)
  | Running when List.mem Unix.WNOHANG flags -> (0, Unix.WEXITED 0)
  (* An instance that runs exits only when told to *)
  | Running | Reaped -> raise (Unix.Unix_error (Unix.ECHILD, "waitpid", ""))

let kill p signal =
  if p.state = Running then terminate p (Unix.WSIGNALED signal)
  else raise (Unix.Unix_error (Unix.ESRCH, "kill", ""))

let close p = terminate p (Unix.WEXITED 0)
