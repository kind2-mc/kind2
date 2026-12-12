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


(* In WebAssembly a solver is cvc5 as a library in the same program,
   which behaves as the process would. The page that runs Kind 2 sets
   [globalThis.kind2Cvc5]:

     { create(options) -> id,      options: one per line, as on the command line
       eval(id, text, ms) -> answer,
       delete(id),
       version() -> what cvc5 --version prints }

   [eval] runs commands, and returns what the binary would print for them.
   A check-sat in them may take [ms] milliseconds, 0 for no limit, and
   answers "unknown (TIMEOUT)" when it runs out.

   Commands are run when their answer is first read from [lexbuf], all
   those sent since the last ones. *)

open Js_of_ocaml

let bridge () = Js.Unsafe.get Js.Unsafe.global "kind2Cvc5"

let call name args = Js.Unsafe.meth_call (bridge ()) name args

let in_process bin = Filename.basename bin = "cvc5"

let in_process_version _ =
  Js.to_string (call "version" [||] : Js.js_string Js.t)

(* As a process: running, exited but not waited for, and reaped *)
type state = Running | Exited of Unix.process_status | Reaped

type t = {
  id : int ;
  pending : Buffer.t ;          (* Commands not run yet *)
  mutable answer : string ;     (* What cvc5 printed for them *)
  mutable read : int ;          (* How much of it was read *)
  mutable state : state ;
  mutable lexbuf : Lexing.lexbuf ;
}

(* The wall clock timeout of Kind 2, as a time of day; 0 for none.

   A call to cvc5 holds the only thread until it returns: each is given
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
    (call "eval"
       [| Js.Unsafe.inject p.id ; Js.Unsafe.inject (Js.string text) ;
          Js.Unsafe.inject ms |] : Js.js_string Js.t)

(* The instance ends, as the process would exit *)
let terminate p status =
  if p.state = Running then (
    p.state <- Exited status ;
    ignore (call "delete" [| Js.Unsafe.inject p.id |]))

(* The time a check of an engine takes at first, in milliseconds.

   Natively the engines run in parallel. Here they take turns, and a check
   holds the only thread until cvc5 returns: a hard check of one engine
   would starve the others, one of which may have the answer at once. So a
   check that takes longer is stopped, the other engines run, and it runs
   again for twice as long: at most twice the time it takes alone. *)
let first_slice = 1000

let timed_out answer = String.starts_with ~prefix:"unknown (TIMEOUT)" answer

(* Run the commands sent *)
let run p =
  let text = Buffer.contents p.pending in
  Buffer.clear p.pending ;
  let sliced =
    Fibers.in_fiber () && String.starts_with ~prefix:"(check-sat" text
  in
  let rec attempt slice =
    let left = time_left () in
    let limit = if sliced && (left = 0 || slice < left) then slice else left in
    let answer = eval p text limit in
    if sliced && limit = slice && timed_out answer then (
      Fibers.yield () ;
      (* The instance may have been killed meanwhile *)
      if p.state = Running then attempt (2 * slice) else "")
    else answer
  in
  let answer = attempt first_slice in
  p.answer <-
    (* "unknown (TIMEOUT)" is two answers to Kind 2: "unknown", as the
       binary prints without a time limit *)
    (if String.starts_with ~prefix:"unknown (" answer then "unknown\n"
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

let create cmd =
  if not (in_process cmd.(0)) then
    raise (Unix.Unix_error (Unix.ENOENT, "create_process", cmd.(0))) ;
  let options =
    Array.to_list cmd |> List.tl |> String.concat "\n" |> Js.string
  in
  let id : Js.number Js.t = call "create" [| Js.Unsafe.inject options |] in
  let p =
    { id = int_of_float (Js.float_of_number id) ;
      pending = Buffer.create 256 ; answer = "" ; read = 0 ;
      state = Running ; lexbuf = Lexing.from_string "" }
  in
  p.lexbuf <- Lexing.from_function (refill p) ;
  p

let pid p = p.id

let lexbuf p = p.lexbuf

let send p command =
  if p.state <> Running then raise (Sys_error "Broken pipe")
  else if String.trim command = "(exit)" then terminate p (Unix.WEXITED 0)
  else (
    Buffer.add_string p.pending command ;
    Buffer.add_char p.pending '\n')

(* A command sent without reading its answer is run, and what is left
   unread is dropped, so that it is not taken for the answer to the next
   command. Then the other engines run after each check, as they would
   run in parallel. *)
let answered p command =
  if p.state = Running then (
    if Buffer.length p.pending > 0 then run p ;
    p.read <- String.length p.answer ;
    if Fibers.in_fiber () && String.starts_with ~prefix:"(check-sat" command
    then Fibers.yield ())

(* Errors are in the answers *)
let stderr_size _ = 0

let read_stderr _ _ _ _ = 0

let waitpid flags p =
  match p.state with
  | Exited status -> p.state <- Reaped ; (p.id, status)
  | Running when List.mem Unix.WNOHANG flags -> (0, Unix.WEXITED 0)
  (* An instance that runs exits only when told to *)
  | Running | Reaped -> raise (Unix.Unix_error (Unix.ECHILD, "waitpid", ""))

let kill p signal =
  if p.state = Running then terminate p (Unix.WSIGNALED signal)
  else raise (Unix.Unix_error (Unix.ESRCH, "kill", ""))

let close p = terminate p (Unix.WEXITED 0)
