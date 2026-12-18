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


(* A solver is a process, with pipes to its standard input, output and
   error *)

type t = {
  pid : int ;
  stdin : Unix.file_descr ;
  stdout : Unix.file_descr ;
  stderr : Unix.file_descr ;
  lexbuf : Lexing.lexbuf ;     (* On its standard output *)
}

let in_process _ = false

let in_process_version _ = raise Not_found

let create cmd =

  (* Create pipes for input, output and error output *)
  (* [pipe_for_child] closes these on exec, so that the only process
     to get them is the solver they belong to. [Unix.create_process]
     passes the three ends it is given to the child all the same, by
     duplicating them onto its standard descriptors; what this stops
     is every later solver inheriting the pipes of every earlier
     one. A solver holding the write end of a pipe of a solver that
     has died keeps Kind 2 from ever reading the end of its output. *)
  let stdin_in, stdin_out = PipeForChild.pipe_for_child () in
  let stdout_in, stdout_out = PipeForChild.pipe_for_child () in
  let stderr_in, stderr_out = PipeForChild.pipe_for_child () in

  (* Create solver process. The name of the executable is the first
     argument. *)
  let pid =
    Unix.create_process cmd.(0) cmd stdin_in stdout_out stderr_out
  in

  (* Close our end of the pipe which has been duplicated by the
     process *)
  Unix.close stdin_in;
  Unix.close stdout_out;
  Unix.close stderr_out;

  (* Create a lexing buffer on solver's stdout *)
  let lexbuf = Lexing.from_channel (Unix.in_channel_of_descr stdout_in) in

  { pid ; stdin = stdin_out ; stdout = stdout_in ; stderr = stderr_in ;
    lexbuf }

let pid p = p.pid

let lexbuf p = p.lexbuf

let send p command =

  (* Get an output channel to write to solver's stdin *)
  let stdin_ch = Unix.out_channel_of_descr p.stdin in

  (* Get a pretty-printing formatter writing to solver's stdin *)
  let stdin_formatter = Format.formatter_of_out_channel stdin_ch in

  (* Send command to solver *)
  Format.pp_print_string stdin_formatter command;

  (* Print newline and flush formatter *)
  Format.pp_print_newline stdin_formatter ()

let answered _ _ = ()

let stderr_size p = Unix.((fstat p.stderr).st_size)

let read_stderr p = Unix.read p.stderr

let waitpid flags p = Unix.waitpid flags p.pid

let kill p = Unix.kill p.pid

let close p =
  Unix.close p.stdin ;
  Unix.close p.stdout ;
  Unix.close p.stderr

(* The solvers end with Kind 2 *)
let set_timeout _ = ()
