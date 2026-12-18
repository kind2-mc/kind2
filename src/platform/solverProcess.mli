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

(** An SMT solver that takes SMT-LIB commands and answers them.

    Natively it is a process, with pipes to its standard input, output and
    error, and the functions below are those of [Unix] on them.

    In WebAssembly, where there are no processes, it is a library in the
    same program: cvc5 or Z3, if the page provides it. It behaves as a
    process would: it answers on
    [lexbuf] what the binary prints, it exits on [(exit)] or [kill], and
    [waitpid] reaps it. *)

type t

(** Whether a solver with this executable runs in the program of Kind 2
    rather than as a process: never natively; in WebAssembly, cvc5 and Z3
    when the page provides them. A solver that does needs no executable
    on the path. *)
val in_process : string -> bool

(** What a solver for which [in_process] holds prints for [--version] *)
val in_process_version : string -> string

(** Start a solver with a command line, whose first element is the
    executable. Raises [Unix.Unix_error] as [Unix.create_process]. *)
val create : string array -> t

(** The PID of the process; an identifier of the instance in WebAssembly *)
val pid : t -> int

(** Send a command, followed by a newline *)
val send : t -> string -> unit

(** What the solver prints on its standard output *)
val lexbuf : t -> Lexing.lexbuf

(** Called once the response to a command has been read from [lexbuf] *)
val answered : t -> string -> unit

(** How much the solver has written to its standard error *)
val stderr_size : t -> int

(** Read from its standard error, as [Unix.read] *)
val read_stderr : t -> bytes -> int -> int -> int

(** As [Unix.waitpid] on the process *)
val waitpid : Unix.wait_flag list -> t -> int * Unix.process_status

(** As [Unix.kill] on the process *)
val kill : t -> int -> unit

(** Close the pipes to the process *)
val close : t -> unit

(** The wall clock timeout of Kind 2 is in this many seconds from now; 0
    for none. Natively, SIGALRM or the supervisor stops Kind 2 then, and
    its solver processes with it. A solver in the program of Kind 2 cannot
    be interrupted, and is given the time left in each check instead. *)
val set_timeout : float -> unit
