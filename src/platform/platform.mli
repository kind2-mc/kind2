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

(** What the platform Kind 2 runs on offers. *)

(** Whether there are interval timers and SIGALRM, which end the analysis
    at the wall clock timeout. Not on Windows, nor in WebAssembly: the
    supervisor checks the clock as it polls instead. *)
val timers : bool

(** Whether Kind 2 can start processes: not in WebAssembly, where calling
    the functions of [Unix] that do fails in a way that cannot be caught. *)
val processes : bool

(** Whether signal handlers can be installed: not in WebAssembly. On
    Windows, only for the signals of the C runtime. *)
val signals : bool

(** Called by an engine where it polls for messages. Natively the engines
    run in parallel, and this does nothing. In WebAssembly they take
    turns, and the others run here if this one has run for a while. *)
val let_engines_run : unit -> unit
