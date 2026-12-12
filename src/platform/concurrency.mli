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

(** What runs the engines of Kind 2 side by side.

    Natively, the domains and threads of OCaml: these modules are
    [Stdlib.Domain], [Thread] of the threads library, and
    [Stdlib.Condition]. WebAssembly has a single thread, and they are
    fibers there that take turns.

    The library of Kind 2 is compiled with this module opened, so that
    [Domain], [Thread] and [Condition] are these. Each has what Kind 2
    uses of the original, with the same meaning. *)

module Domain : sig
  type 'a t
  type id = private int
  val spawn : (unit -> 'a) -> 'a t
  val join : 'a t -> 'a
  val self : unit -> id
  val get_id : 'a t -> id
  val cpu_relax : unit -> unit

  module DLS : sig
    type 'a key
    val new_key : ?split_from_parent:('a -> 'a) -> (unit -> 'a) -> 'a key
    val get : 'a key -> 'a
    val set : 'a key -> 'a -> unit
  end
end

module Thread : sig
  type t
  val create : ('a -> 'b) -> 'a -> t
  val join : t -> unit
  val delay : float -> unit
  val sigmask : Unix.sigprocmask_command -> int list -> int list
end

module Condition : sig
  type t
  val create : unit -> t
  val signal : t -> unit
  val broadcast : t -> unit
  val wait : t -> Mutex.t -> unit
end
