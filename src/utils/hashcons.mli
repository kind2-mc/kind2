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

(** Hash-consing: one shared, physically unique value per structure

    A hash-consing table hands out a single representative for every
    structurally distinct value it is given, so that equality of
    representatives is a comparison of their tags, and their hash is
    read from a field.

    Tables hold their values weakly, in a weak set of the standard
    library ([Weak.Make]). A value that nothing else refers to is
    reclaimed, and gets a new tag if it is built again later. So that
    tags, and the sets and maps ordered by them, do not depend on when
    the garbage collector runs, the values a domain adds are also held
    strongly until the domain reaches a point of its own execution
    where it lets go of them and runs a full major collection: a value
    is reclaimed only if it is unused at such a point, which is the
    same on every run, for the domains a domain spawns (the engines).
    Except on Windows, where full major collections are too slow for
    this: values are only held weakly there, and tags depend on when
    the collector runs. Nor in WebAssembly, where the weak tables keep
    every value until the run ends anyway.

    A table is not protected against concurrent use and must stay
    within one domain. Tags are drawn from a counter that is private to
    each domain, so a tag identifies a value only within the tables of
    the domain that built it: a value received from another domain has
    to be imported into the tables of the receiver before use.

    The interface (the record, [HashedType], [Make]) follows the one
    of J.-C. Filliâtre's hash-consing library, extended with a property
    field.
*)

(** A hash-consed value

    - [hkey] is the hash of [node], non-negative, not reduced modulo a
      table size, so it can be reused as a hash in other tables;
    - [tag] is unique among the values built by one domain;
    - [node] is the value that was hash-consed;
    - [prop] is a property attached to the value when it was first
      built. It takes no part in equality or hashing. *)
type ('a, 'b) hash_consed = private { 
  hkey : int;
  tag : int;
  node : 'a;
  prop : 'b }

(** Total order by tag *)
val compare : ('a, 'b) hash_consed -> ('a, 'b) hash_consed -> int

(** Equality of tags *)
val equal : ('a, 'b) hash_consed -> ('a, 'b) hash_consed -> bool

(** The stored hash, [hkey] *)
val hash : ('a, 'b) hash_consed -> int

(** Input of {!Make}: the values to hash-cons, with the equality and
    the hash function to identify them by, and the type of the
    property stored alongside each value. [hash] may return negative
    numbers. *)
module type HashedType =
  sig
    type t
    type prop
    val equal : t -> t -> bool
    val hash : t -> int
  end

(** Output of {!Make} *)
module type S =
  sig

    (** Values to hash-cons *)
    type key

    (** Property stored with each value *)
    type prop

    (** Hash-consing table *)
    type t

    (** [create n] is an empty table with room for about [n] values. It
        grows as needed. *)
    val create : int -> t

    (** Empty the table *)
    val clear : t -> unit

    (** A new table holding the same hash-consed values as the given
        one. Values are shared, not duplicated, and keep their tags;
        the tables evolve independently afterwards. This is how a newly
        spawned domain gets its own tables. *)
    val copy : t -> t

    (** [hashcons t n p] is the representative of [n] in [t]. If [t]
        holds a value whose node is equal to [n], that value is
        returned and [p] is ignored. Otherwise a new value with node
        [n], property [p] and a fresh tag is added to [t] and
        returned. *)
    val hashcons : t -> key -> prop -> (key, prop) hash_consed

    (** [find t n] is the representative of [n] in [t] if there is
        one, and raises [Not_found] otherwise. The table is not
        modified. *)
    val find : t -> key -> (key, prop) hash_consed

    (** Apply a function to every value in the table, in unspecified
        order *)
    val iter : ((key, prop) hash_consed -> unit) -> t -> unit

    (** Fold a function over every value in the table, in unspecified
        order *)
    val fold : ((key, prop) hash_consed -> 'a -> 'a) -> t -> 'a -> 'a

    (** Statistics of the underlying weak set, as [Weak.S.stats]
        returns them: number of buckets, number of live values, total
        bucket capacity, and smallest, median and largest bucket
        capacity. *)
    val stats : t -> int * int * int * int * int * int

  end

(** Hash-consing tables for the given type of values *)
module Make (H : HashedType) : (S with type key = H.t and type prop = H.prop)

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
