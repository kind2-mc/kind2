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

type ('a, 'b) hash_consed = {
  hkey : int;
  tag : int;
  node : 'a;
  prop : 'b }

(* Comparison based on tags *)
let compare { tag = t1 } { tag = t2 } = Int.compare t1 t2

(* Equality based on tags *)
let equal { tag = t1 } { tag = t2 } = t1 = t2

(* Hashing based on stored hash *)
let hash { hkey = h } = h


(* Tags order the sets and maps the engines search with, so a domain
   draws them from a counter of its own, seeded with the counter of the
   domain that spawned it. An engine then numbers the values it builds
   exactly as it would have numbered them as a forked process: in the
   order it builds them, undisturbed by its siblings.

   Two domains do reach the same tag, for different values. Tags only
   identify a value within the tables of one domain, and a value that
   crosses a domain boundary has to be imported into the tables of the
   receiver, as it had to be imported into the receiving process when
   the engines were forked. *)
let tag_counter =
  Domain.DLS.new_key ~split_from_parent:(fun r -> ref !r) (fun () -> ref 0)


module type HashedType =
  sig
    type t
    type prop
    val equal : t -> t -> bool
    val hash : t -> int
  end

module type S =
  sig
    type key
    type prop
    type t
    val create : int -> t
    val clear : t -> unit
    val copy : t -> t
    val hashcons : t -> key -> prop -> (key, prop) hash_consed
    val find : t -> key -> (key, prop) hash_consed
    val iter : ((key, prop) hash_consed -> unit) -> t -> unit
    val fold : ((key, prop) hash_consed -> 'a -> 'a) -> t -> 'a -> 'a
    val stats : t -> int * int * int * int * int * int
  end

module Make (H : HashedType) : (S with type key = H.t and type prop = H.prop) =
struct

  type key = H.t

  type prop = H.prop

  (* The table is a weak set of hash-consed values from the standard
     library. Two values are the same element when their nodes are
     equal, and a value carries its own hash. *)
  module W = Weak.Make (struct
    type t = (H.t, H.prop) hash_consed
    let equal { node = n1 } { node = n2 } = H.equal n1 n2
    let hash { hkey = h } = h
  end)

  (* No lock anywhere. A table belongs to the domain that created it,
     and a domain spawned to run an engine starts from a copy of the
     tables of its parent, so nothing else ever reaches it. *)
  type t = W.t

  let create = W.create

  let clear = W.clear

  let iter = W.iter

  let fold = W.fold

  let stats = W.stats

  (* A table holding what [t] holds, and nothing of [t] itself.

     The values are shared with [t], which is what makes the copy
     faithful: a value the parent built keeps the tag the parent gave
     it, so the two domains agree on everything built before they
     parted. They only disagree on what they build after.

     The weak set is abstract, so the copy is built by inserting the
     live values one by one into a table with as many buckets. That
     takes about 10 ms for 100,000 values. *)
  let copy t =
    let (len, _, _, _, _, _) = W.stats t in
    let t' = W.create len in
    W.iter (W.add t') t ;
    t'

  (* The weak set is searched with a value of its element type, so a
     lookup builds the value it would insert, with the next tag.

     The tag is spent before the search and given back if the search
     returns a value that was already in the table, so tags remain
     consecutive in the order values are first built. Spending it first
     matters when an exception interrupts the insertion, as the one a
     timeout signal raises can: the value may already be in the table
     by then, and its tag must not be handed out again. An interrupted
     call can only skip a tag. *)
  let hashcons t d p =
    let counter = Domain.DLS.get tag_counter in
    incr counter ;
    let candidate =
      { hkey = H.hash d land max_int ; tag = !counter ; node = d ; prop = p }
    in
    let v = W.merge t candidate in
    if v != candidate then decr counter ;
    v

  (* Like [hashcons], but does not insert the value into the table.

     The weak set can only be searched with a value of its element
     type, and here there is no property to build one with. The probe
     gets a placeholder instead: it is only ever passed to the equality
     and hash functions above, which read [node] and [hkey], and it is
     never stored or returned, so nothing can observe its property. *)
  let find t d =
    W.find t
      { hkey = H.hash d land max_int ; tag = 0 ; node = d ;
        prop = Obj.magic () }

end

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
