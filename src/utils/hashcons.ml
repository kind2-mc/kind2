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


(* Reclaiming values at points the program decides.

   A table holds its values weakly, so a value nothing else refers to
   disappears from it when the collector runs, and gets a new tag if it
   is built again. The collector runs when the allocations of every
   domain call for it, at moments that depend on how the domains are
   scheduled, so whether a value is rebuilt with its old tag or a new
   one would depend on timing. Tags order the sets and maps of the
   engines, and through them their queries to the solvers, the
   simplification of terms and the search: an engine run twice on the
   same input could take different paths.

   Every value a domain adds to its tables is therefore also referred
   to from here, and the collector cannot take it. Once the domain has
   added as many values since the last time as were left then (and at
   least [min_reclaim_period]), [reclaim] lets go of them all, runs a
   full major collection, and keeps the values that survived. Which
   values survive depends only on what the domain itself still refers
   to at that point of its execution, so tags are given out the same
   way on every run.

   Besides the values a domain uses, this keeps at most as many unused
   ones, or [min_reclaim_period] when it uses fewer. Since the period
   grows with the number of values that survive, the full collections
   cost about as much as the allocations they follow.

   Most engines use a few thousand values at a time, so what they keep
   unused is bounded by [min_reclaim_period]. On the FMCAD08
   benchmarks, lowering it from 65536 to 16384 lowered the peak memory
   of the runs by a fifth, at no cost in time on runs of more than a
   few seconds; at 4096, the full collections slowed the engines down.
   Shortening the period of engines that use more values (half the
   survivors instead of all of them) did not lower the peak memory.

   A spawned domain starts from the tables of its parent. Whether a
   value of the parent is still in use depends on the parent, which
   runs concurrently, so the values the child inherits are kept for
   the life of the child: [inherited].

   This makes the tags of spawned domains, the engines, independent of
   timing, and not those of the domain that spawns them. A value the
   parent no longer uses is still held by the children that inherited
   it while they run, so whether a reclamation of the parent takes it
   depends on which of them have ended. That domain is the supervisor,
   whose course already depends on when the messages of the engines
   arrive, and its tags never reach the engines: a value crossing to
   another domain is imported into the tables of the receiver.

   Not on Windows. A full major collection stops every domain several
   times, and on Windows the wait for the others at each stop costs
   seconds (see [EngineDomains.engine_minor_heap_size] and #1477): with
   reclamations, the regression tests took half as long again there,
   and some ran out of time. Values are only held weakly there, and
   tags depend on when the collector runs, as they did before.

   Nor in WebAssembly, where it would only cost: a full major collection
   does nothing there, and the weak pointers of the tables do not let go
   of their values before the run, a single synchronous job, ends. Tags
   there do not depend on timing anyway. *)

let retention_enabled = not Sys.win32 && Sys.backend_type = Sys.Native

type retained = {
  (* Values of the parent at the time the domain was spawned *)
  inherited : Obj.t list list ;
  (* Values that survived the last reclamation *)
  mutable survivors : Obj.t array ;
  (* Values added since the last reclamation *)
  mutable recent : Obj.t list ;
  mutable recent_count : int ;
  (* Number of values to add before reclaiming again *)
  mutable period : int ;
}

let min_reclaim_period = 1 lsl 14

let retained_key =
  Domain.DLS.new_key
    ~split_from_parent:(fun r ->
      { inherited = r.recent :: Array.to_list r.survivors :: r.inherited ;
        survivors = [||] ;
        recent = [] ;
        recent_count = 0 ;
        period = min_reclaim_period })
    (fun () ->
      { inherited = [] ; survivors = [||] ; recent = [] ; recent_count = 0 ;
        period = min_reclaim_period })

(* The values are only held by [w] during the collection. When an
   exception ends it, one raised by a signal handler such as the
   [TimeoutWall] of the supervisor, the values left in [w] are held
   strongly again before the exception goes on, unchanged: the handlers
   of the exit path match it as it is, so it is not wrapped, as
   [Fun.protect] would wrap one raised while they are gathered. *)
let reclaim r =
  let n = Array.length r.survivors + r.recent_count in
  let w = Weak.create n in
  Array.iteri (fun i v -> Weak.set w i (Some v)) r.survivors ;
  List.iteri
    (fun i v -> Weak.set w (Array.length r.survivors + i) (Some v))
    r.recent ;
  r.survivors <- [||] ;
  r.recent <- [] ;
  r.recent_count <- 0 ;
  let finish () =
    let kept = ref [] in
    for i = n - 1 downto 0 do
      match Weak.get w i with Some v -> kept := v :: !kept | None -> ()
    done ;
    r.survivors <- Array.of_list !kept ;
    r.period <- max min_reclaim_period (Array.length r.survivors)
  in
  match Gc.full_major () with
  | () -> finish ()
  | exception e ->
    let bt = Printexc.get_raw_backtrace () in
    finish () ;
    Printexc.raise_with_backtrace e bt

let retain v =
  if retention_enabled then (
    let r = Domain.DLS.get retained_key in
    r.recent <- Obj.repr v :: r.recent ;
    r.recent_count <- r.recent_count + 1 ;
    if r.recent_count >= r.period then reclaim r
  )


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
    if v != candidate then decr counter else retain v ;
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
