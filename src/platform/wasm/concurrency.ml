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


(* In WebAssembly, domains and threads are fibers (see Fibers) *)

module Domain = struct

  type id = int

  type 'a t = { id : id ; mutable result : ('a, exn) result option }

  let self () = Fibers.owner ()

  let get_id d = d.id

  (* Domain-local storage is kept per fiber, so that each engine has its
     own, as in its own domain *)
  module DLS = struct

    type 'a key = {
      values : (id, 'a) Hashtbl.t ;  (* By fiber *)
      init : unit -> 'a ;
    }

    (* What a new domain gets from its parent, for the keys made with
       [split_from_parent]: [pass parent child] *)
    let inheritors : (id -> id -> unit) list ref = ref []

    (* What frees the values of a domain that has ended, for every key: a
       domain's are freed with it natively. The values of an engine
       include copies of the hash-consing tables, which a run with
       hundreds of engines would otherwise keep. *)
    let removers : (id -> unit) list ref = ref []

    let free domain = List.iter (fun remove -> remove domain) !removers

    let get_in k fiber =
      match Hashtbl.find_opt k.values fiber with
      | Some v -> v
      | None ->
        let v = k.init () in
        Hashtbl.replace k.values fiber v ;
        v

    let new_key ?split_from_parent init =
      let k = { values = Hashtbl.create 8 ; init } in
      removers := (fun domain -> Hashtbl.remove k.values domain) :: !removers ;
      Option.iter
        (fun split ->
          inheritors :=
            (fun parent child ->
              Hashtbl.replace k.values child (split (get_in k parent)))
            :: !inheritors)
        split_from_parent ;
      k

    let get k = get_in k (self ())

    let set k v = Hashtbl.replace k.values (self ()) v
  end

  let spawn f =
    let id = Fibers.fresh_id () in
    let d = { id ; result = None } in
    let parent = self () in
    List.iter (fun pass -> pass parent id) !DLS.inheritors ;
    Fibers.start id (fun () ->
      d.result <- Some (try Ok (f ()) with e -> Error e) ;
      DLS.free id) ;
    d

  let rec join d =
    match d.result with
    | Some (Ok v) -> v
    | Some (Error e) -> raise e
    | None -> Fibers.yield () ; join d

  let cpu_relax () = Fibers.yield ()
end

module Thread = struct

  type t = { mutable finished : bool }

  (* A thread runs in the domain that creates it, as natively: it sees its
     domain-local storage and its [Domain.self]. An exception that ends it
     is reported as the threads library does. *)
  let create f x =
    let t = { finished = false } in
    let id = Fibers.fresh_id () in
    Fibers.start ~owner:(Domain.self ()) id (fun () ->
      ( try ignore (f x) with e ->
          Printf.eprintf "Thread %d killed on uncaught exception %s\n%!" id
            (Printexc.to_string e) ) ;
      t.finished <- true) ;
    t

  let rec join t = if not t.finished then ( Fibers.yield () ; join t )

  (* A fiber lets the others run for [seconds]. The main program runs each
     ready fiber once: the engines do their work while it waits, and it
     polls again. *)
  let delay seconds =
    if Fibers.in_fiber () then (
      let deadline = Unix.gettimeofday () +. seconds in
      Fibers.yield () ;
      while Unix.gettimeofday () < deadline do Fibers.yield () done)
    else Fibers.yield ()

  (* No signals *)
  let sigmask _ _ = []
end

module Condition = struct

  type t = unit

  let create () = ()

  let signal () = ()

  let broadcast () = ()

  (* Lets the other fibers run once, then returns: a spurious wakeup,
     which the callers of [wait] check for in a loop, as they must *)
  let wait () m =
    Mutex.unlock m ;
    Fibers.yield () ;
    Mutex.lock m
end
