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


(* Fibers: what runs the engines of Kind 2 in WebAssembly, which has a
   single thread.

   A spawned domain (an engine) is a fiber. It runs until it yields, where
   Kind 2 waits (Condition, Thread.delay), and also, once it has run for a
   while, where it polls for messages (Messaging) and after a check of a
   solver (SolverProcess). The main program, the supervisor, runs each ready
   fiber once whenever it yields itself:

     let id = Fibers.fresh_id () in
     Fibers.start id (fun () -> ... Fibers.yield () ...) ;
     Fibers.yield ()      (* in the main program: the fiber runs to its yield *)
*)

type _ Effect.t += Yield : unit Effect.t

(* The running fiber; 0 is the main program *)
let current = ref 0

let next_id = ref 1

let fresh_id () =
  let id = !next_id in
  incr next_id ;
  id

let in_fiber () = !current <> 0

(* The fiber whose domain a fiber runs in, for those that are not their
   own: the threads of a domain *)
let owners : (int, int) Hashtbl.t = Hashtbl.create 8

(* The domain of the running fiber: the fiber of the domain whose
   domain-local storage it sees, 0 for the main program *)
let owner () =
  Option.value ~default:!current (Hashtbl.find_opt owners !current)

(* Fibers ready to resume, in order *)
let ready : (int * (unit -> unit)) Queue.t = Queue.create ()

(* When the running fiber resumed *)
let resumed = ref 0.

(* Resume each fiber that is ready now, once *)
let run_ready () =
  for _ = 1 to Queue.length ready do
    match Queue.take_opt ready with
    | None -> ()
    | Some (id, resume) ->
      current := id ;
      resumed := Unix.gettimeofday () ;
      Fun.protect ~finally:(fun () -> current := 0) resume
  done

let yield () = if in_fiber () then Effect.perform Yield else run_ready ()

(* How long a fiber runs before it lets the others run, in seconds.

   Natively the engines run in parallel. If each ran for one check only, an
   engine whose checks are quick would run as slowly as the one whose checks
   are the slowest; IC3, for instance, may need hundreds of quick checks
   while BMC makes slow ones. *)
let quantum = 0.05

(* Let the other fibers run, if this one has run for its quantum *)
let share () =
  if not (in_fiber ()) || Unix.gettimeofday () -. !resumed >= quantum then
    yield ()

(* Run [f] as fiber [id], from the next yield of the main program, in the
   domain of fiber [owner], its own by default. [f] catches its own
   exceptions. *)
let start ?owner id f =
  Option.iter (Hashtbl.replace owners id) owner ;
  let finish () = Hashtbl.remove owners id in
  let run () =
    Effect.Deep.match_with f ()
      { Effect.Deep.retc = finish ;
        exnc = (fun e -> finish () ; raise e) ;
        effc =
          (fun (type a) (eff : a Effect.t) ->
            match eff with
            | Yield ->
              Some
                (fun (k : (a, unit) Effect.Deep.continuation) ->
                  Queue.add (id, fun () -> Effect.Deep.continue k ()) ready)
            | _ -> None) }
  in
  Queue.add (id, run) ready
