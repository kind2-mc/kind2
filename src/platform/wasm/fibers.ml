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
   Kind 2 waits or polls for messages (Messaging, Condition, Thread.delay)
   and after each check of a solver (SolverProcess). The main program, the
   supervisor, runs each ready fiber once whenever it yields itself:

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

(* Fibers ready to resume, in order *)
let ready : (int * (unit -> unit)) Queue.t = Queue.create ()

(* Resume each fiber that is ready now, once *)
let run_ready () =
  for _ = 1 to Queue.length ready do
    match Queue.take_opt ready with
    | None -> ()
    | Some (id, resume) ->
      current := id ;
      Fun.protect ~finally:(fun () -> current := 0) resume
  done

let yield () = if in_fiber () then Effect.perform Yield else run_ready ()

(* Run [f] as fiber [id], from the next yield of the main program. [f]
   catches its own exceptions. *)
let start id f =
  let run () =
    Effect.Deep.match_with f ()
      { Effect.Deep.retc = (fun () -> ()) ;
        exnc = raise ;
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
