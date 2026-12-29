(* This file is part of the Kind 2 model checker.

   Copyright (c) 2015-2019 by the Board of Trustees of the University of Iowa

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

module Num = Numeral

module ISys = InputSystem
module TSys = TransSys
module Anal = Analysis

module BMC = Base
module IND = Step
module IND2 = Step2
(*module TestGen = TestgenDF*)
module C2I = C2I
(*module C2Icnf = C2Icnf*)

module Signals = TermLib.Signals

open Lib
open ProcessCall

(* |===| Helpers. *)

(* |===| Helpers to run stuff. *)

(** Child processes forked.
This is an association list of PID to process type. We need a
reference here, because we may need to terminate asynchronously
after an exception. *)
let child_pids = ref []

(** Latest transition system for clean exit in case of error. *)
let latest_trans_sys = ref None

(* The parameter and system the engines of the analysis under way run on,
   until the post-analysis of its node: what is cached if the run stops at
   the wallclock timeout (see [PostAnalysis.cache_invariants_at_timeout]) *)
let engines_run_on = ref None

(** All the safety results this far. *)
let all_results = ref ( Anal.mk_results () )

let realizability_results = ref []

(** Renicing invariant generation, should it ever be wanted again.

    The engines were processes and [--invgen_renice] reniced the one
    running invariant generation. They are domains of a single process
    now, so what the option needs is the priority of a thread.

    [Unix.nice] is not it, whatever it appears to do. POSIX gives the
    nice value to the process, and macOS and the BSDs implement that:
    the call would slow every engine down, not the one asked for. Linux
    gives it to the calling thread instead, which is what an engine
    would want, but its own manual page files that under BUGS —
    "portable applications should avoid relying on the Linux behavior,
    which may be made standards conformant in the future" — so an
    implementation resting on it would be Linux-only, silently inert on
    macOS and Windows, and built on something documented as liable to
    change.

    Doing it properly means asking each platform for a thread priority:
    [setpriority] on the thread id on Linux, [setpriority] with
    [PRIO_DARWIN_THREAD] on macOS, [SetThreadPriority] on Windows. None
    of the three is in [Unix], so all three need stubs.

    It does work, measured with [Unix.nice] on Linux on four cores with
    every engine running: rounds of invariant generation fell by about a
    third and the other engines gained a little. Two things to check
    before trusting that. A domain still has to reach the safe point of
    every minor collection, which stops all of them, so an engine left
    waiting by the scheduler can hold up the rest; that did not show at
    eight engines on four cores but was not looked for under heavier
    load. And invariant generation feeds k-induction, so taking time
    away from it can cost more proofs than the time it gives back.

    The calls were at the head of every invariant-generation engine and
    of C2I, in [run_process] below. *)
(*
let renice () =
  let nice = (Flags.Invgen.renice ()) in
  if nice <> 0 then
    KEvent.log L_info
      "[renice] ignoring niceness value: engines run in threads of a \
       single process."
*)


let fresh_ic3ia_instance_name =
  let r = ref 0 in
  fun () -> incr r; Format.asprintf "p%d." !r

(** Main function of the process *)
let main_of_process = function
  | GenericCall m -> (
    match m with
    | `IC3 -> IC3.main
    | `IC3QE -> IC3.main
    | `IC3IA -> assert false
    | `BMC -> BMC.main false
    | `BMCSKIP -> BMC.main true
    | `IND -> IND.main
    | `IND2 -> IND2.main
    | `INVGEN -> InvGen.main_bool true
    | `INVGENOS -> InvGen.main_bool false
    | `INVGENINT -> InvGen.main_int true
    | `INVGENINTOS -> InvGen.main_int false
    | `INVGENBV width -> InvGen.main_bv true width
    | `INVGENBVOS width -> InvGen.main_bv false width
    | `INVGENUBV width -> InvGen.main_ubv true width 
    | `INVGENUBVOS width -> InvGen.main_ubv false width
    | `INVGENREAL -> InvGen.main_real true
    | `INVGENREALOS -> InvGen.main_real false
    | `C2I -> C2I.main
    | `Interpreter -> Flags.Interpreter.input_file () |> Interpreter.main
    | `CMonitor ->  Flags.ContractMonitor.input_file () |> Interpreter.main ~contract_monitor:true
    | `Supervisor -> assert false
    | `INVGENMACH | `INVGENMACHOS | `MCS | `CONTRACTCK
    | `Parser | `Certif -> ( fun _ _ _ -> () )
  )
  | IC3IA_Call (fwd, slice_to_prop, prop, instance_name) ->
    Domain.DLS.get SMTLIBSolver.trace_suffix := instance_name ;
    IC3IA.main fwd slice_to_prop prop

(** Cleanup function of the process *)
let on_exit_of_process mdl =
  ( match mdl with
    | `IC3 -> IC3.on_exit None
    | `IC3QE -> IC3.on_exit None
    | `IC3IA -> IC3IA.on_exit None
    | `BMCSKIP
    | `BMC -> BMC.on_exit None
    | `IND -> IND.on_exit None
    | `IND2 -> IND2.on_exit None
    | `INVGEN -> InvGen.exit None
    | `INVGENOS -> InvGen.exit None
    | `INVGENINT -> InvGen.exit None
    | `INVGENINTOS -> InvGen.exit None
    | `INVGENBV _ -> InvGen.exit None
    | `INVGENBVOS _ -> InvGen.exit None
    | `INVGENUBV _ -> InvGen.exit None
    | `INVGENUBVOS _ -> InvGen.exit None
    | `INVGENREAL -> InvGen.exit None
    | `INVGENREALOS -> InvGen.exit None
    | `C2I -> C2I.on_exit None
    | `Interpreter -> Interpreter.on_exit None
    | `CMonitor -> Interpreter.on_exit None
    | `Supervisor -> InvarManager.on_exit None
    | `INVGENMACH | `INVGENMACHOS | `MCS | `CONTRACTCK
    | `Parser | `Certif -> ()
  ) ;
  SMTSolver.destroy_all ()

(** Short name for a kind module. *)
let debug_ext_of_process = short_name_of_kind_module

(** Exit status based on some results. *)
let status_of_safety_results in_sys =
  let report_incomplete_analysis () =
    KEvent.log L_note
      "Incomplete analysis result: Not all properties could be proven invariant" ;
    ExitCodes.incomplete_analysis
  in
  match Flags.exit_code_mode () with
  | `RESULTS_AND_ERRORS -> (
    match Anal.results_is_safe !all_results with
    | None -> report_incomplete_analysis ()
    | Some false -> ExitCodes.unsafe_result
    | Some true -> (
      let l1 = List.length (ISys.analyzable_subsystems in_sys) in
      let l2 = Anal.results_size !all_results in
      if l1 = l2 then
        ExitCodes.success
      else
        report_incomplete_analysis ()
    )
  )
  | `ONLY_ERRORS -> ExitCodes.success

let status_of_realiz_results in_sys =
  let analyze_results results =
    let open Realizability in
    let rec loop opt = function
    | res :: results -> (
      match res with
      (* If unrealizable, then return false result *)
      | Unrealizable _ -> Some false
      (* If realizable, propagate previous result *)
      | Realizable _ -> loop opt results
      (* In case of an unknown result, change result to None *)
      | Unknown -> loop None results
    )
    | [] -> opt
    in
    loop (Some true) results
  in
  let report_incomplete_analysis () =
    KEvent.log L_note
      "Incomplete analysis result: Not all imported nodes/functions and lemmas could be proven realizable" ;
    ExitCodes.incomplete_analysis
  in
  match Flags.exit_code_mode () with
  | `RESULTS_AND_ERRORS -> (
    match analyze_results !realizability_results with
    | None -> report_incomplete_analysis ()
    | Some false -> ExitCodes.unsafe_result
    | Some true -> (
      let l1 = List.length (ISys.contract_check_params in_sys) in
      let l2 = List.length !realizability_results in
      if l1 = l2 then
        ExitCodes.success
      else
        report_incomplete_analysis ()
    )
  )
  | `ONLY_ERRORS -> ExitCodes.success

(* Return the status code from an exception *)
let status_of_exn process status = function
  (* Normal termination. *)
  | Exit -> status
  (* Parser error *)
  | LustreAst.Parser_error | Parsing.Parse_error ->
    ExitCodes.parse_error
  (* Got unknown, issue error but normal termination. *)
  | SMTSolver.Unknown ->
    KEvent.log L_warn "In %a: a check-sat resulted in `unknown`. \
      This is most likely due to non-linear expressions in the model, \
      usually multiplications `v_1 * v_2` or divisions `v_1 / v_2`.%t"
      pp_print_kind_module process
      (fun fmt -> if Flags.Smt.check_sat_assume () then
         Format.fprintf fmt
           " Consider running Kind 2 with `--check_sat_assume false` or \
             abstracting non-linear expressions using contracts."
       else ()
      );
    status
  (* Termination message. *)
  | KEvent.Terminate ->
    KEvent.log L_debug "Received termination message" ;
    status
  (* The supervisor killed the solvers of the engine to stop it *)
  | SMTSolver.Killed ->
    KEvent.log L_debug "Solvers killed to stop the engine" ;
    status
  (* Catch wallclock timeout. *)
  | TimeoutWall -> (
    InvarManager.print_stats !latest_trans_sys ;
    KEvent.log_timeout true ;
    status
  )
  (* Catch CPU timeout. *)
  | TimeoutVirtual -> (
    InvarManager.print_stats !latest_trans_sys ;
    KEvent.log_timeout false ;
    status
  )
  (* Signal caught. *)
  | Signal s ->
    if s = Sys.sigint then (
      InvarManager.print_stats !latest_trans_sys ;
    ) ;
    KEvent.log_interruption s ;
    (* Return exit status and signal number. *)
    ExitCodes.kid_status + s
  (* Runtime failure. *)
  | IC3.UnsupportedFeature msg 
  | IC3IA.UnsupportedFeature msg -> (
    KEvent.log L_warn "%s" msg;
    status
  )
  | Failure msg -> (
    if msg = "SMT solver failed: non-linear arithmetic is not allowed in logic ALL" then (
      (* Yices 2 error *)
      KEvent.log L_error "In %a: Yices 2 does not support non-linear arithmetic@ \
        in this combination of theories. Consider using Z3 or cvc5."
      pp_print_kind_module process;
      status
    )
    else if msg = "SMT solver failed: Arrays with Bool as argument are not supported" ||
            msg = "SMT solver failed: Higher-order compound types not supported" then (
      (* MathSAT error *)
      KEvent.log L_error "In %a: MathSAT does not support maps, sets, or arrays over bool"
      pp_print_kind_module process;
      status
    )
    else (
      InvarManager.print_stats !latest_trans_sys ;
      KEvent.log L_fatal "Runtime failure in %a: %s"
        pp_print_kind_module process msg ;
      ExitCodes.error
    )
  )
  (* Other exception, return exit status for error. *)
  | e -> (
    InvarManager.print_stats !latest_trans_sys ;
    KEvent.log L_fatal "Runtime error in %a: %s"
      pp_print_kind_module process (Printexc.to_string e);
    ExitCodes.error
  )

(* The exceptions for which [status_of_exn] returns the status it was
   given rather than one of its own.

   Kept beside it deliberately: the two have to agree. An exception not
   named here ends the run with a verdict of its own -- a signal, a
   parse error, a runtime failure -- and the status the results reached
   is not what such a run should report.

   [Failure] is left out although two of its messages do pass through:
   which they are depends on the text of the message, and reporting an
   error for the rest is the safe way to be wrong. *)
let keeps_the_given_status = function
  | Exit
  | SMTSolver.Unknown
  | KEvent.Terminate
  | SMTSolver.Killed
  | TimeoutWall
  | TimeoutVirtual
  | IC3.UnsupportedFeature _
  | IC3IA.UnsupportedFeature _ -> true
  | _ -> false

(** Terminate all engine domains of the current analysis.

    Termination is cooperative: {!InvarManager.on_exit} broadcasts a
    termination message that engines check on every iteration of their
    event loop. An engine that does not react within a grace period is
    stuck in a solver call and is unblocked by killing the solver
    processes of its domain. *)
let slaughter_kids ?(exiting = false) process sys =
  Signals.ignoring_sigalrm ( fun _ ->
    (* From now on, failures of engines are terminations, not
       crashes. *)
    EngineDomains.set_terminating true ;
    (* Clean exit from invariant manager; broadcasts termination
       message. *)
    InvarManager.on_exit sys ;
    KEvent.log L_info "Terminating all remaining child processes";

    KEvent.log L_debug "Waiting for remaining child processes to terminate" ;

    (* Grace period before killing the solvers of unresponsive
       engines, in seconds. When the process is exiting there is
       nothing left to compute, so the solvers are killed right
       away. *)
    let grace = if exiting then 0. else 1.0 in
    (* Engines are given a bounded time to unwind: a domain cannot be
       killed, so an engine busy in a long computation would otherwise
       delay us arbitrarily. Engines that do not react in time are
       abandoned (see the wait loop). The deadline is shorter when the
       process is exiting, since nothing remains to be computed. *)
    let deadline = if exiting then 2.0 else 10.0 in
    let start = Unix.gettimeofday () in
    let solvers_killed = ref false in

    ( try

        let rec wait_loop () =
          EngineDomains.take_finished () |> List.iter (fun c ->
            let id = EngineDomains.id c in
            child_pids := List.remove_assoc id !child_pids ;
            KEvent.log L_debug "Process %d terminated" id
          ) ;
          match EngineDomains.live () with
          | [] -> KEvent.log L_info "All child processes terminated."
          | stuck ->
            let elapsed = Unix.gettimeofday () -. start in
            if not !solvers_killed && elapsed >= grace then (
              stuck |> List.iter (fun c ->
                KEvent.log L_debug
                  "Killing solvers of %a to unblock it"
                  pp_print_kind_module (EngineDomains.mdl c) ;
                EngineDomains.kill_solvers c
              ) ;
              solvers_killed := true
            ) ;
            if elapsed > deadline then (
              (* Give up on the engines that do not react: a domain
                 cannot be killed, and an engine busy in a long
                 computation would delay us arbitrarily. They are
                 detached from the messaging system and their solvers
                 are killed, so they cannot disturb what follows and
                 unwind on their own; they die with the process. *)
              let abandoned = EngineDomains.abandon_live () in
              abandoned |> List.iter (fun c ->
                child_pids :=
                  List.remove_assoc (EngineDomains.id c) !child_pids
              ) ;
              KEvent.log L_info
                "@[<hov>Giving up on %d engine(s) still running after \
                 %.0fs;@ they are left to unwind on their own.@]"
                (List.length abandoned) elapsed
            ) else (
              minisleep 0.01 ;
              wait_loop ()
            )
        in
        wait_loop ()

      with
      (* Exception in the waiting loop. *)
      | e ->
        let dummy_status = ExitCodes.error in
        (* Ignoring exit code, whatever happened does not change the outcome
        of the analysis. *)
        status_of_exn process dummy_status e |> ignore ;
    ) ;

    (* Cleaning kids list. *)
    child_pids := [] ;
    (* Engines that outlive the supervisor must keep considering
       themselves as terminating, so that the failures caused by their
       killed solvers are not reported as crashes. *)
    if not exiting then EngineDomains.set_terminating false ;
    (* Draining mailbox. *)
    KEvent.recv () |> ignore
  ) ;

  if not exiting then Signals.set_sigalrm_timeout_from_flag ()


(* Last resort for the whole exit path: a deadlock, a join that never
   returns or a solver that refuses to die would leave Kind 2 hanging
   forever once the teardown has begun, since the wall clock timeout is
   disabled while an analysis is torn down, and on Windows there is no
   wall clock timeout at all outside the polling loop of the
   supervisor. Leave the process a few seconds to exit in an orderly
   way, and terminate it the hard way if it does not.

   Armed before the first step of the teardown rather than after the
   engines have been dealt with: most of the teardown happens in
   [slaughter_kids], and a watchdog that only starts after it covers
   only the tail of what can wedge.

   The status the watchdog exits with is kept in a cell rather than
   captured, and it carries the best verdict known so far.
   [post_clean_exit] sets the final one once [status_of_exn] has run;
   before that, [on_exit] sets what the results already say, which for
   a run out of time is [incomplete_analysis] and for a falsified one
   is [unsafe_result]. Those are the answers the run had reached, and
   reporting them beats reporting an error the run did not have.

   It never reports success, though, whatever the results say: a run
   the watchdog had to kill did not finish, and the output saying so is
   the output that was cut short. A hang fails loudly wherever Kind 2
   runs; a zero passes silently. So success becomes [error], and
   nothing else is touched. *)
let watchdog_status = Atomic.make ExitCodes.error
let watchdog_armed = Atomic.make false

(* Run [f] on a thread of its own and wait at most [seconds] for it.

   For the steps of the last resort that write to a descriptor: the
   standard output of Kind 2 may be a pipe whose reader has stalled,
   and a write to it blocks rather than failing. Catching exceptions
   does not bound a blocking call, so the call goes somewhere it can
   block without taking [_exit] with it. *)
let within seconds f =
  let over = Atomic.make false in
  match Thread.create (fun () -> ( try f () with _ -> () ) ; Atomic.set over true) () with
  | exception _ -> ()
  | _ ->
    let deadline = Unix.gettimeofday () +. seconds in
    while not (Atomic.get over) && Unix.gettimeofday () < deadline do
      Thread.delay 0.02
    done

let arm_exit_watchdog () =
  if not (Atomic.exchange watchdog_armed true) then
    ( try
        Thread.create
          (fun () ->
            Thread.delay 10.0 ;
            (* The solvers first, before anything that writes: they are
               children of this process, and killing it does not kill
               them. One left behind holds the standard output of Kind 2
               open on Windows, where a child inherits every inheritable
               handle, so whoever reads that output keeps waiting for an
               end that never comes. Freeing that reader first is also
               what gives the lines below their best chance of landing.

               This is the path that must not hang, and it waits for a
               lock to take it. Every critical section that lock
               guards is a map operation with no I/O in it, held for
               as long as an insertion or a swap takes, so waiting for
               it cannot become the reason we never get to [_exit]. *)
            ( try SMTSolver.destroy_all_of_process () with _ -> () ) ;
            (* Saying so, and the tail of the output, are worth
               waiting a little for and no more. Both write to
               descriptors that may be pipes nobody is draining, and
               neither may become the reason we do not exit.

               Five seconds rather than one. The bound has to survive a
               reader that never drains, which one second does; but it
               also has to let the write happen on a machine in the
               state that made this thread necessary, and one second is
               not enough for that. A run that reaches here has already
               waited ten, and this line is the only account anyone
               gets of why it ended: losing it turns a kill that
               explains itself into one that looks like a crash. *)
            within 5.0 (fun () ->
              prerr_endline "Kind 2 did not exit in time, terminating." ;
              Stdlib.flush_all ()) ;
            Unix._exit (Atomic.get watchdog_status))
          ()
        |> ignore
      with _ -> () )

(* The verdict of the run, for the watchdog to exit with if it has to.
   Success becomes an error, since a killed run did not finish; every
   other verdict is what the run had reached. See [watchdog_status]. *)
let watchdog_reports status =
  Atomic.set watchdog_status
    (if status = ExitCodes.success then ExitCodes.error else status)

(** Called after everything has been cleaned up. *)
let post_clean_exit process base_status exn =
  (* The exception may have interrupted a record being written: the piece
     of it that is pending must not precede what is written next, the
     report of the exception first of all *)
  Lib.drop_partial_output () ;
  (* Nothing written from here on may keep us from killing the solvers *)
  Lib.tolerate_closed_output () ;
  (* Exit status of process depends on exception. *)
  let status = status_of_exn process base_status exn in
  (* Arms on the paths that come here directly; on the path through
     [on_exit] the watchdog is already running, and either way this is
     where it learns the verdict of the run. *)
  arm_exit_watchdog () ;
  watchdog_reports status ;
  (* Close tags in JSON/XML output. *)
  KEvent.terminate_log () ;
  (* The engines that are still running are on their way out with the
     process, whatever they are in the middle of. Saying so before the
     sweep is what keeps an engine that was given up on from being
     reported as having crashed when the solver it asks for is refused,
     the way one is not reported for the solvers killed under it. *)
  EngineDomains.set_terminating true ;
  (* Kill all live solvers of the whole process. *)
  SMTSolver.destroy_all_of_process () ;
  (* Exit with status. *)
  exit status

(** Clean up before exit. [results] prints what the run established, once
    the engines are stopped. *)
let on_exit ?(results = fun () -> ()) sys process status exn =
  (* From here to [exit] nothing bounds the teardown but the watchdog,
     so it starts now, carrying what the results already say.

     [status] has not been through [status_of_exn] yet, but for the
     exceptions that end a run without a verdict of their own it is
     already the answer: it is what the analysis reached, and
     [status_of_exn] will return it unchanged. Arming with
     [ExitCodes.error] instead cost a run its answer: on Windows the
     teardown can outlast the watchdog's ten seconds, and a run that had
     printed `Incomplete analysis result` exited 1 rather than 30, which
     reads as a crash rather than as running out of time.

     Only for those exceptions, though. A signal, a parse error or a
     runtime failure ends the run with a verdict of its own, and
     reporting what the results happened to say would be worse than
     reporting an error: a crash that exits 40, or a Ctrl-C that exits
     30, reads as an ordinary answer, and 30 passes a regression run as
     silently as a zero would. *)
  arm_exit_watchdog () ;
  if keeps_the_given_status exn then watchdog_reports status ;
  (* The exception may have interrupted a record being written: the piece
     of it that is pending must not precede what is written next *)
  Lib.drop_partial_output () ;
  (* Nothing written from here on may keep us from killing the solvers *)
  Lib.tolerate_closed_output () ;
  try
    slaughter_kids ~exiting:true process sys;
    (try results () with
     | TimeoutWall -> ()
     | e ->
       KEvent.log L_error "Could not print the results: %s"
         (Printexc.to_string e)) ;
    post_clean_exit process status exn
  with TimeoutWall -> post_clean_exit process status TimeoutWall

let post_clean_exit_success process exn =
  post_clean_exit process ExitCodes.success exn

(* The exit starts here rather than in [post_clean_exit] or [on_exit]:
   the status of the results is logged when the analysis is incomplete,
   and that write must not cut the exit short either *)

let post_clean_exit_safety_results in_sys process exn =
  Lib.tolerate_closed_output () ;
  let base_status = status_of_safety_results in_sys in
  post_clean_exit process base_status exn

let post_clean_exit_realiz_results in_sys process exn =
  Lib.tolerate_closed_output () ;
  let base_status = status_of_realiz_results in_sys in
  post_clean_exit process base_status exn

let on_exit_success ?results process exn =
  on_exit ?results None process ExitCodes.success exn

(** Clean up before exit. *)
let on_exit_safety_results in_sys process exn =
  Lib.tolerate_closed_output () ;
  let base_status = status_of_safety_results in_sys in
  on_exit None process base_status exn

let on_exit_realiz_results in_sys process exn =
  Lib.tolerate_closed_output () ;
  let base_status = status_of_realiz_results in_sys in
  on_exit None process base_status exn

(** Call cleanup function of process and exit. Only for the modes that
run a single process without engine domains (interpreter, contract
monitor). Give the exception [exn] that was raised or [Exit] on normal
termination. *)
let on_exit_child process exn =
  Lib.tolerate_closed_output () ;
  (* Exit status of process depends on exception *)
  let status = status_of_exn process ExitCodes.success exn in
  (* Call cleanup of process *)
  on_exit_of_process process ;
  Debug.kind2 "Process %a terminating" pp_print_kind_module process ;
  KEvent.terminate_log () ;
  (* Exit process with status *)
  exit status


(** Cleanup at the end of an engine domain.
    Give the exception [exn] that was raised or [Exit] on normal
    termination. Returns the unexpected exception the engine terminated
    on, if any. *)
let on_exit_engine messaging_worker process exn =
  (* Log the reason for the termination of the engine. The status
     plays the role of the exit status of the engine process: engines
     used to exit with it. During coordinated termination, exceptions
     are a consequence of solvers being killed under the engine and are
     not reported. *)
  let status =
    if EngineDomains.is_terminating () then ExitCodes.success
    else status_of_exn process ExitCodes.success exn
  in
  (* Call cleanup of process; destroys the solvers of this domain.
     During coordinated termination the solvers are killed outright
     instead of shut down gracefully (see
     [SMTSolver.set_shutting_down]). *)
  on_exit_of_process process ;
  (* Unregister the mailbox of the engine. *)
  KEvent.exit messaging_worker ;
  Debug.kind2 "Process %a terminating" pp_print_kind_module process ;
  if status = ExitCodes.success then None
  (* Failures while the supervisor is terminating the engines are a
     consequence of solvers being killed under the engine, not
     crashes. *)
  else if EngineDomains.is_terminating () then None
  else Some exn


(** An engine ready to be spawned: identifier assigned, mailbox
    registered, transition system copied. *)
type prepared_process = {
  prep_process : ProcessCall.t ;
  prep_module : Lib.kind_module ;
  prep_id : int ;
  prep_worker : KEvent.mworker ;
  prep_sys : TSys.t ;
}

(** Prepares a child process: assigns its identifier, registers its
    mailbox and copies the transition system.

    The mailboxes of all engines of an analysis must be registered
    before any of them is spawned: an engine may broadcast messages as
    soon as it runs, and a message broadcast before the mailbox of a
    sibling is registered never reaches that sibling. *)
let prepare_process sys messaging_setup process =
  let kind_module = get_kind_module process in
  (* Identifier of the engine, taking the place of the PID. *)
  let id = EngineDomains.next_id () in
  (* Register the mailbox of the engine. *)
  let messaging_worker =
    KEvent.register_worker kind_module id messaging_setup
  in
  (* The engine works on its own copy of the mutable parts of the
     transition system, as each engine process worked on its
     copy-on-write image of the supervisor's system when engines were
     forked. *)
  let sys = TSys.copy sys in
  {
    prep_process = process ;
    prep_module = kind_module ;
    prep_id = id ;
    prep_worker = messaging_worker ;
    prep_sys = sys ;
  }

(** Runs a prepared child process in a new domain. *)
let spawn_process in_sys param
    { prep_process = process ; prep_module = kind_module ;
      prep_id = id ; prep_worker = messaging_worker ; prep_sys = sys } =
  try
    EngineDomains.spawn kind_module id
      ~disconnect:(fun () -> KEvent.unregister_worker messaging_worker)
      (fun () ->
      (* Start messaging for this domain. *)
      let messaging_worker = KEvent.run_process messaging_worker in

      try

        (* All log messages are sent to the invariant manager now. *)
        KEvent.set_relay_log ();

        (* Set module currently running. *)
        KEvent.set_module kind_module;

        (* Record backtraces on log levels debug and higher. *)
        if output_on_level L_debug then
          Printexc.record_backtrace true ;

        KEvent.log L_debug
          "Starting new process %a with id %d"
          pp_print_kind_module kind_module
          id;

        ( (* Change debug output to per process file. *)
          match Flags.debug_log () with
          (* Keep if output to stdout. *)
          | None -> ()

          (* Open channel to given file and create formatter on channel. *)
          | Some f ->
            try (* Output to [f.PROCESS-ID]. *)
              let f' =
                Format.sprintf "%s.%s-%d"
                  f (debug_ext_of_process kind_module) id
              in

              (* Open output channel to file. *)
              let oc = open_out f' in

              (* Formatter writing to file. *)
              Format.formatter_of_out_channel oc |> Debug.set_formatter

            with
            (* Ignore and keep previous file on error. *)
            | Sys_error _ -> ()

        ) ;
        (* Run main function of process *)
        main_of_process process in_sys param sys ;
        (* Cleanup *)
        on_exit_engine messaging_worker kind_module Exit

      with
      (* Termination message received, or the solvers of the engine
         killed by the supervisor to stop it *)
      | (KEvent.Terminate | SMTSolver.Killed) as e ->
        on_exit_engine messaging_worker kind_module e
      (* Catch all other exceptions. *)
      | e ->
        (* Get backtrace now, Printf changes it. *)
        let backtrace = Printexc.get_raw_backtrace () in
        if Printexc.backtrace_status () then (
          KEvent.log L_fatal
            "Caught %s in %a.@ Backtrace:@ %a"
            (Printexc.to_string e)
            pp_print_kind_module kind_module
            print_backtrace backtrace
        ) ;
        (* Cleanup *)
        on_exit_engine messaging_worker kind_module e
    ) |> ignore ;

    (* Keep identifier of engine and return. *)
    child_pids := (id, kind_module) :: !child_pids

  with
  (* A signal that arrived while the domain was spawned, for the
     supervisor to act on. The domain, if it was spawned, is in the
     registry of engines, which is what the teardown goes by. *)
  | (TimeoutWall | Signal _) as e -> raise e
  | e ->
    (* The domain could not be spawned: unregister the mailbox. *)
    KEvent.unregister_worker messaging_worker ;
    KEvent.log L_fatal "Could not spawn a domain for %a: %s"
      pp_print_kind_module kind_module
      (Printexc.to_string e)


(** Prepares and runs a child process in a new domain. Only for engines
    joining a running analysis (pending IC3IA instances): the copied
    transition system already carries the accumulated invariants and
    property statuses, so missing earlier messages is harmless. The
    engines started together at the beginning of an analysis must all
    be prepared before any of them is spawned, see {!prepare_process}. *)
let run_process in_sys param sys messaging_setup process =
  prepare_process sys messaging_setup process
  |> spawn_process in_sys param


let create_processes slice_to_prop modules sys =
  let ic3ia_module, other_modules = modules |> List.partition (
    function `IC3IA -> true | _ -> false)
  in
  let processes = List.map (fun m -> GenericCall m) other_modules in
  match ic3ia_module with
  | [] -> processes, []
  | _ -> (
    if Flags.IC3IA.max_processes () > 0 then
      (
        (* Whether IC3IA supports the system a property is checked on is
           decided by [IC3IA.main], which slices the node to the property
           first: the node as a whole may use what the property does not *)
        let pending =
          List.fold_left
            (fun acc p ->
              match Flags.Smt.itp_solver () with
              | `cvc5_QE | `Z3_QE ->
                IC3IA_Call (false, slice_to_prop, p, fresh_ic3ia_instance_name ())
                :: IC3IA_Call (true, slice_to_prop, p, fresh_ic3ia_instance_name ()) :: acc
              | _ ->
                IC3IA_Call (false, slice_to_prop, p, fresh_ic3ia_instance_name ()) :: acc
            )
            []
            (TSys.get_real_properties sys)
        in
        let to_run, pending = list_split (Flags.IC3IA.max_processes ()) pending in
        List.rev_append to_run processes, pending
      )
    else
      processes, []
  )

let process_invgen_mach_modules: TSys.t -> _ ISys.t -> kind_module list -> kind_module list
= fun sys in_sys modules ->
  let invgenmach_modules, other_modules = modules |> List.partition (
    function `INVGENMACH | `INVGENMACHOS -> true | _ -> false)
  in
  match invgenmach_modules with
  | [] -> other_modules
  | _ -> (
    let open TermLib.FeatureSet in
    match TransSys.get_logic sys with
    | `Inferred fs when mem BV fs -> (
      let signed_widths = InputSystem.get_bv_sizes in_sys in
      let unsigned_widths = InputSystem.get_ubv_sizes in_sys in
      let other_modules =
        let inv_gen_os_modules = 
          List.map (fun width -> `INVGENBVOS width) (ISys.IntSet.elements signed_widths) @
          List.map (fun width -> `INVGENUBVOS width) (ISys.IntSet.elements unsigned_widths)
        in
        if (List.mem `INVGENMACHOS invgenmach_modules) then
          inv_gen_os_modules @ other_modules
        else
          other_modules
        in
        let inv_gen_modules = 
          List.map (fun width -> `INVGENBV width) (ISys.IntSet.elements signed_widths) @
          List.map (fun width -> `INVGENUBV width) (ISys.IntSet.elements unsigned_widths)
        in
        let other_modules =
        if (List.mem `INVGENMACH invgenmach_modules) then
          inv_gen_modules @ other_modules
        else
          other_modules
       in
       other_modules
    )
    | _ -> other_modules
  )

(* Drop the integer (resp. real) invariant generators when the system holds no
   integer (resp. real) term their candidate miner can relate to another one.
   Machine integers are handled separately by [process_invgen_mach_modules].

   The logic answers the cheap half of the question -- no [IA] anywhere means
   nothing to mine -- and the miner the exact half, which the logic cannot:
   [IA] also stands for enumerations, which the integer rules skip, and for
   bare numerals, which give the miner constants and nothing to relate them
   to. *)
let process_invgen_arith_modules: TSys.t -> kind_module list -> kind_module list
= fun sys modules ->
  let logic_has feature =
    match TSys.get_logic sys with
    | `Inferred fs -> TermLib.FeatureSet.mem feature fs
    (* Not reached: the logic of a system is always inferred *)
    | _ -> true
  in
  (* One question per domain, not one per module: the one state and two state
     generators of a domain stand or fall together, and the miner walks the
     init and trans of every subsystem to answer. *)
  let mineable_int =
    lazy (logic_has TermLib.IA && InvGenMiner.has_mineable_int_terms sys)
  in
  let mineable_real =
    lazy (logic_has TermLib.RA && InvGenMiner.has_mineable_real_terms sys)
  in
  modules |> List.filter (
    function
    | `INVGENINT | `INVGENINTOS -> Lazy.force mineable_int
    | `INVGENREAL | `INVGENREALOS -> Lazy.force mineable_real
    | _ -> true
  )

 (* Add BMCSKIP engine if BMC is enabled and there is at least one reachability
    query with a lower bound *)
let process_bmc_modules sys (modules: Lib.kind_module list) : Lib.kind_module list =
  if List.mem `BMC modules then (
    let has_lb_queries = (TSys.props_list_of_bound_skip sys Numeral.zero <> []) in 
    if has_lb_queries && not (List.mem `BMCSKIP modules) then `BMCSKIP :: modules
    else modules
  )
  else modules

let process_ic3_modules (modules: Lib.kind_module list) : Lib.kind_module list =
  if List.mem `IC3 modules then
    let _, other_modules = modules |> List.partition (
      function `IC3 | `IC3QE | `IC3IA -> true | _ -> false)
    in
    `IC3QE :: `IC3IA :: other_modules
  else
    modules

(** Performs an analysis. *)
(* The parameter and system the engines of the analysis under way ran on
   last, when a recursive function was unrolled further (see [analyze]),
   and the properties the recursive functions as they are falsify (see
   [RecUnrolling.check_abstractions]) *)
let latest_param_and_sys = ref None

let analyze msg_setup save_results ignore_props stop_if_falsified slice_to_prop modules in_sys param sys =
  Stat.start_timer Stat.analysis_time ;

  ( if TSys.has_real_property sys |> not && not ignore_props then
      let node_name =
        ISys.get_node_user_name in_sys (TSys.scope_of_trans_sys sys)
      in
      KEvent.log L_note
        "System %a has no property, skipping verification step."
        (LustreIdent.pp_print_ident true) node_name
    else
      let props = TSys.props_list_of_bound sys Num.zero in
      (* Issue analysis start notification. *)
      KEvent.log_analysis_start in_sys sys param ;
      (* Debug output system. *)
      Debug.parse "%a" TSys.pp_print_trans_sys sys ;
      (* Issue number of properties. *)
      List.length props |> KEvent.log L_info "%d properties." ;

      KEvent.log L_debug "Starting child processes." ;

      RecUnrolling.reset () ;

      (* Runs the engines on [sys]. When a counterexample reaches a
         recursive call past the unrollings of its function, whose outputs
         are unconstrained, the function is unrolled further, the system is
         built again, and the engines are run again on it, with what they
         had established carried over (see [RecUnrolling]). Returns the
         parameter and the system the engines ran on last. *)
      let rec run_engines param sys =
        (* Not the analyses that post-analyses run (IVC, MCS...) *)
        if save_results then engines_run_on := Some (param, sys) ;
        RecUnrolling.start_round sys ;
        FiniteSets.start_round () ;

        (* Get rid of messages from the previous analysis. *)
        KEvent.purge_im msg_setup ;

        let modules = process_invgen_mach_modules sys in_sys modules in
        let modules = process_invgen_arith_modules sys modules in
        (* Add BMCSKIP engine if BMC is enabled and there is at least one
           reachability query with a lower bound *)
        let modules = process_bmc_modules sys modules in
        let modules = process_ic3_modules modules in

        let to_run, pending = create_processes slice_to_prop modules sys in

        (* Register the mailboxes of all child processes before spawning
           any of them, so that no engine misses the messages of an
           earlier-spawned sibling. *)
        let prepared =
          to_run |> List.map (prepare_process sys msg_setup)
        in

        (* Start all child processes. *)
        prepared |> List.iter (spawn_process in_sys param) ;

        (* Running supervisor. *)
        InvarManager.main
          (run_process in_sys param sys msg_setup)
          pending
          ignore_props stop_if_falsified child_pids in_sys param sys ;

        let requested = RecUnrolling.requested () in
        let finite = FiniteSets.requested () in

        (* Killing kids when supervisor's done. The summary of the
           properties is printed on the way, and only once the engines ran
           for the last time. *)
        (if requested = [] && not finite then Some sys else None)
        |> slaughter_kids `Supervisor ;

        match requested with
        | [] when not finite -> param, sys
        | functions ->
          (* A counterexample may rely on an infinite set or map: the
             systems of the top system have the finiteness constraints of
             their containers from now on (see [FiniteSets]) *)
          ( if finite then (
              let { Anal.top } = Anal.info_of_param param in
              FiniteSets.enable top ;
              KEvent.log L_info
                "@[<hov>A counterexample may rely on an infinite set or \
                 map: applying the finiteness constraints of the sets and \
                 maps of %a.@]"
                (KEvent.pp_print_user_node_name in_sys) top ) ) ;
          (* A fresh uid: the symbols and state variables of a system are
             named after the uid of its analysis, and the system is built
             again *)
          let param' =
            Anal.map_info (fun ({ Anal.unrollings } as info) ->
              { info with
                Anal.uid = Anal.get_uid () ;
                Anal.unrollings =
                  List.fold_left
                    (fun unrollings f ->
                       Scope.Map.add f (RecUnrolling.depth param f + 1) unrollings)
                    unrollings functions }) param
          in
          if functions <> [] then KEvent.log L_info
            "@[<hov>Unrolling %a further (%a).@]"
            (pp_print_list (KEvent.pp_print_user_node_name in_sys) ", ")
            functions
            (pp_print_list
               (fun fmt f ->
                  Format.fprintf fmt "%a: %d"
                    (KEvent.pp_print_user_node_name in_sys) f
                    (RecUnrolling.depth param' f))
               ", ")
            functions ;
          let sys', _ = ISys.trans_sys_of_analysis in_sys param' in
          TSys.transfer_results ~from:sys ~into:sys' ;
          (* Cached invariants over the variables of the new unrollings fit
             only the new system. Loaded after the transfer, which matches
             properties by name, so that the statuses of the candidates of
             [sys] are never given to different candidates of [sys'] *)
          let sys' =
            if Flags.read_invs () then LoadInvs.load_cached_invariants sys' param'
            else sys'
          in
          run_engines param' sys'
      in

      let param, sys = run_engines param sys in
      let genuine = RecUnrolling.genuine_properties () in
      let learned = RecUnrolling.learned_facts () in
      (* The solver of the last round, if any, is not needed anymore *)
      RecUnrolling.reset () ;
      latest_param_and_sys := Some (param, sys, genuine, learned)
  ) ;

  let param, sys, genuine, learned =
    match !latest_param_and_sys with
    | Some (param, sys, genuine, learned) -> param, sys, genuine, learned
    | None -> param, sys, [], []
  in
  latest_param_and_sys := None ;

  let result =
    Stat.get_float Stat.analysis_time
    |> Anal.mk_result ~genuine ~learned param sys
  in

  if not ignore_props && save_results then (
    let results = Anal.results_add result !all_results in
    all_results := results
  ) ;

  (* Issue analysis end notification. *)
  KEvent.log_analysis_end () ;
  (* Issue analysis outcome. *)
  KEvent.log L_info "Result: %a" (Analysis.pp_print_result (KEvent.pp_print_user_node_name in_sys)) result


let handle_exception process e =
  (* Get backtrace now, Printf changes it *)
  let backtrace = Printexc.get_raw_backtrace () in

  (* What follows is the exit, see [on_exit] *)
  Lib.tolerate_closed_output () ;

  if Printexc.backtrace_status () then
    KEvent.log L_fatal "Caught %s in %a.@\nBacktrace:@\n%a"
      (Printexc.to_string e)
      pp_print_kind_module process
      print_backtrace backtrace

(* The evaluator of recursive functions at concrete arguments that the
   Lustre transition systems are built with (see
   [LustreTransSys.set_mk_evaluator]) *)
let mk_evaluator ~logic ~timeout_ms define =
  let evaluator =
    FunEval.create ~logic ~timeout_ms (fun solver ->
      define
        ~declare_sort:(SMTSolver.declare_sort solver)
        ~declare_fun:(SMTSolver.declare_fun solver)
        ~define_rec:(SMTSolver.define_funs_rec solver)
        ~assert_term:(SMTSolver.assert_term solver))
  in
  { LustreTransSys.evaluate =
      (fun uf args ->
         match FunEval.evaluate evaluator uf args with
         | `Value v -> Some v
         | `Not_unique | `Unknown -> None) ;
    LustreTransSys.delete = (fun () -> FunEval.delete evaluator) }

(** Runs the analyses produced by the strategy module. *)
let run in_sys =

  LustreTransSys.set_mk_evaluator mk_evaluator ;

  (* Who's active? *)
  match Flags.enabled () with

  (* Nothing's active. *)
  | [] ->
    KEvent.log L_fatal "Need at least one Kind 2 module active." ;
    KEvent.terminate_log () ;
    exit ExitCodes.error

  (* Only the interpreter is active. *)
  | [m] when m = `Interpreter -> (
    (* Set module currently running. *)
    KEvent.set_module m ;
    try (
      let param = ISys.interpreter_param in_sys in
      (* Build trans sys and slicing info. *)
      let sys, _ =
        ISys.trans_sys_of_analysis
          ~preserve_sig:true ~slice_nodes:`Off in_sys param
      in
      (* Run interpreter. *)
      Interpreter.main (
        Flags.Interpreter.input_file ()
      ) in_sys param sys ;
      (* Ignore SIGALRM from now on *)
      Signals.ignore_sigalrm () ;
      (* Cleanup before exiting process *)
      on_exit_child m Exit
    )
    with e -> on_exit_child m e
  )

  | [m] when m = `CMonitor -> (
    (* Set module currently running. *)
    KEvent.set_module m ;
    try (
      let param = ISys.monitor_param in_sys in
      (* Build trans sys and slicing info. *)
      let sys, in_sys = 
        ISys.trans_sys_of_analysis
          ~preserve_sig:true ~slice_nodes:`Off in_sys param
      in

      (* Run interpreter. *)
      (Interpreter.main ~contract_monitor:true (
        Flags.ContractMonitor.input_file ()
      )) in_sys param sys ;
      (* Ignore SIGALRM from now on *)
      Signals.ignore_sigalrm () ;
      (* Cleanup before exiting process *)
      on_exit_child m Exit
    )
    with e -> on_exit_child m e
  )
  (* Some modules, including the interpreter. *)
  | modules when List.mem `Interpreter modules ->
    KEvent.log L_fatal "Cannot run the interpreter with other processes." ;
    KEvent.terminate_log () ;
    exit ExitCodes.error

  (* Only the contract checker is active.*)
  | [m] when m = `CONTRACTCK -> (

    let check_solver_is_supported () =
      match Flags.Smt.solver () with
      | `Z3_SMTLIB | `cvc5_SMTLIB -> ()
      | _ -> (
        KEvent.log L_fatal "Contract checking requires Z3 or cvc5." ;
        KEvent.terminate_log () ;
        exit ExitCodes.unsupported_solver
      )
    in

    check_solver_is_supported () ;

    let satisfy_input_requirements in_sys param =
      (* Required for correct computation of assumption variables and term partition.
         It also avoids classifying a contract realizable or satisfiable when
         existence of a value for a (underspecified) output of a called node depends on
         values beyond the node's interface.
      *)
      let top = (Analysis.info_of_param param).top in
      let model_contains_assert =
        ISys.retrieve_lustre_nodes_of_scope in_sys top
        |> List.exists
          (fun { LustreNode.asserts } -> asserts <> [])
      in
      if model_contains_assert then (
        KEvent.log L_warn "Calls to nodes with asserts are not supported." ;
        false
      )
      else if ISys.contain_partially_defined_system in_sys top then (
        KEvent.log L_warn
          "Calls to nodes with partially defined outputs are not supported." ;
        false
      )
      else if ISys.contain_call_applied_to_quant_vars in_sys top then (
        KEvent.log L_warn
          "Calls to functions applied to quantified variables are not \
           supported." ;
        false
      )
      else if Analysis.no_system_is_abstract ~include_top:false param then (
        true
      )
      else (
        KEvent.log L_warn "Calls to imported nodes are not supported." ;
        false
      )
    in

    (* If Z3 is used for contract checking, use qe-light strategy *)
    Flags.Smt.set_z3_qe_light true ;

    try (
      let msg_setup = KEvent.setup () in
      KEvent.set_module `CONTRACTCK ;
      KEvent.run_im msg_setup ;
      KEvent.log L_debug "Messaging initialized in Contract Check." ;

      match ISys.contract_check_params in_sys with
      | [] -> KEvent.log L_note "No imported nodes/functions or lemmas found, skipping contract checking."
      | params -> (
        Flags.Arrays.set_smt true ; (* Uninterpreted functions are not supported *)
        params |> List.iter (fun (param, has_contract) ->
          let scope = (Analysis.info_of_param param).top in
          (* Build trans sys and slicing info. *)
          let sys, _ =
            ISys.trans_sys_of_analysis
              ~add_functional_constraints:false in_sys param
          in
          (*Format.printf "TS:@.%a@." (TSys.pp_print_subsystems true) sys;*)
          KEvent.log_contractck_analysis_start in_sys scope ;
          Stat.start_timer Stat.analysis_time ;
          let start = Unix.gettimeofday () in
          let result =
            if not has_contract then
              Realizability.Realizable Term.t_true
            else
              if satisfy_input_requirements in_sys param then
                match ContractChecker.check_contract_realizability in_sys sys with
                (* A function is applied pointwise: a contract with state
                   that a reactive component realizes may not be realized
                   by a function *)
                | Realizability.Realizable _ as result
                  when FunctionRealizability.applies in_sys param -> (
                  KEvent.log L_note
                    "Checking whether a function realizes the contract..." ;
                  let function_result =
                    FunctionRealizability.check
                      (analyze msg_setup false false false) in_sys param
                  in
                  (* The analyses of the check restart the timer: the time
                     of the contract check is the time since its start *)
                  Stat.start_timer Stat.analysis_time ;
                  Stat.set_float
                    (Unix.gettimeofday () -. start) Stat.analysis_time ;
                  match function_result with
                  | FunctionRealizability.Realizable witness ->
                    KEvent.log L_note
                      "@[<v>The contract is realized by the function:@,%a@]"
                      (FunctionRealizability.pp_print_witness in_sys sys)
                      witness ;
                    result
                  | FunctionRealizability.Unrealizable traces ->
                    Realizability.unrealizable_function traces
                  | FunctionRealizability.Unknown ->
                    KEvent.log L_warn
                      "The contract is realizable by a node, but it could \
                       not be determined whether a function realizes it." ;
                    Realizability.Unknown
                )
                | result -> result
              else
                Realizability.Unknown
          in

          realizability_results := result :: !realizability_results ;

          (
            try
              Log.log_result
                (ContractChecker.pp_print_realizability_result_pt
                  (analyze msg_setup false false false) in_sys param sys)
                (ContractChecker.pp_print_realizability_result_xml
                  (analyze msg_setup false false false) in_sys param sys)
                (ContractChecker.pp_print_realizability_result_json
                  (analyze msg_setup false false false) in_sys param sys)
                result
            with Realizability.Trace_or_conflict_computation_failed msg ->
              KEvent.log L_warn "%s" msg
          ) ;
          
          Stat.start_timer Stat.analysis_time ;
          (match result with
          | Unrealizable _ -> (
            if Flags.Contracts.check_contract_is_sat () then (
              KEvent.log L_note "Checking satisfiability of contract..." ;
              let result =
                ContractChecker.check_contract_satisfiability sys
              in
              Log.log_result
                (ContractChecker.pp_print_satisfiability_result_pt in_sys param)
                ContractChecker.pp_print_satisfiability_result_xml
                ContractChecker.pp_print_satisfiability_result_json
                result ;
            )
          )
          | _ -> ()) ;

          KEvent.log_analysis_end ()
        )
      ) ;

      post_clean_exit_realiz_results in_sys `CONTRACTCK Exit
    ) with
    | TimeoutWall -> on_exit_realiz_results in_sys `CONTRACTCK TimeoutWall
    | e -> (
      handle_exception `CONTRACTCK e;
      on_exit_realiz_results in_sys `CONTRACTCK e
    )
  )

  (* Some modules, including the contract checker. *)
  | modules when List.mem `CONTRACTCK modules ->
    KEvent.log L_fatal "Cannot run the contract checker with other processes." ;
    KEvent.terminate_log () ;
    exit ExitCodes.error

  (* MCS is active. *)
  | modules when List.mem `MCS modules -> (

    try (
      let msg_setup = KEvent.setup () in
      KEvent.set_module `Supervisor ;
      KEvent.run_im msg_setup ;
      KEvent.log L_debug "Messaging initialized in supervisor." ;

      KEvent.set_module `MCS ;
      let params = ISys.mcs_params in_sys in
      let run_mcs param =
        (* Build trans sys and slicing info. *)
        let sys, _ =
          ISys.trans_sys_of_analysis
            (*~preserve_sig:true ~slice_nodes:false*) in_sys param
        in
        KEvent.log_analysis_start in_sys sys param ;
        Stat.start_timer Stat.analysis_time ;
        
        PostAnalysis.run_mcs_post_analysis in_sys param
          (analyze msg_setup false) sys |> ignore ;

        KEvent.log_analysis_end ()
      in
      (match params with
       | [] -> (KEvent.log L_note "No analyzable nodes found, skipping MCS analysis.")
       | _ -> List.iter run_mcs params
      ) ;
      post_clean_exit_success `Supervisor Exit
    ) with
    | TimeoutWall -> on_exit_success `Supervisor TimeoutWall
    | e -> (
      handle_exception `Supervisor e ;
      on_exit_success `Supervisor e
    )
  ) 

  | modules when InputSystem.is_moxi_input in_sys -> (

    let checks = ISys.moxi_checks in_sys in
    let build param = fst (ISys.trans_sys_of_analysis in_sys param) in
    (* The checks not answered yet, for the responses to give when time
       runs out. The system of an analysis is the same every time it is
       built, with what the engines established. *)
    let pending = ref checks in
    let print_results (check, params) =
      MoxiResults.pp_print_results check (List.map build params)
    in
    (* Out of time, every check still gets its response: the one being
       analyzed with what the engines established, and the others with every
       query unknown. Printed by [on_exit], once the engines are stopped and
       under its watchdog. *)
    let respond_to_pending () = List.iter print_results !pending in

    try (
      let msg_setup = KEvent.setup () in
      KEvent.set_module `Supervisor ;
      KEvent.run_im msg_setup ;
      Flags.Arrays.set_smt true ;
      (* Array values are read whole, and printed as SMT-LIB terms *)
      Flags.Arrays.set_read_whole true ;

      let run_system param =
        let sys = build param in
        KEvent.log_analysis_start in_sys sys param ;
        Stat.start_timer Stat.analysis_time ;
        
        (* Analyze... *)
        analyze msg_setup false false false true modules in_sys param sys ;

        KEvent.log_analysis_end ()
      in
      let run_check ((_, params) as check) =
        List.iter run_system params ;

        (* Print results, with the timer disarmed, so that the response is
           not cut short; the timer is armed again for the time left, which
           raises [TimeoutWall] at once if none is *)
        Signals.unset_timeout () ;
        print_results check ;
        pending := List.tl !pending ;
        Signals.set_sigalrm_timeout_from_flag ()
      in
      (match checks with
       | [] -> (KEvent.log L_note "No system checks found.")
       | _ -> List.iter run_check checks
      ) ;
      
      post_clean_exit_success `Supervisor Exit
    ) with
    | TimeoutWall ->
      on_exit_success ~results:respond_to_pending `Supervisor TimeoutWall
    | e -> (
      handle_exception `Supervisor e ;
      on_exit_success `Supervisor e
    ) 
  )
  (* Some analysis modules. *)
  (* Some modules, not including the interpreter. *)
  | modules ->

    KEvent.log L_info
      "@[<hov>Running in parallel mode: @[<v>- %a@]@]"
      (pp_print_list pp_print_kind_module "@ - ")
      modules ;
    (* Setup messaging. *)
    let msg_setup = KEvent.setup () in

    (* Runs the next analysis, if any. *)
    let rec loop ac () =
      match ISys.next_analysis_of_strategy in_sys !all_results with
      
      | Some param ->
        (* Format.printf "param: %a@.@." (Analysis.pp_print_param true) param ; *)
        (* Build trans sys and slicing info. *)
        let sys, _ (* in_sys_sliced *) =
          ISys.trans_sys_of_analysis in_sys param
        in

        let sys =
          if Flags.read_invs () then LoadInvs.load_cached_invariants sys param
          else sys
        in

        (* Format.printf "%a" (TSys.pp_print_subsystems true) sys; *)

        (* Should we run post analysis treatment? *)
        ( match !latest_trans_sys with
          | Some old when TSys.equal_scope old sys |> not ->
            PostAnalysis.run in_sys (TSys.scope_of_trans_sys old) (
              analyze msg_setup false
            ) !all_results ;
            engines_run_on := None
          | _ -> ()
        ) ;

        (* Update analysis iteration counter (for smt tracing) *)
        let ac =
          match !latest_trans_sys with
          | Some old when TSys.equal_scope old sys -> ac + 1
          | _ -> 1
        in
        let subdir =
          let top = (Analysis.info_of_param param).top in
          Format.asprintf "%a.%d"
            (LustreIdent.pp_print_ident true)
            (LustreIdent.of_scope top) ac
        in
        Flags.Smt.set_trace_subdir subdir;

        latest_trans_sys := Some sys ;
        (* Analyze... *)
        analyze msg_setup true false false true modules in_sys param sys ;
        (* ...and loop. *)
        loop ac ()

      | None -> (
        ( match !latest_trans_sys with
          | Some sys -> PostAnalysis.run in_sys (TSys.scope_of_trans_sys sys) (
            analyze msg_setup false
          ) !all_results
          | _ -> ()
        ) ;
        engines_run_on := None ;
        latest_trans_sys := None
      )
    in

    (* Set module currently running *)
    KEvent.set_module `Supervisor ;
    (* Take the supervisor role for messaging. *)
    KEvent.run_im msg_setup ;
    KEvent.log L_debug "Messaging initialized in supervisor." ;

    try (
      (* Run everything. *)
      loop 1 () ;

      (* Reset smt_trace subdirectory name *)
      Flags.Smt.set_trace_subdir "";

      if Analysis.results_is_empty (!all_results) &&
         InputSystem.analyzable_subsystems in_sys = []
      then
        KEvent.log L_note "No analyzable nodes found, skipping analysis." ;

      let results =
        ! all_results |> Analysis.results_clean
      in

      (* Producing a list of the last results for each system, in topological
      order. *)
      in_sys |> ISys.ordered_scopes_of
      |> List.fold_left (fun l sys ->
        try (
          match Analysis.results_find sys results with
          | last :: _ -> last :: l
          | [] ->
            let node_name = InputSystem.get_node_user_name in_sys sys in
            Format.asprintf "Unreachable: no results at all for system @{<blue>%a@}."
              (LustreIdent.pp_print_ident true) node_name
            |> failwith
        ) with
        | Not_found -> l
        | Failure s ->
          KEvent.log L_fatal "Failure: %s" s ;
          l
        | e ->
          KEvent.log L_fatal "%s" (Printexc.to_string e) ;
          l
      ) []
      (* Logging the end of the run. *)
      |> KEvent.log_run_end in_sys ;

      post_clean_exit_safety_results in_sys `Supervisor Exit

    ) with
    | TimeoutWall ->
      (* The post-analysis of the node under way did not run *)
      PostAnalysis.cache_invariants_at_timeout !engines_run_on !all_results ;
      on_exit_safety_results in_sys `Supervisor TimeoutWall
    | e -> (
      handle_exception `Supervisor e;
      on_exit_safety_results in_sys `Supervisor e
    )

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
