(* This file is part of the Kind 2 model checker.

   Copyright (c) 2015 by the Board of Trustees of the University of Iowa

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

include GenericSMTLIBDriver

(* [TransSys.declare_sorts] declares every uninterpreted sort that is
   still in the table of types, including those that no term uses any
   more, and the inferred logic does not count them. cvc5, unlike the
   other solvers, refuses a free sort symbol in a logic without UF, so
   it is given UF whenever there is a sort to declare. *)
let solver_logic = function
  | `Inferred fs when Type.get_all_abstr_types () <> [] ->
    `Inferred (TermLib.FeatureSet.add TermLib.UF fs)
  | l -> l

let string_of_logic l = GenericSMTLIBDriver.string_of_logic (solver_logic l)

let pp_print_logic fmt l = Format.pp_print_string fmt (string_of_logic l)

(* Configuration for cvc5 *)
let cmd_line
    logic
    timeout
    _ (* produce_models *) 
    _ (* produce_proofs *)
    _ (* produce_unsat_cores *)
    _ (* produce_unsat_assumptions *)
    _ (* minimize_cores *) 
    _ (* produce_interpolants *) =

  (* Path and name of cvc5 executable *)
  let cvc5_bin = Flags.Smt.cvc5_bin () in

  let common_flags =
    [|
      "--incremental";
      "--ext-rew-prep=use";    (* After cvc5 PR #9248 (247ecf1), 'use' is the best rewriting strategy for us *)
      "--mbqi";                (* Use model-based quantifier instantiation (best for sat) *)
      "--full-saturate-quant"; (* Resort to full effort techniques instead of answering
                                  unknown due to limited quantifier reasoning (best for unsat) *)
    |]
  in

  (* cvc5 may eliminate a variable defined as a quantified formula and
     then never decide the formula. Before 1.3.1, get-value then returns
     the formula itself instead of a value, so the variable is kept for
     those versions. The option is not passed to later versions, which
     compute the value: it can slow down unsat queries by orders of
     magnitude. *)
  let common_flags =
    if Flags.Smt.cvc5_keep_quantified_vars () then
      Array.append common_flags [| "--no-model-var-elim-uneval" |]
    else common_flags
  in

  (* Without bounded finite model finding for recursive functions, cvc5
     does not terminate on a satisfiable query whose context holds a
     recursive function definition, whether or not the query even applies
     the function. Every counterexample search would hang, so the option is
     added when the system defines recursive functions. It leaves the unsat
     direction as it was. *)
  let common_flags =
    match logic with
    | `Inferred l when TermLib.FeatureSet.mem TermLib.RF l ->
      Array.append common_flags [| "--fmf-fun" |]
    | _ -> common_flags
  in

  let base_cmd = [| cvc5_bin; "--lang=smt2" |] in

  (* Timeout based on Flags.timeout_wall has been disabled because
     it seems to cause performance regressions on some models... *)
  let timeout_global = None
  (*  if Flags.timeout_wall () > 0.
    then Some (Stat.remaining_timeout () +. 1.0)
    else None*)
  in
  let timeout_local =
    if timeout > 0 then Some (float_of_int timeout) else None
  in
  let timeout = Lib.min_option timeout_global timeout_local in

  let cmd =
    match timeout with
    | None -> base_cmd
    | Some timeout ->
        let timeout =
          Format.sprintf "--tlimit=%.0f" (1000.0 *. timeout |> ceil)
        in
        Array.append base_cmd [| timeout |]
  in

  (* Tune cvc5 for QF_BV problems (see cvc5 issue #9318). The logic is
     the one cvc5 is given: eager bit-blasting does not support model
     generation with uninterpreted functions, nor then with an
     uninterpreted sort. *)
  let open TermLib.FeatureSet in
  let cmd =
    match solver_logic logic with
    | `Inferred fs when (equal fs (of_list [ BV ])) -> (
      Array.append cmd [| "--bitblast=eager" |]
    )
    | _ -> cmd
  in

  Array.concat [ cmd; common_flags ]

let check_sat_limited_cmd _ =
  failwith "check-sat with timeout not implemented for cvc5"
