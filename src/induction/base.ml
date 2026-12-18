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

open Lib
open Actlit

(* Raised when the unrolling alone is unsat (with the bound). *)
exception UnsatUnrollingExc of int

(* Output statistics *)
let print_stats () = 

  KEvent.stat 
    [Stat.misc_stats_title, Stat.misc_stats;
     Stat.bmc_stats_title, Stat.bmc_stats;
     Stat.smt_stats_title, Stat.smt_stats]

(* Clean up before exit *)
let on_exit _ =

  (* Stop all timers. *)
  Stat.bmc_stop_timers ();
  Stat.smt_stop_timers ();

  (* Output statistics *)
  print_stats ()

(* Returns true if the property is not falsified or valid. *)
let shall_keep trans (s,_) =
  match TransSys.get_prop_status trans s with
  | Property.PropInvariant _
  | Property.PropFalse _ -> false
  | _ -> true

(* Check-sat and splits properties..

   The functional congruence instances are evaluated in the model rather
   than asserted. Their conjunction is one term, hence one query, and when
   it holds the counterexample already satisfies determinism: it is genuine
   and nothing is asserted at all. Only when it fails are the instances
   evaluated one by one, to assert exactly those the counterexample
   violates (see [TransSys.fn_congruence_instances]). *)
let rec split trans solver k to_split actlit congruence congruence_holds =

  (* Function to run if sat. *)
  let if_sat s fn_congruence_values =

    match
      List.exists (fun (_, v) -> Term.equal v Term.t_false)
        fn_congruence_values
    with
    | true ->
      (* Determinism is violated somewhere: ask which instances, so that
         only those are asserted *)
      `Refine (
        SMTSolver.get_term_values s congruence
        |> List.filter_map (fun (i, v) ->
             if Term.equal v Term.t_false then Some i else None)
      )
    | false -> `Split (

    (* Get the full model, for the counterexample. An array too large to
       read is left out of it: it is only reported. *)
    let model =
      SMTSolver.get_var_values
        ~array_limit:(`Omit SMTSolver.max_array_elements)
        ~applications:(TransSys.applications_of_bounds trans Numeral.zero k)
        solver
        (TransSys.get_state_var_bounds trans)
        (TransSys.vars_of_bounds trans Numeral.zero k)
    in
    
    (* Extract counterexample from model *)
    let cex =
      Model.path_from_model (TransSys.state_vars trans) model k
    in

    (* The values of the properties at [k], from the solver rather than
       from the model, which may leave out the arrays they read *)
    let values =
      SMTSolver.get_term_values_at_once solver
        (List.map (fun (_, term) -> Term.bump_state k term) to_split)
    in
    let holds (_, term) =
      Term.equal (List.assq (Term.bump_state k term) values) Term.t_true
    in
    (* Splitting properties. *)
    let new_to_split, new_falsifiable = List.partition holds to_split in
    (* Building result. *)
    Some (new_to_split, (new_falsifiable, cex))
    )
  in

  (* Function to run if unsat. *)
  let if_unsat _ =
    `Split None
  in

  Format.asprintf
    "Looking for falsification at %a."
    Numeral.pp_print_numeral k
  |> SMTSolver.trace_comment solver ;

  (* Check sat assuming with actlits. *)
  match
    SMTSolver.check_sat_assuming_and_get_term_values
      solver if_sat if_unsat [actlit]
      congruence_holds
  with
  | `Split res -> res
  | `Refine spurious ->
    (* The counterexample violates determinism of a function over
       containers; rule it out and look again *)
    SMTSolver.trace_comment solver
      "Asserting the functional congruence instances the counterexample \
       violates." ;
    List.iter (SMTSolver.assert_term solver) spurious ;
    split trans solver k to_split actlit congruence congruence_holds

(* Splits its input list of properties between those that can be
   falsified and those that cannot after asserting the actlit
   implications, and returns the latter. [on_falsified] is applied to each
   set of properties the solver falsifies together, with their
   counterexample, as soon as it is found: a later query at the same bound
   may take arbitrarily long, and a falsified property stays falsified
   whatever its answer. *)
let split_closure ~on_falsified trans solver k to_split =
  (* Built once for the bound: the same instances serve every split *)
  let congruence = TransSys.fn_congruence_instances trans k in
  (* Asked as a single question: the solver is queried for one term value at
     a time, so evaluating them one by one would cost a round trip each *)
  let congruence_holds =
    if congruence = [] then [] else [Term.mk_and congruence]
  in

  let rec loop list =
    (* Building negative term. *)
    let term =
      list |> List.map (fun pair -> snd pair)
      |> Term.mk_and |> Term.mk_not |> Term.bump_state k
    in
    (* Getting actlit for it. *)
    let actlit = fresh_actlit () in
    (* Declaring actlit. *)
    actlit |> SMTSolver.declare_fun solver ;
    let actlit = term_of_actlit actlit in
    (* Deactivation function. *)
    let deactivate () =
      actlit |> Term.mk_not |> SMTSolver.assert_term solver
    in
    (* Asserting implication. *)
    Term.mk_implies [ actlit ; term ]
    |> SMTSolver.assert_term solver ;
    (* Splitting. *)
    match split trans solver k list actlit congruence congruence_holds with
    | None ->
      deactivate () ;
      list
    | Some (new_list, new_falsifiable) ->
      deactivate () ;
      on_falsified new_falsifiable ;
      if new_list = [] then [] else loop new_list
  in

  loop to_split

(* Find out which reachability query has the lowest lower bound (for the purpose
   of skipping steps) *)
let lowest_lower_bound trans unknowns =
  List.map
    (fun (prop_name, _) ->
      match TransSys.get_prop_kind trans prop_name with
      | Reachable Some (From b)
      | Reachable Some (At b)
      | Reachable Some (FromWithin (b, _)) -> b
      | _ -> assert false
    )
    unknowns
  |> Lib.list_min

let skip_steps_next trans solver k unknowns = 
  let step = ref k in
  let llb =
    Numeral.of_int (lowest_lower_bound trans unknowns)
  in
  while Numeral.(!step < llb) do
    step := Numeral.succ !step;

    (* Declaring unrolled vars at k+1. *)
    TransSys.declare_vars_of_bounds
    trans (SMTSolver.declare_fun solver) !step !step ;

    (* Asserting transition relation for next iteration. *)
    TransSys.trans_of_bound (Some (SMTSolver.declare_fun solver)) trans !step
    |> SMTSolver.assert_term solver ;


    (* Assert the value of the counter at each timestep *)
    match TransSys.get_ctr trans with
      | Some ctr ->
        SMTSolver.assert_term solver (Term.mk_eq [Term.mk_var (Var.mk_state_var_instance ctr !step); Term.mk_num !step]);
      | None -> ();
    done;
  !step

(* Performs the next check after updating its context with new
   invariants and falsified properties. Assumes the solver is
   in the following state:

   prop@i
     for all 0 <= i <= k-2 and prop      in 'unknowns';

   invariant@i
     for all 0 <= i <= k and invariant in 'invariants';

   T[i-1,i]
     for all 1 <= i <= k.

   Note that the transition relation for the current iteration is
   already asserted. *)
let rec next (input_sys, aparam, trans, solver, k, unknowns, skip) =
  (* Getting new invariants and updating transition system. *)
  let new_invs =
    (* Receiving messages. *)
    KEvent.recv ()
    (* Updating transition system. *)
    |> KEvent.update_trans_sys input_sys aparam trans
    (* Extracting one- and two-state invariants. *)
    |> fst
  in

  if
    (new_invs |> fst |> Term.TermSet.is_empty |> not) ||
    (new_invs |> snd |> Term.TermSet.is_empty |> not)
  then
    (* Assert new invariants up to [k-1]. *)
    Unroller.assert_new_invs_to solver k new_invs ;

  (* Assert all invariants, including new ones, at [k]. *)
  let all_invs =
    TransSys.invars_of_bound
      ~one_state_only:Numeral.(equal k zero) trans k
    |> Term.mk_and
  in
  if (all_invs != Term.t_true) then
    SMTSolver.assert_term solver all_invs;

  (* Cleaning unknowns by removing invariants and falsifieds. *)
  let nu_unknowns = unknowns |> List.filter (shall_keep trans) in
  match nu_unknowns with
  | [] -> ()

  | _ ->
    let k = if skip then skip_steps_next trans solver k nu_unknowns else k in
    let k_int = Numeral.to_int k in

    (* Notifying framework of our progress. *)
    Stat.set k_int Stat.bmc_k ;
    KEvent.progress k_int ;
    Stat.update_time Stat.bmc_total_time ;

    (* Asserting implications if k > 0. *)
    if Numeral.(k > zero) then
      nu_unknowns
      (* If we're skipping steps, we don't need to assert that the property
         held in the previous step *)
      |> List.filter (fun (name, _) -> match TransSys.get_prop_kind trans name with
        | Reachable Some (From b)
        | Reachable Some (At b) -> b < k_int
        | Reachable Some (FromWithin (b, _))-> b < k_int
        | _ -> true
      ) 
      |> List.map (fun (_, term) -> Term.bump_state Numeral.(k-one) term)
      |> Term.mk_and |> SMTSolver.assert_term solver ;

    (* Filtering properties which are not known to be k-true at this step. *)
    let unknowns_at_k, k_true =
      nu_unknowns |> List.partition (
        fun (name,_) -> match TransSys.get_prop_status trans name with
        | Property.PropKTrue k -> k_int > k 
        | _ -> true
      )
    in
    let unfalsifiable =
      match unknowns_at_k with
      | [] ->
        KEvent.log
          L_info
          "BMC @[<v>at k = %i@,\
                    skipping@]"
          k_int ;
        nu_unknowns

      | _ ->
        (* Output current progress. *)
        KEvent.log
          L_info
          "BMC @[<v>at k = %i@,\
                    %i properties.@]"
          k_int (List.length unknowns_at_k) ;

        Format.asprintf
          "%a unrolling satisfiability check."
          Numeral.pp_print_numeral k
        |> SMTSolver.trace_comment solver ;

        if Flags.BmcKind.check_unroll () then ( 
          if SMTSolver.check_sat solver |> not then (
            KEvent.log
              L_warn
              "BMC @[<v>Unrolling of the system is unsat at %a, \
              the system has no more reachable states.@]"
              Numeral.pp_print_numeral k ;
            raise (UnsatUnrollingExc (Numeral.to_int k))
          )
        ) ;

        (* Broadcasting falsified properties, as soon as they are found. *)
        let on_falsified (p, cex) =
          List.iter
            ( fun (s,_) ->
              KEvent.prop_status
                (Property.PropFalse (Model.trace_of_path cex))
                input_sys
                aparam
                trans
                s)
            p
        in

        (* Splitting. *)
        let unfalsifiable =
          split_closure ~on_falsified trans solver k unknowns_at_k
        in

        
        unfalsifiable |> List.iter ( fun (s, _) ->
          match TransSys.get_prop_kind trans s with
            (* Broadcast reachability queries as invariant (unreachable) if they reach upper bound. *)
            | Reachable Some (At b)
            | Reachable Some (FromWithin (_, b))
            | Reachable Some (Within b) when b <= Numeral.to_int k ->
              KEvent.prop_status
                (Property.PropInvariant (Numeral.to_int k, (TransSys.property_of_name trans s).Property.prop_term))
                input_sys
                aparam
                trans
                s
            (* Broadcasting k-true properties. *)
            | _ ->
              KEvent.prop_status
                (Property.PropKTrue (Numeral.to_int k))
                input_sys
                aparam
                trans
                s
        ) ;

        k_true @ unfalsifiable
    in
    (* K plus one. *)
    let k_p_1 = Numeral.succ k in

    (* Declaring unrolled vars at k+1. *)
    TransSys.declare_vars_of_bounds
     trans (SMTSolver.declare_fun solver) k_p_1 k_p_1 ;
     
    (* Asserting transition relation for next iteration. *)
     TransSys.trans_of_bound (Some (SMTSolver.declare_fun solver)) trans k_p_1
    |> SMTSolver.assert_term solver ;


    (* Assert the value of the counter at each timestep *)
    (match TransSys.get_ctr trans with
    | Some ctr ->
      SMTSolver.assert_term solver (Term.mk_eq [Term.mk_var (Var.mk_state_var_instance ctr k_p_1); Term.mk_num k_p_1]);
    | None -> ()
    );

    (* Output statistics *)
    print_stats ();

    (* Int k plus one. *)
    let k_p_1_int = Numeral.to_int k_p_1 in

    (* Checking if we have reached max k. *)
    if Flags.BmcKind.max () > 0 && k_p_1_int > Flags.BmcKind.max () then
     KEvent.log
       L_info
       "BMC @[<v>reached maximal number of iterations.@]"
    else
     (* Looping. *)
     next
      (input_sys, aparam, trans, solver, k_p_1, unfalsifiable, skip)

(* Initializes the solver for the first check. *)
let init input_sys aparam trans skip =
  (* Starting the timer. *)
  Stat.start_timer Stat.bmc_total_time;

  (* Getting properties. 
     Filter for invariants or reachability queries *)
  let unknowns =
    if skip then
      (TransSys.props_list_of_bound_skip trans Numeral.zero)
    else
      (TransSys.props_list_of_bound_no_skip trans Numeral.zero)
  in

  (* Creating solver. *)
  let solver =
    SMTSolver.create_instance ~produce_models:true
      (TransSys.get_logic trans) (Flags.Smt.solver ())
  in

  (* Defining uf's and declaring variables. *)
  TransSys.define_and_declare_of_bounds
    trans
    (SMTSolver.define_fun solver)
    ~define_rec:(SMTSolver.define_funs_rec solver)
    (SMTSolver.declare_fun solver)
    (SMTSolver.declare_sort solver)
    Numeral.zero Numeral.zero ;

  TransSys.assert_global_constraints trans (SMTSolver.assert_term solver) ;

  (* Asserting init. *)
  TransSys.init_of_bound
    (Some (SMTSolver.declare_fun solver)) trans Numeral.zero
  |> SMTSolver.assert_term solver ;


  SMTSolver.trace_comment solver "Initial state satisfiability check." ;

  if Flags.BmcKind.check_unroll () then (
    if SMTSolver.check_sat solver |> not then (
      KEvent.log
        L_warn
        "BMC @[<v>Initial state is unsat, the system has no \
         reachable states.@]" ;
      raise (UnsatUnrollingExc 0)
    )
  ) ;

  let broadcast_k_true lower_bound name =
    KEvent.prop_status
    (Property.PropKTrue (lower_bound - 1))
    input_sys
    aparam
    trans
    name
  in

  
  (* Reachability queries are K-true until their lower bounds. *)
  unknowns |> List.iter (fun (name,_) -> 
    match TransSys.get_prop_kind trans name with
        | Reachable Some (From lower_bound) 
        | Reachable Some (FromWithin (lower_bound, _)) 
        | Reachable Some (At lower_bound) -> broadcast_k_true lower_bound name
        | _ -> ()
  ) ;
  
  (* Assert the value of the counter at each timestep *)
  let _ = match TransSys.get_ctr trans with
    | Some ctr ->
      SMTSolver.assert_term solver (Term.mk_eq [Term.mk_var (Var.mk_state_var_instance ctr Numeral.zero); Term.mk_num Numeral.zero]);
    | None -> ();
  in

  (* Start "next" at the correct timestep with regards to (potentially) skipping steps *)
  (input_sys, aparam, trans, solver, Numeral.zero, unknowns, skip)

(* Runs the base instance. *)
let main skip input_sys aparam trans =
  try
    init input_sys aparam trans skip |> next
  with UnsatUnrollingExc k ->
    let _, _, unknown = TransSys.get_split_properties trans in
    unknown |> List.iter (fun p ->
        let cert = k, p.Property.prop_term in
        KEvent.prop_status
          (Property.PropInvariant cert)
          input_sys aparam trans p.Property.prop_name
      )





(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)

