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

module SSet = Set.Make (String)

(* The functions whose cutoff a counterexample reached, and that are below
   the limit *)
let requested_functions = ref Scope.Set.empty

(* The instances of the recursive functions in the system the engines run
   on, and in the one before it: how fast the unrollings multiply them *)
let current_count = ref 0
let previous_count = ref 0

(* The properties whose counterexample reached the cutoff of a function at
   the limit *)
let exhausted = ref SSet.empty

(* The properties falsified by a counterexample that the recursive functions
   as they are, rather than their contracts, violate the property with: the
   counterexample executes instances of the functions that their contracts
   abstract, and does not rely on outputs the functions do not have *)
let genuine_props = ref SSet.empty

(* The functions at the limit whose cutoff a counterexample reached, and
   that were reported *)
let reported = ref Scope.Set.empty

(* The functions whose contract a counterexample relied on where no
   refinement of the function can rule it out, and that were reported (see
   [check_abstractions]) *)
let reported_abstracted = ref Scope.Set.empty

let depth param f =
  match Analysis.param_unrollings_of_scope param f with
  | Some n -> n
  | None -> 1

(* The time given to the solver for a query, in seconds *)
let query_timeout = 2

(* The time given to the solver to evaluate a function at concrete
   arguments, in milliseconds: a call is cheap to evaluate, or it is deep
   enough that the time it takes grows faster than its depth *)
let evaluation_timeout = 500

(* The time the checks of a round that leave their counterexample undecided
   may take in all, in seconds. A check may be undecidable in practice, for a function that
   is expensive to evaluate, such as Ackermann's, and every counterexample
   of a round tends to need the same evaluations: past this budget, the
   counterexamples of the round are left undecided without a check, which
   is the safe answer, rather than each costing its timeouts.

   The time it takes to start the solvers that take a limit per query, and
   to give them the system or the definitions, is not counted the first
   time each is started for the queries of a round, or of a check on a
   system of its own: it is no measure of how hard the checks are, and it
   is many times longer on a slow machine, where starting a process is
   slow, than on another. A solver started again, after it gave up on a
   query or failed, is counted, so that the restarts of a round stay within
   the budget. Counted, the first start took the budget on the first
   counterexample of a round, whichever it was, and a genuine one that came
   after it was left undecided, its property unknown, depending on the
   machine and the order in which the engines reported.

   Only the checks that leave their counterexample undecided are counted:
   they are the ones the budget is for. A check that decides its
   counterexample takes as long as its queries and evaluations, which are
   bounded each and whose values are facts for the checks that follow, and
   it is many times longer on a loaded machine than on another. Counted, a
   check that showed a counterexample spurious took the budget on a loaded
   machine, and a genuine one that came after it was left undecided. The
   checks that decide their counterexample have a budget of their own,
   [decided_budget]. *)
let round_budget = 5.

(* The time the checks of a round that decide their counterexample may take
   in all, in seconds, past which the counterexamples of the round are left
   undecided without a check as well. Each check is bounded, but a round
   can bring dozens of genuine counterexamples, or of spurious ones to
   functions at the limit of their unrollings, which are all checked; the
   budget is many times [round_budget], so that it holds on a loaded
   machine the checks that take a fraction of a second on another. The time
   it takes to start the solvers the first time is not counted, as in
   [round_budget]. *)
let decided_budget = 30.

(* The time the checks of the round that left their counterexample
   undecided took so far *)
let round_time = ref 0.

(* The time the checks of the round that decided their counterexample took
   so far *)
let decided_time = ref 0.

(* Whether the checks of the round are within their budgets *)
let within_budgets () =
  !round_time <= round_budget && !decided_time <= decided_budget

(* The time it took to start the solvers that take a limit per query the
   first time, which is not counted in [round_time] or [decided_time] *)
let startup_time = ref 0.

(* Whether the solver of the queries and the one of the evaluations were
   started for the round, or for the check on a system of its own, so that
   starting them again is counted *)
let query_solver_started = ref false
let evaluator_started = ref false

(* Leave the time [t] that starting a solver took out of the time of the
   checks, if the solver was not started before *)
let first_start started t =
  if not !started then (
    started := true ;
    startup_time := !startup_time +. t)

(* Run the check [f], and count the time it takes in [round_time] if it
   leaves the counterexample undecided, or in [decided_time] if it decides
   it, but for the time it takes to start the solvers that take a limit per
   query the first time *)
let counted f =
  let started = Unix.gettimeofday () and startup = !startup_time in
  let result = f () in
  let time = match result with
    | `Undecided -> round_time
    | `Genuine _ | `Spurious -> decided_time
  in
  time :=
    !time
    +. (Unix.gettimeofday () -. started)
    -. (!startup_time -. startup) ;
  result

(* The solver the queries of a round are put to: one per round, with the
   system declared and its initial state asserted once, and every query
   under a push and a pop. A query is a whole system to send to a solver,
   and a round can bring dozens of counterexamples at once: starting a
   solver for each took longer than the analysis itself, and on a slow
   machine longer than the wall clock timeout. A solver that takes a
   timeout per query keeps the round's queries; one that does not is
   started for every query, with its own timeout, and dies with it. *)
type round_solver = {
  solver : SMTSolver.t ;
  (* The state variables are declared up to this bound *)
  mutable declared_to : Numeral.t ;
  (* Whether the solver takes a timeout per query, and is kept for the
     round *)
  kept : bool ;
}

let round_solver : round_solver option ref = ref None

(* The values of the recursive functions at the concrete arguments the
   supervisor evaluated them at in the round, by functional symbol and
   arguments: facts about the functions, which every query of the round is
   given *)
module FactKey = struct
  type t = UfSymbol.t * Term.t list
  let equal (f, a) (g, b) =
    UfSymbol.equal_uf_symbols f g && List.equal Term.equal a b
  let hash (f, a) =
    Hashtbl.hash (UfSymbol.hash_uf_symbol f, List.map Term.hash a)
end
module Facts = Hashtbl.Make (FactKey)
let facts : Term.t Facts.t = Facts.create 64

(* The calls of the round whose function's defining equation is
   instantiated at their arguments in the round's solver, and the
   applications of the defined functions in those instances, each with
   the condition under which the instance executes it *)
let instantiated : Term.t Facts.t = Facts.create 16
let pending : (UfSymbol.t * Term.t list * Term.t) list ref = ref []

(* The values of calls whose function reads global constants, each under
   the values of the constants in the counterexample it was evaluated for:
   implications from those values to the value of the call, which hold
   whatever the counterexample of the query, and are not facts about the
   function itself *)
let conditional : Term.t list ref = ref []

(* The values of the calls evaluated by the checks of the abstractions of
   the analysis that showed a counterexample spurious (see
   [check_abstractions]) *)
let learned : Term.t Facts.t = Facts.create 16

(* The applications of the defined symbols in a term, each with the
   condition under which the term executes it: the conditions of the
   branches of the if-then-elses it is under. The let bindings the
   applications are under are substituted into their arguments and
   conditions, which are terms whose values are asked of the solver, and
   the solver knows nothing of the variables the lets bind. An application
   under a quantifier, whose arguments are not closed, is left out.

   An application on a branch the model does not take is not executed,
   and must not be evaluated: the branch that ends the recursion of a
   function applies it again on the other branch, at arguments the
   recursion never reaches, and evaluating the function there would go on
   past the end of the recursion.

   The definition of a function that is neither recursive nor imported,
   among [helpers], is given to the solver (see
   [TransSys.define_and_declare_of_bounds]), and its application is not
   evaluated: the applications it executes are those in the body of its
   definition at its arguments, as when the definitions that call it
   inlined its body. *)
let rec applications helpers definitions term =
  let definition uf =
    List.find_opt (fun (uf', _, _) -> UfSymbol.equal_uf_symbols uf uf') definitions
  in
  let defined uf = Option.is_some (definition uf) in
  let helper uf = List.exists (UfSymbol.equal_uf_symbols uf) helpers in
  (* The applications the body of a helper executes at closed arguments *)
  let of_helper uf args =
    match definition uf with
    | Some (_, formals, body) ->
      Term.apply_subst (List.combine formals args) body
      |> applications helpers definitions
      |> List.map (fun (uf, args, guard) -> (uf, args, [ guard ]))
    | None -> []
  in
  let closed t = Var.VarSet.is_empty (Term.vars_of_term t) in
  let add calls ((uf, args, guard) as call) =
    if List.exists
         (fun (uf', args', guard') ->
            FactKey.equal (uf, args) (uf', args')
            && List.equal Term.equal guard guard')
         calls
    then calls
    else call :: calls
  in
  let under cond calls =
    List.map (fun (uf, args, guard) -> (uf, args, cond :: guard)) calls
  in
  Term.eval_t ~fail_on_quantifiers:false
    (fun flat calls ->
       match flat, calls with
       | Term.T.App (s, [ cond ; _ ; _ ]), [ in_cond ; in_then ; in_else ]
         when Symbol.equal_symbols s Symbol.s_ite ->
         if closed cond then
           List.fold_left add in_cond
             (under cond in_then @ under (Term.mk_not cond) in_else)
         else
           List.fold_left add in_cond (in_then @ in_else)
       | Term.T.App (s, args), _ ->
         let calls = List.fold_left (List.fold_left add) [] calls in
         if Symbol.is_uf s && List.for_all closed args then
           let uf = Symbol.uf_of_symbol s in
           if helper uf then List.fold_left add calls (of_helper uf args)
           else if defined uf then add calls (uf, args, [])
           else calls
         else calls
       | Term.T.Const s, _
         when Symbol.is_uf s && helper (Symbol.uf_of_symbol s) ->
         of_helper (Symbol.uf_of_symbol s) []
       | _, calls -> List.concat calls)
    term
  |> List.map (fun (uf, args, guard) -> (uf, args, Term.mk_and guard))

let fact_term (uf, args) value = Term.mk_eq [ Term.mk_uf uf args ; value ]

(* The evaluator of the functions: their definitions, and nothing of the
   system but its sorts and global constants (see [FunEval]) *)
let evaluator : FunEval.t option ref = ref None

let drop_round_solver () =
  ( match !round_solver with
    | Some { solver } -> (try SMTSolver.delete_instance solver with _ -> ())
    | None -> () ) ;
  round_solver := None

let drop_evaluator () =
  Option.iter FunEval.delete !evaluator ;
  evaluator := None

let set_per_query_timeout solver =
  FunEval.set_per_query_timeout ~ms:(query_timeout * 1000) solver

(* The value of the functional symbol at the concrete arguments (see
   [FunEval.evaluate]) *)
let evaluate ?assuming sys uf args =
  let evaluator =
    match !evaluator with
    | Some evaluator -> evaluator
    | None ->
      let features =
        match TransSys.get_logic sys with
        | `Inferred features -> features
        | _ -> TermLib.FeatureSet.empty
      in
      let logic =
        `Inferred
          TermLib.FeatureSet.(
            features |> add TermLib.UF |> add TermLib.Q |> add TermLib.RF)
      in
      let e =
        FunEval.create ~logic ~timeout_ms:evaluation_timeout
          ~on_start:(first_start evaluator_started)
          (fun solver ->
          TransSys.define_check_defs sys
            ~define_rec:(SMTSolver.define_funs_rec solver)
            (SMTSolver.declare_fun solver)
            (SMTSolver.declare_sort solver))
      in
      evaluator := Some e ;
      e
  in
  FunEval.evaluate ?assuming evaluator uf args

(* The formulas that fix the variable to the value of a model: an array of
   known size to the values of its elements, a value of another array is
   left out *)
let fix_value var value =
  match value with
  | Model.Term t -> [ Term.mk_eq [ var ; t ] ]
  | Model.Lambda _ -> []
  | Model.Map m ->
    (* The indexes of an element are from the outermost array in *)
    let rec select t ty = function
      | [] -> t
      | i :: indexes ->
        select
          (Term.mk_select t
             (Model.term_of_index (Type.index_type_of_array ty) i))
          (Type.elem_type_of_array ty) indexes
    in
    let ty = Term.type_of_term var in
    (try
       Model.MIL.fold
         (fun indexes v acc ->
            (Term.mk_eq [ select var ty indexes ; v ] |> Term.convert_select)
            :: acc)
         m []
     with Invalid_argument _ -> [])

let declare_and_init solver sys k =
  TransSys.define_and_declare_of_bounds ~with_check_ufs:true sys
    (SMTSolver.define_fun solver)
    ~define_rec:(SMTSolver.define_funs_rec solver)
    (SMTSolver.declare_fun solver)
    (SMTSolver.declare_sort solver)
    Numeral.zero k ;
  TransSys.assert_global_constraints sys (SMTSolver.assert_term solver) ;
  TransSys.init_of_bound (Some (SMTSolver.declare_fun solver)) sys Numeral.zero
  |> SMTSolver.assert_term solver

(* The solver for a query on a counterexample of length [k + 1] of the
   system: the one of the round if there is one, with the state variables
   declared up to [k] if they were not, or a new one *)
let solver_for sys k =
  match !round_solver with
  | Some ({ solver ; declared_to ; kept = true } as rs) when Numeral.(declared_to < k) ->
    TransSys.declare_vars_of_bounds sys (SMTSolver.declare_fun solver)
      Numeral.(succ declared_to) k ;
    rs.declared_to <- k ;
    rs
  | Some ({ kept = true } as rs) -> rs
  | _ ->
    drop_round_solver () ;
    let started = Unix.gettimeofday () in
    let logic = TransSys.get_logic sys in
    let solver =
      SMTSolver.create_instance ~produce_models:true logic (Flags.Smt.solver ())
    in
    let kept = set_per_query_timeout solver in
    let solver =
      if kept then solver
      else (
        SMTSolver.delete_instance solver ;
        SMTSolver.create_instance ~timeout:query_timeout ~produce_models:true
          logic (Flags.Smt.solver ()))
    in
    declare_and_init solver sys k ;
    (* A solver started for every query is part of the cost of the query *)
    if kept then
      first_start query_solver_started (Unix.gettimeofday () -. started) ;
    (* The values of the functions known in the round, and the defining
       equations instantiated in it *)
    Facts.iter
      (fun call value -> SMTSolver.assert_term solver (fact_term call value))
      facts ;
    Facts.iter (fun _ equation -> SMTSolver.assert_term solver equation)
      instantiated ;
    List.iter (SMTSolver.assert_term solver) !conditional ;
    let rs = { solver ; declared_to = k ; kept } in
    round_solver := Some rs ;
    rs

let reset () =
  round_time := 0. ;
  decided_time := 0. ;
  drop_round_solver () ;
  drop_evaluator () ;
  query_solver_started := false ;
  evaluator_started := false ;
  Facts.reset facts ;
  Facts.reset instantiated ;
  pending := [] ;
  conditional := [] ;
  requested_functions := Scope.Set.empty ;
  exhausted := SSet.empty ;
  genuine_props := SSet.empty ;
  Facts.reset learned ;
  reported := Scope.Set.empty ;
  reported_abstracted := Scope.Set.empty ;
  current_count := 0 ;
  previous_count := 0

let start_round sys =
  round_time := 0. ;
  decided_time := 0. ;
  drop_round_solver () ;
  drop_evaluator () ;
  query_solver_started := false ;
  evaluator_started := false ;
  Facts.reset facts ;
  Facts.reset instantiated ;
  pending := [] ;
  conditional := [] ;
  requested_functions := Scope.Set.empty ;
  previous_count := !current_count ;
  current_count :=
    List.fold_left
      (fun n f -> n + TransSys.count_instances sys f)
      0 (TransSys.cutoff_functions sys)

(* Whether unrolling further is expected to exceed the number of instances
   allowed: the instances of the recursive functions, counted together
   since the unrolling of one multiplies the instances of the functions it
   calls, are expected to multiply as they did over the last unrolling, or
   to double when there was none yet *)
let too_many_instances () =
  let c = !current_count and p = !previous_count in
  let expected = if p > 0 && c > p then c * c / p else 2 * c in
  expected > Flags.Contracts.rec_instances ()

let request param prop reached =
  let limit = Flags.Contracts.rec_unrollings () in
  let too_many = too_many_instances () in
  let below, at_limit =
    List.partition
      (fun f -> depth param f < limit && not too_many)
      reached
  in
  match below with
  | [] ->
    exhausted := SSet.add prop !exhausted ;
    let unreported =
      List.filter (fun f -> not (Scope.Set.mem f !reported)) at_limit
    in
    reported :=
      List.fold_left (fun s f -> Scope.Set.add f s) !reported unreported ;
    `At_limit
      (List.partition (fun f -> depth param f < limit) unreported)
  | _ ->
    requested_functions :=
      List.fold_left (fun s f -> Scope.Set.add f s) !requested_functions below ;
    `Requested

let requested () = Scope.Set.elements !requested_functions

(* The number of times the calls past the unrollings a model uses are
   evaluated before the counterexample is given up on as undecided *)
let max_evaluation_rounds = 8

(* Whether the counterexample is genuine. The system is unrolled along the
   counterexample, its inputs and constants are fixed to the values of the
   counterexample, and the property is asserted to fail at the last step.
   The outputs of the calls past the unrollings are then free, and the
   query asks whether the property can fail with them; if it cannot, the
   counterexample is not genuine. If it can, the calls the model executes
   are at concrete arguments, which the functions are evaluated at; their
   values are given to the query as facts, and the query is put again,
   until the model only executes calls whose values are facts, and the
   counterexample is genuine: the functions as they are violate the
   property with these inputs. A call may be what the path relies on, such
   as an assumption of the top node, and not only the property, which is
   why the facts are about the calls and not about the property.

   A query the solver cannot decide in time, a call that cannot be
   evaluated, or too many rounds of evaluation, leave the counterexample
   undecided, and it is not taken as genuine: it is not reported, and the
   function is unrolled further.

   With [~abstracted:true], the calls whose values are evaluated include
   those of the instances that the contracts of their functions abstract,
   whose outputs are constrained by the contracts only, besides the calls
   past the unrollings.

   The outcome is [`Genuine path] for a genuine counterexample, [`Spurious]
   for one shown spurious, with the values of the calls evaluated on the
   way in [facts], and [`Undecided] otherwise. The [path] of a genuine
   counterexample is the model of the last query, if the solver gives it:
   an execution of the system with the inputs of the counterexample, where
   the calls past the unrollings that it executes have the values of the
   functions, unlike in the counterexample, where those calls may have any
   value. With [~with_path:false], the path is not read, and is [None]. *)
let outcome ?(abstracted = false) ?(with_path = true) sys prop cex =
  let path = Model.path_of_trace cex in
  let k = Numeral.of_int (Model.path_length path - 1) in
  let steps = List.init (Numeral.to_int k + 1) Numeral.of_int in
  let instances =
    TransSys.cutoff_instances sys
    @ (if abstracted then TransSys.abstracted_instances sys else [])
  in
  let evaluable =
    TransSys.evaluable_functions sys
    @ (if abstracted then TransSys.abstracted_evaluable_functions sys else [])
  in
  let definitions = TransSys.check_definitions sys in
  let helpers = TransSys.check_helper_symbols sys in
  (* A system sliced to the property may not have all the variables of the
     counterexample, which was found on the whole system: the others are
     not in the cone of influence of the property *)
  let state_vars = StateVar.StateVarSet.of_list (TransSys.state_vars sys) in
  let var_at sv i = Term.mk_var (Var.mk_state_var_instance sv i) in
  (* The values of the global constants in the counterexample, which the
     definitions may read, and the calls settled under them *)
  let constants =
    let globals = TransSys.global_const_state_vars sys in
    List.concat_map
      (fun (sv, values) ->
         match values with
         | value :: _
           when List.exists (StateVar.equal_state_vars sv) globals
             && StateVar.StateVarSet.mem sv state_vars ->
           fix_value (var_at sv Numeral.zero) value
         | _ -> [])
      cex.Model.trace_vars
  in
  let settled_under_constants = Facts.create 16 in
  (* The terms whose values tell the calls the model executes. The value of
     an array is an opaque constant of the uninterpreted sort FArray when
     the arrays are not the solver's, which is no argument to evaluate a
     call at, and which would declare FArray as an abstract type for the
     solvers that follow: it is not asked for, and a call with an array
     argument cannot be evaluated then. *)
  let observed () =
    List.concat_map
      (fun i ->
         List.concat_map
           (fun (_, active, inputs, _) ->
              Term.bump_state i active :: List.map (fun sv -> var_at sv i) inputs)
           instances)
      steps
    @ List.concat_map (fun (_, args, guard) -> guard :: args) !pending
    |> List.filter (fun t ->
      Flags.Arrays.smt () || not (Type.is_array (Term.type_of_term t)))
  in
  (* The calls the model executes that are not facts yet, or [None] if one
     of them cannot be evaluated: those of the instances past the
     unrollings, and those the instantiated definitions apply *)
  let new_calls values =
    let value_of t = List.find_opt (fun (t', _) -> Term.equal t t') values in
    let known call =
      Facts.mem facts call || Facts.mem instantiated call
      || Facts.mem settled_under_constants call
    in
    let from_pending =
      List.fold_left
        (fun acc (uf, args, guard) ->
           match acc with
           | None -> None
           | Some calls ->
             match value_of guard with
             | None -> None
             | Some (_, v) when not (Term.equal v Term.t_true) -> Some calls
             | Some _ ->
             let args = List.map value_of args in
             if List.exists Option.is_none args then None
             else
               let call = (uf, List.map (fun a -> snd (Option.get a)) args) in
               if known call || List.exists (FactKey.equal call) calls
               then Some calls
               else Some (call :: calls))
        (Some []) !pending
    in
    List.fold_left
      (fun acc i ->
         List.fold_left
           (fun acc (f, active, inputs, outputs) ->
              match acc with
              | None -> None
              | Some calls ->
                match value_of (Term.bump_state i active) with
                | Some (_, v) when Term.equal v Term.t_true ->
                  if not (List.exists (Scope.equal f) evaluable) then None
                  else
                    let args =
                      List.map
                        (fun sv ->
                           match value_of (var_at sv i) with
                           | Some (_, v) -> Some v
                           | None -> None)
                        inputs
                    in
                    if List.exists Option.is_none args then None
                    else
                      let args = List.map Option.get args in
                      Some
                        (List.fold_left
                           (fun calls (_, uf) ->
                              let call = (uf, args) in
                              if known call
                              || List.exists (FactKey.equal call) calls
                              then calls
                              else call :: calls)
                           calls outputs)
                | _ -> Some calls)
           acc instances)
      from_pending steps
  in
  (* The call is given its value if it has a unique one, or else the
     defining equation of its function is instantiated at its arguments,
     which shares the symbols of the definition the value depends on with
     the rest of the query; the calls the equation applies are then
     executed calls in turn. A value that is not unique because it depends
     on the global constants the definition reads is the one under their
     values in the counterexample, which the query fixes, if there is one:
     it is given to the query under those values, and the call is settled
     for this counterexample only. *)
  let assert_in_round term =
    match !round_solver with
    | Some { solver } -> SMTSolver.assert_term solver term
    | None -> ()
  in
  let instantiate ((uf, args) as call) =
    match
      List.find_opt
        (fun (uf', _, _) -> UfSymbol.equal_uf_symbols uf uf') definitions
    with
    | None -> false
    | Some (_, formals, body) ->
      let instance = Term.apply_subst (List.combine formals args) body in
      let equation = Term.mk_eq [ Term.mk_uf uf args ; instance ] in
      Facts.replace instantiated call equation ;
      assert_in_round equation ;
      pending := applications helpers definitions instance @ !pending ;
      true
  in
  let settle ((uf, args) as call) =
    match evaluate sys uf args with
    | `Unknown -> false
    | `Value value ->
      Facts.replace facts call value ;
      assert_in_round (fact_term call value) ;
      true
    | `Not_unique when constants = [] -> instantiate call
    | `Not_unique ->
      match evaluate ~assuming:constants sys uf args with
      | `Value value ->
        let implication =
          Term.mk_implies [ Term.mk_and constants ; fact_term call value ]
        in
        conditional := implication :: !conditional ;
        Facts.replace settled_under_constants call () ;
        assert_in_round implication ;
        true
      | `Not_unique | `Unknown -> instantiate call
  in
  (* The whole path of the model, the containers included, as the engines
     read it, or [None] if the solver does not give it: the
     counterexample is genuine all the same, and the one of the engine is
     reported. Reading the values of every state variable at every step is
     a query of its own, on which the solver may fail, die or reach its
     timeout: the solver is then [lost], and not used again. Any other
     exception, the wall clock timeout first of all, is not about the
     query and goes on unwinding, as in [loop]. *)
  let lost = ref false in
  let path_of_model solver =
    try
      let model =
        SMTSolver.get_var_values
          ~array_limit:(`Omit SMTSolver.max_array_elements)
          ~applications:(TransSys.applications_of_bounds sys Numeral.zero k)
          solver
          (TransSys.get_state_var_bounds sys)
          (TransSys.vars_of_bounds sys Numeral.zero k)
      in
      Some
        (Model.path_from_model (TransSys.state_vars sys) model k
         |> Model.trace_of_path)
    with
    | SMTSolver.Timeout ->
      (* The solver was killed on its timeout, the instance is gone *)
      round_solver := None ;
      lost := true ;
      None
    | SMTSolver.Unknown | SMTSolver.Killed | SMTSolver.Died _
    | SMTSolver.Exiting | Failure _ | Invalid_argument _ | Not_found
    | Unix.Unix_error _ | End_of_file | Sys_error _ as e ->
      KEvent.log L_debug
        "Reading the counterexample to %s from the model failed: %s" prop
        (Printexc.to_string e) ;
      lost := true ;
      None
  in
  let rec loop n =
    if n = 0 then `Undecided else
    let observed = observed () in
    let { solver ; kept } = solver_for sys k in
    SMTSolver.push solver ;
    let rec assert_trans i =
      if Numeral.(i <= k) then (
        TransSys.trans_of_bound (Some (SMTSolver.declare_fun solver)) sys i
        |> SMTSolver.assert_term solver ;
        assert_trans Numeral.(succ i))
    in
    assert_trans Numeral.one ;
    (* The inputs and the constants at every step of the counterexample *)
    cex.Model.trace_vars |> List.iter (fun (sv, values) ->
      if (StateVar.is_input sv || StateVar.is_const sv)
      && StateVar.StateVarSet.mem sv state_vars then
        values |> List.iteri (fun i value ->
          fix_value (var_at sv (Numeral.of_int i)) value
          |> List.iter (SMTSolver.assert_term solver))) ;
    TransSys.get_prop_term sys prop
    |> Term.bump_state k
    |> Term.mk_not
    |> SMTSolver.assert_term solver ;
    let outcome =
      (* A query the solver gives up on in time leaves the solver as it
         was, for the next counterexample of the round, which saves
         sending it the whole system again *)
      try
        SMTSolver.check_sat_and_get_term_values solver
          (fun solver values ->
             (* The model of a genuine counterexample is read before the
                pop, which discards it *)
             match (try new_calls values with Exit -> None) with
             | Some [] ->
               `Genuine (if with_path then path_of_model solver else None)
             | calls -> `Sat calls)
          (fun _ -> `Unsat)
          observed
      with SMTSolver.Unknown -> `Unknown
    in
    if kept && not !lost then SMTSolver.pop solver else drop_round_solver () ;
    match outcome with
    | `Unknown -> `Undecided
    | `Unsat -> `Spurious
    | `Genuine path -> `Genuine path
    | `Sat None -> `Undecided
    | `Sat (Some calls) ->
      if List.for_all settle calls then loop (n - 1) else `Undecided
  in
  let result =
    try loop max_evaluation_rounds with
    | SMTSolver.Timeout ->
      (* The solver was killed on its timeout, the instance is gone *)
      round_solver := None ;
      `Undecided
    | SMTSolver.Unknown -> drop_round_solver () ; `Undecided
    | Failure _ | Unix.Unix_error _ | End_of_file | Sys_error _
    | SMTSolver.Exiting | SMTSolver.Killed | SMTSolver.Died _ as e ->
      (* A solver that stops on its own timeout answers in its own way,
         which reads as a failure: the query is undecided, as well, and the
         solver is not to be trusted with the next one. Any other
         exception, the wall clock timeout first of all, is not about the
         query and goes on unwinding. *)
      KEvent.log L_debug
        "Query on the counterexample to %s failed: %s" prop
        (Printexc.to_string e) ;
      drop_round_solver () ;
      `Undecided
    | e ->
      drop_round_solver () ;
      raise e
  in
  result

(* The recursive functions the counterexample to the property may be
   spurious for: a cutoff of theirs is reached, and the counterexample is
   not known to be genuine. A genuine counterexample is given back, with
   the values the functions have for the calls past the unrollings it
   executes, if the solver gave them. *)
let suspect sys prop cex =
  match TransSys.cutoffs_reached sys cex with
  | [] -> `Genuine cex
  | reached ->
    let reached = `Reached reached in
    (* The functions are all to be unrolled further already: whether the
       counterexample is spurious or not, the engines run again on the
       system with them unrolled, and a genuine counterexample is found
       again there. The query is spared, which matters where every query
       is a solver process to start: a round that falsifies a hundred
       properties on their first counterexample would otherwise put a
       hundred queries to as many solvers before it ends. *)
    let `Reached functions = reached in
    if List.for_all (fun f -> Scope.Set.mem f !requested_functions) functions
    then reached
    (* A function the supervisor has no definition of, because it is not
       definable or the solver does not take recursive definitions, cannot
       be evaluated: a counterexample that reaches its calls past the
       unrollings is never known to be genuine *)
    else
      let evaluable = TransSys.evaluable_functions sys in
      if not (List.for_all (fun f -> List.exists (Scope.equal f) evaluable) functions)
      then reached
      else if not (within_budgets ()) then reached
      else
        (* A system that leaves out the finiteness constraints of some
           containers gives no path known to have them finite: the
           counterexample, which the supervisor made finite (see
           [InvarManager]), is reported as it is *)
        let with_path = not (TransSys.omits_finiteness sys) in
        match counted (fun () -> outcome ~with_path sys prop cex) with
        | `Genuine path -> `Genuine (Option.value path ~default:cex)
        | `Spurious | `Undecided -> reached

(* Run [f] with a round solver, an evaluator and tables of facts of its own,
   for a system other than the one of the round, whose symbols the round's
   solver and facts may not have, and restore those of the round after *)
let isolated f =
  let saved_solver = !round_solver
  and saved_evaluator = !evaluator
  and saved_facts = Facts.copy facts
  and saved_instantiated = Facts.copy instantiated
  and saved_pending = !pending
  and saved_conditional = !conditional
  and saved_query_solver_started = !query_solver_started
  and saved_evaluator_started = !evaluator_started in
  round_solver := None ;
  evaluator := None ;
  query_solver_started := false ;
  evaluator_started := false ;
  Facts.reset facts ;
  Facts.reset instantiated ;
  pending := [] ;
  conditional := [] ;
  Fun.protect
    ~finally:(fun () ->
      drop_round_solver () ;
      drop_evaluator () ;
      round_solver := saved_solver ;
      evaluator := saved_evaluator ;
      Facts.reset facts ;
      Facts.iter (Facts.replace facts) saved_facts ;
      Facts.reset instantiated ;
      Facts.iter (Facts.replace instantiated) saved_instantiated ;
      pending := saved_pending ;
      conditional := saved_conditional ;
      query_solver_started := saved_query_solver_started ;
      evaluator_started := saved_evaluator_started)
    f

let check_abstractions ~sliced ~at_end sys prop cex =
  let refining =
    Flags.Contracts.compositional ()
    && Flags.modular ()
    && Flags.Contracts.refinement ()
  in
  match TransSys.abstracted_instances sys with
  | [] ->
    (* No recursive function is abstracted by its contract in the system,
       sliced as it is to what the properties depend on: refining one
       cannot change what the counterexample relies on *)
    if refining then genuine_props := SSet.add prop !genuine_props ;
    `Report
  | instances ->
    (* The functions whose contract the counterexample may rely on, those
       with an abstracted instance in the system sliced to the property,
       and where each stands in its refinement. When none of them can be
       refined further, a counterexample not shown genuine may rely on
       outputs the functions do not have, and no further analysis can rule
       it out: the property is left unknown rather than reported falsified
       by a counterexample that may well be spurious, as for a cutoff at
       the limit (see [request]).

       A termination check is never left unknown that way: it is stated
       over the arguments of a recursive call, which the contract of the
       callee does not constrain, the constraints of the call being
       guarded by the checks (see [LustreTransSys]). Its counterexample is
       checked when refining, as refining another function its arguments
       depend on may rule it out, and reported otherwise.

       The instances of the sliced system are among those of the system:
       when none of the functions of the latter is at its end, none of
       the former is, and the system is not sliced for nothing. *)
    let termination_check =
      match TransSys.property_of_name sys prop with
      | { Property.prop_source = Property.TerminationCheck _ } -> true
      | _ -> false
      | exception Not_found -> false
    in
    let ends =
      if termination_check
      || List.for_all (fun (f, _, _, _) -> at_end f = None) instances
      then []
      else
        (match sliced () with Some sliced_sys -> sliced_sys | None -> sys)
        |> TransSys.abstracted_instances
        |> List.fold_left
          (fun acc (f, _, _, _) ->
             if List.exists (fun (g, _) -> Scope.equal f g) acc then acc
             else (f, at_end f) :: acc)
          []
    in
    let ends =
      if ends <> [] && List.for_all (fun (_, e) -> e <> None) ends then
        Some (List.map (fun (f, e) -> f, Option.get e) ends)
      else None
    in
    let give_up ends =
      exhausted := SSet.add prop !exhausted ;
      let unreported =
        List.filter
          (fun (f, _) -> not (Scope.Set.mem f !reported_abstracted))
          ends
      in
      reported_abstracted :=
        List.fold_left
          (fun s (f, _) -> Scope.Set.add f s)
          !reported_abstracted unreported ;
      `Give_up unreported
    in
    if (refining || ends <> None) && within_budgets () then (
      let outcome =
        counted
          (fun () ->
             (* A counterexample shown spurious only failed with values of
                the calls that the functions do not have: the values they
                do have, evaluated on the way, are kept for the refinements
                of the system (see [Analysis.info.learned]). They are taken
                from the facts of the check, before [isolated] restores
                those of the round. *)
             let check sys =
               let outcome =
                 outcome ~abstracted:true ~with_path:false sys prop cex
               in
               ( if outcome = `Spurious
                 && refining
                 && Flags.Contracts.rec_learn_values () then
                   Facts.iter (Facts.replace learned) facts ) ;
               outcome
             in
             (* On the system sliced to the property, the counterexample
                only executes the calls the property depends on, or an
                assertion or an assumption does: a call it executes on the
                whole system, but that cannot change the answer, would
                leave it undecided if it cannot be evaluated *)
             match sliced () with
             | Some sliced_sys -> isolated (fun () -> check sliced_sys)
             | None -> check sys)
      in
      match outcome, ends with
      | `Genuine _, _ ->
        if refining then genuine_props := SSet.add prop !genuine_props ;
        `Report
      | (`Spurious | `Undecided), Some ends -> give_up ends
      | (`Spurious | `Undecided), None -> `Report)
    else
      match ends with
      | Some ends -> give_up ends
      | None -> `Report

let genuine_properties () = SSet.elements !genuine_props

let learned_facts () =
  Facts.fold (fun (uf, args) value acc -> (uf, args, value) :: acc) learned []

let is_exhausted prop = SSet.mem prop !exhausted

let all_settled sys =
  TransSys.get_properties sys
  |> List.for_all (fun ({ Property.prop_name ; Property.prop_status } as p) ->
    Property.is_candidate p
    || (match prop_status with
        | Property.PropInvariant _ | Property.PropFalse _ -> true
        | _ -> SSet.mem prop_name !exhausted))
