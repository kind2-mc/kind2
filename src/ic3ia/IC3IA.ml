(* This file is part of the Kind 2 model checker.

   Copyright (c) 2022 by the Board of Trustees of the University of Iowa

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

exception UnsupportedFeature of string

module TS = Term.TermSet
module CS = Cube.CubeSet
module CM = Cube.CubeMap

let base_offset = Numeral.zero
let base_abstr_offset = Numeral.one
let prime_abstr_offset = Numeral.succ base_abstr_offset
let prime_offset = Numeral.of_int 3
let max_offset = prime_abstr_offset

(* Per-engine state, domain-local: several IC3IA instances run
   concurrently in separate domains and must not share these. Each
   accessor returns the domain-local reference. *)

(* Interpolation instance if created *)
let ref_interpolator =
  let key = Domain.DLS.new_key (fun () -> ref None) in
  fun () -> Domain.DLS.get key

let max_unrolling =
  let key = Domain.DLS.new_key (fun () -> ref 0) in
  fun () -> Domain.DLS.get key

let added_logic =
  let key = Domain.DLS.new_key (fun () -> ref None) in
  fun () -> Domain.DLS.get key

let init_svar () =
  StateVar.mk_state_var
    ~is_input:false
    ~is_const:false
    ~for_inv_gen:false
    "%init"
    []
    Type.t_bool

let get_init offset =
  Var.mk_state_var_instance (init_svar ()) offset
  |> Term.mk_var

let rec declare_init_var declare lbound ubound =
  if Numeral.(lbound <= ubound) then
    let var = Var.mk_state_var_instance (init_svar ()) lbound in
    declare (Var.unrolled_uf_of_state_var_instance var) ;
    declare_init_var declare (Numeral.succ lbound) ubound

let sys_def_guard () =
  UfSymbol.mk_uf_symbol "%sys_def" [] Type.t_bool

let on_exit _ =
  max_unrolling () := 0 ;
  match !(ref_interpolator ()) with
  | None -> ()
  | Some s -> SMTSolver.delete_instance s

(* Counterexample trace for some property *)
exception Counterexample of Model.path

type solving_options =
  | Default
  | ExtractModel
  | NoInd

exception Terminate

let handle_events in_sys param sys prop_name =
  (* Receive queued messages 
     Side effect: Terminate when ControlMessage TERM is received.*)
  let messages = KEvent.recv () in

  (* Update transition system from messages *)
  let _ = 
    KEvent.update_trans_sys in_sys param sys messages 
  in

  match TransSys.get_prop_status sys prop_name with
  | Property.PropFalse _
  | Property.PropInvariant _ -> raise Terminate
  | _ -> ()

(* [TransSys.assert_global_constraints] converts the selects of the global
   constraints before asserting them; these are asserted directly, so do the
   same here. Without it, printing a select over a free variable of array type
   hits an assertion in the SMT-LIB driver. *)
let global_constraints sys =
  TransSys.global_constraints sys |> List.map Term.convert_select

let sys_def solver sys offset =
  let init_term_curr =
    get_init offset
  in
  let init_term_prev =
    get_init (Numeral.pred offset)
  in
  let init =
    Term.mk_and
      [TransSys.init_of_bound
        (Some (SMTSolver.declare_fun solver))
        sys
        offset;
        Term.mk_not init_term_curr;
        init_term_prev
      ]
   in
   let trans =
    Term.mk_and
      [TransSys.trans_of_bound
        (Some (SMTSolver.declare_fun solver))
        sys
        offset;
        Term.mk_not init_term_curr;
        Term.mk_not init_term_prev
      ]
   in
   (* Ground functional congruence instances over the two concrete offsets of
      the transition query, enforcing determinism of (abstracted) functions
      with container-typed arguments within the one-step window. Each is a
      valid formula of the intended semantics, so conjoining them preserves
      the over-approximation the frames rest on
      (see [TransSys.fn_congruence_instances]). *)
   let congruence =
     TransSys.fn_congruence_instances sys Numeral.one
     |> List.map (Term.bump_state (Numeral.pred offset))
   in
   Term.mk_and (global_constraints sys @ congruence @
     [Term.mk_or [init; trans]])

let sys_def_unrolling solver sys offset =
  let init_term_curr =
    get_init offset
  in
  if Numeral.(equal offset zero) then
    Term.mk_and
      (global_constraints sys @
      [TransSys.init_of_bound
        (Some (SMTSolver.declare_fun solver))
        sys
        offset;
        Term.mk_not init_term_curr
      ])
  else
    Term.mk_and
      [TransSys.trans_of_bound
        (Some (SMTSolver.declare_fun solver))
        sys
        offset;
        Term.mk_not init_term_curr
      ]

let get_logic sys =
  added_logic () := None;
  match Flags.Smt.itp_solver () with
  | `MathSAT_SMTLIB -> (
    let open TermLib in
    let open TermLib.FeatureSet in
    match TransSys.get_logic sys with
    (* The interpolants MathSAT computes in QF_LIA / QF_LRA can use the floor function
       (implemented using to_real/to_int in SMT-LIB 2)
    *)
    | `Inferred l when mem IA l && not (mem RA l) ->
      added_logic () := Some RA; `Inferred (FeatureSet.add RA l)
    | `Inferred l when mem RA l && not (mem IA l) ->
      added_logic () := Some IA; `Inferred (FeatureSet.add IA l)
    | l -> l
  )
  | `SMTInterpol_SMTLIB -> (
    let open TermLib in
    let open TermLib.FeatureSet in
    match TransSys.get_logic sys with
    (* The interpolants SMTInterpol computes over machine integers are over
       their values as integers *)
    | `Inferred l when mem BV l && not (mem IA l) ->
      added_logic () := Some IA; `Inferred (FeatureSet.add IA l)
    | l -> l
  )
  | _ -> TransSys.get_logic sys

(* Whether the main solver can take the predicates that the interpolating
   solver finds for a system with the features [sys_features]. Those of
   SMTInterpol over machine integers are also over integers, and these solvers
   refuse both together. *)
let main_solver_takes_interpolants sys_features =
  match Flags.Smt.itp_solver (), Flags.Smt.solver () with
  | `SMTInterpol_SMTLIB,
    (`Yices2_SMTLIB | `Bitwuzla_SMTLIB | `MathSAT_SMTLIB) ->
    not (TermLib.FeatureSet.mem TermLib.BV sys_features)
  | _ -> true

let mk_solver sys_features sys =
   let logic =
     let logic = get_logic sys in
     (* Without interpolants, the solver only sees the system *)
     if main_solver_takes_interpolants sys_features then logic
     else TransSys.get_logic sys
   in
   let solver =
     SMTSolver.create_instance
       ~produce_models:true
       ~produce_unsat_assumptions:true
       logic
       (Flags.Smt.solver ())
   in

   TransSys.define_and_declare_of_bounds
     sys
     (SMTSolver.define_fun solver)
     ~define_rec:(SMTSolver.define_funs_rec solver)
     (SMTSolver.declare_fun solver)
     (SMTSolver.declare_sort solver)
     (Numeral.zero)
     (Numeral.succ max_offset) ;

   declare_init_var
     (SMTSolver.declare_fun solver)
     (Numeral.zero)
     (Numeral.succ max_offset) ;

   let guard = sys_def_guard () in
   SMTSolver.declare_fun solver guard;

   (* Assert system definition guarded with activation literal *)
   SMTSolver.assert_term solver (
    Term.mk_implies
      [Term.mk_uf guard [];
       sys_def solver sys prime_abstr_offset]) ;

   (* The activation literals of the terms asserted once in this
      instance, see [actlit_of_term] *)
   solver, Term.TermHashtbl.create 97


let depth frames = List.length frames - 2

(* The activation literal of a term, asserting [actlit => term] the first
   time, and recording it in [actlits], the table of the solver instance.
   The negation of each cube of a frame and the terms that recur in
   queries are asserted once, under an activation literal assumed when
   the frame or term is part of a query: asserting the frames anew for
   every query took most of the time on systems that need many queries.
   Must be called outside any push of the solver. *)
let actlit_of_term solver actlits t =
  match Term.TermHashtbl.find_opt actlits t with
  | Some a -> a
  | None ->
    let s = Actlit.fresh_actlit () in
    SMTSolver.declare_fun solver s ;
    let a = Actlit.term_of_actlit s in
    SMTSolver.assert_term solver (Term.mk_implies [a; t]) ;
    Term.TermHashtbl.add actlits t a ;
    a

(* The activation literals of the frames from the [k]th on, with the
   index of the frame of each *)
let frame_actlits solver actlits frames k =
  list_suffix frames k
  |> List.mapi (fun i f ->
    match f with
    | Frame.Ft t -> [ k + i, actlit_of_term solver actlits t ]
    | Frame.Fi cubes ->
      CS.elements cubes
      |> List.map (fun c ->
        k + i, actlit_of_term solver actlits (Term.mk_not (Cube.to_term c))))
  |> List.concat

(* Check the assertions of the solver under the activation literals
   [lits], and return the values of the predicates if satisfiable. The
   literals may be none, when the frames of a subsumption check have no
   cube. *)
let check_sat_lits solver predicates lits =
  let if_sat s =
    Some (SMTSolver.get_term_values_at_once s (TS.elements predicates))
  in
  match lits with
  | [] ->
    if SMTSolver.check_sat solver then if_sat solver else None
  | _ -> SMTSolver.check_sat_assuming solver if_sat (fun _ -> None) lits

let extract_cube predicates predicate_evaluations =
  let eval p =
    let is_true =
      match List.assoc_opt p predicate_evaluations with
      | Some v -> assert (Term.is_bool v); v = Term.t_true
      | None -> assert false
    in
    if is_true then p else Term.negate p
  in
  let cube =
    List.fold_left
      (fun c p -> Cube.add (eval p) c)
      Cube.empty
      (TS.elements predicates)
  in
  cube


let get_bad_cube solver actlits predicates frames prop =
  let lits =
    actlit_of_term solver actlits (Term.mk_not prop)
    :: List.map snd (frame_actlits solver actlits frames (depth frames))
  in
  match check_sat_lits solver predicates lits with
  | Some predicate_evaluations -> (
    Some (extract_cube predicates predicate_evaluations)
  )
  | None -> None


let get_cubes next_cube init_c =
  let rec loop acc c =
    match CM.find_opt c next_cube with
    | None -> acc
    | Some n -> loop (n :: acc) n
  in
  loop [init_c] init_c |> List.rev


let add_predicates solver old_predicates new_predicates =
  let new_predicates =
    TS.diff new_predicates old_predicates
  in
  TS.iter
  (fun p ->
     SMTSolver.trace_comment solver
       (Format.asprintf "New predicate: %a" Term.pp_print_term p) ;

     SMTSolver.assert_term
       solver
       (Term.mk_eq
          [Term.bump_state base_offset p;
           Term.bump_state base_abstr_offset p]);

     SMTSolver.assert_term
       solver
       (Term.mk_eq
          [Term.bump_state prime_abstr_offset p;
           Term.bump_state prime_offset p]);
  )
  new_predicates ;
  TS.union old_predicates new_predicates

(* The advice that ends the message of a decline by the interpolating
   solver [current]: the other interpolating solvers that support the
   features of [sys], which are [sys_features]. The quantifier elimination
   solvers take no abstract function and no array. MathSAT and SMTInterpol
   take no quantifier; MathSAT takes no machine integers together with
   integers or reals. Only SMTInterpol takes algebraic datatypes. When none
   is left, say so, rather than send the user to a solver that declines the
   system in turn. [sys] must be the system the property is checked on,
   which slicing reduces to what the property depends on. *)
let itp_solver_advice sys sys_features current =
  let open TermLib in
  let has f = FeatureSet.mem f sys_features in
  let qe_supported =
    not (TransSys.subsystem_includes_function_symbol sys)
    && not (has A) && not (has DT)
  in
  let mathsat_supported =
    not (has Q) && not (has DT) && not (has BV && (has IA || has RA))
  in
  let smtinterpol_supported = not (has Q) in
  let others =
    (if qe_supported then [`Z3_QE; `cvc5_QE] else [])
    @ (if mathsat_supported then [`MathSAT_SMTLIB] else [])
    @ (if smtinterpol_supported then [`SMTInterpol_SMTLIB] else [])
    |> List.filter (fun s -> s <> current)
    |> List.map Flags.Smt.string_of_itp_solver
  in
  match others with
  | [] ->
    "No other interpolating solver supports this system: the other engines \
     may still answer for it."
  | l -> Format.sprintf "Use %s instead." (String.concat " or " l)

(* Interpolation Group ids for MathSAT *)
let ig_newid =
  let r = ref 0 in
  fun () -> incr r; Format.sprintf "g%d" !r

let refine fwd solver sys prop_name sys_features predicates cubes =

  let len = List.length cubes in

  let intrpo =
    match !(ref_interpolator ()) with
      | Some s ->
        
        if len > !(max_unrolling ()) then (
          
          TransSys.declare_vars_of_bounds
            sys
            (SMTSolver.declare_fun s)
            (Numeral.of_int (!(max_unrolling ()) + 1))
            (Numeral.of_int len);

          declare_init_var
            (SMTSolver.declare_fun s)
            (Numeral.of_int (!(max_unrolling ()) + 1))
            (Numeral.of_int len);

          max_unrolling () := len;
        );
        s

      | None ->

        (* MathSAT does not support quantifiers, and its SMT-LIB front end
           did not reject them either: a query over a formula with a
           quantifier came back satisfiable, with a model that violates the
           formula, and IC3IA reported that model as a genuine counterexample
           to a quantified property whose proof needed a refinement (#1840).
           The driver now refuses an inferred logic with quantifiers, as
           OpenSMT's does, hence this check on the features computed from
           the terms. It is reached only once interpolation is
           actually needed: the solver of the frames is the only one to see
           the system until then, and a property IC3IA settles without
           refining is still proved.

           The features are those of the system the property is checked on,
           which slicing reduces to what the property depends on. Without
           slicing, a quantified property of the node is defined in the
           concrete unrolling of every other property, and the solver would
           see its quantifier: a plain property that needs a refinement is
           then declined too. *)
        (match Flags.Smt.itp_solver () with
         | (`MathSAT_SMTLIB | `OpenSMT_SMTLIB) as s
           when TermLib.FeatureSet.mem TermLib.Q sys_features ->
           let name = Flags.Smt.string_of_itp_solver s in
           raise (UnsupportedFeature
             (Format.sprintf
                "IC3IA (%s) disabled for property %s: %s does not support \
                 quantified formulas, and the refinement of the abstraction \
                 needs them. %s"
                name prop_name name (itp_solver_advice sys sys_features s)))
         (* Former versions of SMTInterpol refuse machine integers when the
            instance is created, which ended the engine with a runtime
            failure *)
         | `SMTInterpol_SMTLIB
           when TermLib.FeatureSet.mem TermLib.BV sys_features
             && not (SMTInterpolDriver.supports_machine_integers ()) ->
           raise (UnsupportedFeature
             (Format.sprintf
                "IC3IA (SMTInterpol) disabled for property %s: this version of \
                 SMTInterpol does not support machine integers, and the \
                 refinement of the abstraction needs them. Use SMTInterpol \
                 %s or later."
                prop_name
                (SMTInterpolDriver.string_of_version
                   SMTInterpolDriver.machine_integers_version)))
         | `SMTInterpol_SMTLIB
           when not (main_solver_takes_interpolants sys_features) ->
           raise (UnsupportedFeature
             (Format.sprintf
                "IC3IA (SMTInterpol) disabled for property %s: the \
                 interpolants of SMTInterpol over machine integers are also \
                 over integers, and the main solver does not support both \
                 together. Use Z3, cvc5 or SMTInterpol as the main solver, or \
                 another interpolating solver."
                prop_name))
         | _ -> ()) ;

        let produce_interpolants, logic =
          match Flags.Smt.itp_solver () with
          | `cvc5_QE
          | `Z3_QE -> (
            Flags.Smt.set_z3_qe_light true ;
            false, TermLib.add_quantifiers (TransSys.get_logic sys)
          )
          | _ -> (
            true, get_logic sys
          )
        in

        (* An interpolating solver that cannot represent the array encoding
           rejects it either when the instance is created (OpenSMT refuses
           arrays outright, and its driver fails on the logic) or when the
           select function is declared (MathSAT refuses arrays whose elements
           are Bool, as sets and maps have). Report either as an unsupported
           feature, the way the checks in [main] do, rather than letting the
           engine die with a runtime failure. Note that this is reached only
           once interpolation is actually needed: a property IC3IA settles
           without refining is still proved.

           Match only on what the solvers say about arrays. Bitwuzla reports
           an unsupported logic for anything that is not bit vectors, and it
           does so from `header_logic`, after the process is already up: that
           failure is not this one, and swallowing it would both misreport it
           and strand the process outside [SMTSolver]'s registry. *)
        let unsupported_array_encoding msg =
          let mentions sub =
            (* The solver echoes its error quoted, so match on a substring. *)
            let n = String.length sub and m = String.length msg in
            let rec at i = i + n <= m && (String.sub msg i n = sub || at (i + 1)) in
            at 0
          in
          mentions "Arrays with Bool as argument are not supported" ||
          mentions "Higher-order compound types not supported" ||
          mentions "does not support arrays"
        in

        let solver =
          try
            SMTSolver.create_instance
              ~produce_models:true
              ~produce_interpolants
              logic
              (Flags.Smt.get_itp_solver ())
          with Failure msg when unsupported_array_encoding msg ->
            raise (UnsupportedFeature
              (Format.sprintf
                "IC3IA disabled for property %s: the interpolating solver does \
                 not support the arrays this system uses. Use MathSAT or \
                 SMTInterpol instead."
                prop_name))
        in

        (try
          TransSys.define_and_declare_of_bounds
            sys
            (SMTSolver.define_fun solver)
            ~define_rec:(SMTSolver.define_funs_rec solver)
            (SMTSolver.declare_fun solver)
            (SMTSolver.declare_sort solver)
            (Numeral.(pred zero))
            (Numeral.of_int len)
        with Failure msg when unsupported_array_encoding msg -> (
          SMTSolver.delete_instance solver ;
          raise (UnsupportedFeature
            (Format.sprintf
              "IC3IA disabled for property %s: the interpolating solver does \
               not support the arrays this system uses. Use SMTInterpol \
               instead."
              prop_name))
        )) ;

        declare_init_var
          (SMTSolver.declare_fun solver)
          (Numeral.(pred zero))
          (Numeral.of_int len);

        ref_interpolator () := Some solver;
        max_unrolling () := len;
        solver

  in

  (* Ground functional congruence instances over the bounds of the concrete
     unrolling; empty when no function of the system has container-typed
     arguments. They are not asserted up front: a satisfiable answer stands
     only if it satisfies all of them, so their conjunction is evaluated in
     the model first, and exactly the instances the model violates are added
     to the query before looking again
     (see [TransSys.fn_congruence_instances]). *)
  let congruence =
    TransSys.fn_congruence_instances sys (Numeral.of_int (len - 2))
  in

  (* The interpolation partition must cover every assertion, so an instance
     is conjoined into the interpolizer of the last bound it mentions rather
     than asserted on its own. Sitting there, it lets an interpolant at an
     earlier cut point mention the instance's earlier bound too; such
     two-state atoms cannot serve as abstraction predicates and are filtered
     out below. *)
  let interpolizer_index inst =
    match Term.var_offsets_of_term inst with
    | _, Some mx -> Numeral.to_int mx
    | _, None -> 0
  in

  let mk_interpolizers asserted =
    let extras = Array.make len [] in
    List.iter
      (fun i ->
        let g = interpolizer_index i in
        extras.(g) <- i :: extras.(g))
      asserted ;
    cubes
    |> List.mapi (fun i c ->
      let cube = Cube.to_term c |> Term.bump_state (Numeral.of_int (i - 1)) in
      let base =
        if i < (len - 1) then
          Term.mk_and
            [ cube; sys_def_unrolling intrpo sys (Numeral.of_int i) ]
        else
          cube
        (* If prop is not in the set of initial predicates: *)
        (*Term.mk_and
          [ Cube.to_term c |> Term.bump_state (Numeral.of_int (i - 1));
            if i < (len - 1) then
              sys_def_unrolling intrpo sys (Numeral.of_int i)
            else
              Term.mk_not (prop |> Term.bump_state (Numeral.of_int (i - 1)))
          ]*)
      in
      match extras.(i) with
      | [] -> base
      | l -> Term.mk_and (base :: l)
    )
  in

  let rec solve asserted =

  let interpolizers = mk_interpolizers asserted in

  SMTSolver.push intrpo;

  (* Compute the interpolants *)
  let names =
    match Flags.Smt.itp_solver () with
    | `MathSAT_SMTLIB -> (
      List.map
        (fun t ->
          let id = ig_newid () in
          SMTSolver.assert_term intrpo (Term.set_inter_group t id) ;
          SMTExpr.ArgString id
        )
        interpolizers
    )
    | `Bitwuzla_SMTLIB
    | `OpenSMT_SMTLIB
    | `SMTInterpol_SMTLIB -> (
      List.map
        (fun t ->
        SMTExpr.ArgString
          (SMTSolver.assert_named_term_wr
              intrpo
              t))
      interpolizers
    )
    | `cvc5_QE
    | `Z3_QE -> (
      List.iter (fun i -> SMTSolver.assert_term intrpo i) interpolizers ;
      []
    )
    | _ -> failwith ("Interpolating solver not found or unsupported")
  in

  if SMTSolver.check_sat
      intrpo
  then (
    (* A model of the unrolling represents a genuine counterexample only if
       it satisfies determinism. The conjunction is asked first, one term
       hence one query; only when it fails are the instances evaluated one
       by one, to find exactly those the model violates. *)
    let violated =
      match congruence with
      | [] -> []
      | _ -> (
        match SMTSolver.get_term_values intrpo [Term.mk_and congruence] with
        | [(_, v)] when Term.equal v Term.t_false ->
          SMTSolver.get_term_values intrpo congruence
          |> List.filter_map (fun (i, v) ->
               if Term.equal v Term.t_false then Some i else None)
        | _ -> []
      )
    in

    match violated with
    | [] ->
    let cex_path =
      (* Use [get_var_values] rather than [get_model]: it retrieves the value
         of an array-typed variable by evaluating its elements one index at a
         time, whereas the models solvers print for such variables are not
         parsable back (they range over the uninterpreted sort that encodes
         arrays). This is what BMC does too, see {!Base.solve}. *)
      let model =
        (* An array too large to read is left out: the counterexample is
           only reported *)
        SMTSolver.get_var_values
          ~array_limit:(`Omit SMTSolver.max_array_elements)
          ~applications:
            (TransSys.applications_of_bounds sys
               Numeral.zero (Numeral.of_int (len - 2)))
          intrpo
          (TransSys.get_state_var_bounds sys)
          (TransSys.vars_of_bounds sys Numeral.zero (Numeral.of_int (len - 2)))
      in
      Model.path_from_model
        (TransSys.state_vars sys)
        model
        (Numeral.of_int (len - 2))
    in

    raise (Counterexample cex_path)

    | _ ->
      (* The path violates determinism of a function over containers: rule
         it out and look again *)
      SMTSolver.trace_comment intrpo
        "Asserting the functional congruence instances the path violates." ;
      SMTSolver.pop intrpo ;
      solve (asserted @ violated)
  )
  else (

    let interpolants =
      match Flags.Smt.itp_solver () with
      | `cvc5_QE
      | `Z3_QE -> (
        SMTSolver.pop intrpo;
        SMTSolver.get_qe_interpolants fwd intrpo interpolizers
      )
      | _ -> (
        (* SMTInterpol answers `unsupported` to the interpolation query
           over a formula with a quantifier, which its interpolation
           procedure does not take (it is for quantifier-free input only),
           and IC3IA failed an assertion on the reply. Decline the system
           instead, as for an array encoding the solver rejects: a property
           settled without refining is still proved, and so is one whose
           quantifiers the solver simplifies away before interpolating, as
           a quantifier over a variable the formula does not use (#1842). *)
        match SMTSolver.get_interpolants intrpo names with
        | itps -> SMTSolver.pop intrpo; itps
        | exception SMTSolver.Unsupported_interpolants ->
          SMTSolver.pop intrpo ;
          let current = Flags.Smt.itp_solver () in
          let name = Flags.Smt.string_of_itp_solver current in
          let advice = itp_solver_advice sys sys_features current in
          let msg =
            if TermLib.FeatureSet.mem TermLib.Q sys_features then
              Format.sprintf
                "IC3IA (%s) disabled for property %s: %s computes no \
                 interpolants over quantified formulas, and the refinement of \
                 the abstraction needs them. %s"
                name prop_name name advice
            else
              Format.sprintf
                "IC3IA (%s) disabled for property %s: %s answered that it \
                 does not support the interpolation query the refinement of \
                 the abstraction needs. %s"
                name prop_name name advice
          in
          raise (UnsupportedFeature msg)
      )
    in

    (*interpolants
    |> List.iteri (fun i t -> Format.printf "INTERPOLANT%d: %a@." i Term.pp_print_term t);*)

    let atoms =
      List.mapi
        (fun i t -> Term.bump_state (Numeral.of_int (~-(i))) t)
        interpolants
      |>
      List.filter
        (fun t -> not (t == Term.t_false || t == Term.t_true))
      |>
      List.fold_left
        (fun acc interp -> Term.TermSet.union (Term.get_atoms interp) acc)
        Term.TermSet.empty
    in

    (*atoms
    |> Term.TermSet.elements
    |> List.iteri (fun i t -> Format.printf "ATOM%d: %a@." i Term.pp_print_term t);*)

    (* A congruence instance spans two bounds, so once instances are in the
       query an interpolant can too: sitting in the partition of its later
       bound, an instance lets the interpolants of the cut points in between
       mention its earlier bound as well. The abstraction only supports
       single-state predicates, so an atom over two bounds is dropped; an
       atom over one bound is a state predicate whichever bound that is,
       and is kept once bumped to the cut point's own (offset 0 after the
       bump above). Atoms over no bound are kept as they are. *)
    let atoms =
      if asserted = [] then atoms
      else
        TS.fold
          (fun t acc ->
            match Term.var_offsets_of_term t with
            | Some lo, Some hi when Numeral.equal lo hi ->
              TS.add (Term.bump_state (Numeral.neg lo) t) acc
            | Some _, Some _ -> acc
            | _ -> TS.add t acc)
          atoms
          TS.empty
    in

    let predicates' = add_predicates solver predicates atoms in

    (* Every single-state atom of the interpolants is already a predicate:
       the abstraction cannot make progress on this spurious path, which is
       ruled out by determinism alone across bounds no single-state
       predicate relates. Stop instead of looping on it forever. *)
    if asserted <> [] && TS.cardinal predicates' = TS.cardinal predicates
    then
      raise (UnsupportedFeature
        "IC3IA disabled: the functional congruence instances of a function \
         with container-typed arguments leave no single-state predicate to \
         refine the abstraction with.")
    else
      predicates'
  )

  in
  solve []


let is_blocked solver actlits frames s =
  (* Check syntactic subsumption (faster than SAT): *) 
  let blocked =
    list_suffix frames (TCube.frame_index s)
    |> List.exists (fun f ->
      Frame.cubes f
      |> CS.elements
      |> List.exists (fun c -> Cube.subsumes c (TCube.cube s))
    )
  in
  if blocked then
    true
  else (
    (* Semantic subsumption thru SAT. The cube is asserted only for
       this query, the frames through their activation literals *)
    let lits =
      List.map snd (frame_actlits solver actlits frames (TCube.frame_index s))
    in
    SMTSolver.push solver ;
    SMTSolver.assert_term solver (TCube.cube s |> Cube.to_term) ;
    let res = check_sat_lits solver TS.empty lits in
    SMTSolver.pop solver ;
    res = None
  )

let is_initial init c =
  not (Cube.contains (Term.mk_not init) c)


let solve_relative solver actlits predicates frames s option =

  let cube = TCube.cube s in

  let k = 
    match TCube.frame s with
    | TCube.Frame i -> i - 1
    | TCube.FrameInf -> (List.length frames) - 1
    | TCube.FrameNull -> assert false
  in

  (* The frames from the [k]th on are assumed through their activation
     literals. Those of the last frame are always needed, and the frames
     the unsat core does not involve are not: the frame of a blocked cube
     is the lowest one in the core but the last *)
  let last = List.length frames - 1 in
  let f_lits = frame_actlits solver actlits frames k in

  (* The literals of the cube, at the next state, through activation
     literals as well: the unsat core gives the ones needed *)
  let p_names =
    Cube.literals cube
    |> List.map (fun l ->
      let l' = Term.bump_state Numeral.(prime_offset - base_offset) l in
      l, actlit_of_term solver actlits l')
  in

  (* The negation of the cube is only asserted for this query *)
  if option <> NoInd then (
    SMTSolver.push solver ;
    let not_cube = Term.negate (Cube.to_term cube) in
    SMTSolver.assert_term solver not_cube
  ) ;

  (* The system definition is assumed through its activation literal *)
  let lits =
    Term.mk_uf (sys_def_guard ()) []
    :: List.map snd f_lits @ List.map snd p_names
  in

  let res =
    SMTSolver.check_sat_assuming solver
      (fun s ->
        (* The values of the predicates only matter for the cube of the
           model *)
        match option with
        | ExtractModel ->
          `Sat (SMTSolver.get_term_values_at_once s (TS.elements predicates))
        | _ -> `Sat [])
      (fun s -> `Unsat (SMTSolver.get_unsat_core_lits s |> TS.of_list))
      lits
  in

  if option <> NoInd then SMTSolver.pop solver ;

  match res with
  | `Sat predicate_evaluations -> (
    let c =
      match option with
      | ExtractModel ->
         extract_cube predicates predicate_evaluations
      | _ -> Cube.empty
    in
    TCube.mk c TCube.FrameNull
  )
  | `Unsat unsat_core -> (
    let min_frame =
      List.find_opt
        (fun (i, a) -> i < last && TS.mem a unsat_core)
        f_lits
      |> function
      | Some (i, _) -> TCube.Frame i
      | None -> TCube.FrameInf
    in
    let min_cube =
      let init = get_init base_offset in
      let c =
        List.fold_left
          (fun c (l, a) -> if TS.mem a unsat_core then Cube.add l c else c)
          Cube.empty
          p_names
      in
      if is_initial init c then Cube.add (Term.mk_not init) c else c
    in
    let frame =
      match min_frame with
      | TCube.FrameInf -> min_frame
      | TCube.Frame i when i = depth frames -> min_frame
      | TCube.Frame i -> TCube.Frame (i+1)
      | TCube.FrameNull -> assert false
    in
    TCube.mk min_cube frame
  )

let generalize solver actlits init predicates frames s =
  let c = TCube.cube s in
  let f = TCube.frame s in

  let c' =
    List.fold_left
      (fun c l ->
        let c' = Cube.remove l c in

        if (is_initial init c') then
          c
        else (
          let s' = TCube.mk c' f in
          let z =
            solve_relative solver actlits predicates frames s' Default
          in
          match TCube.frame z with
          | TCube.FrameNull -> c
          | _ -> c'
        )
      )
      c
      (Cube.literals c)
  in
  TCube.mk c' f


let get_invariant init c =
  List.fold_left
    (fun disj l ->
      if not (l == (Term.mk_not init)) then
        Term.negate l :: disj
      else
        disj
    )
    []
    (Cube.literals c)
  |> Term.mk_or

(* The logic of each clause found, which the certificates of the clauses
   of a frame make us compute again and again; local to the domain, as
   the terms whose tags it is keyed by *)
let clause_logics =
  let key = Domain.DLS.new_key (fun () -> Term.TermHashtbl.create 97) in
  fun () -> Domain.DLS.get key

let logic_of_clause c =
  match Term.TermHashtbl.find_opt (clause_logics ()) c with
  | Some l -> l
  | None ->
    let l = TermLib.logic_of_term [] c in
    Term.TermHashtbl.add (clause_logics ()) c l ;
    l

(* Is the term in the logic of the original system, with none of the
   features the interpolation adds? *)
let in_logic t =
  match !(added_logic ()) with
  | None -> true
  | Some f -> not (TermLib.FeatureSet.mem f (logic_of_clause t))

(* The clauses of a certificate if they are all in the logic *)
let cert_in_logic cert =
  if List.for_all in_logic cert then Some cert else None

(* Report the invariant [inv] with the certificate [cert ()], a list of
   clauses whose conjunction is 1-inductive and implies [inv], or [None]
   if one of the clauses is not in the logic (see [cert_in_logic]). A clause
   IC3IA finds is inductive only together with the others of its frame,
   so the certificate of each is their conjunction: the supervisor takes
   the certificate of an invariant that is a property for that of the
   property. An invariant is reported only if it and its certificate are
   in the logic of the original system. *)
let report_invariant sys cert inv =
  if in_logic inv then
    match cert () with
    | Some cert ->
      KEvent.invariant
        (TransSys.scope_of_trans_sys sys) inv (1, Term.mk_and cert) false
    | None -> ()

let get_invariants init frames k =
  List.fold_left
    (fun invs f ->
      CS.fold
        (fun c invs -> get_invariant init c :: invs)
        (Frame.cubes f)
        invs
    )
    []
    (list_suffix frames k)

let add_blocked_cube solver sys init frames s =
  let k =
    match TCube.frame s with
    | Frame f -> min f (depth frames + 1)
    | FrameInf -> depth frames + 1
    | _ -> assert false
  in

  let s_cube = TCube.cube s in

  let frames1, frames2 = list_split (k+1) frames in

  let frames1' =
    List.hd frames1
    ::
    (List.tl frames1
    |> List.map (fun f ->
      match f with
      | Frame.Fi cubes -> (
        let cubes' =
          CS.elements cubes
          |> List.fold_left
              (fun acc c ->
                if (Cube.subsumes s_cube c)
                then CS.remove c acc
                else acc
              )
              cubes
        in
        Frame.Fi cubes'
      )
      | _ -> assert false
    ))
  in

  (* Store clause *)
  let frames =
    (list_apply_at
      (function
        | Frame.Fi cubes -> Frame.Fi (CS.add s_cube cubes)
        | _ -> assert false
      )
      k
      frames1')
    @ frames2
  in

  SMTSolver.trace_comment solver
    (Format.asprintf "Blocked [%d] : %a" k Cube.pp_print_cube s_cube) ;

  (* Report if invariant, with the clauses of the frame at infinity, the
     [k]th, which are inductive together *)
  if TCube.frame s = TCube.FrameInf then (
    let inv = get_invariant init (TCube.cube s) in
    report_invariant sys (fun () -> cert_in_logic (get_invariants init frames k)) inv
  ) ;
  
  frames


let block_cube fwd solver actlits in_sys param sys prop_name sys_features predicates next_cube frames s0 =

  let init = get_init base_offset in

  let insert q c =
    PriorityQueue.(insert q (TCube.frame_index c) c)
  in

  let rec loop predicates next_cube frames q =
    match PriorityQueue.extract q with
    | None -> predicates, next_cube, frames
    | Some (_, s, q) -> (

      handle_events in_sys param sys prop_name ;

      match TCube.frame s with
      | Frame 0 -> (
        let predicates =
          get_cubes next_cube (TCube.cube s)
          |> refine fwd solver sys prop_name sys_features predicates
        in
        SMTSolver.trace_comment solver "Refined abstraction" ;
        predicates, next_cube, frames
      )
      | _ -> (
        let next_cube, frames, q =
          if not (is_blocked solver actlits frames s) then (
            assert (not (is_initial init (TCube.cube s))) ;
            let z =
              solve_relative solver actlits predicates frames s ExtractModel
            in

            match TCube.frame z with
            | TCube.FrameNull -> (
              (* Cube 's' was not blocked by image of predecessor *)
              let frame =
                match TCube.frame s with
                | Frame i -> TCube.Frame (i-1)
                | _ -> assert false
              in
              let c = TCube.cube z in
              let z = TCube.mk c frame in
              let next_cube = CM.add c (TCube.cube s) next_cube in
              let q = insert (insert q z) s in
              next_cube, frames, q
            )
            | _ -> (
              (* Cube 's' was blocked by image of predecessor *)
              let z =
                generalize solver actlits init predicates frames z
              in
              (* Push z as far forward as possible *)
              let rec push_forward z' =
                match TCube.frame z' with
                | Frame f when f < (depth frames) - 1 -> (
                  let nz =
                    let nxt = TCube.next z' in
                    solve_relative solver actlits predicates frames nxt Default
                  in
                  match TCube.frame nz with
                  | FrameNull -> z'
                  | _ -> push_forward nz
                )
                | _ -> z'
              in
              let z = push_forward z in
              let frames = add_blocked_cube solver sys init frames z in
              let q =
                if (TCube.frame_index s < (depth frames) &&
                    TCube.frame z <> TCube.FrameInf)
                then (
                  insert q (TCube.next s)
                )
                else q
              in
              next_cube, frames, q
            )
          )
          else (
            next_cube, frames, q
          )
        in
        loop predicates next_cube frames q
      )
    )
  in

  let q = insert PriorityQueue.empty s0 in

  loop predicates next_cube frames q


let add_frame f frames =
  Lib.list_insert_at f (List.length frames - 1) frames


let propogate_blocked_cubes solver actlits in_sys param sys prop_name predicates frames =
  let init = get_init base_offset in
  let rec loop frames k =
    if k < depth frames then (
      let frames =
        CS.fold
          (fun c frames' ->
            handle_events in_sys param sys prop_name ;
            let s =
              let tc = TCube.mk c (Frame (k+1)) in
              solve_relative solver actlits predicates frames' tc NoInd
            in
            (* Move the cube in the frames of this fold, not in those the
               loop was entered with: the latter undid the earlier moves of
               the round, leaving the later queries of the round justified by
               clauses the frames no longer had, and a frame could be found
               empty, and the frames after it inductive, when they were not *)
            if TCube.frame s <> TCube.FrameNull then
              add_blocked_cube solver sys init frames' s
            else
              frames'
          )
          (List.nth frames k |> Frame.cubes)
          frames
      in
      if List.nth frames k |> Frame.is_empty then (
        Some (get_invariants init frames (k+1)), frames
      )
      else (
        loop frames (k+1)
      )
    )
    else (
      None, frames
    )
  in
  loop frames 1


(* [sys_features] are the features of the terms of [sys], see [features] *)
let main_ic3ia fwd sys_features prop in_sys param sys =

   (* The clauses of an earlier run in the domain are of another system *)
   Term.TermHashtbl.reset (clause_logics ()) ;

   let solver, actlits = mk_solver sys_features sys in

   let prop_name = prop.Property.prop_name in

   let init = get_init base_offset in

   let prop = Term.mk_or [prop.Property.prop_term; init] in

   let predicates =
     add_predicates solver TS.empty
       (Term.get_atoms prop |> TS.add init)
   in

   SMTSolver.trace_comment solver
     (Format.sprintf "Checking property: %s" prop_name);

   let frames =
     Frame.mk_frame init :: [Frame.empty]
   in

   let next_cube = CM.empty in

   try (

    let rec loop predicates next_cube frames =
      match get_bad_cube solver actlits predicates frames prop with
      | Some cube -> (
        let s =
          TCube.mk cube (TCube.Frame (depth frames))
        in
        let predicates, next_cube, frames =
          block_cube fwd solver actlits in_sys param sys prop_name sys_features predicates next_cube frames s
        in
        loop predicates next_cube frames
      )
      | None -> (
        let frames = add_frame Frame.empty frames in

        Debug.ic3 "Number of frames: %d" (List.length frames);
        
        SMTSolver.trace_comment solver
          (Format.sprintf "Number of frames: %d" (List.length frames)) ;

        match propogate_blocked_cubes solver actlits in_sys param sys prop_name predicates frames with
        | None, frames -> loop predicates next_cube frames
        | Some invariants, _ -> invariants
      )
    in

    let invariants = loop predicates next_cube frames in
    
    (* The certificate of every invariant is all of them, checked once *)
    let clauses = cert_in_logic invariants in
    invariants |> List.iter (report_invariant sys (fun () -> clauses)) ;

    let cert = 1, Term.mk_and invariants in

    KEvent.prop_status
      (Property.PropInvariant cert)
      in_sys
      param
      sys
      prop_name
   )
   with
   | Counterexample cex_path -> (

    KEvent.prop_status 
      (Property.PropFalse (Model.trace_of_path cex_path))
      in_sys
      param 
      sys 
      prop_name;

    KEvent.log
      L_info 
      "Property %s disproved by IC3IA"
      prop_name
   ) 
   
  | Terminate -> ();

   SMTSolver.delete_instance solver

(* The features of the terms of [sys], which [TransSys.mk_trans_sys]
   infers *)
let features sys =
  match TransSys.get_logic sys with
  | `Inferred l -> l
  | `SMTLogic _ | `None -> assert false

let main fwd slice_to_prop prop in_sys param sys =

  let param = Analysis.param_clone param in

  let sys =
    if Flags.slice_nodes () == `On && slice_to_prop then (
      (* Only slice if the property was already present in the original input system.
         The current slicing procedure works on the input system, not the transition system *)
      match prop.Property.prop_source with
      | Instantiated _ -> sys
      (* Instantiated properties are only included in the transition system *)
      | Assumption _ -> sys
      (* An instantiated var, local sofar var, is involved. *)
      | Generated (None, _, _) -> sys
        (* Currently, only generated properties with an associated position were already
           present in the original input system *)
      | _ -> fst (InputSystem.trans_sys_of_analysis ~slice_to_prop:prop in_sys param)
    )
    else sys
  in
  (*Format.printf "%a" (TransSys.pp_print_subsystems true) sys;*)

  let open TermLib in
  let open TermLib.FeatureSet in
  let l = features sys in

  (if mem A l && mem Q l then
    (* The array encoding turns selects into applications of an uninterpreted
       function over an uninterpreted sort. Quantifying over those is beyond
       what the interpolating solvers handle reliably: MathSAT answers such
       queries unsoundly, which makes IC3IA report spurious counterexamples. *)
    let msg =
      Format.sprintf
        "IC3IA disabled for property %s: quantified formulas over arrays are not supported."
        prop.Property.prop_name
    in
    raise (UnsupportedFeature msg)
  else if TransSys.subsystem_includes_rec_fun_def sys then
    (* The definitions are part of the concrete unrolling the interpolating
       solver refines the abstraction on, and the interpolating solvers do
       not take them *)
    let msg =
      Format.sprintf "IC3IA disabled for property %s: system includes a recursive function \
        defined at the SMT level."
        prop.Property.prop_name
    in
    raise (UnsupportedFeature msg) ) ;

  (* Note: the functional congruence instances that enforce determinism of
     (abstracted) functions with container-typed arguments are part of the
     transition queries ([sys_def]) and of the concrete unrolling that
     validates counterexamples ([refine]), so these systems are supported
     (see [TransSys.fn_congruence_instances]). *)

  (* With Z3qe and cvc5qe, IC3IA runs twice for each property, forward and
     backward (see [Kind2Flow.create_processes]), and the checks below are
     the same in both directions. The backward instance reports the decline,
     as the only instance that runs with the other solvers does, and the
     forward one ends quietly, so that each property gets one warning. *)
  let decline msg =
    if fwd then raise KEvent.Terminate else raise (UnsupportedFeature msg)
  in

  (* The checks look at [sys], the system the property is checked on, which
     slicing reduces to what the property depends on: an abstract function
     of the node that the property does not depend on is not in it. *)
  let check_system_is_supported itp_solver =
    if TransSys.subsystem_includes_function_symbol sys then
      let msg =
        Format.sprintf "IC3IA (%s) disabled for property %s: system includes an abstract function. %s"
          (Flags.Smt.string_of_itp_solver itp_solver) prop.Property.prop_name
          (itp_solver_advice sys l itp_solver)
      in
      decline msg
  in

  (* Arrays are encoded with an uninterpreted sort and an uninterpreted select
     function, which the quantifier elimination tactics behind these
     interpolating solvers reject. Unlike the solvers that refuse the encoding
     when the interpolating instance is created (handled in [refine]), these
     fail in the middle of computing an interpolant, so rule them out here. *)
  let check_arrays_are_supported itp_solver =
    if mem A l then
      let msg =
        Format.sprintf "IC3IA (%s) disabled for property %s: arrays are not supported. %s"
          (Flags.Smt.string_of_itp_solver itp_solver) prop.Property.prop_name
          (itp_solver_advice sys l itp_solver)
      in
      decline msg
  in

  (* Of the interpolating solvers, only SMTInterpol supports them *)
  (match Flags.Smt.itp_solver () with
  | `SMTInterpol_SMTLIB -> ()
  | itp_solver ->
    if mem DT l then
      decline
        (Format.sprintf
           "IC3IA (%s) disabled for property %s: algebraic datatypes are not \
            supported. %s"
           (Flags.Smt.string_of_itp_solver itp_solver) prop.Property.prop_name
           (itp_solver_advice sys l itp_solver))) ;

  (match Flags.Smt.itp_solver () with
  | (`cvc5_QE | `Z3_QE) as s -> check_system_is_supported s ; check_arrays_are_supported s
  | `MathSAT_SMTLIB as s -> (
    if mem BV l && (mem IA l || mem RA l) then
      let msg =
        Format.sprintf
          "IC3IA (MathSAT) disabled for property %s: MathSAT does not support \
           programs with both integers/reals and machine integers. %s"
           prop.Property.prop_name (itp_solver_advice sys l s)
      in
      raise (UnsupportedFeature msg)
  )
  | _ -> () ) ;

  main_ic3ia fwd l prop in_sys param sys
