(* This file is part of the Kind 2 model checker.

   Copyright (c) 2015-2018 by the Board of Trustees of the University of Iowa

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


exception Unknown
exception Timeout
exception Exiting
exception Killed

(* Raised by [get_interpolants] when the solver answers `unsupported` *)
exception Unsupported_interpolants
exception Died = SMTLIBSolver.Died


module IntMap = Map.Make(
  struct type t = int let compare = compare end
)


(* Generate next unique identifier. Atomic so that solver instances
   created concurrently in different domains get distinct identifiers. *)
let gentag =
  let r = Atomic.make 0 in
  fun () -> Atomic.fetch_and_add r 1 + 1


(* Instantiate module for SMTLIB2 solvers with drivers *)
module BitwuzlaSMTLIB : SolverSig.S = SMTLIBSolver.Make (BitwuzlaDriver)
module CVC5SMTLIB : SolverSig.S = SMTLIBSolver.Make (CVC5Driver)
module MathSATSMTLIB : SolverSig.S = SMTLIBSolver.Make (MathSATDriver)
module OpenSMTSMTLIB : SolverSig.S = SMTLIBSolver.Make (OpenSMTDriver)
module SMTInterpolSMTLIB : SolverSig.S = SMTLIBSolver.Make (SMTInterpolDriver)
module Yices2SMTLIB : SolverSig.S = SMTLIBSolver.Make (Yices2SMT2Driver)
module Z3SMTLIB : SolverSig.S = SMTLIBSolver.Make (Z3Driver)

(* SMT expression *)
type expr = SMTExpr.t


(* Solver instance *)
type t = { 
  (* Type of SMT solver *)
  solver_kind : Flags.Smt.solver ;
  (* Solver instance *)
  solver_inst : (module SolverSig.Inst) ;
  (* Hashtable associating generated names to terms *)
  term_names : (int, expr) Hashtbl.t ;
  (* Unique identifier for solver instance *)
  id : int ;
  (* Set when the solver is taken out of the registry to be killed from
     outside (see [set_aside]) *)
  killed : bool Atomic.t ;
  mutable next_assumption_id : int ;
  mutable last_assumptions : Term.t array ;
}

(** All solver instances created are stored in this map from solver id to
solver and the identifier of the domain that created it. The main goal of
this is to have all the live solver instances in one place so that we can
kill everyone easily in case of unexpected shutdown, and so that the
supervisor can unblock an engine domain that is stuck in a solver call by
killing the underlying solver process.

Guarded by [all_solvers_lock]: solvers are created and destroyed
concurrently by all engine domains.

See [destroy_all]. *)
let all_solvers = ref IntMap.empty
let all_solvers_lock = Mutex.create ()

(* The solvers killed from outside, by [kill_solvers_of_domain] or
   [destroy_all_of_process], whose pipes are still open, in the same form
   as [all_solvers].

   The killer leaves the pipes alone: the domain that owns the solver may
   be reading them at that moment. That domain closes them, when it
   deletes the solver or when it exits through [destroy_all], whichever
   comes first. An engine stopped by having its solvers killed does not
   delete them, it exits.

   Guarded by [all_solvers_lock], like [all_solvers]: a solver moves from
   one to the other in a single acquisition, so that its owner always
   finds it in one of them until it disposes of it. *)
let killed_solvers = ref IntMap.empty

(* Latched by [destroy_all_of_process]: no solver may be created from
   then on.

   The sweep before the process exits is only final if nothing can
   start a solver behind it. Something can: an engine the supervisor
   gave up on keeps running in the background, and it dies with the
   process rather than at a point we choose. A solver it starts after
   the sweep is left running, with nobody to kill it.

   Such a solver outlives Kind 2, and on Windows it holds the standard
   output of Kind 2 open, since a child there inherits every
   inheritable handle rather than only the ones it was given. Whoever
   reads that output, the regression harness for one, then waits for an
   end that never comes, long after Kind 2 itself is gone.

   Guarded by [all_solvers_lock], like the map: it has to be read and
   the registration decided in one go, or the two could interleave and
   let exactly the solver this bars through. *)
let no_new_solvers = ref false

(** Registers a solver, owned by the calling domain. Raises [Exiting]
    if the process is on its way out, in which case the caller must
    dispose of the instance it just created: past that point nothing
    else will. *)
let add_solver ( { id } as solver ) =
  let owner = (Domain.self () :> int) in
  Mutex.protect all_solvers_lock (fun () ->
    if !no_new_solvers then raise Exiting ;
    all_solvers := IntMap.add id (owner, solver) !all_solvers)

(** Forgets a solver, and says what is left for its owner to do.
    [`Live] if it was still registered: the process is the owner's to
    dispose of. [`Killed] if it was killed from outside: the process is
    gone, but the pipes to it are left to close. [`Gone] if it was
    disposed of already.

    Tested and removed in one go, under the lock, since the supervisor
    may take the solver out of the registry concurrently and kill a
    process that the owner then must not touch again. *)
let drop_solver { id } =
  Mutex.protect all_solvers_lock (fun () ->
    if IntMap.mem id !all_solvers then (
      all_solvers := IntMap.remove id !all_solvers ;
      `Live
    ) else if IntMap.mem id !killed_solvers then (
      killed_solvers := IntMap.remove id !killed_solvers ;
      `Killed
    ) else `Gone)

(* Set while the supervisor is terminating the engines of an analysis.
   Solver instances are then killed outright instead of shut down
   gracefully: the engine processes and their solvers used to be
   killed, and waiting for each solver to exit on an [(exit)] command
   delays the end of the analysis. *)
let shutting_down = Atomic.make false
let set_shutting_down b = Atomic.set shutting_down b

(* Destroys a solver instance, from the domain that owns it. A solver
   killed outright still has its pipes open, and nothing else will close
   them. *)
let destroy s =
  let module S = (val s.solver_inst) in
  if Atomic.get shutting_down then (
    S.kill_instance () ;
    S.close_channels ()
  )
  else S.delete_instance ()

(* Closes the pipes to a solver killed from outside *)
let close_channels s =
  let module S = (val s.solver_inst) in
  S.close_channels ()

(* Disposes of a solver instance, from the domain that owns it.

   Whoever takes a solver out of the registry disposes of its process:
   the owner here, if it is still registered. A solver killed from
   outside has only its pipes left to close (see [killed_solvers]). *)
let dispose s =
  match drop_solver s with
  | `Live -> destroy s
  | `Killed -> close_channels s
  | `Gone -> ()

(* Raise an exception on error responses from the SMT solver.

   A response that parsed came from the solver, kill or no kill: a
   solver killed from outside does not answer, it fails the command, on
   a reply cut short or a closed pipe, and [Guard] turns that into
   [Killed]. Looking at [s.killed] here would take a genuine error for
   the kill when the kill lands between the reply being read and this
   check, and the error would go unreported. *)
let fail_on_smt_error s = function

  | `Timeout -> dispose s ; raise Timeout

  | `Error e -> 
    raise (Failure ("SMT solver failed: " ^ e))

  | `Unsupported -> 
    raise 
      (Failure 
         ("SMT solver reported not implemented"))

  | `NoResponse ->
    raise 
      (Failure 
         ("SMT solver did not produce a reply"))

  | _ -> ()

let smt_error s = function

  | `Timeout -> dispose s ; raise Timeout

  | `Error e -> 
    raise (Failure ("SMT solver failed: " ^ e))

  | _ -> assert false

(* Format for named literals in unsat core for check-sat with
   assumptions *)
let unsat_core_namespace = "c"
    
(* ******************************************************************** *)
(* Creating and finalizing a solver instance                            *)
(* ******************************************************************** *)

let bool_of_bool_option = function
  | None -> false
  | Some b -> b

let bool_of_int_option = function
  | None -> 0
  | Some i -> i

(* The instance [I] of a solver, whose commands raise [Killed] instead of
   failing once [killed] is set. A solver killed from outside fails in the
   middle of a command, on a reply that ends early or a pipe that is closed,
   with [Died] if the process is found gone by then, or as it would on an
   error of its own: only the flag tells a kill from outside apart.
   A reply that parsed is not covered, on purpose: the solver gave it
   before it died, and it is reported as what it is (see
   [fail_on_smt_error]). *)
module Guard
    (I : SolverSig.Inst) (K : sig val killed : bool Atomic.t end) :
  SolverSig.Inst =
struct
  module Conv = I.Conv

  (* The exceptions of a solver process that is gone *)
  let guard f =
    try f () with
    | Failure _ | End_of_file | Sys_error _ | Unix.Unix_error _ | Died _
      when Atomic.get K.killed -> raise Killed

  let delete_instance = I.delete_instance
  let kill_instance = I.kill_instance
  let pid = I.pid
  let close_channels = I.close_channels
  let declare_sort s = guard (fun () -> I.declare_sort s)
  let declare_fun f a r = guard (fun () -> I.declare_fun f a r)
  let define_fun f v r t = guard (fun () -> I.define_fun f v r t)
  let define_funs_rec d = guard (fun () -> I.define_funs_rec d)
  let assert_expr e = guard (fun () -> I.assert_expr e)
  let assert_soft_expr e w = guard (fun () -> I.assert_soft_expr e w)
  let push n = guard (fun () -> I.push n)
  let pop n = guard (fun () -> I.pop n)
  let check_sat ?timeout () = guard (fun () -> I.check_sat ?timeout ())
  let check_sat_assuming e = guard (fun () -> I.check_sat_assuming e)
  let check_sat_assuming_supported = I.check_sat_assuming_supported
  let get_value e = guard (fun () -> I.get_value e)
  let get_model () = guard I.get_model
  let get_unsat_core () = guard I.get_unsat_core
  let get_unsat_assumptions () = guard I.get_unsat_assumptions
  let execute_custom_command c a n =
    guard (fun () -> I.execute_custom_command c a n)
  let execute_custom_check_sat_command c =
    guard (fun () -> I.execute_custom_check_sat_command c)
  let trace_comment = I.trace_comment
end

(* Create a new instance of an SMT solver, declare all currently created
   uninterpreted function symbols *)
let create_instance
    ?timeout
    ?produce_models
    ?produce_proofs
    ?produce_unsat_cores
    ?produce_unsat_assumptions
    ?minimize_cores
    ?produce_interpolants
    l
    kind =

  (* New identifier for solver instance *)
  let id = gentag () in

  (* Module for parameters of solver instance *)
  let module Params = 
  struct
    let timeout = bool_of_int_option timeout
    let produce_models = bool_of_bool_option produce_models
    let produce_proofs = bool_of_bool_option produce_proofs
    let produce_unsat_cores = bool_of_bool_option produce_unsat_cores
    let produce_unsat_assumptions = bool_of_bool_option produce_unsat_assumptions
    let minimize_cores = bool_of_bool_option minimize_cores
    let produce_interpolants = bool_of_bool_option produce_interpolants
    let logic = l
    let id = id
  end
  in

  (* Module for solver from options *)
  let fomodule =
    match kind with
    | `Bitwuzla_SMTLIB -> (module BitwuzlaSMTLIB.Create(Params) : SolverSig.Inst)
    | `cvc5_SMTLIB -> (module CVC5SMTLIB.Create(Params) : SolverSig.Inst)
    | `MathSAT_SMTLIB -> (module MathSATSMTLIB.Create(Params) : SolverSig.Inst)
    | `OpenSMT_SMTLIB -> (module OpenSMTSMTLIB.Create(Params) : SolverSig.Inst)
    | `SMTInterpol_SMTLIB -> (module SMTInterpolSMTLIB.Create(Params) : SolverSig.Inst)
    | `Yices2_SMTLIB ->  (module Yices2SMTLIB.Create(Params) : SolverSig.Inst)
    | `Z3_SMTLIB -> (module Z3SMTLIB.Create(Params) : SolverSig.Inst)
    | `detect -> assert false
  in

  let killed = Atomic.make false in

  (* Return solver instance *)
  let solver =
    { solver_kind = kind;
      solver_inst =
        (let module I = (val fomodule) in
         (module Guard (I) (struct let killed = killed end)
           : SolverSig.Inst));
      term_names = Hashtbl.create 19;
      id = id;
      killed;
      next_assumption_id = 0;
      last_assumptions = [| |]; }
  in

  (* The solver process is already running: it is started by the
     functor application above, before there is anything to register.
     If the sweep has been and gone, kill it here, since it would
     otherwise be the one solver that outlives Kind 2. *)
  ( try add_solver solver with Exiting ->
      (* Only the process is disposed of. The pipes to it go with the
         process image moments later, and there is no instance left to
         close them through. *)
      let module S = (val fomodule) in
      S.kill_instance () ;
      raise Exiting ) ;

  solver

(* Delete a solver instance *)
let delete_instance = dispose

(* Destroys all live solvers owned by the calling domain, and closes
   the pipes to those of its solvers that were killed from outside. *)
let destroy_all () =
  let self = (Domain.self () :> int) in
  let mine map =
    let mine, others =
      IntMap.partition (fun _ (owner, _) -> owner = self) !map
    in
    map := others ;
    mine
  in
  let live, killed =
    Mutex.protect all_solvers_lock (fun () ->
      let live = mine all_solvers in
      live, mine killed_solvers)
  in
  IntMap.iter (fun _ (_, s) -> destroy s) live ;
  IntMap.iter (fun _ (_, s) -> close_channels s) killed

(* Sets aside the given entries, just taken out of the registry to be
   killed from outside. They are marked, so that the command their owner
   is in raises [Killed], and their pipes are left for the owner to close
   (see [killed_solvers]).

   Called under [all_solvers_lock], in the same acquisition that takes
   the entries out of the registry. *)
let set_aside entries =
  IntMap.iter (fun _ (_, s) -> Atomic.set s.killed true) entries ;
  killed_solvers := IntMap.union (fun _ e _ -> Some e) entries !killed_solvers ;
  entries

(* Kills the solver processes of the given registry entries, without
   interacting with them. *)
let kill_entries entries =
  IntMap.iter
    (fun _ (_, s) ->
      let module S = (val s.solver_inst) in
      S.kill_instance ())
    entries

(* Destroys every live solver of the whole process and bars any
   further one. Only for final cleanup before the process exits.

   Solvers are killed rather than asked to exit: nothing is left to
   compute, and an engine that was given up on may still be inside a
   call to one of them.

   Latching [no_new_solvers] under the lock that guards the map is what
   makes the sweep final. A solver registering at that moment either
   makes it into the map, and is killed here, or finds the latch set
   and kills itself; there is no in between. *)
let destroy_all_of_process () =
  let entries =
    Mutex.protect all_solvers_lock (fun () ->
      no_new_solvers := true ;
      let entries = !all_solvers in
      all_solvers := IntMap.empty ;
      set_aside entries)
  in
  kill_entries entries

(* Kills the solver processes owned by the given domain without
   interacting with them. Used by the supervisor to unblock an engine
   domain that does not react to a termination message because it is
   stuck in a solver call. *)
let kill_solvers_of_domain owner =
  let entries =
    Mutex.protect all_solvers_lock (fun () ->
      let mine, others =
        IntMap.partition (fun _ (owner', _) -> owner' = owner) !all_solvers
      in
      all_solvers := others ;
      set_aside mine)
  in
  kill_entries entries

(* The live solvers, as the domain that owns each and the identifier of
   its process *)
let solver_pids_by_domain () =
  Mutex.protect all_solvers_lock (fun () ->
    IntMap.fold
      (fun _ (owner, s) acc ->
        let module S = (val s.solver_inst) in
        (owner, S.pid ()) :: acc)
      !all_solvers [])

(* Return the unique identifier of the solver instance *)
let id_of_instance { id } = id

(* ******************************************************************** *)
(* Declarations                                                         *)
(* ******************************************************************** *)

(* Declare an uninterpreted sort symbol *) 
let declare_sort s sort =
  let module S = (val s.solver_inst) in
  fail_on_smt_error s (S.declare_sort sort)


(* Declare an uninterpreted function symbol *) 
let declare_fun s uf_symbol =
  let module S = (val s.solver_inst) in

  fail_on_smt_error s
    (S.declare_fun
       (UfSymbol.smtlib_string_of_uf_symbol uf_symbol)
       (UfSymbol.arg_type_of_uf_symbol uf_symbol)
       (UfSymbol.res_type_of_uf_symbol uf_symbol))


(* Define an uninterpreted function symbol *)
let define_fun s uf_symbol vars term =
  let module S = (val s.solver_inst) in

  fail_on_smt_error s
    (S.define_fun
       (UfSymbol.smtlib_string_of_uf_symbol uf_symbol)
       vars
       (UfSymbol.res_type_of_uf_symbol uf_symbol)
       (S.Conv.smtexpr_of_term term))


(* Define a group of (mutually) recursive function symbols. A group whose
   bodies apply no symbol of the group is not recursive, and its functions
   are defined one by one with [define-fun] instead: a solver expands such a
   definition as a macro, while it unfolds a function of [define-funs-rec]
   on demand, as many times as the search needs, which is far more costly
   for a function a recursive definition applies at every unfolding (see
   [LustreFunDefs]). *)
let define_funs_rec s defs =
  let module S = (val s.solver_inst) in

  let group =
    List.fold_left
      (fun acc (uf_symbol, _, _) -> UfSymbol.UfSymbolSet.add uf_symbol acc)
      UfSymbol.UfSymbolSet.empty defs
  in
  let recursive =
    List.exists
      (fun (_, _, term) ->
         not
           (UfSymbol.UfSymbolSet.disjoint group (Term.uf_symbols_of_term term)))
      defs
  in

  if not recursive then
    List.iter (fun (uf_symbol, vars, term) -> define_fun s uf_symbol vars term)
      defs
  else

  fail_on_smt_error s
    (S.define_funs_rec
       (List.map (fun (uf_symbol, vars, term) ->
          UfSymbol.smtlib_string_of_uf_symbol uf_symbol,
          vars,
          UfSymbol.res_type_of_uf_symbol uf_symbol,
          S.Conv.smtexpr_of_term term
        ) defs))



(* ******************************************************************** *)
(* Primitives                                                           *)
(* ******************************************************************** *)

(* Assert an SMT expression *)
let assert_expr s expr =
  let module S = (val s.solver_inst) in
  (* Assert SMT expression in solver instance and fail on error *)
  fail_on_smt_error s (S.assert_expr expr)

(* Assert-soft an SMT expression *)
let assert_soft_expr s expr weight =
  let module S = (val s.solver_inst) in
  (* Assert-soft SMT expression in solver instance and fail on error *)
  fail_on_smt_error s (S.assert_soft_expr expr weight)

(* Convert a term to an SMT expression and assert *)
let assert_term s term =
  let module S = (val s.solver_inst) in

  (* Convert term to SMT expression *)
  let expr = S.Conv.smtexpr_of_term term in

  (* Assert SMT expression in solver instance and fail on error *)
  fail_on_smt_error s (S.assert_expr expr)

(* Convert a term to an SMT expression and assert-soft *)
let assert_soft_term s term weight =
  let module S = (val s.solver_inst) in

  (* Convert term to SMT expression *)
  let expr = S.Conv.smtexpr_of_term term in

  (* Assert SMT expression in solver instance and fail on error *)
  fail_on_smt_error s (S.assert_soft_expr expr weight)


(* Name a term with a fresh name, convert to an SMT expression and
   assert, returning the name *)
let assert_named_term s term = 

  let term_name, term' = Term.mk_named term in

  Hashtbl.add s.term_names term_name term;

  assert_term s term'


let assert_named_term_wr s term =
  
  let term_name, term' = Term.mk_named term in
  
  Hashtbl.add s.term_names term_name term;
  
  assert_term s term';
  
  "t" ^ (string_of_int term_name)



(* Push a new scope to the context and fail on error *)
let push ?(n = 1) s =
  let module S = (val s.solver_inst) in
  fail_on_smt_error s (S.push n) 

(* Pop a new scope from the context and fail on error *)
let pop ?(n = 1) s =
  let module S = (val s.solver_inst) in
  fail_on_smt_error s (S.pop n)


(* ******************************************************************** *)
(* Satisfiability checks                                                *)
(* ******************************************************************** *)

let prof_check_sat ?(timeout = 0) s =
  let module S = (val s.solver_inst) in
  Stat.start_timer Stat.smt_check_sat_time;
  let res = S.check_sat ~timeout () in
  Stat.record_time Stat.smt_check_sat_time;
  res

let prof_check_sat_assuming s exprs =
  let module S = (val s.solver_inst) in
  Stat.start_timer Stat.smt_check_sat_time;
  let res = S.check_sat_assuming exprs in
  Stat.record_time Stat.smt_check_sat_time;
  res

(* Whether the warning of [check_values] was given: once is enough *)
let quantified_value_reported = Atomic.make false

(* Warn if a value is a quantified formula. A solver may give one, instead of
   true or false, for a term whose value it did not decide.

   Kind 2 goes on without the value, so nothing else would tell that the
   solver failed to compute it. This is where all the values are read. *)
let check_values s values =
  if not (Atomic.get quantified_value_reported) then
    match List.find_opt (fun (_, v) -> Term.has_quantifier v) values with
    | Some (term, value)
      when not (Atomic.exchange quantified_value_reported true) ->
      KEvent.log L_warn
        "%s gave a quantified formula as the value of a term. \
         Kind 2 goes on without the value, but may prove less."
        (Flags.Smt.string_of_solver s.solver_kind) ;
      KEvent.log L_info "@[<hv 2>The value of@ %a@ is@ %a@]"
        Term.pp_print_term term Term.pp_print_term value
    | _ -> ()

let prof_get_value s e =
  let module S = (val s.solver_inst) in
  Stat.start_timer Stat.smt_get_value_time;
  let res = S.get_value e in
  Stat.record_time Stat.smt_get_value_time;
  (match res with `Values values -> check_values s values | _ -> ());
  res

let prof_get_model s e =
  let module S = (val s.solver_inst) in
  Stat.start_timer Stat.smt_get_value_time;
  let res = S.get_model e in
  Stat.record_time Stat.smt_get_value_time;
  res

let prof_get_unsat_core s =
  let module S = (val s.solver_inst) in
  Stat.start_timer Stat.smt_get_unsat_core_time;
  let res = S.get_unsat_core () in
  Stat.record_time Stat.smt_get_unsat_core_time;
  res

let prof_get_unsat_assumptions s =
  let module S = (val s.solver_inst) in
  Stat.start_timer Stat.smt_get_unsat_core_time;
  let res = S.get_unsat_assumptions () in
  Stat.record_time Stat.smt_get_unsat_core_time;
  res

let trace_comment s c =
  let module S = (val s.solver_inst) in
  S.trace_comment c



(* Check satisfiability of current context *)
let check_sat ?(timeout = 0) s = 

  (* Check satisfiability *)
  match prof_check_sat ~timeout s with 

  (* Return true if satisfiable *)
  | `Sat -> true

  (* Return false if unsatisfiable *)
  | `Unsat -> false

  (* Fail on unknown *)
  | `Unknown -> raise Unknown

  (* Fail on error *)
  | r -> smt_error s r


let [@ocaml.warning "-27"] model_of_smt_values conv_left type_left s smt_values = 
  let module S = (val s.solver_inst) in

  (* Create hash table with size matching the number of values *)
  let model = Model.create (List.length smt_values) in

  (* Add all variable term pairs to the hash table *)
  List.iter

    (* Convert a pair of SMT expressions to a variable and a term, and
       add to the hash table *)
    (function (v, e) ->

      (* Convert expression on lhs to a variable and expression on rhs
         to a term *)
      let v', e' = 
        let t = S.Conv.var_term_of_smtexpr v in
        (* TODO: deal with arrays *)
        assert (Term.is_free_var t);
        Term.free_var_of_term t, S.Conv.term_of_smtexpr e 
      in

      (* Get types of variable and term *)
      let tv', te' = 
        Var.type_of_var v', Term.type_of_term e'
      in

      (* Hack to make integer values match reals *)
      let e'' =

        if 

          (* Rhs is of type real, variable is of type integer? *)
          Type.is_real tv' && 
          (Type.is_int te' || Type.is_int_range te')
          
        then

          (* Convert term to a real *)
          if Term.is_numeral e' then (
            let bint = Numeral.to_big_int (Term.numeral_of_term e') in
            Term.mk_dec (Decimal.of_big_int bint)
          )
          else Term.mk_to_real e'

        else
          
          (* Return term as is *)
          e'

      in        

      (* Add assignment to hash table *)
      Var.VarHashtbl.add model.Model.vars v' (Model.Term e''))

    (* Iterate over all pairs from get-value call *)
    smt_values;

  (* Return hash table *)
  model


(*let eval_array_vars v smt_model =

  let uf_sym = Var.unrolled_uf_of_state_var_instance v in

  (* let ty = Var.type_of_var v in *)
  (* match Type.node_of_type ty with *)
  (* | Type.Array (te, ti) -> *)
  (*   let select_s = *)
  (*     Format.asprintf "|uselect(%a,%a)|" *)
  (*       Type.pp_print_type ti Type.pp_print_type te in *)
  (*   let select_uf = UfSymbol.mk_uf_symbol select_s [ty; ti] te in *)
  (*   let select_lambda = *)
  (*     match List.assq select_uf smt_model with *)
  (*     | Model.Lambda l -> l | Model.Term _ -> assert false in *)
  (*   (match List.assq uf_sym smt_model with *)
  (*    | Model.Term t -> Model.Lambda (Term.partial_eval_lambda select_lambda [t]) *)
  (*    | Model.Lambda  _ -> assert false) *)

  (* | _ -> *) List.assq uf_sym smt_model


let model_of_smt_model s smt_model vars = 

  (* Create hash table with size matching the number of values *)
  let model = Var.VarHashtbl.create (List.length smt_model) in

  (* Add all variable term pairs to the hash table *)
  List.iter
    (fun v ->
       let uf_sym = Var.unrolled_uf_of_state_var_instance v in
       try Var.VarHashtbl.add model v (List.assq uf_sym smt_model)
       with Not_found -> ()

(*
         KEvent.log L_debug "No assignment to %a" Var.pp_print_var v;

         assert false
*)
    )
    vars;

  model*)
  

let [@ocaml.warning "-27"] partial_model_of_smt_model s smt_model =

  (* Create hash table with size matching the number of values *)
  let model = Model.create (List.length smt_model) in

  (* Add all variable term pairs to the hash table *)
  List.iter
    (fun (uf_sym, t_or_l) -> 
       
       try 

         let var = Var.state_var_instance_of_uf_symbol uf_sym in
         
         Var.VarHashtbl.add model.Model.vars var t_or_l

       with Not_found -> ())
    smt_model;

  model
  

(* Raise when encountering an array variable to switch to get-model
   instead of get-value *)
(* exception Var_is_array *)


(* range as list of integers *)
let range (l, u) =
  let rec aux acc u =
    if u < l then acc
    else
      aux (u :: acc) (u - 1) in
  aux [] u


(* Cross product between lists of elements *)

let cross_2 l1 l2 =
  List.fold_left (fun acc i1 ->
      List.fold_left (fun acc i2 -> (i1 :: i2) :: acc) acc l2
    ) [] l1
    
let cross ll = List.fold_left (fun acc l -> cross_2 l acc) [[]] ll


(* How many elements of arrays a model is read with at most, and what
   happens to the arrays past that *)
type array_limit = [ `Raise of int | `Omit of int ]

exception Too_many_array_elements

(* The limit for the models of the engines: an array has [2^w] elements
   for an index of [w] bits, and they are read one by one *)
let max_array_elements = 1 lsl 16

(* Get values of terms in the current context, in one query: the values
   are those of the terms in order, whatever terms the solver repeats *)
(* As [get_term_values_at_once], given the type of each term *)
let get_typed_term_values_at_once s typed_terms =
  let module S = (val s.solver_inst) in
  if typed_terms = [] then [] else
  (* SMTInterpol gives one value for an expression that is in the query twice:
     each is in it once. Different terms may be printed as the same
     expression. *)
  let indexes = Hashtbl.create 17 in
  let index_of_term = Term.TermHashtbl.create 17 in
  let distinct =
    List.filter_map
      (fun (t, _) ->
         if Term.TermHashtbl.mem index_of_term t then None else
         let expr = S.Conv.smtexpr_of_term t in
         let str = S.Conv.string_of_expr expr in
         match Hashtbl.find_opt indexes str with
         | Some i -> Term.TermHashtbl.add index_of_term t i ; None
         | None ->
           let i = Hashtbl.length indexes in
           Hashtbl.add indexes str i ;
           Term.TermHashtbl.add index_of_term t i ;
           Some expr)
      typed_terms
  in
  match
    prof_get_value s distinct
  with
  | `Values m when List.length m = List.length distinct ->
    let values = Array.of_list m in
    List.map (fun (term, ty) ->
      let _, smt_value = values.(Term.TermHashtbl.find index_of_term term) in
      let value = S.Conv.term_of_smtexpr smt_value in
      if
        Type.equal_types (Term.type_of_term value) Type.t_int &&
        Type.equal_types (Lazy.force ty) Type.t_real
      then (term, Term.mk_to_real value)
      else (term, value)
    ) typed_terms
  | `Values _ -> failwith "Unexpected number of values in a get-value response"
  | r -> smt_error s r

let get_term_values_at_once s terms =
  get_typed_term_values_at_once s
    (List.map (fun t -> t, lazy (Term.type_of_term t)) terms)

(* Set the values of [applications] in the model. Those of a division are
   read only if its divisor is zero.

   The types of the terms are those the symbols give: the arguments share
   their subterms with lets (see [TransSys.applications_of_bounds]), which
   [Term.type_of_term] would take apart again at every node. *)
let set_application_values s model applications =
  (* Reduced to the form the evaluation gives to a constant *)
  let constants typed_terms =
    get_typed_term_values_at_once s typed_terms
    |> List.map (fun (_, value) -> Simplify.simplify_term [] value)
  in
  (* The type of the application, and those of its arguments *)
  let types t s args =
    match Symbol.node_of_symbol s with
    | `UF uf ->
      lazy (UfSymbol.res_type_of_uf_symbol uf),
      List.map Lazy.from_val (UfSymbol.arg_type_of_uf_symbol uf)
    | `INTDIV | `MOD -> lazy Type.t_int, List.map (fun _ -> lazy Type.t_int) args
    | `DIV -> lazy Type.t_real, List.map (fun _ -> lazy Type.t_real) args
    | _ ->
      lazy (Term.type_of_term t),
      List.map (fun a -> lazy (Term.type_of_term a)) args
  in
  (* An application without arguments is a constant symbol *)
  let destruct t =
    match Term.destruct t with
    | Term.T.App (s, args) -> s, args
    | Term.T.Const s -> s, []
    | _ -> invalid_arg "set_application_values"
  in
  let is_constant t =
    Term.is_numeral t || Term.is_decimal t || Term.is_bool t
    || Term.is_bitvector t
  in
  let is_zero t =
    if Term.is_numeral t then Numeral.(equal (Term.numeral_of_term t) zero)
    else Term.is_decimal t && Decimal.(equal (Term.decimal_of_term t) zero)
  in
  let divisions, others =
    List.partition_map (fun t ->
      let s, args = destruct t in
      match Symbol.node_of_symbol s, args with
      | (`INTDIV | `DIV | `MOD), [_; d] -> Left (t, d)
      | _ -> Right t
    ) applications
  in
  let divisions_by_zero =
    List.combine divisions
      (constants
         (List.map (fun (t, d) ->
            let s, args = destruct t in
            d, List.nth (snd (types t s args)) 1) divisions))
    |> List.filter_map (fun ((t, _), d) -> if is_zero d then Some t else None)
  in
  let applications = List.rev_append divisions_by_zero others in
  (* The arguments of all the applications, in one query *)
  let args =
    constants
      (List.concat_map (fun t ->
         let s, args = destruct t in
         List.combine args (snd (types t s args))) applications)
  in
  let rec set args applications values =
    match applications, values with
    | t :: applications, value :: values ->
      let s, args_t = destruct t in
      let args_t, args = Lib.list_split (List.length args_t) args in
      if List.for_all is_constant (value :: args_t) then
        Model.set_application model
          (if args_t = [] then t else Term.mk_app s args_t) value ;
      set args applications values
    | _ -> ()
  in
  set args applications
    (constants
       (List.map (fun t ->
          let s, args = destruct t in
          t, fst (types t s args)) applications))


(* Get model of the current context *)
let get_var_values ?array_limit ?(applications = []) s state_var_indexes vars =
  let module S = (val s.solver_inst) in

  (* separate array variables *)
  let sexpr_vars, array_vars =
    List.fold_left (fun (sexpr_vars, array_vars) v ->
        if Var.type_of_var v |> Type.is_array then
          sexpr_vars, v :: array_vars
        else
          (S.Conv.smtexpr_of_var v []) :: sexpr_vars, array_vars
      ) ([], []) vars
  in

  (* Get values of SMT expressions in current context, if any: a get-value
     of no term is an error *)
  let model =
    if sexpr_vars = [] then Model.create 7 else
    match prof_get_value s sexpr_vars with 
    | `Values v -> 

      model_of_smt_values 

        (* Convert an SMT term back to a variable *)
        (fun v -> 
           let t = S.Conv.var_term_of_smtexpr v in

           (* We are sure that there are no array typed variables *)
           assert (Term.is_free_var t); 
           (Term.free_var_of_term t)
        )
        Var.type_of_var s v

      | r -> smt_error s r
  in

  set_application_values s model applications ;

  (* The number of array elements read so far, for [`Raise] *)
  let read = ref 0 in

  (* With the theory of arrays, the solver gives the value of an array as a
     term, exactly, whatever the size of the array: a constant array with
     stores, kept in canonical form. Without it, an array is a function
     symbol, whose value is a function the solver gives in a form of its
     own. The values of all the arrays are asked for at once. *)
  let exact_values =
    let exact = Var.VarHashtbl.create 7 in
    if Flags.Arrays.smt () && Flags.Arrays.read_whole () && array_vars <> []
    then (
      match
        prof_get_value s
          (List.map (fun v -> S.Conv.smtexpr_of_var v []) array_vars)
      with
      | `Values values when List.length values = List.length array_vars ->
        List.iter2 (fun v (_, e) ->
          try
            Var.VarHashtbl.add exact v
              (TermLib.canonical_array_value (Var.type_of_var v)
                 (S.Conv.term_of_smtexpr e))
          with Not_found | Failure _ | Invalid_argument _ -> ()
        ) array_vars values
      | `Values _ -> ()
      | r -> smt_error s r ) ;
    exact
  in
  let exact_value v = Var.VarHashtbl.find_opt exact_values v in

  (* Get model for arrays *)
  (* We obtain the model by first evaluating the bound of the array in the
     current model when it is not fixed. Then we evaluate A[0], ..., A[n] in the
     solver and return a map that represent this as the model *)
  List.iter (fun v ->
    match exact_value v with
    | Some t -> Var.VarHashtbl.add model.Model.vars v (Model.Term t)
    | None ->
      let ty = Var.type_of_var v in 
      assert (Type.is_array ty);
      let offset =
        if Var.is_state_var_instance v then Var.offset_of_state_var_instance v
        else Numeral.zero in
      let indexes = StateVar.StateVarHashtbl.find state_var_indexes
          (Var.state_var_of_state_var_instance v) in

      try
        let bnds =
          List.map (function
          | LustreExpr.Unbound _ ->
            raise Exit
            (* assert false *) (* no models for unbounded arrays *)
          | LustreExpr.Fixed eu
          | LustreExpr.Bound eu ->
            if LustreExpr.is_numeral eu then
              0, LustreExpr.numeral_of_expr eu |> Numeral.to_int |> pred
            else
              (* evaluate value of bound in current model *)
              (* assert (StateVar.is_const svub); *)
              let ub = LustreExpr.unsafe_term_of_expr eu
                        |> Term.bump_state offset
                        |> Eval.eval_term [] model in
              (match ub with
                | Eval.ValNum nu -> 0, Numeral.to_int nu |> pred
                | _ -> assert false)
            ) indexes
        in

        (* The index types of the dimensions, from the outermost one in *)
        let idx_tys = Type.all_index_types_of_array ty in

        (* The elements of the array, checked against the limit before any
           is read *)
        let elements =
          (* Saturated: the dimensions of nested arrays multiply *)
          List.fold_left (fun n (lo, hi) ->
            let d = max 0 (hi - lo + 1) in
            if d <> 0 && n > max_int / d then max_int else n * d) 1 bnds
        in
        ( match array_limit with
          | Some (`Raise limit) ->
            if elements > limit - !read then raise Too_many_array_elements ;
            read := !read + elements
          | Some (`Omit limit) ->
            (* Given no values, as an unbounded array, past the limit *)
            if elements > limit - !read then raise Exit ;
            read := !read + elements
          | None -> () ) ;

        let args_list = cross (List.map range bnds) in
        let vt = Term.mk_var v in
        let sexprs =
          List.map (fun args ->
              (* [cross] gives the indices from the innermost one out *)
              List.fold_left Term.mk_select
                vt (List.mapi (fun k i ->
                        Model.term_of_index (List.nth idx_tys k) i)
                      (List.rev args))
              |> Term.convert_select
              |> S.Conv.smtexpr_of_term
            ) args_list in

        let values =
          if sexprs = [] then [] (* when the size of the array is 0 in the model *)
          else match prof_get_value s sexprs with
            | `Values v -> v
            | r -> smt_error s r
        in

        let m =
          List.fold_left (fun acc (t, e) ->
              let t = S.Conv.term_of_smtexpr t in
              assert (Term.is_select t);
              let v', args_t = Term.indexes_and_var_of_select t in
              assert (Var.equal_vars v v');
              let args = List.map Model.index_of_term args_t in
              Model.MIL.add args (S.Conv.term_of_smtexpr e) acc
            ) Model.MIL.empty values in
        Var.VarHashtbl.add model.Model.vars v (Model.Map m)
      with Exit -> (* No values for unbounded arrays, or omitted ones *)
        Var.VarHashtbl.add model.Model.vars v (Model.Map Model.MIL.empty)
    ) array_vars;
      
  model


(* Get model of the current context *)
let get_model s =
  match 
    (* Get model in current context *)
    prof_get_model s ()
  with 
    | `Model m -> partial_model_of_smt_model s m 
    | r -> smt_error s r


(* Get unsat core of the current context *)
let get_unsat_core_of_names s =

  match prof_get_unsat_core s with 

  | `Unsat_core c -> 

    begin try 

      (* Convert strings t<int> to integer *)
      let core_names = 
        List.map 
          (function s -> Scanf.sscanf s "t%d" (function x -> x)) 
          c
      in

      List.fold_left 
        (fun a n -> Hashtbl.find s.term_names n :: a)
        []
        core_names

    with

    (* Raise exception if scanning fails *)
    | Scanf.Scan_failure _
    | End_of_file
    | Failure _ -> 
      raise (Failure "Invalid string in reply from SMT solver")
    end

  | r -> smt_error s r

        
(* Get unsat core of the current context *)
let get_unsat_core_lits s =
  let module S = (val s.solver_inst) in
  
  match prof_get_unsat_assumptions s with 

    | `Unsat_core c -> 

      (* If check-sat with assumptions is enabled, the names of core
         assertions are the names of the assumption
         literals. Otherwise, we have asserted the assumption literals
         with names and need to retrieve literals by name. *)
      if S.check_sat_assuming_supported () then
        
        (* Interpret name as atom *)
        List.fold_left  
          (fun a s ->
            try 
              (Term.mk_uf 
                 (UfSymbol.uf_symbol_of_string s)
                 []) :: a
            with Not_found -> assert false)
          []
          c

      else

        (* Look up name assumption literal by name *)
        List.fold_left
          (fun a n ->
            try

              (* Get identifier from name *)
              let i = Scanf.sscanf n "c%d" identity in

              (* Get term of name 

                 Terms are stored in the array with the highest
                 identifier at index zero *)
              let t = (s.last_assumptions).(s.next_assumption_id - i - 1) in

              t :: a

            (* Skip if name is not the name of an assumption literal *)
            with Failure _ -> a)
          []
          c

    | r -> smt_error s r
      
      
(* ******************************************************************** *)
(* Higher level functions                                               *)
(* ******************************************************************** *)

(* Checks satisfiability of some literals, runs if_sat if sat and if_unsat if unsat.
   Any call to get_unsat_core_lits should be done INSIDE the continutation if_unsat,
   and NOT in AFTER the call to check_sat_assuming.

   If the result is unknown, runs if_unknown, which raises [Unknown] by default. *)
let check_sat_assuming ?(if_unknown = fun _ -> raise Unknown) s if_sat if_unsat literals =

  (* Calling check_sat_assuming with no litteral fails with cvc5,
    so it is better to put this verification here *)
  assert (literals <> []) ;

  let module S = (val s.solver_inst) in

  (* Does the solver suport check-sat with assumptions? *)
  if S.check_sat_assuming_supported () then

    (* Solver supports check-sat-assuming, let's do this. *)
    match

      (* Performing the check-sat. *)
      prof_check_sat_assuming s literals

    with

      (* Executing user-provided functions. *)
      | `Sat -> if_sat s
      | `Unsat -> if_unsat s
      | `Unknown -> if_unknown s

      | r -> smt_error s r
      
  else
    
    (* Solver does not support check-sat-assuming, doing
       push/pop. *)

    (* Pushing. *)
    let _ = push s in

    (* Simulate by asserting each literals with a unique name, keep
       associations from names to literals to return unsat core
       later. Number each activation literal, keep reference with highest
       index. To map back, take difference between highest number and
       literal number as index into array. *)

    (* Create array of assumption literals with the literal the gets
       the highest indentifier at index zero *)
    let names_array = List.rev literals |> Array.of_list in

    (* Assert literals with unique name *)
    let next_assumption_id' =
      List.fold_left
        (fun i l ->

          (* Name literal in custom namespace *)
          let l' =
            Term.mk_named_unsafe l unsat_core_namespace i 
          in

          (* Assert named literal *)
          assert_term s l';

          (* Increment counter of literals *)
          succ i)

        s.next_assumption_id
        literals

    in

    (* Update identifier for assumption literals for next check-sat *)
    s.next_assumption_id <- next_assumption_id';

    (* Save array of assumptions *)
    s.last_assumptions <- names_array;
    
    (* Perform check-sat and evaluate continuations *)
    let res =
      match check_sat s with
      | true -> if_sat s
      | false -> if_unsat s
      | exception Unknown -> if_unknown s
    in

    (* Pop assumption literals from stack *)
    pop s;

    (* Return result of respective continuation *)
    res


(* Get value of a single term in the current context *)
let get_term_value s term =

  let module S = (val s.solver_inst) in

  match prof_get_value s [S.Conv.smtexpr_of_term term] with

  | `Values m -> (

     (* Ignore returned term and get just the value *)
     let (_, smt_value) = List.hd m in

     let value = S.Conv.term_of_smtexpr smt_value in

     if
      (* Assignment of integer value to a real term? *)
      Type.equal_types (Term.type_of_term value) Type.t_int &&
      Type.equal_types (Term.type_of_term term) Type.t_real
     then
       (* Convert integer to real *)
       (term, Term.mk_to_real value)
     else
       (* Keep assignment *)
       (term, value)
  )
  | r -> smt_error s r

(* Get values of terms in the current context *)
let get_term_values s terms =

  (* In some cases, cvc5 returns syntactically different terms
     to the ones sent in a get-value query. For instance:
     Query: ( get-value ((< x 10.0) (>= y 10.5)) )
     Reply: ( ((< x 10) true) ((>= y (/ 21 2)) false) )
     To avoid post-processing the terms, we send one get-value query
     at a time.
  *)
  List.map (get_term_value s) terms


(* Checks satisfiability of the current context, and evaluate one of
   two continuation functions depending on the result *)
let check_sat_and_get_term_values s if_sat if_unsat terms =

  if check_sat s then
    let tv = get_term_values s terms in
    if_sat s tv
  else
    if_unsat s


(* Checks satisfiability of some literals, and either gets term values and
   runs if_sat if sat or runs if_unsat if unsat. *)
let check_sat_assuming_and_get_term_values s if_sat if_unsat literals terms =

  check_sat_assuming s (fun s ->
    let tv = get_term_values s terms in
    if_sat s tv
  )
  if_unsat literals


(* Alternative between type 'a and 'b *)
type ('a, 'b) sat_or_unsat =
  | Sat of 'a
  | Unsat of 'b

(* Check satisfiability under assumptions and return different results
   in either case *)
let check_sat_assuming_ab s if_sat if_unsat literals =
  check_sat_assuming
    s 
    (fun s -> Sat (if_sat s))
    (fun s -> Unsat (if_unsat s))
    literals
        
(* Check satisfiability under assumptions and return [true] or [false] *)
let check_sat_assuming_tf s literals =
  check_sat_assuming
    s
    (fun _ -> true)
    (fun _ -> false)
    literals

    
let execute_custom_command s cmd args num_res =
  let module S = (val s.solver_inst) in
  S.execute_custom_command cmd args num_res

let execute_custom_check_sat_command cmd s =
  let module S = (val s.solver_inst) in
  S.execute_custom_check_sat_command cmd



(* ******************************************************************** *)
(* Utiliy functions                                                     *)
(* ******************************************************************** *)

let converter s =
  let module S = (val s.solver_inst) in
  (module S.Conv : SMTExpr.Conv)


let kind s = s.solver_kind


let s_unsupported = HString.mk_hstring "unsupported"

let get_interpolants solver args =
  let module S = (val solver.solver_inst) in
  
  (* Interpolation is not part of the SMTLIB standard.
     Until then, we handle each particular case here... *)
  match solver.solver_kind with
  | `MathSAT_SMTLIB -> (
    List.init ((List.length args)-1) (fun i ->
      let g1, _ = Lib.list_split (i+1) args in
      let groups = SMTExpr.ArgList g1 in

      match execute_custom_command solver "get-interpolant" [groups] 1 with
      | `Custom r -> S.Conv.term_of_smtexpr
          (GenericSMTLIBDriver.expr_of_string_sexpr (List.hd r))
      | r -> smt_error solver r
    )
  )
  | `Bitwuzla_SMTLIB
  | `OpenSMT_SMTLIB
  | `SMTInterpol_SMTLIB -> (
    let args =
      match solver.solver_kind with
      | `Bitwuzla_SMTLIB -> List.map (fun a -> SMTExpr.ArgList [a]) args
      | _ -> args
    in
    match execute_custom_command solver "get-interpolants" args 1 with
    | `Custom i -> (
      match (List.hd i) with
      | HStringSExpr.List sexpr_lst -> (
        List.map
          (fun sexpr ->
            (S.Conv.term_of_smtexpr
              (GenericSMTLIBDriver.expr_of_string_sexpr sexpr)))
          sexpr_lst
      )
      (* The reply to a command the solver does not support is the bare
         atom, which the custom command reads as its one result *)
      | HStringSExpr.Atom s when s == s_unsupported ->
        raise Unsupported_interpolants
      | _ -> assert false
    )
    (* An error is a failure of the solver, as for any other command. It
       used to be read as no interpolant at all, which left the abstraction
       as it was: the engine found the same spurious path again, and looped
       on it until the timeout without saying why. *)
    | r -> smt_error solver r
  )
  | _ -> failwith ("Interpolating solver not found or unsupported")


(* Static hashconsed strings *)
let s_goal = HString.mk_hstring "goal"
let s_goals = HString.mk_hstring "goals"

let rec conj_of_goal accum = function

  (* At the end of the goal list *)
  | [] -> List.rev accum

  (* Parameters ":precision" or ": depth" also mark end of goal list *)
  | HStringSExpr.Atom a :: _
      when HString.sub a 0 1 = ":" -> List.rev accum

  (* Take first goal and convert to term, recurse for next goal in list *)
  | t :: tl -> conj_of_goal (t :: accum) tl

(* Extract the goal term from a goal

   (goal {term}+ :precision precise :depth 1)

*)
let goal_to_term = function

  | HStringSExpr.List (HStringSExpr.Atom s :: c) when s == s_goal ->

    conj_of_goal [] c

  (* Invalid S-expression as result *)
  | _ -> failwith "SMT solver returned unexpected result for goal"


(* Extract the goal terms from a list of goals

   (goals (goal {term} :precision precise :depth 1) )

*)
let goals_to_terms solver = function

  (*   (goals (goal true :precision precise :depth 1) ) *)
  | HStringSExpr.List
      [HStringSExpr.Atom s; HStringSExpr.List g] when s == s_goals -> (

    let module S = (val solver.solver_inst) in

    goal_to_term (HStringSExpr.List g)
    |> List.map
         (fun t ->
           S.Conv.term_of_smtexpr
             (GenericSMTLIBDriver.expr_of_string_sexpr t))

  )
  (* Invalid S-expression as result *)
  | _ -> failwith "SMT solver returned unexpected result for goals"


(* SMTLIB commands for Z3

     (declare-fun y (Int) Int)
     (assert (exists ((x Int)) (> x (y 0))))
     (apply qe)

     Output:

     (goals (goal true :precision precise :depth 1) )

*)
let get_qe_z3 solver expr =
  (* Increment scope level *)
  push solver;
  (* Assert expression to eliminate quantifiers from *)
  assert_expr solver expr;
  (* Eliminate quantifiers *)
  let res =
    (* Execute custom command *)
    let arg =
      (* Apply qe2 only if qe-light leaves quantifiers. Since Z3 5.0
         (Z3Prover/z3#9970), qe2 decides the satisfiability of a
         quantifier-free goal instead of eliminating quantifiers, and
         returns the empty goal (true) if it is satisfiable. The result
         is equisatisfiable, but we need an equivalent formula.
         See https://github.com/Z3Prover/z3/issues/10646 *)
      if Flags.Smt.z3_qe_light () then
        "(then qe-light (cond has-quantifiers qe2 skip))"
      else "qe"
    in
    match execute_custom_command solver "apply" [SMTExpr.ArgString arg] 1 with
    | `Custom r ->
       (* Take first goal as quantifier eliminated term *)
       goals_to_terms solver (List.hd r)
    | r -> smt_error solver r
  in
  (* Decrement scope level to remove assertion *)
  pop solver;
  res


let get_qe_cvc5 solver expr =
  let module S = (val solver.solver_inst) in

  match execute_custom_command solver "get-qe" [SMTExpr.ArgExpr expr] 1 with
  | `Custom r -> [S.Conv.term_of_smtexpr
      (GenericSMTLIBDriver.expr_of_string_sexpr (List.hd r))]
  | r -> smt_error solver r


let get_qe_expr solver quantified_expr =

  (* Quantifier elimination is not part of the SMTLIB standard.
     Until then, we handle each particular case here... *)
  match solver.solver_kind with
  | `cvc5_SMTLIB -> get_qe_cvc5 solver quantified_expr
  | `Z3_SMTLIB -> get_qe_z3 solver quantified_expr
  | _ -> failwith "Quantifier elimination is not supported by SMT solver or \
                   implementation is not available"


let get_qe_term solver quantified_term =
  let module S = (val solver.solver_inst) in
  get_qe_expr solver (S.Conv.smtexpr_of_term quantified_term)


let simplify_z3 solver expr =
  (* Increment scope level *)
  push solver;
  assert_expr solver expr;
  let res =
    (* Execute custom command *)
    let arg = "ctx-solver-simplify" in
    match execute_custom_command solver "apply" [SMTExpr.ArgString arg] 1 with
    | `Custom r ->
       (* Take first goal *)
       goals_to_terms solver (List.hd r) |> Term.mk_and
    | r -> smt_error solver r
  in
  (* Decrement scope level to remove assertion *)
  pop solver;
  res


let simplify_cvc5 solver expr =
  let module S = (val solver.solver_inst) in

  match execute_custom_command solver "simplify" [SMTExpr.ArgExpr expr] 1 with
  | `Custom r -> S.Conv.term_of_smtexpr
      (GenericSMTLIBDriver.expr_of_string_sexpr (List.hd r))
  | r -> smt_error solver r


let simplify_expr solver expr =
  let module S = (val solver.solver_inst) in
  (* Simplify is not part of the SMTLIB standard.
     Until then, we handle each particular case here... *)
  match solver.solver_kind with
  | `cvc5_SMTLIB -> simplify_cvc5 solver expr
  | `Z3_SMTLIB -> simplify_z3 solver expr
  | _ ->  (S.Conv.term_of_smtexpr expr)

let simplify_term solver term =
  let module S = (val solver.solver_inst) in
  simplify_expr solver (S.Conv.smtexpr_of_term term)

let normalize_if_inconsistent solver term =
  push solver;
  assert_term solver term;
  let term' =
    if check_sat solver then term
    else Term.t_false
  in
  pop solver;
  term'  
  
let get_qe_interpolants fwd solver groups =

  let get_interpolant solver t1 t2 =
    let vars =
      Var.VarSet.diff (Term.vars_of_term t2) (Term.vars_of_term t1)
      |> Var.VarSet.elements
    in
    match vars with
    | [] -> Term.negate t2 |> simplify_term solver
    | _ -> (
      let forall_term = Term.mk_forall vars (Term.negate t2) in
      get_qe_term solver forall_term
      |> Term.mk_and
      |> simplify_term solver
    )
  in

  let get_interpolant =
    if fwd then 
      (fun s t1 t2 -> get_interpolant s t2 t1 |> Term.negate)
    else
      get_interpolant
  in

  let pairs =
    List.init ((List.length groups)-1) (fun i ->
      let g1, g2 = Lib.list_split (i+1) groups in
      List.rev g1 |> List.hd, g2
    )
  in
  List.fold_left
    (fun itps (a, b) ->
      let prev_itp = List.hd itps in
      let i = get_interpolant solver
        (Term.mk_and [prev_itp; a])
        (Term.mk_and b)
        |> normalize_if_inconsistent solver
      in
      let i =
        try Simplify.simplify_term ~split_eq:true [] i with _ -> i
      in
      i :: itps
    )
    [Term.t_true]
    pairs
  |> List.rev |> List.tl

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
