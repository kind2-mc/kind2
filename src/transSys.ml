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

module P = Property
module SVM = StateVar.StateVarMap
module SVS = StateVar.StateVarSet

exception PropertyNotFound of string

(* Offset of state variables in initial state constraint *)
let init_base = Numeral.zero

(* Offset of primed state variables in transition relation *)
let trans_base = Numeral.one

(* Offset of primed state variables in properties and invariants *)
let prop_base = Numeral.zero

(* Predicate definition *)
type pred_def = UfSymbol.t * (Var.t list * Term.t)

(* Definition of a function symbol: the symbol, its formal parameters and
   its body, which may apply the symbol itself (or another one of the same
   block) recursively *)
type fun_def = UfSymbol.t * Var.t list * Term.t


(* Instance of a subsystem *)
(* Functional congruence group of an (abstracted) function with
   container-typed arguments.

   The template is a quantifier-free formula over the free variables
   [fcg_a_vars] and [fcg_b_vars] (one pair per function argument, in
   argument order) stating: some pair of corresponding arguments differs
   (containers are compared pointwise at canonical positions, via difference
   witness functions), or the function results at the two argument tuples
   coincide. [fcg_apps] are the argument state variable tuples of the
   applications of the function in this system's subtree, lifted to this
   system's state variables. Substituting two applications (at two bounds)
   into the template yields a ground congruence instance, a valid formula of
   the intended (deterministic) semantics. *)
type fn_congruence_group =
  {
    fcg_template : Term.t;
    fcg_a_vars : Var.t list;
    fcg_b_vars : Var.t list;
    fcg_apps : StateVar.t list list;
  }

type instance =
  {
    (* Unique identifier of the instance *)
    uid : int;

    (* Position of the call *)
    pos : position;

    (* Map from state variables of the called system to the state variables of
       the this system *)
    map_down : StateVar.t SVM.t;

    (* Map from the state variables of this system to the state
       variables of the instance *)
    map_up : StateVar.t SVM.t;

    (* Add a guard to the Boolean term such that it is true if the
       clock of the node instance is false *)
    guard_clock : Numeral.t -> Term.t -> Term.t;

    (* Add a guard to a conjunct of a certificate of the called system, see
       the interface *)
    guard_cert : two_state:bool -> Numeral.t -> Term.t -> Term.t;

    (* The call is executed at the offset: the clock of a call with an
       activation condition, the branch of a call in a [when] block, [true]
       for an unconditional call; in the state variables of this system *)
    active : Numeral.t -> Term.t;

    (* [None] if there is no assumption associated to the call. Otherwise,
       [Some (l,s)] where [l] is the list of instantiated assume terms, and
       [s] is SoFar(conjunction of instantiated assume terms) *)
    assumes: (Term.t list * Term.t) option;
  }

type t = 

  { 

    scope: Scope.t;
    (** Scope of transition system *)

    ctr_state_var : StateVar.t option;
    (** State variable corresponding to the internal counter generated
        for reachability queries. Should be 'None' if there are no reachability
        queries. *)

    init_flag_state_var : StateVar.t;
    (** State variable that becomes true in the first instant and false
       again in the second and all following instants *)

    (* instance_state_var : StateVar.t option; *)
    (* * State variable to be bound to a unique term for each
       instance of the transition system *)

    instance_var_bindings : (Var.t * Term.t) list;
    (** Assignments of unique terms to the instance variables of this
       transition system and its subsystems *)

    (* global_state_vars : (StateVar.t * Term.t list) list; *)
    (* * State variables of global scope, used for arrays. Each state
       variable has a list of upper bounds for its indexes. 

       To get all defined values, evaluate the instance state
       variable, and the terms for the index bounds first, then
       evaluate the uninterpreted function with the value of the
       instance variable as the first, and all indexes as following
       parameters. TODO: add this functionality to Eval. *)

    global_consts : Var.t list;
    (** List of global free constants *)

    global_constraints : Term.t list;

    fn_congruence_groups : fn_congruence_group list;
    (** Functional congruence groups of the (abstracted) functions with
        container-typed arguments in this system's subtree; used to generate
        ground congruence instances per unrolling bound
        (see {!fn_congruence_instances}) *)

    state_vars : StateVar.t list;
    (** State variables in the scope of this transition system 

       Also contains [instance_state_var] unless it is None, but not
       state variables in [global_state_vars]. *)

    unconstrained_inputs: StateVar.StateVarSet.t;
    (** Input variables whose value is not constrained by assumptions or asserts *)

    state_var_bounds : 
      (LustreExpr.expr LustreExpr.bound_or_fixed list)
        StateVar.StateVarHashtbl.t;
    (** register indexes of state variables for later use *)

    subsystems : (t * instance list) list;
    (** Transition systems called by this system, and for each instance
       additional information to map between state variables of the
       different scopes *)

    ufs : UfSymbol.t list;
    (** Other function declarations *)

    rec_fun_defs : fun_def list list;
    (** Definitions of the recursive functions of this system, as blocks of
        mutually recursive definitions in dependency order: a block only
        applies the symbols of the blocks before it, of its own, and of
        [ufs]. See [LustreFunDefs]. *)

    fun_defs : fun_def list;
    (** Definitions of the non-recursive functions the terms of the system
        apply, directly or through the bodies of other definitions: a body
        only applies the symbols defined in the list and those of [ufs].
        They are given to the solvers as they are, as definitions of an
        SMT-LIB [define-fun], and do not change the logic beyond what their
        bodies use. *)

    all_fun_defs : fun_def list;
    (** The non-recursive function definitions of the system and of its
        subsystems, each once and after those its body applies: the order
        the solvers are given them in. Computed once, by [mk_trans_sys]. *)
    
    logic : TermLib.logic;
    (** Logic fragment needed to express the transition system 

       TODO: Should this go somewhere more global? *)

    init_uf_symbol : UfSymbol.t;
    (** Predicate symbol for initial state constraint *)

    init_formals : Var.t list;
    (** Formal parameters of initial state constraint *)

    init : Term.t;
    (** Initial state constraint. *)

    trans_uf_symbol : UfSymbol.t;
    (** Predicate symbol for transition relation *)

    trans_formals : Var.t list;
    (** Formal parameters of transition relation *)

    trans : Term.t;
    (** Transition relation. *)

    one_state_trans : Term.t;
    (** The conjuncts of the transition relation that only constrain the
        current state, with the same part of every subsystem it calls
        unconditionally inlined; see [mk_trans_sys]. *)

    state_invariant : Term.t;
    (** The one-state invariant at offset zero that the system has by
        construction: the initial state constraint if the init flag is true,
        [one_state_trans] otherwise; see [mk_trans_sys]. *)

    properties : Property.t list;
    (** Properties to prove invariant for this transition system 

       Does not need to be mutable, because a Property.t is *)

    mode_requires: Term.t option * (Scope.t * Term.t) list ;
    (** Requirements of global and non-global modes for this system (used by
        test generation).
        List of [(is_mode_global, mode_name, require_term)]. *)

    invariants : Invs.t ;

    is_visible: bool ; 
    (** Is this transition system visible (in the output)? *)

    check_defs : fun_def list list;
    (** The definitions of the recursive function of this system, and of
        those its definition calls, that the supervisor evaluates the
        recursive calls past the unrollings of a counterexample with; not
        given to the engines (see [LustreFunDefs.compute_all] and
        [RecUnrolling]) *)

    check_ufs : UfSymbol.t list;
    (** The uninterpreted symbols [check_defs] apply *)

    check_helpers : UfSymbol.t list;
    (** The symbols [check_defs] define for the functions that are neither
        recursive nor imported, which the supervisor expands where it
        instantiates a defining equation (see [RecUnrolling]) *)

    rec_cutoff : Scope.t option;
    (** [Some f] if this system is the cutoff of the unrolling of the
        recursive function [f]: an instance of [f] past the number of
        unrollings of the analysis whose outputs are left unconstrained
        (see [LustreTransSys]). A counterexample that reaches such an
        instance may be spurious: see [cutoffs_reached]. *)

    rec_abstracted : Scope.t option;
    (** [Some f] if this system is an instance of the recursive function
       [f] that its contract abstracts: an abstract instance in a
       compositional analysis, or one past the unrollings of [f] when the
       contract stands in for its body. A counterexample that executes such
       an instance may rely on outputs the function does not have, which
       refining the function could rule out: see [abstracted_instances]. *)

    rec_cutoff_io : StateVar.t list * (StateVar.t * UfSymbol.t) list;
    (** The inputs of the cutoff or of the abstracted instance, in the
        order of the arguments of its functional symbols, and its outputs
        with their functional symbols; empty if the system is neither *)

    datatype_types : Type.t list;
    (** Recursive ADTs used anywhere in this system, in dependency order. *)

    omits_finiteness : bool;
    (** Whether the system leaves out the finiteness constraints of some
        sets or maps it has: a counterexample may then rely on an infinite
        one (see [FiniteSets]) *)

  }

(* ********************************************************************** *)
(* Pretty-printing                                                        *)
(* ********************************************************************** *)


let pp_print_state_var ppf state_var = 

  Format.fprintf ppf
    "@[<hv 1>(%a@ %a%t%t%t)@]" 
    StateVar.pp_print_state_var state_var
    Type.pp_print_type (StateVar.type_of_state_var state_var)
    (function ppf -> 
      if StateVar.is_const state_var then Format.fprintf ppf "@ :const")
    (function ppf -> 
      if StateVar.is_input state_var then Format.fprintf ppf "@ :input")
    (function ppf -> 
      if StateVar.for_inv_gen state_var then Format.fprintf ppf "@ :for-inv-gen")
  
let pp_print_property_status ppf = function 
  | P.PropUnknown -> Format.fprintf ppf ":unknown"
  | P.PropKTrue k -> Format.fprintf ppf ":k-true %d" k
  | P.PropInvariant _ -> Format.fprintf ppf ":invariant"
  | P.PropFalse _ -> Format.fprintf ppf ":false"


let pp_print_property_source = P.pp_print_prop_source

let pp_print_property 
    ppf
    { P.prop_name; P.prop_source; P.prop_term; P.prop_status } =

  Format.fprintf ppf
    "(\"%s\"@ %a %a %a)" 
    prop_name
    Term.pp_print_term prop_term
    pp_print_property_status prop_status
    pp_print_property_source prop_source

let pp_print_state_var_pair ppf (sv1, sv2) = 

  Format.fprintf
    ppf
    "@[<hv 1>(%a@ %a)@]"
    StateVar.pp_print_state_var sv1
    StateVar.pp_print_state_var sv2

let pp_print_instance ppf { pos; map_down; map_up } =

  Format.fprintf 
    ppf
    "@[<hv 1>(%a@ \
              @[<hv 1>(%a)@]@ \
              @[<hv 1>(%a)@])@]" 
    pp_print_position pos
    (pp_print_list pp_print_state_var_pair "@ ") (SVM.bindings map_down) 
    (pp_print_list pp_print_state_var_pair "@ ") (SVM.bindings map_up) 

let pp_print_subsystem ppf ({ scope }, instances) = 

  Format.fprintf
    ppf
    "@[<hv 1>(%a@ @[<hv 1>(%a)@])@]"
    Scope.pp_print_scope_internal scope
    (pp_print_list pp_print_instance "@ ") instances


let pp_print_uf ppf uf =
  Format.fprintf
    ppf
    "@[<hv>%a@ @[<hv 1>(%a)@]@ %a@]"
    UfSymbol.pp_print_uf_symbol uf
    (pp_print_list Type.pp_print_type "@ ") (UfSymbol.arg_type_of_uf_symbol uf)
    Type.pp_print_type (UfSymbol.res_type_of_uf_symbol uf)


let pp_print_trans_sys_name fmt { scope } =
  Format.fprintf fmt "%a" Scope.pp_print_scope_internal scope
    
let pp_print_trans_sys 
    ppf
    { scope;
      state_vars;
      ufs;
      init;
      init_formals;
      trans;
      trans_formals;
      subsystems;
      properties; } = 

  Format.fprintf 
    ppf
    "@[<v 1>(trans-sys %a@,\
     @[<hv 2>(state-vars@ (@[<v>%a@]))@]@,\
     @[<hv 2>(uf@ (@[<v>%a@]))@]@,\
     @[<hv 2>(init@ @[<hv 1>(%a)@]@ (@[<v>%a@]))@]@,\
     @[<hv 2>(trans@ @[<hv 1>(%a)@]@ (@[<v>%a@]))@]@,\
     @[<hv 2>(prop@ (@[<v>%a@]))@]@,\
     @[<hv 2>(sub@ @[<hv 1>(%a)@])@])"

    Scope.pp_print_scope_internal scope
    (pp_print_list pp_print_state_var "@ ") state_vars
    (pp_print_list pp_print_uf "@ ") ufs
    (pp_print_list Var.pp_print_var "@ ") init_formals
    Term.pp_print_term init
    (pp_print_list Var.pp_print_var "@ ") trans_formals
    Term.pp_print_term trans
    (pp_print_list pp_print_property "@ ") properties
    (pp_print_list pp_print_subsystem "@ ") subsystems

(*
    "@[<v>@[<hv 2>(state-vars@ (@[<v>%a@]))@]@,\
          %a@,\
          @[<hv 2>(logic %a)@]@,\
          @[<hv 2>(init@ (@[<v>%a@]))@]@,\
          @[<hv 2>(trans@ (@[<v>%a@]))@]@,\
          @[<hv 2>(props@ (@[<v>%a@]))@]@,\
          @[<hv 2>(contracts@ (@[<v>%a@]))@]@,\
          @[<hv 2>(invar@ (@[<v>%a@]))@]@,\
          @[<hv 2>(source@ (@[<v>%a@]))@]@,\
          @[<hv 2>(callers@ (@[<v>%a@]))@]@."
    TermLib.pp_print_logic logic
    (pp_print_list pp_print_uf_defs "@ ") (uf_defs)
    Term.pp_print_term (init_term trans_sys)
    Term.pp_print_term (trans_term trans_sys)
    (pp_print_list pp_print_property "@ ") properties
    pp_print_contracts contracts
    (pp_print_list Term.pp_print_term "@ ") invars
    (pp_print_list (fun ppf { LustreNode.node_id } -> LustreIdent.pp_print_ident false ppf name) "@ ") (match source with Lustre l -> l | _ -> [])
    (pp_print_list pp_print_callers "@,") callers
*)


let rec pp_print_subsystems include_top fmt sys =
  if include_top then Format.fprintf fmt "%a@." pp_print_trans_sys sys;
  List.iter
    (fun (t,_) -> pp_print_subsystems true fmt t)
    sys.subsystems


(*

(* For each key append the list of the second map to the list of the
   first map, and assume the empty list for keys that are in one but not
   the other map. *)
let join_list_scope_maps m1 m2 = 
  Scope.Map.merge
    (fun k v1 v2 -> match v1, v2 with
       | None, None -> None
       | Some _, None -> v1
       | None, Some _ -> v2
       | Some l1, Some l2 -> Some (l1 @ l2))
    m1
    m2


(* Return an assoociation list of scopes of all subsystems, including
   the top system, to the list of instance variables of each
   instance lifted to the scope of the top system. *)
let rec collect_instances' accum = function 

  (* Stack is empty, instance variables of top system are in accumulator *)
  | [] -> accum

  (* Add instance variables of system at the top of the stack to
     accumulator *)
  | { scope; instance_state_var; subsystems } :: tl as l -> 

    if

      (* Transition system already seen? *)
      Scope.Map.mem scope accum

    then

      (* Do not add to accumulator twice *)
      collect_instances' accum tl

    else

      (* Add all subsystems not yet seen to the top of the stack *)
      let l' = 
        List.fold_left

          (* Add transition system to stack if not in accumulator *)
          (fun l ({ scope } as t, _) -> 

             if 

               (* Transition system already seen? *)
               Scope.Map.mem scope accum

             then 

               (* Use subsystem in accumulator *)
               l

             else

               (* Need to get instances of subsystem first

                  Add to the stack even if it is already there,
                  because the subsystem needs to be visited before the
                  system at the top of the stack. *)
               (t :: l))

          l
          subsystems 

      in

      (* Need to visit more subsystems? 

         We only add to the stack, that is, [l'] is constructed by
         pushing transition systems at the head of [l], and therefore
         we can simply compare lengths to check if [l'] is different
         from [l]. *)
      if List.length l' > List.length l then 

        (* Collect instance variables from subsystems first *)
        collect_instances' accum l' 

      (* All subsystems are in [accum] *)
      else

        (* Instance state variables in this transition system *)
        let scope_instance_state_vars =

          (* Iterate over all subsystems and lift instance variables
             to this transition system *)
          List.fold_left 

            (fun m ({ scope = subsystem_scope }, instances) ->

               (* Instance variables of the subsystem *)
               let subsystem_instance_state_vars = 

                 try 

                   (* Find instance variables of the subsystem as
                      previously collected *)
                   Scope.Map.find subsystem_scope accum

                 (* All subsystems are in the accumulator *)
                 with Not_found -> assert false

               in

               (* Lift all instance variables of all instances of the
                  subsystem to this transition system *)
               List.fold_left

                 (fun m (lift_map, _) ->

                    (* Add lifted state variables of this instance to
                       the map *)
                    join_list_scope_maps
                      m

                      (* Lift all state variables of the subsystem
                         with the state variable map of the
                         instance *)
                      (Scope.Map.map
                         (fun l -> 

                            List.map
                              (fun sv -> 
                                 try 

                                   (* Get state variable in this
                                      transition system instantiating
                                      the state variable in the
                                      subsystem *)
                                   (SVM.find sv lift_map)

                                 (* Every state variable must be in
                                    the map *)
                                 with Not_found -> assert false)
                              l)
                         subsystem_instance_state_vars))

                 m
                 instances)

            (* The initial map contains only a singleton list with the
               instance state variable for this transition system, or
               the empty list if the transition system does not have
               an instance variable. *)
            (Scope.Map.singleton 
               scope 
               (match instance_state_var with
                 | None -> []
                 | Some sv ->  [sv]))

            subsystems

        in

        (* Add instance variables of this transition system to
           accumulator *)
        let accum' =
          Scope.Map.add scope scope_instance_state_vars accum
        in



        (* Collect instance variables from following subsystems *)
        collect_instances' accum' tl


(* Return the list of instance state variables of all subsystems in
   the scope of the top system *)
let collect_instances ({ scope } as trans_sys) = 
  collect_instances' Scope.Map.empty [trans_sys] 
  |> Scope.Map.find scope
*)


(* ********************************************************************** *)
(* Access the transition system                                           *)
(* ********************************************************************** *)

let global_constraints { global_constraints } = global_constraints

let omits_finiteness { omits_finiteness } = omits_finiteness

let mark_omits_finiteness t = { t with omits_finiteness = true }

let fn_congruence_groups { fn_congruence_groups } = fn_congruence_groups

let has_fn_congruence_groups { fn_congruence_groups } =
  fn_congruence_groups <> []

(* Ground congruence instances for every pair of function applications over
   bounds [0..k].

   Each is a valid formula of the intended semantics, so asserting any
   subset of them is sound, and an engine can leave them all out until a
   query comes back satisfiable. The engines pass them to the solver as
   terms to evaluate: those the model makes false are exactly the instances
   that refute it, and when there are none the model satisfies determinism,
   so the counterexample it represents is genuine. *)
let fn_congruence_instances { fn_congruence_groups } k =
  let inst { fcg_template; fcg_a_vars; fcg_b_vars; _ } app1 o1 app2 o2 =
    let bind vars app o =
      List.map2 (fun v sv ->
        v, Term.mk_var (Var.mk_state_var_instance sv o)
      ) vars app
    in
    Term.apply_subst
      (bind fcg_a_vars app1 o1 @ bind fcg_b_vars app2 o2)
      fcg_template
  in
  List.fold_left (fun acc ({ fcg_apps; _ } as g) ->
    let rec bounds j acc =
      if Numeral.(j > k) then acc
      else
        (* every application at [j], against every application at a bound
           at most [j] (itself included, at a strictly smaller bound) *)
        let rec over_apps acc = function
          | [] -> acc
          | app1 :: tl ->
            let acc =
              List.fold_left (fun acc app2 -> inst g app1 j app2 j :: acc)
                acc tl
            in
            let rec earlier i acc =
              if Numeral.(i >= j) then acc
              else
                earlier Numeral.(succ i) (
                  List.fold_left (fun acc app2 -> inst g app1 j app2 i :: acc)
                    acc fcg_apps
                )
            in
            over_apps (earlier Numeral.zero acc) tl
        in
        bounds Numeral.(succ j) (over_apps acc fcg_apps)
    in
    bounds Numeral.zero acc
  ) [] fn_congruence_groups

(* Close term by binding variables to terms with a let binding *)
let close_term bindings term = 
  if bindings = [] then term else Term.mk_let bindings term


(* Bump the offsets of state variable instances at [base] to [i]
   and respectively for state variables at different offsets. *)
let bump_relative base i term = 

  (* Need to bump term to different offset? *)
  if Numeral.(i = base) then term else
    
    (* Bump to offset *)
    Term.bump_state Numeral.(i - base) term


(* Close the initial state constraint by binding all instance
   identifiers, and bump the state variable offsets to be at the given
   bound *)
let init_of_bound partial { instance_var_bindings; init } i = 
  let ib = close_term instance_var_bindings init |> bump_relative init_base i in
  match partial with
  | None -> ib
  | Some declare ->
    let ib, partial_ufs = Term.partial_selects ib in
    List.iter declare partial_ufs;
    ib


(* Close the initial state constraint by binding all instance
   identifiers, and bump the state variable offsets to be at the given
   bound *)
let trans_of_bound partial { instance_var_bindings; trans } i = 
  let tb =
    close_term instance_var_bindings trans |> bump_relative trans_base i in
  match partial with
  | None -> tb
  | Some declare ->
    let tb, partial_ufs = Term.partial_selects tb in
    List.iter declare partial_ufs;
    tb


(* Return the instance variables of this transition system, the
   initial state constraint at [init_base] and the transition relation
   at [trans_base] with the instance variables free. *)
let init_trans_open { instance_var_bindings; init; trans } = 

  (List.map 
     (fun (v, _) -> Var.state_var_of_state_var_instance v)
     instance_var_bindings, 
   init,
   trans)

let rec set_subsystem_equations t scope init trans =
  let aux (t, instances) =
    (set_subsystem_equations t scope init trans, instances)
  in
  let subsystems = List.map aux t.subsystems in
  let (init, trans) =
    if Scope.equal t.scope scope
    then (init, trans)
    else (t.init, t.trans)
  in
  { t with init; trans; subsystems }

let rec set_global_constraints t global_constraints =
  let aux (t, instances) =
    (set_global_constraints t global_constraints, instances)
  in
  let subsystems = List.map aux t.subsystems in
  { t with subsystems ; global_constraints }

(* Return the state variable for the init flag *)
let init_flag_state_var { init_flag_state_var } = init_flag_state_var


(* Return the init flag at the given bound *)
let init_flag_of_bound { init_flag_state_var } i = 
  Var.mk_state_var_instance init_flag_state_var i
  |> Term.mk_var

  

(* Return true if scopes of transition systems are equal *)
let equal_scope { scope = s1 } { scope = s2 } = Scope.equal s1 s2

(* Compare transition systems by their scope *)
let compare_scope { scope = s1 } { scope = s2 } = Scope.compare s1 s2


let set_logic t logic = { t with logic }

(* Return the logic fragment needed to express the transition system *)
let get_logic t = t.logic

let get_is_visible t = t.is_visible

(* Return the scope identifying the transition system *)
let scope_of_trans_sys t = t.scope

(* Returns the properties in the transition system. *)
let get_properties t = t.properties

(** Returns true iff sys has at least one real (not candidate) property. *)
let has_real_property { properties } =
  List.exists Property.is_real properties

(* Return all properties *)
let get_real_properties t = List.filter Property.is_real t.properties


(** Returns the mode requirements for this system as a list of triplets
    [is_mode_global, mode_name, require_term].
    Used by test generation. *)
let get_mode_requires t = t.mode_requires

(** Returns the list of properties in a transition system, split by their
    status as [valid, invalid, unknown]. *)
let get_split_properties { properties } =
  properties |> List.fold_left (fun ( (valid, invalid, unknown) as all) ->
    function
    | { Property.prop_status = Property.PropInvariant _ } as p->
      p :: valid, invalid, unknown
    | p when Property.is_candidate p ->
      all
    | { Property.prop_status = Property.PropFalse _ } as p ->
      valid, p :: invalid, unknown
    | p ->
      valid, invalid, p :: unknown
  ) ([], [], [])

let get_function_symbols { ufs } = ufs

(* Return the recursive function definitions *)
let get_rec_fun_defs { rec_fun_defs } = rec_fun_defs

(* Return the non-recursive function definitions *)
let get_fun_defs { fun_defs } = fun_defs


(* **************************************************************** *)
(* Iterate and Fold over Subsystems                                 *)
(* **************************************************************** *)

(* Fold bottom-up over subsystems in list without repeating subsystems
   already seen *)
let rec fold_subsystems' f accum visited = function 

  (* All subsystems visited, return *)
  | [] -> accum

  (* Subsystem already visited? *)
  | { scope } :: tl when Scope.Set.mem scope visited -> 

    (* Skip and continue *)
    fold_subsystems' f accum visited tl

  (* Subsystem not visited *)
  | ({ scope; subsystems } as trans_sys) :: tl -> 

    (* Add all not visisted subsystems before this system *)
    let tl' = 
      List.fold_left
        (fun a ({ scope = s } as t, _) -> 
           if Scope.Set.mem s visited then a else t :: a)
        (trans_sys :: tl)
        subsystems 
    in

    (* Were subsystems added to the stack? 

       The stack is at least as long as before *)
    if List.length tl' > (List.length tl + 1) then 

      (

        (* Iterate over not visited subsystems first *)
        fold_subsystems' f accum visited tl'

      )

    (* All subsystems visited *)
    else

      (

        (* Remember scope of transition system as visited, add subsystems
           to stack and continue *)
        fold_subsystems' 
          f
          (f accum trans_sys)
          (Scope.Set.add scope visited) 
          tl

      )


(* Stack for zipper in [fold_subsystem_instances'] *)
type fold_stack = 
  | FDown of t * (t * instance) list
  | FUp of t * (t * instance) list


(* Fold bottom-up over subsystem instances in list *)
let rec fold_subsystem_instances' 
    (f : t -> (t * instance) list -> 'a list -> 'a)
    (accum : 'a list list) = 

  let rec push k t s p = function  
    | [] -> k 
    | i :: tl -> push (FDown (s, (t, i) :: p) :: k) t s p tl
  in

  function 

    (* All systems visited, return result *)
    | [] -> 

      (match accum with
        | [[a]] -> a
        | _ -> assert false)

    (* We need to evaluate the subsystems first *)
    | FDown ({ subsystems } as t, p) :: tl -> 

      (* Push subsystems to stack, then return to this system *)
      let tl' = 
        List.fold_left 
          (fun a (s, i) -> push a t s p i)
          (FUp (t, p) :: tl)
          subsystems
      in

      (* Continue with subsytems and placeholder for results from
         subsystems in accumulator *)
      fold_subsystem_instances' 
        f 
        ([] :: accum)
        tl'

    (* Subsytems are in the accumulator, evaluate this system now *)
    | FUp (t, i) :: tl -> 

      (match accum with

        (* First element on accumulator is list of results for
           children, second element is list of results for
           siblings *)
        | a :: b :: c ->
          
          fold_subsystem_instances' f (((f t i a) :: b) :: c) tl
            
        | _ -> assert false)


(* Iterate bottom-up over subsystems, including the top level system
    without repeating subsystems already seen *)
let iter_subsystems ?(include_top = true) f ({ subsystems } as trans_sys) =
  fold_subsystems'
    (fun _ -> f)
    () 
    Scope.Set.empty 
    (if include_top then [trans_sys] else (List.map fst subsystems))

(* Fold bottom-up over subsystems, including the top level system
    without repeating subsystems already seen *)
let fold_subsystems ?(include_top = true) f accum ({ subsystems } as trans_sys) =
  fold_subsystems' 
    f
    accum
    Scope.Set.empty
    (if include_top then [trans_sys] else List.map fst subsystems)


(* The non-recursive function definitions of the system and its subsystems,
   each once, every definition after those its body applies *)
let all_fun_defs { all_fun_defs } = all_fun_defs

(* Give the solver the non-recursive function definitions of the system and
   its subsystems, before the predicates that may apply them *)
let define_fun_defs trans_sys define =
  all_fun_defs trans_sys
  |> List.iter (fun (uf, vars, body) -> define uf vars body)

(* Fold bottom-up over all subsystem instances *)
let fold_subsystem_instances f trans_sys = 

  fold_subsystem_instances'
    f
    [[]]
    [FDown (trans_sys, [])]

  
(* TODO: iterate over each instance of a subsystem *)
(* let iter_subsystem_instances f trans_sys = assert false *)


(* Return the direct subsystems of a system *)
let get_subsystems { subsystems } = List.map fst subsystems

(* Return direct subsystems of a system and their instances *)
let get_subsystem_instances { subsystems } = subsystems


(* Find the subsystem of the scope *)
let find_subsystem_of_scope trans_sys scope = 

  match 

    (* Iterate over each subsystem exactly once, add to accumulator if
       found *)
    fold_subsystems
      (fun a ({ scope = s } as t) -> 
         if Scope.equal scope s then Some t else a)
      None
      trans_sys 

  with

    (* No subsystem of scope *)
    | None -> raise Not_found 

    (* Return the subsystem *)
    | Some t -> t 

(* A scope that is not one of a subsystem names a recursive function whose
   unrollings are the subsystems, under their tags (see
   [Analysis.shrink_info_to_sys]): visible as they are *)
let scope_is_visible sc t =
  match find_subsystem_of_scope t sc with
  | t' -> t'.is_visible
  | exception Not_found ->
    match sc with
    | [] -> false
    | _ ->
      fold_subsystems ?include_top:(Some false)
        (fun visible s ->
           match scope_of_trans_sys s with
           | _ :: base when base = sc -> visible || s.is_visible
           | _ -> visible)
        false t

let get_max_depth trans_sys = 
  fold_subsystem_instances
    (fun _ _ a -> List.fold_left max 0 a |> succ)
    trans_sys

let get_sofar_term trans_sys pos =

  (* Find instance by position *)
  let instance =
    fold_subsystem_instances
      (fun _ instances acc ->
        let acc' =
          match List.find_opt (fun v -> v <> None) acc with
          | None -> None
          | Some v -> v
        in
        match acc' with
        | None -> (
          List.find_opt
            (fun (_, {pos = p}) -> equal_pos pos p)
            instances
        )
        | _ -> acc'
      )
      trans_sys
  in

  match instance with
  | None -> None (* No instance *)
  | Some (_, {assumes}) -> (
    match assumes with
    | None -> None (* No assumptions *)
    | Some (ass_terms, sofar_term) -> (
      let is_invariant =
        let { invariants } = trans_sys in
        List.for_all
          (fun t -> Invs.mem invariants t)
          ass_terms
      in
      Some (sofar_term, is_invariant)
    )
  )

(* Subsystem includes a recursive function defined at the SMT level *)
let subsystem_includes_rec_fun_def =
  fold_subsystems ~include_top:true
    (fun acc ts -> acc || get_rec_fun_defs ts <> [])
    false

let subsystem_includes_function_symbol =
  (* Subsystem includes an abstract function: a partially defined function,
     an imported function, a function abstracted by its contract,... or a
     recursive function defined at the SMT level, which the engines that
     cannot reason about uninterpreted functions cannot handle either
  *)
  fold_subsystems ~include_top:true
    (fun acc ts ->
       acc || get_function_symbols ts <> [] || get_rec_fun_defs ts <> [])
    false

(* **************************************************************** *)
(* Set, Map, and Hash Table                                         *)
(* **************************************************************** *)


(* Compare and hash transistion systems by their scope *)
module T =
struct

  (* Prevent cyclic [type t = t] *)
  type z = t
  type t = z 

  (* Total order of transitions systems induced by total order of
     their scopes *)
  let compare { scope = s1 } { scope = s2 } = Scope.compare s1 s2

  (* Equality of transitions systems induced by equality of their
     scopes *)
  let equal { scope = s1 } { scope = s2 } = Scope.equal s1 s2

  (* Hash of a transition system is the hash of its scope *)
  let hash { scope } = Scope.hash scope

end

(* Map of transition systems *)
module Map = Map.Make (T)

(* Hash table of transition systems *)
module Hashtbl = Hashtbl.Make (T)



(* **************************************************************** *)
(* State Variables, Predicates and Declarations                     *)
(* **************************************************************** *)


(* Return state variables of the transition system *)
let state_vars { state_vars } = state_vars

(* Return unconstrained inputs variables of a transition system *)
let unconstrained_inputs { unconstrained_inputs } = unconstrained_inputs

(* Add a global constant to a transition system *)
let rec add_global_constant t v =
  let aux (t, instances) =
    (add_global_constant t v, instances)
  in
  let subsystems = List.map aux t.subsystems in
  let global_consts = v::t.global_consts in
  let state_vars = (Var.state_var_of_state_var_instance v)::t.state_vars in
  { t with subsystems ; global_consts ; state_vars }

(* Return global state variables of the transition system *)
(* let global_state_vars { global_state_vars } = global_state_vars *)


(* Add instances of the [state_vars] at [ubound] to [accum] if
   [ubound] is greater than [lbound]*)
let rec vars_of_bounds' state_vars lbound ubound accum =

  (* Return when upper bound below lower bound *)
  if Numeral.(ubound < lbound) then accum else
    
    (* Reverse to add in original order *)
    List.rev state_vars

    |> 

    (* Add state variables at upper bound instant *)
    List.fold_left
      (fun accum sv -> 
         Var.mk_state_var_instance sv ubound :: accum )
      accum

    |> 

    (* Recurse to next lower bound *)
    vars_of_bounds' state_vars lbound Numeral.(pred ubound)


(* Return instances of the state variables of the transition system
   between and including [lbound] and [uboud] *)
let vars_of_bounds
    ?(with_init_flag = true)
    { init_flag_state_var; state_vars } 
    lbound
    ubound =

  (* State variables to instantiate at bounds *)
  let state_vars = 

    (* All state variables including the init flag *)
    if with_init_flag then state_vars else

      (* Filter out the init flag state variable *)
       List.filter
         (fun sv -> 
            not
              (StateVar.equal_state_vars sv init_flag_state_var))
         state_vars
  in

  (* Instantiate state variables between bounds *)
  vars_of_bounds' state_vars lbound ubound []
    

(* Declare variables of the transition system at instants between and
   including [lbound] and [ubound] *)
let declare_vars_of_bounds
    ?(declare_init_flag = true)
    trans_sys 
    declare
    lbound
    ubound =

  (* Instantiate state variables and declare *)
  vars_of_bounds ~with_init_flag:declare_init_flag trans_sys lbound ubound
  |> Var.declare_vars declare


(* Declare constant state variable of the system *)
let declare_const_vars { state_vars } declare =

  (* Constant state variables of the top system *)
  List.filter StateVar.is_const state_vars

  (* Create variable of constant state variable *)
  |> List.map Var.mk_const_state_var

  (* Declare variables *)
  |> Var.declare_constant_vars declare


(* Return the init flag at the given bound *)
let declare_init_flag_of_bounds { init_flag_state_var } declare lbound ubound = 
  
  (* Instantiate the init flag only between the given bounds *)
  vars_of_bounds' [ init_flag_state_var ] lbound ubound []

  (* Evaluate declaration function *)
  |> Var.declare_vars declare 


(* Return other function symbols *)
let get_ufs { ufs } = ufs

(* Declare other functions symbols *)
let declare_ufs { ufs } declared declare =
  List.fold_left 
    (fun acc uf ->
      if UfSymbol.UfSymbolSet.mem uf acc then
        acc
      else (
        declare uf;
        UfSymbol.UfSymbolSet.add uf acc
      )
    )
    declared
    ufs


(* Define the recursive functions of a system, skipping the blocks already
   defined (a block is shared by the systems of its functions, and a system
   carries the blocks its own depends on) *)
let define_rec_fun_defs { rec_fun_defs } defined define_rec =
  List.fold_left
    (fun acc block ->
      match block with
      | [] -> acc
      | (uf, _, _) :: _ ->
        if UfSymbol.UfSymbolSet.mem uf acc then acc
        else (
          define_rec block;
          List.fold_left
            (fun acc (uf, _, _) -> UfSymbol.UfSymbolSet.add uf acc)
            acc block
        )
    )
    defined
    rec_fun_defs


(* Declare the uninterpreted sorts, then the algebraic datatypes
   [datatypes], in dependency order: a datatype's fields may have an
   uninterpreted sort *)
let declare_sorts declare_sort datatypes =
  Type.get_all_abstr_types () |>
  List.iter (fun ty -> match Type.node_of_type ty with
      | Type.Abstr _ -> declare_sort ty
      | _ -> ());
  datatypes |>
  List.iter (fun ty -> match Type.node_of_type ty with
      | Type.Datatype _ -> declare_sort ty
      | _ -> ())

(* Declare other functions symbols *)
let declare_selects declare sys =
  if TermLib.logic_allow_arrays (get_logic sys) then
    List.iter declare (StateVar.get_select_ufs ())
  
(* Define initial state predicate *)
let define_init define { init_uf_symbol; init_formals; init } = 
  define init_uf_symbol init_formals init

(* Define transition relation predicate *)
let define_trans define { trans_uf_symbol; trans_formals; trans } =
  define trans_uf_symbol trans_formals trans

(* Declare the sorts, uninterpreted functions and const variables
   of this system and its subsystems. *)
let declare_sorts_ufs_const trans_sys ~define_rec declare declare_sort =
  declare_sorts declare_sort trans_sys.datatype_types;

  (* Declare monomorphized select symbols *)
  if not (Flags.Arrays.smt ()) then declare_selects declare trans_sys;

  let declared = UfSymbol.UfSymbolSet.empty in

  (* Declare other functions of top system *)
  let declared = declare_ufs trans_sys declared declare in

  (* Declare constant state variables of top system *)
  declare_const_vars trans_sys declare ;

  (* Iterate over all subsystems *)
  let _, defined =
    fold_subsystems ~include_top:false (fun (declared, defined) t ->

      (* Declare other functions of sub system *)
      let declared = declare_ufs t declared declare in

      (* Define recursive functions of sub system *)
      let defined = define_rec_fun_defs t defined define_rec in

      declared, defined
    )
    (declared, UfSymbol.UfSymbolSet.empty)
    trans_sys
  in

  (* Define recursive functions of top system *)
  define_rec_fun_defs trans_sys defined define_rec |> ignore

(* Declare the init and trans functions of the subsystems *)
let define_subsystems trans_sys define =
  (* Define the non-recursive functions, which the predicates may apply *)
  define_fun_defs trans_sys define ;

  (* Iterate over all subsystems *)
  trans_sys |> iter_subsystems ~include_top:false (fun t ->

    (* Define initial state predicate *)
    define_init define t ;

    (* Define transition relation predicate *)
    define_trans define t
  )

(* Declare the uninterpreted symbols the check definitions of the systems
   apply, except those in [declared], then define the blocks; returns the
   symbols declared and the symbols defined (see [check_defs]) *)
let declare_check_defs trans_sys declared declare define_rec =
  let ufs, blocks =
    fold_subsystems ~include_top:true
      (fun (ufs, blocks) t -> ufs @ t.check_ufs, blocks @ t.check_defs)
      ([], []) trans_sys
  in
  let defined_syms =
    List.fold_left
      (fun acc block ->
         List.fold_left (fun acc (uf, _, _) -> UfSymbol.UfSymbolSet.add uf acc)
           acc block)
      UfSymbol.UfSymbolSet.empty blocks
  in
  let declared =
    List.fold_left
      (fun acc uf ->
         if UfSymbol.UfSymbolSet.mem uf acc
         || UfSymbol.UfSymbolSet.mem uf defined_syms then acc
         else (declare uf ; UfSymbol.UfSymbolSet.add uf acc))
      declared ufs
  in
  let defined =
    List.fold_left
      (fun acc block ->
         match block with
         | [] -> acc
         | (uf, _, _) :: _ ->
           if UfSymbol.UfSymbolSet.mem uf acc then acc
           else (
             define_rec block ;
             List.fold_left
               (fun acc (uf, _, _) -> UfSymbol.UfSymbolSet.add uf acc)
               acc block))
      UfSymbol.UfSymbolSet.empty blocks
  in
  declared, defined

(* The check definitions of the systems, each once *)
let check_definitions trans_sys =
  fold_subsystems ~include_top:true
    (fun acc t ->
       List.fold_left
         (fun acc block ->
            List.fold_left
              (fun acc ((uf, _, _) as def) ->
                 if List.exists
                     (fun (uf', _, _) -> UfSymbol.equal_uf_symbols uf uf') acc
                 then acc else def :: acc)
              acc block)
         acc t.check_defs)
    [] trans_sys

(* Define the functions that are neither recursive nor imported that the
   check definitions apply, each once, in dependency order *)
let define_check_helpers trans_sys define =
  let helpers =
    fold_subsystems ~include_top:true
      (fun acc t -> t.check_helpers @ acc) [] trans_sys
  in
  fold_subsystems ~include_top:true
    (fun defined t ->
       List.fold_left
         (fun defined block ->
            List.fold_left
              (fun defined (uf, formals, body) ->
                 if List.exists (UfSymbol.equal_uf_symbols uf) helpers
                 && not (UfSymbol.UfSymbolSet.mem uf defined)
                 then (
                   define uf formals body ;
                   UfSymbol.UfSymbolSet.add uf defined)
                 else defined)
              defined block)
         defined t.check_defs)
    UfSymbol.UfSymbolSet.empty trans_sys
  |> ignore

let check_helper_symbols trans_sys =
  fold_subsystems ~include_top:true
    (fun acc t ->
       List.fold_left
         (fun acc uf ->
            if List.exists (UfSymbol.equal_uf_symbols uf) acc then acc
            else uf :: acc)
         acc t.check_helpers)
    [] trans_sys

(* Declare the sorts and the global constants of the system and give the
   check definitions of its systems, and nothing else *)
let define_check_defs trans_sys ~define_rec declare declare_sort =
  declare_sorts declare_sort trans_sys.datatype_types;
  if not (Flags.Arrays.smt ()) then declare_selects declare trans_sys;
  (* The global constants, which the definitions may read; they are free,
     and a value that depends on them is not unique *)
  Var.declare_constant_vars declare trans_sys.global_consts;
  declare_check_defs trans_sys UfSymbol.UfSymbolSet.empty declare define_rec
  |> ignore

(* Define predicates, declare constant and global state variables, and
   declare state variables of the top system between and including the
   given offsets *)
let define_and_declare_of_bounds
    ?(declare_sub_vars=false) 
    ?(with_check_defs=false)
    ?(with_check_ufs=false)
    trans_sys
    define 
    ~define_rec
    declare
    declare_sort
    lbound
    ubound =

  declare_sorts declare_sort trans_sys.datatype_types;

    (* Declare monomorphized select symbols *)
  if not (Flags.Arrays.smt ()) then declare_selects declare trans_sys;

  let declared = UfSymbol.UfSymbolSet.empty in

  (* The definitions for the supervisor's evaluation of recursive calls,
     after the sorts and before anything that applies their symbols, whose
     symbols are then not declared again *)
  let declared, defined_for_check =
    if with_check_defs then
      let declared, defined =
        declare_check_defs trans_sys declared declare define_rec
      in
      UfSymbol.UfSymbolSet.union declared defined, defined
    else if with_check_ufs then
      (* Only the symbols the definitions apply, for a solver that is given
         instances of the defining equations rather than the definitions *)
      fold_subsystems ~include_top:true
        (fun declared t ->
           List.fold_left
             (fun acc uf ->
                if UfSymbol.UfSymbolSet.mem uf acc then acc
                else (declare uf ; UfSymbol.UfSymbolSet.add uf acc))
             declared t.check_ufs)
        declared trans_sys,
      UfSymbol.UfSymbolSet.empty
    else declared, UfSymbol.UfSymbolSet.empty
  in

  (* Declare other functions of top system *)
  let declared = declare_ufs trans_sys declared declare in

  (* Declare constant state variables of top system *)
  declare_const_vars trans_sys declare;

  (* Define the non-recursive functions, which the predicates of the
     systems may apply *)
  define_fun_defs trans_sys define ;

  (* Iterate over all subsystems *)
  let _, defined = fold_subsystems ~include_top:false (fun (declared, defined) t ->

      (* Declare constant state variables of subsystem *)
      if declare_sub_vars then
        declare_vars_of_bounds t declare lbound ubound ;
    
      (* Declare other functions of sub system *)
      let declared = declare_ufs t declared declare in

      (* Define recursive functions of sub system, which its predicates
         may apply *)
      let defined = define_rec_fun_defs t defined define_rec in

      (* Define initial state predicate *)
      define_init define t ;

      (* Define transition relation predicate *)
      define_trans define t;

      declared, defined
    ) 
    (declared, defined_for_check)
    trans_sys
  in

  (* Define recursive functions of top system *)
  define_rec_fun_defs trans_sys defined define_rec |> ignore ;

  (* The definitions of the functions that are neither recursive nor
     imported, which the definitions for the supervisor's evaluation apply,
     for a solver that is given instances of those definitions rather than
     the definitions: they are not recursive, and the solver is given them
     rather than left to choose their values. They come last, as their
     bodies may apply the functional symbols of recursive functions, which
     the subsystems declare. *)
  if with_check_ufs then define_check_helpers trans_sys define ;

  (* Declare constant state variables of top system *)
  declare_vars_of_bounds trans_sys declare lbound ubound
       

let assert_global_constraints { global_constraints } assert_term =
  List.iter (fun c -> assert_term (Term.convert_select c)) global_constraints

let init_uf_def { init_uf_symbol; init_formals; init } = 
  (init_uf_symbol, (init_formals, init))


let trans_uf_def { trans_uf_symbol; trans_formals; trans } = 
  (trans_uf_symbol, (trans_formals, trans))


(* Return the predicate for the initial state constraint *)
let init_uf_symbol { init_uf_symbol } = init_uf_symbol

(* Return the predicate for the transition relation *)
let trans_uf_symbol { trans_uf_symbol } = trans_uf_symbol

(* Return the variables in the initial state constraint *)
let init_formals { init_formals } = init_formals

(* Return the variables in the transition relation *)
let trans_formals { trans_formals } = trans_formals


(* Builds a call to the init function on state [k]. *)
let init_fun_of { init_uf_symbol; init_formals } k =

  let rec bump_as_needed res = function
    | var :: tail ->
      let bumped_term =
        if Var.is_const_state_var var then Term.mk_var var
        else (
          let offset = Var.offset_of_state_var_instance var in
          if Numeral. (offset = init_base ) then
            (* Primed state variable, bumping to k. *)
            Var.bump_offset_of_state_var_instance
              var Numeral.( k - offset )
            |> Term.mk_var
          else
            (* This cannot happen. *)
            assert false
        )
      in
      bump_as_needed (bumped_term :: res) tail
    | [] -> List.rev res
  in

  Term.mk_uf init_uf_symbol (bump_as_needed [] init_formals)

(* Builds a call to the transition relation function linking state [k]
   and [k']. *)
let trans_fun_of { trans_uf_symbol; trans_formals } k k' =

  let trans_base_pre = Numeral.( pred trans_base ) in

  let rec bump_as_needed res = function
    | var :: tail ->
      let bumped_term =
        if Var.is_const_state_var var then Term.mk_var var
        else (
          let offset = Var.offset_of_state_var_instance var in
          if Numeral.( offset = trans_base ) then
            (* Unprimed state variable, bumping to k'. *)
            Var.bump_offset_of_state_var_instance
              var Numeral.( k' - offset )
            |> Term.mk_var
          else if Numeral. (offset = trans_base_pre ) then
            (* Primed state variable, bumping to k. *)
            Var.bump_offset_of_state_var_instance
              var Numeral.( k - offset )
            |> Term.mk_var
          else
            (* This cannot happen. *)
            assert false
        )
      in
      bump_as_needed (bumped_term :: res) tail
    | [] -> List.rev res
  in

  Term.mk_uf trans_uf_symbol (bump_as_needed [] trans_formals)


(* Return predicate definitions of initial state and transition
   relation of the top system and all its subsystem in reverse
   topological order 

   [uf_defs t] returns a list of predicate definitions of the top
   system [t] and all its subsystems such that the definitions of a
   subsystem precede the definitions of all systems containing it. The
   definition of the initial state predicate precedes the definition
   of the transition relation predicate.
*)
let uf_defs trans_sys = 

  (* Collect predicate definitions bottom up *)
  fold_subsystems
    (fun a t ->

       (* First transition relation then initial state because the list
          will be reversed *)
       trans_uf_def t :: init_uf_def t :: a)

    []
    trans_sys

  (* Reverse predicate definitions to have predicate definitions of
     subsystems before *)
  |> List.rev

  (* The definitions of the non-recursive functions come first, as the
     predicates may apply them *)
  |> List.append
    (List.map (fun (uf, vars, body) -> uf, (vars, body))
       (all_fun_defs trans_sys))

(*
(* Flatten the list of instances per subsystems ot a list of subsystem
   and instance pairs *)
let flatten_instances subsystems =

  List.fold_left 
    (fun a (t, i) -> 
       List.fold_left 
         (fun a i -> (t, i) :: a)
         a
         i)
    []
    subsystems 
*)

(*
let rec map_cex_prop_to_subsystem' 
    filter_out_values
    ({ scope; subsystems } as trans_sys) 
    instances
    cex = 

  function

    | ({
      P.prop_source = P.Instantiated (_, {
        P.prop_source = P.Assumption _
      } )
    } as p) ->
      (* Property is a requirement for a subnode. *)
      (trans_sys, instances, cex, p)

    | { P.prop_source = P.Instantiated (s, p'); P.prop_term } -> 

      (* Find subsystem the property is lifted from *)
      let trans_sys', instances = 

        try 

          (* Find subsystem by scope *)
          List.find
            (fun ({ scope }, _) -> scope = s)
            subsystems

        (* System must exist as subsystem *)
        with Not_found -> assert false 

      in

      (* State variables in property *)
      let prop_state_vars = 
        Term.state_vars_of_term prop_term
      in

      (* Find instance that contains at least one state variable of
         the property original property *)
      let { map_down } as instance = 
        match 
          List.find_all 
            (fun { map_down } -> 
               SVS.exists
                 (fun sv -> 
                    SVM.exists
                      (fun sv' _ -> StateVar.equal_state_vars sv sv')
                      map_down)
                 prop_state_vars)
            instances
        with
          | [i] -> i
          | _ -> assert false
      in

      (* Map counterexample to instance of subsystem *)
      let cex' = 
        List.fold_left
          (fun cex' (sv, v) -> 
             try 
               (SVM.find sv map_down, 
                filter_out_values scope instance cex v) ::
               cex'
             with Not_found -> 
               cex') 
          []
          cex
      in

      (* Continue to map to subsystem *)
      map_cex_prop_to_subsystem' 
        filter_out_values
        trans_sys'
        (instance :: instances)
        cex'
        p'

    (* Property is not instantiated *)
    | p -> 

      (trans_sys, instances, cex, p)


let map_cex_prop_to_subsystem filter_out_values trans_sys cex prop = 
  map_cex_prop_to_subsystem' filter_out_values trans_sys [] cex prop 
*)

(*

(* Define uf definitions, declare constant state variables and declare
   variables from [lbound] to [upbound]. *)
let init_define_fun_declare_vars_of_bounds t define declare lbound ubound =

  (match t.callers with
    | [] ->
      (* Define ufs. *)
      iter_uf_definitions t define ;
    | _ -> () ) ;

  let l_vars = vars_of_bounds t lbound lbound in

  (* Declaring constant variables. *)
  Var.declare_constant_vars declare l_vars ;

  (* Declaring other variables. *)
  declare_vars_of_bounds t declare lbound ubound
  
*)

(* **************************************************************** *)
(* Properties                                                       *)
(* **************************************************************** *)

(* Get property by name *)
let property_of_name t name =

  (* Return the first property with the given name *)
  try
    List.find
      (fun { P.prop_name } -> prop_name = name )
      t.properties
  with Not_found ->
    raise (PropertyNotFound name)


(* Get term of property by name *)
let get_prop_term t name = 

  (property_of_name t name).P.prop_term


(* Return current status of property *)
let get_prop_status trans_sys p = 

  try 

    (property_of_name trans_sys p).P.prop_status

  with Not_found -> P.PropUnknown


(* Return current status of property *)
let get_prop_expr trans_sys p = 

  try 

    (property_of_name trans_sys p).P.prop_expr

  with Not_found -> None


  (* Return current kind of property *)
let get_prop_kind trans_sys p = 
  (property_of_name trans_sys p).P.prop_kind

(* Tests if a term is an invariant. *)
let is_inv { invariants } = Invs.mem invariants


(* Return true if the property is proved invariant *)
let is_proved trans_sys prop = 

  try 
    ( match (property_of_name trans_sys prop).P.prop_status with
      | P.PropInvariant _ -> true
      | _ -> false )
        
  with
    Not_found -> false


(* Return true if the property is proved not invariant *)
let is_disproved trans_sys prop = 

  try 
    ( match (property_of_name trans_sys prop).P.prop_status with
      | P.PropFalse _ -> true
      | _ -> false )
        
  with
    Not_found -> false


(* Return current status of property *)
let set_prop_status { properties } p s =

  let found =
    properties |> List.fold_left (
      fun found -> function
      | { P.prop_name } as prop when prop_name = p ->
        P.set_prop_status prop s ;
        true
      | _ -> found
    ) false
  in

  if not found then raise (PropertyNotFound p)


let set_prop_invariant trans_sys p cert = 
  set_prop_status trans_sys p (P.PropInvariant cert)
  

let set_prop_ktrue trans_sys k p =
  P.PropKTrue k |> set_prop_status trans_sys p


let set_prop_false trans_sys p c =
  P.PropFalse c |> set_prop_status trans_sys p

let set_prop_unknown { properties } p =
  let found =
    properties |> List.fold_left (
      fun found -> function
      | { P.prop_name } as prop when prop_name = p ->
        P.set_prop_unknown prop ;
        true
      | _ -> found
    ) false
  in
  if not found then raise (PropertyNotFound p)

(* Return current status of all properties *)
let get_prop_status_all_nocands t =
  List.fold_left (fun acc -> function
      | p when Property.is_candidate p -> acc
      | { P.prop_name; P.prop_status } -> (prop_name, prop_status) :: acc
    ) [] t.properties
  |> List.rev

(* Return current status and kind of all properties *)
let get_prop_status_and_kind_all_nocands t = 
  List.fold_left (fun acc -> function
      | p when Property.is_candidate p -> acc
      | { P.prop_name; P.prop_status; P.prop_kind } -> (prop_name, prop_status, prop_kind) :: acc
    ) [] t.properties
  |> List.rev

(* Return current status and kind of all properties *)
let get_prop_status_and_kind_and_expr_all_nocands t = 
  List.fold_left (fun acc -> function
      | p when Property.is_candidate p -> acc
      | { P.prop_name; P.prop_status; P.prop_kind ; P.prop_term } -> (prop_name, prop_status, prop_kind, prop_term) :: acc
    ) [] t.properties
  |> List.rev

(* Return the kind of all properties *)
let get_prop_kind_all_nocands t = 
  List.fold_left (fun acc -> function
      | p when Property.is_candidate p -> acc
      | { P.prop_name; P.prop_kind } -> (prop_name, prop_kind) :: acc
    ) [] t.properties
  |> List.rev

(* Return current status of all properties *)
let get_prop_status_all_unknown t = 

  List.fold_left 
    (function accum -> function 
       
       | { P.prop_name; P.prop_status } 
         when not (P.prop_status_known prop_status) -> 

         (prop_name, prop_status) :: accum 

       | _ -> accum)
    []
    t.properties

let get_ctr t = t.ctr_state_var

let rec set_subsystem_properties t scope ps =
  let aux (t, instances) =
    (set_subsystem_properties t scope ps, instances)
  in
  let subsystems = List.map aux t.subsystems in
  let properties =
    if Scope.equal t.scope scope
    then ps
    else t.properties
  in
  { t with properties; subsystems }


(* Return true if all properties which are not candidates are either valid or
   invalid *)
let all_props_proved t =
  List.for_all
    (function
      | p when Property.is_candidate p -> true
      | { P.prop_status = (P.PropInvariant _ | P.PropFalse _) } -> true
      | _ -> false
    ) t.properties

(* Return true if at least one prop has been falsified *)
let at_least_one_prop_falsified t =
  List.exists
    (function
      | p when Property.is_candidate p -> false
      | { P.prop_status = (P.PropFalse _) } -> true
      | _ -> false
    ) t.properties

(* Instantiate terms in association list to the bound *)
let named_terms_list_of_bound l i = 

  (* Bump bound if greater than zero *)
  if
    Numeral.(i = zero)
  then
    List.map 
      (fun { Property.prop_name; Property.prop_term } -> 
         (prop_name, prop_term)) 
      l
  else
    List.map 
      (fun { Property.prop_name; Property.prop_term } -> 
         (prop_name, Term.bump_state i prop_term)) 
      l
      

(* Instantiate all properties to the bound *)
let props_list_of_bound t i = 
  named_terms_list_of_bound t.properties i

(* Whether a divisor may be zero: only a literal and its negations are known
   not to be. [Term.is_decimal] also accepts a division of constants, which may
   be by zero itself. The term may be a bound variable, which [Term.destruct]
   fails for. *)
let rec may_be_zero t =
  match Term.node_of_term t with
  | Term.T.Leaf s when Symbol.is_numeral s ->
    Numeral.(equal (Symbol.numeral_of_symbol s) zero)
  | Term.T.Leaf s when Symbol.is_decimal s ->
    Decimal.(equal (Symbol.decimal_of_symbol s) zero)
  | Term.T.Node (s, [a]) when s == Symbol.s_minus -> may_be_zero a
  | _ -> true

(* The function symbols that have no definition in the system, of scalar
   arguments and a scalar value *)
let scalar_function_symbols trans_sys =
  let is_scalar ty =
    Type.is_bool ty || Type.is_int ty || Type.is_int_range ty
    || Type.is_real ty || Type.is_enum ty
    || Type.is_bitvector ty || Type.is_ubitvector ty
  in
  fold_subsystems ~include_top:true (fun acc ts ->
    List.fold_left (fun acc uf ->
      if is_scalar (UfSymbol.res_type_of_uf_symbol uf)
      && List.for_all is_scalar (UfSymbol.arg_type_of_uf_symbol uf)
      then UfSymbol.UfSymbolSet.add uf acc else acc
    ) acc (get_function_symbols ts)
  ) UfSymbol.UfSymbolSet.empty trans_sys

(* The applications in the terms that SMT-LIB leaves the value of to the
   solver, with the definitions of the system inlined: the divisions that may
   be by zero, as terms with two arguments, and the applications of the
   function symbols [ufs].

   The terms inlined are only traversed as the graphs that hash-consing makes
   them, not as trees, and the arguments of the applications share their
   subterms with lets: a chain of definitions that use the previous one twice
   gives a tree of exponential size. *)
let unspecified_applications_of_terms trans_sys ufs terms =
  let uf_defs = uf_defs trans_sys in
  let found = Term.TermHashtbl.create 17 in
  let memo = Term.TermHashtbl.create 17 in
  let add t = Term.TermHashtbl.replace found t () in
  (* The term with the definitions inlined, and the variables replaced by
     their terms in [env], which are inlined already *)
  let rec inline env term =
    Term.eval_t ~fail_on_quantifiers:true (fun flat args ->
      match flat with
      | Term.T.Var v -> (
        match Var.VarHashtbl.find_opt env v with
        | Some t -> t
        | None -> Term.mk_var v)
      | Term.T.Const s ->
        let t = Term.mk_const s in
        if Symbol.is_uf s
        && UfSymbol.UfSymbolSet.mem (Symbol.uf_of_symbol s) ufs then add t ;
        t
      | Term.T.App (s, _) -> (
        match Symbol.node_of_symbol s, args with
        | `UF uf, _ when List.mem_assq uf uf_defs -> (
          let app = Term.mk_app s args in
          match Term.TermHashtbl.find_opt memo app with
          | Some t -> t
          | None ->
            let vars, def = List.assq uf uf_defs in
            let env = Var.VarHashtbl.create (List.length vars) in
            List.iter2 (Var.VarHashtbl.replace env) vars args ;
            let t = inline env def in
            Term.TermHashtbl.add memo app t ;
            t)
        | (`INTDIV | `DIV | `MOD), n :: ds ->
          (* Divisions are left-associative *)
          List.fold_left (fun n d ->
            let t = Term.mk_app s [n; d] in
            if may_be_zero d then add t ;
            t
          ) n ds
        | `UF uf, _ when UfSymbol.UfSymbolSet.mem uf ufs ->
          let t = Term.mk_app s args in
          add t ; t
        | _ -> Term.mk_app s args))
      term
  in
  let no_env = Var.VarHashtbl.create 1 in
  let share_args t =
    match Term.node_of_term t with
    | Term.T.Node (s, args) -> Term.mk_app s (List.map Term.share args)
    | _ -> t
  in
  let collect t =
    (* Quantifiers are not supported by [Term.eval_t] *)
    try ignore (inline no_env t) with Invalid_argument _ -> ()
  in
  List.iter collect terms ;
  Term.TermHashtbl.fold (fun t () acc -> share_args t :: acc) found []

let divisions_of_terms trans_sys terms =
  unspecified_applications_of_terms
    trans_sys UfSymbol.UfSymbolSet.empty terms

(* The applications of [unspecified_applications_of_terms] in the system, over
   the variables at offsets zero and one *)
let unspecified_applications trans_sys ufs =
  let terms =
    (* Converted as in [assert_global_constraints] *)
    List.map Term.convert_select (global_constraints trans_sys)
    @ init_of_bound None trans_sys Numeral.zero
    :: trans_of_bound None trans_sys Numeral.one
    :: List.map snd (props_list_of_bound trans_sys Numeral.zero)
  in
  let module M = struct exception Found end in
  (* Most systems have none, which is told without inlining the definitions *)
  let has_some t =
    try
      Term.map (fun _ t ->
        ( match Term.node_of_term t with
          | Term.T.Node (s, _ :: ds) -> (
            match Symbol.node_of_symbol s with
            | `INTDIV | `DIV | `MOD ->
              if List.exists may_be_zero ds then raise M.Found
            | `UF uf when UfSymbol.UfSymbolSet.mem uf ufs -> raise M.Found
            | _ -> ())
          | Term.T.Leaf s when Symbol.is_uf s
              && UfSymbol.UfSymbolSet.mem (Symbol.uf_of_symbol s) ufs ->
            raise M.Found
          | _ -> ()) ;
        t
      ) t |> ignore ;
      false
    with M.Found -> true
  in
  if List.exists has_some terms
  || List.exists (fun (_, (_, def)) -> has_some def) (uf_defs trans_sys)
  then unspecified_applications_of_terms trans_sys ufs terms
  else []

(* The terms over one state, moved to each of the [states], and those over
   the states zero and one, moved to each two consecutive ones *)
let instances_at_states states terms =
  let found = Term.TermHashtbl.create 17 in
  terms |> List.iter (fun t ->
    let add k = Term.TermHashtbl.replace found (Term.bump_state k t) () in
    match Term.var_offsets_of_term t with
    | Some l, Some u when Numeral.equal l u ->
      List.iter (fun i -> add Numeral.(i - l)) states
    | Some _, Some _ ->
      List.iter (fun i ->
        if Numeral.(i > zero) then add Numeral.(i - one)) states
    | _ -> add Numeral.zero) ;
  Term.TermHashtbl.fold (fun t () acc -> t :: acc) found []

let division_terms trans_sys =
  unspecified_applications trans_sys UfSymbol.UfSymbolSet.empty
  |> instances_at_states Numeral.[zero; one]

let applications_of_bounds trans_sys lbound ubound =
  let rec states i =
    if Numeral.(i > ubound) then [] else i :: states Numeral.(succ i)
  in
  unspecified_applications trans_sys (scalar_function_symbols trans_sys)
  |> instances_at_states (states lbound)
  |> List.filter (fun t ->
    match Term.var_offsets_of_term t with
    | Some l, _ -> Numeral.(l >= lbound)
    | None, _ -> true)

let props_list_of_bound_no_skip t i = 
  let props = 
    (List.filter (fun prop -> match prop.Property.prop_kind with 
      | P.Invariant -> true 
      | P.Reachable None -> true
      | P.Reachable Some (Within _) -> true
      | P.Reachable Some (From _) -> false
      | P.Reachable Some (At _) -> false
      | P.Reachable Some (FromWithin _) -> false) 
    t.properties) 
  in
  named_terms_list_of_bound props i

let props_list_of_bound_skip t i = 
  let props = 
    (List.filter (fun prop -> match prop.Property.prop_kind with 
    | P.Invariant -> false 
    | P.Reachable None -> false
    | P.Reachable Some (Within _) -> false
    | P.Reachable Some (From _) -> true
    | P.Reachable Some (At _) -> true
    | P.Reachable Some (FromWithin _) -> true) 
    t.properties) 
  in
  named_terms_list_of_bound props i


(* Add an invariant to the transition system. *)
let add_scoped_invariant t scope invar cert two_state =

  let invar =
    match Term.var_offsets_of_term invar with
    | None, None -> invar
    | Some lo, None
    | None, Some lo ->
      Term.bump_state Numeral.(~- lo) invar
    | Some lo, Some up ->
      if Numeral.(equal lo up) then (
        (* Make sure one state invariants have offset [0]. *)
        Term.bump_state Numeral.(~- lo) invar
      ) else (
        let lo_offset = Numeral.(~- one) in
        (* Make sure two-state invariants have offset [-1,0]. *)
        if Numeral.(lo < lo_offset) then
          Term.bump_state Numeral.(~- lo_offset - lo) invar
        else if Numeral.(lo > lo_offset) then
          Term.bump_state Numeral.(lo - lo_offset) invar
        else invar
      )
  in

  iter_subsystems (
    fun { scope = s ; invariants } -> if Scope.equal scope s then (
      if two_state then
        Invs.add_ts invariants invar cert
      else
        Invs.add_os invariants invar cert
    )
  ) t ;

  invar


let add_properties t props =
  { t with
    properties = List.rev_append (List.rev props) t.properties }


(* Adds an invariant to the transition system. *)
let add_invariant t = add_scoped_invariant t t.scope


(* Instantiate the invariant constraint to the bound *)
let invars_of_bound ?(one_state_only = false) { invariants } =
  Invs.of_bound invariants (not one_state_only)
  


(*************************************************************************)
(* Candidates                                                            *)
(*************************************************************************)

(* Return true if the property is a candidate invariant *)
let is_candidate t prop =
  Property.is_candidate (property_of_name t prop)

let get_candidates t =
  List.fold_left (fun acc p ->
    if Property.is_candidate p then p.P.prop_term :: acc else acc
  ) [] t.properties
  |> List.rev

let get_candidate_properties t = List.filter Property.is_candidate t.properties

let get_unknown_candidates t =
  List.fold_left (fun acc p ->
      if true (* || p.P.prop_source = P.Candidate *) then
        match p.P.prop_status with
        | P.PropUnknown | P.PropKTrue _ -> p.P.prop_term :: acc
        | P.PropInvariant _ | P.PropFalse _ -> acc
      else acc
    ) [] t.properties
  |> List.rev


let get_invariants { invariants } = invariants

let get_all_invariants t =
  t |> fold_subsystems (
    fun map { scope ; invariants } ->
      Scope.Map.add scope invariants map
  ) Scope.Map.empty

let clear_invariants { invariants } =
  Invs.clear invariants

let clear_all_invariants =
  iter_subsystems ~include_top:true clear_invariants

(* ********************************************************************** *)
(* Construct a transition system                                          *)
(* ********************************************************************** *)

let copy t =
  let copy subsystems_copy_f t =
    { t with invariants = Invs.copy t.invariants ;
    properties = List.map Property.copy t.properties ;
    subsystems = List.map (fun (s,i) -> (subsystems_copy_f s,i)) t.subsystems }
  in
  let copies = fold_subsystems ~include_top:true (
    fun copies t ->
      let subsystems_copy_f t =
        Scope.Map.find (scope_of_trans_sys t) copies
      in
      Scope.Map.add (scope_of_trans_sys t) (copy subsystems_copy_f t) copies
  ) Scope.Map.empty t in
  Scope.Map.find (scope_of_trans_sys t) copies

(* Whether a term constrains a single state *)
let is_one_state t =
  match Term.var_offsets_of_term t with
  | None, None -> true
  | Some lo, Some up -> Numeral.equal lo up
  | _ -> false

(* The conjuncts of a conjunction *)
let conjuncts t =
  match Term.node_of_term t with
  | Term.T.Node (s, args) when Symbol.node_of_symbol s == `AND -> args
  | _ -> [t]

(* Of the conjuncts of a transition relation, those that only constrain the
   current state, and the same part of every subsystem called
   unconditionally, with its formal parameters bound to the actual ones of
   the call; see [mk_trans_sys]. *)
let one_state_conjuncts subsystems terms =
  (* An unconditional call of the transition relation of a subsystem *)
  let sub_one_state t =
    try
      let s = Term.node_symbol_of_term t in
      if not (Symbol.is_uf s) then None
      else
        let uf = Symbol.uf_of_symbol s in
        match
          List.find_opt
            (fun (sub, _) -> UfSymbol.equal_uf_symbols uf sub.trans_uf_symbol)
            subsystems
        with
        | Some (sub, _) ->
          let args = Term.node_args_of_term t in
          if List.length args <> List.length sub.trans_formals then None
          else
            Some (Term.apply_subst (List.combine sub.trans_formals args) sub.one_state_trans)
        | None -> None
    with _ -> None
  in
  List.filter_map
    (fun t -> if is_one_state t then Some t else sub_one_state t) terms

(* [defs] without repetitions, every definition after those its body
   applies (depth first) *)
let order_fun_defs defs =
  let module UFM = UfSymbol.UfSymbolMap in
  let module UFS = UfSymbol.UfSymbolSet in
  let by_symbol =
    List.fold_left (fun acc ((uf, _, _) as d) -> UFM.add uf d acc) UFM.empty defs
  in
  let rec visit (seen, acc) ((uf, _, body) as def) =
    if UFS.mem uf seen then seen, acc
    else
      let seen, acc =
        UFS.fold
          (fun uf' st ->
             match UFM.find_opt uf' by_symbol with
             | Some d -> visit st d
             | None -> st)
          (Term.uf_symbols_of_term body)
          (UFS.add uf seen, acc)
      in
      seen, def :: acc
  in
  List.fold_left visit (UFS.empty, []) defs |> snd |> List.rev

let mk_trans_sys
  ?(instance_var_id_start = 0)
  ?one_state_trans
  ?(datatype_types = [])
  ?(fn_congruence_groups = [])
  ?(rec_fun_defs = [])
  ?(fun_defs = [])
  ?(check_defs = [])
  ?(check_ufs = [])
  ?(check_helpers = [])
  ?rec_cutoff
  ?rec_abstracted
  ?(rec_cutoff_io = ([], []))
  scope
  instance_state_var
  init_flag_state_var
  (* global_state_vars *)
  state_vars
  unconstrained_inputs
  state_var_bounds
  global_consts
  global_constraints
  ufs
  init_uf_symbol
  init_formals
  init
  trans_uf_symbol
  trans_formals
  trans
  subsystems
  properties
  mode_requires
  invariants
  is_visible 
=

  (* Map instance variables of this system and all subsystems to a
     unique term *)
  let instance_var_bindings = 

    (* Collect all instance state variables from subsystems *)
    List.fold_left (
      fun accum ({ instance_var_bindings }, instances) -> 

        (* Get state variables from bindings in subsystem *)
        let instance_state_vars = 
          List.map (
            fun (v, _) -> Var.state_var_of_state_var_instance v
          ) instance_var_bindings
        in

        (* Lift instance variables of all instances of the subsystem
          to this transition system *)
        List.fold_left (
          fun a { map_up } ->
            List.map (
              fun sv ->
                (* Get state variable in this transition system
                instantiating the state variable in the
                subsystem *)
                try SVM.find sv map_up

                (* Every state variable must be in the map *)
                with Not_found -> assert false
              ) instance_state_vars @ a
        ) accum instances
    ) (
      (* Start with instance state variable of this system if any *)
      match instance_state_var with
      | None -> []
      | Some sv -> [sv]
    )
    subsystems
    (* Create unique term for each instance variable *)
    |> List.mapi (
      fun i sv -> (
        Var.mk_const_state_var sv,
        (* Add start value of fresh instance identifiers *)
        Term.mk_num_of_int (i + instance_var_id_start)
      )
    )

  in

  (* Global consts must be added before logic detection *)
  let state_vars =
    List.rev_append
      (List.rev_map Var.state_var_of_state_var_instance global_consts)
      state_vars
  in

  (* Logic fragment of transition system, found by going through terms
     and subsystems of the transition system *)
  let logic =

    (* The predicates of the subsystems and the functions the system
       defines are not uninterpreted *)
    let fun_symbols =
      List.fold_left
        (fun a ({trans_uf_symbol; init_uf_symbol},_) ->
          trans_uf_symbol :: init_uf_symbol :: a
        )
        (List.map (fun (uf, _, _) -> uf) fun_defs)
        subsystems
    in

    `Inferred

      (List.fold_left
           
         (* Append logic of property term to list *)
         (fun acc { P.prop_term }  -> 
            TermLib.logic_of_term fun_symbols prop_term :: acc)
           
         (* Initial list of logics *)
         (

           (* Logic of initial state constraint *)
           TermLib.logic_of_term fun_symbols init ::

           (* Logic of transition relation *)
             TermLib.logic_of_term fun_symbols trans ::
             
           (* Logic of global constraints *)
           List.map
             (fun t -> TermLib.logic_of_term fun_symbols t)
             global_constraints

           @

           (* Logics of the bodies of the non-recursive function
              definitions *)
           List.map (fun (_, _, t) -> TermLib.logic_of_term fun_symbols t)
             fun_defs

           @

           (* Logics of the bodies of the recursive function definitions *)
           List.concat_map
             (List.map (fun (_, _, t) -> TermLib.logic_of_term fun_symbols t))
             rec_fun_defs

           @

           (* Logics of subsystems *)
           List.map
             (fun (t, _) -> match t.logic with
                | `Inferred l -> l

                (* The logics of the subsystems are always inferred *)
                | _ -> assert false) 
             subsystems

         )
           
         (* Add logics of properties *)
         properties

       (* Add logics from types of state variables *)
       |> List.rev_append
         (List.rev_map (fun sv ->
              StateVar.type_of_state_var sv
              |> TermLib.logic_of_sort
            ) state_vars)

       (* Add logics from types of global constants *)
       |> List.rev_append
         (List.rev_map (fun v ->
              Var.type_of_var v
              |> TermLib.logic_of_sort
            ) global_consts)

       (* Add logics from the signatures of the uninterpreted functions *)
       |> List.rev_append
         (List.concat_map (fun uf ->
              UfSymbol.res_type_of_uf_symbol uf :: UfSymbol.arg_type_of_uf_symbol uf
              |> List.map TermLib.logic_of_sort
            ) ufs)
           
       (* Join logics to the logic required for this system *)
       |> TermLib.sup_logics
       (* If datatypes are declared, ensure DT is in the logic *)
       |> (fun features ->
           if datatype_types <> [] then
             TermLib.FeatureSet.add TermLib.DT features
           else features)
       (* The uninterpreted functions of the system are declared whether
          or not its terms mention them *)
       |> (fun features ->
           if ufs <> [] then TermLib.FeatureSet.add TermLib.UF features
           else features)
       (* A recursive function definition is a quantified axiom to the
          solvers, which refuse it in a quantifier-free logic *)
       |> (fun features ->
           if rec_fun_defs <> [] then
             TermLib.FeatureSet.add TermLib.UF features
             |> TermLib.FeatureSet.add TermLib.Q
             |> TermLib.FeatureSet.add TermLib.RF
           else features))

  in

  (* Increment start value of fresh instance identifier for next
     transition system *)
  let instance_var_id_start' = 
    instance_var_id_start + List.length instance_var_bindings
  in

  let ctr_state_var = 
    List.find_opt (fun sv -> StateVar.name_of_state_var sv = HString.string_of_hstring GeneratedIdentifiers.ctr_id) state_vars
  in

  (* Make sure name scope is unique in transition system *)
  List.iter (
    fun (t, _) ->
      iter_subsystems (
        fun { scope = s } ->
          if Scope.equal scope s then
            Invalid_argument "mk_trans_sys: scope is not unique" |> raise
      ) t
  ) subsystems ;

  (* The part of the transition relation that only constrains the current
     state. Any reachable state that is not initial is the target of a
     transition, so it satisfies these conjuncts; an initial state
     satisfies the initial state constraint. The disjunction of the two,
     on the init flag, is therefore a one-state invariant of the system.

     Its use is the inductive step: at the first state of its path the
     transition relation is not asserted, so a property abstracted into a
     state variable, or any variable defined from others, is assumed there
     without its definition, and the step at a small k has a trivial model
     that violates the definition. With this invariant the definitions,
     and every other stateless constraint, hold at that state too.

     A subsystem called unconditionally contributes the same part of its
     own transition relation, with its formal parameters bound to the
     actual ones of the call; a call under a condition (a clocked call) is
     left out. *)
  (* A conjunct that mentions a variable the front end inlined can cease
     to be one-state once the binding is substituted into it, and a term
     that constrains two states is no one-state invariant, so what comes
     back is checked rather than trusted. *)
  let one_state_trans =
    let t =
      match one_state_trans with
      | Some t -> t
      | None -> one_state_conjuncts subsystems (conjuncts trans) |> Term.mk_and
    in
    if is_one_state t then t else Term.mk_true ()
  in

  (* The invariant below mentions the init flag, and the engines declare to
     their solvers the state variables of the system: a front end that leaves
     the flag out of them makes every engine that asserts the invariant fail
     in the solver, with an unknown constant. Fail here instead. *)
  assert (
    List.exists (StateVar.equal_state_vars init_flag_state_var) state_vars
  );

  let state_invariant =
    let flag =
      Var.mk_state_var_instance init_flag_state_var trans_base |> Term.mk_var
    in
    let init_at_trans = Term.bump_state Numeral.(trans_base - init_base) init in
    let inv =
      if is_one_state init_at_trans then
        Term.mk_ite flag init_at_trans one_state_trans
      else Term.mk_implies [Term.mk_not flag; one_state_trans]
    in
    (* Invariants are stored at offset 0 *)
    close_term instance_var_bindings inv
    |> Term.bump_state Numeral.(~- trans_base)
  in
  Invs.add_os invariants state_invariant (1, state_invariant) ;

  (* Transition system containing only the subsystems *)
  let trans_sys = 
    { scope;
      (* instance_state_var; *)
      ctr_state_var;
      init_flag_state_var;
      instance_var_bindings;
      (* global_state_vars; *)
      state_vars;
      unconstrained_inputs;
      state_var_bounds;
      subsystems;
      global_consts;
      global_constraints;
      fn_congruence_groups;
      ufs;
      rec_fun_defs;
      fun_defs;
      (* The subsystems' lists are ordered already: only their union with
         the system's own definitions is ordered here *)
      all_fun_defs =
        order_fun_defs
          (fun_defs @ List.concat_map (fun (t, _) -> t.all_fun_defs) subsystems);
      init_uf_symbol;
      init_formals;
      init;
      trans_uf_symbol;
      trans_formals;
      trans;
      one_state_trans;
      state_invariant;
      properties;
      mode_requires;
      logic;
      invariants;
      is_visible;
      check_defs;
      check_ufs;
      check_helpers;
      rec_cutoff;
      rec_abstracted;
      rec_cutoff_io;
      datatype_types;
      omits_finiteness = false;}
  in

  trans_sys, instance_var_id_start'
  



(* The term of a called system in the state variables of its caller, for the
   call with the map of state variables [map_up] *)
let instantiate_in_caller { global_consts } map_up t =
  Term.map_state_vars
    (fun sv ->
       try SVM.find sv map_up with
         | Not_found ->
           if
             StateVar.is_const sv
             && List.mem (Var.mk_const_state_var sv) global_consts
           then sv
           else (
             Format.eprintf "Not found in map up %a@."
               StateVar.pp_print_state_var sv;
             assert false))
    t


(* The [state_invariant] of a system, as terms whose conjunction is equivalent
   to it. Each has one equation of the system, or one of its initial values,
   and is inductive on its own, so that one that is needed does not bring the
   others. *)
let split_state_invariant t =
  let rec all_conjuncts t =
    match conjuncts t with
    | [t'] when Term.equal t t' -> [t]
    | l -> List.concat_map all_conjuncts l
  in
  let under guard t =
    all_conjuncts t |> List.map (fun t -> Term.mk_implies [guard; t])
  in
  match Term.node_of_term t with
  | Term.T.Node (s, [flag; init; trans])
    when Symbol.node_of_symbol s == `ITE ->
    under flag init @ under (Term.mk_not flag) trans
  | Term.T.Node (s, [guard; trans]) when Symbol.node_of_symbol s == `IMPLIES ->
    under guard trans
  | _ -> [t]


let state_invariants_of_calls trans_sys =
  (* The guards of an unconditional call do not change a term *)
  let is_conditional { guard_cert } =
    let t = Term.t_false in
    not (Term.equal (guard_cert ~two_state:true Numeral.zero t) t)
  in
  fold_subsystem_instances
    (fun { state_invariant } instances accum ->
       let accum = List.concat accum in
       match instances with
       | (_, call) :: _ when is_conditional call ->
         let instantiate t =
           List.fold_left
             (fun t (caller, { map_up; guard_cert }) ->
                instantiate_in_caller caller map_up t
                |> guard_cert ~two_state:false Numeral.zero)
             t instances
         in
         List.rev_append
           (split_state_invariant state_invariant |> List.map instantiate)
           accum
       | _ -> accum)
    trans_sys


(* Instantiates a term for the top system by going up the system
   hierarchy, for all instantiations of the input system. Returns the
   top system and the corresponding terms, paired with the
   intermediary systems and terms. Note that the input system term of
   the function will be in the result, either as intermediary or top
   level. *)
let instantiate_term_cert_all_levels
    trans_sys offset scope (term, cert) two_state = 

  (* merge maps of term -> certificate by keeping simplest certificate *)
  let merge_term_cert_maps _ (
    v1: Certificate.t option
  ) (
    v2: Certificate.t option
  ) =
    match v1, v2 with
    | Some ((k1, _) as c1), Some ((k2, _) as c2) ->
      if k1 < k2 then Some c1
      else if k1 > k2 then Some c2
      else
        let size_comp =
          compare (Certificate.size c1) (Certificate.size c2)
        in
        if size_comp <= 0 then Some c1 else Some c2
    | Some c1, None -> Some c1
    | None, Some c2 -> Some c2
    | None, None -> None
  in

  (* merge maps whose values are sets of terms by union *)
  let merge_term_set_maps _ v1 v2 = 
    match v1, v2 with
      | Some s1, Some s2 -> Some (
        Term.TermMap.merge merge_term_cert_maps s1 s2
      )
      | Some s1, None -> Some s1
      | None, Some s2 -> Some s2
      | None, None -> None
  in

  let rec conjuncts t =
    match Term.node_of_term t with
    | Term.T.Node (s, l) when Symbol.node_of_symbol s == `AND ->
      List.concat_map conjuncts l
    | _ -> [ t ]
  in

  (* Instantiate term at all systems, add the instance at the top
     level to a list, and the instances at the intermediate levels
     to a map *)
  let rec instantiate_to_top offset term cert accum = function 

    (* At the top system *)
    | [] -> 

      (* Add to the list of terms at the top level only, not to the
          intermediate terms *)
      (Term.TermMap.singleton term cert, accum)
      
    (* At a system that is not the top system *)
    | (trans_sys, { map_up; guard_clock; guard_cert }) :: tl ->

      (* Instantiate term to this system *)
      let inst_term = instantiate_in_caller trans_sys map_up in

      let guard_inv t =
        (* A two-state invariant of the called system relates two consecutive
        steps OF THAT SYSTEM. Under an activation condition the system only
        steps when its clock is true, so at the caller the pair
        [(offset-1, offset)] is a step of the callee only when the clock is
        true at both instants: guarding at [offset] alone left [offset-1]
        unconstrained -- on a caller step whose predecessor had the clock
        false, the callee's variables at [offset-1] carry arbitrary values,
        and the lifted "invariant" excludes reachable states of the caller.
        Invariant generation then strengthened its checkers with these, and
        certified batches of falsifiable candidates against them (reporting a
        false property valid when a property term was among the candidates).

        A one-state invariant needs the guard as well: on a caller step where
        the clock is false -- in particular any step before the first
        activation -- the callee has not stepped and its variables are
        unconstrained, so the unguarded term excludes reachable caller states
        just the same.

        [guard_clock] is the identity for a call without an activation
        condition, so unconditional calls are unaffected. *)
        if two_state then
          guard_clock Numeral.(pred offset) (guard_clock offset t)
        else guard_clock offset t
      in

      (* The guards of an invariant are too strong for a certificate: it would
         say nothing about the state of the called system at the steps where
         it does not run, in which the system resumes later, and would not be
         inductive. *)
      let guard_certificate phi =
        let one_state, two_states =
          conjuncts phi |> List.partition (fun t ->
            match Term.var_offsets_of_term t with
            | Some lo, Some _ -> Numeral.equal lo offset
            | _ -> true)
        in
        let guard two_state = function
          | [] -> []
          | l -> [ guard_cert ~two_state offset (Term.mk_and l) ]
        in
        Term.mk_and (guard false one_state @ guard true two_states)
      in

      let term' = inst_term term |> guard_inv in
      let cert' = let k, phi = cert in k, inst_term phi |> guard_certificate in

      (* Add instaniated term to intermediate systems *)
      let accum' = 
        match tl with
          | [] -> accum
          | _ -> Map.add trans_sys (Term.TermMap.singleton term' cert') accum 
      in

      (* Continue instantiating *)
      instantiate_to_top offset term' cert' accum' tl

  in


  let merge_accum (t, i) (t', i') = 
    (Term.TermMap.merge merge_term_cert_maps t t', 
     Map.merge merge_term_set_maps i i')
  in

  let top_terms, intermediate_terms = 
    fold_subsystem_instances
      (fun ({ scope = s } as t) instances accum -> 
         
         let res = 
           
         (* Subsystem of scope of the term? *)
         if Scope.equal scope s then 
           
           (* Instantate term at all levels up to the top, return
              singleton lists *)
           instantiate_to_top 
             offset
             term
             cert
             (match instances with
               | [] -> Map.empty
               | _ -> Map.singleton t (Term.TermMap.singleton term cert))
             instances

       else

         (* Start with empty lists *)
         (Term.TermMap.empty, Map.empty)

       in

       (* Combine instances from subsystems and instances from this
          system *)
       List.fold_left merge_accum res accum
           
    )
    trans_sys
  in

  let res_set_to_list (t, s) = (t, Term.TermMap.bindings s) in

  (
    (trans_sys, top_terms) |> res_set_to_list, 
    Map.bindings intermediate_terms |> List.map res_set_to_list
  )


let get_state_var_bounds { state_var_bounds } = state_var_bounds


(* The cutoffs of the unrollings of the recursive functions of the system,
   each with the function and the term stating, at offset zero, that the
   chain of calls from the top system down to the cutoff is executed *)
let cutoff_terms t =
  fold_subsystem_instances
    (fun sub chain acc ->
       let acc = List.concat acc in
       match sub.rec_cutoff with
       | None -> acc
       | Some f ->
         (* [chain] goes from the call of the cutoff up to the top: the
            term is lifted through each call and conjoined with the
            activation of that call, in the variables of the caller *)
         let reached =
           List.fold_left
             (fun term (_, { map_up ; active }) ->
                let term =
                  Term.map_state_vars
                    (fun sv -> try SVM.find sv map_up with Not_found -> sv)
                    term
                in
                Term.mk_and [ active Numeral.zero ; term ])
             Term.t_true
             chain
         in
         (f, reached) :: acc)
    t

(* The recursive functions of the systems that [kind] marks (the cutoffs, or
   the abstracted instances) that the supervisor can evaluate: a system of
   the function carries definitions for it *)
let evaluable_functions_of kind t =
  fold_subsystems ~include_top:true
    (fun acc sub ->
       match kind sub with
       | Some f when sub.check_defs <> [] && not (List.exists (Scope.equal f) acc) ->
         f :: acc
       | _ -> acc)
    [] t

let evaluable_functions t = evaluable_functions_of (fun t -> t.rec_cutoff) t

let abstracted_evaluable_functions t =
  evaluable_functions_of (fun t -> t.rec_abstracted) t

(* The instances of the systems that [kind] marks (the cutoffs, or the
   abstracted instances), each with its function, the term stating at
   offset zero that the chain of calls from the top system down to it is
   executed, its inputs and its outputs with their functional symbols, all
   in the variables of the top system *)
let instances_of kind t =
  fold_subsystem_instances
    (fun sub chain acc ->
       let acc = List.concat acc in
       match kind sub with
       | None -> acc
       | Some f ->
         let lift_sv sv =
           List.fold_left
             (fun sv (_, { map_up }) ->
                try SVM.find sv map_up with Not_found -> sv)
             sv chain
         in
         let active =
           List.fold_left
             (fun term (_, { map_up ; active }) ->
                let term =
                  Term.map_state_vars
                    (fun sv -> try SVM.find sv map_up with Not_found -> sv)
                    term
                in
                Term.mk_and [ active Numeral.zero ; term ])
             Term.t_true
             chain
         in
         let inputs, outputs = sub.rec_cutoff_io in
         (f, active, List.map lift_sv inputs,
          List.map (fun (sv, uf) -> lift_sv sv, uf) outputs)
         :: acc)
    t

let cutoff_instances t = instances_of (fun t -> t.rec_cutoff) t

let abstracted_instances t = instances_of (fun t -> t.rec_abstracted) t

(* The recursive functions with a cutoff in the system *)
let cutoff_functions t =
  List.fold_left
    (fun acc (f, _) -> if List.exists (Scope.equal f) acc then acc else f :: acc)
    [] (cutoff_terms t)

(* The instances of the recursive function of the given scope in the
   system: those of its own scope, and those of the tagged scopes of its
   unrollings (see [LustreTransSys]) *)
let count_instances t f =
  let is_instance_of scope =
    Scope.equal scope f
    || (match scope with
        | tag :: base ->
          Scope.equal base f
          && (let tag = Ident.to_string tag in
              String.length tag > 4 && String.sub tag 0 4 = "rec_")
        | [] -> false)
  in
  fold_subsystem_instances
    (fun sub _ children ->
       List.fold_left (+) (if is_instance_of sub.scope then 1 else 0) children)
    t

(* The recursive functions a cutoff of which the counterexample reaches: at
   some step of the counterexample, the chain of calls down to an instance
   of the function past its unrollings is executed. The outputs of that
   instance are unconstrained, so the counterexample may be spurious. A
   state variable the counterexample has no value for belongs to a call that
   is not in the system the counterexample was found on, which is not
   reached. *)
let cutoffs_reached t cex =
  match cutoff_terms t with
  | [] -> []
  | cutoffs ->
    let path = Model.path_of_trace cex in
    let steps = List.init (Model.path_length path) Numeral.of_int in
    let reached_at term k =
      let model = Model.model_at_k_of_path path k in
      match Eval.eval_term [] model (Term.bump_state k term) with
      | v -> not (Eval.value_is_unknown v) && Eval.bool_of_value v
      | exception _ -> false
    in
    List.fold_left
      (fun acc (f, term) ->
         if List.exists (Scope.equal f) acc then acc
         else if List.exists (reached_at term) steps then f :: acc
         else acc)
      [] cutoffs

(* Carries what was established of [from] over to [into]: the statuses of
   the properties of [from] that [into] has, by name, and the invariants of
   [from] over state variables [into] has. [into] is [from] built again with
   a recursive function unrolled further (see [Kind2Flow]), which has fewer
   behaviors, so what holds of [from] holds of [into]; the instances of
   recursive functions carry fresh scopes in every system, so their state
   variables, and the invariants over them, are not carried over. Neither
   is a result whose certificate is over such variables: the certificate of
   an invariant may be the conjunction of the invariants proved with it,
   over other variables than its own, and certificates are read by
   certification, but also by --print_invs and IVC. *)
let transfer_results ~from ~into =
  let svars = SVS.of_list into.state_vars in
  (* The symbols [into] declares or defines: the predicates of its systems,
     the functions they apply and the recursive functions they define. An
     invariant of [from] built from its predicates (see [mk_trans_sys])
     applies symbols [into] does not have. *)
  let symbols =
    let module UFS = UfSymbol.UfSymbolSet in
    List.fold_left
      (fun acc (uf, _) -> UFS.add uf acc)
      (fold_subsystems
         (fun acc t ->
            List.fold_left
              (fun acc block ->
                 List.fold_left (fun acc (uf, _, _) -> UFS.add uf acc) acc block)
              (UFS.union (UFS.of_list t.ufs) acc)
              t.rec_fun_defs)
         UFS.empty into)
      (uf_defs into)
  in
  let known inv =
    Term.state_vars_of_term inv
    |> SVS.for_all (fun sv -> StateVar.is_const sv || SVS.mem sv svars)
    && UfSymbol.UfSymbolSet.subset (Term.uf_symbols_of_term inv) symbols
  in
  let known_cert (_, cert) = known cert in
  from.properties |> List.iter (fun { P.prop_name ; P.prop_status } ->
    try
      match prop_status with
      | P.PropUnknown -> ()
      | P.PropInvariant cert when known_cert cert ->
        set_prop_invariant into prop_name cert ;
        add_invariant into (get_prop_term into prop_name) cert false |> ignore
      | P.PropInvariant _ -> ()
      | status -> set_prop_status into prop_name status
    with PropertyNotFound _ -> ()) ;
  let carry two_state inv =
    match Invs.find from.invariants inv with
    | Some cert when known inv && known_cert cert ->
      if two_state then Invs.add_ts into.invariants inv cert
      else Invs.add_os into.invariants inv cert
    | _ -> ()
  in
  Invs.get_os from.invariants |> Term.TermSet.iter (carry false) ;
  Invs.get_ts from.invariants |> Term.TermSet.iter (carry true)



(* Same as above without certificates *)
let instantiate_term_all_levels trans_sys offset scope term two_state =
  let dummy_cert = -1, term in
  let (sys_top, t_top), inter_c =
    instantiate_term_cert_all_levels trans_sys offset scope (term, dummy_cert)
      two_state
  in
  (sys_top, List.map fst t_top),
  List.map (fun (subsys, t_subs) ->
      subsys, List.map fst t_subs) inter_c


let enforce_constantness_via_equations sys =
  let const_svars =
    state_vars sys |> List.filter (fun sv -> StateVar.is_const sv)
  in
  let sys' =
    match const_svars with
    | [] -> sys
    | _ -> (
      List.iter (fun sv -> StateVar.set_const false sv) const_svars ;
      let (_, init_eq, trans_eq) = init_trans_open sys in
      let init_eq =
        init_eq |> Term.map_vars (fun v ->
          let sv = Var.state_var_of_state_var_instance v in
          if List.mem sv const_svars then
            Var.mk_state_var_instance sv Numeral.zero
          else
            v
        )
      in
      let trans_eq =
        trans_eq |> Term.map_vars (fun v ->
          let sv = Var.state_var_of_state_var_instance v in
          if List.mem sv const_svars then
            Var.mk_state_var_instance sv Numeral.one
          else
            v
        )
      in
      let trans_eq =
        let eqs =
          const_svars |> List.map (fun sv ->
            let var_at_1 = Var.mk_state_var_instance sv Numeral.one in
            let var_at_0 = Var.mk_state_var_instance sv Numeral.zero in
            Term.mk_eq [Term.mk_var var_at_1; Term.mk_var var_at_0]
          )
        in
        Term.mk_and (trans_eq :: eqs)
      in
      let sys' =
        set_subsystem_equations sys (scope_of_trans_sys sys) init_eq trans_eq
      in
      let global =
        global_constraints sys |> List.map (fun c ->
          c |> Term.map_vars (fun v ->
            let sv = Var.state_var_of_state_var_instance v in
            if List.mem sv const_svars then
              Var.mk_state_var_instance sv Numeral.zero
            else
              v)
        )
      in
      set_global_constraints sys' global
    )
  in
  sys', const_svars

let global_const_state_vars { global_consts } = 
  List.map Var.state_var_of_state_var_instance global_consts

let slice_term (cone_of_influence : SVS.t) (term : Term.t) =
  let state_var_of_state_var_instance_opt var =
    try Some (Var.state_var_of_state_var_instance var) with _ -> None
  in

  (* A conjunct is kept if it constrains a state variable in the cone of
     influence, or no state variable at all: a constraint that holds in
     every state, such as the value of a function at constant arguments
     (see [LustreTransSys]), may matter to any property *)
  let keep_term t =
    let state_vars =
      Term.vars_of_term t |> Var.VarSet.to_seq
      |> Seq.filter_map state_var_of_state_var_instance_opt
    in
    Seq.is_empty state_vars
    || Seq.exists
      (fun x -> StateVar.StateVarSet.mem x cone_of_influence)
      state_vars
  in
  try
    assert ((Term.node_symbol_of_term term |> Symbol.node_of_symbol) == `AND);
    Term.node_args_of_term term |> List.filter keep_term |> Term.mk_and
  with _ ->
    if keep_term term then term else Term.mk_true ()

let rec slice_system sys cone_of_influence =

  let initial_term = init_of_bound None sys init_base |> slice_term cone_of_influence in
  let transition_term = trans_of_bound None sys trans_base |> slice_term cone_of_influence in

  let sys =
    set_subsystem_equations sys (scope_of_trans_sys sys) initial_term
      transition_term
  in
  {
    sys with
    subsystems =
      List.map
        (fun (system, instances) ->
          (slice_system system cone_of_influence, instances))
        sys.subsystems;
    properties =
      List.filter
        (fun property ->
          property.Property.prop_term |> Term.vars_of_term |> Var.VarSet.to_seq
          |> Seq.filter_map (fun var ->
                 try Some (Var.state_var_of_state_var_instance var)
                 with _ -> None)
          |> Seq.exists (fun sv -> SVS.mem sv cone_of_influence))
        sys.properties;
  }

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
  
