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

module Ids = Lib.ReservedIds

module I = LustreIdent
module D = LustreIndex
module E = LustreExpr
module C = LustreContract
module N = LustreNode
module S = LustreSlicing
module G = LustreGlobals
module NI = NodeId

module A = Analysis
module P = Property

module SVS = StateVar.StateVarSet
module SVM = StateVar.StateVarMap
module TM = Type.TypeMap


type settings = {
  preserve_sig: bool;
  slice_nodes: Flags.slice_nodes;
  add_functional_constraints: bool;
  slice_to_prop: P.t option
}

let default_settings = {
  preserve_sig = false ;
  slice_nodes = Flags.slice_nodes () ;
  add_functional_constraints = true ;
  slice_to_prop = None
}

module NodeInstance = struct
  
  type t = NI.t * int NI.Map.t

  let equal (node_id1, num_unrollings1) (node_id2, num_unrollings2) =
    (NodeId.equal node_id1 node_id2) &&
    (NI.Map.equal Int.equal num_unrollings1 num_unrollings2)

  let compare (node_id1, num_unrollings1) (node_id2, num_unrollings2) =
    let cmp_id = NodeId.compare node_id1 node_id2 in
    if cmp_id <> 0 then cmp_id
    else NI.Map.compare Int.compare num_unrollings1 num_unrollings2

end

module NodeInstanceMap = Map.Make(NodeInstance)

(*
(* Hash map from node scopes to their index for fresh state variables.
   Used to make sure fresh state variables are indeed fresh after a restart,
   without risking to reach [MAXINT]. *)
let scope_index_map = ref Scope.Map.empty
(* Returns a fresh index for a scope. *)
let index_of_scope s =
  let curr =
    try !scope_index_map |> Scope.Map.find s with Not_found -> 0
  in
  scope_index_map := !scope_index_map |> Scope.Map.add s (curr + 1) ;
  curr
*)

(* Numbered in the range of the calling domain: the resulting tag names
   state variable scopes, and a collision would alias the state
   variables of two distinct recursive unrollings. *)
let node_num_id =
  Domain.DLS.new_key (fun () -> ref (Lib.fresh_name_base ()))

let get_node_num_id () =
  let r = Domain.DLS.get node_num_id in
  let id = !r in
  r := id + 1 ;
  id

let get_rec_tag id = Format.asprintf "rec_%d" id

(* Transition system and information needed when calling it *)
type node_def = {

  (* Node the transition system was created from *)
  node : LustreNode.t;

  (* Initial state predicate *)
  init_uf_symbol : UfSymbol.t;

  (* Transition relation predicate *)
  trans_uf_symbol : UfSymbol.t;

  (* Transition system for node *)
  trans_sys : TransSys.t;

  (* Stateful local variables to be instantiated by the caller 

     Local variables of the callees of the node *)
  stateful_locals : StateVar.t list;

  (* Init flags to be set to true *)
  init_flags : StateVar.t list;

  (* Properties to be instantiated by the caller 

     Properties of the callees of the node *)
  properties : P.t list;

  history_svars: (StateVar.t list) SVM.t TM.t;

  ctr_svars: StateVar.t list ;

  definition_set : Term.TermSet.t;
  (* Terms which occur as part of a definition *)
}


(* ********************************************************************** *)
(* Instantiate in calling node                                            *)
(* ********************************************************************** *)

(* Instantiate state variable to the scope of a different node *)
let lift_state_var state_var_map state_var = 

  try 

    (* Find state variable in map *)
    SVM.find state_var state_var_map

  (* Fail, because we don't want a term with state variables of mixed
     scopes *)
  with Not_found -> 

    Format.printf "state_var_map: @[<v>%a@]@."
      (pp_print_list (fun fmt (k,b) ->
        Format.fprintf fmt "%a -> %a"
          StateVar.pp_print_state_var k
          StateVar.pp_print_state_var b)
        "@ "
      ) (SVM.bindings state_var_map) ;

    raise
      (Invalid_argument
         (Format.asprintf 
            "lift_term: state variable %a not found in map"
            StateVar.pp_print_state_var state_var))


(* Instantiate the variables of the term to the scope of a different
   node *)
let lift_term state_var_map term =

  Term.map

    (function _ -> function 

       (* Need to instantiate free variables *)
       | term when Term.is_free_var term -> 

         (* Get variable of term, this will not fail *)
         let var = Term.free_var_of_term term in

         (* Only if variable is an instance of a state variable *)
         if Var.is_state_var_instance var then 

           (* Get state variable of free variable *)
           let state_var = Var.state_var_of_state_var_instance var in

           (* Get offset of variable instance *) 
           let offset = Var.offset_of_state_var_instance var in

           (* Lift state variable to scope of calling node *)
           let state_var' = lift_state_var state_var_map state_var in


           (* Return state variable instance of the lifted state
              variable at the same offset *)
           Term.mk_var (Var.mk_state_var_instance state_var' offset)

         (* A constant input of the called node, such as the size of an
            array, appears in the termination checks of a recursive
            function. Global constants are shared and not in the map.

            The actual argument need not be a constant state variable: the
            abstraction of an argument such as [n + 1] is shared with the
            other occurrences of the expression, also those passed to a
            non-constant input. Such a variable is taken at the offset of the
            lifted terms, which are all stated at [TransSys.prop_base];
            [Var.mk_state_var_instance] returns a constant state variable
            for a constant one. *)
         else if Var.is_const_state_var var then (

           let state_var = Var.state_var_of_state_var_instance var in

           match SVM.find_opt state_var state_var_map with
           | Some state_var' ->
             Term.mk_var
               (Var.mk_state_var_instance state_var' TransSys.prop_base)
           | None -> term

         )

         else

           (* No change if free variable is not an instance of a state
              variable *)
           term

       (* No change term that are not free variables *)
       | term -> term)

    term


(* Pretty-print the indices of the instance a node call stands for, if it is
   one of the instances a call in an array equation expands into.

   The instances share the position of the call, and property statuses are
   matched by name: the indices keep the names of the properties lifted from
   the instances distinct. *)
let pp_print_call_instance ppf instance =
  List.iter (Format.fprintf ppf "[%d]") instance

(* Lift the name of a property in an internal node (see
   [NodeId.is_internal]).

   The name of the node means nothing to the user, and the position of its
   call is the position of the expression it stands for, which the names of
   its properties already carry: a property is named as in the node, with the
   indices of the instance of the call right after the first position in the
   name. The call of the internal node is transparent, so these are the outer
   indices of the instance of the first call in the name, before its own ones,
   as for a call in a comprehension over several indices. A name with no
   position takes the indices at its end.

   Every instance of a call has as many indices, so the names lifted from the
   instances of a call stay distinct. *)
let lift_internal_prop_name instance prop_name =
  let indices = string_of_t pp_print_call_instance instance in
  let len = String.length prop_name in
  (* The index right after the digits from [i] on, if there is one *)
  let rec digits_end i =
    if i < len && prop_name.[i] >= '0' && prop_name.[i] <= '9' then
      digits_end (i + 1)
    else i
  in
  let digits_after i = let j = digits_end i in if j > i then Some j else None in
  (* The index right after a position "[LnCm]" that starts at [i], if any *)
  let position_end i =
    if i + 1 < len && prop_name.[i] = '[' && prop_name.[i + 1] = 'L' then
      match digits_after (i + 2) with
      | Some j when j < len && prop_name.[j] = 'C' -> (
        match digits_after (j + 1) with
        | Some k when k < len && prop_name.[k] = ']' -> Some (k + 1)
        | _ -> None)
      | _ -> None
    else None
  in
  let rec first_position_end i =
    if i >= len then None
    else
      match position_end i with
      | Some j -> Some j
      | None -> first_position_end (i + 1)
  in
  match first_position_end 0 with
  | Some i ->
    String.sub prop_name 0 i ^ indices ^ String.sub prop_name i (len - i)
  | None -> prop_name ^ indices

(* Lift the name of a property in a subnode by adding the position of
   the node call, and the indices of the instance if any *)
let lift_prop_name ~internal node_name pos instance prop_name =

  if internal then lift_internal_prop_name instance prop_name else

  (* Pretty-print a position as attributes *)
  let pp_print_pos ppf pos = 

    (* Do not print anything for a dummy position *)
    if is_dummy_pos pos then () else 

      Lib.pp_print_line_and_column ppf pos

  in

  let node_name = string_of_t (LustreIdent.pp_print_ident true) node_name in

  string_of_t
    (fun ppf prop_name ->
       Format.fprintf
         ppf
         "%s%a%a%t%s"
         node_name
         pp_print_pos pos
         pp_print_call_instance instance
         Lib.StringValues.pp_print_scope_sep
         prop_name)
    prop_name



(* ********************************************************************** *)
(* Properties of contracts                                                *)
(* ********************************************************************** *)

(* Create a property from Lustre expression *)
let property_of_expr
  ?(prop_kind=P.Invariant)
  candidate
  prop_name
  prop_status
  prop_source
  src_expr
  { E.expr_step; E.expr_init }
=

  (* Terms for initial state and step state must be equal. Otherwise
     we would need to abstract to a fresh variable. *)
  assert (E.equal_expr expr_step expr_init);

  (* Term of expresssion *)
  let prop_term = E.cur_term_of_expr TransSys.prop_base expr_step in

  let prop_source =
    if candidate then P.Candidate { source = Some prop_source ; report = false }
    else prop_source
  in

  (* Return property *)
  { P.prop_name ; P.prop_source ; P.prop_term ; P.prop_status ; prop_kind ; P.prop_expr = src_expr}

(* Creates the conjunction of a list of contract svar. *)
let conj_of l = List.map (fun { C.svar } -> E.mk_var svar) l |> E.mk_and_n

(* Creates the term conjunction of a list of contract svar. *)
let term_conj_of l = List.map (
  fun { C.svar } ->
    Var.mk_state_var_instance svar Numeral.zero |> Term.mk_var
) l |> Term.mk_and

(* The assumption of the contract. *)
let assumption_of_contract { C.assumes } = conj_of assumes

(* The mode requirements of a contract, for test generation. *)
let ass_and_mode_requires_of_contract = function
| Some { C.assumes ; C.modes } -> (
    match assumes with
      | [] -> None
      | _ -> Some (term_conj_of assumes)
  ), modes |> List.map (
    fun { C.path ; C.requires } -> path, term_conj_of requires
  )
| None -> None, []


let non_vacuity_check scope name pos requires props =
  match requires with
  | { C.scope = s } :: _ ->
    let name =
      Format.asprintf "%a%s%a" (
        pp_print_list (
          fun fmt (pos, call) ->
            Format.fprintf fmt "%s%a%t"
              call Lib.pp_print_line_and_column pos Lib.StringValues.pp_print_scope_sep
        ) ""
      ) s name Lib.pp_print_line_and_column pos 
    in
    let guard = conj_of requires in
    let sexprs = (List.map (fun { C.src_expr } -> (src_expr)) requires) in
    property_of_expr
      ~prop_kind:(P.Reachable None) 
      false
      name
      P.PropUnknown
      (P.NonVacuityCheck (pos, scope))
      (Some (sexprs |> String.concat " and "))
      (E.mk_not guard)
    :: props
  | _ ->
    props

let mode_non_vacuity_checks scope { C.modes } =
  if Flags.check_nonvacuity () then (
    List.fold_left
      (fun props { C.name ; C.pos; C.requires } ->
        let name = Format.asprintf "%a" (I.pp_print_ident true) name in
        non_vacuity_check scope name pos requires props
      )
      []
      modes
  )
  else []

(* The guarantees of a contract, including mode implications, as properties. *)
let guarantees_of_contract scope { C.guarantees ; C.modes } =
  (* Originally properties are unknown. *)
  let prop_status = P.PropUnknown in
  (* Creates a property for a guarantee. *)
  let guarantee_of_svar ({ C.svar ; C.pos } as sv, is_cand) =
    property_of_expr
      is_cand
      (C.prop_name_of_svar sv "guarantee" "")
      prop_status
      (P.Guarantee (pos, scope))
      (Some sv.src_expr)
      (E.mk_var svar)
  in
  (* Creates properties for mode implications of a mode. *)
  let implications_of_modes modes acc =
    modes |> List.fold_left (
      fun acc { C.name ; C.pos; C.requires ; C.ensures ; C.candidate } ->
        let name = Format.asprintf "%a" (I.pp_print_ident true) name in
        (* LHS of the implication. *)
        let guard = conj_of requires in
        (* Generating one property per ensure. *)
        let ensure_props =
          ensures |> List.fold_left (
            fun acc ({ C.pos ; C.svar } as sv) -> (
              E.mk_var svar |> E.mk_impl guard
              |> property_of_expr
                candidate
                (C.prop_name_of_svar sv name (Format.asprintf "%tensure" Lib.StringValues.pp_print_scope_sep))
                prop_status
                (P.GuaranteeModeImplication (pos, scope))
                (Some sv.src_expr)
            ) :: acc
          ) acc
        in
        if Flags.check_nonvacuity () then (
          (* Generating one non-vacuity check per mode *)
          non_vacuity_check scope name pos requires ensure_props
        )
        else ensure_props
    ) acc
  in

  guarantees |> List.map guarantee_of_svar |> implications_of_modes modes

(* The assumptions of a contract as properties. *)
let subrequirements_of_contract
  call_pos call_instance scope node_id svar_map { C.assumes }
=
  assumes |> List.map (
    fun { C.pos ; C.name ; C.svar ; C.src_expr} ->
      let prop_term =
        Var.mk_state_var_instance svar TransSys.prop_base
        |> Term.mk_var
        |> lift_term svar_map
      in
      let prop_name =
        match name with
        | _ when NI.is_internal node_id ->
          let name =
            match name with
            | None -> Format.asprintf "assume%a" pp_print_line_and_column pos
            | Some n -> n
          in
          (* The subtype check of an ascription the user wrote is reported as
             a type ascription *)
          let subtype = "SubType" in
          let name =
            if LustreGenNodes.is_user_ascription node_id
               && Lib.string_starts_with name subtype
            then
              "TypeAscription"
              ^ String.sub name (String.length subtype)
                  (String.length name - String.length subtype)
            else name
          in
          lift_internal_prop_name call_instance name
        | None -> (
          Format.asprintf "%a%a%a%tassume%a"
            NI.pp_print_node_id_user_name node_id
            pp_print_line_and_column call_pos
            pp_print_call_instance call_instance
            Lib.StringValues.pp_print_scope_sep
            pp_print_line_and_column pos
        )
        | Some n -> (
          Format.asprintf "%a%a%a%t%s"
            NI.pp_print_node_id_user_name node_id
            pp_print_line_and_column call_pos
            pp_print_call_instance call_instance
            Lib.StringValues.pp_print_scope_sep n
        )
      in
      let prop_status = P.PropUnknown in
      let prop_source = P.Assumption (pos, (scope, call_pos)) in
      { P.prop_name ;
        P.prop_source ;
        P.prop_term ;
        P.prop_status ;
        prop_kind = Invariant ; 
        P.prop_expr = Some src_expr}
  )

let bounded_check call_pos call_instance caller_rf =
  let prop_name =
    Format.asprintf "bounded_check%a%a"
      pp_print_line_and_column call_pos
      pp_print_call_instance call_instance
  in
  (* Lexicographic termination requires the measure to be bounded below, i.e.
     each component is non-negative. *)
  let prop_term =
    List.map (E.base_term_of_expr TransSys.prop_base) caller_rf
    |> LustreFunDefs.bounded_below
    |> Term.convert_select
  in
  let prop_expr =
    List.map (fun e -> Format.asprintf "(0 <= %a)" (E.pp_print_expr false) e) caller_rf
    |> String.concat " and "
  in
  let prop_status = P.PropUnknown in
  let prop_source = P.TerminationCheck call_pos in
  { P.prop_name ;
    P.prop_source ;
    P.prop_term ;
    P.prop_status ;
    P.prop_kind = Invariant;
    P.prop_expr = Some prop_expr
  }

let decrease_check call_pos call_instance svar_map src_expr caller_rf callee_rf =
  let prop_name =
    Format.asprintf "decrease_check%a%a"
      pp_print_line_and_column call_pos
      pp_print_call_instance call_instance
  in
  let callee_rf_terms =
    List.map (fun e ->
      E.base_term_of_expr TransSys.prop_base e |> lift_term svar_map) callee_rf
  in
  let caller_rf_terms =
    List.map (E.base_term_of_expr TransSys.prop_base) caller_rf
  in
  (* The measure strictly decreases in the lexicographic order (see
     [LustreFunDefs.lex_lt]) *)
  let prop_term =
    LustreFunDefs.lex_lt callee_rf_terms caller_rf_terms |> Term.convert_select
  in
  (* Prefer the source-level rendering reconstructed during node generation
     (e.g. "n - 1 < n"); fall back to the normalized term otherwise. *)
  let prop_expr =
    match src_expr with
    | Some e -> e
    | None ->
      Format.asprintf "%a" (E.pp_print_term_as_expr false) prop_term
  in
  let prop_status = P.PropUnknown in
  let prop_source = P.TerminationCheck call_pos in
  { P.prop_name ;
    P.prop_source ;
    P.prop_term ;
    P.prop_status ;
    P.prop_kind = Invariant;
    P.prop_expr = Some prop_expr
  }

(* The termination checks of a contract as properties. *)

(* An empty ranking function marks an ADT measure, whose decrease is
   established statically instead (LustreCheckADTDecreases). Caller and callee
   are always empty together, since MixedDecreasesKindsInScc rejects an SCC
   that mixes the two kinds of measure. *)
let termination_checks
  call_pos call_instance svar_map src_expr caller_rf callee_rf
=
  if caller_rf = [] || callee_rf = [] then []
  else
    [bounded_check call_pos call_instance caller_rf;
     decrease_check
       call_pos call_instance svar_map src_expr caller_rf callee_rf]

(* Builds the abstraction of a node given its contract.
If the contract is [(a, g, {r_i, e_i})], then the abstraction is
[ a => ( g and /\ {r_i => e_i} ) ]. *)
let abstraction_of_contract assumption_assumed
  { C.assumes ; C.sofar_assump ; C.guarantees ; C.modes } =
  (* LHS of the implication. *)
  let lhs =
    if (assumes <> [] && not assumption_assumed) then
      match sofar_assump with
      | None -> conj_of assumes
      | Some v -> E.mk_var v
    else
      E.t_true
  in
  (* Guarantee. *)
  let gua = guarantees |> List.map (fun ({ C.svar }, _) -> E.mk_var svar) in
  (* Adding mode implications to guarantees. *)
  modes |> List.fold_left (
    fun acc { C.requires ; C.ensures } ->
      (E.mk_impl (conj_of requires) (conj_of ensures)) :: acc
  ) gua
  |> E.mk_and_n
  (* Building actual abstraction. *)
  |> E.mk_impl lhs

(* A one element list with the property corresponding to
   at least one mode of a contract being active, or
   the empty list if no mode is present *)
let one_mode_active scope { C.modes } =
  if modes = [] then
    [] (* failwith "one_mode_active asked on mode-less contract" ; *)
  else (
    let first_mode = List.hd modes in
    let pos = first_mode.C.pos in
    let rev_path = first_mode.C.path |> List.rev |> List.tl in
    let name =
      let l = ("_one_mode_active" :: rev_path) |> List.rev in
      Format.asprintf "%a"
        (pp_print_list Format.pp_print_string ".") l
    in
    (* Disjunction of mode requirements. *)
    let prop =
      modes |> List.map (fun { C.requires } -> conj_of requires) |> E.mk_or_n
      (* Building property. *)
      |> property_of_expr false name
          P.PropUnknown (P.GuaranteeOneModeActive (pos, scope)) None
    in
    [prop]
  )




(* ********************************************************************** *)
(* Constraints from types                                                 *)
(* ********************************************************************** *)

(* Add constraint for subrange/enumeration *)
let add_constraints_of_type init terms state_var =
  (* Get type of state variable *)
  let state_var_type = StateVar.type_of_state_var state_var in

  if Type.is_array state_var_type then (

    let base_type = Type.last_elem_type_of_array state_var_type in

    let indices =
      Type.all_index_types_of_array state_var_type 
      |> List.map (fun ty -> ty, Var.mk_fresh_var ty)
    in

    let array_var =
      Var.mk_state_var_instance state_var
        (if init then TransSys.init_base else TransSys.trans_base)
      |> Term.mk_var
    in

    let select_term =
      List.fold_left
        (fun acc (_, iv) -> Term.mk_select acc (Term.mk_var iv))
        array_var
        indices
    in

    let ct = 
      if Type.is_enum base_type then 
        let l, u = Type.bounds_of_enum base_type in 
        Term.mk_leq [ Term.mk_num l; select_term; Term.mk_num u]
      else 
        match Type.bounds_of_int_range base_type with 
          | Some l, Some u -> Term.mk_leq [ Term.mk_num l; select_term; Term.mk_num u]
          | None, Some u -> Term.mk_leq [ select_term; Term.mk_num u]
          | Some l, None -> Term.mk_leq [ Term.mk_num l; select_term]
          | None, None -> Term.mk_bool true
    in

    let qct =
      List.fold_left
        (fun acc (ty, iv) ->
           match Type.node_of_type ty with
           | (Type.IntRange (Some i, Some j) | Type.Enum (i, j)) when Flags.Arrays.inline () -> (
             let cj = ref [] in
             for x = (Numeral.to_int j) downto (Numeral.to_int i) do
               cj := Term.mk_let [iv, Term.mk_num_of_int x] acc :: !cj
             done;
             Term.mk_and !cj
           )
           | (Type.IntRange (Some i, Some j) | Type.Enum (i, j)) -> (
             let bounds =
               Term.mk_leq
                 [ Term.mk_num i; Term.mk_var iv; Term.mk_num Numeral.(j - one)]
             in
             Term.mk_forall [iv] (Term.mk_implies [bounds; acc])
           )
           | Type.IntRange (None, Some j) -> (
             let bounds =
               Term.mk_leq
                 [ Term.mk_var iv; Term.mk_num Numeral.(j - one)]
             in
             Term.mk_forall [iv] (Term.mk_implies [bounds; acc])
           )
           | Type.IntRange (Some i, None) -> (
             let bounds =
               Term.mk_leq
                 [ Term.mk_num i; Term.mk_var iv; ]
             in
             Term.mk_forall [iv] (Term.mk_implies [bounds; acc])
           )
           | _ ->
             Term.mk_forall [iv] acc)
        ct
        indices
      |> Term.convert_select
    in

    qct :: terms

  )

  else (
    (* Get bounds of integer range *)
    let l, u = 
      (if Type.is_int_range state_var_type
      then None, None
      else Type.bounds_of_enum state_var_type |> (fun (a, b) -> Some a, Some b))
    in
    let 
    var = Var.mk_state_var_instance state_var 
                    (if init then TransSys.init_base else TransSys.trans_base) |> Term.mk_var
    in

    (* Constrain values of variable between bounds *)
    match l, u with 
      | Some l, Some u ->
        Term.mk_leq
          [ Term.mk_num l; var; Term.mk_num u ]
        (* Add to terms *)
        :: terms 
      | Some l, None ->
        Term.mk_leq
          [ Term.mk_num l; var; ]
      (* Add to terms *)
      :: terms 
    | None, Some u -> 
      Term.mk_leq
        [ var; Term.mk_num u ]
      (* Add to terms *)
      :: terms 
    | None, None -> Term.mk_bool true :: terms
  )


(* The variables of the free constants, in the order of their
   declarations *)
let vars_of_free_constants globals =
  List.concat_map
    (fun (_, vt, _) -> D.fold (fun _ v acc -> v :: acc) vt [] |> List.rev)
    globals.G.free_constants

(* The constraints on the free constants: their refinements and subranges,
   the canonical forms [adt_constraints] of those of a type with an ADT, and
   the ranges of those of an enumerated type *)
let constraints_of_free_constants globals adt_constraints =
  let enum_consts =
    vars_of_free_constants globals
    |> List.map Var.state_var_of_state_var_instance
    |> List.filter (fun state_var ->
      let ty = StateVar.type_of_state_var state_var in
      Type.is_enum
        (if Type.is_array ty then Type.last_elem_type_of_array ty else ty))
  in
  List.fold_left
    (add_constraints_of_type true)
    (List.map
       (E.base_term_of_t TransSys.init_base)
       (globals.G.global_constraints @ adt_constraints))
    enum_consts



(* ********************************************************************** *)
(* Node calls                                                             *)
(* ********************************************************************** *)

(* Add instance of called node to list of subsystems

   Group instances of the same node together, each has a different
   state variable map and guarding function. *)
let rec add_subsystem' trans_sys instance accum =

  function 

    (* No other instance of this node found: add as a singleton list  *) 
    | [] -> 

      (trans_sys, [instance]) :: accum

    (* Check if there is another instance of this node  *)
    | (trans_sys', inst) as h :: tl -> 

      (* Compare transition systems by name *)
      if TransSys.equal_scope trans_sys trans_sys' then 

        (* Add node instance to previous instances, append remainder of
           list of subsystems and return *)
        List.rev_append
          ((trans_sys, (instance :: inst)) :: accum)
          tl

      else

        (* Keep searching for transition system in tail of list *)
        add_subsystem' 
          trans_sys
          instance
          (h :: accum)
          tl
      
(* Add instance of called node to list of subsystems *)
let add_subsystem
    trans_sys
    uid
    pos
    map_up
    map_down
    guard_clock
    guard_cert
    active
    assumes
    subsystems =

  let instance =
    { TransSys.uid;
      TransSys.pos; 
      TransSys.map_up; 
      TransSys.map_down; 
      TransSys.guard_clock;
      TransSys.guard_cert;
      TransSys.active;
      TransSys.assumes }
  in

  (* Use recursive function with empty accumulator *)
  add_subsystem'
    trans_sys
    instance
    []
    subsystems


(* Change the bounds of state variables to the ones corresponding to actual
   parameters of the node call *)
let register_call_bound globals map_up sv =
  let bounds =
    try StateVar.StateVarHashtbl.find globals.G.state_var_bounds sv
    with Not_found -> [] in

  let bounds = List.map (fun b -> match b with
      | E.Fixed _ | E.Unbound _ -> b
      | E.Bound e ->
        let t = E.unsafe_term_of_expr e in
        let svs = Term.state_vars_of_term t |> SVS.elements in
        let sigma =
          List.fold_left (fun acc s ->
              (*assert (StateVar.is_const s);
              let v = Var.mk_const_state_var s in*)
              let v = Var.mk_state_var_instance s Numeral.zero in
              try
                let sv' = SVM.find s map_up in
                (*assert (StateVar.is_const sv');
                let tv' = Var.mk_const_state_var sv' |> Term.mk_var in*)
                let tv' = Var.mk_state_var_instance sv' Numeral.zero |> Term.mk_var in
                (v, tv') :: acc
              with Not_found -> acc) [] svs
          |> List.rev in
        if sigma = [] then b
        else
          E.Bound (Term.apply_subst sigma t |> E.unsafe_expr_of_term)
    ) bounds in
  StateVar.StateVarHashtbl.add globals.G.state_var_bounds sv bounds

let add_call_context_to_prop call_context prop =
  match call_context with
  | None -> prop
  | Some sv -> (
    let v = Var.mk_state_var_instance sv TransSys.prop_base in
    { prop with P.prop_term = Term.mk_implies [Term.mk_var v; prop.P.prop_term] }
  )

(* Return term and lifted property for node call 

   This factors out node calls with or without an activation
   condition *)
let call_terms_of_node_call mk_fresh_state_var globals caller_comp_type
    relevant_call
    { N.call_node_id ;
      N.call_id        ;
      N.call_pos       ;
      N.call_instance  ;
      N.call_context   ;
      N.call_inputs    ;
      N.call_oracles   ;
      N.call_outputs   ;
      N.call_rec_decrease_expr ;}
    node_locals
    node_props
    node_hist_svars
    node_crt_svars
    { init_uf_symbol  ;
      trans_uf_symbol ;
      node = {
        N.comp_type;
        N.inputs    ;
        N.oracles   ;
        N.outputs   ;
        N.contract  ;
      }               ;
      stateful_locals ;
      properties      ;
      history_svars   ;
      ctr_svars ;
    } =

  (* Initialize map of state variable in callee to instantiated state
     variable in caller *)
  let state_var_map_up, state_var_map_down = 

    (SVM.empty, SVM.empty)

    (* Map actual to formal inputs *)
    |> D.fold2 (
      fun _ state_var inst_state_var (state_var_map_up, state_var_map_down) -> 
         (SVM.add state_var inst_state_var state_var_map_up,
          SVM.add inst_state_var state_var state_var_map_down)
     ) inputs call_inputs

    (* Map actual to formal outputs *)
    |> D.fold2 (
      fun _ state_var inst_state_var (state_var_map_up, state_var_map_down) -> 
         (SVM.add state_var inst_state_var state_var_map_up,
          SVM.add inst_state_var state_var state_var_map_down)
    ) outputs call_outputs

    |> fun (state_var_map_up, state_var_map_down) ->

        (* Map actual to formal oracles *)
        List.fold_left2 (
          fun (state_var_map_up, state_var_map_down) state_var inst_state_var -> 
             (SVM.add state_var inst_state_var state_var_map_up,
              SVM.add inst_state_var state_var state_var_map_down)
        ) (state_var_map_up, state_var_map_down)
          oracles
          call_oracles

  in

  (* Create fresh state variable for each state variable local
     to the called node and add to the respective data
     structures *)
  let node_locals, call_locals, (state_var_map_up, state_var_map_down) = 

    (* Need to preserve the order of the stateful_locals in call_locals *)
    List.fold_right

      (fun state_var (locals, call_locals, (state_var_map_up, state_var_map_down)) -> 

         (* Create a fresh state variable in the caller *)
         let inst_state_var =
           let name =
             let row, col = row_col_of_pos call_pos in
             Format.asprintf "inst_%a_l%dc%d_%a_%d"
               NI.pp_print_node_id_internal_name call_node_id
               row col
               StateVar.pp_print_state_var state_var
               call_id
           in
           mk_fresh_state_var
             ?is_const:(Some (StateVar.is_const state_var))
             ?for_inv_gen:(Some true)
             ?inst_for_sv:(Some state_var)
             name
             (StateVar.type_of_state_var state_var)
         in

         N.set_state_var_instance
           inst_state_var call_pos (NI.get_internal_name call_node_id |> I.of_hstring) state_var;
          (* No need to call N.add_state_var_def for local instances
             because they have no definition in this node *)
         
         (* Add fresh state variable to locals of this node, to actual
            input parameters of node call and to map of state variable
            instances *)
         (inst_state_var :: locals,
          inst_state_var :: call_locals,
          (SVM.add state_var inst_state_var state_var_map_up,
           SVM.add inst_state_var state_var state_var_map_down)))

      (* All stateful local variables of the called node

         This includes the init flag and the instance variable. *)
      stateful_locals

      (* Add to local variables of the node, start with empty list of
         variables instantiated at the call, and extend the state
         variable map *)
      (node_locals, [], (state_var_map_up, state_var_map_down))

  in

  let node_hist_svars =
    let lifted_hist_svars =
      history_svars |> TM.map (fun m ->
        SVM.fold (fun sv l acc ->
          let sv' = lift_state_var state_var_map_up sv in
          let l' =
            List.map (fun h_sv -> lift_state_var state_var_map_up h_sv) l
          in
          SVM.add sv' l' acc
        )
        m
        SVM.empty
      )
    in
    TM.union
      (fun _ m1 m2 -> Some (SVM.union (fun _ l1 l2 ->
        Some (l1 @ l2)
      ) m1 m2))
      lifted_hist_svars
      node_hist_svars
  in

  let node_crt_svars =
    (List.map (lift_state_var state_var_map_up) ctr_svars)
    @ node_crt_svars
  in

  (* An internal node is not analyzed on its own in a modular analysis (see
     [Strategy.is_candidate_for_analysis]), and it stands for a part of the
     body of the calling node: its properties may only hold under the
     condition its call is guarded by, so they are checked in the calling node
     in any case *)
  let internal = NI.is_internal call_node_id in
  let lift = internal || not (Flags.modular ()) in

  (* Instantiate properties of the called node in this node *)
  let node_props =
    properties
    |> List.filter (fun p ->
      match P.get_prop_original_source p with
      | P.Assumption _ -> true
      (* Candidate invariants are lifted so that, once proven, they can
         strengthen the analysis of the calling node *)
      | P.Candidate _ -> lift
      | _ ->
        S.props_lifted_from_call ~relevant:(relevant_call call_id)
          call_node_id
    )
    |> List.fold_left (
      fun a ({ P.prop_name = n; P.prop_term = t; P.prop_kind ; P.prop_expr } as p) ->

        (* Lift name of property *)
        let prop_name =
          lift_prop_name ~internal
            (NI.get_name call_node_id |> I.of_hstring) call_pos call_instance n
        in

        (* Lift state variable of property

          Property is a local variable, thus it has been
          instantiated and is in the map *)
        let prop_term = lift_term state_var_map_up t in

        (* Property is instantiated *)
        let prop_source =
          let called_scope =
            I.to_scope (NI.get_internal_name call_node_id |> I.of_hstring)
          in
          P.Instantiated ((called_scope, call_pos), p)
        in

        (* Property status is unknown *)
        let prop_status = P.PropUnknown in

        (* Create and append property *)
        let prop =
          { P.prop_name ;
            P.prop_source ;
            P.prop_term ;
            P.prop_status ;
            P.prop_kind ; 
            P.prop_expr }
        in
        (add_call_context_to_prop call_context prop) :: a

    ) node_props
  in

  (* Instantiate assumptions from contracts in this node. *)
  let node_assume_props =
    match contract with
    | None -> []
    | Some contract -> (
      subrequirements_of_contract
        call_pos
        call_instance
        (I.to_scope (NI.get_internal_name call_node_id |> I.of_hstring))
        call_node_id
        state_var_map_up
        contract
      |> List.map (add_call_context_to_prop call_context)
    )
  in

  let func_termination_props =
    match caller_comp_type, comp_type with
    | N.Function { rec_info = Some (caller_id, caller_rf) },
      N.Function { rec_info = Some (callee_id, callee_rf) } when caller_id = callee_id -> (
      termination_checks
        call_pos call_instance state_var_map_up call_rec_decrease_expr
        caller_rf callee_rf
      |> List.map (add_call_context_to_prop call_context)
    )
    | _ -> []
  in

  let node_props = node_assume_props @ func_termination_props @ node_props in

  (* Guard the constraints of a recursive call with its termination checks.

     At the recursion cutoff the callee is sliced to its contract abstraction,
     so calling it *assumes* its guarantees: that is the inductive hypothesis
     of the recursion, and it is only justified if the recursion is well
     founded. Asserting it unconditionally lets a non-decreasing function or
     lemma assume its own guarantees at the very same argument. With an
     unsatisfiable guarantee the whole transition system becomes inconsistent
     and every property is vacuously valid -- including the termination checks
     meant to detect the problem, which are then of no help either.

     Guarding leaves the caller's own variables untouched, so the termination
     checks themselves (stated over the actual arguments) are unaffected and
     stay falsifiable. *)
  let guard_rec_call offset term =
    match func_termination_props with
    | [] -> term
    | props ->
      let guard =
        props
        |> List.map (fun { P.prop_term } -> prop_term)
        |> Term.mk_and
        (* The checks are stated at [TransSys.prop_base]. *)
        |> Term.bump_state Numeral.(offset - TransSys.prop_base)
      in
      Term.mk_implies [guard; term]
  in

  let node_assumes =
    if node_assume_props = [] then None
    else (
      match contract with
      | None -> assert false
      | Some {C.sofar_assump} -> (
        match sofar_assump with
        | None -> None
        | Some sofar_assump ->
          let assume_terms =
            List.map (fun { P.prop_term } -> prop_term) node_assume_props
          in
          let sofar_term =
            Var.mk_state_var_instance sofar_assump TransSys.prop_base
            |> Term.mk_var
            |> lift_term state_var_map_up
          in
          Some (assume_terms, sofar_term)
      )
    )
  in

  (* Candidate invariant: the assumptions of the call have held so far.

     The guarantees of a node abstracted by its contract are asserted under
     its 'sofar' flag, the history of its assumptions. Proving an assumption
     obligation of the callee therefore needs the guarantees, which need the
     flag, which needs the obligation at every earlier step. k-induction sees
     the flag as a free variable at the start of its window and cannot close
     that loop, whereas the one-state invariant generator discovers that the
     flag is invariant and does. Stating the flag as a candidate property,
     proven before it is used, makes the history visible to k-induction, in
     the same way the when-block ties make the hold semantics of a clocked
     call visible to it.

     The candidate is a property of the callee lifted into this node, so it
     joins the other lifted properties here and goes through the same
     instantiation and guarding as they do. A call may expand into several
     instances (an array-indexed call, for instance), each with its own
     'sofar' flag, and property statuses are matched by name: the name
     carries the lifted flag so that the candidates of the instances stay
     distinct. *)
  let node_props =
    if node_assume_props = [] then node_props
    else
      match contract with
      | None -> node_props
      | Some { C.sofar_assump = None } -> node_props
      | Some { C.sofar_assump = Some sofar_assump } ->
        let lifted_sofar = lift_state_var state_var_map_up sofar_assump in
        let sofar_term =
          Var.mk_state_var_instance lifted_sofar TransSys.prop_base
          |> Term.mk_var
        in
        let row, col = row_col_of_pos call_pos in
        let prop =
          { P.prop_name =
              Format.asprintf
                "Assumptions of call at l%dc%d have held so far (%a)"
                row col StateVar.pp_print_state_var lifted_sofar;
            P.prop_source =
              P.Candidate {
                source =
                  Some (P.Generated (Some call_pos, [lifted_sofar], P.Body)) ;
                report = false } ;
            P.prop_term = sofar_term;
            P.prop_status = P.PropUnknown;
            P.prop_kind = P.Invariant;
            P.prop_expr = None;
          }
        in
        add_call_context_to_prop call_context prop :: node_props
  in

  (* Return actual parameters of initial state constraint at bound in
     the correct order *)
  let init_params_of_bound term_of_state_var =
    List.map 
      term_of_state_var
      ((D.values call_inputs) @ 
       call_oracles @ 
       (D.values call_outputs) @
       call_locals)
  in

  let non_constant_inputs =
    (* Filter out inputs that are constants FOR THE CALLEE. *)
    D.fold2
      (fun formal_idx formal_sv actual_sv acc ->
        if StateVar.is_const formal_sv then acc
        else D.add formal_idx actual_sv acc
      )
      inputs
      call_inputs
      D.empty
    |> D.values
  in

  let call_locals =
    (* Filter out instance vars that are arguments of a constant parameter in a subnode call *)
    List.filter (fun sv -> StateVar.is_const sv |> not) call_locals
  in

  (* Return actual parameters of transition relation at bound in the
     correct order *)
  let trans_params_of_bound term_of_state_var pre_term_of_state_var =
    init_params_of_bound term_of_state_var @ (
      ( non_constant_inputs @ D.values call_outputs @ call_locals )
      |> List.map pre_term_of_state_var
    )
  in

  (* Term for initial state constraint at initial state *)
  let init_call_term =
    init_params_of_bound
      (E.base_term_of_state_var TransSys.init_base)

    |> Term.mk_uf init_uf_symbol
    |> guard_rec_call TransSys.init_base

  in

  (* Term for initial state constraint at current state *)
  let init_call_term_trans =
    init_params_of_bound
      (E.cur_term_of_state_var TransSys.trans_base)

    |> Term.mk_uf init_uf_symbol
    |> guard_rec_call TransSys.trans_base

  in

  (* Term for transition relation at current state *)
  let trans_call_term =
    trans_params_of_bound
      (E.cur_term_of_state_var TransSys.trans_base)
      (E.pre_term_of_state_var TransSys.trans_base)
    |> Term.mk_uf trans_uf_symbol
    |> guard_rec_call TransSys.trans_base
  in

  (* apply subsitutions on bounds also *)
  LustreIndex.iter (fun _ ->
      register_call_bound globals state_var_map_up) call_inputs;
  LustreIndex.iter (fun _ ->
      register_call_bound globals state_var_map_up) call_outputs;
  List.iter (register_call_bound globals state_var_map_up) call_oracles;
  List.iter (register_call_bound globals state_var_map_up) call_locals;
  
  (* Return information to build constraint for node call with or
     without activation condition *)
  state_var_map_up, 
  state_var_map_down, 
  node_locals, 
  node_props, 
  node_hist_svars,
  node_crt_svars,
  node_assumes,
  call_locals,
  init_call_term, 
  init_call_term_trans,
  trans_call_term
  

let add_call_context call_context init_term trans_term =
  match call_context with
  | None -> init_term, trans_term
  | Some sv -> (
    let v_i = Var.mk_state_var_instance sv TransSys.init_base in
    let v_t = Var.mk_state_var_instance sv TransSys.trans_base in
    Term.mk_implies [Term.mk_var v_i; init_term],
    Term.mk_implies [Term.mk_var v_t; trans_term]
  )

(* Add constraints from node calls to initial state constraint and
   transition relation *)
let rec constraints_of_node_calls 
  mk_fresh_state_var
  globals
  comp_type
  relevant_call
  num_unrollings_map
  trans_sys_defs
  node_locals
  node_init_flags
  node_props 
  node_hist_svars
  node_crt_svars
  subsystems
  init_terms
  trans_terms
= function

  (* Definitions for all node calls created, return *)
  | [] -> (
    subsystems, 
    node_locals, 
    node_init_flags, 
    node_props, 
    node_hist_svars,
    node_crt_svars,
    init_terms, 
    trans_terms
  )

  (* Node call without an activation condition or restart *)
  | { N.call_id; N.call_pos; N.call_context; N.call_node_id; N.call_cond = [] }
    as node_call :: tl ->

    (* Get generated transition system of callee *)
    let { trans_sys } as node_def =
      let num_unrollings =
        match NI.Map.find_opt call_node_id num_unrollings_map with
        | Some nu -> nu
        | None -> assert false
      in
      try NodeInstanceMap.find (call_node_id, num_unrollings) trans_sys_defs
      (* Fail if transition system for node not found *)
      with Not_found -> assert false
    in

    let 
      state_var_map_up,
      state_var_map_down,
      node_locals,
      node_props,
      node_hist_svars,
      node_crt_svars,
      node_assumes,
      _,
      init_term,
      _,
      trans_term
    =
      (* Create node call *)
      call_terms_of_node_call
        mk_fresh_state_var
        globals
        comp_type
        relevant_call
        node_call
        node_locals
        node_props
        node_hist_svars
        node_crt_svars
        node_def
    in

    (* Add node instance to list of subsystems *)
    let subsystems =
      add_subsystem
        trans_sys
        call_id
        call_pos
        state_var_map_up
        state_var_map_down
        (* No guarding necessary when instantiating term, because
           this node instance does not have an activation
           condition *)
        (fun _ t -> t)
        (fun ~two_state:_ _ t -> t)
        (* The call is executed when the branch of the when block it is in
           is, always otherwise *)
        (fun i ->
           match call_context with
           | Some sv -> Term.mk_var (Var.mk_state_var_instance sv i)
           | None -> Term.t_true)
        node_assumes
        subsystems
    in

    let init_term, trans_term =
      add_call_context call_context init_term trans_term
    in

    (* Continue with next node calls *)
    constraints_of_node_calls 
      mk_fresh_state_var
      globals
      comp_type
      relevant_call
      num_unrollings_map
      trans_sys_defs
      node_locals
      node_init_flags
      node_props
      node_hist_svars
      node_crt_svars
      subsystems
      (init_term :: init_terms)
      (trans_term :: trans_terms)
      tl

  (* Node call with restart condition *)
  | { N.call_id; N.call_pos; N.call_context; N.call_node_id;
      N.call_cond = [N.CRestart restart] } as node_call :: tl ->

    assert (call_context = None);

    (* Get generated transition system of callee *)
    let { trans_sys } as node_def =
      let num_unrollings =
        match NI.Map.find_opt call_node_id num_unrollings_map with
        | Some nu -> nu
        | None -> assert false
      in
      try NodeInstanceMap.find (call_node_id, num_unrollings) trans_sys_defs
      (* Fail if transition system for node not found *)
      with Not_found -> assert false
    in

    (* Only the properties lifted from this call are guarded with its
       restart condition below, so the accumulator of properties lifted
       from previous calls is not handed to [call_terms_of_node_call]
       but appended afterwards. *)
    let state_var_map_up, state_var_map_down, node_locals, call_props, node_hist_svars,
        node_crt_svars, node_assumes, _, init_term, _, trans_term =
      (* Create node call *)
      call_terms_of_node_call
        mk_fresh_state_var globals comp_type relevant_call node_call node_locals
        [] node_hist_svars node_crt_svars node_def
    in

    (* Guard lifted property with restart conditions of node *)
    let restart_prop = E.cur_term_of_state_var TransSys.prop_base restart in
    
    let node_props = 
      List.map
        (fun ({ P.prop_term } as p) ->
           let is_one_state =
             match Term.var_offsets_of_term prop_term with
             | Some lo, Some up -> Numeral.(equal lo up)
             | _ -> true
           in
           if is_one_state then p else
             { p with
               P.prop_term =
                 Term.mk_implies [Term.negate restart_prop; prop_term] })
        call_props
      @ node_props
    in

    
    (* Add node instance to list of subsystems and guard with not restart *)
    let subsystems =
      add_subsystem trans_sys call_id call_pos state_var_map_up state_var_map_down
        (fun i t ->  
           Term.mk_implies
             [Var.mk_state_var_instance restart i |> Term.mk_var
              |> Term.mk_not;
              t])
        (* A term over one state also holds when the node is restarted *)
        (fun ~two_state i t ->
           if two_state then
             Term.mk_implies
               [Var.mk_state_var_instance restart i |> Term.mk_var
                |> Term.mk_not;
                t]
           else t)
        (* The call is executed at every step, restarted or not *)
        (fun _ -> Term.t_true)
        node_assumes
        subsystems
    in

    let restart_trans = E.cur_term_of_state_var TransSys.trans_base restart in
    (* Reset state of node to initial state when restart condition is true *)
    let trans_term =
      Term.mk_ite restart_trans
        (Term.bump_state
           Numeral.(TransSys.trans_base - E.cur_offset) init_term)
        trans_term
    in
    
    (* Continue with next node calls *)
    constraints_of_node_calls 
      mk_fresh_state_var
      globals
      comp_type
      relevant_call
      num_unrollings_map
      trans_sys_defs
      node_locals
      node_init_flags
      node_props
      node_hist_svars
      node_crt_svars
      subsystems
      (init_term :: init_terms)
      (trans_term :: trans_terms)
      tl


  (* Node call with activation condition *)
  | { N.call_id;
      N.call_pos;
      N.call_context;
      N.call_node_id; 
      N.call_cond = N.CActivate clock :: other_conds;
      N.call_inputs;
      N.call_outputs; 
      N.call_defaults } as node_call :: tl -> 

    assert (call_context = None);

    (* Get generated transition system of callee *)
    let { node = { N.inputs; }; trans_sys; init_flags } as node_def =

      let num_unrollings =
        match NI.Map.find_opt call_node_id num_unrollings_map with
        | Some nu -> nu
        | None -> assert false
      in

      try 

      NodeInstanceMap.find (call_node_id, num_unrollings) trans_sys_defs

      (* Fail if transition system for node not found *)
      with Not_found -> assert false

    in


    (* Create shadow variable for each non-constant input *)
    let 
      
      (* Add shadow state variable to local variables, return term
         at previous instant, equation with corresponding inputs,
         and equation with previous state value *)
      (shadow_inputs,
       node_locals,
       propagate_inputs_init, 
       propagate_inputs_trans, 
       interpolate_inputs) =

      D.fold2
        (fun
          formal_idx 
          formal_sv 
          actual_sv
          (shadow_inputs, 
           node_locals,
           propagate_inputs_init, 
           propagate_inputs_trans, 
           interpolate_inputs) ->

          (* A constant input needs no shadow variable: the actual
             parameter is passed as is *)
          if StateVar.is_const formal_sv then

            (D.add formal_idx actual_sv shadow_inputs,
             node_locals,
             propagate_inputs_init, 
             propagate_inputs_trans, 
             interpolate_inputs )

          else

            (* Create fresh shadow variable for input. The instances a call
               in an array equation expands into share its position, so the
               name tells them apart by the identifier of the call. *)
            let shadow_sv =
              let name =
                let row, col = row_col_of_pos call_pos in
                Format.asprintf "shw_%a_l%dc%d_%a_%d"
                  (I.pp_print_ident true) (NI.get_internal_name call_node_id |> I.of_hstring)
                  row col
                  StateVar.pp_print_state_var formal_sv
                  call_id
              in
              mk_fresh_state_var
                ?is_const:None
                ?for_inv_gen:(Some false)
                ?inst_for_sv:(Some formal_sv)
                name
                (StateVar.type_of_state_var formal_sv) 
            in

            (* Shadow variable takes value of input *)
            let p_i = 
              Term.mk_eq
                [E.base_term_of_state_var TransSys.init_base actual_sv; 
                 E.base_term_of_state_var TransSys.init_base shadow_sv]
            in

            (* Shadow variable takes value of input *)
            let p_t = 
              Term.mk_eq
                [E.cur_term_of_state_var TransSys.trans_base actual_sv; 
                 E.cur_term_of_state_var TransSys.trans_base shadow_sv]
            in

            (* Shadow variable takes its previous value *)
            let i = 
              Term.mk_eq
                [E.cur_term_of_state_var TransSys.trans_base shadow_sv; 
                 E.pre_term_of_state_var TransSys.trans_base shadow_sv]
            in

            (* Add shadow variable and equations to accumulator *)
            (D.add formal_idx shadow_sv shadow_inputs,
             shadow_sv :: node_locals,
             p_i :: propagate_inputs_init, 
             p_t :: propagate_inputs_trans, 
             i :: interpolate_inputs))

        inputs
        call_inputs

        (D.empty, node_locals, [], [], [])

    in

    let 

      state_var_map_up, 
      state_var_map_down, 
      node_locals, 
      call_props,
      node_hist_svars,
      node_crt_svars,
      node_assumes,
      call_locals,
      init_term, 
      init_term_trans, 
      trans_term =

      (* Only the properties lifted from this call are guarded with its
         activation condition below, so the accumulator of properties
         lifted from previous calls is not handed to
         [call_terms_of_node_call] but appended afterwards. *)
      call_terms_of_node_call
        mk_fresh_state_var
        globals
        comp_type
        relevant_call
        (* Modify node call to use shadow inputs *)
        { node_call with N.call_inputs = shadow_inputs }
        node_locals
        []
        node_hist_svars
        node_crt_svars
        node_def
    in

    
    let clock_init = 
      E.base_term_of_state_var TransSys.init_base clock 
    in

    let clock_trans = 
      E.cur_term_of_state_var TransSys.trans_base clock 
    in

    let clock_prop = 
      E.cur_term_of_state_var TransSys.prop_base clock 
    in

    let clock_trans_pre = 
      E.pre_term_of_state_var TransSys.trans_base clock 
    in

    let has_ticked =
      let name =
        let row, col = row_col_of_pos call_pos in
        Format.asprintf "tck_%a_l%dc%d_%a_%d"
          (I.pp_print_ident true) (NI.get_internal_name call_node_id |> I.of_hstring)
          row col 
          StateVar.pp_print_state_var clock
          call_id
      in
      mk_fresh_state_var
        ?is_const:None
        ?for_inv_gen:(Some false)
        ?inst_for_sv:(Some clock)
        name
        Type.t_bool
    in

    let node_locals = 
      has_ticked :: node_locals
    in

    let has_ticked_init = 
      E.base_term_of_state_var TransSys.init_base has_ticked
    in

    let has_ticked_trans = 
      E.cur_term_of_state_var TransSys.trans_base has_ticked
    in

    let has_ticked_trans_pre = 
      E.pre_term_of_state_var TransSys.trans_base has_ticked
    in

    let init_flags = 
      List.map (fun sv -> SVM.find sv state_var_map_up) init_flags
    in

    let init_flags_init =
      List.map
        (E.base_term_of_state_var TransSys.init_base) 
        init_flags
    in

    (* Add restart conditions if any *)
    let trans_term = match other_conds with
      | [] -> trans_term
      | [N.CRestart restart] ->
        let restart_trans =
          E.cur_term_of_state_var TransSys.trans_base restart in
        (* Reset state of node to initial state when restart condition is
           true *)
        Term.mk_ite restart_trans
          (Term.bump_state
             Numeral.(TransSys.trans_base - E.cur_offset) init_term)
          trans_term
      | _ -> assert false
    in

    
    let init_term = 

      Term.mk_and 

        ([
          
          (* [has_ticked] is false in the first instant, because
             it becomes true only after the first clock tick. *)
          Term.negate has_ticked_init;
          
          (* Propagate input values to shadow variables on clock
             tick *)
          Term.mk_implies 
            [clock_init;
             Term.mk_and propagate_inputs_init];
          
          (* Initial state constraint on clock tick *)
          Term.mk_implies [clock_init; init_term]
            
        ] @

          (match call_defaults with
            
            (* No defaults for outputs *)
            | None -> 

              (* Init flags are false if clock is not ticking *)
              [Term.mk_implies 
                 [Term.mk_not clock_init;
                  Term.mk_and init_flags_init]]

            (* Defaults for outputs *)
            | Some d -> 

              (* Init flags are true and defaults for outputs if no
                 clock tick *)
              [Term.mk_implies 
                 [Term.mk_not clock_init;
                  Term.mk_and
                    (D.fold2
                       (fun _ sv { E.expr_init } accum ->
                          Term.mk_eq 
                            [E.base_term_of_state_var TransSys.init_base sv;
                             E.base_term_of_expr TransSys.init_base expr_init] :: 
                          accum)
                       call_outputs
                       d
                       init_flags_init)]]))
          
    in

    let trans_term =
      Term.mk_and
        [

          (* has_ticked flag becomes true in the instant after
             the first clock tick and stays true *)
          Term.mk_eq 
            [has_ticked_trans;
             Term.mk_or
               [has_ticked_trans_pre; 
                clock_trans_pre]];

          (* Propagate input values to shadow variables on clock
             tick *)
          Term.mk_implies 
            [clock_trans;
             Term.mk_and propagate_inputs_trans];

          (* Interpolate input values in shadow variable between
             clock ticks *)
          Term.mk_implies 
            [Term.mk_not clock_trans; 
             Term.mk_and interpolate_inputs];

          (* Transition relation with true activation condition
               on the first clock tick *)
          Term.mk_implies
            [Term.mk_and 
               [clock_trans; Term.negate has_ticked_trans];
             init_term_trans];

          (* Transition relation with true activation condition
             on following clock ticks *)
          Term.mk_implies
            [Term.mk_and
               [clock_trans; has_ticked_trans];
             trans_term];

          (* Transition relation with false activation
             condition *)
          Term.mk_implies 
            [Term.mk_not clock_trans;
             Term.mk_and 
               (List.fold_left
                  (fun accum state_var ->
                     Term.mk_eq 
                       [E.cur_term_of_state_var
                          TransSys.trans_base 
                          state_var; 
                        E.pre_term_of_state_var
                          TransSys.trans_base
                          state_var] :: 
                     accum)
                  []
                  call_locals
                |> D.fold
                  (fun _ state_var accum -> 
                     Term.mk_eq 
                       [E.cur_term_of_state_var
                          TransSys.trans_base 
                          state_var; 
                        E.pre_term_of_state_var
                          TransSys.trans_base
                          state_var] :: 
                     accum)
                  call_outputs) ]

        ]

    in

    (* Guard lifted property with activation and restart conditions of node *)
    let guard_prop one_state =
      match other_conds with
      | _ when one_state -> clock_prop
      | [] -> clock_prop
      | [N.CRestart restart] ->
        let restart_prop = E.cur_term_of_state_var TransSys.prop_base restart in
        Term.mk_and [clock_prop; Term.negate restart_prop]
      | _ -> assert false
    in
    
    let node_props =
      List.map
        (fun ({ P.prop_term } as p) ->
           let is_one_state =
             match Term.var_offsets_of_term prop_term with
             | Some lo, Some up -> Numeral.(equal lo up)
             | _ -> true
           in
           { p with
             P.prop_term =
               Term.mk_implies [guard_prop is_one_state; prop_term] })
        call_props
      @ node_props
    in

    (* Candidate invariants from when-block ties: once the activation clock
       has ticked, the when-block variable (which holds its previous value
       whenever the clock is off) and the corresponding call output (which is
       frozen whenever the clock is off) agree; and before the first tick, the
       when-block variable still has its initial value. Both hold by
       construction of the when-block encoding, but stating them as candidate
       properties (proven before they are used) makes the hold semantics
       visible to k-induction, which otherwise cannot relate the frozen state
       of the called node instance to the properties of the calling node. *)
    let node_props =
      match node_call.N.call_ties with
      | [] -> node_props
      | ties ->
        let has_ticked_prop =
          E.cur_term_of_state_var TransSys.prop_base has_ticked
        in
        let ticked = Term.mk_or [clock_prop; has_ticked_prop] in
        let row, col = row_col_of_pos call_pos in
        let mk_candidate guard tie_sv name =
          let tie_prop = E.cur_term_of_state_var TransSys.prop_base tie_sv in
          { P.prop_name = name;
            P.prop_source =
              P.Candidate {
                source = Some (P.Generated (Some call_pos, [tie_sv], P.Body)) ;
                report = false } ;
            P.prop_term = Term.mk_implies [guard; tie_prop];
            P.prop_status = P.PropUnknown;
            P.prop_kind = P.Invariant;
            P.prop_expr = None;
          }
        in
        List.fold_left (fun acc (tie_sv, init_tie_sv, x) ->
          let acc =
            mk_candidate ticked tie_sv
              (Format.asprintf
                "Held value of '%s' consistent with clocked call at l%dc%d"
                (HString.string_of_hstring x) row col)
            :: acc
          in
          match init_tie_sv with
          | None -> acc
          | Some init_tie_sv ->
            mk_candidate (Term.negate ticked) init_tie_sv
              (Format.asprintf
                "Held value of '%s' initial before clocked call at l%dc%d"
                (HString.string_of_hstring x) row col)
            :: acc
        ) node_props ties
    in

    let guard_clock =
      match other_conds with
      | [] ->
        (fun i t ->
           Term.mk_implies
             [Var.mk_state_var_instance clock i |> Term.mk_var;
              t])
      | [N.CRestart restart] ->
        (fun i t ->
           Term.mk_implies
             [Term.mk_and [Var.mk_state_var_instance clock i |> Term.mk_var;
                           Var.mk_state_var_instance restart i |> Term.mk_var
                           |> Term.mk_not];
              t])
      | _ -> assert false
    in
    
    (* Add node instance as subsystem *)
    let subsystems =
      add_subsystem
        trans_sys
        call_id
        call_pos
        state_var_map_up
        state_var_map_down
        guard_clock
        (fun ~two_state i t ->
           let has_ticked = Var.mk_state_var_instance has_ticked i |> Term.mk_var in
           if two_state then
             guard_clock i (Term.mk_implies [has_ticked; t])
           else
             let clock = Var.mk_state_var_instance clock i |> Term.mk_var in
             Term.mk_implies [Term.mk_or [clock; has_ticked]; t])
        (* The call is executed when its clock is true *)
        (fun i -> Var.mk_state_var_instance clock i |> Term.mk_var)
        node_assumes
        subsystems
    in

    constraints_of_node_calls
      mk_fresh_state_var
      globals
      comp_type
      relevant_call
      num_unrollings_map
      trans_sys_defs
      node_locals
      (init_flags @ node_init_flags)
      node_props
      node_hist_svars
      node_crt_svars
      subsystems
      (init_term :: init_terms)
      (trans_term :: trans_terms)
      tl


  | _ -> assert false

let constraints_of_ctr ctr_svars trans_terms =
  let rec loop acc = function
  | [] | [_] -> acc
  | sv1 :: sv2 :: tl ->
    let v1 =
      Var.mk_state_var_instance sv1 TransSys.trans_base |> Term.mk_var
    in
    let v2 =
      Var.mk_state_var_instance sv2 TransSys.trans_base |> Term.mk_var
    in
    let eq = Term.mk_eq [v1; v2] in
    loop (eq :: acc) (sv2 :: tl)
  in
  let eqs = loop [] ctr_svars in
  match eqs with
  | [] -> trans_terms
  | _ -> Term.mk_and eqs :: trans_terms

let constraints_of_history_congruence
  mk_fresh_state_var
  history_svars
  init_terms
  trans_terms
=
  let pairs =
    let mk_eq sv1 sv2 =
      let v1 = Var.mk_state_var_instance sv1 TransSys.init_base in
      let v2 = Var.mk_state_var_instance sv2 TransSys.init_base in
      Term.mk_eq [Term.mk_var v1; Term.mk_var v2]
    in
    let rec mk_pairs acc = function
    | [] -> acc
    | (sv1, h_sv1) :: tl ->
      let acc =
        List.fold_left
          (fun acc (sv2, h_sv2) ->
            let cond =
              if StateVar.equal_state_vars sv1 sv2 then None
              else
                let name =
                  Format.sprintf "eq_vars_%d_%d" (StateVar.uid sv1) (StateVar.uid sv2)
                in 
                Some (name, mk_eq sv1 sv2)
            in
            (cond, mk_eq h_sv1 h_sv2) :: acc
          )
          acc
          tl
      in
      mk_pairs acc tl
    in
    TM.fold
      (fun _ m acc ->
        let l =
          SVM.bindings m
          |> List.map (fun (sv, l) -> (sv, List.hd l))
        in
        SVM.fold (fun _ l' acc ->
          match l' with
          | []  -> assert false
          | [_] -> acc
          | _ -> (
            let eqs =
              l' |> List.map (fun h_sv ->
                Var.mk_state_var_instance h_sv TransSys.init_base
                |> Term.mk_var
              )
              |> Term.mk_eq
            in
            (None, eqs) :: acc
          )
        )
        m
        (mk_pairs acc l)
      )
      history_svars
      []
  in

  (* Split [pairs] in two lists to handle separately the cases where
     variables are syntactically equal from the rest of cases
  *)
  let all_inputs_equal, rest =
    pairs
    |> List.fold_left (fun (l1, l2) (cond, o) ->
        match cond with
        | None -> (o :: l1, l2)
        | Some (name, i) -> (l1, (name, (i, o)) :: l2)
      )
      ([], [])
  in

  let add_constraints_for_vars_equal init_terms trans_terms =
    let init_terms =
      all_inputs_equal
      |> List.fold_left (fun init_terms o_base ->
        o_base :: init_terms
      )
      init_terms
    in

    let trans_terms =
      all_inputs_equal
      |> List.fold_left (fun trans_terms o_base ->
        let offset =
          Numeral.(TransSys.trans_base - TransSys.init_base)
        in
        let o_trans = Term.bump_state offset o_base in
        o_trans :: trans_terms
      )
      trans_terms
    in
    init_terms, trans_terms
  in

  let add_constraints_for_rest init_terms trans_terms =
    let local_and_terms =
      rest |> List.map (fun (name, terms) ->
        let fresh_svar =
          mk_fresh_state_var
            ?is_const:(Some false)
            ?for_inv_gen:(Some true)
            ?inst_for_sv:None
            name
            Type.t_bool
        in
        (fresh_svar, terms)
      )
    in

    let locals = List.map fst local_and_terms in

    let init_terms =
      local_and_terms
      |> List.fold_left (fun init_terms (l, (i_base,o_base)) ->
        let vi =
          Var.mk_state_var_instance l TransSys.init_base |> Term.mk_var
        in
        Term.mk_eq [vi; i_base]
        :: Term.mk_implies [vi; o_base]
        :: init_terms
      )
      init_terms
    in

    let trans_terms =
      local_and_terms
      |> List.fold_left (fun trans_terms (l, (i_base,o_base)) ->
        let vt =
          Var.mk_state_var_instance l TransSys.trans_base |> Term.mk_var
        in
        let vp = Term.bump_state (Numeral.of_int (-1)) vt in
        let offset = Numeral.(TransSys.trans_base - TransSys.init_base) in
        let i_trans = Term.bump_state offset i_base in
        let o_trans = Term.bump_state offset o_base in
        Term.mk_eq [vt; Term.mk_and [i_trans; vp]]
        :: Term.mk_implies [vt; o_trans]
        :: trans_terms
      )
      trans_terms
    in
    locals, init_terms, trans_terms
  in

  let init_terms, trans_terms =
    match all_inputs_equal with
    | [] -> init_terms, trans_terms
    | _  -> add_constraints_for_vars_equal init_terms trans_terms
  in

  match rest with
  | [] -> [], init_terms, trans_terms
  | _  -> add_constraints_for_rest init_terms trans_terms


(* Add constraints from assertions to initial state constraint and
   transition relation *)
let rec constraints_of_asserts init_terms trans_terms = function

  (* All assertions consumed, return term for initial state
     constraint and transition relation *)
  | [] -> (init_terms, trans_terms)
          
  (* Assertion with term for initial state and term for transitions *)
  | (_,sv) :: tl ->

    let expr = E.mk_var sv in
    let init_terms = (expr |> E.base_term_of_t TransSys.init_base) :: init_terms in
    let trans_terms = (expr |> E.cur_term_of_t TransSys.trans_base) :: trans_terms in

    (* Continue with next assertions *)
    constraints_of_asserts init_terms trans_terms tl


module MBounds = Map.Make (struct
    type t = E.expr E.bound_or_fixed list
    let compare_bounds b1 b2 = match b1, b2 with
      | E.Unbound None, E.Unbound None -> 0
      | E.Fixed e1, E.Fixed e2
      | E.Bound e1, E.Bound e2
      | E.Unbound (Some e1), E.Unbound (Some e2) -> E.compare_expr e1 e2
      | E.Fixed _, _ -> -1
      | _, E.Fixed _ -> 1
      | E.Unbound _, _ -> 1
      | _, E.Unbound _ -> -1
    let compare l1 l2 =
      let n1, n2 = List.length l1, List.length l2 in
      let c = n2 - n1 in
      if c <> 0 then c else
        let rec cmp = function
          | b1 :: r1, b2 :: r2 ->
            let c = compare_bounds b1 b2 in
            if c <> 0 then c else cmp (r1, r2)
          | [], [] -> 0
          | _ -> assert false
        in
        cmp (l1, l2)
  end)


(* The state variables that occur at the previous instant of the
   transition relation in [term], added to [svs]. [None] stands for all
   state variables, when the term does not let them be told apart *)
let add_pre_state_vars svs term =
  Option.bind svs (fun svs ->
    try
      Term.state_vars_at_offset_of_term
        Numeral.(TransSys.trans_base |> pred) term
      |> SVS.union svs |> Option.some
    with Invalid_argument _ -> None)

(* Add constraints from equations to initial state constraint and
   transition relation

   [stateful_vars] is the set of stateful state variables, and [pre_svs]
   the state variables that occur at the previous instant in [terms]
   (see [add_pre_state_vars]): kept along with [terms], rather than
   computed from them again for each equation, which made the
   translation of a node take a time quadratic in its number of
   equations *)
let rec constraints_of_equations_wo_arrays transfer_defs node
    eq_bounds init stateful_vars (terms, pre_svs) (lets, lets_dependencies) definition_set = function
  (* Constraints for all equations generated *)
  | [] -> terms, lets, eq_bounds, definition_set

  (* Stateful variable must have an equational constraint *)
  (* If we are doing experimental slicing the let binding optimization is
     skipped and this is not relevant *)
  | ((state_var, []), { E.expr_init; E.expr_step }) :: tl 
    when
      (Flags.slice_nodes () != `Experimental) &&
      (SVS.mem state_var stateful_vars) ->

    (* Equation for stateful variable *)
    let def = 
      Term.mk_eq 
        (if init then 
            (* Equation for initial constraint on variable *)
            [E.base_term_of_state_var TransSys.init_base state_var; 
            E.base_term_of_expr TransSys.init_base expr_init] 
          else
            (* Equation for transition relation on variable *)
            [E.cur_term_of_state_var TransSys.trans_base state_var; 
            E.cur_term_of_expr TransSys.trans_base expr_step])
      (* Convert select operators to uninterpreted functions *)
      |> Term.convert_select
    in

    (* Add terms of equation *)
    constraints_of_equations_wo_arrays transfer_defs node
      eq_bounds init stateful_vars
      (def :: terms, add_pre_state_vars pre_svs def)
      (lets, lets_dependencies) (Term.TermSet.add def definition_set) tl

  (* Can define state variable with a let binding *)
  (* Let binding optimization is not performed when experimental slicing is
     performed *)
  | ((state_var, []), ({ E.expr_init; E.expr_step } as expr)) :: tl
    when ( Flags.slice_nodes () != `Experimental )
    ->

    if transfer_defs then (
    (* TODO: Factor out and optimize this code *)
    (*if not (E.is_var expr) then ( *)
      (* We update the let dependencies *)
      let add_dependency sv acc =
        let old =
          try SVM.find sv acc
          with Not_found -> SVS.empty
        in
        SVM.add sv (SVS.add state_var old) acc
      in
      let svs_in_expr { E.expr_init; E.expr_step } =
        let aux t = Term.state_vars_of_term t in
        let bt expr = E.base_term_of_expr Numeral.zero expr in
        SVS.union (aux (bt expr_init)) (aux (bt expr_step))
      in
      let lets_dependencies =
        SVS.fold add_dependency (svs_in_expr expr) lets_dependencies
      in

      (* We must transfer the defs of this state variable
      to all the state variables that depend on it or one of its dependencies *)
      let dependencies =
        try SVM.find state_var lets_dependencies
        with Not_found -> SVS.empty
      in
      let dependencies = SVS.add state_var dependencies in
      let defs = N.get_state_var_defs state_var |> fun (x, y) -> x @ y in
      let add_defs_to_sv sv =
        (* These state var defs are dependencies, so ?is_dep is 'true' here *)
        List.iter (fun def -> N.add_state_var_def ~is_dep:true sv def) defs
      in
      let depends_on_this_sv expr =
        SVS.inter dependencies (svs_in_expr expr)
        |> SVS.is_empty |> not
      in
      let transfer_defs_to_eq_if_needed ((sv,_),eq) =
        if not (StateVar.equal_state_vars sv state_var) && depends_on_this_sv eq
        then add_defs_to_sv sv
      in
      List.iter transfer_defs_to_eq_if_needed node.N.equations
    ) ;

    (* Let binding for stateless variable *)
    let let_binds =
      (if init then
            (* Binding for the variable at the base instant only *)
            [(E.base_var_of_state_var TransSys.init_base state_var,
              E.base_term_of_expr TransSys.init_base expr_init)]
          else
            (* Binding for the variable at the current instant *)
            (E.cur_var_of_state_var TransSys.trans_base state_var,
            E.cur_term_of_expr TransSys.trans_base expr_step) ::
            (if
              (* Does the state variable occur at the previous
                instant? *)
              match pre_svs with
              | Some svs -> SVS.mem state_var svs
              | None -> true

            then
              ((* Definition must not contain a [pre] operator, otherwise we'd
                  have a double [pre]. The state variable is not stateless in
                  this case, and we should not be here. *)
                assert (not (E.has_pre_var E.base_offset expr));
                (* Binding for the variable at the previous instant *)
                [(E.pre_var_of_state_var TransSys.trans_base state_var,
                  E.pre_term_of_expr TransSys.trans_base expr_step)])
            else (* No binding for the variable at the previous instant
                    necessary *)
              [])
            )
    in

    (* Start with singleton lists of let-bound terms *)
    constraints_of_equations_wo_arrays transfer_defs node
      eq_bounds init stateful_vars (terms, pre_svs) (let_binds :: lets, lets_dependencies) definition_set tl

  (* Array state variable *)
  | (((_, bounds), _) as eq) :: tl -> 

    let other_eqs = try MBounds.find bounds eq_bounds with Not_found -> [] in

    (* map equation to its bounds for future treatment and continue *)
    let eq_bounds = MBounds.add bounds (eq :: other_eqs) eq_bounds in

    constraints_of_equations_wo_arrays transfer_defs node
      eq_bounds init stateful_vars (terms, pre_svs) (lets, lets_dependencies) definition_set tl


(* create quantified (or no) constraints for recursive arrays definitions *)
let constraints_of_arrays init terms eq_bounds =
  let numeral_to_int_opt e =
    match E.numeral_of_expr e |> Numeral.to_int with
    | n -> Some n
    | exception Failure _ -> None
  in
    (* Return the i-th index variable *)
  let index_var_of_int_and_ty i kt = 
    E.var_of_expr (E.mk_array_index_var i kt) in

    (* Add quantifier or let binding for indexes of variable *)
  let add_bounds term bounds =
    let term, quant_v, _ =
      List.fold_left (fun (term, quant_v, i) bound -> 
          let v = match bound with 
          | E.Unbound None -> index_var_of_int_and_ty i Type.t_int
          | E.Bound e 
          | E.Fixed e 
          | E.Unbound (Some e) -> 
            index_var_of_int_and_ty i (E.type_of_expr e) in
          match bound with 
          | E.Fixed e ->
            Term.mk_let [v, E.unsafe_term_of_expr e] term, quant_v, pred i

          (* A static bound too large for a native integer, which constant
             folding can produce from small literals, is not inlined *)
          | E.Bound e when Flags.Arrays.inline () && E.is_numeral e
                           && Option.is_some (numeral_to_int_opt e) ->
            (* inline if static bound and option given *)
            let b = Option.get (numeral_to_int_opt e) in
            let cj = ref [] in
            for x = (b - 1) downto 0 do
              cj := Term.mk_let [v, Term.mk_num_of_int x] term :: !cj
            done;
            Term.mk_and !cj, quant_v, pred i

          | E.Bound e ->
            let term =
              if Flags.Arrays.recdef () then term
              else
                let te = E.unsafe_term_of_expr e
                         |> fun t -> if init then t
                            else Term.bump_state Numeral.one t in
                Term.(
                  mk_implies [
                    mk_leq [mk_num Numeral.zero; mk_var v; 
                            mk_minus [te; mk_num Numeral.one]];
                    term])
            in
            term, v :: quant_v, pred i

          | E.Unbound None ->
            (* let v' = Term.free_var_of_term (E.unsafe_term_of_expr v) in *)
            term, v :: quant_v, pred i

          | E.Unbound (Some e) -> (
            match Type.node_of_type (E.type_of_expr e) with
            | Enum (l, u) ->
              let l' = Numeral.to_int l in
              let u' = Numeral.to_int u in
              let cj = ref [] in
              for x = u' downto l' do
                cj := Term.mk_let [v, Term.mk_num_of_int x] term :: !cj
              done;
              Term.mk_and !cj, quant_v, pred i
            | _ -> term, v :: quant_v, pred i
          )
                             
        ) (term, [], List.length bounds - 1) bounds
    in


    match quant_v with
    | [] -> term
    | _ -> Term.mk_forall ~fundef:(Flags.Arrays.recdef ()) quant_v term
     
    in
  MBounds.fold (fun bounds eqs (terms, definition_set) ->
      let cstrs_eqs =
        List.map (function
            | (state_var, bounds), { E.expr_init; E.expr_step } ->
              (* Array state variable term *)
              let sv_term =
                if init then E.base_term_of_state_var TransSys.init_base state_var
                else E.cur_term_of_state_var TransSys.trans_base state_var
              in
              (* Select array *)
              let select_term, _ =
                List.fold_left
                  (fun (st, i) bound ->
                     let kt = match bound with 
                     | E.Bound b 
                     | E.Unbound (Some b) 
                     | E.Fixed b -> E.type_of_expr b 
                     | E.Unbound None -> Type.t_int 
                     in
                     let v = (index_var_of_int_and_ty i kt) in 
                     Term.mk_select st (Term.mk_var v),
                     succ i)
                  (sv_term, 0)
                  (List.rev bounds)
              in
              (*Format.printf "select_term: %a\n"
                Term.pp_print_term select_term;*)
              (* Assign value to array position *)
                  (Term.mk_eq
                    [select_term;
                      if init then
                        (* Expression at base instant *)
                        E.base_term_of_expr TransSys.init_base expr_init
                      else
                        (* Expression at current instant *)
                        E.cur_term_of_expr TransSys.trans_base expr_step]
                    (* Convert select operators to uninterpreted functions *)
                  ) |> Term.convert_select 
              ) eqs
      in

      let definition_set = Term.TermSet.(of_list cstrs_eqs |> union definition_set) in

      (* group constraints under same quantifier when not using recursive
         encoding *)
      let cstrs =
        if Flags.Arrays.recdef () then cstrs_eqs
        else [Term.mk_and cstrs_eqs] in

      (* Wrap equations in let binding and/or quantifiers for indexes and add
         definitions to terms *)
      (List.fold_left (fun terms cstr ->
            add_bounds cstr bounds :: terms
        ) terms cstrs, definition_set)

    ) eq_bounds terms 

(* The term [t] in the scope of the nested lets [lets], the outermost
   first, built as one simultaneous let per level of dependency: 1 for a
   binding whose term mentions no variable of [lets], otherwise 1 + the
   highest level of those it mentions; the lowest level is outermost.

   A node binds each of its stateless variables in a let of its own, and
   the lets of a model generated from Simulink, a lookup table for
   instance, number in the thousands. Built one at a time, each let
   traverses and rebuilds the lets inside it, and every subterm along the
   chain keeps the indexes of the bound variables it contains: the time
   and the memory grow with the square of the length of the chain. A few
   lets of independent bindings, built with one traversal of each term,
   take neither.

   Each variable of [lets] is bound once, and the term of a binding only
   mentions variables of the lets around it, the equations being ordered
   by dependency, so moving a binding to another let changes what no
   variable refers to. Should a term mention a variable of its own let or
   of one inside it, or a variable be bound twice, the lets are built as
   they are, nested, and a debug message says so for the node [node_id].

   [vars_of] gives the variables of the term of a binding. *)
let mk_let_levels node_id vars_of lets t =
  let exception Not_leveled in
  (* The level of each variable of [lets], 0 until its let is reached *)
  let levels = Var.VarHashtbl.create 97 in
  List.iter (List.iter (fun (v, _) -> Var.VarHashtbl.replace levels v 0)) lets;
  try
    let leveled =
      List.concat_map (fun binds ->
        let leveled =
          List.map (fun (v, d) ->
            let level =
              Var.VarSet.fold (fun w l ->
                match Var.VarHashtbl.find_opt levels w with
                | Some 0 -> raise Not_leveled
                | Some l' -> max l (l' + 1)
                | None -> l)
                (vars_of d) 1
            in
            level, (v, d))
            binds
        in
        List.iter (fun (level, (v, _)) ->
          if Var.VarHashtbl.find levels v <> 0 then raise Not_leveled;
          Var.VarHashtbl.replace levels v level)
          leveled;
        leveled)
        lets
    in
    let depth = List.fold_left (fun d (l, _) -> max d l) 0 leveled in
    let at_level = Array.make depth [] in
    List.iter (fun (l, b) -> at_level.(l - 1) <- b :: at_level.(l - 1)) leveled;
    Term.mk_let_chain (Array.to_list at_level |> List.map List.rev) t
  with Not_leveled ->
    Log.log L_debug
      "Lets of node %a not leveled: building %d nested lets"
      NI.pp_print_node_id_user_name node_id (List.length lets);
    Term.mk_let_chain lets t

(* The one-state part of a list of constraints, let-bound like them *)
let one_state_term_of_conjuncts f terms bind_lets =
  f terms |> Term.mk_and |> bind_lets

(* [one_state] selects, among the constraints, those that only concern
   the current state; if given, the conjunction of its result is returned
   as well, wrapped in the same let bindings as the constraints. *)
let constraints_of_equations ?one_state node init stateful_vars terms equations definition_set =

  (* make constraints for equations which do not redefine arrays first *)
  let terms, lets, eq_bounds, definition_set =
    let transfer_defs =
      Flags.IVC.compute_ivc () || List.mem `MCS (Flags.enabled ())
    in
    (* Only the transition relation binds variables at the previous
       instant *)
    let pre_svs =
      if init then None
      else List.fold_left add_pre_state_vars (Some SVS.empty) terms
    in
    constraints_of_equations_wo_arrays transfer_defs node
      MBounds.empty init (SVS.of_list stateful_vars) (terms, pre_svs)
      ([], SVM.empty) definition_set equations
    in

  (* then make constraints for recursive arrays so as to merge quantifiers as
     much as possible *)
  let terms, definition_set = constraints_of_arrays init (terms, definition_set) eq_bounds in

  (* The variables of the term of a binding, computed once for the
     bindings of [bind_lets_used] and both calls to [mk_let_levels] *)
  let vars_of =
    let vars = Term.TermHashtbl.create 97 in
    fun d ->
      match Term.TermHashtbl.find_opt vars d with
      | Some s -> s
      | None ->
        let s = Term.vars_of_term d in
        Term.TermHashtbl.add vars d s;
        s
  in

  let bind_lets t =
    mk_let_levels node.N.node_id vars_of lets t |> Term.convert_select
  in

  (* As [bind_lets], but leaving out the bindings the term does not use.

     The constraints are wrapped in the bindings of every stateless
     variable of the node, and a binding the term does not mention is
     harmless there: it binds a variable that does not occur. It is not
     harmless in a one-state term. The transition relation binds such a
     variable at the previous instant as well as the current one, and that
     binding carries the previous state into a term that is otherwise
     about one state; nothing reads it, so it does not change what the
     term says, but it is still part of the term, and asserting the term
     at a bound then mentions variables one instant before it. *)
  let bind_lets_used t0 =
    let _, used =
      List.fold_left
        (fun (needed, used) binds ->
          match
            List.filter (fun (v, _) -> Var.VarSet.mem v needed) binds
          with
          | [] -> needed, used
          | binds ->
            let needed =
              List.fold_left
                (fun acc (_, d) -> Var.VarSet.union acc (vars_of d))
                needed binds
            in
            needed, binds :: used)
        (Term.vars_of_term t0, [])
        (List.rev lets)
    in
    mk_let_levels node.N.node_id vars_of used t0 |> Term.convert_select
  in

  let one_state_term =
    match one_state with
    | None -> None
    | Some f -> Some (one_state_term_of_conjuncts f terms bind_lets_used)
  in

  if lets = [] then terms, definition_set, one_state_term
  else
    (* Apply let bindings *)
    [bind_lets (Term.mk_and terms)], definition_set, one_state_term


(* Functional congruence template for the UF symbols of a function with
   container-typed (array-compiled) inputs.

   Functional determinism of an (imported or abstracted) function normally
   follows from congruence of its UF symbols. Under the default array
   encoding, a container is an uninterpreted array constrained only at its
   canonical positions (in-range enum dimensions, keys present in a map), so
   two containers holding the same elements are in general distinct terms and
   congruence never fires. The template states congruence modulo structural
   equality of the containers over one pair of free variables per argument:

     (\/_scalar-args a_i <> b_i)
     \/ (\/_container-args inRange(w(a,b)) /\ select(a,w) <> select(b,w))
     \/ /\_outputs f_out(as) = f_out(bs)

   where each [w] is a fresh difference witness function (an explicit Skolem
   function: witnesses shared between instances over the same argument pair
   are sound precisely because they are functions of the pair). Substituting
   the argument tuples of two applications for the a/b variables yields a
   ground, quantifier-free congruence instance; the engines assert these for
   the application pairs of their unrolling
   (see [TransSys.fn_congruence_instances]). A quantified version of the
   template was measured to be intractable: satisfiable queries (e.g.
   counterexamples to induction) require the solver to build a model of a
   quantified formula over uninterpreted array sorts, which neither
   skolemization nor instantiation patterns can help.

   Mirroring structural equality of containers, index dimensions of enum or
   bounded integer type are compared only within their range (with a fixed
   array bound taken from the bounds table when the index type is
   unbounded), and the value arrays of a map are compared only at keys
   present in the map (guarded by its domain array). *)
let function_congruence_group globals inputs uf_symbols
    constrained_outputs =
  let state_var_bounds = globals.G.state_var_bounds in
  let bindings = D.bindings inputs in
  if constrained_outputs = [] ||
     not (
       List.exists
         (fun (_, sv) -> StateVar.type_of_state_var sv |> Type.is_array)
         bindings
     )
  then None
  else (
    (* One pair of free variables per argument *)
    let arg_vars =
      List.map (fun (idx, sv) ->
        let ty = StateVar.type_of_state_var sv in
        idx, sv, ty, Var.mk_fresh_var ty, Var.mk_fresh_var ty
      ) bindings
    in
    (* [Term.convert_select] cannot rewrite a select whose array is a free
       variable, so apply the select function of the argument's array type
       directly (it performs all projections in a single application) *)
    let mk_sel sv v iterms =
      if Flags.Arrays.smt () then
        List.fold_left Term.mk_select (Term.mk_var v) iterms
      else
        Term.mk_uf (StateVar.encode_select sv) (Term.mk_var v :: iterms)
    in
    let args_a = List.map (fun (_, _, _, a, _) -> Term.mk_var a) arg_vars in
    (* A bound of a dimension may refer to constant inputs of the function
       (e.g. the size [n] of an argument of type [int^n]), which are not in
       the scope of its callers. Express it in terms of the free variables
       of the first argument tuple: if the two applications differ in such an
       input, the instance already holds by its scalar disjunct. A bound can
       also refer to global free constants; any other state variable makes it
       unusable. *)
    let global_consts =
      vars_of_free_constants globals
      |> List.map Var.state_var_of_state_var_instance
      |> SVS.of_list
    in
    let input_vars =
      List.fold_left (fun acc (_, sv, _, a, _) -> SVM.add sv a acc)
        SVM.empty arg_vars
    in
    let instantiate_bound t =
      if Term.var_offsets_of_term t <> (None, None) then None
      else
        let usable = ref true in
        let t =
          Term.map_vars (fun v ->
            if Var.is_const_state_var v then
              let sv = Var.state_var_of_state_var_instance v in
              match SVM.find_opt sv input_vars with
              | Some a -> a
              | None ->
                if not (SVS.mem sv global_consts) then usable := false ;
                v
            else v
          ) t
        in
        if !usable then Some t else None
    in
    let args_b = List.map (fun (_, _, _, _, b) -> Term.mk_var b) arg_vars in
    (* The domain prefixes of a leaf index: for every MapValue-tagged entry,
       the index up to that position with the MapDomain tag instead (cf.
       [LustreNodeGen.compile_equality]) *)
    let domain_prefixes_of_leaf idx =
      let rec scan prefix_rev = function
        | [] -> []
        | D.TupleIndex (_, Some D.MapValue) :: rest ->
          let dpfx =
            List.rev_append prefix_rev [D.TupleIndex (0, Some D.MapDomain)]
          in
          dpfx :: scan (D.TupleIndex (1, Some D.MapValue) :: prefix_rev) rest
        | hd :: rest -> scan (hd :: prefix_rev) rest
      in
      scan [] idx
    in
    (* The domain array of a map value leaf: the container argument whose
       index extends the domain prefix with (only) its own key dimensions *)
    let find_domain_container dpfx =
      let n = List.length dpfx in
      List.find_opt (fun (idx, sv, _, _, _) ->
        Type.is_array (StateVar.type_of_state_var sv) &&
        List.length idx > n &&
        (let pfx, rest = Lib.list_split n idx in
         D.equal_index pfx dpfx &&
         List.for_all (function D.SetMapIndex _ -> true | _ -> false) rest)
      ) arg_vars
    in
    (* Difference witness for each container argument: "the two sides are
       pointwise equal at all canonical positions" is used negatively, so its
       universal index quantifier is an existential of the instances.
       Skolemize it explicitly with a fresh witness function per dimension,
       applied to the two sides. *)
    let witness_ufs = ref [] in
    let container_diffs =
      arg_vars |> List.filter_map (fun (idx, sv, ty, a, b) ->
        if not (Type.is_array ty) then None
        else begin
          let idx_tys = Type.all_index_types_of_array ty in
          let iterms =
            idx_tys |> List.map (fun ity ->
              let wuf = UfSymbol.mk_fresh_uf_symbol [ty; ty] ity in
              witness_ufs := wuf :: !witness_ufs ;
              Term.mk_uf wuf [Term.mk_var a; Term.mk_var b]
            )
          in
          let sel v = mk_sel sv v iterms in
          (* Bounds of the dimensions from the bounds table (a fixed-size
             array's index type is a plain integer; its size is only recorded
             there). Only an instant-independent bound can be used in a
             global constraint. *)
          let dim_bounds =
            match StateVar.StateVarHashtbl.find state_var_bounds sv with
            | bounds when List.length bounds = List.length idx_tys ->
              bounds |> List.map (function
                | E.Bound e | E.Fixed e ->
                  instantiate_bound (E.unsafe_term_of_expr e)
                | E.Unbound _ -> None)
            | _ | exception Not_found ->
              List.map (fun _ -> None) idx_tys
          in
          (* The guard of a dimension must cover at least every canonical
             position: a too-narrow guard would equate containers that
             actually differ and could make the system inconsistent. An
             array dimension is recognized by its entry in the bounds table
             and guarded by [0, n) (its index type uses the exclusive-upper
             convention); a set/map dimension has no bound entry and is
             guarded by its type: the inclusive range of an enum (e.g. the
             discriminant of an ADT element type) or of a subrange. *)
          let range_guards =
            List.map2 (fun (it, bnd) ity ->
              match bnd with
              | Some n ->
                Term.mk_and [
                  Term.mk_leq [Term.mk_num Numeral.zero; it];
                  Term.mk_lt [it; n]
                ]
              | None -> (
                match Type.node_of_type ity with
                | Type.IntRange (Some l, Some u) | Type.Enum (l, u) ->
                  Term.mk_leq [Term.mk_num l; it; Term.mk_num u]
                | Type.IntRange (Some l, None) ->
                  Term.mk_leq [Term.mk_num l; it]
                | Type.IntRange (None, Some u) ->
                  Term.mk_leq [it; Term.mk_num u]
                | _ -> Term.t_true
              )
            ) (List.combine iterms dim_bounds) idx_tys
            |> List.filter (fun t -> not (Term.equal t Term.t_true))
          in
          (* Compare map values only at keys present in the map *)
          let domain_guards =
            domain_prefixes_of_leaf idx |> List.filter_map (fun dpfx ->
              match find_domain_container dpfx with
              | Some (_, dsv, dty, da, _) ->
                let arity =
                  List.length (Type.all_index_types_of_array dty)
                in
                let dom_iterms, _ = Lib.list_split arity iterms in
                Some (mk_sel dsv da dom_iterms)
              | None -> None
            )
          in
          (* The two sides differ at an in-range (and, for a map value,
             present) witness position *)
          let neq = Term.mk_not (Term.mk_eq [sel a; sel b]) in
          Some (Term.mk_and (range_guards @ domain_guards @ [neq]))
        end
      )
    in
    let scalar_diffs =
      arg_vars |> List.filter_map (fun (_, _, ty, a, b) ->
        if Type.is_array ty then None
        else Some (Term.mk_not (Term.mk_eq [Term.mk_var a; Term.mk_var b]))
      )
    in
    let outputs_eq =
      constrained_outputs |> List.map (fun output ->
        let uf = SVM.find output uf_symbols in
        Term.mk_eq [Term.mk_uf uf args_a; Term.mk_uf uf args_b]
      ) |> Term.mk_and
    in
    let template =
      Term.mk_or (scalar_diffs @ container_diffs @ [outputs_eq])
    in
    Some (
      { TransSys.fcg_template = template;
        TransSys.fcg_a_vars = List.map (fun (_, _, _, a, _) -> a) arg_vars;
        TransSys.fcg_b_vars = List.map (fun (_, _, _, _, b) -> b) arg_vars;
        TransSys.fcg_apps = [List.map snd bindings] },
      List.rev !witness_ufs
    )
  )

(* The definitions of the recursive functions the supervisor evaluates the
   calls past the unrollings of a counterexample with (see
   [LustreFunDefs.compute_all]), set by [trans_sys_of_nodes] for the
   systems it builds *)
let check_fun_defs = ref LustreFunDefs.empty

(* The evaluation of the calls to recursive functions at constant arguments,
   in a compositional and modular analysis. A function whose own analysis
   proved its termination checks, and those of the recursive functions it
   calls, is total: a call at constant arguments has the one value its
   definition unfolds to, which it is evaluated to (see [FunEval]). The
   value is given to the solver as a fact on the functional symbols of the
   function, to which every instance of the function ties its outputs,
   whether the contract abstracts the function or not: the caller is then
   spared the refinements that unroll the function as deep as the call
   needs. A call that cannot be evaluated in time is left as it was. *)

type evaluator = {
  evaluate : UfSymbol.t -> Term.t list -> Term.t option ;
  delete : unit -> unit ;
}

type mk_evaluator =
  logic:TermLib.logic -> timeout_ms:int ->
  (declare_sort:(Type.t -> unit) ->
   declare_fun:(UfSymbol.t -> unit) ->
   define_rec:(LustreFunDefs.def list -> unit) ->
   assert_term:(Term.t -> unit) -> unit) ->
  evaluator

(* Evaluating takes a solver, which this module cannot start: the solver
   modules depend on it *)
let mk_evaluator : mk_evaluator option Atomic.t = Atomic.make None

let set_mk_evaluator mk = Atomic.set mk_evaluator (Some mk)

(* A call by functional symbol and arguments *)
module CallTbl = Hashtbl.Make (struct
  type t = UfSymbol.t * Term.t list
  let equal (f, a) (g, b) =
    UfSymbol.equal_uf_symbols f g && List.equal Term.equal a b
  let hash (f, a) =
    Hashtbl.hash (UfSymbol.hash_uf_symbol f, List.map Term.hash a)
end)

type evaluation = {
  (* The nodes of the system before slicing *)
  eval_nodes : N.t list;
  (* The recursive functions proved terminating, with every recursive
     function they may call: those whose calls are evaluated *)
  candidates : NI.Set.t;
  (* The evaluator of each candidate a call at constant arguments was found
     to, with the definitions of the functions its own depends on, or
     [None] if they cannot be defined. The definitions are only built for
     the functions a call needs: inlining the functions a definition calls
     can make it large (see [LustreFunDefs]). *)
  mutable evaluators : evaluator option NI.Map.t;
  mk_evaluator : NI.t -> evaluator option;
  (* The values of the calls evaluated so far, by functional symbol and
     arguments, or [None] for a call without a unique value *)
  values : Term.t option CallTbl.t;
  (* The facts that the values of calls learned by earlier analyses of the
     top system give, for the functions among [candidates] (see
     [Analysis.info.learned]) *)
  learned : Term.t list;
}

(* The time given to the solver to evaluate a call, in milliseconds *)
let evaluation_timeout = 1000

(* The scope of the system of a node, without the tag of an unrolling *)
let base_scope_of_node_id node_id =
  [I.string_of_ident false (NI.get_internal_name node_id |> I.of_hstring)]

(* The evaluator of the calls to [node_id], made on the first call that
   needs it *)
let evaluator_of evaluation node_id =
  match NI.Map.find_opt node_id evaluation.evaluators with
  | Some evaluator -> evaluator
  | None ->
    let evaluator = evaluation.mk_evaluator node_id in
    evaluation.evaluators <-
      NI.Map.add node_id evaluator evaluation.evaluators ;
    evaluator

let delete_evaluation { evaluators } =
  NI.Map.iter (fun _ -> Option.iter (fun { delete } -> delete ())) evaluators

(* An evaluator of [node_id] with its definition, and those of the functions
   it may call, if they can be defined *)
let evaluator_of_definitions globals mk_evaluator nodes node_id =
  let eval_defs =
    LustreFunDefs.compute_evaluable
      ~adt_junk_ufs:globals.G.adt_junk_ufs (NI.Set.singleton node_id) nodes
  in
  if not (LustreFunDefs.is_defined eval_defs node_id) then None
  else
    let blocks = LustreFunDefs.blocks_of_node eval_defs node_id in
    let ufs = LustreFunDefs.ufs_of_node eval_defs node_id in
    let constraints =
      constraints_of_free_constants globals globals.G.adt_global_constraints
      |> List.map Term.convert_select
    in
    (* Without the theory of arrays, the definitions and the constraints
       apply the select symbols of the arrays, which the definitions do not
       declare (see [TransSys.declare_selects]). They are taken now, after
       the constraints made those they apply: the symbols are private to the
       domain that made them. Only those applied are declared below. *)
    let selects =
      if Flags.Arrays.smt () then [] else StateVar.get_select_ufs ()
    in
    (* The constraints of the system on the free constants, but those that
       apply symbols the solver is not given *)
    let constraints =
      let given =
        List.concat_map (List.map (fun (uf, _, _) -> uf)) blocks
        @ selects @ ufs
      in
      constraints
      |> List.filter (fun c ->
        Term.uf_symbols_of_term c
        |> UfSymbol.UfSymbolSet.for_all (fun uf ->
          List.exists (UfSymbol.equal_uf_symbols uf) given))
      |> List.map (fun c ->
        c, SVS.filter StateVar.is_const (Term.state_vars_of_term c))
    in
    (* The free constants the definitions read, and those the constraints
       on them relate them to, with these constraints. The others cannot
       change a value, and would only weigh on a solver that starts again
       after each evaluation it gives up on. *)
    let read, constraints =
      let rec close read taken = function
        | [] -> read, List.rev taken
        | constraints ->
          match
            List.partition
              (fun (_, svs) -> not (SVS.disjoint svs read)) constraints
          with
          | [], _ -> read, List.rev taken
          | relating, others ->
            close
              (List.fold_left (fun acc (_, svs) -> SVS.union acc svs)
                 read relating)
              (List.rev_append (List.map fst relating) taken)
              others
      in
      let read =
        List.fold_left
          (List.fold_left (fun acc (_, _, body) ->
             SVS.union acc (Term.state_vars_of_term body)))
          SVS.empty blocks
      in
      close read [] constraints
    in
    let global_consts =
      vars_of_free_constants globals
      |> List.filter (fun v ->
        SVS.mem (Var.state_var_of_state_var_instance v) read)
    in
    (* The selects applied, whose array arguments are of the sort FArray *)
    let selects =
      let applied =
        List.fold_left
          (fun acc c ->
             UfSymbol.UfSymbolSet.union acc (Term.uf_symbols_of_term c))
          UfSymbol.UfSymbolSet.empty
          (constraints
           @ List.concat_map (List.map (fun (_, _, body) -> body)) blocks)
      in
      List.filter (fun uf -> UfSymbol.UfSymbolSet.mem uf applied) selects
    in
    (* The sorts of the constants and of the arguments of the selects
       count: without the theory of arrays, an array is of the sort FArray,
       which the solver declares only under a logic with arrays *)
    let logic =
      let of_var v = TermLib.logic_of_sort (Var.type_of_var v) in
      let of_def (uf, formals, body) =
        TermLib.sup_logics
          (TermLib.logic_of_term [] body
           :: TermLib.logic_of_sort (UfSymbol.res_type_of_uf_symbol uf)
           :: List.map of_var formals)
      in
      `Inferred
        TermLib.FeatureSet.(
          TermLib.sup_logics
            (List.map of_var global_consts
             @ List.concat_map
               (fun uf ->
                  List.map TermLib.logic_of_sort
                    (UfSymbol.arg_type_of_uf_symbol uf))
               selects
             @ List.map (TermLib.logic_of_term []) constraints
             @ List.concat_map (List.map of_def) blocks)
          |> add TermLib.UF |> add TermLib.Q |> add TermLib.RF)
    in
    (* The sorts, then the symbols the definitions apply, then the
       definitions, which are in dependency order, and the constraints.
       The constants are free but for these, as in the system: a value that
       depends on them is not unique, and the call is then not evaluated. *)
    let define ~declare_sort ~declare_fun ~define_rec ~assert_term =
      TransSys.declare_sorts declare_sort globals.G.recursive_datatypes ;
      List.iter declare_fun selects ;
      Var.declare_constant_vars declare_fun global_consts ;
      List.iter declare_fun ufs ;
      List.iter define_rec blocks ;
      List.iter assert_term constraints
    in
    Some (mk_evaluator ~logic ~timeout_ms:evaluation_timeout define)

(* The evaluation of the calls of the analysis to the recursive functions
   proved terminating, if any, and to the functions that are not recursive,
   whose evaluation does not depend on the termination of another function.
   The termination of a function is only known once its own analysis has
   run, so a call is only evaluated in a modular analysis, whether
   compositional or not; with no recursive function proved terminating,
   no evaluator is made, the calls to the functions that are not recursive
   being evaluated through their bodies (see [facts_of_calls]). *)
let evaluation_of_param globals options analysis_param nodes =
  let { A.terminating ; A.learned } = A.info_of_param analysis_param in
  match Atomic.get mk_evaluator with
  | None -> None
  | Some _ when
      not options.add_functional_constraints
      || not (Flags.modular ()) -> None
  | Some mk_evaluator ->
    let rec_info_of node_id =
      match N.node_of_node_id node_id nodes with
      | { N.comp_type = N.Function { N.rec_info } } -> rec_info
      | _ -> None
      | exception Not_found -> None
    in
    (* A recursive function is proved terminating when its own analysis
       proved the termination checks of each of its recursive calls. They
       are looked up by call, so that a call whose checks the analysis did
       not have is not taken as terminating. A call on an ADT measure has
       none, its decrease being established statically. *)
    let proved_terminating ({ N.node_id ; N.calls } as node) =
      match rec_info_of node_id with
      | None -> not (N.is_recursive node)
      | Some (scc_id, caller_rf) ->
        match
          Scope.Map.find_opt (base_scope_of_node_id node_id) terminating
        with
        | None -> false
        | Some positions ->
          List.for_all
            (fun { N.call_node_id ; N.call_pos } ->
               match rec_info_of call_node_id with
               | Some (scc_id', callee_rf)
                 when scc_id' = scc_id && caller_rf <> [] && callee_rf <> [] ->
                 List.exists (Lib.equal_pos call_pos) positions
               | _ -> true)
            calls
    in
    (* A function is evaluated when every recursive function its body may
       call, itself included, is proved terminating. The nodes that may
       call one that is not, or one that is not known, are found by
       following the calls backwards from those, each node once. *)
    let is_known node_id =
      List.exists (fun { N.node_id = id } -> NI.equal id node_id) nodes
    in
    let callers =
      List.fold_left
        (fun acc { N.node_id ; N.calls } ->
           List.fold_left
             (fun acc { N.call_node_id } ->
                let callers =
                  Option.value ~default:[] (NI.Map.find_opt call_node_id acc)
                in
                NI.Map.add call_node_id (node_id :: callers) acc)
             acc calls)
        NI.Map.empty nodes
    in
    let rec not_terminating acc = function
      | [] -> acc
      | node_id :: tl when NI.Set.mem node_id acc -> not_terminating acc tl
      | node_id :: tl ->
        let callers =
          Option.value ~default:[] (NI.Map.find_opt node_id callers)
        in
        not_terminating (NI.Set.add node_id acc) (callers @ tl)
    in
    let not_terminating =
      List.filter_map
        (fun ({ N.node_id ; N.calls } as node) ->
           if proved_terminating node
           && List.for_all (fun { N.call_node_id } -> is_known call_node_id) calls
           then None
           else Some node_id)
        nodes
      |> not_terminating NI.Set.empty
    in
    let candidates =
      List.fold_left
        (fun acc ({ N.node_id } as node) ->
           if N.is_recursive node && not (NI.Set.mem node_id not_terminating)
           then NI.Set.add node_id acc else acc)
        NI.Set.empty nodes
    in
    (* The values learned for the outputs of the candidates: their value
       is the value of the function, which is proved terminating, as for
       an evaluated call *)
    let candidate_ufs =
      NI.Set.fold
        (fun node_id acc ->
           match N.node_of_node_id node_id nodes with
           | { N.comp_type = N.Function { N.uf_symbols } } ->
             SVM.fold (fun _ uf acc -> uf :: acc) uf_symbols acc
           | _ -> acc
           | exception Not_found -> acc)
        candidates []
    in
    let learned =
      List.filter_map
        (fun (uf, args, value) ->
           if List.exists (UfSymbol.equal_uf_symbols uf) candidate_ufs
           then Some (Term.mk_eq [ Term.mk_uf uf args ; value ])
           else None)
        learned
    in
    Some {
      eval_nodes = nodes ;
      candidates ;
      evaluators = NI.Map.empty ;
      mk_evaluator = evaluator_of_definitions globals mk_evaluator nodes ;
      values = CallTbl.create 16 ;
      learned ;
    }

(* The facts on the functional symbols of the functions evaluated that the
   calls of a node at constant arguments give: the value of each output of
   the call. An argument is constant when the variable it is bound to is
   defined by an equation whose initial and step values are the same
   ground term, once the variables it depends on that are constant are
   replaced by their values; this includes the outputs of an unconditional
   call evaluated in turn, as the inner call of [F(F(3))].

   A call to a function that is not recursive is evaluated as well, by the
   same propagation through the equations of its body, before slicing, with
   its inputs bound to the arguments: its outputs are constant then, as the
   inner call of [F(G(3))], when the calls of its body are. Its facts are
   only given for the outputs that the instances of the function in the
   system [nodes] leave undefined, when its contract abstracts it: only
   those are tied to its functional symbols (see [trans_sys_of_node']), and
   the outputs of a concrete instance are defined by its body already. *)
let facts_of_calls
    ({ eval_nodes ; candidates ; values } as evaluation)
    nodes equations calls =
  (* The functional symbols of the outputs of the callee, if its calls are
     evaluated *)
  let evaluated_outputs { N.call_node_id } =
    if not (NI.Set.mem call_node_id candidates) then None
    else
      match N.node_of_node_id call_node_id eval_nodes with
      | { N.outputs ; N.comp_type = N.Function { N.uf_symbols } } ->
        Some (D.values outputs |> List.map (fun sv -> SVM.find sv uf_symbols))
      | _ -> None
      | exception Not_found -> None
  in
  let evaluate node_id uf args =
    match CallTbl.find_opt values (uf, args) with
    | Some value -> value
    | None ->
      let value =
        match evaluator_of evaluation node_id with
        | Some { evaluate } -> evaluate uf args
        | None -> None
      in
      CallTbl.replace values (uf, args) value ;
      value
  in
  (* The constructors of the datatypes are the only uninterpreted symbols of a
     value, and are stored under the names their symbols are declared with *)
  let is_constructor uf =
    let ty = UfSymbol.res_type_of_uf_symbol uf in
    Type.is_datatype ty
    && Type.constructors_of_datatype ty |> List.exists (fun (ctor, _) ->
      String.equal ctor (UfSymbol.name_of_uf_symbol uf))
  in
  (* A term without variables or uninterpreted symbols, such as a free
     constant of the system, other than constructors *)
  let is_ground t =
    let applies_uf = ref false in
    Term.map
      (fun _ t ->
         ( match Term.node_of_term t with
           | Term.T.Leaf s | Term.T.Node (s, _)
             when Symbol.is_uf s && not (is_constructor (Symbol.uf_of_symbol s)) ->
             applies_uf := true
           | _ -> () ) ;
         t)
      t
    |> ignore ;
    Var.VarSet.is_empty (Term.vars_of_term t) && not !applies_uf
  in
  (* The functional symbols of the outputs of a function that is not
     recursive and has a body, with the values of its outputs at constant
     arguments, memoized by functional symbol and arguments as the values
     of evaluated calls are, or [None] if it has none *)
  let rec outputs_of_function node_id args =
    match N.node_of_node_id node_id eval_nodes with
    | { N.is_extern = false ; N.inputs ; N.outputs ; N.equations ; N.calls ;
        N.comp_type = N.Function { N.rec_info = None ; N.uf_symbols } } ->
      let ufs = D.values outputs |> List.map (fun sv -> SVM.find sv uf_symbols) in
      let outputs =
        if List.for_all (fun uf -> CallTbl.mem values (uf, args)) ufs then
          List.map (fun uf -> CallTbl.find values (uf, args)) ufs
        else
          let inputs =
            List.fold_left2
              (fun acc sv value -> SVM.add sv (Some value) acc)
              SVM.empty (D.values inputs) args
          in
          let value_of_svar, _ = valuation inputs equations calls in
          let outputs = D.values outputs |> List.map value_of_svar in
          List.iter2 (fun uf value -> CallTbl.replace values (uf, args) value)
            ufs outputs ;
          outputs
      in
      Some (List.combine ufs outputs)
    | _ -> None
    | exception Not_found -> None
  (* The value of each output of a call at constant arguments, by the
     functional symbol of the output, if its callee is evaluated *)
  and outputs_of_call ({ N.call_node_id } as call) args =
    match evaluated_outputs call with
    | Some ufs ->
      Some (List.map (fun uf -> uf, lazy (evaluate call_node_id uf args)) ufs)
    | None ->
      outputs_of_function call_node_id args
      |> Option.map (List.map (fun (uf, value) -> uf, Lazy.from_val value))
  (* The constant value of each variable of the equations and calls of a
     node, or [None], with the values [constants] the inputs are bound to *)
  and valuation constants equations calls =
    let equation_of_svar =
      List.fold_left
        (fun acc ((sv, bounds), e) ->
           if bounds = [] then SVM.add sv e acc else acc)
        SVM.empty equations
    in
    let call_of_output =
      List.fold_left
        (fun acc ({ N.call_outputs } as call) ->
           D.fold (fun _ sv acc -> SVM.add sv call acc) call_outputs acc)
        SVM.empty calls
    in
    (* Memoized; a variable being visited has none, which only matters for
       a cycle through [pre] *)
    let constants = ref constants in
    let rec value_of_svar sv =
      match SVM.find_opt sv !constants with
      | Some value -> value
      | None ->
        constants := SVM.add sv None !constants ;
        let value =
          match SVM.find_opt sv equation_of_svar, SVM.find_opt sv call_of_output with
          | Some e, _ ->
            (* The value of an expression at offset zero, with the
               variables of the same instant replaced by their values *)
            let value_of_expr term_of expr =
              let term = term_of Numeral.zero expr in
              let subst =
                Var.VarSet.fold
                  (fun v acc ->
                     match acc with
                     | None -> None
                     | Some subst ->
                       if Var.is_state_var_instance v
                       && Numeral.(equal (Var.offset_of_state_var_instance v) zero)
                       then
                         match value_of_svar (Var.state_var_of_state_var_instance v) with
                         | Some value -> Some ((v, value) :: subst)
                         | None -> None
                       else None)
                  (Term.vars_of_term term) (Some [])
              in
              match subst with
              | None -> None
              | Some subst ->
                let term = Term.apply_subst subst term |> Simplify.simplify_term [] in
                if is_ground term then Some term else None
            in
            ( match
                value_of_expr E.base_term_of_expr (E.init_expr e),
                value_of_expr E.cur_term_of_expr (E.step_expr e)
              with
              | Some init, Some step when Term.equal init step -> Some init
              | _ -> None )
          | None, Some ({ N.call_cond = [] ; N.call_context = None ;
                          N.call_defaults = None ; N.call_outputs } as call) ->
            ( match values_of_call call with
              | None -> None
              | Some args ->
                match outputs_of_call call args with
                | None -> None
                | Some outputs ->
                  D.values call_outputs
                  |> List.combine outputs
                  |> List.find_map (fun ((_, value), out) ->
                    if StateVar.equal_state_vars out sv
                    then Lazy.force value
                    else None) )
          | None, _ -> None
        in
        constants := SVM.add sv value !constants ;
        value
    and values_of_call { N.call_inputs } =
      List.fold_right
        (fun sv acc ->
           match acc, value_of_svar sv with
           | Some args, Some value -> Some (value :: args)
           | _ -> None)
        (D.values call_inputs) (Some [])
    in
    value_of_svar, values_of_call
  in
  (* The outputs of the instances of a function that is not recursive that
     are left undefined in the system: those abstracted by its contract *)
  let undefined_outputs node_id =
    match N.node_of_node_id node_id nodes with
    | { N.outputs ; N.equations } ->
      D.values outputs
      |> List.filter (fun sv ->
        not (List.exists (fun ((sv', _), _) -> StateVar.equal_state_vars sv sv')
               equations))
    | exception Not_found -> []
  in
  let _, values_of_call = valuation SVM.empty equations calls in
  List.concat_map
    (fun ({ N.call_node_id } as call) ->
       match values_of_call call with
       | None -> []
       | Some args ->
         let facts outputs =
           List.filter_map
             (fun (uf, value) ->
                Lazy.force value
                |> Option.map (fun value ->
                  Term.mk_eq [ Term.mk_uf uf args ; value ]))
             outputs
         in
         match evaluated_outputs call with
         | Some _ ->
           Option.fold ~none:[] ~some:facts (outputs_of_call call args)
         | None ->
           match undefined_outputs call_node_id with
           | [] -> []
           | undefined ->
             match outputs_of_call call args with
             | None -> []
             | Some outputs ->
               (* The outputs of the callee, by position in the call *)
               let callee_outputs =
                 match N.node_of_node_id call_node_id nodes with
                 | { N.outputs } -> D.values outputs
               in
               List.combine callee_outputs outputs
               |> List.filter_map (fun (sv, output) ->
                 if List.exists (StateVar.equal_state_vars sv) undefined
                 then Some output else None)
               |> facts)
    calls

let rec trans_sys_of_node' options globals fun_defs evaluation relevant_call
  top_name
  analysis_param trans_sys_defs output_input_dep nodes definition_set = function

  (* Transition system for all nodes created *)
  | [] -> trans_sys_defs

  (* Create transition system for top node *)
  | ((node_id, num_unrollings) as node_instance) :: tl ->

    (* Transition system for node has been created and added to
       accumulator meanwhile? *)
    if NodeInstanceMap.mem node_instance trans_sys_defs then

      (* Continue with next transition systems *)
      trans_sys_of_node'
        options globals fun_defs evaluation relevant_call top_name analysis_param
        trans_sys_defs
        output_input_dep nodes definition_set tl

    (* Transition system has not been created *)
    else

      (* Node to create a transition system for *)
      let node =

        try 

          (* Find node in abstract or implementation nodes by name *)
          N.node_of_node_id node_id nodes

        with Not_found ->

          (* Node must be in the list of nodes *)
          raise
            (Invalid_argument
               (Format.asprintf 
                  "trans_sys_of_node: node %a not found"
                  NI.pp_print_node_id_user_name node_id))

      in
        
      (* The number of times the body of a recursive function is unrolled
         along a chain of recursive calls before a call is abstracted by its
         contract (or, for a defined function, left to its definition): once,
         unless a refinement set more (see [Analysis.info.unrollings]). In
         the analysis of the function itself, or of a function of its
         recursive group, when the contract abstracts the recursive calls,
         as many times as [--rec_contract_unrollings] says: the contract is
         then the induction hypothesis of the proof of the contract, and a
         guarantee may only follow from it some levels down. *)
      let unrolling_depth node_id =
        let scope =
          [I.string_of_ident false (NI.get_internal_name node_id |> I.of_hstring)]
        in
        match A.param_unrollings_of_scope analysis_param scope with
        | Some depth -> depth
        | None ->
          let scc_of n =
            match n.N.comp_type with
            | N.Function { N.rec_info = Some (scc, _) } -> Some scc
            | _ -> None
          in
          match
            N.node_of_node_id node_id nodes, N.node_of_node_id top_name nodes
          with
          | callee, top
            when scc_of callee <> None
              && scc_of callee = scc_of top
              && LustreFunDefs.contract_abstracts callee ->
            Flags.Contracts.rec_contract_unrollings ()
          | _ -> 1
          | exception Not_found -> 1
      in

      let reached_limit =
        match NI.Map.find_opt node_id num_unrollings with
        | Some n -> n >= unrolling_depth node_id
        | None -> false
      in

      (* An instance past the unrollings of its function is a cutoff. It is
         abstracted by the contract of the function, the induction
         hypothesis of the recursion, when the function has one to abstract
         it with and is opaque, or translucent in a compositional analysis
         (see [LustreFunDefs.contract_abstracts]). Otherwise its outputs
         are left unconstrained, tied to the functional symbols of the
         function only: a counterexample that reaches it may be spurious,
         and the function is then unrolled further, up to a limit (see
         [TransSys.cutoffs_reached] and [Kind2Flow]); unless the function
         is defined at the SMT level, for the calls applied to quantified
         variables, which ties the cutoff to the body of the function (see
         [LustreFunDefs]). *)
      let free_cutoff =
        reached_limit && not (LustreFunDefs.contract_abstracts node)
      in

      let { N.init_flag;
            N.inputs;
            N.oracles;
            N.outputs;
            N.locals;
            N.equations;
            N.calls;
            N.asserts;
            N.adt_constraints;
            N.props;
            N.history_svars;
            N.contract;
            N.comp_type } as node =

        if reached_limit then
          S.slice_node_to_abstraction node
        else
          node
      in

      let base_scope =
        [I.string_of_ident false (NI.get_internal_name node_id |> I.of_hstring)]
      in
      let scope, suffix =
        if N.is_recursive node && not (NI.Map.is_empty num_unrollings) then
          let node_num_id = get_node_num_id () in
          let rec_tag = get_rec_tag node_num_id in
          rec_tag :: base_scope, Format.sprintf "_%s" rec_tag
        else
          base_scope, ""
      in

      (* Whether the node is abstracted by its contract in this analysis. The
         abstraction map is keyed by the scope of the node, without the tag
         of an unrolling: an instance of a recursive function that is called
         from a recursive function carries a tag from its first unrolling on,
         and looking it up by its tagged scope would take it for concrete
         although its body was sliced away, leaving its outputs unconstrained *)
      let is_abstract = A.param_scope_is_abstract analysis_param base_scope in

      (* Whether this is the system of the top node itself. An unrolling of the
         top node, when it is a recursive function, has the same identifier
         but is an instance of it called by the top system: the contract
         assumption of the top node is asserted in the top system, while its
         recursive calls are proof obligations of their caller; and what was
         established by analyses of the top node, where its assumptions were
         asserted, only holds of an unrolling while its assumptions have
         held. *)
      let is_top_instance =
        NI.equal node_id top_name && NI.Map.is_empty num_unrollings
      in

      (* Create a fresh state variable *)
      let mk_fresh_state_var
          ?is_const
          ?for_inv_gen
          ?inst_for_sv
          name
          state_var_type =

        (* Increment counter for fresh state variables *)
        (*let index = index_of_scope scope in*)

        (* Create state variable *)
        let fsv =
          StateVar.mk_state_var
            ~is_input:false
            ?is_const:is_const
            ?for_inv_gen:for_inv_gen
            name
            (*((I.push_index I.inst_ident index) 
             |> I.string_of_ident true)*)
            (N.scope_of_node node @ I.reserved_scope)
            state_var_type
        in

          (* Register bounds *)
        let bounds = match inst_for_sv with
          | None -> []
          | Some sv ->
            try StateVar.StateVarHashtbl.find globals.G.state_var_bounds sv
            with Not_found -> []
        in
          StateVar.StateVarHashtbl.add globals.G.state_var_bounds fsv bounds;
          
          fsv
          
      in

      (* Subnodes for which we have not created a transition
         system

         Collect only the nodes to add here, thus we can eliminate
         duplicates from tl'. A node may need to appear in both tl'
         and tl. *)
      let tl', num_unrollings_map = 

        let num_unrollings' =
          if N.is_recursive node then
            let num_unrollings_node =
              match NI.Map.find_opt node_id num_unrollings with
              | Some n -> n
              | None -> 0
            in
            NI.Map.add node_id (num_unrollings_node + 1) num_unrollings
          else
            num_unrollings
        in

        List.fold_left 
          (fun (accum, nu_map) { N.call_node_id } -> 

             let called_node =
               N.node_of_node_id call_node_id nodes
             in

             let num_unrollings'' =
               if N.is_recursive node && N.is_recursive called_node then
                 num_unrollings'
               else
                 num_unrollings
             in

             let nu_map = NI.Map.add call_node_id num_unrollings'' nu_map in

             let reached_limit =
               match NI.Map.find_opt call_node_id num_unrollings'' with
               | Some n -> n >= unrolling_depth call_node_id + 1
               | None -> false
             in

             if 
               reached_limit ||

               (* Transition system for node created? *)
               NodeInstanceMap.mem (call_node_id, num_unrollings'') trans_sys_defs || 

               (* Node with current number of unrollings already pushed to
                  stack before this node? *)
               List.exists
                 (fun e -> NodeInstance.equal e (call_node_id, num_unrollings''))
                 accum

             then 

               (* Continue with stack unchanged *)
               accum, nu_map

             else

               (* Push node to top of stack *)
               (call_node_id, num_unrollings'') :: accum, nu_map)

          ([], NI.Map.empty)
          calls

      in

      (* Are there subnodes for which a transition system needs to
         be created first? *)
      match tl' with

        (* Some transitions systems of called nodes have not been
           created *)
        | _ :: _ -> 

          (* We could check here that the call graph does not have
             cycles, although that should not be allowed as long as
             we don't accept recursive calls in Lustre. *)

          (* Recurse to create transition system for called nodes,
             then return to this node *)
          trans_sys_of_node'
            options
            globals
            fun_defs
            evaluation
            relevant_call
            top_name
            analysis_param
            trans_sys_defs
            output_input_dep
            nodes
            definition_set
            (tl' @ (node_id, num_unrollings) :: tl)

        (* All transitions systems of called nodes have been
           created *)
        | [] ->

          (* Used for functions and subranges *)
          let undefined_outputs =
            let defined_svars = List.fold_left
              (fun set ((sv,_),_) -> SVS.add sv set) SVS.empty equations
            in
            let is_undefined svar = SVS.mem svar defined_svars |> not in
            List.filter is_undefined (D.values outputs)
          in

          (* Is the node a recursive function defined at the SMT level? Its
             definitions are only of use with the functional constraints
             that tie its instances to its functional symbols, and the
             uninterpreted symbols they apply are declared with those. *)
          let is_defined =
            options.add_functional_constraints
            && LustreFunDefs.is_defined fun_defs node_id
          in

          (* Is the node an instance of a recursive function that its
             contract abstracts, rather than its body? Its outputs are tied
             to the functional symbols of the function, so the supervisor
             can tell whether a counterexample relies on outputs the
             function does not have (see [RecUnrolling]). *)
          let is_abstracted_rec =
            options.add_functional_constraints
            && N.is_recursive node
            && (is_abstract || (reached_limit && not free_cutoff))
            && not is_defined
          in

          (* If node is a function, for each undefined output,
          create the term `(= (f <inputs>) output)` to add it to `init` and
          `trans`. *)
          let function_ufs, function_constraints_at_0, fn_congruence_group =
            match comp_type with
            | Function { uf_symbols; rec_info } when options.add_functional_constraints -> (
              (* For a recursive function we tie the outputs of *every*
                 instance (expanded or abstracted) to the global functional
                 UF, not just the abstracted leaves whose outputs are
                 undefined. On an expanded instance the output is also
                 constrained by the body equation, so this forces the UF to
                 satisfy the function's defining equation at that argument
                 (one unrolling). Without it the recurrence is only known for
                 the inlined interior and is lost at the uninterpreted leaf,
                 so calls to the function at arguments separated by the
                 induction's shift never relate (see Even_Odd lemma). *)
              let constrained_outputs =
                if rec_info <> None then D.values outputs
                else undefined_outputs
              in
              (* The functional symbols take every input, but slicing may
                 remove the inputs of the top node that its contract does
                 not depend on. This only happens for an imported function
                 at the top, when the deadlocking trace of an unrealizable
                 contract is computed (see [Realizability]): recursive
                 functions keep their whole signature, and the outputs of
                 other functions are defined. An output may depend on the
                 inputs removed, so it is not a function of the others *)
              let constrained_outputs =
                constrained_outputs |> List.filter (fun sv ->
                  match SVM.find_opt sv uf_symbols with
                  | Some uf ->
                    List.length (UfSymbol.arg_type_of_uf_symbol uf)
                    = D.cardinal inputs
                  | None -> true)
              in
              (* The functional symbols of a recursive function defined at
                 the SMT level are not declared but defined, by the blocks
                 of definitions the system carries (see below); what is
                 declared instead are the uninterpreted symbols those
                 definitions apply *)
              let function_ufs =
                if is_defined then
                  LustreFunDefs.ufs_of_node fun_defs node_id
                else
                  constrained_outputs |> List.map (fun sv ->
                    match SVM.find_opt sv uf_symbols with
                    | Some uf -> uf
                    | None -> assert false
                  )
              in
              let constraints =
                let term_0_of svar =
                  Var.mk_state_var_instance svar Numeral.zero
                  |> Term.mk_var
                in
                let input_terms_at_0 =
                  let inputs = D.values inputs in
                  List.map (fun input -> term_0_of input) inputs
                in
                constrained_outputs
                |> List.map (fun output ->
                  let uf = SVM.find output uf_symbols in
                  Term.mk_eq [
                    term_0_of output ;
                    Term.mk_uf uf input_terms_at_0
                  ]
                )
              in
              let congruence_group, witness_ufs =
                (* A defined function is congruent by definition *)
                if is_defined then None, [] else
                match
                  function_congruence_group
                    globals inputs uf_symbols
                    constrained_outputs
                with
                | Some (group, wufs) -> Some group, wufs
                | None -> None, []
              in
              (* The difference witness functions occur only in the
                 congruence instances; declare them wherever the function
                 symbols are declared *)
              function_ufs @ witness_ufs, constraints, congruence_group
            )
            | _ -> [], [], None
          in


          (* Filter assumptions for this node's assumptions. They are looked
             up by the scope of the node without the tag of an unrolling, as
             whether it is abstract is: the invariants a refinement is given
             for a node it makes concrete are those of the node's own analysis,
             where it is the top system and has no tag, whereas an instance of
             a recursive function called from a recursive function has a tag
             that is fresh in every system. *)
          let node_assumptions =
            (* No assumptions if abstract. *)
            if is_abstract then
              Invs.empty ()
            else
              A.param_assumptions_of_scope analysis_param base_scope
          in


          (* ****************************************************** *)
          (* Assertions from contracts and init flag                *)

          (* Start with asserts and properties for contracts *)
          let contract_asserts, properties = match contract with
            | None -> [], []
            | Some contract ->

              let interpreter_mode =
                match analysis_param with
                | A.ContractMonitor _
                | A.Interpreter _ -> true
                | _ -> false
              in

              let include_assumption =
                is_top_instance && not interpreter_mode
              in

              (* Add requirements to invariants if node is the top node *)
              let contract_asserts, properties = 
                if include_assumption then
                  (* Node is top, forcing contract assumption. *)
                  [ assumption_of_contract contract ],
                  (* Add property for completeness of modes if top node is
                    abstract to check its modes. The top node is also
                    abstract when it has no implementation. *)
                  if is_abstract && Flags.Contracts.check_modes () then
                    List.rev_append
                      (mode_non_vacuity_checks scope contract)
                      (one_mode_active scope contract)
                  else []
                else
                  [], []
              in

              (* Add mode implications to invariants if node is abstract,
                 otherwise add ensures as properties *)
              (*Want to be in else branch with new interpreter param mode*)

              (* The contract of a function defined at the SMT level is never
                 assumed in place of its body, at the recursion cutoff or
                 anywhere else: its functional symbols already have a
                 definition, which says exactly what the function is, so
                 assuming its guarantees on top of it adds nothing when they
                 hold of that definition and contradicts it when they do not.
                 An inconsistent transition system makes every property
                 vacuously valid, the guarantees themselves included.

                 A defined function (a transparent one, or, outside of
                 compositional analyses, any recursive function; see
                 [LustreFunDefs]) is therefore verified from its body alone:
                 its guarantees stay proof obligations at every instance,
                 without the inductive hypothesis the contract abstraction
                 provides, and one that needs induction over the recursion is
                 left to a compositional analysis, or to a lemma. *)
              let use_contract_as_abstraction =
                (is_abstract || (reached_limit && not free_cutoff))
                && not is_defined
              in

              match analysis_param, use_contract_as_abstraction with
              | A.ContractMonitor _, _ 
              | _, false ->  
                (*First is assertions, second are proof obligations, want contract to go in proof obligation*)
                contract_asserts,
                (* The guarantees are not obligations of a free cutoff:
                   its outputs are unconstrained, and the obligations are
                   those of the unrolled instances *)
                (if free_cutoff then properties
                 else guarantees_of_contract scope contract @ properties)
              | _, true -> 
                abstraction_of_contract include_assumption contract :: contract_asserts,
                properties
            
               
          in

          (* Initial state constraint *)
          let init_terms = 

            (* Init flag is true on first tick of node *)
            E.base_term_of_state_var TransSys.init_base init_flag :: 

            (* Add invariants from contracts as assertions *)
            List.map
              (E.base_term_of_t TransSys.init_base)
              contract_asserts

          in

          (* Transition relation *)
          let trans_terms =

            (* Init flag becomes and stays false at the second
               tick *)
            (E.cur_term_of_state_var TransSys.trans_base init_flag
             |> Term.negate) ::

            (* Add invariants from contracts as assertions *)
            List.map
              (E.cur_term_of_t TransSys.trans_base)
              contract_asserts

          in


          (* ****************************************************** *)
          (* Assertions from types                                  *)

          let all_state_vars = 
            (D.values inputs) @
            oracles @
            (D.values outputs) @ 
            (List.concat (List.map D.values locals))
          in

          (* Canonical-form constraints of the ADT values held by the node's
             variables, for the variables the current system has (slicing
             and abstraction by contract remove locals). Constants (global
             free constants and the defaults of abstract types) are not
             state variables of the node. *)
          let adt_constraints =
            let svars = SVS.of_list all_state_vars in
            adt_constraints |> List.filter (fun e ->
              E.state_vars_of_expr e |> SVS.for_all (fun sv ->
                StateVar.is_const sv || SVS.mem sv svars))
          in

          let init_terms =
            List.rev_append
              (List.map (fun e ->
                 E.base_term_of_t TransSys.init_base e |> Term.convert_select)
                 adt_constraints)
              init_terms
          in

          let trans_terms =
            List.rev_append
              (List.map (fun e ->
                 E.cur_term_of_t TransSys.trans_base e |> Term.convert_select)
                 adt_constraints)
              trans_terms
          in

          (* The values of the calls of the node at constant arguments to
             the recursive functions proved terminating: facts on the
             functional symbols of the functions, whatever the state; and,
             in the system of the top node, the values that the checks of
             the counterexamples of earlier analyses learned *)
          let init_terms, trans_terms =
            match evaluation with
            | None -> init_terms, trans_terms
            | Some ({ learned } as evaluation) ->
              let facts = facts_of_calls evaluation nodes equations calls in
              let facts =
                if NI.equal node_id top_name && NI.Map.is_empty num_unrollings
                then List.rev_append learned facts
                else facts
              in
              List.rev_append facts init_terms,
              List.rev_append facts trans_terms
          in

          (* Only keep assumptions that are defined given the current sys. *)
          let node_assumptions =
            node_assumptions |> Invs.filter (
              fun _ term _ ->
                Term.state_vars_of_term term
                |> SVS.for_all (
                  fun svar -> List.mem svar all_state_vars
                )
            )
          in

          (* The invariants this node is given were established by an analysis
             of the node as the top system, where its assumptions are asserted:
             they hold while its assumptions have held, and not on a trace of
             its caller that violates them. They are guarded by the history of
             the assumptions (its "sofar" flag), as its guarantees are when it
             is abstracted, before they become invariants of its system: the
             invariant generator checks its candidates against them and lifts
             what it proves into the caller. The history flag at the current
             step also covers the previous step of a two-state invariant. A
             function whose contract has no state has no history flag, and
             is guarded by its assumptions at the steps an invariant is
             about: the current step, and for a
             two-state invariant the previous step as well. The properties of
             the node found among them are asserted under the same guard
             below. *)
          let node_invariants =
            match contract with
            | Some { C.assumes = (_ :: _) as assumes ; C.sofar_assump }
              when not is_top_instance ->
              let at offset svar =
                Term.mk_var (Var.mk_state_var_instance svar offset)
              in
              let guard two_state =
                match sofar_assump with
                | Some sofar -> at TransSys.prop_base sofar
                | None ->
                  let offsets =
                    if two_state then
                      [ Numeral.pred TransSys.prop_base ; TransSys.prop_base ]
                    else [ TransSys.prop_base ]
                  in
                  offsets
                  |> List.concat_map (fun offset ->
                    List.map (fun { C.svar } -> at offset svar) assumes)
                  |> Term.mk_and
              in
              Invs.map
                (fun two_state inv -> Term.mk_implies [guard two_state; inv])
                node_assumptions
            | _ -> node_assumptions
          in

          let filter_enum_svars =
            List.filter (fun state_var ->
              let state_var_type = StateVar.type_of_state_var state_var in
              if Type.is_array state_var_type then
                let base_type = Type.last_elem_type_of_array state_var_type in
                Type.is_enum base_type
              else
                Type.is_enum state_var_type
            )
          in

          (* Enforce creation of 'select' functions required to retrieve models, even if
             the array variable is not used in the input.
             - When no slicing is applied, unused variables are not removed.
             - There are cases where slicing doesn't remove unused variable (e.g.
               record value with an array field that is unused, but
               the record value is still passed to a node or a function).
             - The experimental slicing algorithm also requires this.
          *)
          all_state_vars |> List.iter (fun state_var ->
            let state_var_type = StateVar.type_of_state_var state_var in
            if Type.is_array state_var_type then (
              StateVar.encode_select state_var |> ignore
            )
          );

          let subrange_and_enum_state_vars =
            let enum_state_vars = filter_enum_svars all_state_vars in
            (* Inputs, defined outputs, and locals require a proof obligation.
               This is currently done in lustreAstNormalizer.
            *)
            let subrange_state_vars =
              let svars =
                if is_abstract then
                  oracles
                else
                  List.rev_append undefined_outputs oracles
              in
              svars |> List.filter (fun state_var ->
                let state_var_type = StateVar.type_of_state_var state_var in
                if Type.is_array state_var_type then
                  let base_type = Type.last_elem_type_of_array state_var_type in
                  Type.is_int_range base_type
                else
                  Type.is_int_range state_var_type
              )
            in
            List.rev_append subrange_state_vars enum_state_vars
          in

          let init_terms =
            List.fold_left
              (add_constraints_of_type true)
              init_terms
              subrange_and_enum_state_vars
          in

          let trans_terms =
            List.fold_left
              (add_constraints_of_type false)
              trans_terms
              subrange_and_enum_state_vars
          in

          (* ****************************************************** *)
          (* Node calls 

             We must add node calls before equations so that local
             variables can be let bound in
             {!constraints_of_equations}.                           *)

          (* Instantiated state variables and constraints from node
             calls *)
          let
            subsystems, 
            lifted_locals, 
            init_flags,
            lifted_props,
            lifted_hist_svars,
            lifted_ctr_svars,
            init_terms, 
            trans_terms
          =
            constraints_of_node_calls
              mk_fresh_state_var
              globals
              comp_type
              (relevant_call node_id)
              num_unrollings_map
              trans_sys_defs
              []  (* No lifted locals *)
              [init_flag]
              []  (* No lifted properties *)
              TM.empty  (* No lifted history_svars *)
              [] (* No lifted crt_vars *)
              []  (* No subsystems *)
              init_terms
              trans_terms
              calls
          in

          (* Add functional constraints on outputs if any.

             For an expanded instance of a recursive function, tying the
             output to the functional UF asserts the function's defining
             equation at the instance's argument. That is only justified once
             the recursion is known to be well founded: for a non-terminating
             definition such as [f(n) = 1 + f(n)] the equation is
             unsatisfiable, and an inconsistent transition system makes every
             property vacuously valid -- including the very termination
             checks meant to detect the non-termination.

             We therefore guard the constraint with the termination checks of
             the instance's recursive calls. The guarded axiom is satisfiable
             for any recursive definition (define the function by
             well-founded recursion on the measure wherever the guard holds,
             and arbitrarily elsewhere), and it is as strong as the unguarded
             one on functions whose measure does decrease. *)
          let init_terms, trans_terms =
            match function_constraints_at_0 with
            | [] -> init_terms, trans_terms
            | _ -> (
              let termination_guards =
                lifted_props |> List.filter_map (fun { P.prop_source; P.prop_term } ->
                  match prop_source with
                  | P.TerminationCheck _ -> Some prop_term
                  | _ -> None
                )
              in
              let function_constraints_at_0 =
                match termination_guards with
                | [] -> function_constraints_at_0
                | _ ->
                  let guard = Term.mk_and termination_guards in
                  function_constraints_at_0
                  |> List.map (fun c -> Term.mk_implies [guard; c])
              in
              List.rev_append function_constraints_at_0 init_terms,
              List.rev_append
                (* Bump to `1`. *)
                (List.map (Term.bump_state Numeral.one) function_constraints_at_0)
                trans_terms
            )
          in

          let history_svars =
            let history_svars' =
              history_svars |> TM.map (fun l ->
                l |> List.fold_left (fun acc (sv, h_sv) ->
                  if List.exists (StateVar.equal_state_vars sv) all_state_vars
                     &&
                     List.exists (StateVar.equal_state_vars h_sv) all_state_vars
                  then
                    SVM.add sv [h_sv] acc
                  else
                    acc
                )
                SVM.empty
              )
            in
            TM.union
              (fun _ m1 m2 -> Some (SVM.union (fun _ l1 l2 ->
                Some (l1 @ l2)
              ) m1 m2))
              history_svars'
              lifted_hist_svars
          in

          let
            equiv_locals,
            init_terms,
            trans_terms
          =
            if is_top_instance then
              constraints_of_history_congruence
                mk_fresh_state_var
                history_svars
                init_terms
                trans_terms
            else
              [], init_terms, trans_terms
          in

          (* Add lifted properties *)
          let properties = properties @ lifted_props in

          (* ****************************************************** *)
          (* Assertions 

             We must add contracts before equations so that local
             variables can be let bound in
             {!constraints_of_equations}.                           *)

          (* Constraints from assertions *)
          let init_terms, trans_terms = 
              constraints_of_asserts init_terms trans_terms asserts in


          (* ****************************************************** *)
          (* Equations                                              *)

          (* Stateful variables in node, including state
             variables for node instance, first tick flag, and state
             variables capturing outputs of node calls *)
          let stateful_vars_of_node =
            N.stateful_vars_of_node globals.state_var_bounds node
            |> SVS.elements
          in
          let stateful_vars = 
            init_flag :: stateful_vars_of_node
              @ lifted_locals @ equiv_locals in

          let ctr_svars =
            let is_ctr =
              let ctr_str =
                HString.string_of_hstring GeneratedIdentifiers.ctr_id
              in
              fun sv -> StateVar.name_of_state_var sv = ctr_str
            in
            match List.find_opt is_ctr stateful_vars_of_node with
            | None -> lifted_ctr_svars
            | Some sv -> sv :: lifted_ctr_svars
          in

          let trans_terms =
            if is_top_instance then
              constraints_of_ctr ctr_svars trans_terms
            else
              trans_terms
          in

          let global_consts = vars_of_free_constants globals in
          
          let global_const_svars =
            List.map Var.state_var_of_state_var_instance global_consts
          in

          global_const_svars |> List.iter (fun state_var ->
              let state_var_type = StateVar.type_of_state_var state_var in
              if Type.is_array state_var_type then (
                (* Enforce creation of 'select' functions. Globals are never sliced.*)
                StateVar.encode_select state_var |> ignore
              )
            )
          ;

          (* The canonical-form constraints of the free constants some node
             mentions; the others cannot matter and would only burden the
             solver (a quantified one turns IC3IA off) *)
          let adt_global_constraints =
            let mentioned =
              List.fold_left (fun acc n ->
                List.fold_left (fun acc (_, e) ->
                  SVS.union acc (E.state_vars_of_expr e)
                ) acc n.N.equations
              ) SVS.empty nodes
            in
            let consts = SVS.of_list global_const_svars in
            globals.G.adt_global_constraints |> List.filter (fun e ->
              E.state_vars_of_expr e |> SVS.for_all (fun sv ->
                not (SVS.mem sv consts) || SVS.mem sv mentioned))
          in

          let global_constraints =
            constraints_of_free_constants globals adt_global_constraints
          in

          let stateful_vars =
            let global_const_svars =
              SVS.of_list global_const_svars
            in
            List.filter
              (fun sv -> not (SVS.mem sv global_const_svars))
              stateful_vars
          in

          (* Order initial state equations by dependency and
             generate terms *)
          let (init_terms, definition_set, _), svar_dep_init, node_output_input_dep_init =
            S.order_equations true output_input_dep node
              |> (fun (e, sv_d, io_d) ->
               constraints_of_equations
                node
                true
                stateful_vars
                init_terms
                (List.rev e)
                definition_set
                , sv_d, io_d)
          in

          (* Order transition relation equations by dependency and
             generate terms *)
          let (trans_terms, definition_set, one_state_trans), svar_dep_trans, node_output_input_dep_trans =
            S.order_equations false output_input_dep node
              |> (fun (e, sv_d, io_d) ->
               constraints_of_equations
                    ~one_state:(TransSys.one_state_conjuncts subsystems)
                    node
                    false stateful_vars trans_terms (List.rev e) definition_set, sv_d, io_d)
          in

          (* We compute an overapproximation of the set of variables
             whose value is constrained by an assumption or an assert
             by collecting the variables in the cone of influence of
             all assume and assert expressions
          *)
          let constrained_svars =
            let roots = (* assume and assert state variables *)
              List.map snd asserts |> SVS.of_list
              |> fun roots' -> (
                match contract with
                | None -> roots'
                | Some { C.assumes; C.sofar_assump } ->
                  match sofar_assump with
                  | None -> SVS.of_list (List.map (fun { C.svar } -> svar) assumes)
                  | Some sofar_assump -> SVS.add sofar_assump roots'
              )
            in
            List.rev_append svar_dep_init svar_dep_trans |>
            List.fold_left
              (fun svars (sv, deps) ->
                if SVS.mem sv roots then SVS.union svars deps else svars
              )
              SVS.empty
          in

          (* This is currently used for path compression when the equivalence
             relation is based on equal states modulo inputs.
             TODO: Refine this set to consider only inputs _temporally_ constrained.
             This should be enough to ensure existence of equal state successors.
          *)
          let unconstrained_inputs =
            SVS.diff
              (SVS.of_list (D.values inputs))
              constrained_svars
          in

          (* ****************************************************** *)
          (* Properties                                         

             We can only add properties after node calls, because
             properties may have been lifted from calls.            *)

          (* Create properties from annotations *)
          let properties = 

            (* Property status is unknown *)
            let prop_status = P.PropUnknown in

            (* Iterate over each property annotation *)
            List.map (
              fun (state_var, prop_name, prop_source, prop_kind, prop_expr) -> 

              (* Property is just the state variable *)
              let prop_term =
                E.cur_term_of_state_var
                  TransSys.prop_base
                  state_var
              in

              { P.prop_name; 
                P.prop_source; 
                P.prop_term;
                P.prop_status;
                P.prop_kind; 
                P.prop_expr = Some prop_expr}
            ) props
              
            (* Add to existing properties *)
            @ properties 

          in

          (* Extract requirements. *)
          let mode_requires = ass_and_mode_requires_of_contract contract in

          (* ****************************************************** *)
          (* Turn assumed properties into assertions                *)

          let valid_prop_terms =
            List.fold_left
              (fun acc ({ P.prop_term } as p) ->
                match Invs.find node_assumptions prop_term with
                | None -> acc
                | Some cert -> (
                  P.set_prop_invariant p cert; (* Set property valid *)
                  prop_term :: acc
                )
              )
              [] properties
          in

          let assumption =
            if
              not is_top_instance &&
              not is_abstract &&
              valid_prop_terms <> []
            then
              match contract with
              | Some contract when contract.C.assumes <> [] -> (
                let mk_var v offset =
                  Term.mk_var (Var.mk_state_var_instance v offset)
                in
                match contract.C.sofar_assump with
                | None ->
                  let conj =
                    List.map (fun {C.svar} -> mk_var svar TransSys.prop_base) contract.C.assumes
                  in
                  [Term.mk_and conj]
                | Some v ->
                  [mk_var v TransSys.prop_base]
              )
              | _ -> []
            else []
          in

          (* Make assumed properties assertions *)
          let init_terms, trans_terms =

            (* Iterate over each valid property term *)
            List.fold_left
              (fun
                (init_terms, trans_terms) prop_term ->

                (* Bump term to offset of initial state constraint *)
                let prop_term_init =
                  Term.bump_state
                    Numeral.(TransSys.init_base - TransSys.prop_base)
                    (* If assumption is [], then it is trivially prop_term *)
                    (Term.mk_implies (List.rev_append assumption [prop_term]))
                in

                (* Bump term to offset of transition relation *)
                let prop_term_trans =
                  Term.bump_state
                    Numeral.(TransSys.trans_base - TransSys.prop_base)
                    (* If assumption is [], then it is trivially prop_term *)
                    (Term.mk_implies (List.rev_append assumption [prop_term]))
                in

                (* Add property as assertion *)
                (prop_term_init :: init_terms,
                 prop_term_trans :: trans_terms)
              )

              (init_terms, trans_terms)

              valid_prop_terms

          in

          (* ****************************************************** *)
          (* Signatures of predicates                               *)

          (* State variables that are inputs, outputs or oracles and
             thus have instances in each caller *)
          let signature_state_vars = 
            (D.values inputs) @ 
            oracles @
            (D.values outputs)
          in

          (* Stateful variables that are not inputs, outputs or
             oracles, and must be instantiated in each caller *)
          let stateful_locals =
            List.filter
              (fun sv -> 
                 not
                   (List.exists
                      (fun sv' -> StateVar.equal_state_vars sv sv')
                      signature_state_vars))
              stateful_vars
          in

            (* State variables in the signature of the initial state constraint
               in correct order *)
          let signature_state_vars = 
            signature_state_vars @ stateful_locals
          in

          (* Formal parameters of initial state constraint *)
          let init_formals = 
            List.map
              (fun sv -> 
                 Var.mk_state_var_instance sv TransSys.init_base)
              signature_state_vars
          in

          (* Create uninterpreted symbol for initial state predicate *)
          let init_uf_symbol = 
            UfSymbol.mk_uf_symbol
              (Format.asprintf
                 "%s_%a_%d%s"
                 Ids.init_uf_string
                 HString.pp_print_hstring (NI.get_internal_name node_id)
                 (A.info_of_param analysis_param).A.uid
                 suffix)
              (List.map Var.type_of_var init_formals)
              Type.t_bool
          in

          (* Create instances of state variables in signature *)
          let trans_formals = 

            (* All state variables at the current instant. *)
            List.map 
              (fun sv ->
                 Var.mk_state_var_instance sv TransSys.trans_base)
              signature_state_vars @

            (* Non-constant state variables at the previous instant *)
            List.map 
              (fun sv -> 
                 Var.mk_state_var_instance 
                   sv
                   (TransSys.trans_base |> Numeral.pred))
              (List.filter
                 (fun sv -> not (StateVar.is_const sv)) 
                 signature_state_vars)
          in

            (* Create uninterpreted symbol for transition relation predicate *)
          let trans_uf_symbol = 
            UfSymbol.mk_uf_symbol
              (Format.asprintf
                 "%s_%a_%d%s"
                 Ids.trans_uf_string
                 HString.pp_print_hstring (NI.get_internal_name node_id)
                 (A.info_of_param analysis_param).A.uid
                 suffix)
              (List.map Var.type_of_var trans_formals)
              Type.t_bool
          in

          (* UFs of the system: those of its functions, and the ones giving
             selectors their value outside of their constructor that its own
             terms apply *)
          let ufs =
            let applied =
              List.fold_left (fun acc t ->
                let acc = ref acc in
                Term.map (fun _ t ->
                  (match Term.node_of_term t with
                   (* A symbol of arity zero is applied as a constant,
                      i.e. a leaf *)
                   | Term.T.Leaf s | Term.T.Node (s, _) when Symbol.is_uf s ->
                     acc := UfSymbol.UfSymbolSet.add (Symbol.uf_of_symbol s) !acc
                   | _ -> ());
                  t
                ) t |> ignore;
                !acc
              ) UfSymbol.UfSymbolSet.empty
                (init_terms @ trans_terms @ global_constraints)
            in
            function_ufs
            @ List.filter (fun uf -> UfSymbol.UfSymbolSet.mem uf applied)
                (globals.G.adt_junk_ufs @ globals.G.finite_numbering_ufs)
          in
          
          (* let ty_args_opt = match node_id with 
          | (_, tags) -> Lib.find_map (fun tag -> match tag with 
            | LustreAst.Monomorphization (ty_args, _) -> Some ty_args
            | _ -> None
          ) tags in 
          let ty_args = match ty_args_opt with 
          | Some ty_args -> ty_args 
          | None -> []
          in *)
          
          (* ****************************************************** *)
          (* Create transition system                               *)
          (* ****************************************************** *)

          (* Functional congruence groups of this system's subtree: this
             node's own group (if it is a function with container-typed
             inputs) with its formal inputs as the single application, plus
             the groups of its subsystems with their application tuples
             lifted to this system's state variables through each call
             instance. Groups originating from the same function (same
             template) are merged so that applications reached through
             different call paths are paired with each other. *)
          let fn_congruence_groups =
            let lift_svar map_up sv =
              match SVM.find_opt sv map_up with
              | Some sv' -> Some sv'
              | None ->
                (* Global constants are not in the instance maps *)
                if StateVar.is_const sv then Some sv else None
            in
            let lifted =
              List.concat_map (fun (t, instances) ->
                (* The groups of a subsystem are carried by the subsystem
                   itself, so nothing has to be shared between the
                   constructions of two transition systems (they can run
                   concurrently, in different domains) *)
                match TransSys.fn_congruence_groups t with
                | [] -> []
                | groups ->
                  groups |> List.map (fun g ->
                    let apps =
                      List.concat_map (fun { TransSys.map_up; _ } ->
                        g.TransSys.fcg_apps |> List.filter_map (fun app ->
                          let app' =
                            List.filter_map (lift_svar map_up) app
                          in
                          if List.length app' = List.length app then
                            Some app'
                          else None
                        )
                      ) instances
                    in
                    { g with TransSys.fcg_apps = apps }
                  )
              ) subsystems
            in
            let all =
              (match fn_congruence_group with Some g -> [g] | None -> [])
              @ lifted
            in
            List.fold_left (fun acc g ->
              match
                List.partition
                  (fun g' ->
                     g'.TransSys.fcg_template == g.TransSys.fcg_template)
                  acc
              with
              | [g'], rest ->
                { g' with
                  TransSys.fcg_apps =
                    (* Applications may be duplicated when the same call is
                       reachable through several paths; deduplicate *)
                    List.sort_uniq compare
                      (g.TransSys.fcg_apps @ g'.TransSys.fcg_apps) }
                :: rest
              | _ -> g :: acc
            ) [] all
          in
          (* Create transition system *)
          let trans_sys, _ =
            TransSys.mk_trans_sys
              ?one_state_trans
              ~datatype_types:globals.G.recursive_datatypes
              ~fn_congruence_groups
              ~rec_fun_defs:(
                if is_defined then LustreFunDefs.blocks_of_node fun_defs node_id
                else [])
              ?rec_cutoff:(
                if free_cutoff && not is_defined then Some base_scope
                else None)
              ?rec_abstracted:(
                if is_abstracted_rec then Some base_scope else None)
              ~rec_cutoff_io:(
                match comp_type with
                | N.Function { uf_symbols }
                  when (free_cutoff || is_abstracted_rec) && not is_defined ->
                  D.values inputs,
                  List.filter_map
                    (fun sv ->
                       match SVM.find_opt sv uf_symbols with
                       | Some uf -> Some (sv, uf)
                       | None -> None)
                    (D.values outputs)
                | _ -> [], [])
              ~check_defs:(
                if is_defined || not options.add_functional_constraints then []
                else LustreFunDefs.blocks_of_node !check_fun_defs node_id)
              ~check_ufs:(
                if is_defined || not options.add_functional_constraints then []
                else LustreFunDefs.ufs_of_node !check_fun_defs node_id)
              ~check_helpers:(
                if is_defined || not options.add_functional_constraints then []
                else LustreFunDefs.helper_ufs_of_node !check_fun_defs node_id)
              scope
              None (* instance_state_var *)
              init_flag
              (* [] *) (* global_state_vars *)
              signature_state_vars
              unconstrained_inputs
              globals.G.state_var_bounds
              global_consts
              global_constraints
              ufs
              init_uf_symbol
              init_formals
              (Term.mk_and init_terms)
              trans_uf_symbol
              trans_formals
              (Term.mk_and trans_terms)
              subsystems
              properties
              mode_requires
              node_invariants
              (not (NI.is_internal node_id))
          in
          trans_sys_of_node'
            options
            globals
            fun_defs
            evaluation
            relevant_call
            top_name
            analysis_param
            (NodeInstanceMap.add 
               node_instance
               { node;
                 trans_sys;
                 init_uf_symbol;
                 trans_uf_symbol;
                 stateful_locals;
                 init_flags;
                 properties;
                 history_svars;
                 ctr_svars;
                 definition_set;
              }
               trans_sys_defs)
            ((node_id, 
              (node_output_input_dep_init, node_output_input_dep_trans))
             :: output_input_dep)
            nodes
            definition_set
            tl

(* Functions already warned about by [warn_undefined_uf_applications]. The same
   model is compiled once per analysis, but the warning is about the model *)
let uf_applied_warned = ref NI.Set.empty

(* A call applied to quantified variables is compiled to an application of the
   functional symbol of the callee (see [GeneratedIdentifiers.t.qcalls]). Such
   a call is only accepted for a function [LustreUserFunctions] finds a
   definition is to be built for, together with the functions of its recursive
   group and the functions they call, but the definition can still be left out
   here: the solver or logic does not take definitions, which the check of the
   call does not depend on, or a body is not a total function of its inputs in
   a way the check does not see. The symbol is then
   uninterpreted and tied to the outputs of the instances of the function only,
   so under the quantifier it is an arbitrary function and a property that does
   hold of the function can be reported falsifiable. So is a defined function
   whose definition applies such a function (see
   [LustreFunDefs.undefined_applications]). [LustreInput] rejects such a call
   once the nodes are compiled, from the definitions of the nodes of the
   subsystems of the main nodes; this is a safeguard for the systems built
   from the nodes sliced to an analysis. Say so. *)
let warn_undefined_uf_applications fun_defs nodes =
  LustreFunDefs.undefined_applications fun_defs nodes
  |> List.iter (fun ({ N.call_node_id }, reason) ->
    if not (NI.Set.mem call_node_id !uf_applied_warned) then (
      uf_applied_warned := NI.Set.add call_node_id !uf_applied_warned;
      Log.log L_warn
        "@[<hov>Function %a is applied to quantified variables, but %a.@ \
         Under the quantifier it is an arbitrary function of its inputs,@ so \
         a property that does hold of it may be reported falsifiable.@]"
        NI.pp_print_node_id_user_name call_node_id
        LustreFunDefs.pp_print_undefined_reason reason))

let trans_sys_of_nodes
    ?(options=default_settings)
    globals
    subsystems analysis_param
  =

  (* Work on a private copy of the bounds of the state variables.

     The table of [globals] is shared by everything that was built from
     the same input system, and the engines of an analysis read the one
     of their transition system while they interpret the models of
     their solver. Building a transition system adds entries to it, and
     an IC3IA engine builds one of its own, in its own domain, while
     the other engines are running: they would then be reading a table
     that another domain is modifying. Every transition system gets its
     own table instead, which nothing modifies once it is built. *)
  let globals =
    { globals with
      G.state_var_bounds =
        StateVar.StateVarHashtbl.copy globals.G.state_var_bounds }
  in


  let { A.top } =
    A.info_of_param analysis_param
  in
  (* A refinement of the contract check of a system without an
     implementation, whose top system stays abstract (see
     [Strategy.next_modular_analysis]) *)
  let rec refines_contract_check = function
    | A.ContractCheck _ -> true
    | A.Refinement (_, { A.param }) -> refines_contract_check param
    | _ -> false
  in
  (* Make sure top level system is not abstract

     Contracts would be trivially satisfied otherwise *)
  ( match analysis_param with
    | A.Interpreter _
    | A.ContractCheck _ 
    | A.ContractMonitor _-> ()
    | A.Refinement _ when refines_contract_check analysis_param -> ()
    | _ -> if A.param_scope_is_abstract analysis_param top then raise (
      Invalid_argument
        "trans_sys_of_nodes: Top-level system must not be abstract"
    )
  );

  let subsystem' = SubSystem.find_subsystem_of_list subsystems top in

  (* The finiteness constraints of the containers (see
     [N.finite_constraints]) are only given to the systems of the top
     systems for which a counterexample needed them (see [FiniteSets]):
     they are then constraints of the nodes as the canonical forms of the
     ADT values are. Otherwise the system ignores them. *)
  let finite_on = FiniteSets.enabled top in
  (* The finiteness constraints of the node [n] the system takes: only those
     of the containers that no equation or call defines, the others being
     built from them by operations that keep containers finite. An
     abstracted node defines nothing: its contract replaces its body. *)
  let finite_sources n =
    let abstract =
      A.param_scope_is_abstract analysis_param
        (base_scope_of_node_id n.N.node_id)
    in
    let defined =
      if abstract then SVS.empty else
      List.fold_left (fun acc { N.call_outputs } ->
        List.fold_left (fun acc sv -> SVS.add sv acc)
          acc (D.values call_outputs))
        (List.fold_left (fun acc ((sv, _), _) -> SVS.add sv acc)
           SVS.empty n.N.equations)
        n.N.calls
    in
    let arrays = SVS.of_list n.N.finite_arrays in
    n.N.finite_constraints |> List.filter (fun e ->
      let svs = SVS.inter arrays (E.state_vars_of_expr e) in
      SVS.is_empty svs
      || SVS.exists (fun sv -> not (SVS.mem sv defined)) svs)
  in
  let globals =
    if not finite_on then globals
    else
      { globals with
        G.global_constraints =
          globals.G.global_constraints @ globals.G.finite_global_constraints }
  in
  let subsystem' =
    let nodes = N.nodes_of_subsystem subsystem' in
    if not finite_on || List.for_all (fun n -> n.N.finite_constraints = []) nodes
    then subsystem'
    else
      N.subsystem_of_nodes subsystem'.SubSystem.source.N.node_id
        (List.map (fun n ->
           { n with
             N.adt_constraints = n.N.adt_constraints @ finite_sources n;
             N.finite_constraints = [] }) nodes)
  in

  (* The nodes before slicing, which still have the bodies of the functions
     the contracts abstract, to be evaluated with *)
  let unsliced_nodes = N.nodes_of_subsystem subsystem' in

  (* Whether the properties of a called node are lifted from the call with
     identifier [call_id] in the node [node_id], with --check_subproperties
     relevant: the call has to be in the cone of influence of the properties
     of the top node. It is computed from the nodes before slicing, so that
     the same properties are checked whatever the slicing. The properties of
     a called node are not lifted in a modular analysis anyway (see
     [call_terms_of_node_call]). *)
  let relevant_call =
    if Flags.check_subproperties () = `Relevant && not (Flags.modular ())
    then S.relevant_calls analysis_param subsystem'
    else fun _ _ -> true
  in

  let { SubSystem.source = { N.node_id = top_name } } as subsystem' =

  if options.slice_nodes != `Experimental then
    let preserve_sig, slice_nodes =
      options.preserve_sig, options.slice_nodes
    in
    match options.slice_to_prop with
    | None -> 
      S.slice_to_abstraction
        ~preserve_sig (slice_nodes == `On) analysis_param subsystem'
    | Some prop ->
      S.slice_to_abstraction_and_property
        ~preserve_sig analysis_param prop subsystem'
  else
    (* The experimental slicing reduces the system to the cone of
       influence of the properties later, on the transition system, but it
       does not replace the implementation of the abstract nodes by their
       contracts. Do it here, without reducing the nodes to the cone of
       influence. *)
    S.slice_to_abstraction
      ~preserve_sig:options.preserve_sig false analysis_param subsystem'
  in

  let nodes = N.nodes_of_subsystem subsystem' in

  (* Whether the system leaves out the finiteness constraint of a container
     it has, among those it would take (see [finite_sources]): a
     counterexample may then rely on an infinite container *)
  let omits_finiteness =
    not finite_on &&
    ((globals.G.finite_global_constraints <> [] &&
      let mentioned =
        List.fold_left (fun acc n ->
          let acc =
            List.fold_left (fun acc (_, e) ->
              SVS.union acc (E.state_vars_of_expr e)) acc n.N.equations
          in
          List.fold_left (fun acc { N.call_inputs } ->
            List.fold_left (fun acc sv -> SVS.add sv acc)
              acc (D.values call_inputs)) acc n.N.calls)
          SVS.empty nodes
      in
      globals.G.finite_global_constraints |> List.exists (fun e ->
        E.state_vars_of_expr e |> SVS.exists (fun sv -> SVS.mem sv mentioned)))
     ||
     nodes |> List.exists (fun n ->
       n.N.finite_constraints <> [] &&
       let svars =
         SVS.of_list
           (D.values n.N.inputs @ n.N.oracles @ D.values n.N.outputs
            @ List.concat_map D.values n.N.locals)
       in
       finite_sources n |> List.exists (fun e ->
         E.state_vars_of_expr e |> SVS.exists (fun sv ->
           not (StateVar.is_const sv) && SVS.mem sv svars))))
  in

  (* Recursive functions are unrolled a bounded number of times in the
     transition system (see [free_cutoff] in [trans_sys_of_node']) rather
     than defined at the SMT level, which would leave the unrolling of the
     recursion to the solver, out of Kind 2's control. The functions that
     calls applied to quantified variables apply are the exception: they
     have no instance to be unrolled, and are defined (see
     [LustreFunDefs]). *)
  let fun_defs =
    LustreFunDefs.compute ~adt_junk_ufs:globals.G.adt_junk_ufs nodes
  in
  (* From the nodes before slicing, which have the bodies of the functions
     that the contracts abstract *)
  check_fun_defs :=
    LustreFunDefs.compute_all
      ~adt_junk_ufs:globals.G.adt_junk_ufs unsliced_nodes ;

  warn_undefined_uf_applications fun_defs nodes;

  (* The calls at constant arguments to the recursive functions proved
     terminating are evaluated while the systems are built *)
  let evaluation =
    evaluation_of_param globals options analysis_param unsliced_nodes
  in

  let { trans_sys; definition_set} =

    try

      Fun.protect
        ~finally:(fun () ->
          Option.iter delete_evaluation evaluation)
      @@ fun () ->

      (* Create a transition system for each node *)
      trans_sys_of_node'
        options
        globals
        fun_defs
        evaluation
        relevant_call
        top_name
        analysis_param
        NodeInstanceMap.empty
        [] 
        nodes
        Term.TermSet.empty
        [(top_name, NI.Map.empty)]

      (* Return the transition system of the top node *)
      |> NodeInstanceMap.find (top_name, NI.Map.empty)

    (* Transition system must have been created *)
    with Not_found -> assert false

  in

  ( match analysis_param with
    | A.Refinement (_,result) ->
      (* The analysis that's going to run is a refinement. *)
      (* The system may be sliced to a single property, as IC3IA builds its
         own for each property it checks (see [IC3IA.main]). The properties
         outside of the cone of that property, such as those lifted from a
         call it does not depend on, are then not in the system, and their
         statuses have nothing to be carried over to. *)
      let has_prop =
        let names =
          TransSys.get_properties trans_sys
          |> List.map (fun { P.prop_name } -> prop_name)
        in
        fun name -> List.mem name names
      in
      TransSys.get_prop_status_all_nocands result.A.sys
      |> List.filter (fun (name, _) -> has_prop name)
      |> List.iter (function
        | _, P.PropUnknown -> (* Unknown is still unknown, do nothing. *)
          ()
        
        | name, (P.PropKTrue _ as status) -> (* K-true is still k-true. *)
          TransSys.set_prop_status trans_sys name status
        
        | name, P.PropInvariant cert -> (* Invariant is still invariant. *)
          TransSys.set_prop_invariant trans_sys name cert;
          (* Adding to invariants of the system. *)
          let t = TransSys.get_prop_term trans_sys name in
          TransSys.add_invariant trans_sys t cert false
          |> ignore
        
        | name, P.PropFalse cex -> (
          match P.length_of_cex cex with
          | l when l > 1 -> (* False at k>0 is now (k-1)-true. *)
            (* Minus 2 because l = k + 1. *)
            TransSys.set_prop_status trans_sys name (P.PropKTrue (l-2))
          | _ -> (* False at 0 is now unknown, do nothing. *)
            ()
        )
      )
    | _ -> ()
  ) ;

  let trans_sys =
    if options.slice_nodes == `Experimental then (
      let graph =
        DependencyGraph.dependency_graph_of_system definition_set trans_sys
      in

      let roots = TransSys.get_properties trans_sys
        |> List.to_seq
        |> Seq.map Property.get_prop_term
        |> Seq.map Term.state_vars_of_term
        |> Seq.fold_left SVS.union SVS.empty
      in

      let coi =
        DependencyGraph.cone_of_influence
          graph
          roots
      in

      TransSys.slice_system trans_sys coi)
    else trans_sys
  in

  let trans_sys =
    if omits_finiteness then TransSys.mark_omits_finiteness trans_sys
    else trans_sys
  in

  trans_sys, subsystem'



(*
   Local Variables:
   compile-command: "make -k -C .."
   indent-tabs-mode: nil
   End:
*)
