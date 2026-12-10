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

(**
  @author Andrew Marmaduke 
  *)    

module StringMap = HString.HStringMap

module StringSet = HString.HStringSet

module AH = LustreAstHelpers

type source =
  | Local
  | Input
  | Output
  | Ghost
  | ClockedOutput of LustreAst.expr
  (* Output of an equation pulled out of a when-block branch; the expression is
     the (polarity-adjusted) conjunction of the enclosing when-block guards.
     Node calls in such an equation must be activated on that clock. *)

(* A generated equation *)
type equation =
  LustreAst.typed_ident list (* quantified variables *)
  * (Lib.position * NodeId.t) list (* contract scope  *)
  * LustreAst.eq_lhs
  * LustreAst.expr
  * source option (* Record the source of the equation if generated before normalization step *)

type t = {
  node_args : (HString.t (* abstracted variable name *)
    * bool (* whether the variable is constant *)
    * LustreAst.lustre_type
    * LustreAst.expr)
    list;
  locals : 
  (LustreAst.lustre_type)
    StringMap.t;
  free_constants: (HString.t * LustreAst.lustre_type) list;
  contract_calls :
    (Lib.position
    * (Lib.position * NodeId.t) list (* contract scope *)
    * LustreAst.contract_node_equation list)
    StringMap.t;
  oracles : (HString.t * LustreAst.lustre_type * LustreAst.expr) list;
  ib_oracles : (HString.t * LustreAst.lustre_type) list;
  calls : (Lib.position (* node call position *)
    * HString.t (* abstracted output *)
    * LustreAst.expr (* condition expression *)
    * LustreAst.expr (* restart expression *)
    * HString.t option (* boolean variable representing call context *)
    * NodeId.t (* node name *)
    * (LustreAst.expr list) (* node arguments *)
    * (LustreAst.expr list option) (* node argument defaults *)
    * bool) (* Was call inlined? *)
    list;
  (* Indices of the instance each call stands for, when it is one of the
     instances a call in an array equation expands into (see
     [LustreAstNormalizer.expand_node_call]), by abstracted output. The
     instances share the position of the call. *)
  call_instances : int list StringMap.t;
  (* Calls to a function that are applied to enclosing quantified variables,
     and are therefore compiled to an application of the functional symbol of
     the callee rather than to a node instance (see [LustreNodeGen]). The
     abstracted output is the name the application is bound to. The call still
     generates a node instance, listed in [calls], whose arguments have the
     quantified variables replaced by free constants (see [mk_fresh_qcall]);
     the instance is named so that [LustreNodeGen] can flag it as one slicing
     must not drop *)
  qcalls : (
    LustreAst.typed_ident list (* quantified variables *)
    * HString.t (* abstracted output *)
    * HString.t (* abstracted output of the node instance the call retains *)
    * NodeId.t (* function name *)
    * (LustreAst.expr list) (* function arguments *)
  ) list;
  refinement_type_constraints: (source
    * Lib.position
    * HString.t (* Generated name for refinement type constraint *)
    * LustreAst.expr
    * NodeId.t option) (* Node ID for type ascription substitution *)
  list;
  (* Proof obligations that the constructor owning a user-written ADT selector
     is active where the selector is read *)
  selector_obligations: (Lib.position
    * HString.t (* Generated name for the obligation *)
    * LustreAst.expr) (* Obligation expression, for display *)
    list;
  (* Proof obligations that the index of a user-written array read or element
     update is within the bounds of the array *)
  array_bounds_obligations: (Lib.position
    * HString.t (* Generated name for the obligation *)
    * LustreAst.expr) (* Obligation expression, for display *)
    list;
  empty_maps: (HString.t * LustreAst.lustre_type * LustreAst.lustre_type) list;
  empty_sets: (HString.t * LustreAst.lustre_type) list;
  map_element_updates: (HString.t * 
    LustreAst.expr * 
    LustreAst.expr * 
    LustreAst.expr * 
    HString.t *
    LustreAst.lustre_type * 
    LustreAst.lustre_type) list;
  map_subtractions: (HString.t *
    LustreAst.expr *
    LustreAst.expr *
    HString.t *
    LustreAst.lustre_type *
    LustreAst.lustre_type) list;
  set_insertions: (HString.t *
    LustreAst.expr * 
    LustreAst.expr * 
    HString.t *
    LustreAst.lustre_type) list;
  set_binops: (HString.t * 
    LustreAst.expr * 
    LustreAst.expr * 
    HString.t *
    LustreAst.binary_operator * 
    LustreAst.lustre_type) list;
  expanded_variables : StringSet.t;
  equations : equation list;
  nonvacuity_props: StringSet.t;
  clocked_call_ties:
    (HString.t * HString.t option * HString.t * HString.t) list;
  (* Tuples (tie, init_tie, t, x) where x is a when-block variable whose
     off-branch holds its previous value, t is the local bound to the output
     of the node call activated on the when-block guard, tie is a generated
     boolean local defined as (x = t), and init_tie, if any, is a generated
     boolean local defined as (x = init), where init is the initial value of x
     (see lustreDesugarIfBlocks.ml). *)
  array_literal_vars: StringSet.t;
  expr_source_map: LustreAst.expr StringMap.t;
  (* The expression a property was written as, by property name.

     [expr_source_map] is keyed by the variable an expression was
     abstracted to, and one variable serves every item that normalizes
     to the same expression -- so a reachability query for [P], which
     normalizes to [not P], shares its entry with any property or
     contract item written as [not P]. They ask about different things
     and cannot share one answer, so what a property was written as is
     kept apart, under a name that is its own. *)
  prop_source_map: LustreAst.expr StringMap.t;
  type_ascription_exprs: LustreAst.expr NodeId.Map.t;
  history_vars: HString.t StringMap.t;
  history_defs: (LustreAst.lustre_type * equation) StringMap.t;
  (* The type and the equation of each history variable, by name. A history
     variable is named after the variable it records, as renamed in the scope
     of its quantifier, so every property quantifying over the history of the
     same variable yields the same definition. They are kept apart from
     [locals] and [equations], and are declared once per node (see
     [LustreAstNormalizer.normalize_node]). *)
}

(* String constant used in lustreDesugarIfBlocks.ml and lustreDesugarFrameBlocks.ml
   that is used for if block oracle variable names. *)
let iboracle =  "iboracle"

(* String constant used for counter variables generated for instrumentation
   of reachability queries with timestep bounds. *)
let ctr_id = HString.mk_hstring "*counter"

(* Index of the equations of generated arrays. No identifier starts with '0',
   so it does not capture a variable of the right-hand side (see #1827) *)
let generated_index_id = HString.mk_hstring "0_idx"


(* String constant used in lustreNameCalls.ml as the suffix of the fresh local
   variables introduced to capture the discarded results of a call statement
   (e.g. 'double(n-1);'). Kept distinct from the 'calls' machinery used to
   abstract calls appearing inside larger expressions. *)
let discarded_output = "discard"

(* Whether a segment of a name is a numeral: the leading segment of the AST
   names of generated variables, which no identifier in the source can have *)
let is_numeral s = s <> "" && String.for_all (fun c -> '0' <= c && c <= '9') s

(* Checks if a variable name is the AST name '<n>_<suffix>' of a generated
   variable. The leading numeric segment, which no identifier in the source can
   have, keeps it apart from user names such as 'my_<suffix>'. *)
let is_generated_ast_name suffix var =
  match String.split_on_char '_' (HString.string_of_hstring var) with
  | [n; s] -> s = suffix && is_numeral n
  | _ -> false

(* Checks if a state variable name is the one of a generated variable
   '<n>_<suffix>' with no further index: [LustreNodeGen.mk_ident] turns the
   leading numeric segment into a trailing index, '<suffix>_<n>'.

   This form is not unique: a user variable named exactly '<suffix>_<n>' gets
   the same name. That collision is in [LustreNodeGen.mk_ident] itself and
   affects every generated name, not just this check (see issue #1734). *)
let is_generated_svar_name suffix var =
  match String.split_on_char '_' (HString.string_of_hstring var) with
  | [s; n] -> s = suffix && is_numeral n
  | _ -> false

(* Checks if a variable name is the AST name of an iboracle, '<n>_iboracle'
   (see lustreDesugarIfBlocks.ml), as opposed to a user name such as
   'my_iboracle', which a frame block must not replace with its stuttering
   value. *)
let var_is_iboracle = is_generated_ast_name iboracle

(* Checks if a variable name is the AST name of a discarded call-statement
   result, '<n>_discard' (see lustreNameCalls.ml), as opposed to a user name
   such as 'my_discard', which must be defined in every branch of an if
   block. *)
let var_is_discarded_output = is_generated_ast_name discarded_output

(* Checks if a state variable name is the one of a discarded call-statement
   result, 'discard_<n>'. Only lemmas are invoked in call statements, and the
   result of a lemma is a single value, so the name has no further index.
   See [is_generated_svar_name] for the collision with a user variable named
   exactly so. *)
let svar_is_discarded_output = is_generated_svar_name discarded_output

(* String constant used in lustreDesugarLast.ml as a segment of the fresh local
   variables introduced to desugar the 'last' operator (e.g. '0_glast_o'). The
   leading numeric segment guarantees the generated names cannot clash with
   user-written identifiers. These locals are invisible (Kind 2 generated). *)
let last_local = "glast"

(* String constant used in lustreDesugarIfBlocks.ml as the suffix of the fresh
   locals capturing the output of a node call in a when-block branch
   (e.g. '1_wbcall'). *)
let clocked_call_output = "wbcall"

(* String constant used in lustreDesugarIfBlocks.ml as the suffix of the fresh
   boolean locals stating that a when-block variable agrees with the output of
   the node call activated on the when-block guard (e.g. '2_wbtie'). *)
let clocked_call_tie = "wbtie"

(* String constant used in lustreRemoveMultAssign.ml as the suffix of the fresh
   boolean locals capturing an if/when-block guard that contains a node call
   (e.g. '3_bguard'). Node calls are instantiated per syntactic occurrence and
   the desugaring of blocks duplicates guards, so a guard with a
   nondeterministic call must be bound to a single local first. *)
let block_guard = "bguard"

(* String constant used in lustreGenNodes.ml as the suffix of the fresh locals a
   match block binds its scrutinee to (e.g. '4_mscrut'). Desugaring copies the
   scrutinee into every constructor tester and field projection, so one that
   calls a node must name a single instance of it. *)
let match_scrutinee = "mscrut"

(* Checks if a variable name is the AST name of a bound match block scrutinee,
   '<n>_mscrut', as opposed to a user name such as 'my_mscrut', which the
   passes below must not exempt from the checks a user variable must meet. *)
let var_is_match_scrutinee = is_generated_ast_name match_scrutinee

(* String constant used in lustreGenNodes.ml as the suffix of the fresh
   constants that hold the subtype obligation of a record or constructor
   expression met where an ascription is not allowed: '4_gsubtype' for one
   declared inside a node, '4_gsubtype_K' for a global one, where K is the
   declaration it comes from. *)
let const_subtype_check = "gsubtype"

(* Checks if a variable name is the AST name of a subtype-check constant,
   '<n>_gsubtype' or '<n>_gsubtype_<x>', as opposed to a user name such as
   'my_gsubtype'. *)
let var_is_const_subtype_check var =
  match String.split_on_char '_' (HString.string_of_hstring var) with
  | n :: segment :: _ -> is_numeral n && segment = const_subtype_check
  | [] | [_] -> false

(* The declaration a global subtype-check constant '<n>_gsubtype_<x>' carries
   the obligation of. A global constant becomes its own analysis target, so
   that analysis is reported under the name the user wrote. *)
let const_subtype_check_source var =
  match String.split_on_char '_' (HString.string_of_hstring var) with
  | n :: segment :: (_ :: _ as source) when is_numeral n && segment = const_subtype_check ->
    Some (HString.mk_hstring (String.concat "_" source))
  | _ -> None

(* String constant used in lustreDesugarArrayComprehensions.ml as the suffix of
   the fresh locals holding the value of an array comprehension
   (e.g. '4_gcomp'). *)
let array_comprehension = "gcomp"

(* Checks if a variable name is the AST name of the local of an array
   comprehension, '<n>_gcomp'. The name of its state variable, where
   [LustreNodeGen.mk_ident] has moved the number to an index ('gcomp_<n>'),
   does not match. *)
let var_is_array_comprehension = is_generated_ast_name array_comprehension

(* String constant used in lustreDesugarArrayComprehensions.ml as a segment of
   the fresh locals that carry the refinement-type obligation of a node-local
   constant defined by an array comprehension, whose declaration the inlining
   of that constant removes: '4_gcompck_C' for the constant C. These locals are
   read nowhere and invisible (Kind 2 generated). *)
let comprehension_const_check = "gcompck"

(* Checks if a variable name is the AST name of the local carrying the
   obligation of a constant defined by a comprehension, '<n>_gcompck_<x>', as
   opposed to a user name such as 'my_gcompck'. *)
let var_is_comprehension_const_check var =
  match String.split_on_char '_' (HString.string_of_hstring var) with
  | n :: segment :: _ -> is_numeral n && segment = comprehension_const_check
  | [] | [_] -> false

(* The constant a local '<n>_gcompck_<x>' carries the obligation of, to report
   that obligation over the name the user wrote rather than the generated one. *)
let comprehension_const_check_source var =
  match String.split_on_char '_' (HString.string_of_hstring var) with
  | n :: segment :: (_ :: _ as source)
    when is_numeral n && segment = comprehension_const_check ->
    Some (HString.mk_hstring (String.concat "_" source))
  | _ -> None

(* Checks if a variable name is the AST name of a 'last'-operator local,
   '<n>_glast_<x>' or '<n>_glast_init_<x>' (see lustreDesugarLast.ml). The
   leading numeric segment keeps it apart from user names such as 'my_glast':
   such a variable must keep its refinement-type obligations and be shown in
   counterexamples. The name of its state variable, where
   [LustreNodeGen.mk_ident] has moved the number to an index ('glast_<x>_<n>'),
   does not match: a caller with a state variable must use its AST name. *)
let var_is_last_local var =
  match String.split_on_char '_' (HString.string_of_hstring var) with
  | n :: segment :: _ :: _ -> segment = last_local && is_numeral n
  | _ -> false

let union_keys key id1 id2 = match key, id1, id2 with
  | _, None, None -> None
  | _, (Some v), None -> Some v
  | _, None, (Some v) -> Some v
  (* Identifiers are guaranteed to be unique making this branch impossible *)
  | _, (Some _), (Some _) -> assert false


(* Two definitions of the same history variable record the same variable, so
   they must be equal up to positions. The contract scope is not compared: it
   only resolves mode references, which a history equation has none of. *)
let union_history_defs _ ((ty1, (qv1, _, lhs1, rhs1, src1)) as def) (ty2, (qv2, _, lhs2, rhs2, src2)) =
  let equal = function Ok b -> b | Error () -> false in
  let typed_ident_equal (_, id1, ty1) (_, id2, ty2) =
    HString.equal id1 id2 && equal (AH.syn_type_equal None ty1 ty2)
  in
  let lhs_equal lhs1 lhs2 =
    match lhs1, lhs2 with
    | LustreAst.StructDef (_, [LustreAst.ArrayDef (_, id1, is1)]),
      LustreAst.StructDef (_, [LustreAst.ArrayDef (_, id2, is2)]) ->
      HString.equal id1 id2 && List.equal HString.equal is1 is2
    | _ -> false
  in
  assert (
    equal (AH.syn_type_equal None ty1 ty2)
    && List.equal typed_ident_equal qv1 qv2
    && lhs_equal lhs1 lhs2
    && equal (AH.syn_expr_equal None rhs1 rhs2)
    && src1 = None && src2 = None
  );
  Some def

let union ids1 ids2 = {
    locals = StringMap.merge union_keys ids1.locals ids2.locals;
    free_constants = ids1.free_constants @ ids2.free_constants;
    node_args = ids1.node_args @ ids2.node_args;
    oracles = ids1.oracles @ ids2.oracles;
    ib_oracles = ids1.ib_oracles @ ids2.ib_oracles;
    calls = ids1.calls @ ids2.calls;
    call_instances = StringMap.union (fun _ l _ -> Some l)
      ids1.call_instances ids2.call_instances;
    qcalls = ids1.qcalls @ ids2.qcalls;
    contract_calls = StringMap.merge union_keys
      ids1.contract_calls ids2.contract_calls;
    refinement_type_constraints = ids1.refinement_type_constraints @ ids2.refinement_type_constraints;
    selector_obligations = ids1.selector_obligations @ ids2.selector_obligations;
    array_bounds_obligations =
      ids1.array_bounds_obligations @ ids2.array_bounds_obligations;
    empty_maps = ids1.empty_maps @ ids2.empty_maps;
    empty_sets = ids1.empty_sets @ ids2.empty_sets;
    map_element_updates = ids1.map_element_updates @ ids2.map_element_updates;
    map_subtractions = ids1.map_subtractions @ ids2.map_subtractions;
    set_binops = ids1.set_binops @ ids2.set_binops;
    set_insertions = ids1.set_insertions @ ids2.set_insertions;
    expanded_variables = StringSet.union ids1.expanded_variables ids2.expanded_variables;
    equations = ids1.equations @ ids2.equations;
    nonvacuity_props = StringSet.union ids1.nonvacuity_props ids2.nonvacuity_props;
    clocked_call_ties = ids1.clocked_call_ties @ ids2.clocked_call_ties;
    array_literal_vars = StringSet.union ids1.array_literal_vars ids2.array_literal_vars;
    expr_source_map = StringMap.union (fun _ src _ -> Some src) ids1.expr_source_map ids2.expr_source_map;
    prop_source_map = StringMap.union (fun _ src _ -> Some src) ids1.prop_source_map ids2.prop_source_map;
    type_ascription_exprs = NodeId.Map.union (fun _ expr _ -> Some expr) ids1.type_ascription_exprs ids2.type_ascription_exprs;
    history_vars = StringMap.union (fun _ h_sv _ -> Some h_sv) ids1.history_vars ids2.history_vars;
    history_defs = StringMap.union union_history_defs ids1.history_defs ids2.history_defs
  }

(* Same as union_keys, but we don't assume that identifiers are unique *)
let union_keys2 key id1 id2 = match key, id1, id2 with
  | _, None, None -> None
  | _, (Some v), None -> Some v
  | _, None, (Some v) -> Some v
  | _, (Some a), (Some b) -> Some (union a b)
  
let empty () = {
  locals = StringMap.empty;
  free_constants = [];
  node_args = [];
  oracles = [];
  ib_oracles = [];
  calls = [];
  call_instances = StringMap.empty;
  qcalls = [];
  contract_calls = StringMap.empty;
  refinement_type_constraints = [];
  selector_obligations = [];
  array_bounds_obligations = [];
  empty_maps = [];
  empty_sets = [];
  map_element_updates = [];
  map_subtractions = [];
  set_binops = [];
  set_insertions = [];
  expanded_variables = StringSet.empty;
  equations = [];
  nonvacuity_props = StringSet.empty;
  clocked_call_ties = [];
  array_literal_vars = StringSet.empty;
  expr_source_map = StringMap.empty;
  prop_source_map = StringMap.empty;
  type_ascription_exprs = NodeId.Map.empty;
  history_vars = StringMap.empty;
  history_defs = StringMap.empty;
}
