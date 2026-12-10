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

type source =
  | Local
  | Input
  | Output
  | Ghost
  | ClockedOutput of LustreAst.expr
  (** Output of an equation pulled out of a when-block branch; the expression is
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
  (** Tuples [(tie, init_tie, t, x)] where [x] is a when-block variable whose
      off-branch holds its previous value, [t] is the local bound to the
      output of the node call activated on the when-block guard, [tie] is a
      generated boolean local defined as [x = t], and [init_tie], if any, is a
      generated boolean local defined as [x = init], where [init] is the
      initial value of [x]. Used to generate candidate invariants tying the
      held variable to the (frozen) call output. *)
  array_literal_vars: StringSet.t; (* Variables equal to an array literal *)
  expr_source_map: LustreAst.expr StringMap.t;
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
val iboracle : string

(* String constant used for counter variables generated for instrumentation
of reachability queries with timestep bounds. *)
val ctr_id : HString.t

(** Index of the equations of generated arrays, which cannot capture a
    variable of their right-hand side *)
val generated_index_id : HString.t

(** Checks if a variable name is the AST name of an iboracle, ['<n>_iboracle'] *)
val var_is_iboracle: HString.t -> bool

(* String constant used as the suffix of fresh locals capturing the discarded
   results of a call statement (see lustreNameCalls.ml). *)
val discarded_output : string

(** Suffix of the fresh constants holding the subtype obligation of a record or
    constructor expression met where an ascription is not allowed *)
val const_subtype_check : string

(** Checks if a variable name is the AST name of a subtype-check constant,
    ['<n>_gsubtype'] or ['<n>_gsubtype_<x>'] *)
val var_is_const_subtype_check : HString.t -> bool

(** The declaration a global subtype-check constant ['<n>_gsubtype_<x>'] carries
    the obligation of, for reporting its analysis under a name the user wrote *)
val const_subtype_check_source : HString.t -> HString.t option

(** Suffix of the fresh locals holding the value of an array comprehension *)
val array_comprehension : string

(** Checks if a variable name is the AST name of the local of an array
    comprehension, ['<n>_gcomp'] *)
val var_is_array_comprehension: HString.t -> bool

(** Segment of the fresh locals that carry the refinement-type obligation of a
    node-local constant defined by an array comprehension *)
val comprehension_const_check : string

(** Checks if a variable name is the AST name of the local carrying the
    obligation of a constant defined by a comprehension, ['<n>_gcompck_<x>'] *)
val var_is_comprehension_const_check : HString.t -> bool

(** The constant a local ['<n>_gcompck_<x>'] carries the obligation of, for
    reporting that obligation over the name the user wrote *)
val comprehension_const_check_source : HString.t -> HString.t option

(** Checks if a variable name is the AST name of a discarded call-statement
    result, ['<n>_discard'] *)
val var_is_discarded_output: HString.t -> bool

(** Checks if a state variable name is the one of a discarded call-statement
    result, ['discard_<n>'] *)
val svar_is_discarded_output: HString.t -> bool

(* String constant used as a segment of fresh locals introduced to desugar the
   'last' operator (see lustreDesugarLast.ml). *)
val last_local : string

(** Checks if a variable name is the AST name of a 'last'-operator local,
    ['<n>_glast_<x>'] or ['<n>_glast_init_<x>']. A state variable name, where
    the number is moved to an index, does not match. *)
val var_is_last_local: HString.t -> bool

(* String constant used as the suffix of fresh locals capturing the output of
   a node call in a when-block branch (see lustreDesugarIfBlocks.ml). *)
val clocked_call_output : string

(* String constant used as the suffix of the fresh boolean locals stating that
   a when-block variable agrees with the output of the node call activated on
   the when-block guard (see lustreDesugarIfBlocks.ml). *)
val clocked_call_tie : string

(* String constant used as the suffix of the fresh locals a match block binds
   its scrutinee to (see lustreGenNodes.ml). *)
val match_scrutinee : string

(** Checks if a variable name is the AST name of a bound match block scrutinee,
    ['<n>_mscrut'], as opposed to a user name such as ['my_mscrut'] *)
val var_is_match_scrutinee: HString.t -> bool

(* String constant used as the suffix of the fresh boolean locals capturing an
   if/when-block guard that contains a node call
   (see lustreRemoveMultAssign.ml). *)
val block_guard : string

val empty : unit -> t

val union : t -> t -> t

val union_keys : 'a -> 'b option -> 'b option -> 'b option

val union_keys2 : 'a -> t option -> t option -> t option
