(* This file is part of the Kind 2 model checker.

   Copyright (c) 2020 by the Board of Trustees of the University of Iowa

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
(** Functions for type checking surface syntax [LustreAst]
    
    @author Apoorv Ingle *)

module LA = LustreAst
open TypeCheckerContext

(* The kind of declaration a datatype constructor name was found to clash with *)
type clashing_decl = ClashNode | ClashFunction | ClashFormalParameter
  | ClashPatternBinder | ClashLocalVariable | ClashGhostVariable | ClashMode

type error_kind = Unknown of string
  | Impossible of string
  | UnboundIdentifier of HString.t
  | UnboundModeReference of HString.t
  | UnboundNodeName of HString.t
  | NotAFieldOfRecord of HString.t
  | AssumptionOnCurrentOutput of HString.t
  | NoValueForRecordField of HString.t
  | IlltypedFieldProjection of tc_type
  | TupleIndexOutOfBounds of Numeral.t * tc_type
  | IlltypedTupleProjection of tc_type
  | NonConcreteTupleProjection of LA.expr 
  | UnequalIteBranchTypes of tc_type * tc_type
  | ExpectedBooleanExpression of tc_type
  | ExpectedIntegerExpression of tc_type
  | Unsupported of string
  | UnequalArrayExpressionType
  | TypeMismatchOfRecordLabel of HString.t * tc_type * tc_type
  | IlltypedUpdateWithLabel of tc_type
  | IlltypedUpdateWithIndex of tc_type
  | IlltypedUpdate of tc_type
  | ExpectedLabel of LA.expr
  | ExpectedIntegerLiteral of LA.expr
  | IlltypedArraySlice of tc_type
  | ExpectedIntegerTypeForSlice
  | IlltypedIndexAccess of tc_type
  | IlltypedMapIndex of tc_type * tc_type
  | ExpectedIntegerTypeForArrayIndex of tc_type
  | IlltypedArrayConcat of bool * tc_type * tc_type option
  | IlltypedArrow of tc_type * tc_type
  | IlltypedFby of tc_type * tc_type
  | IlltypedCall of tc_type * tc_type
  | IlltypedRecord of tc_type * tc_type
  | ExpectedFunctionType of tc_type
  | IlltypedIdentifier of HString.t * tc_type * tc_type
  | UnificationFailed of tc_type * tc_type
  | ExpectedType of tc_type * tc_type
  | EmptyArrayExpression
  | ExpectedArrayType of tc_type
  | MismatchedNodeType of HString.t * tc_type * tc_type
  | IlltypedBitNot of tc_type
  | IlltypedUnaryMinus of tc_type
  | ExpectedIntegerTypes of tc_type * tc_type
  | ExpectedNumberOrSetTypes of tc_type * tc_type
  | ExpectedMachineIntegerTypes of tc_type * tc_type
  | ExpectedUnsignedMachineIntegerTypes of tc_type * tc_type
  | ExpectedMachineIntegerType of tc_type
  | ExpectedBitShiftConstantOfSameWidth of tc_type
  | ExpectedBitShiftMachineIntegerType of tc_type
  | InvalidConversion of tc_type * tc_type
  | NodeArgumentOnLHS of HString.t
  | MismatchOfEquationType of LA.struct_item list option * tc_type
  | DisallowedReassignment of ty_set
  | AssumptionMustBeInputOrOutput of HString.t
  | Redeclaration of HString.t
  | ExpectedConstant of string * string
  | UndeclaredType of HString.t
  | EmptySubrange of int * int
  | SubrangeArgumentMustBeConstantInteger of LA.expr
  | IntervalMustHaveBound
  | ExpectedRecordType of tc_type
  | UnsupportedQuantifiedVariable of HString.t
  | InvalidPolymorphicCall of HString.t
  | InvalidExtractUpperBound of int * int
  | InvalidExtractLowerBound of int * int
  | UnsupportedMapType of tc_type
  | ExpectedMapSetType of tc_type
  | CallRequiresExplicitAnnotation of HString.t
  | TempOperatorInFuncInterface of NodeId.t 
  | TempOperatorInFuncTypeAscription 
  | NoIndexAccessInArrayLength of tc_type
  | NestedTypeTemporal of LustreAst.lustre_type
  | NestedTypeNodeCall of LustreAst.lustre_type
  | UnboundConstructor of HString.t
  | ConstructorArityMismatch of HString.t * int * int
  | MatchScrutineeNotADT of tc_type
  | UnequalMatchArmTypes of tc_type * tc_type
  | DuplicateConstructor of HString.t * HString.t * HString.t
  | DuplicateConstructorInType of HString.t * HString.t
  | ConstructorNameClashWithConst of HString.t * HString.t
  | ConstructorNameClashWithNode of HString.t * HString.t * clashing_decl
  | NonWellFoundedDatatype of HString.t
  | InvalidDecreasesType of tc_type
  | ADTInLexicographicDecreases of tc_type
  | NonRecursiveADTDecreases of tc_type
  | NonInputInADTDecreasesMeasure of HString.t
  | UnsupportedRecursiveAdtField of HString.t * HString.t
  | NonUniformRecursiveDatatype of HString.t * HString.t
  | MutuallyRecursiveDatatypes of HString.t * HString.t
  | UnsupportedRefinementInRecursiveAdtField of HString.t * HString.t
  | UnsupportedRefinementInRecursiveAdtInstantiation of HString.t
  | DuplicateFieldName of HString.t * HString.t * HString.t
  | DuplicateFieldNameInCtor of HString.t * HString.t
  | NotAFieldOfADT of HString.t

type error = [
  | `LustreTypeCheckerError of Lib.position * error_kind
  | `LustreAstInlineConstantsError of Lib.position * LustreAstInlineConstants.error_kind
]

type warning_kind =
  | UnusedBoundVariableWarning of HString.t

type warning = [
  | `LustreTypeCheckerWarning of Lib.position * warning_kind
]

val warning_message : warning_kind -> string

val error_if_lus_strict: warning_kind -> bool

val error_message: error_kind -> string

val type_error: Lib.position -> error_kind -> ('a, [> error]) result 
(** [type_error] returns an [Error] of [tc_result] *)
     
val type_check_infer_globals: tc_context -> LA.t -> (LA.t * tc_context * [> warning] list, [> error]) result  
(** Typechecks the toplevel globals i.e. constant decls and type decls. It returns 
    a [Ok (tc_context)] if it succeeds or and [Error of String] if the typechecker fails *)

val type_check_infer_nodes_and_contracts: tc_context -> LA.t -> (tc_context * LA.t * [> warning] list, [> error]) result
(** Typechecks and infers type for the nodes and contracts. It returns
    a [Ok (tc_context)] if it succeeds or and [Error of String] if the typechecker fails *)

val tc_ctx_of_contract: ?ignore_modes:bool -> tc_context -> source -> NI.t -> LA.contract -> (LA.contract * tc_context * [> warning ] list, [> error ]) result 

val extract_exports: NI.t ->
  tc_context ->
  LA.contract ->
  (tc_context * [> warning] list, [> error ]) result

val add_ty_params_node_ctx :
  tc_context ->
  NI.t ->
  HString.t list ->
  tc_context

val add_io_node_ctx :
  tc_context ->
  NI.t ->
  HString.t list ->
  LA.const_clocked_typed_decl list ->
  LA.clocked_typed_decl list ->
  tc_context

val add_local_node_ctx :
  tc_context ->
  LA.node_local_decl list ->
  tc_context

val add_full_node_ctx :
  tc_context ->
  NI.t ->
  HString.t list ->
  LA.const_clocked_typed_decl list ->
  LA.clocked_typed_decl list ->
  LA.node_local_decl list ->
  tc_context

val instantiate_type_variables : 
  tc_context -> 
  Lib.position -> 
  NI.t -> 
  tc_type -> 
  tc_type list -> 
  (tc_type, [> error ]) result

val instantiate_type_variables_expr: 
  tc_context -> 
  NI.t -> 
  tc_type list -> 
  LA.expr -> 
  (LA.expr, [> error ]) result
  
val build_node_fun_ty : Lib.position ->
  tc_context ->
  NI.t ->
  HString.t list ->
  LA.const_clocked_typed_decl list ->
  LA.clocked_typed_decl list ->
  (tc_type * LA.const_clocked_typed_decl list * LA.clocked_typed_decl list
   * [> warning ] list, [> error ]) result

val expand_type_syn_reftype : ?expand_history:bool ->
  tc_context ->
  tc_type ->
  ( tc_type,
    [> error] )
  result

val expand_type_syn_reftype_history : 
  tc_context ->
  tc_type ->
  ( tc_type,
    [> error] )
  result

val infer_type_expr: tc_context -> NI.t option -> LA.expr -> (tc_type * LA.expr * [> warning] list, [> error]) result
(** Infer type of Lustre expression given a typing context *)

val non_constant_subexpr: tc_context -> LA.expr -> (Lib.position * string) option
(** The position of the first subexpression of the given expression that a
    constant expression cannot hold, with a description of it *)

val set_binop_infinite : LA.binary_operator -> bool -> bool -> bool
(** Whether the result of the set operation (union, intersection or
    difference) on sets, possibly infinite as the Booleans say, is: a union
    is finite when both operands are, an intersection when one is, a
    difference when its left operand is. *)

val reset_finite_risk : unit -> unit
(** Forget the set and map types and the calls recorded by the type checker
    for [finite_risk_types]; done before an input is checked. *)

val finite_risk_types : tc_context -> LA.lustre_type list
(** The set and map types, expanded to base types, whose containers a
    quantifier may observe to be infinite in the array encoding: those of
    elements (keys) of an infinite type used in the body of a quantifier,
    or in a node or function reachable from a call made in one. A
    counterexample in which none of them occurs only tests the membership
    of finitely many elements, and holds of finite containers too. *)

val bind_pattern_ty: tc_context -> tc_type -> LA.pattern
  -> (tc_context * LA.pattern, [> error]) result
(** Resolve a match pattern against the type it matches, returning the context
    the arm's body is checked in and the pattern with each nullary-constructor
    variable pattern resolved to a constructor pattern *)

val desugar_generic_index: tc_context -> NI.t option -> LA.expr -> LA.label_or_index -> (LA.label_or_index, [> error]) result
(** Convert the GenericIndex to one of the other indices based on type information *)

val eq_lustre_type : tc_context -> LA.lustre_type -> LA.lustre_type -> (bool, [> error]) result
(** Check if two lustre types are equal *)

val tc_ctx_of_contract_node_decl: Lib.position -> tc_context
  -> LA.contract_node_decl
  -> (LA.contract_node_decl * tc_context * [> warning] list, [> error]) result

val tc_ctx_of_node_decl: Lib.position -> tc_context -> LA.node_decl -> bool
  -> (LA.node_decl * tc_context * [> warning] list, [> error]) result


val expr_contains_set_binop: tc_context -> NI.t option -> LA.expr -> bool 
(** `expr_contains_set_binop e` returns true iff `e` contains set equality, set union or set intersection *)

(* 
   Local Variables:
   compile-command: "make -k -C .."
   indent-tabs-mode: nil
   End: 
*)
                                
