(* This file is part of the Kind 2 model checker.

   Copyright (c) 2021 by the Board of Trustees of the University of Iowa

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
(** Check various syntactic properties that do not depend on type information
  
  @author Andrew Marmaduke *)

module LA = LustreAst

type error_kind = Unknown of string
  | UndefinedLocal of HString.t
  | DuplicateLocal of HString.t * Lib.position
  | DuplicateOutput of HString.t * Lib.position
  | UndefinedOutput of HString.t 
  | DuplicateProperty of HString.t
  | InvalidPropertyName of HString.t
  | UndefinedNode of HString.t
  | UndefinedContract of HString.t
  | DanglingIdentifier of HString.t
  | QuantifiedVariableInPre of string * HString.t
  | QuantifiedVariableInNodeArgument of HString.t * HString.t
  | QuantifiedPatternVariableInNodeArgument of HString.t * HString.t * HString.t
  | SymbolicArrayIndexInNodeArgument of HString.t * HString.t
  | ArrayIndexRangeTooLargeInNodeArgument of HString.t * HString.t
  | SymbolicArrayIndexInRestart of HString.t
  | QuantifiedVariableInLazyGuardedNodeCall of HString.t * HString.t
  | SymbolicArrayIndexInLazyGuardedNodeCall of HString.t * HString.t
  | QuantifiedVariableInLazyGuardedTemporalBranch of HString.t
  | SymbolicArrayIndexInLazyGuardedTemporalBranch of HString.t
  | SymbolicArrayIndexInTemporalBranch of HString.t
  | QuantifiedPatternVariableInTemporalBranch of HString.t * HString.t
  | QuantifiedVariableInTypeAscription of HString.t 
  | SymbolicArrayIndexInTypeAscription of HString.t 
  | QuantifiedVariableInAnyOp of HString.t * string
  | QuantifiedPatternVariableInAnyOp of HString.t * HString.t * string
  | IllegalNodeCall of (HString.t * string)
  | IllegalAnyOp of string
  | NodeCallInConstant of HString.t
  | NodeCallInGlobalTypeDecl of HString.t
  | IllegalTemporalOperator of string * string
  | IllegalImportOfContractWithNodeCall of HString.t
  | UnsupportedClockedInputOrOutput
  | UnsupportedClockedLocal of HString.t
  | UnsupportedExpression of LustreAst.expr
  | IllegalInRestartBlock of string
  | IllegalRestartBlock of string
  | UnsupportedParametricDeclaration
  | UnsupportedAssignment
  | MissingComprehensionSize of HString.t
  | UnboundedComprehensionIndex of HString.t
  | DuplicateComprehensionIndex of HString.t
  | ComprehensionSizeMentionsIndex of HString.t * HString.t
  | BooleanComprehensionSize of HString.t * LustreAst.expr
  | ArrayDefinition of HString.t * HString.t list * LustreAst.expr list option
  | AssumptionVariablesInContractNode
  | MisplacedVarInFrameBlock of LustreAst.ident
  | MisplacedAssertInFrameBlock
  | OpaqueWithoutContract of LustreAst.ident
  | LemmaWithoutContract of LustreAst.ident
  | TransparentWithoutBody of LustreAst.ident
  | IllegalHistoryVar of LustreAst.ident
  | InductiveVarsWithArrayConstr of LustreAst.expr
  | DuplicatePatternVariable of HString.t
  | AssignmentToPatternVariable of HString.t
  | MissingDecreasesClause of HString.t
  | IllegalDecreasesMeasure of HString.t
  | CallInDecreasesMeasure of HString.t
  | OperatorInDecreasesMeasure of string
  | UnsupportedDecreasesMeasure
  | MultipleDecreasesClauses of HString.t
  | DecreasesClauseInContractNodeDecl of HString.t
  | MisplacedDecreasesClause of HString.t
  | DecreasesClauseInLemmaWithoutBody of HString.t
  | MisplacedAuto
  | LemmaCallOutsideCallStatement of HString.t
  | CallStatementCallsNonLemma of HString.t
  | InvalidUnderscore 

type error = [
  | `LustreSyntaxChecksError of Lib.position * error_kind
]

val error_message : error_kind -> string

type warning_kind =
  | UnusedBoundVariableWarning of HString.t

type warning = [
  | `LustreSyntaxChecksWarning of Lib.position * warning_kind
]

val warning_message : warning_kind -> string

val error_if_lus_strict: warning_kind -> bool

val syntax_check : LA.t -> (([> warning] list * LA.t), [> error]) result

(** [no_quant_vars_in_calls_to_non_inlinable_funcs tc_ctx inlinable_funcs
    uf_callable_funcs ast] checks that no quantified variable is in an
    argument of a call to a node or function that is neither in
    [inlinable_funcs] nor in [uf_callable_funcs], the recursive functions a
    call applied to quantified variables is compiled to an application of
    (see {!LustreUserFunctions.uf_callable_functions}). Both sets are those
    the normalizer is given. It reports no warnings: those of the checks it
    reruns were reported by {!syntax_check}. *)
val no_quant_vars_in_calls_to_non_inlinable_funcs :
  TypeCheckerContext.tc_context -> NodeId.Set.t -> NodeId.Set.t -> LA.t ->
  (unit, [> error]) result
