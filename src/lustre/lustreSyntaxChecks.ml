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
module LAH = LustreAstHelpers
module H = HString
module NI = NodeId
module Ctx = TypeCheckerContext
module LUF = LustreUserFunctions

exception Cycle (* Exception raised locally when a cycle in contract imports is detected *)

module StringSet = Set.Make(
  struct
    let compare = HString.compare
    type t = HString.t
  end)

module StringMap = Map.Make(
  struct
    let compare = HString.compare
    type t = HString.t
  end)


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

let error_message kind = match kind with
  | Unknown s -> s
  | UndefinedLocal id -> "Local variable '"
    ^ HString.string_of_hstring id ^ "' is not defined via an equation or frame block"
  | DuplicateLocal (id, pos) -> "Local variable '"
    ^ HString.string_of_hstring id ^ "' has already been defined at position " ^ 
     (Lib.string_of_t Lib.pp_print_position pos) 
  | DuplicateOutput (id, pos) -> "Output variable '"
    ^ HString.string_of_hstring id ^ "' has already been defined at position " ^
    (Lib.string_of_t Lib.pp_print_position pos) 
  | UndefinedOutput id -> "Output variable '"
    ^ HString.string_of_hstring id ^ "' is not defined via an equation or frame block"
  | DuplicateProperty id -> "Property '"
  ^ HString.string_of_hstring id ^ "' has more than one definition"
  | InvalidPropertyName id -> "Property name '"
  ^ HString.string_of_hstring id ^ "' contains forbidden characters. Property names cannot contain '[' or ']'."
  | UndefinedNode id -> "Node or function '"
    ^ HString.string_of_hstring id ^ "' is undefined"
  | UndefinedContract id -> "Contract '"
    ^ HString.string_of_hstring id ^ "' is undefined"
  | DanglingIdentifier id -> "Unknown identifier '"
    ^ HString.string_of_hstring id ^ "'"
  | QuantifiedVariableInPre (op, var) -> "Quantified variable '"
    ^ HString.string_of_hstring var ^ "' is not allowed in an argument to " ^ op ^ " operator"
  | QuantifiedVariableInNodeArgument (var, node) -> "Quantified variable or refinement type bound variable '"
    ^ HString.string_of_hstring var ^ "' is not allowed in an argument of a call to node or non-inlinable function '"
    ^ HString.string_of_hstring node ^ "'"
  | SymbolicArrayIndexInNodeArgument (idx, node) -> "Symbolic array index '"
    ^ HString.string_of_hstring idx ^ "' is not allowed in an argument of a call to node or non-inlinable function '"
    ^ HString.string_of_hstring node ^ "'"
  | ArrayIndexRangeTooLargeInNodeArgument (idx, size) -> "Array index '"
    ^ HString.string_of_hstring idx ^ "' ranges over a dimension of size "
    ^ HString.string_of_hstring size ^ ", too large for the node calls it is "
    ^ "an argument of to be expanded into one instance per index"
  | QuantifiedPatternVariableInNodeArgument (var, q, node) -> "Pattern variable '"
    ^ HString.string_of_hstring var ^ "', bound by matching an expression that depends on quantified variable '"
    ^ HString.string_of_hstring q ^ "', is not allowed in an argument of a call to node or non-inlinable function '"
    ^ HString.string_of_hstring node ^ "'"
  | SymbolicArrayIndexInRestart idx -> "Symbolic array index '"
    ^ HString.string_of_hstring idx ^ "' is not allowed under a restart"
  | QuantifiedVariableInLazyGuardedNodeCall (var, node) -> "Quantified variable or refinement type bound variable '"
    ^ HString.string_of_hstring var ^ "' appears in a condition of a lazy branch guard that changes over time, so calling node '"
    ^ HString.string_of_hstring node ^ "' in that branch is not allowed"
  | SymbolicArrayIndexInLazyGuardedNodeCall (idx, node) -> "Symbolic array index '"
    ^ HString.string_of_hstring idx ^ "' appears in a lazy branch guard, so calling non-inlinable function '"
    ^ HString.string_of_hstring node ^ "' in that branch is not allowed"
  | QuantifiedVariableInLazyGuardedTemporalBranch var -> "Quantified variable or refinement type bound variable '"
    ^ HString.string_of_hstring var ^ "' appears in a condition of a lazy branch guard that changes over time, so a temporal operator in that branch is not allowed"
  | SymbolicArrayIndexInLazyGuardedTemporalBranch idx -> "Symbolic array index '"
    ^ HString.string_of_hstring idx ^ "' appears in a lazy branch guard, so a temporal operator in that branch is not allowed"
  | SymbolicArrayIndexInTemporalBranch idx -> "Symbolic array index '"
    ^ HString.string_of_hstring idx ^ "' is not allowed in a branch of a lazy construct that uses a temporal operator"
  | QuantifiedPatternVariableInTemporalBranch (var, q) -> "Pattern variable '"
    ^ HString.string_of_hstring var ^ "', bound by matching an expression that depends on quantified variable '"
    ^ HString.string_of_hstring q ^ "', is not allowed in a branch of a lazy construct that uses a temporal operator"
  | QuantifiedVariableInTypeAscription var -> "Quantified variable '"
    ^ HString.string_of_hstring var ^ "' is not allowed in type ascription with type that contains temporal operators or non-inlinable node or function calls"
  | SymbolicArrayIndexInTypeAscription idx -> "Symbolic array index '"
    ^ HString.string_of_hstring idx ^ "' is not allowed in type ascription with type that contains temporal operators or non-inlinable node or function calls"
  | QuantifiedVariableInAnyOp (var, op) -> "Quantified variable '"
    ^ HString.string_of_hstring var ^ "' is not allowed in the type or predicate of " ^ op ^ " operator"
  | QuantifiedPatternVariableInAnyOp (var, q, op) -> "Pattern variable '"
    ^ HString.string_of_hstring var ^ "', bound by matching an expression that depends on quantified variable '"
    ^ HString.string_of_hstring q ^ "', is not allowed in the type or predicate of " ^ op ^ " operator"
  | IllegalNodeCall (node, variant) -> "Illegal call to node '"
    ^ HString.string_of_hstring node ^ "', " ^ variant ^ " can only include calls to other functions, not nodes"
  | IllegalAnyOp variant -> "Illegal `any` operator; "
    ^ variant ^ " cannot contain `any` operators. Maybe you meant to use `choose`?"
  | NodeCallInConstant id -> "Illegal node call, restart, 'any'/'choose' operator, or type ascription in definition of constant '" ^ HString.string_of_hstring id ^ "'"
  | NodeCallInGlobalTypeDecl id -> "Illegal node call, 'any'/'choose' operator, or type ascription in definition of global type '" ^ HString.string_of_hstring id ^ "'"
  | IllegalTemporalOperator (kind, variant) -> "Illegal " ^ kind ^ " in expression, " ^ variant ^ " cannot have state"
  | IllegalImportOfContractWithNodeCall contract -> "Illegal import of contract '"
    ^ HString.string_of_hstring contract ^ "'. Functions can only be specified by contracts \
    without node calls, restarts, or 'any' operators"
  | UnsupportedClockedInputOrOutput -> "Clocked inputs or outputs are not supported"
  | UnsupportedClockedLocal id -> "Clocked node local variable not supported for '" ^ HString.string_of_hstring id ^ "'"
  | UnsupportedExpression e -> "The expression '" ^ LA.string_of_expr e ^ "' is not supported"
  | IllegalInRestartBlock what -> what ^ " are not allowed in a restart block"
  | IllegalRestartBlock variant -> "Illegal restart block, " ^ variant ^ " cannot have state"
  | UnsupportedParametricDeclaration -> "Parametric nodes and functions are not supported"
  | UnsupportedAssignment -> "Assignment not supported"
  | MissingComprehensionSize i -> "The index '" ^ HString.string_of_hstring i
    ^ "' of an array comprehension has no size: an array comprehension is"
    ^ " followed by one size per index, the innermost index first, as in"
    ^ " '(e foreach i, j)^m^n' for an array of n arrays of size m, or each"
    ^ " index is bounded by its size, as in '(e foreach i < n, j < m)'"
  | UnboundedComprehensionIndex i -> "The index '" ^ HString.string_of_hstring i
    ^ "' of an array comprehension has no bound, unlike the other indices: the"
    ^ " indices of a comprehension are all bounded by their sizes, as in"
    ^ " '(e foreach i < m, j < n)', or the sizes all follow the comprehension,"
    ^ " as in '(e foreach i, j)^n^m'"
  | DuplicateComprehensionIndex i -> "The index '" ^ HString.string_of_hstring i
    ^ "' appears more than once in the same array comprehension"
  | ComprehensionSizeMentionsIndex (i, j) -> "The size of the index '"
    ^ HString.string_of_hstring i ^ "' of an array comprehension mentions the"
    ^ " index '" ^ HString.string_of_hstring j ^ "' of the same comprehension: the"
    ^ " sizes of a comprehension are constant, and the indices are not in"
    ^ " scope in them"
  | BooleanComprehensionSize (i, n) -> "The size of the index '"
    ^ HString.string_of_hstring i ^ "' of an array comprehension, '"
    ^ LA.string_of_expr n ^ "', is not an integer: the bound of an index extends"
    ^ " to the next ',' or ')' of the comprehension"
  | ArrayDefinition (id, inds, sizes) ->
    let id = HString.string_of_hstring id in
    let inds = String.concat ", " (List.map HString.string_of_hstring inds) in
    let sizes, note = match sizes with
      | Some sizes ->
        String.concat "" (List.map (fun n -> "^" ^ LA.string_of_expr n) sizes), ""
      | None -> "^...", ", with one size per index variable, the innermost first"
    in
    "The element-wise definition of the array '" ^ id ^ "' is not supported:"
    ^ " define the array with an array comprehension instead, as in '"
    ^ id ^ " = (e foreach " ^ inds ^ ")" ^ sizes ^ "'" ^ note
  | AssumptionVariablesInContractNode -> "Assumption variables not supported in contract nodes"
  | MisplacedVarInFrameBlock id -> "Variable '" ^ HString.string_of_hstring id ^ "' is defined in the frame block but not declared in the frame block header"
  | MisplacedAssertInFrameBlock -> "Assertion not allowed in frame block initialization"
  | OpaqueWithoutContract n -> "An opaque annotation found for a node/function without a contract: " ^ HString.string_of_hstring n
  | LemmaWithoutContract n -> "Lemma '" ^ HString.string_of_hstring n ^ "' has no contract to state a fact with"
  | TransparentWithoutBody n -> "A transparent annotation found for an imported node/function: " ^ HString.string_of_hstring n
  | IllegalHistoryVar id -> "History type constructor uses illegal quantified variable '" ^ HString.string_of_hstring id ^ "'"
  | InductiveVarsWithArrayConstr e -> "Array constructor expression '" ^ LA.string_of_expr e ^ "' not supported within multi-dimensional array comprehension"
  | DuplicatePatternVariable id -> "Variable '"
    ^ HString.string_of_hstring id ^ "' is bound more than once in this pattern"
  | AssignmentToPatternVariable id -> "Cannot reassign value to a match block "
    ^ "pattern variable but found reassignment to identifier: "
    ^ HString.string_of_hstring id
  | MissingDecreasesClause id -> "Recursive function '"
    ^ HString.string_of_hstring id
    ^ "' must include a decreases clause in its contract"
  | IllegalDecreasesMeasure id -> "Identifier '"
    ^ HString.string_of_hstring id
    ^ "' cannot occur in a decreases clause; a decreases measure may only "
    ^ "mention the input parameters of the function and constants"
  | CallInDecreasesMeasure id -> "Call to '"
    ^ HString.string_of_hstring id
    ^ "' cannot occur in a decreases clause; a decreases measure may only "
    ^ "call non-recursive functions that can be inlined"
  | OperatorInDecreasesMeasure op -> "A '" ^ op ^ "' operator cannot occur "
    ^ "in a decreases clause; a decreases measure must be a function of the "
    ^ "input parameters of the function"
  | UnsupportedDecreasesMeasure -> "Unsupported decreases measure: it needs "
    ^ "auxiliary variables (e.g., for an array literal indexed by a "
    ^ "non-constant expression), but a decreases measure must be a term over "
    ^ "the input parameters of the function"
  | MultipleDecreasesClauses id -> "Recursive function '"
    ^ HString.string_of_hstring id
    ^ "' has more than one decreases clause in its contract; combine them "
    ^ "into a single clause (a comma-separated tuple for a lexicographic "
    ^ "integer measure)"
  | DecreasesClauseInContractNodeDecl id -> "Contract '"
    ^ HString.string_of_hstring id
    ^ "' declares a decreases clause; this is not currently supported -- a "
    ^ "decreases clause declared in a standalone contract that is imported "
    ^ "into a function has no effect on that function's termination check. "
    ^ "Write the decreases clause directly in the recursive function's own "
    ^ "contract instead"
  | DecreasesClauseInLemmaWithoutBody id -> "Lemma '"
    ^ HString.string_of_hstring id
    ^ "' declares a decreases clause, but it has no body, so it has no "
    ^ "recursive call whose termination the clause could justify"
  | MisplacedDecreasesClause id -> "'"
    ^ HString.string_of_hstring id
    ^ "' declares a decreases clause, but only a recursive ('rec') function "
    ^ "has a termination check for one to control, so it would have no "
    ^ "effect here. Remove the clause, or -- if a recursive function was "
    ^ "intended -- declare it with the 'rec' modifier"
  | MisplacedAuto -> "The 'auto' keyword is only allowed in the body of a lemma"
  | LemmaCallOutsideCallStatement id -> "Lemma '"
    ^ HString.string_of_hstring id ^ "' can only be invoked in a call statement"
  | CallStatementCallsNonLemma id -> "'"
    ^ HString.string_of_hstring id ^ "' is not a lemma; only lemmas can be invoked in a call statement"
  | InvalidUnderscore -> "Single underscore identifier '_' can only be used in patterns"

let syntax_error pos kind = Error (`LustreSyntaxChecksError (pos, kind))

type warning_kind = 
  | UnusedBoundVariableWarning of HString.t

let warning_message warning = match warning with
  | UnusedBoundVariableWarning id -> "Unused 'any' operator bound variable " ^ HString.string_of_hstring id

let error_if_lus_strict = function
  | UnusedBoundVariableWarning _ -> false

type warning = [
  | `LustreSyntaxChecksWarning of Lib.position * warning_kind
]

let mk_warning pos kind = `LustreSyntaxChecksWarning (pos, kind)

let (let*) = Result.bind
let (>>) = fun a b -> let* _ = a in b

type node_data = unit (* We used to need data, but not anymore *)

type contract_data = {
  calls_node: bool;
  imports: StringSet.t }

type context = {
  nodes : node_data StringMap.t;
  functions : node_data StringMap.t;
  lemmas : StringSet.t;
  (* Internal names of the functions a call to which may be applied to
     quantified variables even though it cannot be inlined, because it is
     compiled to an application of the functional symbol of the callee (see
     [LustreUserFunctions.uf_callable_functions]). Only filled in by
     [no_quant_vars_in_calls_to_non_inlinable_funcs], the check that reads it *)
  uf_callable_funcs : StringSet.t;
  (* Whether the instantiation of a function of [uf_callable_funcs] with the
     type arguments of a call, made in a node with the given type parameters,
     meets the conditions on the types of its variables (see
     [LustreUserFunctions.uf_callable_instance]). Filled in with the set. *)
  uf_callable_instance :
    caller_ty_params:HString.t list -> NI.t -> LA.lustre_type list -> bool;
  (* The type parameters of the node or contract being checked *)
  ty_params : HString.t list;
  contracts : contract_data StringMap.t;
  free_consts : LustreAst.lustre_type option StringMap.t;
  consts : LustreAst.lustre_type option StringMap.t;
  locals : LustreAst.lustre_type option StringMap.t;
  (* The constant inputs and local constants, among [locals] *)
  const_locals : StringSet.t;
  quant_vars : LustreAst.lustre_type option StringMap.t;
  (* The bound variables, among [quant_vars], of the refinement types of type
     ascriptions. Such a variable is not quantified: it is the input of the
     node the ascription is abstracted into (see [LustreGenNodes]). *)
  ascription_vars : StringSet.t;
  (* The bound variables, among [quant_vars], of refinement types *)
  refinement_vars : StringSet.t;
  pattern_vars : LustreAst.lustre_type option StringMap.t;
  (* The pattern variables, among [pattern_vars], bound by matching a
     scrutinee that depends on quantified variables, each with one of these
     variables. Such a pattern variable depends on the quantified variables
     without mentioning them. *)
  quant_pattern_vars : HString.t StringMap.t;
  array_indices : LustreAst.lustre_type option StringMap.t;
  symbolic_array_indices : LustreAst.lustre_type option StringMap.t;
  constructors : StringSet.t;
  (* The variables bound in the expression being checked, each with whether
     its value does not change over time: a quantified variable or an array
     index does not, a pattern variable or a binder of 'any' or 'choose' may.
     A variable bound outside a refinement predicate may change over time in
     the predicate, as [LustreGenNodes] makes a node of it. *)
  binders : bool StringMap.t;
  lazy_cond_vars : LA.SI.t; }

let empty_ctx () = {
    nodes = StringMap.empty;
    functions = StringMap.empty;
    lemmas = StringSet.empty;
    uf_callable_funcs = StringSet.empty;
    uf_callable_instance = (fun ~caller_ty_params:_ _ _ -> true);
    ty_params = [];
    contracts = StringMap.empty;
    free_consts = StringMap.empty;
    consts = StringMap.empty;
    locals = StringMap.empty;
    const_locals = StringSet.empty;
    quant_vars = StringMap.empty;
    ascription_vars = StringSet.empty;
    refinement_vars = StringSet.empty;
    pattern_vars = StringMap.empty;
    quant_pattern_vars = StringMap.empty;
    array_indices = StringMap.empty;
    symbolic_array_indices = StringMap.empty;
    constructors = StringSet.empty;
    binders = StringMap.empty;
    lazy_cond_vars = LA.SI.empty;
  }

let ctx_add_node ctx i ty = {
    ctx with nodes = StringMap.add i ty ctx.nodes
  }

let ctx_add_contract ctx i ty = {
    ctx with contracts = StringMap.add i ty ctx.contracts
  }

let ctx_add_func ctx i ty = {
    ctx with functions = StringMap.add i ty ctx.functions
  }

let ctx_add_lemma ctx i = {
    ctx with lemmas = StringSet.add i ctx.lemmas
  }

(* Is [node_id] the identifier of a lemma? *)
let is_lemma ctx node_id =
  StringSet.mem (NI.get_internal_name node_id) ctx.lemmas

let ctx_add_free_const ctx i ty = {
    ctx with free_consts = StringMap.add i ty ctx.free_consts
  }

let ctx_add_const ctx i ty = {
    ctx with consts = StringMap.add i ty ctx.consts
  }

let ctx_add_local ctx i ty = {
    ctx with locals = StringMap.add i ty ctx.locals
  }

let ctx_add_const_local ctx i ty = {
    (ctx_add_local ctx i ty) with const_locals = StringSet.add i ctx.const_locals
  }

let ctx_add_binder ctx i is_time_invariant = {
    ctx with binders = StringMap.add i is_time_invariant ctx.binders;
    quant_pattern_vars = StringMap.remove i ctx.quant_pattern_vars
  }

let ctx_add_quant_var ctx i ty = ctx_add_binder {
    ctx with quant_vars = StringMap.add i ty ctx.quant_vars;
    ascription_vars = StringSet.remove i ctx.ascription_vars;
    refinement_vars = StringSet.remove i ctx.refinement_vars
  } i true

(* The context of the predicate of a refinement type with bound variable [i],
   which is quantified in the generated properties *)
let ctx_enter_refinement ctx i ty =
  let ctx = { ctx with binders = StringMap.map (fun _ -> false) ctx.binders } in
  let ctx = ctx_add_quant_var ctx i ty in
  ctx_add_binder { ctx with refinement_vars = StringSet.add i ctx.refinement_vars } i false

let ctx_add_ascription_var ctx i ty =
  let ctx = ctx_enter_refinement ctx i ty in
  { ctx with ascription_vars = StringSet.add i ctx.ascription_vars }

let ctx_add_pattern_var ctx i ty = ctx_add_binder {
    ctx with pattern_vars = StringMap.add i ty ctx.pattern_vars
  } i false

(* The quantified variables that [e] depends on: those it mentions, and one
   for each pattern variable it mentions that depends on some *)
let quant_deps ctx e =
  LA.SI.fold
    (fun v acc ->
      if StringMap.mem v ctx.quant_vars then LA.SI.add v acc
      else
        match StringMap.find_opt v ctx.quant_pattern_vars with
        | Some q -> LA.SI.add q acc
        | None -> acc)
    (LAH.vars_without_node_call_ids e)
    LA.SI.empty

(* [ctx] with the pattern variables [vars] bound by matching [scrutinee] *)
let ctx_add_matched_pattern_vars ctx scrutinee vars =
  let deps = quant_deps ctx scrutinee in
  List.fold_left
    (fun ctx v ->
      let ctx = ctx_add_pattern_var ctx v None in
      match LA.SI.choose_opt deps with
      | Some q ->
        { ctx with quant_pattern_vars = StringMap.add v q ctx.quant_pattern_vars }
      | None -> ctx)
    ctx vars

let ctx_add_array_index ctx i ty = ctx_add_binder {
    ctx with array_indices = StringMap.add i ty ctx.array_indices
  } i true

let ctx_add_symbolic_array_index ctx i ty = ctx_add_binder {
    ctx with symbolic_array_indices = StringMap.add i ty ctx.symbolic_array_indices
  } i true

let ctx_add_constructor ctx i = {
    ctx with constructors = StringSet.add i ctx.constructors
  }

let ctx_add_lazy_cond_vars ctx vars = {
    ctx with lazy_cond_vars = LA.SI.union ctx.lazy_cond_vars vars
  }

(* Whether [e] only refers to bound variables that do not change over time
   (see [binders]), constants, enum variants and constructors, so its value
   does not change over time. This is the classification of
   [LustreGenNodes.guard_is_time_invariant], which decides whether a temporal
   lazy operand is abstracted into a node. *)
let guard_is_time_invariant ctx e =
  LAH.expr_is_time_invariant
    (fun v ->
      match StringMap.find_opt v ctx.binders with
      | Some is_time_invariant -> is_time_invariant
      | None ->
        StringMap.mem v ctx.consts
        || StringMap.mem v ctx.free_consts
        || StringSet.mem v ctx.const_locals
        || StringSet.mem v ctx.constructors)
    e

(* How a branch of a lazy construct is selected by its guard *)
type guard_polarity =
  | Holds (* where the guard holds *)
  | Fails (* where the guard does not hold *)
  | Matches (* where the scrutinee matches the pattern of the arm *)

(* Conditions whose conjunction is the condition under which a branch
   selected by [guard] with [polarity] is evaluated *)
let rec guard_conjuncts polarity guard =
  match polarity, guard with
  | (Holds | Fails), LA.UnaryOp (_, Not, e) ->
    guard_conjuncts (if polarity = Holds then Fails else Holds) e
  | Holds, LA.BinaryOp (_, (And | AndThen), e1, e2)
  | Fails, LA.BinaryOp (_, (Or | OrElse), e1, e2) ->
    guard_conjuncts polarity e1 @ guard_conjuncts polarity e2
  | Fails, LA.BinaryOp (_, (Impl | LazyImpl), e1, e2) ->
    guard_conjuncts Holds e1 @ guard_conjuncts Fails e2
  | _ -> [guard]

(* How the right operand of a lazy Boolean operator is selected by the left *)
let lazy_op_polarity = function
  | LA.OrElse -> Fails
  | _ -> Holds

(* The symbolic array indices that [guard] mentions, and the quantified
   variables that a condition of it that changes over time depends on (see
   [guard_conjuncts] and [quant_deps]).

   A call under the guard, or a temporal branch, which is abstracted into
   one, is a single instance activated where some values of the quantified
   variables make the guard hold (see [LustreAstNormalizer.exists_guard]).
   This is the activation of the instance for each of these values that
   the guard selects, so that the instance stands for all of them, when the
   guard is the conjunction of conditions that either do not mention the
   variables, or do not change over time: the instance for a value is then
   either never activated, or activated where the conditions that do not
   mention the variables hold. A symbolic array index has no known number
   of values to expand the call over. *)
let ctx_add_lazy_vars_from_guard ctx polarity guard =
  let symbolic_indices =
    LA.SI.filter
      (fun v -> StringMap.mem v ctx.symbolic_array_indices)
      (LAH.vars_without_node_call_ids guard)
  in
  let quant_vars =
    List.fold_left
      (fun acc c ->
        if guard_is_time_invariant ctx c then acc
        else LA.SI.union acc (quant_deps ctx c))
      LA.SI.empty
      (guard_conjuncts polarity guard)
  in
  ctx_add_lazy_cond_vars ctx (LA.SI.union symbolic_indices quant_vars)

(* A quantified variable that a condition of a guard of the enclosing lazy
   constructs that changes over time mentions (see
   [ctx_add_lazy_vars_from_guard]) *)
let quant_var_in_lazy_guard ?(ascription_vars_allowed=false) ctx =
  List.find_opt
    (fun v ->
      StringMap.mem v ctx.quant_vars
      && not (ascription_vars_allowed && StringSet.mem v ctx.ascription_vars))
    (LA.SI.elements ctx.lazy_cond_vars)

let symbolic_index_in_lazy_guard ctx =
  List.find_opt (fun v -> StringMap.mem v ctx.symbolic_array_indices)
    (LA.SI.elements ctx.lazy_cond_vars)

(* Expression contains a call to a node, a restart, or an 'any' operator,
   which a function contract may not have. Temporal operators are allowed:
   the contract of a function constrains the streams of its arguments and
   results at each call, and the function is applied to them pointwise. *)
let rec has_node_op ctx =
function
| LA.Pre _ | Arrow _ | Fby _ -> false
| Last _ -> false

| Restart _ | RestartEvery _
| AnyOp _ -> true
| ChooseOp _ -> false  

| Call (_, _, node_id, l) ->
  StringMap.mem (NI.get_internal_name node_id) ctx.nodes ||
  List.fold_left
    (fun acc e -> acc || has_node_op ctx e)
    false l

| Const _ | Ident _ | ModeRef _  | EmptyMap _ | EmptySet _ -> false

| FieldProject (_, e, _, _) | ConvOp (_, _, e)
| UnaryOp (_, _, e) 
| Quantifier (_, _, _, e) | ArrayComprehension (_, _, e) | Extract (_, e, _, _) ->
  has_node_op ctx e

| BinaryOp (_, _, e1, e2) | CompOp (_, _, e1, e2)
| IndexAccess (_, e1, e2, _) | ArrayConstr (_, e1, e2)  ->
  has_node_op ctx e1 || has_node_op ctx e2

| TypeAscription (_, e, _) -> has_node_op ctx e

| TernaryOp (_, _, e1, e2, e3) ->
  has_node_op ctx e1 || has_node_op ctx e2 || has_node_op ctx e3

| GroupExpr (_, _, l) ->
  List.fold_left
    (fun acc e -> acc || has_node_op ctx e)
    false l


| RecordExpr (_, _, _, l) ->
  List.fold_left
    (fun acc (_, e) -> acc || has_node_op ctx e)
    false l

| Match (_, e, arms, _) ->
  has_node_op ctx e ||
  List.fold_left (fun acc (_, body) -> acc || has_node_op ctx body) false arms

| ADTTerm (_, _, _, args) ->
  List.fold_left (fun acc e -> acc || has_node_op ctx e) false args
| AbstractSymConst _ -> assert false 

| ADTTester (_, e, _) -> has_node_op ctx e

| StructUpdate (_, e1, li, e2) ->
  has_node_op ctx e1 ||
  match e2 with 
  | Some e2 -> has_node_op ctx e2
  | None -> false 
  ||
  List.fold_left
    (fun acc l_or_i -> acc ||
      (match l_or_i with
      | LA.Label _ -> false
      | GenericIndex (_, e) 
      | MapIndex (_, e)
      | SetIndex (_, e)
      | Index (_, e, _) -> has_node_op ctx e
      )
    )
    false li


let build_global_ctx (decls:LustreAst.t) =
  let contract_decls, others =
    List.partition (function LA.ContractNodeDecl _ -> true | _ -> false) decls
  in
  let over_decls acc = function
    | LA.TypeDecl (_, AliasType (_, _, _, (EnumType (_, _, variants) as ty))) ->
      List.fold_left (fun a v -> ctx_add_const a v (Some ty)) acc variants
    | LA.TypeDecl (_, AliasType (_, _, _, ADT (_, _, cons))) ->
      List.fold_left (fun a (ctor, _) ->
        ctx_add_constructor a ctor
      ) acc cons
    | ConstDecl (_, FreeConst (_, i, ty)) -> ctx_add_free_const acc i (Some ty)
    | ConstDecl (_, UntypedConst (_, i, _)) -> ctx_add_const acc i None
    | ConstDecl (_, TypedConst (_, i, _, ty)) -> ctx_add_const acc i (Some ty)
    (* The types here can be constructed from the available information
      but this type information is not needed for syntax checks for now *)
    | NodeDecl (_, (node_id, _, _, _, _, _, _, _, _)) ->
      ctx_add_node acc (NI.get_internal_name node_id) ()
    | FuncDecl (_, (node_id, _, _, _, _, _, _, _, _), attrs) ->
      let acc = ctx_add_func acc (NI.get_internal_name node_id) () in
      if attrs.LA.is_lemma then
        ctx_add_lemma acc (NI.get_internal_name node_id)
      else acc
    | _ -> acc
  in
  let ctx = List.fold_left over_decls (empty_ctx ()) others in
  let over_contract_eq (calls_node, imports) = function
    | LA.GhostConst (FreeConst _) ->
      (calls_node, imports)
    | GhostConst (UntypedConst (_, _, e))
    | GhostConst (TypedConst (_, _, e, _))
    | GhostVars (_, _, e)
    | Assume (_, _, _, e) ->
      (calls_node || has_node_op ctx e, imports)
    | Guarantee (_, _, _, e)
    | Decreases (_, e) ->
      (calls_node || has_node_op ctx e, imports)
    | Mode (_, _, reqs, enss) ->
      let req_or_ens_has_node_op req_ens_lst =
        List.fold_left
          (fun acc (_, _, e) -> acc || has_node_op ctx e)
          false req_ens_lst
      in
      let calls_node' = calls_node ||
        req_or_ens_has_node_op reqs || req_or_ens_has_node_op enss
      in
      (calls_node', imports)
    | ContractCall (_, node_id, ty_args, ins, _) ->
      let arg_has_node_op ins =
        List.fold_left
          (fun acc e -> acc || has_node_op ctx e)
          false ins
      in
      (* A type argument carries expressions of its own, which are part of the
         contract just as the arguments are *)
      let ty_arg_has_node_op ty_args =
        List.fold_left
          (fun acc ty ->
            acc || LAH.fold_lustre_ty ~into_ty_args:true (has_node_op ctx) false (||) ty)
          false ty_args
      in
      (calls_node || arg_has_node_op ins || ty_arg_has_node_op ty_args,
       StringSet.add (NI.get_internal_name node_id) imports
      )
    | AssumptionVars _ ->
      (calls_node, imports)
  in
  let over_contract_decls acc = function
    | LA.ContractNodeDecl (_, (node_id, _, _, _, (_, eqns))) ->
      let calls_node, imports =
        List.fold_left
          over_contract_eq
          (false, StringSet.empty)
          eqns
      in
      ctx_add_contract acc (NI.get_internal_name node_id) {calls_node; imports }
    | _ -> acc
  in
  List.fold_left over_contract_decls ctx contract_decls

let build_contract_ctx ctx eqns =
  let over_eqns acc = function
    | LA.GhostConst (FreeConst (_, i, ty)) -> ctx_add_free_const acc i (Some ty)
    | LA.GhostConst (UntypedConst (_, i, _)) -> ctx_add_const acc i None
    | LA.GhostConst (TypedConst (_, i, _, ty)) -> ctx_add_const acc i (Some ty)
    | LA.GhostVars (_, GhostVarDec (_, l), _) -> 
      List.fold_left (fun acc (_, i, ty) -> ctx_add_local acc i (Some ty)) acc l

    | _ -> acc
  in
  List.fold_left over_eqns ctx eqns

let build_local_ctx ctx locals inputs outputs =
  let over_locals acc = function
    | LA.NodeConstDecl (_, FreeConst (_, i, ty)) -> ctx_add_const_local acc i (Some ty)
    | NodeConstDecl (_, UntypedConst (_, i, _)) -> ctx_add_const_local acc i None
    | NodeConstDecl (_, TypedConst (_, i, _, ty)) -> ctx_add_const_local acc i (Some ty)
    | NodeVarDecl (_, (_, i, ty, _)) -> ctx_add_local acc i (Some ty)
  in
  let over_inputs acc (_, i, ty, _, is_const) =
    if is_const then ctx_add_const_local acc i (Some ty) else ctx_add_local acc i (Some ty)
  in
  let over_outputs acc (_, i, ty, _) = ctx_add_local acc i (Some ty) in
  let ctx = List.fold_left over_locals ctx locals in
  let ctx = List.fold_left over_inputs ctx inputs in
  List.fold_left over_outputs ctx outputs

let rec find_var_def_count_lhs id = function
  | LA.SingleIdent (pos, id')
  | TupleSelection (pos, id', _)
  | FieldSelection (pos, id', _)
  | ArraySliceStructItem (pos, id', _)
    -> if id = id' then [pos] else []
  | ArrayDef _ -> assert false (* rejected by [no_array_definitions] *)
  | TupleStructItem (_, items) ->
    List.map (find_var_def_count_lhs id) items |> List.flatten
  
  
let rec find_var_def_count id = function
  | LA.Body eqn -> (match eqn with
    | LA.Assert _ -> []
    | LA.Equation (_, lhs, _) -> (match lhs with
      | LA.StructDef (_, vars)
        -> List.map (find_var_def_count_lhs id) vars) |> 
           List.flatten)
  | LA.IfBlock (_, _, l1, l2)
  | LA.WhenBlock (_, _, l1, l2) ->
    let x1 = List.map (find_var_def_count id) l1 |> 
             List.flatten in
    let x2 = List.map (find_var_def_count id) l2 |> 
             List.flatten in
    let len1 = List.length x1 in
    let len2 = List.length x2 in 
    (* Detect duplicate definitions in the same branch *)
    if (len1 > 1) then x1
    else if (len2 > 1) then x2
    (* Local is defined in at least one branch *)
    else if (len1 = 1) then x1
    else if (len2 = 1) then x2
    (* Local isn't defined in this if block *)
    else []
  | LA.RestartBlock (_, l, _) ->
    List.map (find_var_def_count id) l |> List.flatten
  | LA.MatchBlock (_, _, arms, _) ->
    (* Definitions in different arms are alternatives, like the branches of an
       if block; only a repeat within one arm is a duplicate *)
    let per_arm =
      List.map
        (fun (_, items) -> List.map (find_var_def_count id) items |> List.flatten)
        arms
    in
    (match List.find_opt (fun x -> List.length x > 1) per_arm with
      | Some dup -> dup
      | None ->
        (match List.find_opt (fun x -> List.length x = 1) per_arm with
          | Some x -> x
          | None -> []))
  | LA.FrameBlock (pos, vars, nes, nis) -> (
    let nes = List.map (fun x -> (LA.Body x)) nes in
    let x1 = List.filter (fun (_, var) -> var = id) vars in
    let poss, _ = List.split x1 in
    let x2 = List.map (find_var_def_count id) nis |> 
             List.flatten in
    let x3 = List.map (find_var_def_count id) nes |> 
             List.flatten in
    let len1 = List.length x1 in
    let len2 = List.length x2 in 
    let len3 = List.length x3 in
    if (len1 + len2 + len3 = 0) 
    then []
    (* Detect duplicate definitions in any components of the frame block *)
    else if (len1 > 1) then poss
    else if (len2 > 1) then x2
    else if (len3 > 1) then x3
    else [pos]
  )
  | LA.AnnotMain _ -> []
  | LA.AnnotProperty _ -> []
  | LA.Auto _ -> []

let locals_exactly_one_definition locals items =
  let over_locals = function
    | LA.NodeConstDecl _ -> Ok ()
    | LA.NodeVarDecl (_, (pos, id, _, _)) ->
      let poss = (List.map (find_var_def_count id) items) |> List.flatten in
      match List.length poss with
      | 1 -> Ok ()
      | 0 -> syntax_error pos (UndefinedLocal id)
      | _ -> 
        let poss = List.sort Lib.compare_pos poss in
        syntax_error (List.hd (List.tl poss)) (DuplicateLocal (id, List.hd poss))
  in
  Res.seq (List.map over_locals locals)

let outputs_exactly_one_definition outputs items =
  let over_outputs = function
  | (p, id, _, _) ->
    let poss = List.map (find_var_def_count id) items |> List.flatten in
    match List.length poss with
      | 0 -> syntax_error p (UndefinedOutput id) 
      | 1 -> Ok ()
      | _ -> 
        let poss = List.sort Lib.compare_pos poss in
        syntax_error (List.hd (List.tl poss)) (DuplicateOutput (id, List.hd poss))
  in
  Res.seq (List.map over_outputs outputs)

let no_dangling_calls ctx = function
  | LA.Call (pos, _, node_id, _) ->
    let check_nodes = StringMap.mem (NI.get_internal_name node_id) ctx.nodes in
    let check_funcs = StringMap.mem (NI.get_internal_name node_id) ctx.functions in
    let check_ctors = StringSet.mem (NI.get_name node_id) ctx.constructors in
    (match check_nodes, check_funcs, check_ctors with
    | true, _, _ -> Ok ()
    | _, true, _ -> Ok ()
    | _, _, true -> Ok ()
    | false, false, false -> syntax_error pos (UndefinedNode (NI.get_user_name node_id)))
  | _ -> Ok ()

let no_a_dangling_identifier ctx pos i =
  let check_ids = [
    StringMap.mem i ctx.consts;
    StringMap.mem i ctx.free_consts;
    StringMap.mem i ctx.locals;
    StringMap.mem i ctx.quant_vars;
    StringMap.mem i ctx.pattern_vars;
    StringMap.mem i ctx.array_indices;
    StringMap.mem i ctx.symbolic_array_indices;
    StringSet.mem i ctx.constructors; ]
  in
  let check_ids = List.filter (fun x -> x) check_ids in
  if List.length check_ids > 0 then Ok ()
  else syntax_error pos (DanglingIdentifier i)

(* A match block pattern variable names a projection of the scrutinee, not a
   stream the arm may define. On a left-hand side, a name that is also a node
   variable denotes the node variable. *)
let no_assignment_to_pattern_var ctx pos i =
  if StringMap.mem i ctx.pattern_vars && not (StringMap.mem i ctx.locals)
  then syntax_error pos (AssignmentToPatternVariable i)
  else Ok ()

(* Array comprehensions replace the element-wise definitions of arrays
   'x[i] = e', which the parser still recognizes to report them. The other
   checks of this module only see the source, so they never meet one: the
   definitions that LustreDesugarArrayComprehensions introduces for
   comprehensions come after them. *)
(* An expression whose operator makes a Boolean, and so cannot be the size of
   an array *)
let is_boolean_operation = function
  | LA.BinaryOp (_, (LA.And | Or | Xor | Impl | AndThen | OrElse | LazyImpl), _, _)
  | CompOp _ | UnaryOp (_, Not, _) -> true
  | _ -> false

let no_array_definitions outputs locals items =
  (* The sizes of the dimensions of [id] that the indices [inds] range over,
     innermost first as in the type, when its declared type is written as an
     array type *)
  let sizes id inds =
    let declared =
      List.find_map (fun (_, id', ty, _) -> if id = id' then Some ty else None) outputs
      |> function
      | Some ty -> Some ty
      | None ->
        List.find_map (function
          | LA.NodeVarDecl (_, (_, id', ty, _)) when id = id' -> Some ty
          | _ -> None) locals
    in
    let rec outer_sizes k ty =
      if k = 0 then Some []
      else match ty with
        | LA.ArrayType (_, (ty, n)) ->
          Option.map (fun ns -> n :: ns) (outer_sizes (k - 1) ty)
        | _ -> None
    in
    Option.bind declared (outer_sizes (List.length inds)) |> Option.map List.rev
  in
  let rec over_struct_item = function
    | LA.ArrayDef (pos, id, inds) ->
      syntax_error pos (ArrayDefinition (id, inds, sizes id inds))
    | TupleStructItem (_, items) -> over_struct_items items
    | SingleIdent _ | TupleSelection _ | FieldSelection _
    | ArraySliceStructItem _ -> Ok ()
  and over_struct_items items =
    List.fold_left (fun acc item -> acc >> over_struct_item item) (Ok ()) items
  in
  List.concat_map LAH.extract_node_equation items
  |> List.fold_left
    (fun acc (LA.StructDef (_, items), _) -> acc >> over_struct_items items)
    (Ok ())

let no_dangling_identifiers ctx = function
  | LA.Ident (pos, i) -> 
    no_a_dangling_identifier ctx pos i
  | _ -> Ok ()

(* A lemma can only be invoked in a call statement (an equation with an empty
   left-hand side, see lustreParser.mly). Reject lemma calls anywhere else. *)
let no_lemma_calls ctx = function
  | LA.Call (pos, _, node_id, _) when is_lemma ctx node_id ->
    syntax_error pos (LemmaCallOutsideCallStatement (NI.get_user_name node_id))
  | _ -> Ok ()

let no_node_calls_in_constant ctx i = function
  | LA.Call (pos, _, node_id, _) ->
    if StringSet.mem (NI.get_name node_id) ctx.constructors
    then Ok ()
    else syntax_error pos (NodeCallInConstant i)
  | LA.Restart (pos, _, _)
  | LA.RestartEvery (pos, _, _, _)
  | LA.AnyOp (pos, _, _)
  | LA.ChooseOp (pos, _, _)
  | LA.TypeAscription (pos, _, _)
    -> syntax_error pos (NodeCallInConstant i)
  | _ -> Ok ()

let no_invalid_underscore id p =
  if HString.string_of_hstring id = "_" then 
    syntax_error p InvalidUnderscore
  else 
    Res.ok () 

let no_quant_var_or_symbolic_index_in_node_call ctx = function
  (*| LA.Call (pos, _, i, args) ->
    let vars =
      List.fold_left
        (fun acc e -> LA.SI.union acc (LAH.vars_without_node_call_ids e))
        LA.SI.empty
        args
    in
    let over_vars j = 
      let found_quant = StringMap.mem j ctx.quant_vars in
      let found_symbolic_index = StringMap.mem j ctx.symbolic_array_indices in
      (match found_quant, found_symbolic_index with
      | true, _ -> syntax_error pos (QuantifiedVariableInNodeArgument (j, i))
      | _, true -> syntax_error pos (SymbolicArrayIndexInNodeArgument (j, i))
      | false, false -> Ok ())
    in
    let check = List.map over_vars (LA.SI.elements vars) in
    List.fold_left (>>) (Ok ()) check*)
  (* 'e1 fby e2' is 'e1 -> pre e2' *)
  | LA.Pre (pos, e) | LA.Fby (pos, _, e) as expr ->
    let op = match expr with LA.Fby _ -> "fby" | _ -> "pre" in
    (* The normalizer rewrites 'pre (a[i])' to '(pre a)[i]' when the index is
       time-invariant, so a quantified variable may appear in such an index *)
    let index_is_time_invariant =
      LAH.expr_is_time_invariant
        (fun v ->
          StringMap.mem v ctx.quant_vars
          || StringMap.mem v ctx.array_indices
          || StringMap.mem v ctx.symbolic_array_indices
          || StringMap.mem v ctx.consts
          || StringMap.mem v ctx.free_consts
          || StringSet.mem v ctx.constructors)
    in
    let rec check_under_pre = function
      | LA.IndexAccess (_, e1, i, _) when index_is_time_invariant i ->
        check_under_pre e1
      | e ->
        let vars = LAH.vars_without_node_call_ids e in
        let over_vars j =
          let found_quant = StringMap.mem j ctx.quant_vars in
          if found_quant then syntax_error pos (QuantifiedVariableInPre (op, j))
          else Ok ()
        in
        let check = List.map over_vars (LA.SI.elements vars) in
        List.fold_left (>>) (Ok ()) check
    in
    check_under_pre e
  | _ -> Ok ()

let no_calls_to_node scope ctx = function
  | LA.RestartEvery (pos, node_id, _, _)
  | Call (pos, _, node_id, _) ->
    let check_nodes = StringMap.mem (NI.get_internal_name node_id) ctx.nodes in
    if check_nodes then
      syntax_error pos 
        (IllegalNodeCall (NI.get_user_name node_id, scope))
    else Ok ()
  | AnyOp (pos, _, _) -> syntax_error pos (IllegalAnyOp scope)
  | Restart (pos, _, _) -> syntax_error pos (IllegalTemporalOperator ("restart", scope))
  | _ -> Ok ()

let no_temporal_operator decl_ctx expr =
  match expr with
  | LA.Pre (pos, _) -> syntax_error pos (IllegalTemporalOperator ("pre", decl_ctx))
  | Arrow (pos, _, _) -> syntax_error pos (IllegalTemporalOperator ("arrow", decl_ctx))
  | Fby (pos, _, _) -> syntax_error pos (IllegalTemporalOperator ("fby", decl_ctx))
  | _ -> Ok []

(* A restart resets the state of an expression to its initial state. A
   function has no state, so a restart has no meaning in it *)
let no_restart decl_ctx expr =
  match expr with
  | LA.Restart (pos, _, _) | RestartEvery (pos, _, _, _) ->
    syntax_error pos (IllegalTemporalOperator ("restart", decl_ctx))
  | _ -> Ok []
  
let has_forbidden_chars (name : H.t option) =
    match name with 
    | Some n -> 
        (let s = HString.string_of_hstring n in
        String.contains s '[' || String.contains s ']')
    | None -> false

(* Record duplicate properties if we find them *)
let over_props props = function
  | LA.AnnotProperty (pos, name, _, kind) ->

    
    if has_forbidden_chars name then
      let name = LustreAstHelpers.name_of_prop pos name kind in
      syntax_error pos (InvalidPropertyName name)
    else
      let name = LustreAstHelpers.name_of_prop pos name kind in
      if StringSet.mem name props
      then syntax_error pos (DuplicateProperty name)
      else Ok (StringSet.add name props)
  | _ -> Ok props
let over_named_contract_prop props pos name =
  if has_forbidden_chars name then
    let name =
      match name with
      | Some name -> name
      | None -> HString.mk_hstring ""
    in
    syntax_error pos (InvalidPropertyName name)
  else
    match name with
    | None ->
        Ok props
    | Some name ->
        if StringSet.mem name props then
          syntax_error pos (DuplicateProperty name)
        else
          Ok (StringSet.add name props)
let over_contract_props props = function
  | LA.Assume (pos, name, _, _)
  | LA.Guarantee (pos, name, _, _) ->
      over_named_contract_prop props pos name

  | LA.Mode (_, _, rs, gs) ->
      let* props =
        Res.seq_chain
          (fun props (pos, name, _) ->
             over_named_contract_prop props pos name)
          props
          rs
      in
      Res.seq_chain
        (fun props (pos, name, _) ->
           over_named_contract_prop props pos name)
        props
        gs

  | LA.GhostVars _
  | LA.GhostConst _
  | LA.AssumptionVars _
  | LA.Decreases _
  | LA.ContractCall _ ->
      Ok props

let no_contract_imports_with_node_calls ctx contract =
  try
    let rec check_import visited pos initial i =
      if StringSet.mem i visited then raise Cycle ;
      match StringMap.find_opt i ctx.contracts with
      | Some { calls_node; imports } ->
        if not calls_node then
          let visited = StringSet.add i visited in
          StringSet.fold
            (fun j a ->
              a >> (check_import visited pos initial j)
            )
            imports
            (Ok ())
        else syntax_error pos (IllegalImportOfContractWithNodeCall initial)
      | None -> Ok ()
    in
    let over_eqn acc = function
      | LA.ContractCall (pos, node_id, _, _, _) ->
        acc >> (check_import StringSet.empty pos (NI.get_internal_name node_id) (NI.get_internal_name node_id))
      | _ -> acc
    in
    List.fold_left over_eqn (Ok ()) contract
  with Cycle ->
    Ok () (* Cycle will be rediscovered by lustreAstDependencies *)

let no_clock_inputs_or_outputs pos = function
  | LA.ClockTrue -> Ok ()
  | _ -> syntax_error pos UnsupportedClockedInputOrOutput

(* Make sure the History type constructor doesn't take a quantified variable as input *)
let check_quantified_vars ctx vars = 
  Res.seq (List.map (fun (_, _, ty) -> 
    match ty with
    | LA.History (pos, id) -> (
      match StringMap.find_opt id ctx.quant_vars with 
      | Some (Some _) -> syntax_error pos (IllegalHistoryVar id)
      | _ -> Res.ok ()
    )
    (* We don't currently need to recurse on other cases because a History type 
       cannot be nested within another type (see lustreParser.mly) *)
    | _ -> Ok ()
  ) vars)

let check_opacity pos node_id contract is_ext = function
  | LA.Opaque when contract = None -> syntax_error pos (OpaqueWithoutContract node_id)
  | Transparent when is_ext -> syntax_error pos (TransparentWithoutBody node_id)
  | _ -> Ok ()

(* Empty check *)
let empty_ty_check _ _ = Ok []

let rec syntax_check (ast:LustreAst.t) =
  let ctx = build_global_ctx ast in
  let* warnings_decls = Res.seq (List.map (check_declaration ctx) ast) in 
  let warnings, decls = List.split warnings_decls in 
  Ok (List.flatten warnings, decls)

and check_ty_node_calls i ty = 
  match ty with 
    | LA.RefinementType (_, (p, id, ty), e) ->
      no_invalid_underscore id p >>
      check_ty_node_calls i ty >>
      if LAH.expr_contains_call e
        then syntax_error (LAH.pos_of_expr e) (NodeCallInGlobalTypeDecl i)
        else Ok ()
    | TupleType (_, tys) 
    | GroupType (_, tys) -> Res.seq_ (List.map (check_ty_node_calls i) tys)
    | RecordType (_, _, tis) -> Res.seq_ (List.map (fun (_, _, ty) -> check_ty_node_calls i ty) tis)
    | ArrayType (_, (ty, e)) -> 
      check_ty_node_calls i ty 
      >> if LAH.expr_contains_call e
        then syntax_error (LAH.pos_of_expr e) (NodeCallInGlobalTypeDecl i)
        else Ok ()
    | UserType (_, tys, _) -> Res.seq_ (List.map (check_ty_node_calls i) tys)
    | Map (_, _, ty1, ty2) -> Res.seq_ (List.map (check_ty_node_calls i) [ty1; ty2])
    | Set (_, _, ty) -> check_ty_node_calls i ty
    | ADT (_, _, cons) ->
      let tys = List.concat_map (fun (_, flds) -> List.map snd flds) cons in
      Res.seq_ (List.map (check_ty_node_calls i) tys)
    | Bool _ | Int _ | Real _ | EnumType _
    | AbstractType _ | History _ | TArr _ | SBitVector _ | UBitVector _ -> Ok ()

and check_declaration: context -> LA.declaration -> ([> warning] list * LA.declaration, [> error]) result 
= fun ctx -> function
  | TypeDecl (span, FreeType (pos, id) ) -> 
    no_invalid_underscore id pos >>
    Ok ([], LA.TypeDecl (span, FreeType (pos, id)))
  | TypeDecl (span, AliasType (pos, id, ps, ty) ) -> 
    no_invalid_underscore id pos >>
    check_ty_node_calls id ty >> Ok ([], LA.TypeDecl (span, AliasType (pos, id, ps, ty)))
  | ConstDecl (span, decl) ->
    let* warnings = match decl with
      | LA.FreeConst (_, i, ty) ->
        check_ty_node_calls i ty >> Res.ok []
      | UntypedConst (_, i, e) ->
        check_const_expr_decl i ctx e
      | TypedConst (_, i, e, ty) ->
        check_ty_node_calls i ty >> check_const_expr_decl i ctx e
    in
    Ok (warnings, LA.ConstDecl (span, decl))
  | NodeDecl (span, decl) -> check_node_decl ctx span decl
  | FuncDecl (span, decl, is_rec) -> check_func_decl ctx span decl is_rec
  | ContractNodeDecl (span, decl) -> check_contract_node_decl ctx span decl
  | NodeParamInst (span, _) -> syntax_error span.start_pos UnsupportedParametricDeclaration

and check_const_expr_decl: H.t -> context -> LA.expr -> ([> warning] list, [>  error]) result 
= fun i ctx expr ->
  let composed_checks i ctx e =
    (no_dangling_identifiers ctx e) >> 
    (no_node_calls_in_constant ctx i e) >> Ok []
  in
  check_expr ctx (composed_checks i) expr

and common_node_equations_checks ctx e =
    (no_dangling_calls ctx e)
    >> (no_dangling_identifiers ctx e)
    >> (no_quant_var_or_symbolic_index_in_node_call ctx e)
    >> (no_lemma_calls ctx e)
    >> Ok []

and common_contract_checks ctx e =
    (no_dangling_calls ctx e)
    >> (no_dangling_identifiers ctx e)
    >> (no_quant_var_or_symbolic_index_in_node_call ctx e)
    >> (no_lemma_calls ctx e)
    >> Ok []

(* Can't have from/within/at keywords in reachability queries in functions *)
and no_reachability_modifiers item = match item with 
  | LA.AnnotProperty (pos, _, _, Reachable (Some _)) -> 
    syntax_error pos (IllegalTemporalOperator ("pre", "reachability query modifier")) 
  | _ -> Ok ()

(* A decreases measure is compared across a recursive call by substituting the
   callee's formal parameters with the actual arguments, so it must be a
   function of the input parameters (and of constants) alone.

   An output is not a legal measure: its value is what the recursion is
   supposed to define, so using it to justify termination is circular, and the
   resulting obligation compares the callee's output with the caller's own
   while being rendered as if both were the same variable. Ghost variables and
   ghost constants are not legal either: the measure is compiled before the
   contract is, so they are not in scope yet and reaching one raises an
   assertion failure in LustreNodeGen.

   Whether a call is legal in a measure depends on the callee, which is only
   checked once the measure is normalized (see LustreAstNormalizer). *)
and check_decreases_measures inputs outputs contract =
  let contract_items = match contract with
    | Some (_, items) -> items
    | None -> []
  in
  let illegal_ids =
    let add_id set id = LA.SI.add id set in
    let over_contract_item acc = function
      | LA.GhostConst (FreeConst (_, id, _))
      | LA.GhostConst (UntypedConst (_, id, _))
      | LA.GhostConst (TypedConst (_, id, _, _)) -> add_id acc id
      | LA.GhostVars (_, GhostVarDec (_, tis), _) ->
        List.fold_left (fun acc (_, id, _) -> add_id acc id) acc tis
      | _ -> acc
    in
    let ids =
      List.fold_left over_contract_item LA.SI.empty contract_items
      |> fun acc -> List.fold_left (fun acc (_, id, _, _) -> add_id acc id) acc outputs
    in
    (* An identifier shadowed by an input is legal: it denotes the input. *)
    List.fold_left (fun acc (_, id, _, _, _) -> LA.SI.remove id acc) ids inputs
  in
  let check_measure (pos, e) =
    let used = LAH.vars_without_node_call_ids e in
    match LA.SI.elements (LA.SI.inter used illegal_ids) with
    | [] -> Ok ()
    | id :: _ -> syntax_error pos (IllegalDecreasesMeasure id)
  in
  contract_items
  |> List.filter_map (function LA.Decreases d -> Some d | _ -> None)
  |> List.map check_measure
  |> Res.seq_

(* The positions of a contract's decreases clauses, in declaration order. *)
and decreases_clause_positions contract =
  match contract with
  | Some (_, items) ->
    List.filter_map (function LA.Decreases (pos, _) -> Some pos | _ -> None) items
  | None -> []

(* Only a recursive function's contract is ever scanned for a decreases
   clause, so one declared anywhere else is silently ignored. *)
and no_decreases_clause ?(no_body_lemma=false) id contract =
  match decreases_clause_positions contract with
  | [] -> Ok ()
  | pos :: _ when no_body_lemma ->
    syntax_error pos (DecreasesClauseInLemmaWithoutBody id)
  | pos :: _ -> syntax_error pos (MisplacedDecreasesClause id)

and check_input_items (pos, _id, _ty, clock, _const) =
  no_clock_inputs_or_outputs pos clock

and check_output_items (pos, _id, _ty, clock) =
  no_clock_inputs_or_outputs pos clock

and check_local_items: context -> LA.node_local_decl -> ([> warning] list, [> error]) result 
= fun ctx local -> match local with
  | LA.NodeConstDecl (_, FreeConst (_, _, _)) -> Ok ([])
  | LA.NodeConstDecl (_, UntypedConst (_, i, e)) -> check_const_expr_decl i ctx e
  | LA.NodeConstDecl (_, TypedConst (_, i, e, _)) -> check_const_expr_decl i ctx e
  | NodeVarDecl (_, (_, _, _, LA.ClockTrue)) -> Ok ([])
  | NodeVarDecl (_, (pos, i, _, _)) -> syntax_error pos (UnsupportedClockedLocal i)

and check_node_decl ctx span (node_id, ext, opac, params, inputs, outputs, locals, items, contract) =
  (* First, so that no other check meets an element-wise definition *)
  let* () = no_array_definitions outputs locals items in
  no_invalid_underscore (NI.get_user_name node_id) span.start_pos >> 
  let props = StringSet.empty in
  let decl = LA.NodeDecl
    (span, (node_id, ext, opac, params, inputs, outputs, locals, items, contract))
  in
  no_decreases_clause (NI.get_user_name node_id) contract
  >> check_opacity span.start_pos (NI.get_internal_name node_id) contract ext opac
  >> (locals_exactly_one_definition locals items)
  >> (if ext then (Res.ok []) else (outputs_exactly_one_definition outputs items))
  >> (Res.seq_ (List.map check_input_items inputs))
  >> (Res.seq_ (List.map check_output_items outputs)) >> 
  let* (warnings1, props) = (match contract with
  | Some c -> 
    let ctx =
      (* Locals are not visible in contracts *)
      build_local_ctx ctx [] inputs outputs
    in
    check_contract false ctx common_contract_checks empty_ty_check c props
  | None -> Ok (([], StringSet.empty))) in
  let ctx = build_local_ctx ctx locals inputs outputs in
  let* warnings2 = (Res.seq (List.map (check_local_items ctx) locals)) in
  let* (warnings3, _) = (check_items
  (build_local_ctx ctx locals [] []) (* Add locals to ctx *)
  common_node_equations_checks
  items 
  props) in
  (Ok (warnings1 @ List.flatten warnings2 @ warnings3, decl))

and check_func_decl ctx span (node_id, ext, opac, params, inputs, outputs, locals, items, contract) is_rec =
  (* First, so that no other check meets an element-wise definition *)
  let* () = no_array_definitions outputs locals items in
  no_invalid_underscore (NI.get_user_name node_id) span.start_pos >> 
  let props = StringSet.empty in
  let ctx =
    (* Locals are not visible in contracts *)
    build_local_ctx ctx [] inputs outputs
  in
  let decl = LA.FuncDecl
    (span, (node_id, ext, opac, params, inputs, outputs, locals, items, contract), is_rec)
  in
  let composed_items_checks ctx e =
    (no_calls_to_node "functions" ctx e)
    >> (no_temporal_operator "functions" e)
    >> (no_restart "functions" e)
    >> (common_node_equations_checks ctx e)
  in
  (* A function contract may have temporal operators (see [has_node_op]) *)
  let function_contract_checks ctx e =
    (no_calls_to_node "function contracts" ctx e) >> 
    let* warnings1 =  (common_contract_checks ctx e) in
    let* warnings2 = (no_restart "function contracts" e) in
    Ok (warnings1 @ warnings2)
  in
  let* () =
    if is_rec.LA.is_rec then
      match decreases_clause_positions contract with
      | [] when is_rec.LA.is_lemma ->
        (* Lemmas are always marked recursive, but only a lemma that is
           actually part of a recursive group needs a decreases clause. This is
           checked by the dependency analysis, which knows the call graph. *)
        Ok ()
      | [] ->
        syntax_error span.start_pos
          (MissingDecreasesClause (NI.get_user_name node_id))
      | [_] -> check_decreases_measures inputs outputs contract
      | _ :: _ :: _ ->
        (* Downstream passes each pick "the" clause independently and can
           disagree, each then trusting some other pass to check the rest. *)
        syntax_error span.start_pos
          (MultipleDecreasesClauses (NI.get_user_name node_id))
    else
      no_decreases_clause ~no_body_lemma:(is_rec.LA.is_lemma && ext)
        (NI.get_user_name node_id) contract
  in
  (* A lemma is opaque by construction, which [check_opacity] would report as
     an opaque annotation the user never wrote *)
  (if is_rec.LA.is_lemma && contract = None then
     syntax_error span.start_pos (LemmaWithoutContract (NI.get_user_name node_id))
   else Ok ())
  >> check_opacity span.start_pos (NI.get_internal_name node_id) contract ext opac
  >> (Res.seq_ (List.map no_reachability_modifiers items))
  >> (Res.seq_ (List.map (no_restart_block "functions") items))
  >> (Res.seq_ (List.map check_input_items inputs))
  >> (Res.seq_ (List.map check_output_items outputs)) >> 
  let* warnings1 = (Res.seq (List.map (check_local_items ctx) locals)) in
  let* (warnings2, props) = (match contract with
  | Some (p, c) -> no_contract_imports_with_node_calls ctx c
    >> check_contract false ctx function_contract_checks empty_ty_check (p, c) props
  | None -> Ok ([], StringSet.empty)) in 
  let* (warnings3, _) = (check_items
    (build_local_ctx ctx locals [] []) (* Add locals to ctx *)
    ~in_lemma:is_rec.LA.is_lemma
    composed_items_checks
    items
    props
  ) in
  (Ok (List.flatten warnings1 @ warnings2 @ warnings3, decl))

and check_contract_node_decl ctx span (id, params, inputs, outputs, contract) =
  let ctx = build_local_ctx ctx [] inputs outputs in
  let decl = LA.ContractNodeDecl
    (span, (id, params, inputs, outputs, contract))
  in
  let (_, contract_items) = contract in
  (* A decreases clause declared here would be silently ignored by every
     downstream pass once imported into a recursive function's contract
     (LustreCheckADTDecreases, LustreNodeGen.get_decreases_expr, and the
     dual-decreases-clause syntax check above all only ever scan a
     function's own inline contract items) -- rejected outright rather than
     accepted and quietly not enforced. *)
  (match List.find_opt (function LA.Decreases _ -> true | _ -> false) contract_items with
   | Some (LA.Decreases (pos, _)) ->
     syntax_error pos (DecreasesClauseInContractNodeDecl (NI.get_user_name id))
   | Some _ | None -> Ok ())
  >> (Res.seq_ (List.map check_input_items inputs))
  >> (Res.seq_ (List.map check_output_items outputs)) >>
    let* (warnings, _) = (check_contract true ctx common_contract_checks empty_ty_check contract StringSet.empty) in
    (Ok (warnings, decl))

and check_items: context -> ?tc_ctx:Ctx.tc_context option -> ?in_lemma:bool -> (context -> LA.expr -> ([> warning] list, ([> error] as 'a)) result) ->
  LA.node_item list -> StringSet.t -> ([> warning] list * StringSet.t, 'a) result
= fun ctx ?(tc_ctx=None) ?(in_lemma=false) f items props ->

  let check_item: context -> Ctx.tc_context option -> (context -> LA.expr -> ([> warning] list, ([> error] as 'a)) result) ->
    LA.node_item -> ([> warning] list, 'a) result = fun ctx tc_ctx f -> function
    | LA.Body (Equation (_, lhs, e)) ->
      let StructDef (_, struct_items) = lhs in
      (match struct_items, e with
       (* A call statement (empty left-hand side, see lustreParser.mly) is the
          only place a lemma may be invoked, and it may only invoke a lemma.
          The invoked lemma call is checked here directly; its arguments still
          go through [f] (which rejects any nested lemma calls). *)
       | [], LA.Call (cpos, _, node_id, args) ->
         (if is_lemma ctx node_id then Ok ()
          else syntax_error cpos
            (CallStatementCallsNonLemma (NI.get_user_name node_id)))
         >> check_struct_items ctx struct_items
         >> check_expr_list ctx f args
       | _ ->
         check_struct_items ctx struct_items
           >> check_expr ctx f e)
    | LA.IfBlock (_, e, l1, l2) ->
      let* warnings1 = check_expr ctx f e in
      let* (warnings2, props) = (check_items ctx ~tc_ctx ~in_lemma f l1 props) in
      let* (warnings3, _) = (check_items ctx ~tc_ctx ~in_lemma f l2 props) in
      Ok (warnings1 @ warnings2 @ warnings3)
    | LA.WhenBlock (_, e, l1, l2) ->
      let ctx_then = ctx_add_lazy_vars_from_guard ctx Holds e in
      let ctx_else = ctx_add_lazy_vars_from_guard ctx Fails e in
      let lazy_when ctx e =
        (f ctx e)
      in
      let* warnings1 = check_expr ctx f e in
      let* warnings2, props = (check_items ctx_then ~tc_ctx ~in_lemma lazy_when l1 props) in
      let* warnings3, _ = (check_items ctx_else ~tc_ctx ~in_lemma lazy_when l2 props) in
      Ok (warnings1 @ warnings2 @ warnings3)
    | LA.MatchBlock (_, e, arms, _) ->
      (* Arms are evaluated lazily, like when-block branches, so the scrutinee
         plays the role of the guard *)
      let* () = Res.seq_ (List.map (fun (pat, _) -> check_pattern_no_duplicates ctx pat) arms) in
      let ctx_lazy = ctx_add_lazy_vars_from_guard ctx Matches e in
      let* warnings1 = check_expr ctx f e in
      let pat_vars pat =
        let rec collect = function
          | LA.VarPat (_, id) ->
            if StringSet.mem id ctx.constructors then [] else [id]
          | LA.Pat (_, _, pats) -> List.concat_map collect pats
        in collect pat
      in
      let* warnings2 =
        Res.seq (List.map (fun (pat, items) ->
          let ctx' = ctx_add_matched_pattern_vars ctx_lazy e (pat_vars pat) in
          let* (ws, _) = check_items ctx' ~tc_ctx ~in_lemma f items props in
          Ok ws) arms)
      in
      Ok (warnings1 @ List.flatten warnings2)
    | LA.RestartBlock (_, l, e) ->
      let* () = Res.seq_ (List.map no_item_illegal_in_restart_block l) in
      let* warnings1 = check_expr ctx f e in
      let* (warnings2, _) = check_items ctx ~tc_ctx ~in_lemma f l props in
      Ok (warnings1 @ warnings2)
    | LA.FrameBlock (pos, vars, nes, nis) ->
      let var_ids = List.map snd vars in
      let nes = List.map (fun x -> LA.Body x) nes in
      (Res.seq_ (List.map (no_assert_in_frame_init pos) nes)) >>
      (Res.seq_ (List.map (fun (p, v) -> no_a_dangling_identifier ctx p v) vars)) >>
      (*  Make sure 'nes' and 'nis' LHS vars are in 'vars_ids' *)
      (Res.seq_ (List.map (check_frame_vars pos var_ids) nis)) >>
      (Res.seq_ (List.map (check_frame_vars pos var_ids) nes)) >> 
      let* (warnings1, props) = check_items ctx ~tc_ctx ~in_lemma (fun _ e -> no_temporal_operator "frame block initializations" e) nes props in
      let* (warnings2, props) = check_items ctx ~tc_ctx ~in_lemma f nes props in
      let* (warnings3, _) = (check_items ctx ~tc_ctx ~in_lemma f nis) props in
      Ok (warnings1 @ warnings2 @ warnings3)
    | Body (Assert (_, e))
    | AnnotProperty (_, _, e, _) -> (check_expr ctx f e)
    | AnnotMain _ -> Ok ([])
    | LA.Auto pos ->
      if in_lemma then Ok ([]) else syntax_error pos MisplacedAuto
  in
  (* Check for duplicate properties *)
  let* props =
    Res.seq_chain
      (fun properties item -> over_props properties item)
      props
      items
  in  
  let* warnings = Res.seq (List.map (check_item ctx tc_ctx f) items) in 
    (Ok (List.flatten warnings, props))

and check_struct_items ctx items =
  let r items = check_struct_items ctx items in
  match items with
  | [] -> Ok ()
  | (SingleIdent (pos, id)) :: tail ->
    no_assignment_to_pattern_var ctx pos id >> no_a_dangling_identifier ctx pos id >> r tail
  | ArrayDef _ :: _ -> assert false (* rejected by [no_array_definitions] *)
  | (TupleStructItem (pos, _)) :: _
  | (TupleSelection (pos, _, _)) :: _
  | (FieldSelection (pos, _, _)) :: _
  | (ArraySliceStructItem (pos, _, _)) :: _
    -> syntax_error pos UnsupportedAssignment

(* Within a frame block, make sure vars in the LHS of 'ni' appear somehwere in 'vars'  *)
and check_frame_vars pos vars ni = 
  let vars_of_ni = List.map snd (LAH.defined_vars_with_pos ni) in
  let unlisted = 
    H.HStringSet.diff (H.HStringSet.of_list vars_of_ni) (H.HStringSet.of_list vars)
  in
  match H.HStringSet.choose_opt unlisted with
  | None -> Res.ok ()
  | Some var -> syntax_error pos (MisplacedVarInFrameBlock var)

(* The items of a restart block become the body of a node of their own, which
   has no properties, main annotation or frame blocks *)
and no_item_illegal_in_restart_block = function
  | LA.AnnotProperty (pos, _, _, _) -> syntax_error pos (IllegalInRestartBlock "Properties")
  | LA.AnnotMain (pos, _) -> syntax_error pos (IllegalInRestartBlock "Main annotations")
  | LA.FrameBlock (pos, _, _, _) -> syntax_error pos (IllegalInRestartBlock "Frame blocks")
  | LA.IfBlock (_, _, l1, l2) | LA.WhenBlock (_, _, l1, l2) ->
    Res.seq_ (List.map no_item_illegal_in_restart_block (l1 @ l2))
  | LA.MatchBlock (_, _, arms, _) ->
    Res.seq_ (List.map no_item_illegal_in_restart_block (List.concat_map snd arms))
  | LA.RestartBlock (_, l, _) -> Res.seq_ (List.map no_item_illegal_in_restart_block l)
  | LA.Body _ | LA.Auto _ -> Res.ok ()

(* A restart resets the state of the items of a restart block. A function has
   no state, so a restart block has no meaning in it *)
and no_restart_block decl_ctx = function
  | LA.RestartBlock (pos, _, _) ->
    syntax_error pos (IllegalRestartBlock decl_ctx)
  | LA.IfBlock (_, _, l1, l2) | LA.WhenBlock (_, _, l1, l2) ->
    Res.seq_ (List.map (no_restart_block decl_ctx) (l1 @ l2))
  | LA.MatchBlock (_, _, arms, _) ->
    Res.seq_ (List.map (no_restart_block decl_ctx) (List.concat_map snd arms))
  | LA.FrameBlock (_, _, _, nis) -> Res.seq_ (List.map (no_restart_block decl_ctx) nis)
  | LA.Body _ | LA.AnnotProperty _ | LA.AnnotMain _ | LA.Auto _ -> Res.ok ()

and no_assert_in_frame_init pos = function
  | LA.Body (Assert _) -> syntax_error pos MisplacedAssertInFrameBlock
  | _ -> Res.ok ()


and check_contract: bool -> context -> (context -> LA.expr -> ([> warning] list, ([> error] as 'a)) result) -> 
  (context -> LA.lustre_type -> ([> warning] list, 'a) result) ->
  LA.contract -> StringSet.t -> ([> warning] list * StringSet.t, 'a) result 
= fun is_contract_node ctx f oqv_on_ty (_, contract) props ->
  let ctx = build_contract_ctx ctx contract in
  let check_list e = Res.seq (List.map (check_expr ctx f) e) in
  let check_contract_item ctx f = function
    | LA.Assume (_, _, _, e) -> check_expr ctx f e
    | Guarantee (_, _, _, e) -> check_expr ctx f e
    | Mode (_, _, rs, gs) ->
      let rs = List.map (fun (_, _, e) -> e) rs in
      let gs = List.map (fun (_, _, e) -> e) gs in
      let* warnings1 = check_list rs in
      let* warnings2 = check_list gs in 
      Ok (List.flatten warnings1 @ List.flatten warnings2)
    | GhostVars (_, GhostArrayDef _, _) -> assert false (* introduced after this pass, by lustreDesugarArrayComprehensions *)
    | GhostVars (_, GhostVarDec (_, l), e) ->
      let* warnings1 = Res.seq (List.map (fun (p, id, ty) -> 
        no_invalid_underscore id p >>
        oqv_on_ty ctx ty
      ) l) in
      let* warnings2 = check_expr ctx f e in
      Ok (List.flatten warnings1 @ warnings2)
    | AssumptionVars (pos, _) ->
      if not is_contract_node then Ok ([])
      else syntax_error pos AssumptionVariablesInContractNode
    | GhostConst decl -> (
      let* warnings1 =
        match decl with
        | LA.FreeConst (p, id, ty) -> 
          no_invalid_underscore id p >>
          oqv_on_ty ctx ty
        | LA.TypedConst (p, id, _, ty) -> 
          no_invalid_underscore id p >>
          oqv_on_ty ctx ty
        | LA.UntypedConst _ -> Ok []
      in
      match decl with
      | LA.FreeConst _ -> Ok warnings1
      | UntypedConst (_, i, e)
      | TypedConst (_, i, e, _) ->
        let* warnings2 = check_const_expr_decl i ctx e in
        Ok (warnings1 @ warnings2)
    )
    | ContractCall (pos, node_id, ty_args, args, outputs) -> (
      if StringMap.mem (NI.get_internal_name node_id) ctx.contracts then (
        (* The expressions a type argument embeds are checked nowhere else *)
        let* warnings1 = Res.seq (List.map (check_ty ctx f) ty_args) in
        Res.seqM (fun x _ -> x) () (List.map
           (no_a_dangling_identifier ctx pos) outputs) >>
        let* warnings2 = check_expr_list ctx f args in
        Ok (List.flatten warnings1 @ warnings2)
      )
      else syntax_error pos (UndefinedContract (NI.get_internal_name node_id))
    )
    | Decreases (_, e) -> check_expr ctx f e
  in
  let* props =
  Res.seq_chain
    (fun props item -> over_contract_props props item)
    props
    contract
  in
  let* warnings = Res.seq (List.map (check_contract_item ctx f) contract) in 
  Ok(List.flatten warnings, props)

and check_ty ctx f = function 
| LA.RefinementType (_, (_, i, ty), expr) -> 
  let ctx = ctx_enter_refinement ctx i (Some ty) in
  check_expr ctx f expr
| GroupType (_, tys) 
| TupleType (_, tys) -> 
  let* warnings = Res.seq (List.map (check_ty ctx f) tys) in 
  Res.ok (List.flatten warnings)
| Map (_, _, ty1, ty2) 
| TArr (_, ty1, ty2) -> 
  let* warnings = Res.seq (List.map (check_ty ctx f) [ty1; ty2]) in 
  Res.ok (List.flatten warnings)
| Set (_, _, ty) -> 
  check_ty ctx f ty
| ArrayType (_, (ty, expr)) -> 
  let* warnings1 = check_ty ctx f ty in 
  let* warnings2 = check_expr ctx f expr in 
  Res.ok (warnings1 @ warnings2)
| RecordType (_, _, tis) -> 
  let* warnings = Res.seq (List.map (fun (_, _, ty) -> check_ty ctx f ty) tis) in 
  Res.ok (List.flatten warnings)
(* The type arguments of a user type are written at the use site, so they are
   checked here rather than at the declaration of the type *)
| UserType (_, ty_args, _) ->
  let* warnings = Res.seq (List.map (check_ty ctx f) ty_args) in
  Res.ok (List.flatten warnings)
| Int _ | Bool _ | SBitVector _ | UBitVector _ 
| Real _ | AbstractType _ | EnumType _
| History _ -> Res.ok []
| ADT (_, _, cons) ->
  let tys = List.concat_map (fun (_, flds) -> List.map snd flds) cons in
  let* warnings = Res.seq (List.map (check_ty ctx f) tys) in
  Res.ok (List.flatten warnings)



and check_pattern_no_duplicates ctx pat =
  let rec collect = function
    | LA.VarPat (pos, id) ->
      if StringSet.mem id ctx.constructors then [] else [(pos, id)]
    | LA.Pat (_, _, pats) -> List.concat_map collect pats
  in
  let rec check seen = function
    | [] -> Ok ()
    | (pos, id) :: rest ->
      if (List.mem id seen && not (id = HString.mk_hstring "_")) 
      then syntax_error pos (DuplicatePatternVariable id)
      else check (id :: seen) rest
  in
  check [] (collect pat)

and check_expr: context -> (context -> LA.expr -> ([> warning] list, ([> error] as 'a)) result) ->
  LA.expr -> ([> warning] list, 'a) result = fun ctx f (expr:LustreAst.expr) ->
  let lazy_ite ctx e =
    (f ctx e)
  in
  let lazy_match ctx e =
    (f ctx e)
  in
  let res = f ctx expr in
  let check = function
    | LA.FieldProject (_, e, _, _)
    | UnaryOp (_, _, e)
    | ConvOp (_, _, e)
    | Extract (_, e, _, _)
    | Pre (_, e) -> 
      check_expr ctx f e 
    | TypeAscription (_, e, LA.RefinementType (_, (_, i, ty), pred)) ->
      let* warnings1 = check_expr ctx f e in
      let* warnings2 = check_expr (ctx_add_ascription_var ctx i (Some ty)) f pred in
      Res.ok (warnings1 @ warnings2)
    | TypeAscription (_, e, ty) ->
      let* warnings1 = check_expr ctx f e in
      let* warnings2 = check_ty ctx f ty in
      Res.ok (warnings1 @ warnings2)
    | Quantifier (_, _, vars, e) ->
      let over_vars (warnings, ctx) (_, i, ty) = 
        let* warnings2 = check_ty ctx f ty in
        Res.ok (warnings @ warnings2, ctx_add_quant_var ctx i (Some ty))
      in
      let* (warnings, ctx) = Res.seq_chain over_vars ([], ctx) vars in
      let* _ = check_quantified_vars ctx vars in
      let* warnings2 = check_expr ctx f e in 
      Res.ok (warnings @ warnings2)
    | ArrayComprehension (_, bs, _)
      when List.exists (fun (_, i, _) ->
             List.length (List.filter (fun (_, j, _) -> HString.equal i j) bs) > 1) bs ->
      let (pos, i, _) =
        List.find (fun (_, i, _) ->
          List.length (List.filter (fun (_, j, _) -> HString.equal i j) bs) > 1) bs
      in
      syntax_error pos (DuplicateComprehensionIndex i)
    | ArrayComprehension (_, bs, _)
      when List.exists (fun (_, _, n) -> LA.is_unbounded_size n) bs ->
      let (pos, i, _) = List.find (fun (_, _, n) -> LA.is_unbounded_size n) bs in
      syntax_error pos (UnboundedComprehensionIndex i)
    | ArrayComprehension (_, bs, _)
      when List.exists (fun (_, _, n) -> LA.is_missing_size n) bs ->
      let (pos, i, _) = List.find (fun (_, _, n) -> LA.is_missing_size n) bs in
      syntax_error pos (MissingComprehensionSize i)
    (* A bound extends over the operators of lower precedence than '<', such
       as 'and', which make a Boolean: '(x foreach i < 3 and x)' bounds 'i' by
       '3 and x' *)
    | ArrayComprehension (_, bs, _)
      when List.exists (fun (p, _, n) -> LA.is_bounded_index p && is_boolean_operation n) bs ->
      let (pos, i, n) =
        List.find (fun (p, _, n) -> LA.is_bounded_index p && is_boolean_operation n) bs
      in
      syntax_error pos (BooleanComprehensionSize (i, n))
    (* A size is outside the scope of the index variables, which a bound such
       as 'j < i' would suggest otherwise. A size after the comprehension, as in
       '(e foreach i, k)^i^2', is clearly outside it, and may name a constant
       that has the name of an index variable. *)
    | ArrayComprehension (_, bs, _)
      when List.exists (fun (p, _, n) ->
             LA.is_bounded_index p
             && List.exists (fun (_, j, _) ->
                  LA.SI.mem j (LAH.vars_without_node_call_ids n)) bs) bs ->
      let (pos, i, n) =
        List.find (fun (p, _, n) ->
          LA.is_bounded_index p
          && List.exists (fun (_, j, _) ->
               LA.SI.mem j (LAH.vars_without_node_call_ids n)) bs) bs
      in
      let (_, j, _) =
        List.find (fun (_, j, _) -> LA.SI.mem j (LAH.vars_without_node_call_ids n)) bs
      in
      syntax_error pos (ComprehensionSizeMentionsIndex (i, j))
    | ArrayComprehension (_, bs, e) ->
      (* The index variables are subject to the restrictions of the indices of
         an array definition, which the comprehension is compiled to. An index
         is symbolic when the size of its dimension mentions a free constant or
         a local, such as a constant input. *)
      let over_binders (warnings, ctx) (_, i, n) =
        let* warnings2 = check_expr ctx f n in
        let is_symbolic =
          LA.SI.exists
            (fun v -> StringMap.mem v ctx.free_consts || StringMap.mem v ctx.locals)
            (LAH.vars_without_node_call_ids n)
        in
        let ctx =
          if is_symbolic then ctx_add_symbolic_array_index ctx i None
          else ctx_add_array_index ctx i None
        in
        Res.ok (warnings @ warnings2, ctx)
      in
      let* (warnings, ctx) = Res.seq_chain over_binders ([], ctx) bs in
      let* warnings2 = check_expr ctx f e in
      Res.ok (warnings @ warnings2)
    | BinaryOp (_, (AndThen | OrElse | LazyImpl as op), e1, e2) ->
      (* The right operand is evaluated lazily, like a branch of a
         when-then-else expression, so the left operand plays the role of
         the guard *)
      let ctx_lazy = ctx_add_lazy_vars_from_guard ctx (lazy_op_polarity op) e1 in
      let* warnings1 = (check_expr ctx f e1) in 
      let* warnings2 = (check_expr ctx_lazy lazy_ite e2) in 
      Ok (warnings1 @ warnings2)
    | BinaryOp (_, _, e1, e2)
    | CompOp (_, _, e1, e2)
    | IndexAccess (_, e1, e2, _)
    | Arrow (_, e1, e2)
    | Fby (_, e1, e2) ->
      let* warnings1 = (check_expr ctx f e1) in 
      let* warnings2 = (check_expr ctx f e2) in 
      Ok (warnings1 @ warnings2)
    | ArrayConstr (p, e1, e2) as e -> 
      let* warnings1 = (check_expr ctx f e1) in 
      let* warnings2 = (check_expr ctx f e2) in 
      let ivars = 
        StringMap.bindings ctx.array_indices @ StringMap.bindings ctx.symbolic_array_indices 
        |> List.map fst |> LA.SI.of_list
      in
      let num_ivars = LA.SI.cardinal ivars in
      let evars = LustreAstHelpers.vars_without_node_call_ids e1 in 
      let ie_vars = LA.SI.inter ivars evars in 
      let num_ie_vars = LA.SI.cardinal ie_vars in
      (* Disallow inductive variables in ArrayConstrs if the array is multidimensional *)
      if num_ivars >= 2 && num_ie_vars >= 1 
      then syntax_error p (InductiveVarsWithArrayConstr e) 
      else Ok (warnings1 @ warnings2)
    | TernaryOp (_, Ite, e1, e2, e3) -> 
      let* warnings1 = (check_expr ctx f e1) in
      let* warnings2 = (check_expr ctx f e2) in 
      let* warnings3 = (check_expr ctx f e3) in 
      Ok (warnings1 @ warnings2 @ warnings3)
    | TernaryOp (_, LazyIte, e1, e2, e3) -> 
      let ctx_then = ctx_add_lazy_vars_from_guard ctx Holds e1 in
      let ctx_else = ctx_add_lazy_vars_from_guard ctx Fails e1 in
      let* warnings1 = (check_expr ctx f e1) in
      let* warnings2 = (check_expr ctx_then lazy_ite e2) in
      let* warnings3 = (check_expr ctx_else lazy_ite e3) in
      Ok (warnings1 @ warnings2 @ warnings3)
    | GroupExpr (_, _, e)
    | Call (_, _, _, e)
      -> check_expr_list ctx f e
    | RecordExpr (_, _, _, e)
      -> let e = List.map (fun (_, e) -> e) e in check_expr_list ctx f e
    | Restart (_, e1, e2) ->
      let* warnings1 = (check_expr ctx f e1) in
      let* warnings2 = (check_expr ctx f e2) in
      Ok (warnings1 @ warnings2)
    | RestartEvery (_, _, e1, e2) -> 
      let* warnings1 = (check_expr_list ctx f e1) in 
      let* warnings2 = (check_expr ctx f e2) in
      Ok (warnings1 @ warnings2)
    | StructUpdate (_, e1, l, e2) ->
      let* warnings1 = (check_expr ctx f e1) in 
      let* warnings2 = match e2 with 
      | Some e2 -> check_expr ctx f e2 
      | None -> Res.ok [] 
      in
      let l =
         List.filter_map
          (function | LA.Label _ -> None | Index (_, e, _)
                    | GenericIndex (_, e) | MapIndex (_, e) | SetIndex (_, e) ->
          (* Procrastinate on dangling identifier checks for lone Ident expressions 
             until type checking. This is necessary because we don't have the 
             right context to distinguish a dangling identifier from one referencing 
             a record type field *)
          match e with 
          | LA.Ident (_, _) -> None 
          | _ -> Some e) l
       in
       let* warnings3 = check_expr_list ctx f l in 
       Ok (warnings1 @ warnings2 @ warnings3)
    | AnyOp (pos, (_, i, ty), e) 
    | ChooseOp (pos, (_, i, ty), e) -> 
      let* warnings1 = check_ty ctx f ty in 
      let extn_ctx = ctx_add_binder (ctx_add_local ctx i (Some ty)) i false in
      let warnings2 = 
        (* When using "any <type>" (e.g. "any int") syntax, the parser automatically 
           generates a bound variable with (NI.get_internal_name node_id) "_" that is trivially unused in 'e' *)
        if not (LAH.expr_contains_id i e) && not (i = HString.mk_hstring "_")
        then [mk_warning pos (UnusedBoundVariableWarning i)] 
        else []
      in
      let* warnings3 = (check_expr extn_ctx f e) in
      Ok (warnings1 @ warnings2 @ warnings3)
    | EmptyMap (_, Some (kt, vt)) -> 
      let* warnings1 = check_ty ctx f kt in
      let* warnings2 = check_ty ctx f vt in 
      Res.ok (warnings1 @ warnings2) 
    | EmptySet (_, Some ty) -> 
      check_ty ctx f ty
    | Ident (p, id) -> 
      let* () = no_invalid_underscore id p in 
      Res.ok []
    | Last (_, _) -> Res.ok []
    | ModeRef _ | Const _ | EmptyMap _ | EmptySet _ -> Ok ([])
    | Match (_, e, arms, _) ->
      let* () = Res.seq_ (List.map (fun (pat, _) -> check_pattern_no_duplicates ctx pat) arms) in
      let* warnings1 = check_expr ctx f e in
      (* Arms are evaluated lazily, so the scrutinee plays the role of the
         guard, as for a match block *)
      let ctx_lazy = ctx_add_lazy_vars_from_guard ctx Matches e in
      let pat_vars pat =
        let rec collect = function
          | LA.VarPat (_, id) ->
            if StringSet.mem id ctx.constructors then [] else [id]
          | LA.Pat (_, _, pats) -> List.concat_map collect pats
        in collect pat
      in
      let* warnings2 = Res.seq (List.map (fun (pat, body) ->
        let ctx' = ctx_add_matched_pattern_vars ctx_lazy e (pat_vars pat) in
        let* warnings = check_expr ctx' f body in 
        let* warnings' = check_expr ctx' lazy_match body in 
        Res.ok (warnings @ warnings')
      ) arms) in
      Ok (warnings1 @ List.flatten warnings2)
    | ADTTerm (_, ty_args, _, args) ->
      let* warnings1 = check_expr_list ctx f args in
      let* warnings2 = Res.seq (List.map (check_ty ctx f) ty_args) in
      Ok (warnings1 @ List.flatten warnings2)
    | AbstractSymConst _ -> assert false 
    | ADTTester (_, e, _) -> check_expr ctx f e
  in
  let* warnings1 = res in
  let* warnings2 = check expr in
  Ok (warnings1 @ warnings2)

and check_expr_list ctx f l =
  let* warnings = Res.seq (List.map (check_expr ctx f) l) in 
  Ok(List.flatten warnings)

and ovq_check_expr inlinable_funcs tc_ctx ctx = function
(* A restart is abstracted into a call to a node (see LustreGenNodes), which
   is expanded into one instance per index when an index variable appears in
   the expression or the restart condition. A symbolic array index has no
   known number of values to expand over. The restart is only dropped when
   the expression has no state and the condition calls nothing (see
   [LustreGenNodes.droppable_condition]). *)
| LA.Restart (pos, e, r) when
    Option.is_some (LAH.has_pre_or_arrow e) || Ctx.expr_contains_node_call tc_ctx e
    || not (NI.Set.is_empty (LAH.calls_of_expr r)) ->
  let vars =
    LA.SI.union (LAH.vars_without_node_call_ids e) (LAH.vars_without_node_call_ids r)
  in
  (match
    List.find_opt (fun v -> StringMap.mem v ctx.symbolic_array_indices)
      (LA.SI.elements vars)
  with
  | Some v -> syntax_error pos (SymbolicArrayIndexInRestart v)
  | None -> Ok [])
(* A temporal branch of a lazy construct is abstracted into a call to a node
   (see [LustreGenNodes.abstract_temporal_branch]), which is subject to the
   same restrictions as an explicit call under a lazy guard (see below). A
   branch whose guard does not change over time is kept in place instead. *)
| LA.TernaryOp (_, LazyIte, c, e2, e3) ->
  check_temporal_branches ctx c [[], Holds, e2; [], Fails, e3]
| LA.BinaryOp (_, (AndThen | OrElse | LazyImpl as op), e1, e2) ->
  check_temporal_branches ctx e1 [[], lazy_op_polarity op, e2]
| LA.Match (_, e, arms, _) ->
  let arm (pat, body) =
    List.map fst (LAH.pat_bound_vars_with_pos pat), Matches, body
  in
  check_temporal_branches ctx e (List.map arm arms)
| LA.Call (pos, tys, node_id, args) ->
  if StringSet.mem (NI.get_name node_id) ctx.constructors then 
    ovq_check_expr inlinable_funcs tc_ctx ctx (ADTTerm (pos, tys, (NI.get_name node_id), args)) 
  else 
  let inlinable_funcs = 
    List.map NI.get_internal_name (NI.Set.elements inlinable_funcs) 
    |> LA.SI.of_list 
  in
  (* Such a function cannot be inlined, but a call to it applied to quantified
     variables is compiled to an application of its functional symbol (see
     [LustreAstNormalizer.mk_fresh_qcall]) rather than to a node instance, so
     quantified variables are allowed in its arguments. A symbolic array index
     is not: only the arguments of an inlined call are given the index
     variable itself. *)
  let is_uf_callable =
    StringSet.mem (NI.get_internal_name node_id) ctx.uf_callable_funcs
    && ctx.uf_callable_instance ~caller_ty_params:ctx.ty_params node_id tys
  in
  let is_non_inlinable =
    not (LA.SI.mem (NI.get_internal_name node_id) inlinable_funcs)
  in
  let quant_vars_allowed = not is_non_inlinable || is_uf_callable in
  let vars =
    List.fold_left
      (fun acc e -> LA.SI.union acc (LAH.vars_without_node_call_ids e))
      LA.SI.empty
      args
  in
  let over_vars j =
    let found_quant_in_non_inlinable =
      StringMap.mem j ctx.quant_vars && not quant_vars_allowed
    in
    let found_symbolic_index_in_non_inlinable =
      StringMap.mem j ctx.symbolic_array_indices &&
      is_non_inlinable
    in
    (* A pattern variable bound by matching a quantified variable stands for
       it (see [quant_deps]) *)
    let quant_of_pattern_var =
      if quant_vars_allowed then None
      else StringMap.find_opt j ctx.quant_pattern_vars
    in
    (match found_quant_in_non_inlinable, found_symbolic_index_in_non_inlinable with
    | true, _ -> syntax_error pos (QuantifiedVariableInNodeArgument (j, (NI.get_internal_name node_id)))
    | _, true -> syntax_error pos (SymbolicArrayIndexInNodeArgument (j, (NI.get_internal_name node_id)))
    | false, false ->
      match quant_of_pattern_var with
      | Some q ->
        syntax_error pos
          (QuantifiedPatternVariableInNodeArgument (j, q, NI.get_internal_name node_id))
      | None -> Ok [])
  in
  (* The instance of a call to a function under the lazy guards, activated
     where some values of the quantified variables make them hold (see
     [ctx_add_lazy_vars_from_guard]), has the output of the instance for each
     of these values the guards select, whichever they are: a function has no
     state *)
  let is_function =
    StringMap.mem (NI.get_internal_name node_id) ctx.functions
  in
  let over_lazy_context =
    if not is_non_inlinable || LA.SI.is_empty ctx.lazy_cond_vars then
      Ok []
    else
      match if is_function then None else quant_var_in_lazy_guard ctx with
      | Some v ->
        syntax_error pos (QuantifiedVariableInLazyGuardedNodeCall (v, (NI.get_internal_name node_id)))
      | None -> (
        match symbolic_index_in_lazy_guard ctx with
        | Some v ->
          syntax_error pos (SymbolicArrayIndexInLazyGuardedNodeCall (v, (NI.get_internal_name node_id)))
        | None -> Ok []
      )
  in
  let check = List.map over_vars (LA.SI.elements vars) in
  List.fold_left (>>) (Ok []) (check @ [over_lazy_context])
| LA.TypeAscription (pos, expr, ty) -> 
  let args = [expr] in 
  let ty = Ctx.expand_type_syn tc_ctx ty in
  let is_inlinable_e e = 
    match LAH.has_pre_or_arrow e with 
    | Some _ -> false 
    | None -> not (Ctx.expr_contains_node_call tc_ctx e)
  in 
  let is_inlinable = LAH.fold_lustre_ty is_inlinable_e true (&&) ty in 
  let vars =
    List.fold_left
      (fun acc e -> LA.SI.union acc (LAH.vars_without_node_call_ids e))
      LA.SI.empty
      args
  in
  let over_vars j =
    let found_quant_in_non_inlinable =
      StringMap.mem j ctx.quant_vars && not is_inlinable
    in
    let found_symbolic_index_in_non_inlinable =
      StringMap.mem j ctx.symbolic_array_indices &&
      not is_inlinable
    in
    (match found_quant_in_non_inlinable, found_symbolic_index_in_non_inlinable with
    | true, _ -> syntax_error pos (QuantifiedVariableInTypeAscription j)
    | _, true -> syntax_error pos (SymbolicArrayIndexInTypeAscription j)
    | false, false -> Ok [])
  in
  let check = List.map over_vars (LA.SI.elements vars) in
  List.fold_left (>>) (Ok []) check
(* An any/choose operator is abstracted into a node (see LustreGenNodes), which
   cannot take a quantified variable as an argument, as for a node call *)
| LA.AnyOp (pos, (_, i, ty), e) -> no_quant_var_in_any_op ctx pos "an 'any'" i ty e
| LA.ChooseOp (pos, (_, i, ty), e) -> no_quant_var_in_any_op ctx pos "a 'choose'" i ty e

| _ -> Ok []

(* A refinement or ascription binder is the input of the node an any/choose in
   its predicate is abstracted into, so it is not quantified there *)
and no_quant_var_in_any_op ctx pos op i ty e =
  let is_quantified v =
    StringMap.mem v ctx.quant_vars
    && not (StringSet.mem v ctx.refinement_vars || StringSet.mem v ctx.ascription_vars)
  in
  let vars =
    LA.SI.union (LAH.vars_of_type ty) (LA.SI.remove i (LAH.vars_without_node_call_ids e))
    |> LA.SI.elements
  in
  match List.find_opt is_quantified vars with
  | Some v -> syntax_error pos (QuantifiedVariableInAnyOp (v, op))
  | None ->
    (* A pattern variable bound by matching a quantified variable stands for it *)
    match List.find_map (fun v ->
      StringMap.find_opt v ctx.quant_pattern_vars |> Option.map (fun q -> (v, q))) vars
    with
    | Some (v, q) -> syntax_error pos (QuantifiedPatternVariableInAnyOp (v, q, op))
    | None -> Ok []

(* Each branch comes with the variables its pattern binds, if any, and how
   the guard selects it *)
and check_temporal_branches ctx guard branches =
  if guard_is_time_invariant ctx guard then Ok [] else
  let check_branch (pat_vars, polarity, e) =
    let ctx = ctx_add_lazy_vars_from_guard ctx polarity guard in
    match LAH.has_pre_or_arrow e with
    | None -> Ok []
    | Some pos -> (
      (* The branch lies inside the node an ascription is abstracted into, so
         the bound variable of the ascription is not quantified there *)
      match quant_var_in_lazy_guard ~ascription_vars_allowed:true ctx with
      | Some v -> syntax_error pos (QuantifiedVariableInLazyGuardedTemporalBranch v)
      | None -> (
        match symbolic_index_in_lazy_guard ctx with
        | Some v -> syntax_error pos (SymbolicArrayIndexInLazyGuardedTemporalBranch v)
        | None -> (
          (* As for an argument of a node call, a symbolic array index in the
             branch has no known number of values to expand the call over. A
             quantified variable in the branch is rejected when the branch is
             abstracted (see [LustreGenNodes.abstract_temporal_branch]), but a
             pattern variable that stands for one (see [quant_deps]) has to
             be rejected here, since that pass does not know it. The variables
             of the pattern of an arm are bound inside the branch. *)
          let vars =
            LA.SI.diff (LAH.vars_without_node_call_ids e) (LA.SI.of_list pat_vars)
          in
          match
            List.find_opt (fun v -> StringMap.mem v ctx.symbolic_array_indices)
              (LA.SI.elements vars)
          with
          | Some v -> syntax_error (LAH.pos_of_expr e) (SymbolicArrayIndexInTemporalBranch v)
          | None -> (
            match
              List.find_map
                (fun v ->
                  Option.map (fun q -> v, q)
                    (StringMap.find_opt v ctx.quant_pattern_vars))
                (LA.SI.elements vars)
            with
            | Some (v, q) ->
              syntax_error (LAH.pos_of_expr e)
                (QuantifiedPatternVariableInTemporalBranch (v, q))
            | None -> Ok []))))
  in
  List.fold_left (>>) (Ok []) (List.map check_branch branches)

(* Check types for quantified variables in calls to non-inlinable functions. 
   In particular, refinement type bound variables that refer to array/map/set elements 
   are treated as quantified because they will be quantified in the generated properties *)
and oqv_check_type tc_ctx inlinable_funcs is_nested ctx ty =
  let ovq = ovq_check_expr inlinable_funcs tc_ctx in
  match ty with
  | LA.RefinementType (_, (_, i, inner_ty), e) ->
    let ctx_here =
      if is_nested then ctx_enter_refinement ctx i (Some inner_ty)
      else { ctx with binders = StringMap.map (fun _ -> false) ctx.binders }
    in
    let* warnings1 = check_expr ctx_here ovq e in
    (* The bound variable is not in scope in its own type *)
    let* warnings2 = oqv_check_type tc_ctx inlinable_funcs is_nested ctx inner_ty in
    Ok (warnings1 @ warnings2)
  | LA.ArrayType (_, (b_ty, sz)) ->
    let* warnings1 = check_expr ctx ovq sz in
    let* warnings2 = oqv_check_type tc_ctx inlinable_funcs true ctx b_ty in
    Ok (warnings1 @ warnings2)
  | LA.Map (_, _, kt, vt) ->
    let* warnings1 = oqv_check_type tc_ctx inlinable_funcs true ctx kt in
    let* warnings2 = oqv_check_type tc_ctx inlinable_funcs true ctx vt in
    Ok (warnings1 @ warnings2)
  | LA.Set (_, _, t) ->
    oqv_check_type tc_ctx inlinable_funcs true ctx t
  | LA.TupleType (_, tys) | LA.GroupType (_, tys) ->
    let* warnings1 = Res.seq (List.map (oqv_check_type tc_ctx inlinable_funcs true ctx) tys) in
    Ok (List.flatten warnings1)
  | LA.RecordType (_, _, tis) ->
    let* warnings1 =
      Res.seq (List.map (fun (_, _, t) -> oqv_check_type tc_ctx inlinable_funcs true ctx t) tis)
    in
    Ok (List.flatten warnings1)
  | LA.TArr (_, a, r) ->
    let* warnings1 = oqv_check_type tc_ctx inlinable_funcs true ctx a in
    let* warnings2 = oqv_check_type tc_ctx inlinable_funcs true ctx r in
    Ok (warnings1 @ warnings2)
  | LA.UserType (_, ty_args, _) ->
    let* warnings1 = Res.seq (List.map (oqv_check_type tc_ctx inlinable_funcs is_nested ctx) ty_args) in
    Ok (List.flatten warnings1)
  | LA.History (_, id) -> (
      match Ctx.lookup_ty tc_ctx id with
      | Some ty' -> oqv_check_type tc_ctx inlinable_funcs is_nested ctx ty'
      | None -> Ok [])
  | LA.Int _ | LA.Bool _ | LA.Real _ | LA.SBitVector _ | LA.UBitVector _
  | LA.AbstractType _ | LA.EnumType _ ->
    Ok []
  | LA.ADT (_, _, cons) ->
    let tys = List.concat_map (fun (_, flds) -> List.map snd flds) cons in
    let* warnings = Res.seq (List.map (oqv_check_type tc_ctx inlinable_funcs is_nested ctx) tys) in
    Ok (List.flatten warnings)

let oqv_check_inputs oqv_on_ty base_ctx inputs =
  let* warnings1 =
    Res.seq (List.map (fun (p, id, ty, _, _) -> 
      let* _ = no_invalid_underscore id p in 
      oqv_on_ty base_ctx ty
    ) inputs)
  in
  Ok (List.flatten warnings1)

let oqv_check_outputs oqv_on_ty base_ctx outputs =
  let* warnings1 =
    Res.seq (List.map (fun (p, id, ty, _) -> 
      let* _ = no_invalid_underscore id p in 
      oqv_on_ty base_ctx ty
    ) outputs)
  in
  Ok (List.flatten warnings1)

let oqv_check_locals oqv_on_ty base_ctx locals =
  let* warnings1 =
    Res.seq
      (List.map
         (function
           | LA.NodeConstDecl (_, FreeConst (p, id, ty))
           | LA.NodeConstDecl (_, TypedConst (p, id, _, ty)) ->
             let* _ = no_invalid_underscore id p in 
             oqv_on_ty base_ctx ty
           | LA.NodeConstDecl (_, UntypedConst _) -> Ok []
           | LA.NodeVarDecl (_, (p, id, ty, _)) ->
             let* _ = no_invalid_underscore id p in 
             oqv_on_ty base_ctx ty)
         locals)
  in
  Ok (List.flatten warnings1)

let oqv_check_node_decl ?(in_lemma=false) inlinable_funcs ctx tc_ctx (_, _, _, ty_params, inputs, outputs, locals, items, contract) =
  let ctx = { ctx with ty_params } in
  let props = StringSet.empty in
  let ctx_io = build_local_ctx ctx [] inputs outputs in
  let oqv_on_ty ctx ty = oqv_check_type tc_ctx inlinable_funcs false ctx ty in
  let* warnings1 = oqv_check_inputs oqv_on_ty ctx_io inputs in
  let* warnings2 = oqv_check_outputs oqv_on_ty ctx_io outputs in
  let* (warnings3, props) =
    match contract with
    | Some c ->
      (* Locals are not visible in contracts, so use io ctx *)
      check_contract false ctx_io (ovq_check_expr inlinable_funcs tc_ctx) oqv_on_ty c props
    | None -> Ok (([], StringSet.empty))
  in
  let ctx_full = build_local_ctx ctx locals inputs outputs in
  let* warnings4 = oqv_check_locals oqv_on_ty ctx_full locals in
  let* (warnings5, _) =
    check_items
      (build_local_ctx ctx_full locals [] [])
      ~tc_ctx:(Some tc_ctx)
      ~in_lemma
      (ovq_check_expr inlinable_funcs tc_ctx)
      items
      props
  in
  Ok (warnings1 @ warnings2 @ warnings3 @ warnings4 @ warnings5)

let oqv_check_contract_node_decl inlinable_funcs ctx tc_ctx (_, ty_params, inputs, outputs, contract) =
  let ctx = { ctx with ty_params } in
  let props = StringSet.empty in
  let ctx_io = build_local_ctx ctx [] inputs outputs in
  let oqv_on_ty ctx ty = oqv_check_type tc_ctx inlinable_funcs false ctx ty in
  let* warnings1 = oqv_check_inputs oqv_on_ty ctx_io inputs in
  let* warnings2 = oqv_check_outputs oqv_on_ty ctx_io outputs in
  let* (warnings3, _) =
    check_contract true ctx_io (ovq_check_expr inlinable_funcs tc_ctx) oqv_on_ty contract props
  in
  Ok (warnings1 @ warnings2 @ warnings3)

let oqv_check_decl: NI.Set.t -> context -> Ctx.tc_context -> LA.declaration -> ([> warning] list, [> error]) result
= fun inlinable_funcs ctx tc_ctx -> function
  | NodeDecl (_, decl) ->
    oqv_check_node_decl inlinable_funcs ctx tc_ctx decl
  | FuncDecl (_, decl, attrs) ->
    oqv_check_node_decl ~in_lemma:attrs.LA.is_lemma inlinable_funcs ctx tc_ctx decl
  | ContractNodeDecl (_, decl) ->
    oqv_check_contract_node_decl inlinable_funcs ctx tc_ctx decl
  | _ -> Ok []

let no_quant_vars_in_calls_to_non_inlinable_funcs
    tc_ctx inlinable_funcs uf_callable_funcs ast =
  let ctx = build_global_ctx ast in
  let ctx =
    { ctx with
      uf_callable_funcs =
        uf_callable_funcs
        |> NI.Set.elements
        |> List.map NI.get_internal_name
        |> StringSet.of_list;
      uf_callable_instance = LUF.uf_callable_instance tc_ctx ast }
  in
  (* The checks rerun here already reported their warnings in [syntax_check],
     on the source program, so only the errors are kept *)
  let* _ = Res.seq (List.map (oqv_check_decl inlinable_funcs ctx tc_ctx) ast) in
  Ok ()
