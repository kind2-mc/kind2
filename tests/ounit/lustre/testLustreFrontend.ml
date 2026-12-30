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

(** Testing lustre frontend expected error paths
   
   @author Andrew Marmaduke *)

open OUnit2

let load_file file = LustreInput.of_file true file

let mk_test label fn = label >:: (fun _ -> assert_bool "expected error" (fn ()))

(* *************************************************************************** *)
(*                           Lustre Parser Checks                              *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreParser error tests" >::: [
  mk_test "test imported function without body" (fun () ->
    match load_file "./lustreParser/imported_fun_no_body.luce" with
    | Error (`LustreParserError  _) -> true
    | _ -> false);
  mk_test "test imported node without body" (fun () ->
    match load_file "./lustreParser/imported_node_no_body.luce" with
    | Error (`LustreParserError  _) -> true
    | _ -> false);
  mk_test "test mode reqs by idents no self ref" (fun () ->
    match load_file "./lustreParser/mode_reqs_by_idents_no_self_ref.luce" with
    | Error (`LustreParserError  _) -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                   Lustre Ast Inline Constants Checks                        *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreAstInlineConstants error tests" >::: [
  mk_test "test access out of bounds" (fun () ->
    match load_file "./lustreAstInlineConstants/test_access_out_of_bounds.luce" with
    | Error (`LustreAstInlineConstantsError  (_, OutOfBounds _)) -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                           Lustre Syntax Checks                              *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreSyntaxChecks error tests" >::: [
  mk_test "test bad underscore" (fun () ->
    match load_file "./lustreSyntaxChecks/bad_underscore.luce" with
    | Error (`LustreSyntaxChecksError (_, InvalidUnderscore)) -> true
    | _ -> false);
  mk_test "test non-inlinable type ascription 1" (fun () ->
    match load_file "./lustreSyntaxChecks/non_inlinable_ta.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInTypeAscription _)) -> true
    | _ -> false);
  mk_test "test non-inlinable type ascription 2" (fun () ->
    match load_file "./lustreSyntaxChecks/non_inlinable_ta_2.luce" with
    | Error (`LustreSyntaxChecksError (_, SymbolicArrayIndexInTypeAscription _)) -> true
    | _ -> false);
  mk_test "test quantified variable in any" (fun () ->
    match load_file "./lustreSyntaxChecks/quant_var_in_any.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInAnyOp _)) -> true
    | _ -> false);
  mk_test "test quantified variable shadowing a constant in any" (fun () ->
    match load_file "./lustreSyntaxChecks/quant_var_shadows_const_in_any.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInAnyOp _)) -> true
    | _ -> false);
  mk_test "test quantified variable in choose" (fun () ->
    match load_file "./lustreSyntaxChecks/quant_var_in_choose.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInAnyOp _)) -> true
    | _ -> false);
  mk_test "test quant var in any type" (fun () ->
    match load_file "./lustreSyntaxChecks/quant_var_in_any_type.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInAnyOp _)) -> true
    | _ -> false);
  mk_test "test quant var shadows const in any type" (fun () ->
    match load_file "./lustreSyntaxChecks/quant_var_shadows_const_in_any_type.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInAnyOp _)) -> true
    | _ -> false);
  mk_test "test quant var in choose type" (fun () ->
    match load_file "./lustreSyntaxChecks/quant_var_in_choose_type.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInAnyOp _)) -> true
    | _ -> false);
  mk_test "test quant pattern var in any" (fun () ->
    match load_file "./lustreSyntaxChecks/quant_pattern_var_in_any.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedPatternVariableInAnyOp _)) -> true
    | _ -> false);
  mk_test "test any operator in function" (fun () ->
    match load_file "./lustreSyntaxChecks/any_op_func.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalAnyOp _)) -> true
    | _ -> false);
  mk_test "test undefined output" (fun () ->
    match load_file "./lustreSyntaxChecks/undefined_output.luce" with
    | Error (`LustreSyntaxChecksError (_, UndefinedOutput _)) -> true
    | _ -> false);
  mk_test "test any operator in contract import" (fun () ->
    match load_file "./lustreSyntaxChecks/any_op_contract_import.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalImportOfContractWithNodeCall _)) -> true
    | _ -> false);
  mk_test "test any operator in global refinement type" (fun () ->
    match load_file "./lustreSyntaxChecks/global_ref_ty_any.luce" with
    | Error (`LustreSyntaxChecksError (_, NodeCallInGlobalTypeDecl _)) -> true
    | _ -> false);
  mk_test "test unsupported arraydef" (fun () ->
    match load_file "./lustreSyntaxChecks/arraydef_bug_2.luce" with
    | Error (`LustreSyntaxChecksError (_, InductiveVarsWithArrayConstr _)) -> true
    | _ -> false);
  mk_test "test undefined local" (fun () ->
    match load_file "./lustreSyntaxChecks/undefined_local.luce" with
    | Error (`LustreSyntaxChecksError (_, UndefinedLocal _)) -> true
    | _ -> false);
  mk_test "test undefined node" (fun () ->
    match load_file "./lustreSyntaxChecks/dangling_call_in_ghost_var.luce" with
    | Error (`LustreSyntaxChecksError (_, UndefinedNode _)) -> true
    | _ -> false);
  mk_test "test undefined contract" (fun () ->
    match load_file "./lustreSyntaxChecks/dangling_contract_call.luce" with
    | Error (`LustreSyntaxChecksError (_, UndefinedContract _)) -> true
    | _ -> false);
  mk_test "test unknown contract call input" (fun () ->
    match load_file "./lustreSyntaxChecks/unknown_contract_call_input.luce" with
    | Error (`LustreSyntaxChecksError (_, DanglingIdentifier _)) -> true
    | _ -> false);
  mk_test "test unknown contract call output" (fun () ->
    match load_file "./lustreSyntaxChecks/unknown_contract_call_output.luce" with
    | Error (`LustreSyntaxChecksError (_, DanglingIdentifier _)) -> true
    | _ -> false);
  mk_test "test undeclared lhs" (fun () ->
    match load_file "./lustreSyntaxChecks/undeclared_lhs.luce" with
    | Error (`LustreSyntaxChecksError (_, DanglingIdentifier _)) -> true
    | _ -> false);
  mk_test "test inlined contract 2" (fun () ->
    match load_file "./lustreTypeChecker/inlined_contract_02.luce" with
    | Error (`LustreSyntaxChecksError (_, DanglingIdentifier _)) -> true
    | _ -> false);
  mk_test "test function with arrow in body" (fun () ->
    match load_file "./lustreSyntaxChecks/function_no_arrow_in_body.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalTemporalOperator _)) -> true
    | _ -> false);
  mk_test "test function with node call in body" (fun () ->
    match load_file "./lustreSyntaxChecks/function_no_node_call.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalNodeCall _)) -> true
    | _ -> false);
  mk_test "test function with pre in body" (fun () ->
    match load_file "./lustreSyntaxChecks/function_no_pre_in_body.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalTemporalOperator _)) -> true
    | _ -> false);
  mk_test "test function contract with temporal import" (fun () ->
    match load_file "./lustreSyntaxChecks/function_temporal_contract_import.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "test function contract importing a node call" (fun () ->
    match load_file "./lustreSyntaxChecks/function_contract_import_node_call.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalImportOfContractWithNodeCall _)) -> true
    | _ -> false);
  mk_test "test dangling identifier 2" (fun () ->
    match load_file "./lustreSyntaxChecks/test_eqn_lhs_not_defined.luce" with
    | Error (`LustreSyntaxChecksError (_, DanglingIdentifier _)) -> true
    | _ -> false);
  mk_test "test unbound identifier in contract import type argument" (fun () ->
    match load_file "./lustreSyntaxChecks/contract_import_type_arg_unbound_id.luce" with
    | Error (`LustreSyntaxChecksError (_, DanglingIdentifier _)) -> true
    | _ -> false);
  mk_test "test unbound identifier in contract import type argument within a contract" (fun () ->
    match load_file "./lustreSyntaxChecks/nested_contract_import_type_arg_unbound_id.luce" with
    | Error (`LustreSyntaxChecksError (_, DanglingIdentifier _)) -> true
    | _ -> false);
  mk_test "test temporal operator in contract import type argument of a function" (fun () ->
    match load_file "./lustreSyntaxChecks/function_contract_import_type_arg_pre.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "unbounded inner index of a bounded comprehension" (fun () ->
    match load_file "./lustreSyntaxChecks/comprehension_unbounded_inner.luce" with
    | Error (`LustreSyntaxChecksError (_, UnboundedComprehensionIndex _)) -> true
    | _ -> false);
  mk_test "unbounded outer index of a bounded comprehension" (fun () ->
    match load_file "./lustreSyntaxChecks/comprehension_unbounded_outer.luce" with
    | Error (`LustreSyntaxChecksError (_, UnboundedComprehensionIndex _)) -> true
    | _ -> false);
  mk_test "duplicate bounded comprehension index" (fun () ->
    match load_file "./lustreSyntaxChecks/comprehension_duplicate_bounded.luce" with
    | Error (`LustreSyntaxChecksError (_, DuplicateComprehensionIndex _)) -> true
    | _ -> false);
  mk_test "duplicate comprehension index" (fun () ->
    match load_file "./lustreSyntaxChecks/comprehension_duplicate_caret.luce" with
    | Error (`LustreSyntaxChecksError (_, DuplicateComprehensionIndex _)) -> true
    | _ -> false);
  mk_test "comprehension bound mentioning an index" (fun () ->
    match load_file "./lustreSyntaxChecks/comprehension_size_mentions_index.luce" with
    | Error (`LustreSyntaxChecksError (_, ComprehensionSizeMentionsIndex _)) -> true
    | _ -> false);
  mk_test "comprehension bound over a Boolean operator" (fun () ->
    match load_file "./lustreSyntaxChecks/comprehension_boolean_size.luce" with
    | Error (`LustreSyntaxChecksError (_, BooleanComprehensionSize _)) -> true
    | _ -> false);
  mk_test "symbolic array index under a restart" (fun () ->
    match load_file "./lustreSyntaxChecks/restart_symbolic_index.luce" with
    | Error (`LustreSyntaxChecksError (_, SymbolicArrayIndexInRestart _)) -> true
    | _ -> false);
  mk_test "symbolic array index in the guard of a temporal branch" (fun () ->
    match load_file "./lustreSyntaxChecks/lazy_symbolic_index_temporal_branch.luce" with
    | Error (`LustreSyntaxChecksError (_, SymbolicArrayIndexInLazyGuardedTemporalBranch _)) -> true
    | _ -> false);
  mk_test "symbolic array index in the guard of a temporal or else operand" (fun () ->
    match load_file "./lustreSyntaxChecks/lazy_symbolic_index_temporal_or_else.luce" with
    | Error (`LustreSyntaxChecksError (_, SymbolicArrayIndexInLazyGuardedTemporalBranch _)) -> true
    | _ -> false);
  mk_test "symbolic array index in the scrutinee of a temporal match arm" (fun () ->
    match load_file "./lustreSyntaxChecks/lazy_symbolic_index_temporal_match_arm.luce" with
    | Error (`LustreSyntaxChecksError (_, SymbolicArrayIndexInLazyGuardedTemporalBranch _)) -> true
    | _ -> false);
  mk_test "test symbolic array index in not call" (fun () ->
    match load_file "./lustreSyntaxChecks/test_node_call_with_inductive_array_index.luce" with
    | Error (`LustreSyntaxChecksError (_, SymbolicArrayIndexInNodeArgument _)) -> true
    | _ -> false);
  mk_test "test temporal operator in function contract" (fun () ->
    match load_file "./lustreSyntaxChecks/function_temporal_contract.luce" with
    | Ok _ -> true
    | _ -> false);  
  mk_test "test node call in function contract" (fun () ->
    match load_file "./lustreSyntaxChecks/function_no_node_call_in_contract.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalNodeCall _)) -> true
    | _ -> false);
  mk_test "test defining a variable more than once 1" (fun () ->
    match load_file "./lustreSyntaxChecks/var_redefinition.luce" with
    | Error (`LustreSyntaxChecksError (_, DuplicateOutput _)) -> true
    | _ -> false);  
  mk_test "test defining a variable more than once 1" (fun () ->
    match load_file "./lustreSyntaxChecks/var_redefinition2.luce" with
    | Error (`LustreSyntaxChecksError (_, DuplicateOutput _)) -> true
    | _ -> false);  
  mk_test "test defining a variable more than once 1" (fun () ->
    match load_file "./lustreSyntaxChecks/var_redefinition3.luce" with
    | Error (`LustreSyntaxChecksError (_, DuplicateLocal _)) -> true
    | _ -> false);
  mk_test "test applying pre operator to quantified variable" (fun () ->
    match load_file "./lustreSyntaxChecks/pre_of_quantified_var.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInPre _)) -> true
    | _ -> false);
  mk_test "test opaque node without a contract" (fun () ->
    match load_file "./lustreSyntaxChecks/opaque_no_contract.luce" with
    | Error (`LustreSyntaxChecksError (_, OpaqueWithoutContract _)) -> true
    | _ -> false);
  mk_test "test transparent node without a body" (fun () ->
    match load_file "./lustreSyntaxChecks/transparent_no_body.luce" with
    | Error (`LustreSyntaxChecksError (_, TransparentWithoutBody _)) -> true
    | _ -> false);
  mk_test "test history type constructor with quantified variable 1" (fun () ->
    match load_file "./lustreSyntaxChecks/history_quantified_var_1.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalHistoryVar _)) -> true
    | _ -> false);
  mk_test "test history type constructor with quantified variable 2" (fun () ->
    match load_file "./lustreSyntaxChecks/history_quantified_var_2.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalHistoryVar _)) -> true
    | _ -> false);
  mk_test "test history type constructor with quantified variable 3" (fun () ->
    match load_file "./lustreSyntaxChecks/history_quantified_var_3.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalHistoryVar _)) -> true
    | _ -> false);
  mk_test "test bound variable with refinement type 2" (fun () ->
    match load_file "./lustreSyntaxChecks/quant_ref_type_2.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInPre _)) -> true
    | _ -> false);
  mk_test "node call in any op in function" (fun () ->
    match load_file "./lustreSyntaxChecks/choose_op_func.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalNodeCall _)) -> true
    | _ -> false);
  mk_test "pre in any op in function" (fun () ->
    match load_file "./lustreSyntaxChecks/choose_op_func_pre.luce" with
    | Error (`LustreSyntaxChecksError (_, IllegalTemporalOperator _)) -> true
    | _ -> false);
  mk_test "element-wise array definition" (fun () ->
    match load_file "./lustreSyntaxChecks/array_definition.luce" with
    | Error (`LustreSyntaxChecksError (_, ArrayDefinition _)) -> true
    | _ -> false);
  mk_test "element-wise array definition in a block" (fun () ->
    match load_file "./lustreSyntaxChecks/array_definition_in_block.luce" with
    | Error (`LustreSyntaxChecksError (_, ArrayDefinition _)) -> true
    | _ -> false);
  mk_test "element-wise array definition in multiple assignment" (fun () ->
    match load_file "./lustreSyntaxChecks/mult_assign_array_def.luce" with
    | Error (`LustreSyntaxChecksError (_, ArrayDefinition _)) -> true
    | _ -> false);
  mk_test "symbolic array index passed to non-inlinable function" (fun () ->
    match load_file "./lustreSyntaxChecks/array_index.luce" with
    | Error (`LustreSyntaxChecksError (_, SymbolicArrayIndexInNodeArgument _)) -> true
    | _ -> false);
  mk_test "node call in nested type" (fun () ->
    match load_file "./lustreSyntaxChecks/nested_type_node_call.luce" with
    | Error (`LustreTypeCheckerError (_, NestedTypeNodeCall _)) -> true
    | _ -> false);
  mk_test "refinement bound var under set passed to non-inlinable function" (fun () ->
    match load_file "./lustreSyntaxChecks/ref_type_noninlinable_func.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInNodeArgument _)) -> true
    | _ -> false);
  mk_test "quantified lazy guard allows non-inlinable function call" (fun () ->
    match load_file "./lustreSyntaxChecks/lazy_quant_noninlinable_call.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "time-varying quantified lazy guard rejects node call" (fun () ->
    match load_file "./lustreSyntaxChecks/lazy_quant_node_call.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInLazyGuardedNodeCall _)) -> true
    | _ -> false);
  mk_test "time-invariant quantified lazy guard allows node call" (fun () ->
    match load_file "./lustreSyntaxChecks/lazy_quant_node_call_time_invariant.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "time-varying quantified lazy guard rejects temporal branch" (fun () ->
    match load_file "./lustreSyntaxChecks/lazy_quant_temporal_branch.luce" with
    | Error (`LustreSyntaxChecksError (_, QuantifiedVariableInLazyGuardedTemporalBranch _)) -> true
    | _ -> false);
  mk_test "quantified lazy guard allows inlinable call" (fun () ->
    match load_file "./lustreSyntaxChecks/lazy_quant_inlinable_call.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "more than one decreases clause in a contract rejected" (fun () ->
    match load_file "./lustreSyntaxChecks/multiple_decreases_clauses.luce" with
    | Error (`LustreSyntaxChecksError (_, MultipleDecreasesClauses _)) -> true
    | _ -> false);
  mk_test "decreases clause in a standalone contract node decl rejected" (fun () ->
    match load_file "./lustreSyntaxChecks/decreases_clause_in_contract_node_decl.luce" with
    | Error (`LustreSyntaxChecksError (_, DecreasesClauseInContractNodeDecl _)) -> true
    | _ -> false);
  mk_test "decreases clause in a node contract rejected" (fun () ->
    match load_file "./lustreSyntaxChecks/decreases_clause_in_node_decl.luce" with
    | Error (`LustreSyntaxChecksError (_, MisplacedDecreasesClause _)) -> true
    | _ -> false);
  mk_test "decreases clause on a non-recursive function rejected" (fun () ->
    match load_file "./lustreSyntaxChecks/decreases_clause_without_rec.luce" with
    | Error (`LustreSyntaxChecksError (_, MisplacedDecreasesClause _)) -> true
    | _ -> false);
  mk_test "Assignment to a match block pattern variable" (fun () ->
    match load_file "./lustreSyntaxChecks/match_block_assign_pattern_var.luce" with
    | Error (`LustreSyntaxChecksError (_, AssignmentToPatternVariable _)) -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                      Lustre Ast Dependencies Checks                         *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreAstDependencies error tests" >::: [
  mk_test "test cyclic definition of contracts" (fun () ->
    match load_file "./lustreAstDependencies/circular_contracts.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test cyclic definition of function contracts" (fun () ->
    match load_file "./lustreAstDependencies/circular_contracts_2.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test cyclic definition of a contract of a node called in a contract" (fun () ->
    match load_file "./lustreAstDependencies/circular_contracts_3.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test cyclic definition through a struct update index" (fun () ->
    match load_file "./lustreAstDependencies/struct_update_index_cycle.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test cyclic definition of nodes" (fun () ->
    match load_file "./lustreAstDependencies/circular_nodes.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test cyclic definition of types" (fun () ->
    match load_file "./lustreAstDependencies/circular_types.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test contract invalid dependency of call on output" (fun () ->
    match load_file "./lustreAstDependencies/cocospec_node_call_check.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test contract invalid dependency of mode on output" (fun () ->
    match load_file "./lustreAstDependencies/cocospec_out_assume.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test contract import type argument depending on current output" (fun () ->
    match load_file "./lustreAstDependencies/contract_import_type_arg_current_output.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test recursion through a contract import type argument" (fun () ->
    match load_file "./lustreAstDependencies/contract_import_type_arg_recursion.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test unequal equation widths" (fun () ->
    match load_file "./lustreAstDependencies/test_add_tuples.luce" with
    | Error (`LustreAstDependenciesError (_, EquationWidthsUnequal)) -> true
    | _ -> false);
  mk_test "test circular contract equations" (fun () ->
    match load_file "./lustreAstDependencies/test_circular_contract_eqns.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular contracts" (fun () ->
    match load_file "./lustreAstDependencies/test_circular_contracts.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular equations flattened" (fun () ->
    match load_file "./lustreAstDependencies/test_circular_eqns_flatten_nodes.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular modes" (fun () ->
    match load_file "./lustreAstDependencies/test_circular_mode_defs.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular node decls" (fun () ->
    match load_file "./lustreAstDependencies/test_circular_node_decls.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular node equations 1" (fun () ->
    match load_file "./lustreAstDependencies/test_circular_node_eqns.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular node equations 2" (fun () ->
    match load_file "./lustreAstDependencies/test_circular_node_eqns2.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular node equations 3" (fun () ->
    match load_file "./lustreAstDependencies/test_fail_to_assign_node_inputs.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular if block condition" (fun () ->
    match load_file "./lustreAstDependencies/circular_if_block_cond.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular if block condition in elsif branch" (fun () ->
    match load_file "./lustreAstDependencies/circular_if_block_cond2.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular when block condition" (fun () ->
    match load_file "./lustreAstDependencies/circular_when_block_cond.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular if block condition through node call" (fun () ->
    match load_file "./lustreAstDependencies/circular_if_block_cond_through_call.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular if block branch through node call" (fun () ->
    match load_file "./lustreAstDependencies/circular_if_block_branch_through_call.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test circular match block scrutinee through node call" (fun () ->
    match load_file "./lustreAstDependencies/match_block_scrutinee_cycle_through_call.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test output in contract assume 4" (fun () ->
    match load_file "./lustreAstDependencies/test_out_param_in_contract_assume2.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test output in contract assume 5" (fun () ->
    match load_file "./lustreAstDependencies/test_out_param_in_contract_assume3.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test output in contract import" (fun () ->
    match load_file "./lustreAstDependencies/test_out_param_in_contract_import.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test output in contract import 2" (fun () ->
    match load_file "./lustreAstDependencies/test_out_param_in_contract_import2.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test output contains contract args" (fun () ->
    match load_file "./lustreAstDependencies/cocospec_out_param.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test node equations unequal width after flattening" (fun () ->
    match load_file "./lustreAstDependencies/test_group_type_flattening.luce" with
    | Error (`LustreAstDependenciesError (_, EquationWidthsUnequal)) -> true
    | _ -> false);
  mk_test "test node equations unequal widths 2" (fun () ->
    match load_file "./lustreAstDependencies/test_node_decls2.luce" with
    | Error (`LustreAstDependenciesError (_, EquationWidthsUnequal)) -> true
    | _ -> false);
  mk_test "test width lenghts unequal" (fun () ->
    match load_file "./lustreAstDependencies/test_width_lengths_unequal.luce" with
    | Error (`LustreAstDependenciesError (_,  WidthLengthsUnequal _)) -> true
    | _ -> false);
  mk_test "test output in contract assume" (fun () ->
    match load_file "./lustreAstDependencies/test_out_param_in_contract_assume.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test output in contract assume 2" (fun () ->
    match load_file "./lustreAstDependencies/test_output_in_assume.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test output in contract assume 3" (fun () ->
    match load_file "./lustreAstDependencies/test_output_in_assume2.luce" with
    | Error (`LustreAstDependenciesError (_, ContractDependencyOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test cycle in type synonym" (fun () ->
    match load_file "./lustreAstDependencies/type_synomym_cycle.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
  mk_test "test constant redeclared" (fun () ->
    match load_file "./lustreAstDependencies/const_02.luce" with
    | Error (`LustreAstDependenciesError (_, IdentifierRedeclared _)) -> true
    | _ -> false);
  mk_test "test local shadows output" (fun () ->
    match load_file "./lustreAstDependencies/local_shadows_output.luce" with
    | Error (`LustreAstDependenciesError (_, IdentifierRedeclared _)) -> true
    | _ -> false);

  mk_test "test ghost variable redeclaration 1" (fun () ->
    match load_file "./lustreAstDependencies/ghost_variable_redeclaration.luce" with
    | Error (`LustreAstDependenciesError (_, IdentifierRedeclared _)) -> true
    | _ -> false);
  
  mk_test "test ghost variable redeclaration 2" (fun () ->
    match load_file "./lustreAstDependencies/ghost_variable_redeclaration2.luce" with
    | Error (`LustreAstDependenciesError (_, IdentifierRedeclared _)) -> true
    | _ -> false);
  
  mk_test "test ghost variable redeclaration 3" (fun () ->
    match load_file "./lustreAstDependencies/ghost_variable_redeclaration3.luce" with
    | Error (`LustreAstDependenciesError (_, IdentifierRedeclared _)) -> true
    | _ -> false);

  mk_test "test node input redeclaration" (fun () ->
    match load_file "./lustreAstDependencies/node_input_redeclaration.luce" with
    | Error (`LustreAstDependenciesError (_, IdentifierRedeclared _)) -> true
    | _ -> false);

  mk_test "test contract output redeclaration" (fun () ->
    match load_file "./lustreAstDependencies/contract_output_redeclaration.luce" with
    | Error (`LustreAstDependenciesError (_, IdentifierRedeclared _)) -> true
    | _ -> false);

  mk_test "test circular when" (fun () ->
    match load_file "./lustreAstDependencies/test_circular_when.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);

  mk_test "test call in when branch" (fun () ->
    match load_file "./lustreAstDependencies/test_call_in_when_branch.luce" with
    | Error _ -> false
    | _ -> true);

  mk_test "test restart" (fun () ->
    match load_file "./lustreAstDependencies/test_restart.luce" with
    | Error _ -> false
    | _ -> true);

  mk_test "test 'rec' annotation on a function that does not call itself" (fun () ->
    match load_file "./lustreAstDependencies/rec_annotation_without_recursion.luce" with
    | Error (`LustreAstDependenciesError (_, RecursiveAnnotationWithoutRecursion _)) -> true
    | _ -> false);

  mk_test "test mutually recursive functions with mismatched decreases arity" (fun () ->
    match load_file "./lustreAstDependencies/mismatched_decreases_arity.luce" with
    | Error (`LustreAstDependenciesError (_, MismatchedDecreasesArity _)) -> true
    | _ -> false);

  mk_test "test cyclic definition through a match block scrutinee" (fun () ->
    match load_file "./lustreAstDependencies/match_block_scrutinee_cycle.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);

  mk_test "test cyclic definition through a single-arm match block binder" (fun () ->
    match load_file "./lustreAstDependencies/match_block_single_arm_cycle.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);

  mk_test "test cyclic definition through nested single-arm match blocks" (fun () ->
    match load_file "./lustreAstDependencies/match_block_nested_single_arm_cycle.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);

  mk_test "test cyclic definition through an unshadowed outer match block binder" (fun () ->
    match load_file "./lustreAstDependencies/match_block_unshadowed_inner_read_cycle.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);

  mk_test "test cyclic definition through a single non-exhaustive match block arm" (fun () ->
    match load_file "./lustreAstDependencies/match_block_frame_single_arm_cycle.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);

  mk_test "test cyclic definition through a nullary constructor match block arm" (fun () ->
    match load_file "./lustreAstDependencies/match_block_nullary_arm_cycle.luce" with
    | Error (`LustreAstDependenciesError (_, CyclicDependency _)) -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                        Lustre Type Checker Checks                           *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreTypeChecker error tests" >::: [
  mk_test "test type ascription" (fun () ->
    match load_file "./lustreTypeChecker/type_ascription.luce" with
    | Error (`LustreTypeCheckerError (_, UnificationFailed _)) -> true
    | _ -> false); 
  mk_test "test index access in array length" (fun () ->
    match load_file "./lustreTypeChecker/array_len_bug.luce" with
    | Error (`LustreTypeCheckerError (_, NoIndexAccessInArrayLength _)) -> true
    | _ -> false); 
  mk_test "test function contract with temporal interface 2" (fun () ->
    match load_file "./lustreTypeChecker/temporal_fun_contract_2.luce" with
    | Error (`LustreTypeCheckerError (_, TempOperatorInFuncInterface _)) -> true
    | _ -> false); 
  mk_test "test function contract with temporal interface" (fun () ->
    match load_file "./lustreTypeChecker/temporal_fun_contract.luce" with
    | Error (`LustreTypeCheckerError (_, TempOperatorInFuncInterface _)) -> true
    | _ -> false); 
  mk_test "test record type inference 1" (fun () ->
    match load_file "./lustreTypeChecker/record_type_inference_1.luce" with
    | Error (`LustreTypeCheckerError (_, IlltypedRecord _)) -> true
    | _ -> false); 
  mk_test "test record type inference 2" (fun () ->
    match load_file "./lustreTypeChecker/record_type_inference_2.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidPolymorphicCall _)) -> true
    | _ -> false); 
  mk_test "test record type inference 3" (fun () ->
    match load_file "./lustreTypeChecker/record_type_inference_3.luce" with
    | Error (`LustreTypeCheckerError (_, CallRequiresExplicitAnnotation _)) -> true
    | _ -> false); 
  mk_test "test record type inference 4" (fun () ->
    match load_file "./lustreTypeChecker/record_type_inference_4.luce" with
    | Error (`LustreTypeCheckerError (_, IlltypedRecord _)) -> true
    | _ -> false); 
  mk_test "test type ascription with temporal operator in context of function" (fun () ->
    match load_file "./lustreTypeChecker/type_ascription_temporal_func.luce" with
    | Error (`LustreTypeCheckerError (_, TempOperatorInFuncTypeAscription)) -> true
    | _ -> false);
  mk_test "test map dangling type identifier" (fun () ->
    match load_file "./lustreTypeChecker/map_dangling_type_id.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test bad polymorphic call" (fun () ->
    match load_file "./lustreTypeChecker/bad_type_inference.luce" with
    | Error (`LustreTypeCheckerError (_, CallRequiresExplicitAnnotation _)) -> true
    | _ -> false);
  mk_test "test polymorphism 1" (fun () ->
    match load_file "./lustreTypeChecker/poly_fail.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test bad type annotation" (fun () ->
    match load_file "./lustreTypeChecker/bad_ty_annot.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test bad type annotation 2" (fun () ->
    match load_file "./lustreTypeChecker/bad_ty_annot_2.luce" with
    | Error (`LustreTypeCheckerError (_, IlltypedCall _)) -> true
    | _ -> false);
  mk_test "test polymorphism 2" (fun () ->
    match load_file "./lustreTypeChecker/poly_fail2.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedNumberOrSetTypes _)) -> true
    | _ -> false);
  mk_test "test polymorphism 3" (fun () ->
    match load_file "./lustreTypeChecker/poly_hanging_type_var.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test polymorphism 4" (fun () ->
    match load_file "./lustreTypeChecker/poly_type_checking.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedNumberOrSetTypes _)) -> true
    | _ -> false);
  mk_test "test abstract type" (fun () ->
    match load_file "./lustreTypeChecker/abstract_type.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedNumberOrSetTypes _)) -> true
    | _ -> false);
  mk_test "test non-number (bool) cast to int" (fun () ->
    match load_file "./lustreTypeChecker/cast_01.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidConversion _)) -> true
    | _ -> false);
  mk_test "test non-number (bool) cast to real" (fun () ->
    match load_file "./lustreTypeChecker/cast_02.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidConversion _)) -> true
    | _ -> false);
  mk_test "test non-number (bool) cast to int8" (fun () ->
    match load_file "./lustreTypeChecker/cast_03.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidConversion _)) -> true
    | _ -> false);
  mk_test "test non-number (record type) cast to int" (fun () ->
    match load_file "./lustreTypeChecker/cast_04.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidConversion _)) -> true
    | _ -> false);
  mk_test "test non-number (array type) cast to real" (fun () ->
    match load_file "./lustreTypeChecker/cast_05.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidConversion _)) -> true
    | _ -> false);
  mk_test "test non-number (array type) cast to real" (fun () ->
    match load_file "./lustreTypeChecker/cast_05.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidConversion _)) -> true
    | _ -> false);
  mk_test "test constant reassigned" (fun () ->
    match load_file "./lustreTypeChecker/const_01.luce" with
    | Error (`LustreTypeCheckerError (_, DisallowedReassignment _)) -> true
    | _ -> false);
  mk_test "test disallowed resassignment" (fun () ->
    match load_file "./lustreTypeChecker/enum_01.luce" with
    | Error (`LustreTypeCheckerError (_, DisallowedReassignment _)) -> true
    | _ -> false);
  mk_test "test redeclaration of enum" (fun () ->
    match load_file "./lustreTypeChecker/enum_02.luce" with
    | Error (`LustreTypeCheckerError (_, DuplicateConstructor _)) -> true
    | _ -> false);
  mk_test "test applied constructor of another enum in a match arm" (fun () ->
    match load_file "./lustreTypeChecker/enum_match_foreign_variant.luce" with
    | Error (`LustreTypeCheckerError (_, UnboundConstructor _)) -> true
    | _ -> false);
  mk_test "test bare constructor of another enum in a match arm" (fun () ->
    match load_file "./lustreTypeChecker/enum_match_foreign_bare_variant.luce" with
    | Error (`LustreTypeCheckerError (_, UnboundConstructor _)) -> true
    | _ -> false);
  mk_test "test enum match arm with arguments" (fun () ->
    match load_file "./lustreTypeChecker/enum_match_variant_arity.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorArityMismatch _)) -> true
    | _ -> false);
  mk_test "test type redeclaration" (fun () ->
    match load_file "./lustreTypeChecker/type_redeclaration.luce" with
    | Error (`LustreTypeCheckerError (_, Redeclaration _)) -> true
    | _ -> false);
  mk_test "test inlined contract 1" (fun () ->
    match load_file "./lustreTypeChecker/inlined_contract_01.luce" with
    | Error (`LustreTypeCheckerError (_, UnificationFailed _)) -> true
    | _ -> false);
  mk_test "test polymorphic type decl 1" (fun () ->
    match load_file "./lustreTypeChecker/poly_type_decl2.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test polymorphic type decl 2" (fun () ->
    match load_file "./lustreTypeChecker/poly_type_decl3.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test polymorphic type decl 3" (fun () ->
    match load_file "./lustreTypeChecker/poly_type_decl4.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidPolymorphicCall _)) -> true
    | _ -> false);
  mk_test "test int div 1" (fun () ->
    match load_file "./lustreTypeChecker/intdiv_01.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedIntegerTypes _)) -> true
    | _ -> false);
  mk_test "test machine int op 1" (fun () ->
    match load_file "./lustreTypeChecker/machine_integer_01.luce" with
    | Error (`LustreTypeCheckerError (_, IlltypedBitNot _)) -> true
    | _ -> false);
  mk_test "test machine int op 2" (fun () ->
    match load_file "./lustreTypeChecker/machine_integer_02.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedMachineIntegerTypes _)) -> true
    | _ -> false);
  mk_test "test machine int op 3" (fun () ->
    match load_file "./lustreTypeChecker/machine_integer_03.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedMachineIntegerTypes _)) -> true
    | _ -> false);
  mk_test "test machine int op 4" (fun () ->
    match load_file "./lustreTypeChecker/machine_integer_04.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedBitShiftMachineIntegerType _)) -> true
    | _ -> false);
  mk_test "test machine int op 5" (fun () ->
    match load_file "./lustreTypeChecker/machine_integer_05.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedBitShiftMachineIntegerType _)) -> true
    | _ -> false);
  mk_test "test shadowed mode def" (fun () ->
    match load_file "./lustreTypeChecker/mode_reqs_by_idents_shadowing.luce" with
    | Error (`LustreTypeCheckerError (_, Redeclaration _)) -> true
    | _ -> false);
  mk_test "test local shadowing global" (fun () ->
    match load_file "./lustreTypeChecker/test_shadowing.luce" with
    | Error (`LustreTypeCheckerError (_, Redeclaration _)) -> true
    | _ -> false);
  mk_test "test expected type 1" (fun () ->
    match load_file "./lustreTypeChecker/test_array_group.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test expected type 2" (fun () ->
    match load_file "./lustreTypeChecker/test_array_sizes.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test invalid type for array size 1" (fun () ->
    match load_file "./lustreTypeChecker/test_const_bool_in_array_type.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedIntegerExpression _)) -> true
    | _ -> false);
  mk_test "test range type integer arguments" (fun () ->
    match load_file "./lustreTypeChecker/test_const_decls_tyalias.luce" with
    | Error (`LustreTypeCheckerError (_, UnboundIdentifier _)) -> true
    | _ -> false);
  mk_test "test unification failure 1" (fun () ->
    match load_file "./lustreTypeChecker/test_homeomorphic_exn_array.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedNumberOrSetTypes _)) -> true
    | _ -> false);
  mk_test "test unification failure 2" (fun () ->
    match load_file "./lustreTypeChecker/test_homeomorphic_exn_tuples.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedNumberOrSetTypes _)) -> true
    | _ -> false);
  mk_test "test unification failure 3" (fun () ->
    match load_file "./lustreTypeChecker/test_homeomorphic_exn.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedNumberOrSetTypes _)) -> true
    | _ -> false);
  mk_test "test not a field of record 01" (fun () ->
    match load_file "./lustreTypeChecker/test_record_expr.luce" with
    | Error (`LustreTypeCheckerError (_, NotAFieldOfRecord _)) -> true
    | _ -> false);
  mk_test "test not a field of record 02" (fun () ->
    match load_file "./lustreTypeChecker/not_a_field_of_record.luce" with
    | Error (`LustreTypeCheckerError (_, NotAFieldOfRecord _)) -> true
    | _ -> false);
  mk_test "test no value for field 01" (fun () ->
    match load_file "./lustreTypeChecker/no_value_for_field_01.luce" with
    | Error (`LustreTypeCheckerError (_, NoValueForRecordField _)) -> true
    | _ -> false);
  mk_test "test no value for field 02" (fun () ->
    match load_file "./lustreTypeChecker/no_value_for_field_02.luce" with
    | Error (`LustreTypeCheckerError (_, NoValueForRecordField _)) -> true
    | _ -> false);
  mk_test "test unification failure 4" (fun () ->
    match load_file "./lustreTypeChecker/test-func-sliced.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedNumberOrSetTypes _)) -> true
    | _ -> false);
  mk_test "test expected type 3" (fun () ->
    match load_file "./lustreTypeChecker/test-type.luce" with
    | Error (`LustreTypeCheckerError (_, UnequalArrayExpressionType)) -> true
    | _ -> false);
  mk_test "test invalid type for array size 2" (fun () ->
    match load_file "./lustreTypeChecker/type-grammer.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedIntegerExpression _)) -> true
    | _ -> false);
  mk_test "test invalid type for bound variable" (fun () ->
    match load_file "./lustreTypeChecker/bad_bound_var_type.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedNumberOrSetTypes _)) -> true
    | _ -> false);
  mk_test "test invalid expression for array size 1" (fun () ->
    match load_file "./lustreTypeChecker/node_call_in_array_size_expr.luce" with
    | Error (`LustreSyntaxChecksError (_, NodeCallInGlobalTypeDecl _)) -> true
    | _ -> false);
  mk_test "test undeclared 1" (fun () ->
    match load_file "./lustreTypeChecker/undeclared_type_01.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test undeclared 2" (fun () ->
    match load_file "./lustreTypeChecker/undeclared_type_02.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test undeclared 3" (fun () ->
    match load_file "./lustreTypeChecker/undeclared_type_03.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test undeclared 4" (fun () ->
    match load_file "./lustreTypeChecker/undeclared_type_04.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test undeclared 5" (fun () ->
    match load_file "./lustreTypeChecker/undeclared_type_05.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test undeclared 6" (fun () ->
    match load_file "./lustreTypeChecker/undeclared_type_06.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test undeclared 7" (fun () ->
    match load_file "./lustreTypeChecker/undeclared_type_07.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test arity incorrect node call" (fun () ->
    match load_file "./lustreTypeChecker/arity_incorrect_node_call.luce" with
    | Error (`LustreTypeCheckerError (_, IlltypedCall _)) -> true
    | _ -> false);
  mk_test "test nominal record type equality" (fun () ->
    match load_file "./lustreTypeChecker/record_type_nominal_eq.luce" with
    | Error (`LustreTypeCheckerError (_, NoValueForRecordField _)) -> true
    | _ -> false);
  mk_test "test unequal equation widths in parallel ghost variable assignment" (fun () ->
    match load_file "./lustreTypeChecker/unequal_equation_widths_contract.luce" with
    | Error (`LustreTypeCheckerError (_, MismatchOfEquationType _)) -> true
    | _ -> false);
  mk_test "test unequal equation widths in parallel ghost variable assignment 2" (fun () ->
    match load_file "./lustreTypeChecker/unequal_equation_widths_contract2.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test expected record type" (fun () ->
    match load_file "./lustreTypeChecker/expected_record_type.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedRecordType _)) -> true
    | _ -> false);
  mk_test "test provided invalid type" (fun () ->
    match load_file "./lustreTypeChecker/provided.luce" with
    | Error (`LustreTypeCheckerError (_, UnificationFailed _)) -> true
    | _ -> false);
  mk_test "test nondeterministic choice type error" (fun () ->
    match load_file "./lustreTypeChecker/nondeterministic_choice.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedNumberOrSetTypes _)) -> true
    | _ -> false);
  mk_test "test nondeterministic choice type error 2" (fun () ->
    match load_file "./lustreTypeChecker/nondeterministic_choice_2.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test temporal op in const" (fun () ->
    match load_file "./lustreSyntaxChecks/const_not_const.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test temporal op in ghost const" (fun () ->
    match load_file "./lustreSyntaxChecks/ghost_const_not_const.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test illegal node call in array size expression" (fun () ->
    match load_file "./lustreTypeChecker/bad_array_size_1.luce" with
    | Error (`LustreSyntaxChecksError (_, NodeCallInGlobalTypeDecl _)) -> true
    | _ -> false);
  mk_test "test illegal arrow operator in array size expression" (fun () ->
    match load_file "./lustreTypeChecker/bad_array_size_2.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test illegal pre operator in array size expression" (fun () ->
    match load_file "./lustreTypeChecker/bad_array_size_3.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test illegal node call in argument for constant parameter" (fun () ->
    match load_file "./lustreTypeChecker/const_param_1.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test illegal arrow operator in argument for constant parameter" (fun () ->
    match load_file "./lustreTypeChecker/const_param_2.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test illegal variable in argument for constant parameter" (fun () ->
    match load_file "./lustreTypeChecker/const_param_3.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test refinement type bound variable in argument for constant parameter" (fun () ->
    match load_file "./lustreTypeChecker/ref_type_binder_shadows_const_param.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test subrange bound naming an input called id" (fun () ->
    match load_file "./lustreTypeChecker/subrange_bound_named_id_input.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test quantified variable shadowing a constant in a nested binder type" (fun () ->
    match load_file "./lustreTypeChecker/quant_binder_shadows_const_in_nested_type.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test quantified variable shadowing a constant in argument for constant parameter" (fun () ->
    match load_file "./lustreTypeChecker/quant_binder_shadows_const_param_arg.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test match pattern variable in quantifier binder type" (fun () ->
    match load_file "./lustreTypeChecker/quant_binder_type_shadowed_const.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test illegal node call in subrange bound" (fun () ->
    match load_file "./lustreTypeChecker/bad_subrange_bound_1.luce" with
    | Error (`LustreTypeCheckerError (_, UnboundNodeName _)) -> true
    | _ -> false);
  mk_test "test unsupported quantified array variable" (fun () ->
    match load_file "./lustreSyntaxChecks/array_quantified_var.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedQuantifiedVariable _)) -> true
    | _ -> false);
  mk_test "test unsupported quantified array variable" (fun () ->
    match load_file "./lustreTypeChecker/quantified_map.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedQuantifiedVariable _)) -> true
    | _ -> false);
  mk_test "test map with unsupported array key type" (fun () ->
    match load_file "./lustreTypeChecker/map_array_key_type.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType _)) -> true
    | _ -> false);
  mk_test "test set of sets is rejected" (fun () ->
    match load_file "./lustreTypeChecker/set_of_set.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType _)) -> true
    | _ -> false);
  mk_test "test set with ADT array payload is rejected" (fun () ->
    match load_file "./lustreTypeChecker/set_adt_array_payload.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType _)) -> true
    | _ -> false);
  mk_test "test set with nested ADT array payload is rejected" (fun () ->
    match load_file "./lustreTypeChecker/set_adt_nested_array_payload.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType _)) -> true
    | _ -> false);
  mk_test "test set with ADT set payload is rejected" (fun () ->
    match load_file "./lustreTypeChecker/set_adt_set_payload.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType _)) -> true
    | _ -> false);
  mk_test "test set with a set payload under two instantiations of a polymorphic ADT is rejected" (fun () ->
    match load_file "./lustreTypeChecker/set_poly_adt_nested_set_payload.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType _)) -> true
    | _ -> false);
  mk_test "test set with an array payload under two instantiations of a polymorphic ADT is rejected" (fun () ->
    match load_file "./lustreTypeChecker/set_poly_adt_nested_array_payload.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType _)) -> true
    | _ -> false);
  mk_test "test map key with a set payload under two instantiations of a polymorphic ADT is rejected" (fun () ->
    match load_file "./lustreTypeChecker/map_poly_adt_nested_set_key.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType _)) -> true
    | _ -> false);
  mk_test "test set with a set payload under two instantiations of a recursive polymorphic ADT is rejected" (fun () ->
    match load_file "./lustreTypeChecker/set_rec_poly_adt_nested_set_payload.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType (Set (_, _, Int _)))) -> true
    | _ -> false);
  mk_test "test contract ghost variable with a set payload under two instantiations of a polymorphic ADT is rejected" (fun () ->
    match load_file "./lustreTypeChecker/contract_ghost_set_poly_adt_nested_set_payload.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedMapType (Set (_, _, Int _)))) -> true
    | _ -> false);
  mk_test "test map with illtyped access" (fun () ->
    match load_file "./lustreTypeChecker/map_incorrect_access.luce" with
    | Error (`LustreTypeCheckerError (_, IlltypedMapIndex _)) -> true
    | _ -> false);
  mk_test "erroneous bv extract 1" (fun () ->
    match load_file "./lustreTypeChecker/bv_extract1.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidExtractUpperBound _)) -> true
    | _ -> false);
  mk_test "erroneous bv extract 2" (fun () ->
    match load_file "./lustreTypeChecker/bv_extract2.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidExtractLowerBound _)) -> true
    | _ -> false);
  mk_test "test bound variable with refinement type 1" (fun () ->
    match load_file "./lustreSyntaxChecks/quant_ref_type_1.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test bound variable with refinement type 3" (fun () ->
    match load_file "./lustreTypeChecker/ref_type_const_expr.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "test refinement bound variable under pre" (fun () ->
    match load_file "./lustreTypeChecker/ref_bound_var_pre.luce" with
    | Error (`LustreTypeCheckerError (_, NestedTypeTemporal _)) -> true
    | _ -> false);
  mk_test "test type argument landing under a nested type" (fun () ->
    match load_file "./lustreTypeChecker/nested_type_arg_temporal.luce" with
    | Error (`LustreTypeCheckerError (_, NestedTypeTemporal _)) -> true
    | _ -> false);
  mk_test "test unbound ADT constructor in match pattern" (fun () ->
    match load_file "./lustreTypeChecker/adt_unbound_constructor.luce" with
    | Error (`LustreTypeCheckerError (_, UnboundConstructor _)) -> true
    | _ -> false);
  mk_test "test ADT constructor arity mismatch in match pattern" (fun () ->
    match load_file "./lustreTypeChecker/adt_constructor_arity_mismatch.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorArityMismatch _)) -> true
    | _ -> false);
  mk_test "test match scrutinee is not an ADT" (fun () ->
    match load_file "./lustreTypeChecker/adt_match_scrutinee_not_adt.luce" with
    | Error (`LustreTypeCheckerError (_, MatchScrutineeNotADT _)) -> true
    | _ -> false);
  mk_test "test unequal match arm types" (fun () ->
    match load_file "./lustreTypeChecker/adt_unequal_match_arm_types.luce" with
    | Error (`LustreTypeCheckerError (_, UnequalMatchArmTypes _)) -> true
    | _ -> false);
  mk_test "test unbound ADT constructor in term position" (fun () ->
    match load_file "./lustreTypeChecker/adt_term_unbound_constructor.luce" with
    | Error (`LustreSyntaxChecksError (_, DanglingIdentifier _)) -> true
    | _ -> false);
  mk_test "test ADT constructor arity mismatch in term position" (fun () ->
    match load_file "./lustreTypeChecker/adt_term_constructor_arity_mismatch.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorArityMismatch _)) -> true
    | _ -> false);
  mk_test "test duplicate constructor symbol across two ADTs" (fun () ->
    match load_file "./lustreTypeChecker/adt_duplicate_constructor.luce" with
    | Error (`LustreTypeCheckerError (_, DuplicateConstructor _)) -> true
    | _ -> false);
  mk_test "test duplicate constructor symbol within one ADT" (fun () ->
    match load_file "./lustreTypeChecker/adt_duplicate_constructor_in_type.luce" with
    | Error (`LustreTypeCheckerError (_, DuplicateConstructorInType _)) -> true
    | _ -> false);
  mk_test "test duplicate field name across constructors of same ADT" (fun () ->
    match load_file "./lustreTypeChecker/adt_duplicate_field_name.luce" with
    | Error (`LustreTypeCheckerError (_, DuplicateFieldName _)) -> true
    | _ -> false);
  mk_test "test duplicate field name across constructors is rejected at declaration, even unprojected" (fun () ->
    match load_file "./lustreTypeChecker/adt_duplicate_field_name_no_projection.luce" with
    | Error (`LustreTypeCheckerError (_, DuplicateFieldName _)) -> true
    | _ -> false);
  mk_test "test duplicate field name within constructor of same ADT" (fun () ->
    match load_file "./lustreTypeChecker/adt_duplicate_field_name_in_ctor.luce" with
    | Error (`LustreTypeCheckerError (_, DuplicateFieldNameInCtor _)) -> true
    | _ -> false);
  mk_test "test constructor name clashes with global constant (const before ADT)" (fun () ->
    match load_file "./lustreTypeChecker/adt_constructor_clashes_with_const.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithConst _)) -> true
    | _ -> false);
  mk_test "test constructor name clashes with global constant (ADT before const)" (fun () ->
    match load_file "./lustreTypeChecker/adt_constructor_clashes_with_const_reversed.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithConst _)) -> true
    | _ -> false);
  mk_test "test constructor name clashes with node name" (fun () ->
    match load_file "./lustreTypeChecker/adt_constructor_shadows_node_call.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode _)) -> true
    | _ -> false);
  mk_test "test constructor name clashes with function name" (fun () ->
    match load_file "./lustreTypeChecker/adt_constructor_shadows_function_call.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode _)) -> true
    | _ -> false);
  mk_test "test node name clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/node_name_clash_with_enum_variant.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode _)) -> true
    | _ -> false);
  mk_test "test nullary node name clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_nullary_node.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode _)) -> true
    | _ -> false);
  mk_test "test formal parameter name clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_parameter.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode _)) -> true
    | _ -> false);
  mk_test "test imported node name clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_imported_node.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode _)) -> true
    | _ -> false);
  mk_test "test imported function name clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_imported_function.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode _)) -> true
    | _ -> false);
  mk_test "test contract formal name clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_contract_formal.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode _)) -> true
    | _ -> false);
  mk_test "test standalone contract mode name clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_contract_mode.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode (_, _, ClashMode))) -> true
    | _ -> false);
  mk_test "test inline contract mode name clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_inline_mode.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode (_, _, ClashMode))) -> true
    | _ -> false);
  mk_test "test local variable clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_local_var.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode (_, _, ClashLocalVariable))) -> true
    | _ -> false);
  mk_test "test ghost variable clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_ghost_var.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode (_, _, ClashGhostVariable))) -> true
    | _ -> false);
  mk_test "test array-typed ghost variable clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_array_ghost_var.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode (_, _, ClashGhostVariable))) -> true
    | _ -> false);
  mk_test "test node declared before the enum it clashes with" (fun () ->
    match load_file "./lustreTypeChecker/node_before_enum_clash.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode _)) -> true
    | _ -> false);
  mk_test "test node-local constant clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_local_const.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithConst _)) -> true
    | _ -> false);
  mk_test "test function-local constant clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_function_const.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithConst _)) -> true
    | _ -> false);
  mk_test "test ghost constant clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/enum_variant_clash_with_ghost_const.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithConst _)) -> true
    | _ -> false);
  mk_test "test pattern binder clashes with enum variant" (fun () ->
    match load_file "./lustreTypeChecker/pattern_binder_clash_with_enum_variant.luce" with
    | Error (`LustreTypeCheckerError (_, ConstructorNameClashWithNode (_, _, ClashPatternBinder))) -> true
    | _ -> false);
  mk_test "test undeclared type in ADT constructor argument" (fun () ->
    match load_file "./lustreTypeChecker/adt_undeclared_constructor_arg_type.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test undeclared type argument of ADT constructor" (fun () ->
    match load_file "./lustreTypeChecker/adt_undeclared_type_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test non-well-founded ADT (every constructor has a recursive field)" (fun () ->
    match load_file "./lustreTypeChecker/adt_non_well_founded.luce" with
    | Error (`LustreTypeCheckerError (_, NonWellFoundedDatatype _)) -> true
    | _ -> false);
  mk_test "test ADT recursive field nested in a container type is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_unsupported_recursive_field.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test recursive ADT with an unrelated non-scalar field is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_unsupported_recursive_unrelated_field.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test recursive ADT with a refinement-typed field is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_recursive_refinement_field.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRefinementInRecursiveAdtField _)) -> true
    | _ -> false);
  (* The refinement is written inline in the type argument of a constructor
     term, so its binder is in scope there. Before, that binder was reported as
     an illegal variable and the program was rejected for the wrong reason. *)
  mk_test "test a constructor term instantiating a recursive datatype at a refinement type" (fun () ->
    match load_file "./lustreTypeChecker/refinement_type_arg_adt_term_recursive.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRefinementInRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test an input's refinement reaching an output through a type argument" (fun () ->
    match load_file "./lustreTypeChecker/refinement_type_arg_output_in_input_type.luce" with
    | Error (`LustreTypeCheckerError (_, AssumptionOnCurrentOutput _)) -> true
    | _ -> false);
  mk_test "test recursive ADT with a polymorphic datatype field is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_recursive_poly_datatype_field.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRecursiveAdtField (ty_name, field))) ->
      HString.string_of_hstring ty_name = "L"
      && HString.string_of_hstring field = "h"
    | _ -> false);
  mk_test "test recursive ADT with a payload-carrying datatype field is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_recursive_datatype_field.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRecursiveAdtField (ty_name, field))) ->
      HString.string_of_hstring ty_name = "L"
      && HString.string_of_hstring field = "h"
    | _ -> false);
  mk_test "test non-uniform polymorphic recursion is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_polymorphic_recursion.luce" with
    | Error (`LustreTypeCheckerError (_, NonUniformRecursiveDatatype _)) -> true
    | _ -> false);
  mk_test "test non-uniform polymorphic recursion nested in a type argument is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_polymorphic_recursion_nested.luce" with
    | Error (`LustreTypeCheckerError (_, NonUniformRecursiveDatatype _)) -> true
    | _ -> false);
  mk_test "test a parameterless datatype's self-reference at type arguments is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_self_reference_with_ty_args.luce" with
    | Error (`LustreTypeCheckerError (_, NonUniformRecursiveDatatype _)) -> true
    | _ -> false);
  mk_test "test ADT instantiation at an array type is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_array_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test ADT instantiation at a record type is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_record_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test ADT instantiation at a set type is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_set_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test ADT instantiation at a non-recursive ADT is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_nonrec_adt_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test ADT instantiation at a refinement type is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_refinement_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRefinementInRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test ADT instantiation at a subrange type is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_subrange_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRefinementInRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test ADT instantiation at a refinement type not reaching a field is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_phantom_refinement_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRefinementInRecursiveAdtInstantiation _)) -> true
    | _ -> false);
  mk_test "test ADT instantiation at an array of a refinement type is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_nested_refinement_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRefinementInRecursiveAdtInstantiation _)) -> true
    | _ -> false);
  mk_test "test mutually recursive ADT instantiations are rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_mutual_recursion.luce" with
    | Error (`LustreTypeCheckerError (_, MutuallyRecursiveDatatypes _)) -> true
    | _ -> false);
  mk_test "test an instantiation cyclic through a datatype is rejected" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_cycle_through_datatype.luce" with
    | Error (`LustreTypeCheckerError (_, MutuallyRecursiveDatatypes _)) -> true
    | _ -> false);
  mk_test "test two instantiations of one polymorphic ADT are distinct types" (fun () ->
    match load_file "./lustreTypeChecker/adt_instantiation_mismatch.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test nested instantiations of one polymorphic ADT are distinct types" (fun () ->
    match load_file "./lustreTypeChecker/adt_nested_instantiation_mismatch.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test nested instantiations are distinct through a chain of type synonyms" (fun () ->
    match load_file "./lustreTypeChecker/adt_nested_instantiation_synonym_chain.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test nested instantiations are distinct as a map element" (fun () ->
    match load_file "./lustreTypeChecker/adt_nested_instantiation_map_element.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType _)) -> true
    | _ -> false);
  mk_test "test a type variable reachable only past a datatype cycle still needs an annotation" (fun () ->
    match load_file "./lustreTypeChecker/adt_poly_call_uninferable_nested.luce" with
    | Error (`LustreTypeCheckerError (_, CallRequiresExplicitAnnotation _)) -> true
    | _ -> false);
  mk_test "test a triply nested instantiation as a call argument is rejected, not crashed on" (fun () ->
    match load_file "./lustreTypeChecker/adt_poly_call_triple_nested_arg.luce" with
    | Error (`LustreTypeCheckerError (_, UnsupportedRecursiveAdtField _)) -> true
    | _ -> false);
  mk_test "test ADT tester type-checks" (fun () ->
    match load_file "./lustreTypeChecker/adt_tester_basic.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "test ADT selector type-checks" (fun () ->
    match load_file "./lustreTypeChecker/adt_selector_basic.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "test polymorphic ADT: same field name works for two monomorphizations" (fun () ->
    match load_file "./lustreTypeChecker/adt_poly_selector_same_field.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "test ADT tester with non-existent constructor" (fun () ->
    match load_file "./lustreTypeChecker/adt_tester_unbound_ctor.luce" with
    | Error (`LustreTypeCheckerError (_, UnboundConstructor _)) -> true
    | _ -> false);
  mk_test "test ADT selector with unknown field name" (fun () ->
    match load_file "./lustreTypeChecker/adt_selector_unknown_field.luce" with
    | Error (`LustreTypeCheckerError (_, NotAFieldOfADT _)) -> true
    | _ -> false);
  mk_test "test ADT selector on non-ADT type" (fun () ->
    match load_file "./lustreTypeChecker/adt_selector_not_adt.luce" with
    | Error (`LustreTypeCheckerError (_, IlltypedFieldProjection _)) -> true
    | _ -> false);
  mk_test "expected type reported first: equation" (fun () ->
    match load_file "./lustreTypeChecker/expected_type_order_equation.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType (Int _, Bool _))) -> true
    | _ -> false);
  mk_test "expected type reported first: equation with a tuple" (fun () ->
    match load_file "./lustreTypeChecker/expected_type_order_equation_tuple.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType (Int _, Bool _))) -> true
    | _ -> false);
  mk_test "expected type reported first: equation with a node call" (fun () ->
    match load_file "./lustreTypeChecker/expected_type_order_equation_call.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType (Int _, _))) -> true
    | _ -> false);
  mk_test "expected type reported first: array update" (fun () ->
    match load_file "./lustreTypeChecker/expected_type_order_array_update.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType (Int _, Bool _))) -> true
    | _ -> false);
  mk_test "expected type reported first: map literal key" (fun () ->
    match load_file "./lustreTypeChecker/expected_type_order_map_key.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType (Int _, Bool _))) -> true
    | _ -> false);
  mk_test "expected type reported first: map literal value" (fun () ->
    match load_file "./lustreTypeChecker/expected_type_order_map_value.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType (Int _, Bool _))) -> true
    | _ -> false);
  mk_test "expected type reported first: set literal element" (fun () ->
    match load_file "./lustreTypeChecker/expected_type_order_set_element.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedType (Int _, Bool _))) -> true
    | _ -> false);
  mk_test "contract import mismatch reports the contract's own type first" (fun () ->
    match load_file "./lustreTypeChecker/mismatched_contract_import_order.luce" with
    | Error (`LustreTypeCheckerError (_,
        MismatchedNodeType (_, TArr (_, Bool _, _), TArr (_, Int _, _)))) -> true
    | _ -> false);
  mk_test "checked record field in a restart spread over a constant parameter" (fun () ->
    match load_file "./lustreTypeChecker/restart_tuple_const_param_inserted_check.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedConstant _)) -> true
    | _ -> false);
  mk_test "if-then-else constant of the wrong type" (fun () ->
    match load_file "./lustreTypeChecker/ite_const_wrong_type.luce" with
    | Error (`LustreTypeCheckerError (_, UnificationFailed (Int _, Real _))) -> true
    | _ -> false);
  mk_test "if-then-else property of the wrong type" (fun () ->
    match load_file "./lustreTypeChecker/ite_property_wrong_type.luce" with
    | Error (`LustreTypeCheckerError (_, UnificationFailed (Bool _, Int _))) -> true
    | _ -> false);
  mk_test "if-then-else guarantee of the wrong type" (fun () ->
    match load_file "./lustreTypeChecker/ite_guarantee_wrong_type.luce" with
    | Error (`LustreTypeCheckerError (_, UnificationFailed (Bool _, Int _))) -> true
    | _ -> false);
  mk_test "test undeclared type in contract import type argument" (fun () ->
    match load_file "./lustreTypeChecker/contract_import_type_arg_undeclared_type.luce" with
    | Error (`LustreTypeCheckerError (_, UndeclaredType _)) -> true
    | _ -> false);
  mk_test "test polymorphic datatype at the wrong arity in contract import type argument" (fun () ->
    match load_file "./lustreTypeChecker/contract_import_type_arg_wrong_arity.luce" with
    | Error (`LustreTypeCheckerError (_, InvalidPolymorphicCall _)) -> true
    | _ -> false);
  mk_test "test refined construction whose type argument cannot be inferred" (fun () ->
    match load_file "./lustreTypeChecker/record_uninferred_type_arg.luce" with
    | Error (`LustreTypeCheckerError (_, CallRequiresExplicitAnnotation _)) -> true
    | _ -> false);
  mk_test "test condition of several values in a constant position" (fun () ->
    match load_file "./lustreTypeChecker/ite_condition_several_values.luce" with
    | Error (`LustreTypeCheckerError (_, ExpectedBooleanExpression _)) -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                        Lustre If and Frame Block Checks                     *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreDesugarFrameBlocks and LustreDesugarIfBlocks error tests" >::: [
  mk_test "Bad generated call" (fun () ->
    match load_file "./lustreSyntaxChecks/constants_to_calls.luce" with
    | Error (`LustreConstantsToFunctionsError (_, GenCallInArrayLength _)) -> true
    | _ -> false);  
  mk_test "Misplaced frame block inside if block" (fun () ->
    match load_file "./lustreSyntaxChecks/misplaced_frame_block.luce" with
    | Error (`LustreDesugarIfBlocksError (_, MisplacedNodeItemError _)) -> true
    | _ -> false);  
  mk_test "Misplaced node item inside frame block" (fun () ->
    match load_file "./lustreSyntaxChecks/misplaced_node_item_frame.luce" with
    | Error (`LustreDesugarFrameBlocksError (_, MisplacedNodeItemError _)) -> true
    | _ -> false); 
  mk_test "Uninitialized node item inside frame block" (fun () ->
    match load_file "./lustreSyntaxChecks/uninitialized_node_item_frame.luce" with
    | Error (`LustreSyntaxChecksError (_, MisplacedVarInFrameBlock _)) -> true
    | _ -> false);  
  mk_test "Uninitialized node item inside frame block 2" (fun () ->
    match load_file "./lustreSyntaxChecks/uninitialized_node_item_frame2.luce" with
    | Error (`LustreSyntaxChecksError (_, MisplacedVarInFrameBlock _)) -> true
    | _ -> false);
  mk_test "If block outside frame block missing else branch" (fun () ->
    match load_file "./lustreSyntaxChecks/if_block_missing_else.luce" with
    | Error (`LustreDesugarIfBlocksError (_, MissingDefinitionInBranchError _)) -> true
    | _ -> false);
  mk_test "If block outside frame block variable missing in branch" (fun () ->
    match load_file "./lustreSyntaxChecks/if_block_missing_definition.luce" with
    | Error (`LustreDesugarIfBlocksError (_, MissingDefinitionInBranchError _)) -> true
    | _ -> false);
  mk_test "When block variable missing in branch" (fun () ->
    match load_file "./lustreSyntaxChecks/when_block_missing_definition.luce" with
    | Error (`LustreDesugarIfBlocksError (_, MissingDefinitionInBranchError _)) -> true
    | _ -> false);
  mk_test "When block variable named like a generated scrutinee missing in branch" (fun () ->
    match load_file "./lustreSyntaxChecks/when_block_missing_definition_mscrut.luce" with
    | Error (`LustreDesugarIfBlocksError (_, MissingDefinitionInBranchError _)) -> true
    | _ -> false);
  mk_test "When block variable omitted in branch within frame block is accepted" (fun () ->
    match load_file "./lustreSyntaxChecks/when_block_omitted_in_frame.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "When block with omitted else branch within frame block is accepted" (fun () ->
    match load_file "./lustreSyntaxChecks/when_no_else_in_frame.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "Cond block with omitted otherwise branch within frame block is accepted" (fun () ->
    match load_file "./lustreSyntaxChecks/cond_no_otherwise_in_frame.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "When block with omitted else branch outside frame block" (fun () ->
    match load_file "./lustreSyntaxChecks/when_no_else_outside_frame.luce" with
    | Error (`LustreDesugarIfBlocksError (_, MissingDefinitionInBranchError _)) -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                   Lustre Check Match Expressions Checks                     *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreCheckMatchExpressions error tests" >::: [
  mk_test "test non-exhaustive match" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match with nested patterns in contract" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_nested.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match on polymorphic datatype" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_polymorphic.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match in refinement type" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_in_refinement_type.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test redundant pattern after wildcard" (fun () ->
    match load_file "./lustreCheckMatchExpressions/redundant_after_wildcard.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, RedundantPattern _)) -> true
    | _ -> false);
  mk_test "test redundant pattern subsumed by earlier arms" (fun () ->
    match load_file "./lustreCheckMatchExpressions/redundant_nested.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, RedundantPattern _)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match on an enum" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_enum.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test redundant arm in match on an enum" (fun () ->
    match load_file "./lustreCheckMatchExpressions/redundant_enum.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, RedundantPattern _)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match block" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_block.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test redundant arm in match block" (fun () ->
    match load_file "./lustreCheckMatchExpressions/redundant_block.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, RedundantPattern _)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match block on a polymorphic recursive datatype" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_block_poly_rec.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match in node input type" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_in_node_input_type.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match in node output type" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_in_node_output_type.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match in type argument" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_in_type_argument.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match in set type annotation" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_in_set_type_annotation.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match on a history-typed scrutinee" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_in_history_type.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match in array size" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_in_array_size.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test redundant match in record expression type argument" (fun () ->
    match load_file "./lustreCheckMatchExpressions/redundant_in_record_type_argument.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, RedundantPattern _)) -> true
    | _ -> false);
  mk_test "test redundant match in global constant declaration" (fun () ->
    match load_file "./lustreCheckMatchExpressions/redundant_in_global_const.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, RedundantPattern _)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match in global constant declaration" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_in_global_const.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test non-exhaustive match in contract import type argument" (fun () ->
    match load_file "./lustreCheckMatchExpressions/non_exhaustive_in_contract_import_type_argument.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, IncompletePatternMatch)) -> true
    | _ -> false);
  mk_test "test redundant match in contract import type argument" (fun () ->
    match load_file "./lustreCheckMatchExpressions/redundant_in_contract_import_type_argument.luce" with
    | Error (`LustreCheckMatchExpressionsError (_, RedundantPattern _)) -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                     Lustre Check ADT Decreases Checks                       *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreCheckADTDecreases tests" >::: [
  mk_test "direct recursion passing non-subterm rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_direct_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "mutual recursion with one non-subterm call rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_mutual_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "compound (constructed) decreases measure passed unchanged rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_compound_measure_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "recursive call shrinking a non-measure parameter rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_wrong_variable_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "one of two recursive calls on the same arm not shrinking rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_binary_tree_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "alias indirection through a local variable rejected (known limitation)" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_alias_indirection_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "all-ADT tuple decreases measure rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_tuple_of_adt_bad.luce" with
    | Error (`LustreTypeCheckerError (_, ADTInLexicographicDecreases _)) -> true
    | _ -> false);
  mk_test "mixed int/ADT tuple decreases measure rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_mixed_tuple_bad.luce" with
    | Error (`LustreTypeCheckerError (_, ADTInLexicographicDecreases _)) -> true
    | _ -> false);
  mk_test "non-decreasing recursive call inside a check statement rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_check_stmt_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "non-decreasing recursive call inside a provided clause rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_provided_clause_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "mutually recursive group mixing integer and ADT decreases measures rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_mixed_scc_kinds_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, MixedDecreasesKindsInScc _)) -> true
    | _ -> false);
  mk_test "non-recursive ADT decreases measure rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_nonrecursive_measure.luce" with
    | Error (`LustreTypeCheckerError (_, NonRecursiveADTDecreases _)) -> true
    | _ -> false);
  mk_test "non-recursive ADT wrapping a recursive ADT decreases measure rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_nonrecursive_wrapping_recursive_measure.luce" with
    | Error (`LustreTypeCheckerError (_, NonRecursiveADTDecreases _)) -> true
    | _ -> false);
  mk_test "raw field selector not guarded by a match rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_raw_selector_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "call argument expanding to multiple output values rejected, not a crash" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_multi_output_arg_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "decreases-relevant formal entangled in a later, non-sole multi-output arg rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_multi_output_arg_not_first_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "non-decreasing recursive call in a struct-update key position rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_struct_update_key_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "pattern variable shadowing a same-named safe variable rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_shadowed_pattern_var_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "VarPat rebinding a name already safe from an unrelated match rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_varpat_rebind_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "pattern var sharing the measure's own name doesn't impersonate it" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_measure_name_shadowed_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "constant in an ADT decreases measure rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_unsubstituted_constant_bad.luce" with
    | Error (`LustreTypeCheckerError (_, NonInputInADTDecreasesMeasure _)) -> true
    | _ -> false);
  mk_test "quantifier rebinding a safe pattern variable doesn't inherit its safety" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_quantifier_shadow_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, NotAStructuralSubterm _)) -> true
    | _ -> false);
  mk_test "recursive call in an ADT-measured function's own contract rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/adt_decreases_contract_rec_call_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, RecursiveCallInContract _)) -> true
    | _ -> false);
  mk_test "recursive call in an integer-measured function's own contract rejected" (fun () ->
    match load_file "./lustreCheckADTDecreases/int_decreases_contract_rec_call_bad.luce" with
    | Error (`LustreCheckADTDecreasesError (_, RecursiveCallInContract _)) -> true
    | _ -> false);
])

let _ = run_test_tt_main ("frontend LustreDesugarMatchBlocks error tests" >::: [
  mk_test "test if block inside a match arm" (fun () ->
    match load_file "./lustreDesugarMatchBlocks/if_block_in_arm.luce" with
    | Error (`LustreDesugarMatchBlocksError (_, MisplacedNodeItemInMatchArm _)) -> true
    | _ -> false);
  mk_test "test assert inside a match arm" (fun () ->
    match load_file "./lustreDesugarMatchBlocks/assert_in_arm.luce" with
    | Error (`LustreDesugarMatchBlocksError (_, MisplacedNodeItemInMatchArm _)) -> true
    | _ -> false);
  mk_test "test frame block inside a match arm" (fun () ->
    match load_file "./lustreDesugarMatchBlocks/frame_block_in_arm.luce" with
    | Error (`LustreDesugarMatchBlocksError (_, MisplacedNodeItemInMatchArm _)) -> true
    | _ -> false);
  mk_test "test match block inside an if block" (fun () ->
    match load_file "./lustreDesugarMatchBlocks/match_block_in_if_block.luce" with
    | Error (`LustreDesugarMatchBlocksError (_, MisplacedMatchBlock _)) -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                            Lustre Gen Nodes Checks                          *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreGenNodes error tests" >::: [
  mk_test "test quantified variable in an arm of a shared-scrutinee match" (fun () ->
    match load_file "./lustreGenNodes/match_arm_quantified_var.luce" with
    | Error (`LustreGenNodesError (_, MatchScrutineeQuantifiedVariable _)) -> true
    | _ -> false);
  mk_test "test quantified variable in the scrutinee of a shared-scrutinee match" (fun () ->
    match load_file "./lustreGenNodes/match_scrutinee_quantified_var.luce" with
    | Error (`LustreGenNodesError (_, MatchScrutineeQuantifiedVariable _)) -> true
    | _ -> false);
  mk_test "test quantifier in an arm of a shared-scrutinee match" (fun () ->
    match load_file "./lustreGenNodes/match_arm_quantifier.luce" with
    | Error (`LustreGenNodesError (_, MatchScrutineeQuantifier)) -> true
    | _ -> false);
  mk_test "test match block with a shared scrutinee under a restart" (fun () ->
    match load_file "./lustreGenNodes/match_block_scrutinee_under_restart.luce" with
    | Error (`LustreGenNodesError (_, RestartMatchScrutinee)) -> true
    | _ -> false);
  mk_test "test shared scrutinee in the type of a local declaration" (fun () ->
    match load_file "./lustreGenNodes/match_scrutinee_in_local_type.luce" with
    | Error (`LustreGenNodesError (_, MatchScrutineeInLocalDecl)) -> true
    | _ -> false);
  mk_test "test shared scrutinee is accepted after a local declaration error" (fun () ->
    ignore (load_file "./lustreGenNodes/match_scrutinee_in_local_type.luce");
    match load_file "./lustreGenNodes/match_shared_scrutinee_after_local_decl_error.luce" with
    | Ok _ -> true
    | _ -> false);
  mk_test "test arm type error in a shared-scrutinee match is reported" (fun () ->
    match load_file "./lustreGenNodes/match_shared_scrutinee_arm_type_mismatch.luce" with
    | Error (`LustreTypeCheckerError (_, UnequalMatchArmTypes _)) -> true
    | _ -> false);
  mk_test "test shared scrutinee reading an imported mode" (fun () ->
    match load_file "./lustreGenNodes/match_scrutinee_imported_mode.luce" with
    | Error (`LustreGenNodesError (_, MatchScrutineeUnsupported)) -> true
    | _ -> false);
  mk_test "test refined construction mentioning a comprehension index in a global constant" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_comprehension_global_const.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction through a type argument mentioning a comprehension index" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_comprehension_type_arg.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction mentioning a comprehension index in a node-local constant" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_comprehension_local_const.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction mentioning a comprehension index in a constant parameter argument" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_comprehension_const_param.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction mentioning the binder of a refinement type" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_refinement_binder.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction mentioning a quantified variable in a refinement type" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_quantified_in_refinement.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction mentioning a quantified variable in a ghost constant" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_quantified_in_ghost_const.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction whose type argument mentions a refinement binder" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_type_arg_refinement_binder.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction whose type argument mentions a binder of a declared type" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_type_arg_in_type_decl.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction holding one whose type argument mentions a binder" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_nested_type_arg_binder.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction holding an ascription in a refinement predicate" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_ascription_in_refinement.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionNotConstant _)) -> true
    | _ -> false);
  mk_test "test refined construction holding a function call in a refinement predicate" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_call_in_refinement.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionNotConstant _)) -> true
    | _ -> false);
  mk_test "test refined construction holding an ascription in a decreases measure" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_ascription_in_decreases.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionNotConstant _)) -> true
    | _ -> false);
  mk_test "test refined construction mentioning a match arm variable that shadows a constant" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_match_pattern_var_shadowing.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable v)) ->
      HString.string_of_hstring v = "k"
    | _ -> false);
  mk_test "test refined construction whose type argument mentions a comprehension index in a constant parameter argument" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_type_arg_const_param_comprehension.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction whose type argument mentions a quantified variable in a ghost constant" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_type_arg_quantified_ghost_const.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction mentioning a variable bound by a match arm" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_match_pattern_var.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction whose type argument mentions the refinement binder of an input type" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_type_arg_input_refinement.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionBoundVariable _)) -> true
    | _ -> false);
  mk_test "test refined construction in an argument for a constant parameter in a 'when' branch" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_lazy_when_const_param.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionUnderLazyGuard)) -> true
    | _ -> false);
  mk_test "test refined construction in an argument for a constant parameter in a when block" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_lazy_when_block_const_param.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionUnderLazyGuard)) -> true
    | _ -> false);
  mk_test "test refined construction in an argument for a constant parameter under 'or else'" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_lazy_or_else_const_param.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionUnderLazyGuard)) -> true
    | _ -> false);
  mk_test "test refined construction in an argument for a constant parameter under '==>'" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_lazy_impl_const_param.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionUnderLazyGuard)) -> true
    | _ -> false);
  mk_test "test refined construction in a refinement predicate under 'and then'" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_lazy_and_then_refinement.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionUnderLazyGuard)) -> true
    | _ -> false);
  mk_test "test refined construction in an argument for a constant parameter in a match arm" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_lazy_match_arm_const_param.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionUnderLazyGuard)) -> true
    | _ -> false);
  mk_test "test refined construction in an argument for a constant parameter in an if block" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_lazy_if_block_const_param.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionUnderLazyGuard)) -> true
    | _ -> false);
  mk_test "test refined construction in an argument for a constant parameter in a frame block" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_lazy_frame_block_const_param.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionUnderLazyGuard)) -> true
    | _ -> false);
  mk_test "test refined construction in a decreases measure under 'when'" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_lazy_when_decreases.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionUnderLazyGuard)) -> true
    | _ -> false);
  mk_test "test refined construction mentioning a variable of the enclosing node" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_node_variable.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionNodeVariable)) -> true
    | _ -> false);
  mk_test "test refined construction whose type mentions a type parameter of a type declaration" (fun () ->
    match load_file "./lustreGenNodes/refined_construction_type_decl_type_param.luce" with
    | Error (`LustreGenNodesError (_, RefinedConstructionTypeParameter)) -> true
    | _ -> false);
  mk_test "test ascribed scrutinee under a quantifier is accepted" (fun () ->
    match load_file "./lustreGenNodes/match_ascribed_scrutinee_quantifier.luce" with
    | Ok _ -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                 Lustre Desugar Array Comprehensions Checks                  *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreDesugarArrayComprehensions error tests" >::: [
  mk_test "test comprehension beside a refined field in a global constant" (fun () ->
    match load_file "./lustreDesugarArrayComprehensions/comprehension_in_refined_construction_global.luce" with
    | Error (`LustreDesugarArrayComprehensionsError (_, ComprehensionInRefinedConstruction)) -> true
    | _ -> false);
  mk_test "test comprehension beside a refined field in a node-local constant" (fun () ->
    match load_file "./lustreDesugarArrayComprehensions/comprehension_in_refined_construction_local.luce" with
    | Error (`LustreDesugarArrayComprehensionsError (_, ComprehensionInRefinedConstruction)) -> true
    | _ -> false);
  mk_test "test comprehension beside a refined field in a constant parameter argument" (fun () ->
    match load_file "./lustreDesugarArrayComprehensions/comprehension_in_refined_construction_const_param.luce" with
    | Error (`LustreDesugarArrayComprehensionsError (_, ComprehensionInRefinedConstruction)) -> true
    | _ -> false);
])

(* *************************************************************************** *)
(*                           Lustre Ast Printing                               *)
(* *************************************************************************** *)
let _ = run_test_tt_main ("frontend LustreAst printing tests" >::: [
  (* The constructors of an instantiation of a polymorphic datatype are named
     after the instantiation; what is displayed is the source name. *)
  mk_test "test a constructor term prints under its source name" (fun () ->
    let pos = Lib.dummy_pos in
    let hs = HString.mk_hstring in
    let e =
      LustreAst.ADTTerm (pos, [], hs "List<int>$Cons",
        [LustreAst.ADTTerm (pos, [], hs "List<int>$Nil", [])])
    in
    Format.asprintf "%a" LustreAst.pp_print_expr e = "Cons(Nil)");
  mk_test "test a constructor tester prints under its source name" (fun () ->
    let pos = Lib.dummy_pos in
    let hs = HString.mk_hstring in
    let e = LustreAst.ADTTester (pos, LustreAst.Ident (pos, hs "x"), hs "List<int>$Cons") in
    Format.asprintf "%a" LustreAst.pp_print_expr e = "Cons?(x)");
])

(* *************************************************************************** *)
(*                              LustreFunDefs                                  *)
(* *************************************************************************** *)

(* The size of the definitions of the recursive function [F] of the model, as
   the length of their printed bodies *)
let size_of_definitions file =
  Flags.Smt.set_solver `Z3_SMTLIB ;
  match LustreInput.of_file false file with
  | Ok (Some (subsystems, globals, _)) ->
    let nodes =
      SubSystem.all_subsystems_of_list subsystems
      |> List.concat_map LustreNode.nodes_of_subsystem
    in
    let f =
      List.find
        (fun { LustreNode.node_id ; _ } ->
          HString.string_of_hstring (NodeId.get_name node_id) = "F")
        nodes
    in
    let defs =
      LustreFunDefs.compute_all
        ~adt_junk_ufs:globals.LustreGlobals.adt_junk_ufs nodes
    in
    LustreFunDefs.blocks_of_node defs f.LustreNode.node_id
    |> List.concat
    |> List.fold_left
      (fun acc (_, _, body) -> acc + String.length (Term.string_of_term body))
      0
  | _ -> assert_failure "the model does not load"

let _ = run_test_tt_main ("LustreFunDefs tests" >::: [
  "definition of a helper chain is linear in its depth" >:: (fun _ ->
    let size = size_of_definitions "./lustreFunDefs/helper_chain.luce" in
    assert_bool
      (Format.sprintf "definitions of %d characters" size)
      (size > 0 && size < 10_000));
])
