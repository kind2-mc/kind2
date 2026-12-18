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

(** Normalize a Lustre AST to ease in translation to a transition system

  The two main requirements of this normalization are to:
    1. Guard any unguarded pre expressions 
    2. Generate any needed local identifiers or oracles

  Identifiers are constructed with a numeral prefix followed by a type suffix.
  e.g. 2_glocal or 6_oracle. These are not valid lustre identifiers and are
  expected to be transformed into indexes with the numeral as a branch and the
  suffix type as the leaf.

  Generated locals/oracles are referenced inside the AST via an Ident expression
  but the actual definition is not added to the AST. Instead it is recoreded in
  the generated_identifiers record.

  pre operators are explicitly guarded in the AST by an oracle variable
  if they were originally unguarded
    e.g. pre expr => oracle -> pre expr

  The following parts of the AST are abstracted by locals:

  1. Arguments to node calls that are not identifiers
    e.g.
      Node expr1 expr2 ... exprn
      =>
      Node l1 l2 ... ln
    where each li is a local variable and li = expri

  2. Arguments to the pre operator that are not identifiers
    e.g.
      pre expr => pre l
    where l = expr

  3. Node calls
    e.g.
      x1, ..., xn = ... op node_call(a, b, c) op ...
      => x1, ..., xn = ... op (l1, ..., ln) op ...
    where (l1, ..., ln) is a group (list) expression
      and each li corresponds to an output of the node_call
      If node_call has only one output, it is instead just an ident expression
    (Note that there is no generated equality here, how the node call is
      referenced at the stage of a LustreNode is by the node_call record where
      the output holds the state variables produced by the node call)

  4. Properties checked expression
  5. Assertions checked expression
  6. Condition of node calls (if it is not equivalent to true)
  7. Restarts of node calls (if it is not a constant)

@author Andrew Marmaduke *)

open Lib
open GeneratedIdentifiers

module A = LustreAst
module NI = NodeId
module AH = LustreAstHelpers
module AIC = LustreAstInlineConstants
module Ctx = TypeCheckerContext
module Chk = LustreTypeChecker
module LDAT = LustreDesugarADTs

type error = [
  | `LustreAstNormalizerError
  | `LustreSyntaxChecksError of Lib.position * LustreSyntaxChecks.error_kind
]

(* A call to a function applied to quantified variables that can neither be
   inlined nor be compiled to an application of the functional symbol of the
   callee (see [normalize_expr]) *)
exception Quantified_call_not_callable of Lib.position * HString.t * NI.t

(* A call in the measure of a decreases clause to a function that cannot be
   inlined (see [normalize_expr]) *)
exception Call_in_measure_not_supported of Lib.position * NI.t

(* A measure of a decreases clause whose normalization introduces a variable
   other than an input of the function (see [normalize_contract]) *)
exception Measure_not_supported of Lib.position

(* An index variable of an array definition, an argument of a node call, that
   ranges over a dimension whose size is a constant too large for the call to
   be expanded into one instance per index (see [index_types_of_array_type]):
   the position of the definition, the index variable and the size *)
exception Array_index_range_too_large of Lib.position * HString.t * HString.t

type warning_kind = 
  | UnguardedPreWarning of A.expr
  | UseOfAssertionWarning

let warning_message warning = match warning with
  | UnguardedPreWarning expr -> "Unguarded pre in expression " ^ A.string_of_expr expr
  | UseOfAssertionWarning ->
    "Assertions are not checked; please consider using a contract assumption instead"

let error_if_lus_strict = function
  | UnguardedPreWarning _ -> true
  | UseOfAssertionWarning -> false

type warning = [
  | `LustreAstNormalizerWarning of Lib.position * warning_kind
]

let mk_warning pos kind = `LustreAstNormalizerWarning (pos, kind)

let unwrap result = match result with
  | Ok r -> r
  | Error e ->
    let msg = LustreErrors.error_message e in
    Log.log L_debug "(Lustre AST Normalizer Internal Error: %s)" msg;
    assert false

(* Structural equality of expressions, ignoring positions. Beyond [depth], if
   given, expressions are conservatively treated as unequal. *)
let expr_equal ?depth e1 e2 =
  match AH.syn_expr_equal depth e1 e2 with
  | Ok true -> true
  | Ok false | Error () -> false

(* A local is keyed by its definition and by the sizes of the dimensions of
   the index variables it is generalized over: the local of a definition over
   an index variable of size 3 has no elements for an index variable of
   size 5 *)
module LocalHash = struct
  type t = A.expr list * A.expr
  let equal (sizes1, x) (sizes2, y) =
    List.equal (expr_equal ~depth:6) sizes1 sizes2 && expr_equal ~depth:6 x y

  let hash (_, x) = AH.hash (Some 6) x
end

module LocalCache = Hashtbl.Make(LocalHash)

(* Key of a proof obligation: its source position and the condition it
   requires. The guards are not part of the key but of the value, so that an
   obligation implied by an emitted one can be dropped (mk_obligation). *)
module ObligationHash = struct
  type t = Lib.position * A.expr
  let equal (p1, e1) (p2, e2) = Lib.equal_pos p1 p2 && expr_equal e1 e2

  let hash (_, e) = AH.hash None e
end

module ObligationCache = Hashtbl.Make(ObligationHash)

module NodeArgHash = struct
  type t = A.expr
  let equal x y = expr_equal x y

  let hash = AH.hash (Some 6)
end

module NodeArgCache = Hashtbl.Make(NodeArgHash)

let force_fresh = true
  (*
  As of today, this flag should be true when the condition below holds
  (IVC, MCS and CONTRACTCK use modelElement which assumes it is the case)
  The flag is always set to true because it is safe to do so and in this way
  we don't need to worry about keeping the condition up-to-date:

  Flags.IVC.compute_ivc () ||
  (match Flags.enabled () with
  | modules when List.mem `MCS modules -> true
  | modules when List.mem `CONTRACTCK modules -> true
  | _ -> false
  )*)

let local_cache = LocalCache.create 20

(* The locals that hold the sizes of arrays whose names a variable bound
   around an access shadows (see [mk_array_access_obligation]). A size names
   the constants of the node only, so its definition alone keys its local,
   which [local_cache] would share with a definition naming the bound
   variables *)
let size_local_cache = LocalCache.create 20
let node_arg_cache = NodeArgCache.create 20

(* A call to a function abstracted in the node being normalized, to be
   shared by the later calls of the node to the same function with the same
   arguments (see [mk_fresh_call]) *)
type shared_call = {
  sc_callee : NI.t;
  sc_args : A.expr list;
  sc_cond : A.expr;
  sc_restart : A.expr;
  sc_defaults : A.expr list option;
  sc_scope : (Lib.position * NI.t) list;
  sc_ref : HString.t;
  (* The lazy contexts the call was made under, innermost first *)
  sc_context : (A.expr * A.expr * int) list;
  sc_name : HString.t;
}

let shared_calls : shared_call list ref = ref []
(* A call applied to enclosing quantified variables (see [mk_fresh_qcall]) *)
type qcall_entry = {
  (* The variables bound by the enclosing quantifiers, outermost first *)
  qc_vars : A.typed_ident list;
  (* The instance retained for the call *)
  qc_inst : HString.t;
  qc_callee : NI.t;
  qc_args : A.expr list;
  (* The output of the callee the call is projected to, if any *)
  qc_proj : int;
}

(* The calls applied to enclosing quantified variables, by the name they are
   abstracted to. Such a name stands for an application of the functional
   symbol of the callee to the variables the quantifiers bind, so an
   expression that mentions it is only meaningful under them *)
let qcalls_by_name : qcall_entry StringMap.t ref = ref StringMap.empty
(* Proof obligations already emitted, each recording the enclosing
   quantifiers and guards it was emitted under *)
let obligation_cache : (HString.t list * A.expr list) list ObligationCache.t =
  ObligationCache.create 20

(* The types of the identifiers generated in the node being normalized, which
   the locals generated for an expression do not always record: a local
   reused from [local_cache], an oracle, or the output of a call, is not
   among them. The
   type of the output of a call is only inferred when it is needed. The body
   of an inlined call is typed with the types of the identifiers in its
   normalized arguments (see [normalize_expr]) *)
let generated_types : A.lustre_type Lazy.t HString.HStringHashtbl.t =
  HString.HStringHashtbl.create 20

let add_generated_type id ty =
  if not (HString.HStringHashtbl.mem generated_types id) then
    HString.HStringHashtbl.add generated_types id ty

let clear_cache () =
  LocalCache.clear local_cache;
  LocalCache.clear size_local_cache;
  HString.HStringHashtbl.clear generated_types;
  NodeArgCache.clear node_arg_cache;
  shared_calls := [];
  qcalls_by_name := StringMap.empty;
  ObligationCache.clear obligation_cache;

type info = {
  context : Ctx.tc_context;
  (* Index variables of the enclosing array equation, each mapped to the bound
     and the size expression of the dimension it ranges over, its index type,
     and the type of the array being defined *)
  inductive_variables :
    (int option * LustreAst.expr * LustreAst.lustre_type * LustreAst.lustre_type)
      StringMap.t;
  quantified_variables : LustreAst.typed_ident list;
  node_is_input_const : (bool list) NI.Map.t;
  (* The functions, imported or not, lemmas included: a call to one is a
     function of its arguments, which calls with the same arguments can
     share (see [mk_fresh_call]) *)
  functions : NI.Set.t;
  contract_calls_info : LustreAst.contract_node_decl NI.Map.t;
  contract_scope : (Lib.position * NI.t) list;
  contract_ref : HString.t;
  interpretation : HString.t StringMap.t;
  local_group_projection : int;
  inlinable_funcs : LustreAst.node_decl NI.Map.t;
  (* Functions that may be applied to enclosing quantified variables even
     though they cannot be inlined, because the transition system gives their
     outputs a functional symbol the call can be compiled to (see
     [LustreUserFunctions.uf_callable_functions]) *)
  uf_callable_funcs : NI.Set.t;
  (* Branch conditions of the enclosing lazy contexts: the normalized condition,
     the same condition as the user wrote it (kept for display only), and the
     'pre' nesting depth at which it was pushed. The depth lets selector proof
     obligations line up a guard with a selector that sits under a different
     number of 'pre's (see mk_selector_obligation). *)
  call_context : (LustreAst.expr * LustreAst.expr * int) list;
  (* Conditions of the enclosing eager constructs ('if', 'and', 'or', '=>')
     under which the value of the expression being normalized matters, with
     the 'pre' nesting depth at which each was pushed. They establish nothing
     about the definedness of a selector, so they play no part in its proof
     obligation, but they do establish its constructor as far as its value is
     concerned (see selector_statically_guarded). *)
  value_context : (LustreAst.expr * int) list;
  (* Number of enclosing 'pre' operators *)
  pre_depth : int;
  (* False while normalizing arguments a second time for the node instance an
     inlined call retains, whose proof obligations (for selectors and array
     accesses) the inlined expansion already emitted *)
  emit_obligations : bool;
  inlined_expr_ctx : bool;
  (* Whether the expression being normalized is (part of) the measure of a
     decreases clause, which must be an expression of the inputs of the
     function alone (see [normalize_contract]) *)
  in_measure : bool;
  adt_map : LDAT.adt_map;
}

let add_ty_to_info info id ty =
  { info with context = Ctx.add_ty info.context id ty }

let infer_type info node_id expr =
  let ty, _, _ = Chk.infer_type_expr info.context node_id expr |> unwrap in
  ty

let pp_print_generated_identifiers ppf gids =
  let locals_list = StringMap.bindings gids.locals in
  let contract_calls_list = StringMap.bindings gids.contract_calls
    |> List.map (fun (x, (y, z, w)) -> x, y, z, w)
  in
  let pp_print_local ppf (id, ty) = Format.fprintf ppf "(%a, %a)"
    HString.pp_print_hstring id
    LustreAst.pp_print_lustre_type ty
  in
  let pp_print_node_arg ppf (id, b, ty, e) = Format.fprintf ppf "(%a, %b, %a, %a)"
    HString.pp_print_hstring id
    b
    LustreAst.pp_print_lustre_type ty
    LustreAst.pp_print_expr e
  in
  let pp_print_oracle ppf (id, ty, e) = Format.fprintf ppf "(%a, %a, %a)"
    HString.pp_print_hstring id
    LustreAst.pp_print_lustre_type ty
    LustreAst.pp_print_expr e
  in
  let pp_print_context ppf = function
    | Some ctx -> Format.fprintf ppf "%a" HString.pp_print_hstring ctx
    | None -> ()
  in
  let pp_print_call = (fun ppf (pos, output, cond, restart, ctx, node_id, args, defaults, inlined) ->
    Format.fprintf ppf 
      "%a: %a = call(%a,%a,(restart %a every %a)(%a),%a)%s"
      pp_print_position pos
      HString.pp_print_hstring output
      A.pp_print_expr cond
      pp_print_context ctx
      NI.pp_print_node_id_internal_name node_id
      A.pp_print_expr restart
      (pp_print_list A.pp_print_expr ",@ ") args
      (pp_print_option (pp_print_list A.pp_print_expr ",@")) defaults
      (if inlined then " %inlined" else ""))
  in
  let pp_print_qcall = (fun ppf (qvars, output, inst, node_id, args) ->
    Format.fprintf ppf
      "%a = uf_call(%a,(%a))[forall %a][instance %a]"
      HString.pp_print_hstring output
      NI.pp_print_node_id_internal_name node_id
      (pp_print_list A.pp_print_expr ",@ ") args
      (pp_print_list A.pp_print_typed_ident ",@ ") qvars
      HString.pp_print_hstring inst)
  in
  let pp_print_source ppf source = Format.fprintf ppf (match source with
    | Local -> "local"
    | Input -> "input"
    | Output -> "output"
    | Ghost -> "ghost"
    | ClockedOutput _ -> "clocked output")
  in
  let pp_print_refinement_type_constraint ppf (source, pos, id, rexpr, _) =
    Format.fprintf ppf "(%a, %a, %a, %a)"
      pp_print_source source
      Lib.pp_print_position pos
      HString.pp_print_hstring id
      A.pp_print_expr rexpr
  in
  let pp_print_obligation ppf (pos, id, oexpr) =
    Format.fprintf ppf "(%a, %a, %a)"
      Lib.pp_print_position pos
      HString.pp_print_hstring id
      A.pp_print_expr oexpr
  in
  let pp_print_empty_map ppf (id, kt, vt) =
    Format.fprintf ppf "(%a, %a, %a)"
      HString.pp_print_hstring id
      A.pp_print_lustre_type kt 
      A.pp_print_lustre_type vt
  in
  let pp_print_map_element_update ppf (id, expr1, expr2, expr3, idx, kt, vt) = 
    Format.fprintf ppf "(%a, %a, %a, %a, %a, %a, %a)" 
      HString.pp_print_hstring id 
      A.pp_print_expr expr1 
      A.pp_print_expr expr2 
      A.pp_print_expr expr3 
      HString.pp_print_hstring idx
      A.pp_print_lustre_type kt 
      A.pp_print_lustre_type vt 
  in
  let pp_print_contract_call ppf (ref, pos, scope, decl) = Format.fprintf ppf "%a := (%a, %a): %a"
    HString.pp_print_hstring ref
    pp_print_position pos
    (pp_print_list (pp_print_pair Lib.pp_print_position NI.pp_print_node_id_user_name ":") "::") scope
    (pp_print_list A.pp_print_contract_item ";") decl
  in
  let pp_print_equation ppf (_, _, lhs, expr, _) = Format.fprintf ppf "%a = %a"
    A.pp_print_eq_lhs lhs
    A.pp_print_expr expr
  in
  let pp_print_set_binops ppf (id, expr1, expr2, _, _, _) = Format.fprintf ppf "binop: (%a, %a, %a)"
    HString.pp_print_hstring id
    A.pp_print_expr expr1 
    A.pp_print_expr expr2
  in
  let pp_print_set_insertions ppf (id, expr1, expr2, _, _) = Format.fprintf ppf "set_update: (%a, %a, %a)"
    HString.pp_print_hstring id
    A.pp_print_expr expr1 
    A.pp_print_expr expr2
  in
  Format.fprintf ppf "%a\n%a\n%a\n%a\n%a\n%a\n%a\n%a\n%a\n%a\n%a\n%a\n%a\n%a\n%a\n"
    (pp_print_list pp_print_oracle "\n") gids.oracles
    (pp_print_list pp_print_local "\n") gids.ib_oracles
    (pp_print_list pp_print_node_arg "\n") gids.node_args
    (pp_print_list pp_print_local "\n") locals_list
    (pp_print_list pp_print_call "\n") gids.calls
    (pp_print_list pp_print_qcall "\n") gids.qcalls
    (pp_print_list pp_print_refinement_type_constraint "\n") gids.refinement_type_constraints
    (pp_print_list pp_print_obligation "\n") gids.selector_obligations
    (pp_print_list pp_print_obligation "\n") gids.array_bounds_obligations
    (pp_print_list pp_print_empty_map "\n") gids.empty_maps
    (pp_print_list pp_print_map_element_update "\n") gids.map_element_updates
    (pp_print_list pp_print_contract_call "\n") contract_calls_list
    (pp_print_list pp_print_equation "\n") gids.equations
    (pp_print_list pp_print_set_binops "\n") gids.set_binops
    (pp_print_list pp_print_set_insertions "\n") gids.set_insertions

let compute_node_input_constant_mask decls =
  let over_decl map = function
  | A.NodeDecl (_, (id, _, _, _, inputs, _, _, _, _)) ->
    let is_consts = List.map (fun (_, _, _, _, c) -> c) inputs in
    NI.Map.add id is_consts map
  | FuncDecl (_, (id, _, _, _, inputs, _, _, _, _), _) ->
    let is_consts = List.map (fun (_, _, _, _, c) -> c) inputs in
    NI.Map.add id is_consts map
  | _ -> map
  in List.fold_left over_decl NI.Map.empty decls

let collect_function_ids decls =
  List.fold_left
    (fun set -> function
       | A.FuncDecl (_, (id, _, _, _, _, _, _, _, _), _) -> NI.Set.add id set
       | _ -> set)
    NI.Set.empty decls

let collect_contract_node_decls decls =
  let over_decl map = function
  | A.ContractNodeDecl (_, (id, params, inputs, outputs, equations)) ->
    NI.Map.add id (id, params, inputs, outputs, equations) map
  | _ -> map
  in List.fold_left over_decl NI.Map.empty decls


(* [i] is module state used to guarantee newly created identifiers are unique *)
let i = ref 0

let contract_ref = ref 0

(* The instances a call in an array equation expands into (see
   [expand_node_call]) share the position of the call, and so would the names
   of the properties lifted from them: each instance is registered here with
   its indices, by physical equality, until the expanded equation has been
   normalized *)
let expanded_call_instances : (A.expr * int list) list ref = ref []

let call_instance_of_expr expr =
  try List.assq expr !expanded_call_instances with Not_found -> []

(* The calls of an array equation that every instance of an expression
   expanded per index makes alike (see [expand_node_calls_in_place]): the
   instances hold the same call, by physical equality, which is normalized
   once, into the expression recorded here for each projection of the
   equation, until the expanded equation has been normalized *)
let shared_index_free_calls : (A.expr * (int * A.expr) list ref) list ref = ref []

let reset_expanded_calls () =
  expanded_call_instances := [];
  shared_index_free_calls := []

let dpos = Lib.dummy_pos

(* The index [k] of an array, as a constant *)
let mk_index ?(pos = dpos) k = A.Const (pos, A.Num (HString.mk_hstring (string_of_int k)))

let union_list ids =
  List.fold_left (fun x y -> union x y ) (empty ()) ids

let record_source_expr gids normalized_expr original_expr =
  let key = HString.mk_hstring (A.string_of_expr normalized_expr) in
  { gids with expr_source_map = StringMap.add key original_expr gids.expr_source_map }

(* What a property was written as, under its own name.

   Not [record_source_expr]: that is keyed by the variable an expression
   was abstracted to, and a reachability query for [P] normalizes to
   [not P], which is the same variable as a property written [not P].
   A property name is its own. *)
let record_prop_source gids name original_expr =
  match name with
  | None -> gids
  | Some name ->
    { gids with prop_source_map = StringMap.add name original_expr gids.prop_source_map }

let get_inductive_vars ind_vars expr =
  let vars = AH.vars_without_node_call_ids expr in
  let ind_vars = List.map fst (StringMap.bindings ind_vars) in
  List.filter (fun x -> A.SI.mem x vars) ind_vars

let expr_has_inductive_var ind_vars expr =
  match get_inductive_vars ind_vars expr with
  | [] -> false
  | _ -> true

(* Whether [expr] only refers to inductive variables, quantified variables,
   constants and enum variants, so its value does not change over time *)
let index_is_time_invariant info expr =
  AH.expr_is_time_invariant
    (fun v ->
      StringMap.mem v info.inductive_variables
      || List.exists (fun (_, q, _) -> HString.equal q v) info.quantified_variables
      || Ctx.lookup_const info.context v <> None
      || Ctx.is_enum_variant info.context v)
    expr

let new_contract_reference () =
  contract_ref := ! contract_ref + 1;
  HString.mk_hstring (string_of_int !contract_ref)

(** Build index type [0, size-1] for one dimension. *)
let mk_index_type pos size_expr =
    let id = HString.mk_hstring "_" in
    let zero = A.Const (pos, A.Num (HString.mk_hstring "0")) in
    let bound_var = A.Ident (pos, id) in
    let lb = A.CompOp (pos, A.Lte, zero, bound_var) in
    let ub = A.CompOp (pos, A.Lt, bound_var, size_expr) in
    A.RefinementType (pos, (pos, id, A.Int pos),
      A.BinaryOp (pos, A.And, lb, ub))

let rec index_types_of_array_type pos ty =
  match ty with
  | A.ArrayType (_, (inner_ty, size_expr)) -> (
    let r = index_types_of_array_type pos inner_ty in
    let index_ty = mk_index_type pos size_expr in
    (* A size too large for a native integer, which constant folding can
       produce from small literals, is treated as one that is not known
       statically: the node calls over the index variables are then not
       expanded into one instance per index, as for a symbolic size *)
    match size_expr with
    | A.Const (_, A.Num n) ->
      (n |> HString.string_of_hstring |> int_of_string_opt, size_expr, index_ty) :: r
    | _ -> (None, size_expr, index_ty) :: r
    )
  | _ -> []

(* Clean-ups applied to a guard built for display in a selector obligation.
   Rewrites the top of the expression only; the obligation the solver sees is
   built from the normalized guard and is unaffected. *)
let rec process_for_display expr =
  match expr with
  (* Double negation elimination *)
  | A.UnaryOp (_, A.Not, A.UnaryOp (_, A.Not, e)) -> process_for_display e
  | e -> e

(* The left-hand side of the equation of [name], defined by [expr], over the
   index variables [expr] mentions, followed by [indices], and [nexpr]
   indexed by those index variables *)
let generalize_to_array_expr ?(indices = []) name ind_vars expr nexpr =
  let ind_vars = get_inductive_vars ind_vars expr in
  let eq_lhs =
    match ind_vars @ indices with
    | [] -> A.StructDef (dpos, [SingleIdent (dpos, name)])
    | is -> A.StructDef (dpos, [ArrayDef (dpos, name, is)])
  in
  let nexpr =
    List.fold_left (fun acc ind_var ->
      A.IndexAccess (dpos, acc, A.Ident (dpos, ind_var), Array)
    ) nexpr ind_vars
  in
  eq_lhs, nexpr

(* The type of a local defined by [expr], of type [ty], that
   [generalize_to_array_expr] generalizes to an array over the index variables
   [expr] mentions: [ty] wrapped in the dimensions those variables range
   over *)
let generalized_type pos ind_vars ty expr =
  List.fold_right
    (fun id acc ->
      let (_, size, _, _) = StringMap.find id ind_vars in
      A.ArrayType (pos, (acc, size)))
    (get_inductive_vars ind_vars expr)
    ty

(* [if var = 0 then e0 else if var = 1 then e1 else ... e(n-1)] for the
   non-empty list [e0; ...; e(n-1)] *)
let ite_over_index var es =
  let rec ite k = function
    | [] -> assert false
    | [e] -> e
    | e :: es ->
      let cond = A.CompOp (dpos, A.Eq, A.Ident (dpos, var), mk_index k) in
      A.TernaryOp (dpos, A.Ite, cond, e, ite (k + 1) es)
  in
  ite 0 es

(* The output of an inlinable function applied to [args]: the right-hand side
   of the equation of the output, with each local variable replaced by its own
   definition and each input by its argument. The equations may be in any
   order, and cannot depend on each other cyclically (see
   LustreAstDependencies). *)
let get_inline_func_expr inlinable_funcs name args =
  let (_, _, _, _, inputs, outputs, _, items, _) : A.node_decl =
    match NI.Map.find_opt name inlinable_funcs with
    | Some nd -> nd
    | None -> assert false
  in
  let defs =
    items |> List.fold_left (fun acc item ->
      match item with
      | A.RestartBlock _ -> assert false (* desugared in lustreGenNodes *)
      | A.Body (Equation (_, StructDef (_, [lhs]), rhs)) -> (
        match lhs with
        | A.SingleIdent (_, v) -> StringMap.add v rhs acc
        | ArrayDef _ ->
          assert false (* rejected earlier in pipeline *)
        | TupleStructItem _ | TupleSelection _ | FieldSelection _
        | ArraySliceStructItem _ -> assert false (* unreachable *)
      )
      | IfBlock _ | WhenBlock _ | FrameBlock _ | MatchBlock _ ->
        assert false (* desugared earlier in pipeline *)
      (* A property of the function is checked in the instance an inlined
         call retains *)
      | AnnotProperty _ | Auto _ -> acc
      | Body (Assert _) | AnnotMain _ ->
        assert false (* rejected earlier in pipeline *)
      | A.Body (Equation (_, StructDef (_, _), _)) ->
        assert false (* rejected earlier in pipeline, should we support it? *)
    )
    StringMap.empty
  in
  (* The definition of a variable in terms of the inputs, memoized *)
  let resolved = Hashtbl.create 7 in
  let rec resolve v =
    match Hashtbl.find_opt resolved v with
    | Some e -> e
    | None ->
      let rhs = StringMap.find v defs in
      let subst =
        AH.vars_without_node_call_ids rhs
        |> A.SI.elements
        |> List.filter (fun v' -> StringMap.mem v' defs)
        |> List.map (fun v' -> (v', resolve v'))
      in
      let e = AH.apply_subst_in_expr subst rhs in
      Hashtbl.add resolved v e;
      e
  in
  let output =
    match outputs with
    | [(_, id, _, _)] -> id
    | _ -> assert false (* inlinable functions have a single output *)
  in
  let input_map =
    List.map2 (fun (_, id, _, _, _) e -> (id, e)) inputs args
  in
  AH.apply_subst_in_expr input_map (resolve output)

let mk_fresh_node_arg_local info pos is_const expr_type expr =
  match NodeArgCache.find_opt node_arg_cache expr with
  | Some nexpr -> nexpr, empty ()
  | None ->
  i := !i + 1;
  let prefix = HString.mk_hstring (string_of_int !i) in
  let name = HString.concat2 prefix (HString.mk_hstring "_gklocal") in
  let nexpr = A.Ident (pos, name) in
  let ind_vars = info.inductive_variables in
  let (eq_lhs, nexpr) = generalize_to_array_expr name ind_vars expr nexpr in
  let gids = { (empty ()) with
    node_args = [(name, is_const, expr_type, expr)];
    equations = [(info.quantified_variables, info.contract_scope, eq_lhs, expr, None)]; }
  in
  NodeArgCache.add node_arg_cache expr nexpr;
  nexpr, gids

let mk_fresh_dummy_index _ =
  i := !i + 1;
  let prefix = HString.mk_hstring (string_of_int !i) in
  let name = HString.concat2 prefix (HString.mk_hstring "_index") in
  name

let rec mk_enum_expr ?(mk_enum=true) adt_map ctx node_id expr_type expr =
  let rec mk ctx n expr_type expr = 
    let expr_type = Chk.expand_type_syn_reftype_history ctx expr_type |> unwrap in
    match expr_type with
    | A.EnumType (_, _, values) when mk_enum -> (
      let first_value = List.hd values in
      let last_value = List.hd (List.rev values) in
      let l = A.CompOp (dpos, A.Lte, A.Ident(dpos, first_value), expr) in
      let u = A.CompOp (dpos, A.Lte, expr, A.Ident(dpos, last_value)) in
      [A.BinaryOp (dpos, A.And, l, u), true]
    )
    | A.ArrayType (_, (ty, upper_bound)) ->
      let id_str = mk_fresh_dummy_index () in
      let id = A.Ident (dpos, id_str) in
      let ctx = Ctx.add_ty ctx id_str (A.Int dpos) in
      let expr = A.IndexAccess (dpos, expr, id, Array) in
      let rexpr = mk ctx (succ n) ty expr in
      let l = A.CompOp (dpos, A.Lte, A.Const (dpos, A.Num (HString.mk_hstring "0")), id) in
      let u = A.CompOp (dpos, A.Lt, id, upper_bound) in
      let assumption = A.BinaryOp (dpos, A.And, l, u) in
      let var = dpos, id_str, (A.Int dpos) in
      let body = fun e -> A.BinaryOp (dpos, A.Impl, assumption, e) in
      List.map (fun (e, is_original) -> A.Quantifier (dpos, A.Forall, [var], body e), is_original) rexpr
    | TupleType (p, tys) ->
      List.mapi (fun i ty ->
         let i = i |> string_of_int |> HString.mk_hstring in
         mk ctx n ty (A.IndexAccess (dpos, expr, A.Const (p, A.Num i), A.Tuple))
      ) tys |> List.flatten
    | RecordType (_, rname, tys) ->
      (* If record type came from desugared ADT, the constraint only applies
         if the constructor is selected *)
      (match LDAT.HStringMap.find_opt rname adt_map with
      | Some adt_info ->
        let tag_expr = A.FieldProject (dpos, expr, adt_info.LDAT.disc_field, A.RecordField) in
        List.concat_map (fun (_, fname, ftype) ->
          if not (Ctx.type_contains_enum ctx ftype) then []
          else
            let constraints = mk ctx n ftype (A.FieldProject (dpos, expr, fname, A.RecordField)) in
            if HString.equal fname adt_info.LDAT.disc_field || constraints = [] then constraints
            else
              match LDAT.ctor_of_payload_field adt_info fname with
              | None -> constraints
              | Some ctor ->
                let guard = A.CompOp (dpos, A.Eq, tag_expr, A.Ident (dpos, ctor)) in
                List.map (fun (c, is_orig) -> A.BinaryOp (dpos, A.Impl, guard, c), is_orig) constraints
        ) tys
      | None ->
        let mk_proj i = A.FieldProject (dpos, expr, i, A.RecordField) in
        let tys = List.filter (fun (_, _, ty) -> Ctx.type_contains_enum ctx ty) tys in
        let tys = List.map (fun (_, i, ty) -> mk ctx n ty (mk_proj i)) tys in
        List.fold_left (@) [] tys)
    | A.Set (_, _, kt) ->
      let idx_str = mk_fresh_dummy_index () in
      let idx = A.Ident (dpos, idx_str) in
      let ctx = Ctx.add_ty ctx idx_str kt in
      let rexpr1 = mk ctx (succ n) kt idx in
      let key_in_map = A.BinaryOp (dpos, A.In Set, idx, expr) in
      let enum_exprs = List.map fst (mk_enum_expr adt_map ctx node_id kt idx) in
      let assumption1 = List.fold_left (fun acc e ->
          A.BinaryOp (dpos, A.And, acc, e)
        ) key_in_map enum_exprs
      in
      let base_kt = Chk.expand_type_syn_reftype_history ctx kt |> Result.get_ok in 
      let var = dpos, idx_str, base_kt in
      let body = fun e a -> A.BinaryOp (dpos, A.Impl, a, e) in
      let res = 
      List.map (fun (e, _) -> 
        A.Quantifier (dpos, A.Forall, [var], body e assumption1), true
      ) rexpr1 
      in
      (*Format.fprintf Format.std_formatter "Generated constraints: %a\n"
        (Lib.pp_print_list (fun ppf (expr, b) -> 
          Format.fprintf ppf "<%a, %b>" 
            A.pp_print_expr expr b
        ) ", ") res;*)
      res
    | A.Map (_, _, kt, vt) -> 
      let idx_str = mk_fresh_dummy_index () in
      let idx = A.Ident (dpos, idx_str) in
      let ctx = Ctx.add_ty ctx idx_str kt in
      let rexpr1 = mk ctx (succ n) kt idx in
      let rexpr2 = mk ctx (succ n) vt (A.IndexAccess (dpos, expr, idx, Map)) in
      let key_in_map = A.BinaryOp (dpos, A.In Map, idx, expr) in
      let enum_exprs = List.map fst (mk_enum_expr adt_map ctx node_id kt idx) in
      let assumption = List.fold_left (fun acc e ->
          A.BinaryOp (dpos, A.And, acc, e)
        ) key_in_map enum_exprs
      in
      let base_kt = Chk.expand_type_syn_reftype_history ctx kt |> Result.get_ok in 
      let var = dpos, idx_str, base_kt in
      let body = fun e a -> A.BinaryOp (dpos, A.Impl, a, e) in
      let res = 
      List.map (fun (e, _) -> 
        A.Quantifier (dpos, A.Forall, [var], body e assumption), true
      ) rexpr1 
      @ 
      List.map (fun (e, _) -> 
        A.Quantifier (dpos, A.Forall, [var], body e assumption), true
      ) rexpr2 in 
      (*Format.fprintf Format.std_formatter "Generated constraints: %a\n"
        (Lib.pp_print_list (fun ppf (expr, b) -> 
          Format.fprintf ppf "<%a, %b>" 
            A.pp_print_expr expr b
        ) ", ") res;*)
      res
    | _ -> []
  in
  mk ctx 0 expr_type expr

  (* `mk_ref_type_expr` translates a full nested type to refinement type expressions (i.e., 
      contract assumption and guarantee expressions),
      erasing bound variables, and does the proper handling to make sure the transformation is type correct. 
      For example, x: [subtype { y: int | P1(y) }, subtype { y: int | P2(y) }] returns two expressions, 
      P1(x[0]) and P2(x[1]). *)
and mk_ref_type_expr
 = fun adt_map ctx node_id expr expr_type ->
  let ty = Ctx.expand_type_syn ctx expr_type in
  match ty with 
  | A.RefinementType (_, (_, id2, ty2), ref_expr) ->
    (* For refinement type variable of the form x = { y: int | ... }, write the constraint
       in terms of x instead of y. The base type may itself carry constraints
       (e.g. a subrange or another refinement type), so recurse into it too *)
    let ref_expr = AH.substitute_naive id2 expr ref_expr in
    ref_expr :: mk_ref_type_expr adt_map ctx node_id expr ty2
  | TupleType (pos, tys)
  | GroupType (pos, tys) -> List.mapi (fun i ty ->
      let i = i |> string_of_int |> HString.mk_hstring in
      mk_ref_type_expr adt_map ctx node_id (A.IndexAccess (pos, expr, A.Const (pos, A.Num i), A.Tuple)) ty
    ) tys |> List.flatten
  | RecordType (p, rname, tis) ->
    (* If record type came from desugared ADT, the constraint only applies
       if the constructor is selected *)
    (match LDAT.HStringMap.find_opt rname adt_map with
    | Some adt_info ->
      let tag_expr = A.FieldProject (p, expr, adt_info.LDAT.disc_field, A.RecordField) in
      List.concat_map (fun (_, fname, ftype) ->
        let fexpr = A.FieldProject (p, expr, fname, A.RecordField) in
        let constraints = mk_ref_type_expr adt_map ctx node_id fexpr ftype in
        if HString.equal fname adt_info.LDAT.disc_field || constraints = [] then constraints
        else
          match LDAT.ctor_of_payload_field adt_info fname with
          | None -> constraints
          | Some ctor ->
            let guard = A.CompOp (p, A.Eq, tag_expr, A.Ident (p, ctor)) in
            List.map (fun c -> A.BinaryOp (p, A.Impl, guard, c)) constraints
      ) tis
    | None ->
      List.map (fun (_, id2, ty) ->
        let expr = A.FieldProject (p, expr, id2, A.RecordField) in
        mk_ref_type_expr adt_map ctx node_id expr ty
      ) tis |> List.flatten)
  | ArrayType (_, (ty, len)) -> 
    let pos = AH.pos_of_expr expr in
    let dummy_index = mk_fresh_dummy_index () in
    let exprs = mk_ref_type_expr adt_map ctx node_id (A.IndexAccess(pos, expr, Ident(pos, dummy_index), Array)) ty in
    List.map (fun expr ->
      let bound1 = 
        A.CompOp(pos, Lte, A.Const(pos, Num (HString.mk_hstring "0")), A.Ident(pos, dummy_index)) 
      in 
      let bound2 = A.CompOp(pos, Lt, A.Ident(pos, dummy_index), len) in
      let expr = A.BinaryOp(pos, Impl, A.BinaryOp(pos, And, bound1, bound2), expr) in
      A.Quantifier(pos, Forall, [pos, dummy_index, A.Int pos], expr)
    ) exprs
  | Set (_, _, ty) -> 
    let pos = AH.pos_of_expr expr in
    let dummy_index = mk_fresh_dummy_index () in
    let idx = A.Ident (pos, dummy_index) in
    let ctx = Ctx.add_ty ctx dummy_index ty in 
    let base_kt = Chk.expand_type_syn_reftype_history ctx ty |> Result.get_ok in 
    let exprs1 = mk_ref_type_expr adt_map ctx node_id idx ty in
    let key_in_map = A.BinaryOp (dpos, A.In Set, idx, expr) in
    let enum_exprs = List.map fst (mk_enum_expr adt_map ctx node_id ty idx) in
    let assumption1 = List.fold_left (fun acc e ->
        A.BinaryOp (dpos, A.And, acc, e)
      ) key_in_map enum_exprs
    in
    let var = dpos, dummy_index, base_kt in
    let body = fun e a -> A.BinaryOp (dpos, A.Impl, a, e) in
    List.map (fun e -> 
      A.Quantifier (dpos, A.Forall, [var], body e assumption1)
    ) exprs1
  | Map (_, _, kt, vt) -> 
    let pos = AH.pos_of_expr expr in
    let dummy_index = mk_fresh_dummy_index () in
    let idx = A.Ident (pos, dummy_index) in
    let ctx = Ctx.add_ty ctx dummy_index kt in 
    let base_kt = Chk.expand_type_syn_reftype_history ctx kt |> Result.get_ok in 
    let exprs1 = mk_ref_type_expr adt_map ctx node_id idx kt in
    let key_in_map = A.BinaryOp (dpos, A.In Map, idx, expr) in
    let enum_exprs = List.map fst (mk_enum_expr adt_map ctx node_id kt idx) in
    let assumption = List.fold_left (fun acc e ->
        A.BinaryOp (dpos, A.And, acc, e)
      ) key_in_map enum_exprs
    in
    let var = dpos, dummy_index, base_kt in
    let body = fun e a -> A.BinaryOp (dpos, A.Impl, a, e) in
    let exprs1 =
      List.map (fun e -> 
        A.Quantifier (dpos, A.Forall, [var], body e assumption)
      ) exprs1
    in
    let exprs2 = mk_ref_type_expr adt_map ctx node_id (A.IndexAccess(pos, expr, Ident(pos, dummy_index), Map)) vt in
    let exprs2 =
      List.map (fun e -> 
        A.Quantifier (dpos, A.Forall, [var], body e assumption)
      ) exprs2
    in
    exprs1 @ exprs2

  | _ -> []

let mk_enum_reftype_constraints node_id info vars =
  let enum_reftype_vars =
    vars |> List.filter (fun (_, _, ty) ->
      let ty' = Ctx.expand_type_syn info.context ty in
      Ctx.type_contains_enum_reftype info.context ty'
    )
  in
  let constraints =
    List.fold_left
      (fun acc (_, id, ty) ->
        let expr = A.Ident(dpos, id) in
        let range_exprs =
          List.map fst (mk_enum_expr info.adt_map info.context node_id ty expr) @
          (mk_ref_type_expr info.adt_map info.context node_id expr ty)
        in
        range_exprs :: acc
      )
      []
      enum_reftype_vars
    |> List.flatten
  in
  match constraints with
  | [] -> None
  | c :: cs ->
    let conj =
      List.fold_left
        (fun acc c' -> A.BinaryOp (dpos, A.And, c', acc)) c cs
    in
    Some conj

(* The operands of the conjunctions [e] is made of *)
let rec conjuncts = function
  | A.BinaryOp (_, A.And, e1, e2) -> conjuncts e1 @ conjuncts e2
  | e -> [e]

(* [c] conjoined to [conj], but for the conjuncts of [c] that already are
   conjuncts of [conj] *)
let conjoin_new c conj =
  let present = conjuncts conj in
  List.fold_left
    (fun acc c' ->
      if List.exists (expr_equal c') present then acc
      else A.BinaryOp (dpos, A.And, c', acc))
    conj (conjuncts c)

(* Whether a variable of type [ty] has a value that satisfies the constraints
   of [ty] (see [mk_enum_reftype_constraints]) whatever the values of the
   constants: [ty] is an enum type, or a subrange whose bounds are literals
   (see the parser) *)
let has_constant_free_value info ty =
  let literal = function
    | A.Const (_, A.Num n) -> Some (Numeral.of_string (HString.string_of_hstring n))
    | A.UnaryOp (_, A.Uminus, A.Const (_, A.Num n)) ->
      Some (Numeral.neg (Numeral.of_string (HString.string_of_hstring n)))
    | _ -> None
  in
  match Ctx.expand_type_syn info.context ty with
  | A.EnumType _ -> true
  | A.RefinementType (_, (_, v, A.Int _), pred) -> (
    let is_v = function A.Ident (_, id) -> HString.equal id v | _ -> false in
    match pred with
    | A.BinaryOp (_, A.And, A.CompOp (_, A.Lte, l, x), A.CompOp (_, A.Lte, y, u))
      when is_v x && is_v y -> (
      match literal l, literal u with
      | Some l, Some u -> Numeral.leq l u
      | _ -> false)
    | A.CompOp (_, A.Lte, b, x) when is_v x -> Option.is_some (literal b)
    | A.CompOp (_, A.Lte, x, b) when is_v x -> Option.is_some (literal b)
    | _ -> false)
  | _ -> false

let mk_fresh_oracle expr_type expr =
  i := !i + 1;
  let prefix = HString.mk_hstring (string_of_int !i) in
  let name = HString.concat2 prefix (HString.mk_hstring "_oracle") in
  let nexpr = A.Ident (Lib.dummy_pos, name) in
  let gids = { (empty ()) with
    oracles = [name, expr_type, expr]; }
  in
  add_generated_type name (Lazy.from_val expr_type);
  nexpr, name, gids

(* The key a local is cached under: the sizes the index variables of the
   expression range over, so that one expression under two bounds is not shared *)
let local_cache_key ind_vars expr =
  List.map
    (fun id -> let (_, size, _, _) = StringMap.find id ind_vars in size)
    (get_inductive_vars ind_vars expr),
  expr

let mk_fresh_local ?indices ?(cache = local_cache) force info pos ind_vars expr_type expr =
  let key = local_cache_key ind_vars expr in
  match (LocalCache.find_opt cache key, force) with
  | Some nexpr, false -> nexpr, empty ()
  | _ ->
  i := !i + 1;
  let prefix = HString.mk_hstring (string_of_int !i) in
  let name = HString.concat2 prefix (HString.mk_hstring "_glocal") in
  let nexpr = A.Ident (pos, name) in
  let (eq_lhs, nexpr) =
    generalize_to_array_expr ?indices name ind_vars expr nexpr
  in
  let gids = { (empty ()) with
    locals = StringMap.singleton name expr_type;
    equations = [(info.quantified_variables, info.contract_scope, eq_lhs, expr, None)]; }
  in
  LocalCache.add cache key nexpr;
  add_generated_type name (Lazy.from_val expr_type);
  nexpr, gids

(* A 'pre' an enclosing '->' guards is left bare by the normalization, which
   only holds while the expression stays under that '->'. A pass that moves it
   into a node-level equation makes it read the instant before the first one,
   so the relocated expression supplies its own initial instant with an oracle,
   as a node-call argument always has (see #1562) *)
(* A 'pre' an enclosing '->' guards is left bare by the normalization, which
   only holds while the expression stays under that '->'. A pass that moves it
   into a node-level equation makes it read the instant before the first one,
   so the relocated expression supplies its own initial instant with an oracle,
   as a node-call argument always has (see #1562) *)
let guard_relocated_expr expr_type expr =
  if AH.has_unguarded_pre_no_warn expr then
    let oracle, _, gids = mk_fresh_oracle expr_type expr in
    A.Arrow (AH.pos_of_expr expr, oracle, expr), gids
  else expr, empty ()

(* Abstract a relocated expression into a local that every occurrence of the
   expression shares. [mk_fresh_local] keys its cache on the definition, which
   an oracle makes unique, so the lookup and the alias are on the expression
   itself. The lookup comes first: an oracle minted on a cache hit would be
   read by nothing. [oracle_type] defaults to the type of the local, and is
   given separately where the local generalizes to an array equation, whose
   definition, and so whose oracle, stands at the element level *)
let abstract_relocated ?oracle_type info pos local_type nexpr =
  let key = local_cache_key info.inductive_variables nexpr in
  match LocalCache.find_opt local_cache key with
  | Some local -> local, empty ()
  | None ->
    let oracle_type = Option.value oracle_type ~default:local_type in
    let def, gids1 = guard_relocated_expr oracle_type nexpr in
    let local, gids2 =
      mk_fresh_local false info pos info.inductive_variables local_type def
    in
    LocalCache.replace local_cache key local;
    local, union gids1 gids2

let mk_fresh_constant pos name expr_type =
  i := !i + 1;
  let prefix = HString.mk_hstring (string_of_int !i) in
  let name = HString.concat2 prefix (HString.mk_hstring name) in
  let nexpr = A.Ident (pos, name) in
  let gids = { (empty ()) with
    free_constants = [(name, expr_type)] }
  in
  nexpr, name, gids

let add_step_counter info =
  let dpos = Lib.dummy_pos in
  let eq_lhs = A.StructDef (dpos, [SingleIdent (dpos, ctr_id)]) in
  let expr =
    A.Arrow (dpos,
      Const (dpos, Num (HString.mk_hstring "0")),
      BinaryOp (dpos, Plus,
        Pre (dpos, Ident (dpos, ctr_id)),
        Const (dpos, Num (HString.mk_hstring "1"))
      )
    )
  in
  { (empty ()) with
    locals = StringMap.singleton ctr_id (A.Int dpos);
    equations = [(info.quantified_variables, info.contract_scope, eq_lhs, expr, None)]; }
(** Add local step 'counter' and an equation setting counter = 0 -> pre counter + 1 *)


(* If [expr] is already an id then we don't create a fresh local *)
let should_not_abstract info force = function
  | A.Ident (_, id) ->
    not (Ctx.is_enum_variant info.context id) && not force
  | _ -> false

(* Whether [expr], as written, is a ghost constant. One with a definition is
   compiled to its value, not to a state variable, so it must be abstracted
   when it is passed for a constant input of a node or a contract *)
let is_ghost_const info = function
  | A.Ident (_, id) -> (
    match Ctx.lookup_const info.context id with
    | Some (_, _, Ghost) -> true
    | _ -> false
  )
  | _ -> false

let get_history_type ctx id =
  let base_ty = Ctx.lookup_ty ctx id |> get in
  let size =
    let one = A.Const (dpos, A.Num (HString.mk_hstring "1")) in
      A.BinaryOp (dpos, A.Plus, A.Ident(dpos, ctr_id), one)
    in
  A.ArrayType (dpos, (base_ty, size))


let rename_id info id =
  match StringMap.find_opt id info.interpretation with
  | Some new_id -> new_id
  | None -> id

let rename_id_expr info = function
  | A.Ident (pos, id) -> A.Ident (pos, rename_id info id)
  | _ -> assert false

(* The history variable of [id] is named after [id] as renamed in the current
   scope, e.g. the argument an input of an imported contract is bound to. A
   name thus always denotes the history of the same variable, whichever
   scope it is introduced in *)
let history_var_name info id =
  HString.mk_hstring
    (Format.asprintf "_history_%a" HString.pp_print_hstring (rename_id info id))

(* The type of the history variable of [id]: an array of the type of [id] as
   renamed, if it is in the context, so that it is the same in every scope *)
let history_var_type info id =
  let id' = rename_id info id in
  match Ctx.lookup_ty info.context id' with
  | Some _ -> get_history_type info.context id'
  | None -> get_history_type info.context id

(* Records the type of the history variable [h_id] of [id] and the equation
   defining it, to be declared by [declare_history_vars] *)
let record_history_def info id h_id =
  let ty = history_var_type info id in
  let equation =
    let index = generated_index_id in
    let eq_lhs = A.StructDef (dpos, [A.ArrayDef (dpos, h_id, [index])]) in
    let eq_rhs =
      let cond =
        A.CompOp (dpos, A.Eq, A.Ident(dpos, index), A.Ident(dpos, ctr_id))
      in
      let id = rename_id info id in
      let prev_hist =
        A.Arrow (dpos,
          A.Ident(dpos, id),
          A.IndexAccess (dpos, A.Pre (dpos, A.Ident (dpos, h_id)), A.Ident (dpos, index), Array)
        )
      in
      A.TernaryOp (dpos, A.Ite, cond, A.Ident(dpos, id), prev_hist)
    in
    (info.quantified_variables, info.contract_scope, eq_lhs, eq_rhs, None)
  in
  { (empty ()) with history_defs = StringMap.singleton h_id (ty, equation) }

(* Declares the history variables recorded in [gids], once each, however
   many properties quantify over the history of the same variable *)
let declare_history_vars gids =
  let locals, equations =
    StringMap.fold
      (fun h_id (ty, equation) (locals, equations) ->
        StringMap.add h_id ty locals, equation :: equations)
      gids.history_defs
      (gids.locals, gids.equations)
  in
  { gids with locals; equations; history_defs = StringMap.empty }

(* The typing context of [info] with the generated locals of [node_id] *)
let ctx_with_generated_locals info map node_id =
  match node_id with
  | Some node_id -> (
    match NI.Map.find_opt node_id map with
    | Some { locals } ->
      StringMap.fold
        (fun id ty acc -> Ctx.add_ty acc id ty)
        locals info.context
    | None -> info.context
  )
  | None -> info.context

let get_expr_ty info map node_id expr =
  let ty =
    let ctx = ctx_with_generated_locals info map node_id in
    Chk.infer_type_expr ctx node_id expr |> unwrap |> (fun (ty, _, _) -> ty) in
  Chk.expand_type_syn_reftype_history info.context ty |> unwrap

(* Record the type of [nexpr], the identifier a call [call] is abstracted to,
   which stands for the output of the call projected by
   [info.local_group_projection], if any *)
let add_call_output_type info map node_id call nexpr =
  match nexpr with
  | A.Ident (_, id) ->
    add_generated_type id (lazy (
      match get_expr_ty info map node_id call with
      | A.GroupType (_, tys) when info.local_group_projection >= 0 ->
        List.nth tys info.local_group_projection
      | ty -> ty))
  | _ -> ()

(* The size of the outermost dimension of [expr], if it is an array *)
let array_size_of info map node_id expr =
  match get_expr_ty info map node_id expr with
  | A.ArrayType (_, (_, size)) -> Some size
  | _ -> None

(* Whether [v] is bound by an enclosing quantifier or array equation *)
let bound_by_binder info v =
  StringMap.mem v info.inductive_variables
  || List.exists (fun (_, q, _) -> HString.equal q v) info.quantified_variables

(* [info.context] with [id] bound to a variable of type [ty]: a constant it
   shadows is no longer one *)
let add_binder_to_context ctx id ty =
  Ctx.union (Ctx.remove_const ctx id) (Ctx.singleton_ty id ty)

(* The value of the constant integer expression [e], if it is one. A variable
   that shadows a constant is not one in [info.context] (see
   [add_binder_to_context]) *)
let eval_const_int info e =
  AIC.eval_int_expr info.context e |> Result.to_option

(* Whether the index [idx] is within the bounds of an array of size [size]
   whatever the state, [idx_val] being the value of [idx] if it is constant:
   [idx] is a constant in range, or an index variable of an enclosing array
   equation that ranges over a dimension of the same size *)
let index_statically_in_bounds info idx_val idx size =
  let eval = eval_const_int info in
  let size_val = eval size in
  match idx_val, size_val with
  | Some i, Some n -> Numeral.(leq zero i && lt i n)
  | _ ->
    match idx with
    | A.Ident (_, v) -> (
      match StringMap.find_opt v info.inductive_variables with
      | Some (_, vsize, _, _) ->
        expr_equal vsize size
        || (match eval vsize, size_val with
            | Some m, Some n -> Numeral.leq m n
            | _ -> false)
      | None -> false
    )
    | _ -> false

let normalize_list f list =
  let over_list (nitems, gids, warnings1) item =
    let (normal_item, ids, warnings2) = f item in
    normal_item :: nitems, union ids gids, warnings1 @ warnings2
  in let list, gids, warnings = List.fold_left over_list ([], empty (), []) list in
  List.rev list, gids, warnings

(** [desugar_history_in_expr info c e] desugars type constructors of
    the form history(x) occurring in [e] using [c] for the name of
    the counter variable and [history_var_name] for the names of
    the history variables. It returns the set of variables passed as
    argument to the type constructors history and an expression that is
    the result of desugaring the type constructors ocurring in [e] *)
let desugar_history_in_expr info ctr_id expr =
  let ctx = info.context in
  let mk_range pos idx_id =
    A.BinaryOp (pos, And,
      CompOp (pos, Lte,
        Const (pos, Num (HString.mk_hstring "0")),
        Ident(pos, idx_id)
      ),
      CompOp (pos, Lte, Ident(pos, idx_id), Ident(pos, ctr_id))
    )
  in
  let rec r map expr =
  match expr with
  | A.Restart _ -> assert false (* desugared in lustreGenNodes *)
  | A.ArrayComprehension _ -> assert false (* desugared in lustreDesugarArrayComprehensions *)
  | A.Quantifier (pos, kind, idents, e) -> (
    let vars, map, idents, constrs =
      List.fold_left
        (fun (vars, map, idents, constrs) (pos, bv, ty) ->
          match ty with
          | A.History (_, i) -> (
            let hist_varid = history_var_name info i in
            match kind with
            | Exists -> (
              let rng = mk_range pos bv in
              let bound_ty = A.RefinementType (pos, (pos, bv, A.Int pos), rng) in
              StringSet.add i vars,
              StringMap.add bv hist_varid map,
              (pos, bv, bound_ty) :: idents,
              constrs
            )
            | Forall -> (
              (* A name no source can have, which displays as "_idx_<bv>" *)
              let idx_varid =
                AH.fresh_bound_ident
                  (HString.concat2 (HString.mk_hstring "_idx_") (A.original_name bv))
              in
              let c =
                let rng = mk_range pos idx_varid in
                let bound_ty =
                  A.RefinementType (pos, (pos, idx_varid, A.Int pos), rng)
                in
                let eq =
                  let lhs = A.Ident(pos, bv) in
                  let rhs =
                    A.IndexAccess(pos,
                      Ident(pos, hist_varid), Ident(pos, idx_varid), Array)
                  in
                  A.CompOp(pos, A.Eq, lhs, rhs)
                in
                A.Quantifier (pos, A.Exists, [(pos, idx_varid, bound_ty)], eq)
              in
              let base_ty = Ctx.lookup_ty ctx i |> get in
              StringSet.add i vars, map,
              (pos, bv, base_ty) :: idents,
              c :: constrs
            )
          )
          | _ -> vars, map, (pos, bv, ty) :: idents, constrs
        )
        (StringSet.empty, map, [], [])
        idents
    in
    let vars', e' = r map e in
    let e' =
      match constrs with
      | [] -> e'
      | [c] -> (
        match kind with
        | Exists -> A.BinaryOp(pos, And, c, e')
        | Forall -> A.BinaryOp(pos, Impl, c, e')
      )
      | _ -> (
        let conj =
          List.fold_left
            (fun acc c -> A.BinaryOp(pos, And, c, acc))
            (List.hd constrs)
            (List.tl constrs)
        in
        match kind with
        | Exists -> BinaryOp(pos, And, conj, e')
        | Forall -> BinaryOp(pos, Impl, conj, e')
      )
    in
    StringSet.union vars vars',
    Quantifier (pos, kind, List.rev idents, e')
  )
  | Ident (pos, id) -> (
    match StringMap.find_opt id map with
    | None -> StringSet.empty, expr
    | Some hist_varid ->
      StringSet.empty, IndexAccess(pos, Ident(pos, hist_varid), expr, Array)
  )
  | Last _ -> StringSet.empty, expr
  | ModeRef _ -> StringSet.empty, expr
  | FieldProject (pos, e, idx, pk) ->
    let vars, e' = r map e in
    vars, FieldProject (pos, e', idx, pk)
  | Const _ -> StringSet.empty, expr
  | UnaryOp (pos, op, e) ->
    let vars, e' = r map e in
    vars, UnaryOp (pos, op, e')
  | Extract (pos, e, ub, lb) -> 
    let vars, e' = r map e in 
    vars, Extract (pos, e', ub, lb)
  | BinaryOp (pos, op, e1, e2) ->
    let vars1, e1' = r map e1 in
    let vars2, e2' = r map e2 in
    StringSet.union vars1 vars2,
    BinaryOp (pos, op, e1', e2')
  | TernaryOp (pos, op, e1, e2, e3) ->
    let vars1, e1' = r map e1 in
    let vars2, e2' = r map e2 in
    let vars3, e3' = r map e3 in
    StringSet.(vars1 |> union vars2 |> union vars3),
    TernaryOp (pos, op, e1', e2', e3')
  | ConvOp (pos, op, e) ->
    let vars, e' = r map e in
    vars, ConvOp (pos, op, e')
  | CompOp (pos, op, e1, e2) ->
    let vars1, e1' = r map e1 in
    let vars2, e2' = r map e2 in
    StringSet.union vars1 vars2,
    CompOp (pos, op, e1', e2')
  | AnyOp _ -> assert false (* desugared in lustreDesugarAnyChooseOps *)
  | ChooseOp _ -> assert false (* desugared in lustreDesugarAnyChooseOps *)
  | RecordExpr (pos, ident, ps, expr_list) ->
    let vars, expr_list' = desugar_idx_expr_list map expr_list in
    vars, RecordExpr (pos, ident, ps, expr_list')
  | GroupExpr (pos, kind, expr_list) ->
    let vars, expr_list' = desugar_expr_list map expr_list in
    vars, GroupExpr (pos, kind, expr_list')
  | StructUpdate (pos, e1, idx_list, Some e2) ->
    let vars1, e1' = r map e1 in
    let vars2, e2' = r map e2 in
    StringSet.union vars1 vars2,
    StructUpdate (pos, e1', idx_list, Some e2')
  | StructUpdate (pos, e, idx_list, None) ->
    let vars, e' = r map e in
    vars,
    StructUpdate (pos, e', idx_list, None)
  | ArrayConstr (pos, e1, e2) ->
    let vars1, e1' = r map e1 in
    let vars2, e2' = r map e2 in
    StringSet.union vars1 vars2,
    ArrayConstr (pos, e1', e2')
  | IndexAccess (pos, e1, e2, kind) ->
    let vars1, e1' = r map e1 in
    let vars2, e2' = r map e2 in
    StringSet.union vars1 vars2,
    IndexAccess (pos, e1', e2', kind)
  | Pre (pos, e) ->
    let vars, e' = r map e in
    vars, Pre (pos, e')
  | Arrow (pos, e1, e2) ->
    let vars1, e1' = r map e1 in
    let vars2, e2' = r map e2 in
    StringSet.union vars1 vars2,
    Arrow (pos, e1', e2')
  | Fby (pos, e1, e2) ->
    let vars1, e1' = r map e1 in
    let vars2, e2' = r map e2 in
    StringSet.union vars1 vars2,
    Fby (pos, e1', e2')
  | TypeAscription (pos, e, ty) ->
    let vars, e = r map e in
    vars, TypeAscription (pos, e, ty)
  | Call(pos, ty_args, id, expr_list) ->
    let vars, expr_list' = desugar_expr_list map expr_list in
    vars, Call(pos, ty_args, id, expr_list')
  | EmptyMap _ 
  | EmptySet _ -> StringSet.empty, expr
  | RestartEvery (pos, ident, expr_list, e) ->
    let vars1, e' = r map e in
    let vars2, expr_list' = desugar_expr_list map expr_list in
    StringSet.union vars1 vars2,
    RestartEvery (pos, ident, expr_list', e')
  | Match (pos, scrut, arms, scrut_ty_opt) ->
    let vars0, scrut' = r map scrut in
    let vars_list, arms' = List.split (List.map (fun (pat, body) ->
      let vars, body' = r map body in
      vars, (pat, body')
    ) arms) in
    let all_vars = List.fold_left StringSet.union vars0 vars_list in
    all_vars, Match (pos, scrut', arms', scrut_ty_opt)
  | ADTTerm (pos, ty_args, ctor, args) ->
    let vars, args' = desugar_expr_list map args in
    vars, ADTTerm (pos, ty_args, ctor, args')
  | AbstractSymConst _ -> StringSet.empty, expr
  | ADTTester (pos, e, c) ->
    let vars, e' = r map e in
    vars, ADTTester (pos, e', c)

  and desugar_expr_list map expr_list =
    let vars, expr_list' =
        expr_list
        |> List.map (fun e -> r map e)
        |> List.split
    in
    List.fold_left
      (fun acc vars -> StringSet.union acc vars)
      StringSet.empty
      vars,
    expr_list'
  and desugar_idx_expr_list map record_list =
    let vars, idx_exp_list' =
      record_list
      |> List.map
        (fun (i, e) -> let vars, e' = r map e in vars, (i, e'))
      |> List.split
    in
    List.fold_left
      (fun acc vars -> StringSet.union acc vars)
      StringSet.empty
      vars,
    idx_exp_list'
  in
  r StringMap.empty expr


let get_inlinable_func_decls inlinable_funcs decls =
  List.fold_left
    (fun acc decl ->
     match decl with
     | A.NodeDecl (_, nd) (* Type ascription nodes are inlinable *)
     | A.FuncDecl (_, nd, _) ->
       let (id, _, _, _, _, _, _, _, _) = nd in
       if NI.Set.mem id inlinable_funcs then
         NI.Map.add id nd acc
       else
         acc
     | _ -> acc
    )
    NI.Map.empty
    decls

let rec normalize adt_map ctx inlinable_funcs uf_callable_funcs (decls:LustreAst.t) gids =
  let info = { context = ctx;
    inductive_variables = StringMap.empty;
    quantified_variables = [];
    node_is_input_const = compute_node_input_constant_mask decls;
    functions = collect_function_ids decls;
    contract_calls_info = collect_contract_node_decls decls;
    contract_ref = HString.mk_hstring "";
    contract_scope = [];
    interpretation = StringMap.empty;
    local_group_projection = -1;
    inlinable_funcs = get_inlinable_func_decls inlinable_funcs decls;
    uf_callable_funcs;
    call_context = [];
    value_context = [];
    pre_depth = 0;
    emit_obligations = true;
    inlined_expr_ctx = false;
    in_measure = false;
    adt_map; }
  in
  let over_declarations (nitems, accum, warnings_accum) item =
    clear_cache ();
    let (normal_item, accum, warnings) =
      normalize_declaration info accum item in
    (match normal_item with 
      | Some ni -> ni :: nitems
      | None -> nitems),
    accum,
    warnings @ warnings_accum
  in
  match List.fold_left over_declarations ([], gids, []) decls with
  | exception Quantified_call_not_callable (pos, q, id) ->
    Error
      (`LustreSyntaxChecksError
         (pos,
          LustreSyntaxChecks.QuantifiedVariableInNodeArgument
            (q, NI.get_user_name id)))
  | exception Call_in_measure_not_supported (pos, id) ->
    (* A 'choose' or 'any' operator is a call to a node generated for it (see
       LustreGenNodes), whose name the user did not write *)
    let kind =
      match NI.get_node_type id with
      | NI.Choose -> LustreSyntaxChecks.OperatorInDecreasesMeasure "choose"
      | NI.Any -> LustreSyntaxChecks.OperatorInDecreasesMeasure "any"
      | _ -> LustreSyntaxChecks.CallInDecreasesMeasure (NI.get_user_name id)
    in
    Error (`LustreSyntaxChecksError (pos, kind))
  | exception Array_index_range_too_large (pos, i, size) ->
    Error
      (`LustreSyntaxChecksError
         (pos, LustreSyntaxChecks.ArrayIndexRangeTooLargeInNodeArgument (i, size)))
  | exception Measure_not_supported pos ->
    Error
      (`LustreSyntaxChecksError
         (pos, LustreSyntaxChecks.UnsupportedDecreasesMeasure))
  | ast, map, warnings ->
  let ast = List.rev ast in
  
  Debug.parse ("===============================================\n"
    ^^ "Generated Identifiers:\n%a\n\n"
    ^^ "Normalized lustre AST:\n%a\n"
    ^^ "===============================================\n")
    (pp_print_list
      (pp_print_pair
        NI.pp_print_node_id_user_name
        pp_print_generated_identifiers
        ":")
      "\n")
      (NI.Map.bindings map)
    A.pp_print_program ast;

  Res.ok (ast, map, warnings)

  and add_ref_type_constraints info map kind node_id vars =
  vars
  |> List.filter (fun (_, _, ty) -> 
    Ctx.type_contains_ref info.context ty)
  |> List.fold_left (fun (acc_gids, acc_w) (p, id, ty) ->
    let ty = AIC.inline_constants_of_lustre_type info.context ty in
    let gids, warnings = mk_fresh_refinement_type_constraint kind info map p node_id (A.Ident (p, id)) ty in
    union acc_gids gids, acc_w @ warnings)
    (empty (), [])

  and mk_fresh_refinement_type_constraint source info map pos node_id expr expr_type =
    let ref_type_exprs = mk_ref_type_expr info.adt_map info.context node_id expr expr_type in
    let gids, warnings = List.map (fun ref_type_expr ->
      i := !i + 1;
      let output_expr = AH.rename_contract_vars ref_type_expr in
      let prefix = HString.mk_hstring (string_of_int !i) in
      let name = HString.concat2 prefix (HString.mk_hstring "_reftype") in
      let nexpr = A.Ident (pos, name) in
      let (eq_lhs, _) = generalize_to_array_expr name StringMap.empty ref_type_expr nexpr in
      let info, h_gids, ref_type_hexpr = desugar_history info ref_type_expr in
      let ref_type_nexpr, gids1, warnings = normalize_expr info node_id map ref_type_hexpr in
      let gids1 = union h_gids gids1 in
      let gids2 = { (empty ()) with
        refinement_type_constraints = [(source, pos, name, output_expr, node_id)];
        equations = [(info.quantified_variables, info.contract_scope, eq_lhs, ref_type_nexpr, None)]; }
      in
      union gids1 gids2, warnings 
    ) ref_type_exprs |> List.split
    in
    List.fold_left union (empty ()) gids, List.flatten warnings

(* In this function, we normalize generated identifiers that were created earlier in the pipeline. 
   It is a bit hacky with respect to how scoping is handled. More concretely, 
   because these equations were not generated within the normalizer,
   and because our identifiers are not inherently scoped, 
   we need to recover some scoping information (namely, whether or not the generated equations 
   are contract or node body equations).
   Future changes should be done carefully.
*)
  and normalize_gid_equations info gids_map (node_id : NI.t option) =
  match node_id with | None -> empty (), [] | Some node_id -> 
  match NI.Map.find_opt node_id gids_map with
  | None -> empty(), []
  | Some gids -> (
    let info =
      StringMap.fold
        (fun id ty acc -> add_ty_to_info acc id ty)
        gids.locals info
    in
    let ctx = info.context in
    (* Normalize all equations in gids *)
    let gids_list, warnings, eqs = List.map (fun (tis, sc, lhs, expr, source) ->
      match source with 
      (* Generated equations created during the normalization step don't need to be normalized *)
      | None ->  
         empty (), [], (tis, sc, lhs, expr, source)
      (* Generated equations created before the normalization step; we need to use the right 
         info.interpretation and info.contract_scope *)
      | Some Ghost -> 
        let nexpr, gids, warnings = normalize_expr info (Some node_id) gids_map expr in
        gids, warnings, (info.quantified_variables, info.contract_scope, lhs, nexpr, None)
      (* Equation pulled out of a when-block branch: normalize it under the
         when-block guard so that node calls are activated on that clock, as
         they would have been had the call remained inside the branch. *)
      | Some (ClockedOutput guard) ->
        let info =
          { info with context = ctx; interpretation = StringMap.empty; contract_scope = [] }
        in
        let nguard, gids0, warnings0 =
          normalize_expr info (Some node_id) gids_map guard
        in
        let info =
          { info with
            call_context = (nguard, guard, info.pre_depth) :: info.call_context }
        in
        let neq, gids, warnings =
          normalize_equation info node_id gids_map (A.Equation (Lib.dummy_pos, lhs, expr))
        in
        let nexpr =
          match neq with
          | A.Equation (_, _, nexpr) -> nexpr
          | _ -> assert false
        in
        union gids0 gids, warnings0 @ warnings,
        (info.quantified_variables, info.contract_scope, lhs, nexpr, None)
      | Some _ -> 
        let info =
          { info with context = ctx; interpretation = StringMap.empty; contract_scope = [] }
        in 
        let neq, gids, warnings =
          normalize_equation info node_id gids_map (A.Equation (Lib.dummy_pos, lhs, expr))
        in
        let nexpr =
          match neq with
          | A.Equation (_, _, nexpr) -> nexpr
          | _ -> assert false
        in
        gids, warnings, (info.quantified_variables, info.contract_scope, lhs, nexpr, None)
    ) gids.equations |> Lib.split3 in

    (* Take out old equations that were not normalized *)
    let gids = { gids with equations = [] } in
    let gids = List.fold_left (fun acc g -> union g acc) gids gids_list in

    (* Keep equations generated during normalization *)
    let eqs2 = gids.equations in
    let gids = { gids with equations = eqs @ eqs2; } in
    (gids, List.flatten warnings)
  )

and normalize_declaration info map = function
  | A.NodeDecl (span, decl) ->
    let normal_decl, map, warnings = normalize_node info map decl in
    Some (A.NodeDecl(span, normal_decl)), map, warnings
  | FuncDecl (span, decl, is_rec) ->
    let normal_decl, map, warnings = normalize_node info map decl in
    Some (A.FuncDecl (span, normal_decl, is_rec)), map, warnings
  | ContractNodeDecl (_, (id, ps, ips, ops, _)) ->
    let ctx = Chk.add_io_node_ctx info.context id ps ips ops in
    let info = { info with context = ctx } in
    let ngids, warnings = normalize_gid_equations info map (Some id) in
    let map = NI.Map.add id ngids map in
    None, map, warnings
  | ConstDecl (p, FreeConst (p2, id, ty)) ->
    let ty, _, warnings = normalize_ty ~id:(Some id) info None map ty in 
    Some (A.ConstDecl (p, FreeConst (p2, id, ty))), map, warnings 
  | ConstDecl (p, TypedConst (p2, id, expr, ty)) ->
    let ty, _, warnings1 = normalize_ty ~id:(Some id) info None map ty in 
    let expr, _, warnings2 = normalize_expr info None map expr in 
    Some (A.ConstDecl (p, TypedConst (p2, id, expr, ty))), map, warnings1 @ warnings2
  | ConstDecl (p, UntypedConst (p2, id, expr)) ->
    let expr, _, warnings = normalize_expr info None map expr in 
    Some (A.ConstDecl (p, UntypedConst (p2, id, expr))), map, warnings
  | decl -> Some decl, map, []

and normalize_node_contract info (node_id : NI.t) map is_extern cref inputs outputs (id, _, ivars, ovars, body) =
  (* Normalize types *)
  let ivars, gids1, warnings1 = List.map (fun (p, id, ty, cl, c) -> 
    let ty, gids, warnings = normalize_ty ~id:(Some id) info (Some node_id) map ty in 
    (p, id, ty, cl, c), gids, warnings
  ) ivars |> Lib.split3 in
  let ovars, gids2, warnings2 = List.map (fun (p, id, ty, cl) -> 
    let ty, gids, warnings = normalize_ty ~id:(Some id) info (Some node_id) map ty in 
    (p, id, ty, cl), gids, warnings
  ) ovars |> Lib.split3 in
  let contract_ref = cref in
  let ivars_names = List.map (fun (_, id, _, _, _) -> id) ivars in
  let ovars_names = List.map (fun (_, id, _, _) -> id) ovars in
  let input_interp = List.fold_left (fun acc (i, e) ->
      StringMap.merge union_keys acc (StringMap.singleton i e))
    StringMap.empty
    (List.combine ivars_names (List.map fst inputs))
  in
  let output_interp = List.fold_left (fun acc (i, e) ->
      StringMap.merge union_keys acc (StringMap.singleton i e))
    StringMap.empty
    (List.combine ovars_names (List.map fst outputs))
  in
  let interp = StringMap.merge union_keys input_interp output_interp in
  let type_exports = Ctx.lookup_contract_exports info.context id |> get in
  let add_exports_to info =
    List.fold_left (fun info (id, ty) -> add_ty_to_info info id ty)
      info (Ctx.IMap.bindings type_exports) in
  (* The constant inputs of the contract must be constants in the context,
     since they may be passed as arguments for constant parameters, e.g.,
     of the node generated for a type ascription mentioning them *)
  let add_ivars_to info =
    List.fold_left (fun info (p, id, ty, _, is_const) ->
        let info = add_ty_to_info info id ty in
        let ctx =
          if is_const then Ctx.add_const info.context id (A.Ident (p, id)) ty Local
          else Ctx.shadow_const info.context id
        in
        { info with context = ctx })
      info ivars in
  let add_ovars_to info =
    List.fold_left (fun info (_, id, ty, _) -> add_ty_to_info info id ty)
      info ovars in
  let info = add_ovars_to (add_ivars_to (add_exports_to info)) in
  let info = { info with
    interpretation = interp;
    contract_ref; }
  in
  (* As an optimization we omit input and output variables for which
     we know a stronger constraint is already accounted.
     Future improvement: filter out variables based on subtyping relation
     on their types instead of equality.
  *)
  let gids3, warnings3 =
    let vars = List.map (fun (p,id,ty,_,_) -> (p,id,ty)) ivars in
    add_ref_type_constraints info map Input (Some node_id) vars
  in
  let gids4, warnings4 = 
    let vars = List.map (fun (p,id,ty,_) -> (p,id,ty)) ovars in
    add_ref_type_constraints info map Output (Some node_id) vars
  in
  let nbody, gids5, _, warnings5 = normalize_contract info node_id map is_extern ivars ovars body in
  let gids = List.fold_left union (empty ()) [union_list gids1; union_list gids2; gids3; gids4; gids5;] in
  nbody, gids, 
  List.flatten (warnings1 @ warnings2) @ warnings3 @ warnings4 @ warnings5,
  StringMap.empty

and normalize_ghost_declaration source info node_id map = function
  | A.UntypedConst (pos, id, expr) ->
    let new_id = StringMap.find id info.interpretation in
    let nexpr, gids, warnings = normalize_expr ?guard:None info (Some node_id) map expr in
    A.UntypedConst (pos, new_id, nexpr), gids, warnings
  | TypedConst (pos, id, expr, ty) ->
    let gids1, warnings1 = mk_fresh_refinement_type_constraint source info map pos (Some node_id) (A.Ident (pos, id)) ty in
    let ty, gids2, warnings2 = normalize_ty ~id:(Some id) info (Some node_id) map ty in
    let new_id = StringMap.find id info.interpretation in
    let nexpr, gids3, warnings3 = normalize_expr ?guard:None info (Some node_id) map expr in
    let gids = List.fold_left union (empty ()) [gids1; gids2; gids3;] in 
    A.TypedConst (pos, new_id, nexpr, ty), gids, warnings1 @ warnings2 @ warnings3 
  | FreeConst (pos, id, ty) -> 
    let gids1, warnings1 = mk_fresh_refinement_type_constraint source info map pos (Some node_id) (A.Ident (pos, id)) ty in
    let ty, gids2, warnings2 = normalize_ty ~id:(Some id) info (Some node_id) map ty in
    FreeConst (pos, id, ty), union gids1 gids2, warnings1 @ warnings2 

and normalize_node info map
    (node_id, is_extern, opac, params, inputs, outputs, locals, items, contract) =
  (* Setup the typing context *)
  let ctx = Chk.add_io_node_ctx info.context node_id params inputs outputs in
  let ctx = Ctx.add_ty ctx ctr_id (A.Int dpos) in
  let info = { info with context = ctx } in
  (* The refinement type of a local may refer to another local, e.g. in the
     history quantifier of its predicate *)
  let locals_info = { info with context = Chk.add_local_node_ctx ctx locals } in
  let locals, gids3, warnings3 = List.map (fun decl -> 
    let info = locals_info in
    match decl with 
    | A.NodeConstDecl (p1, FreeConst (p2, id, ty)) ->
      let ty, gids, warnings = normalize_ty ~id:(Some id) info (Some node_id) map ty in 
      A.NodeConstDecl (p1, FreeConst (p2, id, ty)), gids, warnings
    | A.NodeConstDecl (p1, UntypedConst (p2, id, e)) ->
      A.NodeConstDecl (p1, UntypedConst (p2, id, e)), empty (), []
    | A.NodeConstDecl (p, TypedConst (p2, id, e, ty)) -> 
      let ty, gids, warnings = normalize_ty ~id:(Some id) info (Some node_id) map ty in
      A.NodeConstDecl (p, TypedConst (p2, id, e, ty)), gids, warnings
    | A.NodeVarDecl (p1, (p2, id, ty, cl)) -> 
      let ty, gids, warnings = normalize_ty ~id:(Some id) info (Some node_id) map ty in 
      A.NodeVarDecl (p1, (p2, id, ty, cl)), gids, warnings
  ) locals |> Lib.split3 in
  (* Record refinement type constraints on inputs, outputs *)
  let gids4, warnings4 =
    let vars = List.map (fun (p,id,ty,_,_) -> (p,id,ty)) inputs in
    add_ref_type_constraints info map Input (Some node_id) vars
  in
  let gids5, warnings5 = 
    let vars = List.map (fun (p,id,ty,_) -> (p,id,ty)) outputs in
    add_ref_type_constraints info map Output (Some node_id) vars
  in
  (* Normalize types *)
  let inputs, gids1, warnings1 = List.map (fun (p, id, ty, cl, c) -> 
    let ty, gids, warnings = normalize_ty ~id:(Some id) info (Some node_id) map ty in 
    (p, id, ty, cl, c), gids, warnings
  ) inputs |> Lib.split3 in
  let outputs, gids2, warnings2 = List.map (fun (p, id, ty, cl) -> 
    let ty, gids, warnings = normalize_ty ~id:(Some id) info (Some node_id) map ty in 
    (p, id, ty, cl), gids, warnings
  ) outputs |> Lib.split3 in
  (* We have to handle contracts before locals
    Otherwise the typing contexts collide *)
  let ncontracts, gids6, interpretation, warnings6 = match contract with
    | Some contract ->
      let ctx = Chk.tc_ctx_of_contract info.context Ghost node_id contract |> unwrap |> fun (_, ctx, _) -> ctx in
      let contract_ref = new_contract_reference () in
      let info = { info with context = ctx; contract_ref } in
      let ncontracts, gids, interpretation, warnings =
        normalize_contract info node_id map is_extern inputs outputs contract
      in
      (Some ncontracts), gids, interpretation, warnings
    | None -> None, empty (), StringMap.empty, []
  in
  let ctx = Chk.add_local_node_ctx ctx locals in
  let info = { info with context = ctx } in
  (* The refinement types of the locals are normalized, so the history
     variables they refer to must be in the context *)
  let info =
    StringMap.fold
      (fun h_id (ty, _) info -> add_ty_to_info info h_id ty)
      (union_list gids3).history_defs
      info
  in
  (* Record constraints on locals *)
  let gids7, warnings7 = locals
    |> List.filter (function
      | A.NodeVarDecl (_, (_, id, _, _))
      | A.NodeConstDecl (_, TypedConst (_, id, _, _)) ->
        let ty = Ctx.lookup_ty info.context id |> get in
        let ty = Ctx.expand_type_syn info.context ty in
        (* Locals introduced to desugar the 'last' operator are Kind 2 generated
           and keep the declared type of the variable they shadow (so that
           'last x' types exactly like 'x'). Their refinement type constraint is
           implied by the one already generated for that variable: a
           last-variable is defined by [init_x -> pre x], the frame
           initialization [init_x] is what [x] is assigned in the initial state,
           and [pre x] is [x] at the previous instant. Emitting it anyway would
           only add a redundant proof obligation reported under a generated name
           the user never wrote. *)
        not (var_is_last_local id) && Ctx.type_contains_ref ctx ty
      | A.NodeConstDecl (_, FreeConst _)
      | A.NodeConstDecl (_, UntypedConst _) -> false)
    |> List.fold_left (fun (acc_g, acc_w) l -> match l with
      | A.NodeVarDecl (p, (_, id, _, _)) 
      | A.NodeConstDecl (p, TypedConst (_, id, _, _)) ->  
        let ty = Ctx.lookup_ty info.context id |> get in 
        let ty = Ctx.expand_type_syn info.context ty in
        let ty = AIC.inline_constants_of_lustre_type info.context ty in
        let gids2, warnings2 = mk_fresh_refinement_type_constraint Local info map p (Some node_id) (A.Ident (p, id)) ty in
        union acc_g gids2, acc_w @ warnings2
      | A.NodeConstDecl (_, FreeConst _)
      | A.NodeConstDecl (_, UntypedConst _)-> assert false)
      (empty (), [])
  in
  let items =
    if Flags.check_reach () then
      items
    else (
      items |> List.filter (function
        | A.AnnotProperty (_, _, _, Reachable _) -> false
        | _ -> true
      )
    )
  in
  let exists_reachability_prop_with_bounds =
    let reachability_prop_with_bounds = function
    | A.AnnotProperty (_, _, _, Reachable (Some _)) -> true
    | _ -> false
    in
    Flags.check_reach () && List.exists reachability_prop_with_bounds items
  in
  (* Normalize equations and the contract *)
  let nitems, gids8, warnings8 = normalize_list (normalize_item info node_id map) items in
  let gids6_8 = union gids6 gids8 in
  let new_gids = union_list [union_list gids1; union_list gids2; union_list gids3; 
                             gids4; gids5; gids7; gids6_8] in
  (* A history quantifier may also occur in the refinement type of an input,
     an output or a local *)
  let gids9 =
    if exists_reachability_prop_with_bounds ||
       not (StringMap.is_empty new_gids.history_vars) then (
      add_step_counter info
    )
    else
      empty ()
  in
  let new_gids = union new_gids gids9 |> declare_history_vars in
  let old_gids, warnings9 = normalize_gid_equations { info with interpretation = interpretation; } map (Some node_id) in
  let map = NI.Map.add node_id (union old_gids new_gids) map in
  (node_id, is_extern, opac, params, inputs, outputs, locals, List.flatten nitems, ncontracts),
  map, 
  List.flatten warnings1 @ List.flatten warnings2 @ List.flatten warnings3 
  @ warnings4 @ warnings5 @ warnings6 @ warnings7 @ warnings8 @ warnings9


and desugar_history info expr =
  let history_arg_vars, expr = desugar_history_in_expr info ctr_id expr in
  StringSet.fold
    (fun id (info, gids, expr) ->
      let name = history_var_name info id in
      let history_vars = StringMap.singleton (rename_id info id) name in
      add_ty_to_info info name (history_var_type info id),
      union gids
        (union { (empty ()) with history_vars } (record_history_def info id name)),
      expr
    )
    history_arg_vars
    (info, empty (), expr)

and normalize_item info node_id map = function
  | A.RestartBlock _ -> assert false (* desugared in lustreGenNodes *)
  | A.Body equation ->
    let nequation, gids, warnings = normalize_equation info node_id map equation in
    [A.Body nequation], gids, warnings
  (* shouldn't be possible *)
  | IfBlock _
  | WhenBlock _
  | FrameBlock _
  | MatchBlock _
  | Auto _ ->
    assert false
  | AnnotMain (pos, b) -> [AnnotMain (pos, b)], empty (), []
  | AnnotProperty (pos, name, expr, k) ->
    let info, h_gids, expr = desugar_history info expr in
    let name' = Some (AH.name_of_prop pos name k) in
    let decls, gids, warnings =
      match k with
      (* expr or counter < b *) 
      | Reachable Some (From b) -> 
        let query =
          A.BinaryOp (pos, Or, A.UnaryOp (pos, A.Not, expr), 
          A.CompOp(pos, A.Lt, Ident(dpos, ctr_id), 
                              Const (dpos, Num (HString.mk_hstring (string_of_int b)))))
        in
        let nexpr, gids, warnings = abstract_expr false info (Some node_id) map query in
        let gids = record_source_expr gids nexpr query in
        let gids = record_prop_source gids name' expr in
        [A.AnnotProperty (pos, name', nexpr, k)], gids, warnings

      (* expr or counter != b *)
      | Reachable Some (At b) -> 
        let query = 
          A.BinaryOp (pos, Or, A.UnaryOp (pos, A.Not, expr), 
          A.CompOp(pos, A.Neq, Ident(dpos, ctr_id), 
                              Const (dpos, Num (HString.mk_hstring (string_of_int b)))))
        in
        let nexpr, gids, warnings = abstract_expr false info (Some node_id) map query in
        let gids = record_source_expr gids nexpr query in
        let gids = record_prop_source gids name' expr in
        [AnnotProperty (pos, name', nexpr, k)], gids, warnings

      (* expr or counter > b *)
      | Reachable Some (Within b) -> 
        let query = 
          A.BinaryOp (pos, Or, A.UnaryOp (pos, A.Not, expr), 
          A.CompOp(pos, A.Gt, Ident(dpos, ctr_id), 
                              Const (dpos, Num (HString.mk_hstring (string_of_int b)))))
        in
        let nexpr, gids, warnings = abstract_expr false info (Some node_id) map query in
        let gids = record_source_expr gids nexpr query in
        let gids = record_prop_source gids name' expr in
        [AnnotProperty (pos, name', nexpr, k)], gids, warnings
      
      (* expr or counter < b1 or counter > b2 *)
      | Reachable Some (FromWithin (b1, b2)) -> 
        let query = 
          A.BinaryOp (pos, Or, A.UnaryOp (pos, A.Not, expr), 
          A.BinaryOp (pos, Or, 
            A.CompOp(pos, A.Lt, Ident(dpos, ctr_id), 
            Const (dpos, Num (HString.mk_hstring (string_of_int b1)))),
            A.CompOp(pos, A.Gt, Ident(dpos, ctr_id), 
                                Const (dpos, Num (HString.mk_hstring (string_of_int b2)))))
          )
        in
        let nexpr, gids, warnings = abstract_expr false info (Some node_id) map query in
        let gids = record_source_expr gids nexpr query in
        let gids = record_prop_source gids name' expr in
        [AnnotProperty (pos, name', nexpr, k)], gids, warnings

      | Reachable _ -> 
        let query = A.UnaryOp (pos, A.Not, expr) in
        let nexpr, gids, warnings = abstract_expr false info (Some node_id) map query in
        let gids = record_source_expr gids nexpr query in
        let gids = record_prop_source gids name' expr in
        [AnnotProperty (pos, name', nexpr, k)], gids, warnings

      | Provided expr2 ->
        let expr1 = A.BinaryOp (pos, A.Impl, expr2, expr) in
        let nexpr1, gids1, warnings1 = abstract_expr false info (Some node_id) map expr1 in
        let inv_prop = A.AnnotProperty (pos, name', nexpr1, Invariant) in
        if Flags.check_nonvacuity () then (
          let pos' =  AH.pos_of_expr expr2 in
          let guard_query = A.UnaryOp (pos', A.Not, expr2) in
          let nexpr2, gids2, warnings2 = abstract_expr false info (Some node_id) map guard_query in
          let gids1 = record_source_expr gids1 nexpr1 expr1 in
          let gids2 = record_source_expr gids2 nexpr2 guard_query in
          let name'', gids2 = match name' with
            | Some name ->
              let name'' = HString.concat2 (HString.mk_hstring "Guard of ") name in
              Some name'', { gids2 with
                nonvacuity_props = StringSet.add name'' gids2.nonvacuity_props
              }
            | None -> None, gids2
          in
          let gids2 = record_prop_source gids2 name'' expr2 in
          [inv_prop; AnnotProperty (pos', name'', nexpr2, Reachable None)],
          union gids1 gids2, warnings1 @ warnings2
        )
        else (
          [inv_prop], gids1, warnings1
        )

      | _ ->
        let nexpr, gids, warnings = abstract_expr false info (Some node_id) map expr in
        let gids = record_source_expr gids nexpr expr in
        [AnnotProperty (pos, name', nexpr, k)], gids, warnings
    in
    decls, union h_gids gids, warnings



and rename_ghost_variables info contract =
  let sep = HString.mk_hstring "_contract_" in
  match contract with
  | [] -> [StringMap.empty], info
  | (A.GhostConst (UntypedConst (_, id, _))
  | GhostConst (TypedConst (_, id, _, _))) :: t ->
    let ty = Ctx.lookup_ty info.context id |> get in
    let ty = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in
    let new_id = HString.concat sep [info.contract_ref;id] in
    let info = add_ty_to_info info new_id ty in
    (* The ghost constant must be a constant in the context, since it may be
       passed as an argument for a constant parameter, e.g., of the node
       generated for a type ascription mentioning it *)
    let info =
      let ctx = Ctx.add_const info.context id (A.Ident (dpos, id)) ty Ghost in
      { info with context = ctx }
    in
    let tail, info = rename_ghost_variables info t in
    (StringMap.singleton id new_id) :: tail, info
  (* Recurse through each declaration one at a time *)
  | GhostVars (pos1, A.GhostVarDec(pos2, (_, id, ty)::tis), e) :: t ->
    let ty = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in
    let new_id = HString.concat sep [info.contract_ref;id] in
    let info = add_ty_to_info info new_id ty in
    let tail, info = rename_ghost_variables info (A.GhostVars (pos1, A.GhostVarDec(pos2, tis), e) :: t) in
    (StringMap.singleton id new_id) :: tail, info
  | GhostVars (_, A.GhostArrayDef (_, (_, id, ty), _), _) :: t ->
    let ty = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in
    let new_id = HString.concat sep [info.contract_ref;id] in
    let info = add_ty_to_info info new_id ty in
    let tail, info = rename_ghost_variables info t in
    (StringMap.singleton id new_id) :: tail, info
  | _ :: t -> rename_ghost_variables info t

and normalize_contract info node_id map is_extern ivars ovars (p, items) =
  let gids = ref (empty ()) in
  let warnings = ref [] in
  let result = ref [] in
  let ghost_interp, info = rename_ghost_variables info items in
  let ghost_interp = List.fold_left (StringMap.merge union_keys)
    StringMap.empty ghost_interp
  in
  let interp = StringMap.merge union_keys ghost_interp info.interpretation in
  let interpretation = ref interp in

  for j = 0 to (List.length items) - 1 do
    let info = { info with interpretation = !interpretation } in
    let item = List.nth items j in
    let nitem, gids', warnings', interpretation' = match item with
      | Assume (pos, name, soft, expr) ->
        let info, h_gids, expr = desugar_history info expr in

        let nexpr, gids, warnings = abstract_expr force_fresh info (Some node_id) map expr in
        let gids = record_source_expr gids nexpr expr in
        A.Assume (pos, name, soft, nexpr), union h_gids gids, warnings, StringMap.empty
      | Guarantee (pos, name, soft, expr) -> 
        let info, h_gids, expr = desugar_history info expr in
        let nexpr, gids, warnings = abstract_expr force_fresh info (Some node_id) map expr in
        let gids = record_source_expr gids nexpr expr in
        Guarantee (pos, name, soft, nexpr), union h_gids gids, warnings, StringMap.empty
      | Decreases (pos, expr) ->
        (* The measure is compiled to a term over the inputs of the function,
           which the measure of a callee is lifted from to the arguments of a
           recursive call (see [LustreNodeGen]): it can mention no other
           variable, not even one introduced by its normalization. A call in
           it is inlined (see [normalize_expr]). The measure as written is
           recorded, which the decrease checks are rendered with *)
        let nexpr, gids, warnings =
          normalize_expr { info with in_measure = true } (Some node_id) map expr
        in
        (* The instance an inlined call retains introduces variables of its
           own, which the measure does not mention *)
        let generated =
          List.fold_left (fun acc v -> A.SI.add v acc)
            (StringMap.fold (fun v _ acc -> A.SI.add v acc) gids.locals A.SI.empty)
            (List.map (fun (v, _, _) -> v) gids.oracles
             @ List.map fst gids.ib_oracles
             @ List.map fst gids.free_constants
             @ List.map (fun (v, _, _, _) -> v) gids.node_args)
        in
        let introduced =
          not (A.SI.disjoint (AH.vars_without_node_call_ids nexpr) generated)
        in
        if introduced then raise (Measure_not_supported pos);
        Decreases (pos, nexpr), record_source_expr gids nexpr expr,
        warnings, StringMap.empty
      | Mode (pos, name, requires, ensures) ->
(*         let new_name = info.contract_ref ^ "_contract_" ^ name in
        let interpretation = StringMap.singleton name new_name in
        let info = { info with interpretation } in *)
        let over_property info map (pos, name, expr) =
          let info, h_gids, expr = desugar_history info expr in
          let nexpr, gids, warnings = abstract_expr true info (Some node_id) map expr in
          let gids = record_source_expr gids nexpr expr in
          (pos, name, nexpr), union h_gids gids, warnings
        in
        let nrequires, gids1, warnings1 = normalize_list (over_property info map) requires in
        let nensures, gids2, warnings2 = normalize_list (over_property info map) ensures in
        Mode (pos, name, nrequires, nensures), union gids1 gids2, warnings1 @ warnings2, StringMap.empty
      | ContractCall (pos, name, ty_args, inputs, outputs) ->
        (* The inputs of the imported contract are interpreted as the
           arguments, so a ghost constant must be abstracted, as for a call.
           An argument with several components, such as a tuple or a call
           to a node with several outputs, is given for as many inputs: a
           tuple is split into its components, and any other argument is
           abstracted to a variable, whose components are referred to as
           those of the outputs of a call are (see #1665) *)
        let rec abstract_input e =
          match e with
          | A.GroupExpr (_, A.ExprList, es) ->
            let es, gids, warnings = normalize_list abstract_input es in
            List.flatten es, gids, warnings
          | _ -> (
            let ty =
              Chk.infer_type_expr info.context (Some node_id) e
              |> unwrap |> fun (ty, _, _) -> ty
            in
            match ty with
            | A.GroupType (_, tys) when List.length tys > 1 ->
              let ne, gids, warnings =
                abstract_expr ~ty false info (Some node_id) map e
              in
              let pos, id = match ne with
                | A.Ident (pos, id) -> pos, id
                | _ -> assert false
              in
              let es = List.mapi (fun i _ ->
                  let proj = HString.mk_hstring (string_of_int i ^ "proj_") in
                  A.Ident (pos, HString.concat2 proj id))
                tys
              in
              es, gids, warnings
            | _ ->
              let ne, gids, warnings =
                abstract_expr (is_ghost_const info e) info (Some node_id) map e
              in
              [ne], gids, warnings)
        in
        let ninputs, gids1, warnings1 = normalize_list abstract_input inputs in
        let ninputs = List.flatten ninputs in
        let noutputs = List.map
          (fun id ->
            let ty =
              (* If output argument is an output of the caller, keep type *)
              match List.find_opt (fun (_, oid, _, _) -> HString.equal id oid) ovars with
              | None -> None
              | Some (_, _, ty, _) -> Some ty
            in
            match StringMap.find_opt id info.interpretation with
            | Some new_id -> (new_id, ty)
            | None -> (id, ty))
          outputs
        in
        let ninputs = List.map (fun e ->
          match e with
          | A.Ident (_, i) ->
            let ty =
              (* If input argument is an input of the caller, keep type *)
              match List.find_opt (fun (_, id, _, _, _) -> HString.equal i id) ivars with
              | None -> None
              | Some (_, _, ty, _, _) -> Some ty
            in
            (i, ty)
          | _ -> assert false)
          ninputs
        in
        let cref = new_contract_reference () in
        let info = { info with
            contract_scope = info.contract_scope @ [(pos, name)];
            contract_ref = cref;
          }
        in
        let called_node = NI.Map.find name info.contract_calls_info in
        let (_, normalized_call), gids2, warnings2, interp = 
          normalize_node_contract info name map is_extern cref ninputs noutputs called_node
        in
        let gids = union gids1 gids2 in
        let warnings = warnings1 @ warnings2 in
        let gids = { gids with
          contract_calls = StringMap.add info.contract_ref
            (pos, info.contract_scope, normalized_call)
            gids.contract_calls
          }
        in
        ContractCall (pos, (NI.mk_node_id cref), ty_args, inputs, outputs), gids, warnings, interp
      | GhostConst decl ->
        let ndecl, map, warnings = normalize_ghost_declaration Ghost info node_id map decl in
        GhostConst ndecl, map, warnings, StringMap.empty
      (* An element-wise definition of an array, as an array definition in a
         node (see [LustreDesugarArrayComprehensions]) *)
      | GhostVars (pos, GhostArrayDef (pos2, (p, id, ty), is), expr) ->
        let ety = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in
        let expr =
          fill_comprehension_default info id is (array_def_elem_type info ety is) expr
        in
        let info = add_array_def_indices info pos2 ety is in
        (* As for an array definition in a node, the node calls that take
           index variables are expanded into one instance per index, when the
           sizes are known *)
        let vars_of_calls = AH.vars_of_node_calls expr in
        check_index_ranges_expandable info pos2 vars_of_calls;
        let sizes =
          List.filter_map (fun i ->
            if A.SI.mem i vars_of_calls then
              let (size_opt, _, _, _) = StringMap.find i info.inductive_variables in
              Some (i, size_opt)
            else None
          ) is
        in
        let expanded =
          sizes <> [] && List.for_all (fun (_, sz) -> Option.is_some sz) sizes
        in
        (* Only over the index variables the calls depend on: an index
           variable of an element of an array type, in particular, does not
           tell the instances of a call apart *)
        let expr =
          if expanded then
            List.fold_left (fun acc (i, size_opt) ->
              expand_node_calls_in_place info node_id i (Option.get size_opt) acc
            ) expr sizes
          else expr
        in
        let nexpr, gids1, warnings1 =
          normalize_expr ?guard:None info (Some node_id) map expr
        in
        reset_expanded_calls ();
        let gids1 =
          if expanded then
            union gids1 { (empty ()) with expanded_variables = StringSet.singleton id }
          else gids1
        in
        let nty, gids2, warnings2 =
          normalize_ty ~id:(Some id) info (Some node_id) map ty
        in
        let gids3, warnings3 =
          if Ctx.type_contains_ref info.context ty then
            mk_fresh_refinement_type_constraint
              Ghost info map p (Some node_id) (A.Ident (p, id)) ty
          else empty (), []
        in
        let id' = StringMap.find id info.interpretation in
        GhostVars (pos, GhostArrayDef (pos2, (p, id', nty), is), nexpr),
        union (union gids1 gids2) gids3,
        warnings1 @ warnings2 @ warnings3,
        StringMap.empty
      | GhostVars (pos, (GhostVarDec (pos2, tis)), expr) ->
        let items = tis in
        let lhs_arity = List.length items in
        let rhs_arity = match expr with
          | A.GroupExpr(_, A.ExprList, expr_list) -> List.length expr_list
          | _ -> 1
        in
        let vars_of_calls = AH.vars_of_node_calls expr in

        (* Currently, parallel ghost variable assignment is not supported with 
          arrays (only simple typed identifiers). But, the following code with
          "has_inductive" is included because we plan on offering this functionality
          in the future.*)
          let array_sizes =
            StringMap.fold
              (fun v (size_opt, _, _, _) acc ->
                if A.SI.mem v vars_of_calls then
                  (v, size_opt) :: acc
                else acc
              )
              info.inductive_variables
              []
          in
          let expand =
            array_sizes <> [] &&
            array_sizes |> List.for_all (fun (_, sz) ->
              match sz with
              | Some _ -> true
              | None -> false
            )
          in
        let (nexpr, gids1, warnings), expanded = (
          if expand && lhs_arity <> rhs_arity then
            (match array_sizes with
            | (ivar, size_opt) :: _ ->
              let size = Option.get size_opt in
              let expanded_expr = expand_node_calls_in_place info node_id ivar size expr in
              let exprs, gids, warnings = Lib.split3 (List.init lhs_arity
                (
                  fun i -> 
                  let info = { info with local_group_projection = i } in
                  normalize_expr ?guard:None info (Some node_id) map expanded_expr
                )
              ) 
              in
              let gids = List.fold_left (fun acc g -> union g acc) (empty ()) gids in
              let warnings = List.flatten warnings in
            (A.GroupExpr (dpos, A.ExprList, exprs), gids, warnings), true
            | [] -> normalize_expr ?guard:None info (Some node_id) map expr, false)
            
          else if expand && lhs_arity = rhs_arity then
            let expanded_expr = List.fold_left
              (fun acc (v, (size_opt, _, _, _)) -> 
                let size = Option.get size_opt in
                expand_node_calls_in_place info node_id v size acc)
              expr
              (StringMap.bindings info.inductive_variables
               |> List.filter (fun (v, _) -> A.SI.mem v vars_of_calls))
            in
            normalize_expr ?guard:None info (Some node_id) map expanded_expr, true
          else normalize_expr ?guard:None info (Some node_id) map expr, false
        )
        in
        reset_expanded_calls ();
        let gids2 = (
          if expanded then
          let items = tis in
          let ids = List.map (function (_, i, _) -> i) items
          in
          { (empty ()) with  expanded_variables = StringSet.of_list ids }
          else empty ()
        )
        in

        let tis, gids3, warnings2 = (
          let tis, gids_list, warnings = (
            List.map (
              fun (pos, i, ty) ->
                let nty, gids1, warnings1 = normalize_ty ~id:(Some i) info (Some node_id) map ty in
                if Ctx.type_contains_ref info.context ty then
                  (* Generate the constraint from the original type: [normalize_ty]
                     renames the bound variable of every nested refinement type
                     to [i], which is wrong for the elements of a container *)
                  let gids2, warnings2 =
                    mk_fresh_refinement_type_constraint Ghost info map pos (Some node_id) (A.Ident (pos, i)) ty
                  in
                  (pos, i, nty),
                  union gids1 gids2, 
                  warnings1 @ warnings2 
                else (pos, i, nty), gids1, []
            )
            tis |> Lib.split3
          ) in
          tis, List.fold_left union (empty ()) gids_list, List.flatten warnings
        ) in

        (* Get new identifiers for LHS *)
        let tis' = List.map (fun (p, id, ty) -> 
          (p, StringMap.find id info.interpretation, ty)
        ) tis
        in

        GhostVars (pos, GhostVarDec(pos2, tis'), nexpr), 
        union (union gids1 gids2) gids3, 
        warnings @ warnings2, 
        StringMap.empty
      
      | AssumptionVars decl ->
        AssumptionVars decl, empty (), [], StringMap.empty
    in
    interpretation := StringMap.merge union_keys !interpretation interpretation';
    result := nitem :: !result;
    gids := union !gids gids';
    warnings := !warnings @ warnings';
  done;
  (p, !result), !gids, !interpretation, !warnings


(* The index variables [is] of an array definition of a variable of type
   [ty], in scope in the right-hand side of the definition *)
and add_array_def_indices info pos ty is =
  let index_types = index_types_of_array_type pos ty in
  let info = List.fold_left2
    (fun info i (_, _, index_ty) ->
      { info with context = add_binder_to_context info.context i index_ty })
    info
    is
    index_types 
  in
  let ivars = List.fold_left2
    (fun m i (size_opt, size, index_ty) ->
      StringMap.add i (size_opt, size, index_ty, ty) m)
    StringMap.empty
    is
    index_types
  in { info with inductive_variables = ivars}

(* Raises [Array_index_range_too_large] if an index variable in
   [vars_of_calls], the variables the node calls of the definition at [pos]
   depend on, ranges over a constant size too large for the calls to be
   expanded into one instance per index. A symbolic size is reported by
   [LustreSyntaxChecks] *)
and check_index_ranges_expandable info pos vars_of_calls =
  StringMap.iter (fun i (size_opt, size, _, _) ->
    match size_opt, size with
    | None, A.Const (_, A.Num n) when A.SI.mem i vars_of_calls ->
      raise (Array_index_range_too_large (pos, i, n))
    | _ -> ())
    info.inductive_variables

(* The definition of the local [id] of an array comprehension under lazy
   guards is the element [id[is]] being defined where the guards do not hold
   (see [LustreDesugarArrayComprehensions]), which stands for any value of
   type [ty], the type of the element. The definition does not matter there,
   so it is the default value of the type *)
and fill_comprehension_default info id is ty expr =
  if not (var_is_array_comprehension id) then expr
  else
    let elem =
      List.fold_left
        (fun e i -> A.IndexAccess (dpos, e, A.Ident (dpos, i), A.Array))
        (A.Ident (dpos, id)) is
    in
    let default = lazy (LDAT.default_value info.context info.adt_map dpos ty) in
    let rec fill e =
      if AH.syn_expr_equal None e elem = Ok true then Lazy.force default
      else match e with
        | A.TernaryOp (p, A.LazyIte, c, e1, e2) ->
          A.TernaryOp (p, A.LazyIte, c, fill e1, fill e2)
        | e -> e
    in
    fill expr

(* The type of the elements of an array of type [ty] defined element-wise
   over the indices [is] *)
and array_def_elem_type info ty is =
  List.fold_left (fun ty _ ->
    match Chk.expand_type_syn_reftype_history info.context ty |> unwrap with
    | A.ArrayType (_, (ty, _)) -> ty
    | _ -> assert false
  ) ty is

and normalize_equation info node_id map = function
  | A.Assert (pos, expr) ->
    let info, h_gids, expr = desugar_history info expr in
    let nexpr, gids, warnings = abstract_expr true info (Some node_id) map expr in
    let warnings = mk_warning pos UseOfAssertionWarning :: warnings in
    A.Assert (pos, nexpr), union h_gids gids, warnings
  | Equation (pos, lhs, expr) ->
    (* Need to track array indexes of the left hand side if there are any *)
    let items = match lhs with | A.StructDef (_, items) -> items in
    let expr = match items with
      | [A.ArrayDef (_, v, is)] ->
        (match Ctx.lookup_ty info.context v with
         | Some ty ->
           fill_comprehension_default info v is (array_def_elem_type info ty is) expr
         | None -> expr)
      | _ -> expr
    in
    let info = List.fold_left (fun info item -> match item with
      | A.ArrayDef (pos, v, is) ->
        let ty = match Ctx.lookup_ty info.context v with
          | Some t -> t | None -> assert false
        in
        add_array_def_indices info pos ty is
      | _ -> info)
      info
      items
    in
    let lhs_arity = List.length items in
    let rhs_arity = match expr with
      | A.GroupExpr(_, A.ExprList, expr_list) -> List.length expr_list
      | _ -> 1
    in
    let vars_of_calls = AH.vars_of_node_calls expr in
    check_index_ranges_expandable info pos vars_of_calls;
    let array_sizes =
      StringMap.fold
        (fun v (size_opt, _, _, _) acc ->
          if A.SI.mem v vars_of_calls then
            (v, size_opt) :: acc
          else acc
        )
        info.inductive_variables
        []
    in
    let expand =
      array_sizes <> [] &&
      array_sizes |> List.for_all (fun (_, sz) ->
        match sz with
        | Some _ -> true
        | None -> false
      )
    in
    let (nexpr, gids1, warnings), expanded = (
      if expand && lhs_arity <> rhs_arity then
        (match array_sizes with
        | (ivar, size_opt) :: _ ->
          let size = Option.get size_opt in
          let expanded_expr = expand_node_calls_in_place info node_id ivar size expr in
          let exprs, gids, warnings = Lib.split3 (List.init lhs_arity
            (fun i -> 
              let info = { info with local_group_projection = i } in
              normalize_expr info (Some node_id) map expanded_expr))
          in
          let gids = List.fold_left (fun acc g -> union g acc) (empty ()) gids in
          let warnings = List.flatten warnings in
        (A.GroupExpr (dpos, A.ExprList, exprs), gids, warnings), true
        | [] -> normalize_expr info (Some node_id) map expr, false)
      else if expand && lhs_arity = rhs_arity then
        (* Expand in the order of the indices on the left-hand side, which is
           the order of the indices of the instances (see [expand_node_call]),
           over the index variables the calls depend on: an index variable of
           an element of an array type, in particular, does not tell the
           instances of a call apart *)
        let ivars =
          items
          |> List.concat_map (function A.ArrayDef (_, _, is) -> is | _ -> [])
          |> List.filter (fun v ->
               StringMap.mem v info.inductive_variables && A.SI.mem v vars_of_calls)
        in
        let expanded_expr = List.fold_left
          (fun acc v ->
            let (size_opt, _, _, _) = StringMap.find v info.inductive_variables in
            let size = Option.get size_opt in
            expand_node_calls_in_place info node_id v size acc)
          expr
          ivars
        in
        normalize_expr info (Some node_id) map expanded_expr, true
      else normalize_expr info (Some node_id) map expr, false)
    in
    reset_expanded_calls ();
    let gids2 = if expanded then
      let items = match lhs with | StructDef (_, items) -> items in
      let ids = List.map (function
        | A.SingleIdent (_, i) | ArrayDef (_, i, _) -> i
        | _ -> assert false)
        items
      in
      { (empty ()) with  expanded_variables = StringSet.of_list ids }
      else empty ()
    in
    Equation (pos, lhs, nexpr), union gids1 gids2, warnings

(* [def] maps the normalized expression to the definition of the local that
   abstracts it, along with the identifiers that definition generates *)
and abstract_expr ?guard ?ty ?(def = fun e -> e, empty ()) force info
    (node_id : NI.t option) map expr =
  let nexpr, gids1, warnings = normalize_expr ?guard info node_id map expr in
  if should_not_abstract info force nexpr then
    nexpr, gids1, warnings
  else
    let ivars = info.inductive_variables in
    let pos = AH.pos_of_expr expr in
    let dexpr, gids2 = def nexpr in
    let ty =
      match ty with
      | Some ty -> ty
      | None -> generalized_type pos ivars (infer_type info node_id expr) dexpr
    in
    let iexpr, gids3 = mk_fresh_local force info pos ivars ty dexpr in
    iexpr, union_list [gids1; gids2; gids3], warnings

(* Proof obligation that the constructor owning a user-written selector is
   active where the selector is read. Each enclosing lazy guard is shifted to
   its own 'pre' depth, so a guard is only ever compared against the read it
   actually protects. 'base' is the normalized scrutinee, which the obligation
   is built from; 'src_base' is the scrutinee as written, used for display. *)
(* [info] with the eager condition [cond] recorded as a value fact at the
   current 'pre' depth *)
and under_value_fact info cond =
  { info with value_context = (cond, info.pre_depth) :: info.value_context }

(* Whether an enclosing construct establishes, at the selector's own 'pre'
   depth, that [scrut] is built with [ctor] wherever the selector's value
   matters: a conjunct of a lazy guard, or of an eager condition the value is
   evaluated under, is the tester of [ctor], or, for a two-constructor ADT,
   the negated tester of the other constructor. Such a selector is a plain
   projection of the record; see [LustreDesugarADTs]. Recursive ADTs are
   compiled to SMT-LIB datatypes and keep their selectors. *)
and selector_statically_guarded info (adt_info : LDAT.adt_info) ctor scrut =
  match adt_info with
  (* A value of a single-constructor ADT is always built with that constructor *)
  | { LDAT.is_recursive = false; ctor_variants = [_]; _ } -> true
  | adt_info when not adt_info.LDAT.is_recursive ->
    let tester c =
      A.CompOp (dpos, A.Eq,
        A.FieldProject (dpos, scrut, adt_info.LDAT.disc_field, A.RecordField),
        A.Ident (dpos, c))
    in
    let rec conjuncts e =
      match process_for_display e with
      | A.BinaryOp (_, (A.And | A.AndThen), a, b) -> conjuncts a @ conjuncts b
      | e -> [e]
    in
    let establishes g =
      expr_equal g (tester ctor)
      || (match adt_info.LDAT.ctor_variants, g with
          | [c1; c2], A.UnaryOp (_, A.Not, g') ->
            let other = if HString.equal ctor c1 then c2 else c1 in
            expr_equal (process_for_display g') (tester other)
          | _ -> false)
    in
    List.exists (fun (_, g, d) ->
      d = info.pre_depth && List.exists establishes (conjuncts g)
    ) info.call_context
    || List.exists (fun (g, d) ->
      d = info.pre_depth && List.exists establishes (conjuncts g)
    ) info.value_context
  | _ -> false

(* Proof obligation that the index [idx] of a user-written read or update of
   an element of the array [arr], at [pos], is within its bounds, unless it
   statically is. [nidx] is the normalized index. The obligation is positioned
   at the index, which tells apart the accesses to the dimensions of a
   multidimensional array, or at [pos] if the index has no position of its
   own (a call expanded over the index variable of an array equation, see
   [expand_node_call]). [size] is the size of the array, from its type, and
   [previous] whether the access is evaluated at the previous instant *)
and mk_array_access_obligation ?(previous = false) info node_id map pos size idx nidx =
  if not info.emit_obligations then empty (), []
  else
    let idx_val = eval_const_int info idx in
    if index_statically_in_bounds info idx_val idx size
    then empty (), []
    else
      (* The size of an array type mentions no variable bound by a quantifier
         or an array equation, which the type checker rejects in a type, so
         a name of [size] they bind is one they shadow. The obligation is
         closed over them (see [mk_obligation]), and so reads the size from a
         local defined outside of them *)
      let shadowed =
        A.SI.filter (bound_by_binder info) (AH.vars_without_node_call_ids size)
      in
      let nsize, gids1, warnings =
        if not (A.SI.is_empty shadowed) then
          let info =
            { info with quantified_variables = []; inductive_variables = StringMap.empty }
          in
          let nsize, gids1, warnings = normalize_expr info node_id map size in
          let local, gids2 =
            mk_fresh_local ~cache:size_local_cache false info pos StringMap.empty
              (A.Int pos) nsize
          in
          local, union gids1 gids2, warnings
        else normalize_expr info node_id map size
      in
      let pos =
        let idx_pos = AH.pos_of_expr idx in
        if Lib.is_dummy_pos idx_pos then pos else idx_pos
      in
      let nonneg = match idx_val with Some i -> Numeral.(geq i zero) | None -> false in
      let src_size, display = display_outside_binders pos shadowed size in
      let gids2 =
        mk_array_bounds_obligation info node_id pos ~nonneg ~previous ~display
          nidx nsize idx src_size
      in
      union gids1 gids2, warnings

(* [size] as displayed in an obligation that binds the names [shadowed] it
   mentions, and the function that makes the display of the obligation read
   them outside of the binders: the binders are renamed to generated names,
   which the display numbers as '$1', '$2', ... (see
   [LustreDesugarADTs.string_of_expr_as_source]), and [size] stands for the
   names it mentions until then *)
and display_outside_binders pos shadowed size =
  if A.SI.is_empty shadowed then size, Fun.id
  else
    let names = A.SI.elements shadowed in
    let outer v = HString.concat2 (HString.mk_hstring "%outer%") v in
    let renamed =
      List.map (fun v ->
        i := !i + 1;
        v, HString.concat2 (HString.mk_hstring (string_of_int !i ^ "_")) v)
        names
    in
    let fresh v = List.assoc v renamed in
    let to_outer = List.map (fun v -> v, A.Ident (pos, outer v)) names in
    let from_outer = List.map (fun v -> outer v, A.Ident (pos, v)) names in
    (* The binders the obligation is closed with (see [mk_obligation]) *)
    let rec rename = function
      | A.Quantifier (p, q, vars, body) ->
        let sigma =
          List.filter_map (fun (p, v, _) ->
            if A.SI.mem v shadowed then Some (v, A.Ident (p, fresh v)) else None)
            vars
        in
        let vars =
          List.map (fun (p, v, ty) ->
            if A.SI.mem v shadowed then (p, fresh v, ty) else (p, v, ty))
            vars
        in
        A.Quantifier (p, q, vars, rename (AH.apply_subst_in_expr sigma body))
      | A.BinaryOp (p, A.Impl, c, e) -> A.BinaryOp (p, A.Impl, c, rename e)
      | e -> e
    in
    AH.apply_subst_in_expr to_outer size,
    fun display -> AH.apply_subst_in_expr from_outer (rename display)

and mk_selector_obligation info node_id pos (adt_info : LDAT.adt_info)
    (scrut_ty : A.lustre_type Lazy.t) ctor base src_base =
  (* A value of a single-constructor ADT is always built with that constructor *)
  match adt_info.LDAT.ctor_variants with
  | [] | [_] -> empty ()
  | _ :: _ :: _ ->
    let mk_tester scrut =
      if adt_info.LDAT.is_recursive then A.ADTTester (pos, scrut, ctor)
      else
        A.CompOp (pos, A.Eq,
          A.FieldProject (pos, scrut, adt_info.LDAT.disc_field, A.RecordField),
          A.Ident (pos, ctor))
    in
    (* The scrutinee is relocated into the equation of the obligation, where
       an oracle stands for each undefined value it reads (see
       [guard_relocated_expr]) *)
    mk_obligation info node_id pos "_selector"
      ~core:(fun relocate -> mk_tester (relocate (Lazy.force scrut_ty) base))
      (mk_tester src_base)
      (fun name display ->
        { (empty ()) with selector_obligations = [(pos, name, display)] })

(* Proof obligation that the index of a user-written array read or element
   update is within the bounds of the array. [idx] and [size] are the
   normalized index and size of the array, [src_idx] and [src_size] the same
   as written, used for display. The lower bound is left out when the index is
   a nonnegative constant ([nonneg]).

   An access evaluated at the previous instant ([previous]) has an index that
   does not change over time (see the case of 'pre' in [normalize_expr]), and
   so do the bounds, which the type of the array gives. Its obligation holds
   at the previous instant if and only if it holds at the current one, which
   it is checked at, except at the initial instant, where the access is not
   evaluated. The obligation is not shifted under a 'pre' instead, which would
   abstract it into a local, where a quantified variable it mentions is not in
   scope *)
and mk_array_bounds_obligation info node_id pos ~nonneg ~previous ~display idx
    size src_idx src_size =
  let mk_in_bounds ~src idx size =
    let ub = A.CompOp (pos, A.Lt, idx, size) in
    let in_bounds =
      if nonneg then ub
      else
        A.BinaryOp (pos, A.And,
          A.CompOp (pos, A.Lte, A.Const (pos, A.Num (HString.mk_hstring "0")), idx),
          ub)
    in
    if not previous then in_bounds
    else
      A.Arrow (pos, A.Const (pos, A.True),
        if src then A.Pre (pos, in_bounds) else in_bounds)
  in
  (* The index and the size are relocated into the equation of the
     obligation like the scrutinee of a selector: an oracle stands for each
     'pre' they read bare under an enclosing '->', so the obligation is
     checked at the initial instant on an arbitrary index (see
     [mk_selector_obligation]) *)
  mk_obligation info node_id pos "_bounds"
    ~core:(fun relocate ->
      mk_in_bounds ~src:false (relocate (A.Int pos) idx) (relocate (A.Int pos) size))
    (mk_in_bounds ~src:true src_idx src_size)
    (fun name d ->
      { (empty ()) with array_bounds_obligations = [(pos, name, display d)] })

(* Proof obligation that [core] holds wherever the partial operation at [pos]
   is evaluated. [core relocate] is built from normalized expressions, whose
   operands [relocate] makes stand on their own in the equation of the
   obligation, and [src_core] is the same condition as written, used for
   display; [record] records the obligation under the generated name in the
   field of its kind. Each enclosing lazy guard is shifted to its own 'pre'
   depth, so a guard is only ever compared against the operation it actually
   protects. *)
and mk_obligation info node_id pos suffix ~core src_core record =
  let mk_pre e = A.Arrow (pos, A.Const (pos, A.True), A.Pre (pos, e)) in
  let rec shift_display d e =
    if d <= 0 then e else mk_pre (shift_display (d - 1) e)
  in
  (* A local generalized to an array equation is read as l[i]; 'pre' has
     to sit under the index access, as it does everywhere else in the AST *)
  let mk_pre_local e =
    let rec push e =
      match e with
      | A.IndexAccess (p, e1, e2, kind) -> A.IndexAccess (p, push e1, e2, kind)
      | e -> A.Pre (pos, e)
    in
    A.Arrow (pos, A.Const (pos, A.True), push e)
  in
  (* A local abstracting a 'pre' operand is generalized to an array
     equation over the index variables the operand mentions, in the order
     generalize_to_array_expr uses, so its type mirrors the dimensions
     those variables range over *)
  let local_type e =
    generalized_type pos info.inductive_variables (A.Bool pos) e
  in
  (* Introduce locals to abstract the pre operands *)
  let shift_gids = ref (empty ()) in
  let rec shift d e =
    if d <= 0 then e
    else
      let ie, gids =
        abstract_relocated ~oracle_type:(A.Bool pos) info pos
          (local_type e) e
      in
      shift_gids := union !shift_gids gids;
      shift (d - 1) (mk_pre_local ie)
  in
  (* 'pick' selects the normalized or the source form of each guard *)
  let shifted_guards pick shift_fn =
    List.map
      (fun c -> let g, d = pick c in shift_fn d g)
      info.call_context
  in
  let mk_body pick core shift_fn relocate =
    let core = shift_fn info.pre_depth core in
    match List.map relocate (shifted_guards pick shift_fn) with
    | [] -> core
    | g :: gs ->
      let conj =
        List.fold_left (fun acc g' -> A.BinaryOp (pos, A.And, g', acc)) g gs
      in
      A.BinaryOp (pos, A.Impl, conj, core)
  in
  let normalized_pick (g, _, d) = (g, d) in
  let source_pick (_, g, d) = (g, d) in
  (* Same shape as the obligation but with no generated locals: used to
     discover the variables to close over *)
  let core0 = core (fun _ e -> e) in
  let probe = mk_body normalized_pick core0 shift_display Fun.id in
  (* Close over the variables the operation is evaluated under: the
     enclosing quantifiers, and the index variables of an enclosing array
     equation. *)
  let close =
    let ind_vars =
      get_inductive_vars info.inductive_variables probe
      |> List.map (fun id ->
           let (_, _, index_ty, _) = StringMap.find id info.inductive_variables in
           (pos, id, index_ty))
    in
    let vars = List.rev (info.quantified_variables @ ind_vars) in
    (* The conditions of the guards that the obligation has as they are, not
       shifted (see [mk_body]) *)
    let unshifted =
      List.concat_map
        (fun (g, _, d) -> if d <= 0 then conjuncts g else [])
        info.call_context
    in
    let in_guards c =
      List.for_all
        (fun c' -> List.exists (expr_equal c') unshifted)
        (conjuncts c)
    in
    fun e ->
      List.fold_left (fun acc ((p, id, ty) as var) ->
        match mk_enum_reftype_constraints node_id info [var] with
        | None -> A.Quantifier (pos, A.Forall, [var], acc)
        | Some c when in_guards c ->
          let ty = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in
          A.Quantifier (pos, A.Forall, [(p, id, ty)], acc)
        | Some c ->
          let ty = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in
          A.Quantifier (pos, A.Forall, [(p, id, ty)],
            A.BinaryOp (pos, A.Impl, c, acc))
      ) e vars
  in
  let key = (pos, shift_display info.pre_depth core0) in
  let guards = shifted_guards normalized_pick shift_display in
  let quantifiers = List.map (fun (_, id, _) -> id) info.quantified_variables in
  let emitted =
    match ObligationCache.find_opt obligation_cache key with
    | Some e -> e
    | None -> []
  in
  let implies (quantifiers', guards') =
    List.length quantifiers' = List.length quantifiers
    && List.for_all2 HString.equal quantifiers' quantifiers
    && List.for_all
         (fun g' -> List.exists (expr_equal g') guards)
         guards'
  in
  if List.exists implies emitted then empty ()
  else begin
    ObligationCache.replace obligation_cache key ((quantifiers, guards) :: emitted);
    (* The obligation is a property: the oracle stands in for each
       undefined value it reads -- a guard 'shift' leaves at depth 0, and a
       relocated operand of [core] -- never for the obligation *)
    let value_gids = ref (empty ()) in
    let relocate ty e =
      let e, gids = guard_relocated_expr ty e in
      value_gids := union !value_gids gids;
      e
    in
    let obligation =
      close
        (mk_body normalized_pick (core relocate) shift (relocate (A.Bool pos)))
    in
    (* Displayed in terms of the input model *)
    let display =
      close (mk_body source_pick src_core shift_display Fun.id)
    in
    i := !i + 1;
    let prefix = HString.mk_hstring (string_of_int !i) in
    let name = HString.concat2 prefix (HString.mk_hstring suffix) in
    let nexpr = A.Ident (pos, name) in
    (* The obligation is closed, so it never generalizes to an array equation *)
    let eq_lhs, _ =
      generalize_to_array_expr name StringMap.empty obligation nexpr
    in
    union_list [
      !shift_gids;
      !value_gids;
      record name (AH.rename_contract_vars display);
      { (empty ()) with
        equations = [([], info.contract_scope, eq_lhs, obligation, None)] } ]
  end

(* The variables bound by the enclosing quantifiers that [e] depends on,
   directly or through a call applied to them (see [mk_fresh_qcall]) *)
and quant_deps info e =
  A.SI.fold
    (fun v acc ->
      match StringMap.find_opt v !qcalls_by_name with
      | Some { qc_args } ->
        List.fold_left
          (fun acc a -> A.SI.union acc (quant_deps info a)) acc qc_args
      | None ->
        if List.exists (fun (_, q, _) -> HString.equal v q)
             info.quantified_variables
        then A.SI.add v acc
        else acc)
    (AH.vars_without_node_call_ids e)
    A.SI.empty

(* Whether the lazy guards a call is made under depend on the variables bound
   by the enclosing quantifiers *)
and call_context_depends_on_quant_vars info =
  List.exists
    (fun (e, _, _) -> not (A.SI.is_empty (quant_deps info e)))
    info.call_context

(* The guard [conj] of a call under quantifiers, made to evaluate outside of
   them, at the instance the call is abstracted to, and [info] with the
   identifiers the guard introduces in its typing context.

   This is the guard of the instance retained by a call that is inlined, or
   compiled to an application of the functional symbol of the callee, as a
   call applied to the variables is, and so is a call to such a function under
   a guard that depends on them (the guard of the instance of any other call
   is closed by [exists_guard]): the output of the instance is not read,
   and the instance is retained for the obligations of the callee, which the
   guard gates. The variables are
   replaced by free constants in the arguments of the instance ([vmap]), and
   so are they in the guard, with a free constant of its own for a variable
   the arguments do not mention. A call applied to them in the guard is
   replaced by a call to the same callee applied to the constants, which
   stays applied to the variables of the quantifiers of the guard itself. The
   constants being unconstrained, but for the constraints of the types of the
   variables, which are conjoined to the guard, the obligations hold at the
   instance if and only if they hold for all the values of the variables that
   satisfy the guard. Nested quantifiers bind distinct names (see
   LustreRenameBinders), so a name in the guard denotes the variable of the call's quantifiers with that
   name, if any *)
and close_guard info vmap conj =
  let is_outer v =
    List.exists (fun (_, q, _) -> HString.equal v q) info.quantified_variables
  in
  (* The constraints of the type of a variable are conjoined to the guard
     (see [mk_quant_arg_constant]), and may depend on more of the variables,
     each bound by an enclosing quantifier *)
  let rec close_vars conj deps vmap info gids =
    match
      List.find_opt
        (fun (_, v, _) -> A.SI.mem v deps && not (List.mem_assoc v vmap))
        info.quantified_variables
    with
    | None -> conj, vmap, info, gids
    | Some (pos_v, v, ty) ->
      let nexpr, id, base_ty, constraints, gids' =
        mk_quant_arg_constant info pos_v (A.Ident (pos_v, v)) ty
      in
      let conj, deps =
        List.fold_left
          (fun (conj, deps) c ->
            conjoin_new c conj, A.SI.union deps (quant_deps info c))
          (conj, deps) constraints
      in
      close_vars conj deps ((v, nexpr) :: vmap)
        (add_ty_to_info info id base_ty) (union gids gids')
  in
  let conj, vmap, info, gids =
    close_vars conj (quant_deps info conj) vmap info (empty ())
  in
  let gids = ref gids in
  let info = ref info in
  let rec close e =
    let renames =
      A.SI.fold
        (fun v acc ->
          match StringMap.find_opt v !qcalls_by_name with
          | Some { qc_vars; qc_inst; qc_callee; qc_args; qc_proj } ->
            let args = List.map close qc_args in
            let qinfo =
              { !info with
                quantified_variables =
                  List.filter (fun (_, q, _) -> not (is_outer q)) qc_vars;
                local_group_projection = qc_proj }
            in
            let nexpr, gids' =
              mk_fresh_qcall qinfo qc_callee qc_inst dpos args
            in
            gids := union !gids gids';
            (* The application is typed as the output of the callee *)
            (match nexpr, Ctx.lookup_node_ty !info.context qc_callee with
             | A.Ident (_, id), Some (A.TArr (_, _, ret)) ->
               let ty =
                 match ret with
                 | A.GroupType (_, tys) when qc_proj >= 0 -> List.nth tys qc_proj
                 | A.GroupType (_, [ty]) -> ty
                 | ty -> ty
               in
               info := add_ty_to_info !info id ty
             | _ -> ());
            (v, nexpr) :: acc
          | None -> acc)
        (AH.vars_without_node_call_ids e)
        []
    in
    AH.apply_subst_in_expr (renames @ vmap) e
  in
  let conj = close conj in
  conj, !info, !gids

(* The guard [conj] of the instance of a call under quantifiers that is not
   applied to the variables they bind (a call to a node or a non-inlinable
   function applied to them is rejected by [LustreSyntaxChecks]), made to
   evaluate outside of them. The call is made at a step if and only if some
   values of the variables the guard depends on make it hold, and its output
   is only read where they do, since it does not depend on them. The guard of
   the instance is then [(exists k. A(k)) and B], where [A(k)] is the
   conjunction of the conditions of [conj] that depend on the variables [k],
   and of the constraints of their types, and [B] that of the others, so that
   the instance is activated at exactly the steps the call is made, and its
   assumptions are only required there.

   The instance stands for the instances the call would have for each value
   of the variables if the call has no state, or if [A(k)] does not change
   over time: the instance for a value is then either never activated, or
   activated where [B] holds. [LustreSyntaxChecks] rejects any other call or
   temporal branch, which is abstracted into a call.

   A call applied to the variables in the guard stands for an application of
   the functional symbol of the callee, whose free variables are named after
   the variables they stand for (see [mk_fresh_qcall]), so the existential
   binds them too *)
and exists_guard info conj =
  let conjoin = function
    | [] -> None
    | c :: cs ->
      Some (List.fold_left (fun acc c' -> A.BinaryOp (dpos, A.And, acc, c')) c cs)
  in
  let dependent, independent =
    List.partition
      (fun c -> not (A.SI.is_empty (quant_deps info c)))
      (conjuncts conj)
  in
  match conjoin dependent with
  | None -> conj
  | Some dependent ->
    let rec close_vars conj deps bound =
      match
        List.find_opt
          (fun (_, v, _) -> A.SI.mem v deps && not (A.SI.mem v bound))
          info.quantified_variables
      with
      | None -> conj, bound
      | Some ((_, v, _) as var) ->
        let conj, deps =
          match mk_enum_reftype_constraints None info [var] with
          | None -> conj, deps
          | Some c -> conjoin_new c conj, A.SI.union deps (quant_deps info c)
        in
        close_vars conj deps (A.SI.add v bound)
    in
    let dependent, bound =
      close_vars dependent (quant_deps info dependent) A.SI.empty
    in
    (* The variables bound by the outer quantifiers come first *)
    let closed =
      List.fold_right
        (fun (p, v, ty) acc ->
          if not (A.SI.mem v bound) then acc
          else
            let ty = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in
            A.Quantifier (dpos, A.Exists, [(p, v, ty)], acc))
        info.quantified_variables dependent
    in
    match conjoin independent with
    | None -> closed
    | Some independent -> A.BinaryOp (dpos, A.And, closed, independent)

(* The free constant that stands for a variable bound by an enclosing
   quantifier, or the index variable of a comprehension, of type [ty], in the
   arguments or the guard of an instance retained outside of them, and the
   constraints of [ty] on it, in terms of [var] (the variable as it occurs).
   The constant is of the base type of [ty]: a refinement of it may mention
   an input or a local of the node, which is out of scope where the range of
   a free constant is asserted (see #1820). Asserting the range would also
   restrict the inputs to those for which the type is not empty. The
   constraints gate the instance instead, as a guard, so that its obligations
   hold for all the values of the type *)
and mk_quant_arg_constant info pos_v var ty =
  let base_ty = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in
  let nexpr, id, gids = mk_fresh_constant pos_v "_quant_arg" base_ty in
  let constraints = mk_ref_type_expr info.adt_map info.context None var ty in
  nexpr, id, base_ty, constraints, gids

(* [inlined] marks the instance of a call that is inlined, or compiled to an
   application of the functional symbol of the callee, which is the case of
   any call applied to quantified variables ([vmap]) *)
and mk_fresh_call ?(vmap=[]) ?(inlined=false) ?(instance=[]) info (id : NI.t) pos cond restart args defaults =
  let inlined = inlined || vmap <> [] in
  let proj = if info.local_group_projection < 0 then (HString.mk_hstring "")
    else HString.concat2
      (HString.mk_hstring (string_of_int info.local_group_projection))
      (HString.mk_hstring "proj_")
  in
  (* A call to a function is a function of its arguments: the outputs of two
     calls with the same arguments are equal, so the later call can reuse the
     instance of the earlier one instead of compiling to an instance of its
     own, which the unrolling of a recursive function would multiply at
     every level. The earlier call must be executed whenever the later one
     is, that is, made under the same lazy contexts or under a prefix of
     them (the contexts are listed innermost first), so that its obligations
     and, for a recursive function, its termination checks, cover the later
     call. A call to a node is not shared: a node is not a function of its
     arguments. Calls under quantifiers, array index variables, or that
     expand into the instances of an array equation are compiled as they
     always were. *)
  let shareable =
    not inlined && instance = []
    && NI.Set.mem id info.functions
    && info.quantified_variables = []
    && StringMap.is_empty info.inductive_variables
  in
  let shared =
    if not shareable then None else
      let is_suffix small big =
        let ls = List.length small and lb = List.length big in
        ls <= lb
        && (let rec drop n l = if n = 0 then l else drop (n - 1) (List.tl l) in
            List.for_all2
              (fun (c, _, d) (c', _, d') -> d = d' && expr_equal c c')
              small (drop (lb - ls) big))
      in
      List.find_opt
        (fun sc ->
           NI.equal sc.sc_callee id
           && List.length sc.sc_args = List.length args
           && List.for_all2 expr_equal sc.sc_args args
           && expr_equal sc.sc_cond cond
           && expr_equal sc.sc_restart restart
           && (match sc.sc_defaults, defaults with
               | None, None -> true
               | Some ds, Some ds' ->
                 List.length ds = List.length ds'
                 && List.for_all2 expr_equal ds ds'
               | _ -> false)
           && sc.sc_scope = info.contract_scope
           && HString.equal sc.sc_ref info.contract_ref
           && is_suffix sc.sc_context info.call_context)
        !shared_calls
  in
  match shared with
  | Some { sc_name } ->
    A.Ident (pos, HString.concat2 proj sc_name), sc_name, empty ()
  | None ->
  let call_ctx, gids1 =
    (* Node calls conjoin every enclosing guard regardless of 'pre' depth *)
    match info.call_context with
    | [] -> None, empty ()
    | (c, _, _) :: cs -> (
      let conj =
        List.fold_left
          (fun acc (c', _, _) -> A.BinaryOp (dpos, A.And, c', acc))
          c cs
      in
      (* The call is abstracted to an instance outside of the enclosing
         quantifiers, so its guard is evaluated there too, and must not
         depend on the variables the quantifiers bind. The guard of an
         inlined instance shares the free constants of its arguments *)
      let conj, info, gids0 =
        if inlined then close_guard info vmap conj
        else exists_guard info conj, info, empty ()
      in
      (* The guard is closed: it is not generalized over the variables *)
      let info = { info with quantified_variables = [] } in
      let nexpr, gids =
        (* `conj` is a conjunction of normalized boolean expressions, so it
           is abstracted as is rather than normalized again. It may contain
           internal variables whose types are not present in the typing
           context, on which normalizing it again would fail, for instance
           when inferring the type of an operand of '+' (see #1607).
           For the same reason, its type is given explicitly.
        *)
        if should_not_abstract info false conj then conj, empty ()
        else
          abstract_relocated info (AH.pos_of_expr conj) (A.Bool dummy_pos) conj
      in
      match AH.id_of_expr nexpr with
      | None -> assert false
      | Some id -> Some id, union gids0 gids
    )
  in
  i := !i + 1;
  let prefix = HString.mk_hstring (string_of_int !i) in
  let name = HString.concat2 prefix  (HString.mk_hstring "_call") in
  let nexpr = A.Ident (pos, HString.concat2 proj name) in
  let call = (pos, name, cond, restart, call_ctx, id, args, defaults, inlined) in
  if shareable then
    shared_calls :=
      { sc_callee = id; sc_args = args; sc_cond = cond; sc_restart = restart;
        sc_defaults = defaults; sc_scope = info.contract_scope;
        sc_ref = info.contract_ref; sc_context = info.call_context;
        sc_name = name }
      :: !shared_calls;
  let call_instances =
    if instance = [] then StringMap.empty
    else StringMap.singleton name instance
  in
  let gids2 = { (empty ()) with calls = [call]; call_instances } in
  nexpr, name, union gids1 gids2

(* Abstract a call that is applied to enclosing quantified variables to a fresh
   name, and record it as a [qcall] so that [LustreNodeGen] binds the name to
   an application of the functional symbol of the callee *)
and mk_fresh_qcall info (id : NI.t) inst_name pos args =
  i := !i + 1;
  let prefix = HString.mk_hstring (string_of_int !i) in
  let name = HString.concat2 prefix (HString.mk_hstring "_call") in
  let proj = if info.local_group_projection < 0 then (HString.mk_hstring "")
    else HString.concat2
      (HString.mk_hstring (string_of_int info.local_group_projection))
      (HString.mk_hstring "proj_")
  in
  let nexpr = A.Ident (pos, HString.concat2 proj name) in
  qcalls_by_name :=
    StringMap.add (HString.concat2 proj name)
      { qc_vars = info.quantified_variables; qc_inst = inst_name;
        qc_callee = id; qc_args = args;
        qc_proj = info.local_group_projection }
      !qcalls_by_name;
  let qcall = (info.quantified_variables, name, inst_name, id, args) in
  nexpr, { (empty ()) with qcalls = [qcall] }

and expand_node_call info node_id expr instance var count =
  let ty = infer_type info node_id expr in
  select_instance info var count ty (fun k ->
    let e = AH.substitute_naive var (mk_index k) expr in
    (* An instance of a call that is itself an instance, in an equation over
       several indices, extends the indices of that instance *)
    expanded_call_instances := (e, instance @ [k]) :: !expanded_call_instances;
    e)

(* The expression whose value at each index [k] of the index variable [var],
   of a dimension of size [count], is the one of [instance k], of type [ty]:
   a conditional over [var], or, for an array, the element [var] of the array
   of the instances. The other index variables of the equation index the
   expression, as in [e[j]], which an array conditional cannot be compiled
   under. No instance is made for a dimension of size 0, where the expression
   is never evaluated, and its value is irrelevant. *)
and select_instance info var count ty instance =
  if count <= 0 then A.AbstractSymConst (dpos, ty)
  else
    let instances = List.init count instance in
    match Chk.expand_type_syn_reftype_history info.context ty |> unwrap with
    | A.ArrayType _ ->
      A.IndexAccess
        (dpos, A.GroupExpr (dpos, ArrayExpr, instances), A.Ident (dpos, var), A.Array)
    | _ -> ite_over_index var instances

and combine_args_with_const info args flags =
  let output_arity = List.map (fun e -> match e with
    | A.Call (_, _, node_id, _) ->
      (* This node type is guaranteed to exist by type checking *)
      let node_type = Ctx.lookup_node_ty info.context node_id |> get in
      (match node_type with
      | TArr (_, _, GroupType (_, es)) -> List.length es
      | _ -> 1)
    | _ -> 1)
    args
  in
  let over_args_arity (i, acc) (e, arity) =
    if arity > 1 then
      i + arity, (e, false) :: acc
    else
      succ i, (e, List.nth flags i) :: acc
  in
  List.fold_left over_args_arity (0, []) (List.combine args output_arity)
  |> snd |> List.rev

and normalize_expr ?guard info (node_id : NI.t option) map =
  let abstract_array_literal info expr nexpr =
    let ivars = info.inductive_variables in
    let pos = AH.pos_of_expr expr in
    (* A literal is typed by its first element, as [[i, B[i]]] by the type
       of [i], whose range the other elements may fall outside of *)
    let ty =
      infer_type info node_id expr
      |> Chk.expand_type_syn_reftype_history info.context |> unwrap
    in
    match nexpr with
    | A.GroupExpr (_, ArrayExpr, nexprs) when expr_has_inductive_var ivars nexpr ->
      (* A literal that mentions index variables of the enclosing array
         equation is defined element by element, over those variables and an
         index [k], as in [l[i][k] = if k = 0 then e0 else e1], rather than
         from the expanded literal (see #1748). The name of [k] is fixed, so
         that identical literals have identical definitions, which share a
         local *)
      let k = generated_index_id in
      let rhs = ite_over_index k nexprs in
      mk_fresh_local ~indices:[k] false info pos ivars
        (generalized_type pos ivars ty rhs) rhs
    | _ ->
    let nexpr, gids = mk_fresh_local false info pos ivars ty nexpr in
    let id =
      match nexpr with
      | A.Ident (_, name) -> name
      | _ -> assert false
    in
    let gids =
      { gids with 
        array_literal_vars = StringSet.add id gids.array_literal_vars
      }
    in
    nexpr, gids
  in
  (* Every node-call argument goes through here, whatever the call form
     (call, condact, restart every, merge/activate). The callee's state
     advances on every step whatever the enclosing eager conditions, so an
     argument is evaluated under none of them; the lazy guards gate the call
     itself, and stay in [call_context]. *)
  let abstract_node_arg ?guard force is_const info map expr =
    let info = { info with value_context = [] } in
    let force = force || (is_const && is_ghost_const info expr) in
    let nexpr, gids1, warnings = normalize_expr ?guard info node_id map expr in
    if should_not_abstract info force nexpr then
      nexpr, gids1, warnings
    else
      let ivars = info.inductive_variables in
      let pos = AH.pos_of_expr expr in
      let ty = generalized_type pos ivars (infer_type info node_id expr) nexpr in
      let iexpr, gids2 = mk_fresh_node_arg_local info pos is_const ty nexpr in
      iexpr, union gids1 gids2, warnings
  in
  let normalize : A.expr -> _ = function
  (* ************************************************************************ *)
  (* Node calls                                                               *)
  (* ************************************************************************ *)
  | Restart _ -> assert false (* desugared in lustreGenNodes *)
  | Call (pos, _, id, args) as call ->
    let instance = call_instance_of_expr call in
    let is_inlinable = NI.Map.mem id info.inlinable_funcs in
    (* A call that cannot be inlined but can be applied to quantified
       variables through the functional symbol of the callee *)
    let is_uf_callable =
      not is_inlinable && NI.Set.mem id info.uf_callable_funcs
    in
    (* [LustreSyntaxChecks] rejects such a call, but it checks the
       declarations as they are written, while the sets are computed from the
       instantiations of the polymorphic functions. A call accepted there may
       be to an instantiation that is in neither set, for one whose output or
       local, or that of a function it calls, is given a refinement or array
       type by the instantiation: report it as the check would, rather than
       compile it as a call to a node applied to quantified variables *)
    ( if not (is_inlinable || is_uf_callable) && NI.Set.mem id info.functions
      then
        let args_vars =
          List.fold_left
            (fun acc e -> A.SI.union acc (AH.vars_without_node_call_ids e))
            A.SI.empty
            args
        in
        match
          List.find_opt
            (fun (_, q, _) -> A.SI.mem q args_vars)
            info.quantified_variables
        with
        | Some (_, q, _) -> raise (Quantified_call_not_callable (pos, q, id))
        | None -> () ) ;
    let info, vmap, quant_arg_constraints, gids0 =
      if is_inlinable || is_uf_callable then
        (* Only generate variables if the call can be inlined or compiled to
           an application of the functional symbol of the callee *)
        let args_vars =
          List.fold_left
            (fun acc e -> A.SI.union acc (AH.vars_without_node_call_ids e))
            A.SI.empty
            args
        in
        let ind_vars = List.map 
          (fun (v, (_, _, ind_ty, _)) -> (Lib.dummy_pos, v, ind_ty))
          (StringMap.bindings info.inductive_variables)
        in
        (* The index variable of an array equation is not a quantified
           variable of the transition system: a call applied to one is
           compiled as it always was, one instance per equation *)
        let vars =
          if is_uf_callable then info.quantified_variables
          else info.quantified_variables @ ind_vars
        in
        List.fold_left
          (fun (info, vmap, constraints, gids) (pos_v, v, ty) ->
            if A.SI.mem v args_vars then
              let nexpr, id, base_ty, cs, gids' =
                mk_quant_arg_constant info pos_v (A.Ident (pos_v, v)) ty
              in
              let info =
                let ctx = Ctx.add_ty info.context id base_ty in
                { info with context = ctx }
              in
              (info, (v, nexpr) :: vmap, cs @ constraints, union gids gids')
            else
              (info, vmap, constraints, gids)
          )
          (info, [], [], (empty ()))
          vars
      else
        (info, [], [], empty())
    in
    let handle_call ?(inlined=false) vmap args =
      let flags = NI.Map.find id info.node_is_input_const in
      let cond = A.Const (Lib.dummy_pos, A.True) in
      let restart =  A.Const (Lib.dummy_pos, A.False) in
      (* An inlined call keeps a node instance whose arguments have the enclosing
         quantifiers replaced by free constants. The inlined expansion already
         emitted the obligations, and the constants carry no information. *)
      let info =
        if vmap = [] then info
        else { info with emit_obligations = false }
      in
      (* The constraints of the types of the variables gate the instance (see
         [mk_quant_arg_constant]), and so do they the calls in its arguments,
         which are applied to the same constants. They are written in terms of
         the constants: a call in the arguments would close the variables with
         constants of its own, which the constraints would then not be on *)
      let info, gids0 =
        List.fold_left
          (fun (info, gids) c ->
            let c = AH.apply_subst_in_expr vmap c in
            let nc, gids', _ = normalize_expr info node_id map c in
            { info with
              call_context = (nc, c, info.pre_depth) :: info.call_context },
            union gids gids')
          (info, empty ())
          quant_arg_constraints
      in
      (* The instance a call in a decreases measure retains is an instance
         like any other, whose arguments are not part of the measure *)
      let info = { info with in_measure = false } in
      let nargs, gids1, warnings = normalize_list
        (fun (arg, is_const) -> abstract_node_arg ?guard:None false is_const info map arg)
        (combine_args_with_const info args flags)
      in
      let nexpr, call_name, gids2 =
        mk_fresh_call ~vmap ~inlined ~instance info id pos cond restart nargs None
      in
      let gids2 = 
        if NI.get_node_type id = NI.TypeAscription && args <> [] then
          let original_expr = List.hd args in
          { gids2 with type_ascription_exprs = NI.Map.add id original_expr gids2.type_ascription_exprs }
        else
          gids2
      in
      nexpr, call_name, union_list [gids0; gids1; gids2], warnings
    in
    (* Once a call is inlined, we inline the remaining calls in the body of
     * the inlined function as well. Otherwise, calls inside the inlined
     * function body may be duplicated. A check in LustreAstNormalizer ensures
     * all calls within an inlined function are inlinable.
     *)
    let call_context_has_quantified_vars =
      call_context_depends_on_quant_vars info
    in
    (* A call in a decreases measure must be inlined, since the measure is a
       term over the inputs of the function (see [normalize_contract]).
       Compiling it to an application of the functional symbol of the callee,
       as a call applied to quantified variables is, would put the application
       in the termination checks, which are evaluated in models where it has
       no value *)
    if info.in_measure && not is_inlinable then
      raise (Call_in_measure_not_supported (pos, id));
    let should_inline =
      is_inlinable &&
      (vmap <> [] || info.inlined_expr_ctx || info.in_measure
       || call_context_has_quantified_vars)
    in
    if should_inline
    then (
      assert (is_inlinable);
      let nargs, gids1, warnings1 = normalize_list
        (fun arg -> normalize_expr ?guard { info with value_context = [] } node_id map arg)
        args
      in
      let expr = get_inline_func_expr info.inlinable_funcs id nargs in
      (* The normalized arguments may refer to identifiers generated in the
         node (e.g., for an array constructor or a call), whose types the
         normalization of the body may need to infer *)
      let inlined_info =
        let ids =
          List.fold_left
            (fun acc e -> A.SI.union acc (AH.vars_without_node_call_ids e))
            A.SI.empty
            nargs
        in
        A.SI.fold
          (fun id acc ->
            if Ctx.member_ty acc.context id then acc
            else
              match HString.HStringHashtbl.find_opt generated_types id with
              | Some ty -> add_ty_to_info acc id (Lazy.force ty)
              | None -> acc)
          ids { info with inlined_expr_ctx = true }
      in
      let nexpr, gids2, warnings2 =
        normalize_expr ?guard inlined_info node_id map expr
      in
      if info.inlined_expr_ctx then
        nexpr, union_list [gids0; gids1; gids2], warnings1 @ warnings2
      else
        let args =
          List.map (fun a -> AH.apply_subst_in_expr vmap a) args
        in
        let _, _, gids3, warnings3 = handle_call ~inlined:true vmap args in
        nexpr, union_list [gids0; gids1; gids2; gids3],
        warnings1 @ warnings2 @ warnings3
    )
    else if vmap <> []
         || (is_uf_callable && call_context_has_quantified_vars) then (
      assert (is_uf_callable);
      (* The call is compiled to an application of the functional symbol of
         the callee, also when it is not applied to quantified variables but
         is made under a guard that depends on them: the application is
         defined by the body of the callee, where an instance of it would
         only unroll its recursive calls a bounded number of times. The guard
         of the instance (see [close_guard]) gates the obligations of the
         callee. The node instance is kept, with
         free constants in place of the quantified variables, so that the
         callee remains a subsystem of the caller and its functional symbol is
         declared (or defined).
         The arguments of the application are normalized like any other
         expression under the quantifier, since [LustreNodeGen] compiles them
         as they are (e.g., a call in an argument must be abstracted) *)
      let subst_args = List.map (fun a -> AH.apply_subst_in_expr vmap a) args in
      let _, inst_name, gids1, warnings1 =
        handle_call ~inlined:true vmap subst_args
      in
      let nargs, gids2, warnings2 = normalize_list
        (normalize_expr ?guard { info with value_context = [] } node_id map)
        args
      in
      let nexpr, gids3 = mk_fresh_qcall info id inst_name pos nargs in
      add_call_output_type info map node_id call nexpr;
      nexpr, union_list [gids0; gids1; gids2; gids3], warnings1 @ warnings2
    )
    else (
      let nexpr, _, gids, warnings = handle_call vmap args in
      add_call_output_type info map node_id call nexpr;
      nexpr, gids, warnings
    )
  | RestartEvery (pos, id, args, restart) as call ->
    let instance = call_instance_of_expr call in
    let flags = NI.Map.find id info.node_is_input_const in
    let cond = A.Const (dummy_pos, A.True) in
    let nrestart, gids1, warnings1 =
      if AH.expr_is_const restart then restart, empty (), []
      else
        (* The condition becomes the reset flag of the call instance, read at
           every instant, the initial one included *)
        abstract_expr ?guard ~def:(guard_relocated_expr (A.Bool pos)) true
          info node_id map restart
    in let nargs, gids2, warnings2 = normalize_list
      (fun (arg, is_const) -> abstract_node_arg ?guard:None false is_const info map arg)
      (combine_args_with_const info args flags)
    in
    let nexpr, _, gids3 =
      mk_fresh_call ~instance info id pos cond nrestart nargs None
    in
    add_call_output_type info map node_id call nexpr;
    let gids = union_list [gids1; gids2; gids3] in
    nexpr, gids, warnings1 @ warnings2
  (* ************************************************************************ *)
  (* Guarding and abstracting pres                                            *)
  (* ************************************************************************ *)
  | Arrow (pos, expr1, expr2) ->
    let nexpr1, gids1, warnings1 = normalize_expr ?guard info node_id map expr1 in
    let nexpr2, gids2, warnings2 = normalize_expr ?guard:(Some nexpr1) info node_id map expr2 in
    let gids = union gids1 gids2 in
    let warnings = warnings1 @ warnings2 in
    Arrow (pos, nexpr1, nexpr2), gids, warnings
  (* 'e1 fby e2' is 'e1 -> pre e2' *)
  | Fby (pos, expr1, expr2) ->
    normalize_expr ?guard info node_id map (A.Arrow (pos, expr1, A.Pre (pos, expr2)))
  (* 'pre' can only be pushed under an index access if the index has the same
     value at the previous instant, otherwise 'pre (a[i])' becomes '(pre a)[i]' *)
  | Pre (pos1, IndexAccess (pos2, expr1, expr2, kind))
    when index_is_time_invariant info expr2 -> (
    let size =
      if kind = A.Unknown then array_size_of info map node_id expr1 else None
    in
    match size with
    | Some size ->
      (* The access is evaluated at the previous instant, as without the
         rewriting, so its obligation is vacuous at the initial one (see
         [mk_array_bounds_obligation]), and the rewritten access, which is no
         longer user-written, makes none *)
      let expr = A.IndexAccess (pos2, Pre (pos1, expr1), expr2, A.Array) in
      let nexpr, gids1, warnings1 = normalize_expr ?guard info node_id map expr in
      let nidx = match nexpr with
        | A.IndexAccess (_, _, nidx, _) -> nidx
        | _ -> assert false
      in
      let gids2, warnings2 =
        mk_array_access_obligation ~previous:true info node_id map pos2 size
          expr2 nidx
      in
      nexpr, union gids1 gids2, warnings1 @ warnings2
    | None ->
      let expr = A.IndexAccess (pos2, Pre (pos1, expr1), expr2, kind) in
      normalize_expr ?guard info node_id map expr)
  | Pre (pos, expr) ->
    let ivars = info.inductive_variables in
    let force = expr_has_inductive_var ivars expr in
    let info = { info with pre_depth = info.pre_depth + 1 } in
    let nexpr, gids1, warnings1 = abstract_expr ?guard:None force info node_id map expr in
    (* The oracle stands for the local that abstracts [expr], below the index
       variables that index it in [nexpr] *)
    let ty = generalized_type pos ivars (infer_type info node_id expr) nexpr in
    let guard, gids2, warnings2, previously_guarded = match guard with
      | Some guard -> guard, empty (), [], true
      | None ->
        let guard, _, gids = mk_fresh_oracle ty nexpr in
        (* The local a match block binds its scrutinee to is read only in the
           branch that defines it, so the value it stutters with in a frame
           block is never observed *)
        let warnings = match expr with
          | A.Ident (_, id) when var_is_match_scrutinee id -> []
          | _ -> [mk_warning pos (UnguardedPreWarning (Pre (pos, expr)))]
        in
        guard, gids, warnings, false
    in
    let gids = union gids1 gids2 in
    let warnings = warnings1 @ warnings2 in
    if previously_guarded then
      let rec process_expr nexpr = 
        match nexpr with
        | A.IndexAccess (pos2, expr1, expr2, kind) ->
          A.IndexAccess (pos2, process_expr expr1, expr2, kind)
        | e -> Pre (pos, e)
      in 
      process_expr nexpr, gids, warnings
    else
      let rec process_expr nexpr = 
        match nexpr with
        | A.IndexAccess (pos2, expr1, expr2, kind) ->
          A.IndexAccess (pos2, process_expr expr1, expr2, kind)
        | e -> A.Arrow (pos, guard, Pre (pos, e))
      in 
      process_expr nexpr, gids, warnings
  (* ************************************************************************ *)
  (* Misc. abstractions                                                       *)
  (* ************************************************************************ *)
  | ArrayConstr (pos, expr, _) as e -> (
    (* Desugar v^N into a new array variable A, defined as A[j]=v. If v
       mentions index variables of the enclosing array equation, A is
       generalized over them, as in A[i][j]=v, and read as A[i] *)
    let base_expr, gids1, warnings =
      normalize_expr ?guard info node_id map expr
    in
    i := !i + 1;
    let prefix = HString.mk_hstring (string_of_int !i) in
    let name = HString.concat2 prefix (HString.mk_hstring "_array_ctor") in
    let ivars = info.inductive_variables in
    let eq_lhs, nexpr =
      generalize_to_array_expr ~indices:[generated_index_id]
        name ivars base_expr (A.Ident (pos, name))
    in
    let gids2 =
      let expr_type =
        generalized_type pos ivars (infer_type info node_id e) base_expr
      in
      add_generated_type name (Lazy.from_val expr_type);
      let locals = StringMap.singleton name expr_type in
      let equations =
        [(info.quantified_variables, info.contract_scope, eq_lhs, base_expr, None)]
      in
      { (empty ()) with locals; equations }
    in
    nexpr, union gids1 gids2, warnings
  )
  | GroupExpr (pos, ArrayExpr, expr_list) as expr ->
    let nexpr_list, gids1, warnings = normalize_list
      (normalize_expr ?guard:None info node_id map)
      expr_list
    in
    let nexpr = A.GroupExpr (pos, ArrayExpr, nexpr_list) in
    let nexpr, gids2 = abstract_array_literal info expr nexpr in
    nexpr, union gids1 gids2, warnings
  (* ************************************************************************ *)
  (* Variable renaming to ease handling contract scopes                       *)
  (* ************************************************************************ *)
  | Ident _ as e -> rename_id_expr info e, empty (), []
  (* 'last' is desugared away before normalization *)
  | Last _ as e -> e, empty (), []
  (* ************************************************************************ *)
  (* The remaining expr kinds are all just structurally recursive             *)
  (* ************************************************************************ *)
  | ModeRef _ as expr -> expr, empty (), []
  | StructUpdate (p1, EmptyMap (p2, None), [A.MapIndex (p3, e1)], Some e2) ->
    let kt = infer_type info node_id e1 in
    let vt = infer_type info node_id e2 in
    (* Use base types *)
    let kt = Chk.expand_type_syn_reftype_history info.context kt |> Result.get_ok in
    let vt = Chk.expand_type_syn_reftype_history info.context vt |> Result.get_ok in
    let expr = A.StructUpdate (p1, EmptyMap (p2, Some (kt, vt)), [A.MapIndex (p3, e1)], Some e2) in 
    normalize_expr ?guard info node_id map expr
  | StructUpdate (p1, EmptySet (p2, None), [A.SetIndex (p3, e)], None) ->
    let ty = infer_type info node_id e in
    (* Use base types *)
    let ty = Chk.expand_type_syn_reftype_history info.context ty |> Result.get_ok in
    let expr = A.StructUpdate (p1, EmptySet (p2, Some ty), [A.SetIndex (p3, e)], None) in 
    normalize_expr ?guard info node_id map expr
  | EmptyMap (_, None) | EmptySet (_, None) -> assert false 
  | EmptySet (pos, Some ty) -> 
    i := !i + 1;
    (* Use base types *)
    let ty = Chk.expand_type_syn_reftype_history info.context ty |> Result.get_ok in
    let ty, gids1, warnings = normalize_ty info None map ty in 
    let prefix = HString.mk_hstring (string_of_int !i) in
    let name = HString.concat2 prefix (HString.mk_hstring "_empty_set") in
    let gids2 = { (empty ()) with 
      empty_sets = [ name, ty ]; 
      locals = StringMap.singleton name (A.Set (pos, false, ty));
    } in
    let nexpr = A.Ident (pos, name) in 
    nexpr, union gids1 gids2, warnings 
  | EmptyMap (pos, Some (kt, vt)) -> 
    i := !i + 1;
    (* Use base types *)
    let kt = Chk.expand_type_syn_reftype_history info.context kt |> Result.get_ok in
    let vt = Chk.expand_type_syn_reftype_history info.context vt |> Result.get_ok in
    let kt, gids1, warnings1 = normalize_ty info None map kt in 
    let vt, gids2, warnings2 = normalize_ty info None map vt in 
    let prefix = HString.mk_hstring (string_of_int !i) in
    let name = HString.concat2 prefix (HString.mk_hstring "_empty_map") in
    let gids3 = { (empty ()) with 
      empty_maps = [ name, kt, vt ]; 
      locals = StringMap.singleton name (A.Map (pos, false, kt, vt));
    } in
    let nexpr = A.Ident (pos, name) in
    nexpr, union (union gids1 gids2) gids3, warnings1 @ warnings2
  | StructUpdate (pos, expr1, [A.MapIndex (_, expr2)], Some expr3) as expr ->
    (* Don't supply the guard when normalizing subexpressions, 
       because we need to generate oracle variables in initial step 
       if there are unguarded pres *)
    let nexpr1, gids1, _ = normalize_expr info node_id map expr1 in 
    let nexpr2, gids2, _ = normalize_expr info node_id map expr2 in 
    let nexpr3, gids3, _ = normalize_expr info node_id map expr3 in 
    (* Hacky: to generate correct user-facing warnings, we call normalize_expr 
       while supplying the guard, but ignore all other outputs *)
    let _, _, warnings1 = normalize_expr ?guard info node_id map expr1 in 
    let _, _, warnings2 = normalize_expr ?guard info node_id map expr2 in 
    let _, _, warnings3 = normalize_expr ?guard info node_id map expr3 in 
    i := !i + 1; 
    let prefix = HString.mk_hstring (string_of_int !i) in 
    let name1 = HString.concat2 prefix (HString.mk_hstring "_map_update") in 
    let name2 = HString.concat2 prefix (HString.mk_hstring "_idx") in 
    let inf, kt, vt = match infer_type info node_id expr with
    | A.Map (_, inf, kt, vt) -> inf, kt, vt
    | _ -> assert false
    in
    (* Use base types *)
    let kt = Chk.expand_type_syn_reftype_history info.context kt |> Result.get_ok in
    let vt = Chk.expand_type_syn_reftype_history info.context vt |> Result.get_ok in
    let gids4 = { (empty ()) with   
      map_element_updates = [ name1, nexpr1, nexpr2, nexpr3, name2, kt, vt ]; 
      locals = StringMap.add name2 kt (StringMap.singleton name1 (A.Map (pos, inf, kt, vt)));
    } in 
    let nexpr = A.Ident (pos, name1) in 
    let gids = List.fold_left union (empty ()) [gids1; gids2; gids3; gids4] in 
    nexpr, gids, warnings1 @ warnings2 @ warnings3 
    | StructUpdate (pos, expr1, [A.SetIndex (_, expr2)], None) as expr ->
    (* Don't supply the guard when normalizing subexpressions, 
       because we need to generate oracle variables in initial step 
       if there are unguarded pres *)
    let nexpr1, gids1, _ = normalize_expr info node_id map expr1 in 
    let nexpr2, gids2, _ = normalize_expr info node_id map expr2 in 
    (* Hacky: to generate correct user-facing warnings, we call normalize_expr 
       while supplying the guard, but ignore all other outputs *)
    let _, _, warnings1 = normalize_expr ?guard info node_id map expr1 in 
    let _, _, warnings2 = normalize_expr ?guard info node_id map expr2 in 
    i := !i + 1; 
    let prefix = HString.mk_hstring (string_of_int !i) in 
    let name1 = HString.concat2 prefix (HString.mk_hstring "_set_update") in 
    let name2 = HString.concat2 prefix (HString.mk_hstring "_idx") in 
    let inf, ty = match infer_type info node_id expr with
    | A.Set (_, inf, ty) -> inf, ty
    | _ -> assert false
    in
    (* Use base types *)
    let ty = Chk.expand_type_syn_reftype_history info.context ty |> Result.get_ok in
    let gids3 = { (empty ()) with   
      set_insertions = [ name1, nexpr1, nexpr2, name2, ty ]; 
      locals = StringMap.add name2 ty (StringMap.singleton name1 (A.Set (pos, inf, ty)));
    } in 
    let nexpr = A.Ident (pos, name1) in 
    let gids = List.fold_left union (empty ()) [gids1; gids2; gids3] in 
    nexpr, gids, warnings1 @ warnings2 

  | FieldProject (pos, expr, fld, pk) ->
    let selector_info = match pk with
      | A.Selector (A.UserWritten, adt_ty, ctor) ->
        let adt_info =
          match LDAT.adt_info_of_type info.context info.adt_map adt_ty with
          | Some adt_info -> adt_info
          | None -> assert false
        in
        Some (adt_info, adt_ty, ctor, selector_statically_guarded info adt_info ctor expr)
      | _ -> None
    in
    (* The scrutinee of a selector no guard establishes the constructor of is
       compiled into a tag-guarded projection whose other branch is an
       uninterpreted function of every component of the scrutinee. Left
       inline, a chain of such selectors on a nested ADT value replicates the
       scrutinee once per component at every level, and every occurrence of
       the chain replicates it all again. Abstracting the scrutinee into a
       fresh local (shared by every occurrence of the same expression) keeps
       each level linear in the size of the value. A scrutinee that mentions
       a quantified variable or an array index variable is left in place. *)
    let abstract_scrutinee =
      match selector_info with
      | Some (_, _, _, false) ->
        info.quantified_variables = []
        && not (expr_has_inductive_var info.inductive_variables expr)
      | _ -> false
    in
    let nexpr0, gids1, warnings = normalize_expr ?guard info node_id map expr in
    (* The scrutinee's type as instantiated here: the [adt_ty] the selector
       carries has no type argument for a polymorphic datatype *)
    let scrut_ty = lazy (infer_type info node_id expr) in
    let nexpr, gids1 =
      if not abstract_scrutinee || should_not_abstract info false nexpr0 then
        nexpr0, gids1
      else
        let local, gids2 =
          abstract_relocated info pos (Lazy.force scrut_ty) nexpr0
        in
        local, union gids1 gids2
    in
    (* A user-written selector accounts for its obligation here, once. The
       normalized projection is marked as generated so that re-normalizing this
       output cannot produce the obligation a second time; when a guard
       establishes its constructor it is a plain projection of the record. *)
    let npk, gids2 = match pk, selector_info with
      | A.Selector (A.UserWritten, _, _), Some (adt_info, adt_ty, ctor, guarded) ->
        let gids =
          if info.emit_obligations then
            mk_selector_obligation info node_id pos adt_info scrut_ty ctor
              nexpr expr
          else empty ()
        in
        let npk =
          if guarded then A.RecordField
          else A.Selector (A.Kind2Generated, adt_ty, ctor)
        in
        npk, gids
      | A.Selector (A.UserWritten, _, _), None -> assert false
      | (A.Selector (A.Kind2Generated, _, _) | A.RecordField), _ -> pk, empty ()
      (* Only reachable through the refinement type of a node input or output,
         whose predicate the type checker never rewrites; an ADT selector there
         is already unsupported, so treat this as a record projection *)
      | A.Unresolved, _ -> pk, empty ()
    in
    FieldProject (pos, nexpr, fld, npk), union gids1 gids2, warnings
  | Const _ as expr -> expr, empty (), []
  | UnaryOp (pos, op, expr) ->
    let nexpr, gids, warnings = normalize_expr ?guard info node_id map expr in
    UnaryOp (pos, op, nexpr), gids, warnings
  | Extract (pos, expr, ub, lb) ->
    let nexpr, gids, warnings = normalize_expr ?guard info node_id map expr in
    Extract (pos, nexpr, ub, lb), gids, warnings
  | BinaryOp (pos, AndThen, expr1, expr2) ->
    let e =
      let not_e1 = A.UnaryOp (pos, Not, expr1) in
      A.TernaryOp (pos, LazyIte, not_e1, A.Const (pos, A.False), expr2)
    in
    normalize_expr ?guard info node_id map e
  | BinaryOp (pos, OrElse, expr1, expr2) ->
    let e =
      A.TernaryOp (pos, LazyIte, expr1, A.Const (pos, A.True), expr2)
    in
    normalize_expr ?guard info node_id map e
  | BinaryOp (pos, LazyImpl, expr1, expr2) ->
    let e =
      let not_e1 = A.UnaryOp (pos, Not, expr1) in
      A.BinaryOp (pos, OrElse, not_e1, expr2)
    in
    normalize_expr ?guard info node_id map e
  | BinaryOp (pos, In Unknown, expr1, expr2) -> 
    let ty = get_expr_ty info map node_id expr2 in  
    let ty = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in 
    let expr = match ty with 
    | A.Map _ -> A.BinaryOp (pos, In Map, expr1, expr2) 
    | A.Set _ -> A.BinaryOp (pos, In Set, expr1, expr2) 
    | _ -> assert false
    in 
    normalize_expr ?guard info node_id map expr
  | BinaryOp (pos, ((Plus | Times | Minus) as op), expr1, expr2) ->
    let ty = infer_type info node_id expr1 in
    let ty = Chk.expand_type_syn_reftype_history info.context ty |> unwrap in (
    match ty, op with 
    | Set _, Plus -> 
      normalize_expr ?guard info node_id map (A.BinaryOp (pos, A.Union, expr1, expr2))
    | Set _, Times -> 
      normalize_expr ?guard info node_id map (A.BinaryOp (pos, A.Intersection, expr1, expr2))
    | Set _, Minus | Map _, Minus ->
      normalize_expr ?guard info node_id map (A.BinaryOp (pos, A.Difference, expr1, expr2))
    | _ ->  
      let nexpr1, gids1, warnings1 = normalize_expr ?guard info node_id map expr1 in
      let nexpr2, gids2, warnings2 = normalize_expr ?guard info node_id map expr2 in
      BinaryOp (pos, op, nexpr1, nexpr2), union gids1 gids2, warnings1 @ warnings2
    )
  | BinaryOp (pos, ((Union | Intersection | Difference) as op), expr1, expr2) ->
    (* Don't supply the guard when normalizing subexpressions, 
       because we need to generate oracle variables in initial step 
       if there are unguarded pres *)
    let nexpr1, gids1, _ = normalize_expr info node_id map expr1 in 
    let nexpr2, gids2, _ = normalize_expr info node_id map expr2 in 
    (* Hacky: to generate correct user-facing warnings, we call normalize_expr 
       while supplying the guard, but ignore all other outputs *)
    let _, _, warnings1 = normalize_expr ?guard info node_id map expr1 in 
    let _, _, warnings2 = normalize_expr ?guard info node_id map expr2 in 
    i := !i + 1; 
    let prefix = HString.mk_hstring (string_of_int !i) in 
    let name2 = HString.concat2 prefix (HString.mk_hstring "_idx") in 
    let ty1 =
      let ty = infer_type info node_id expr1 in
      match Chk.expand_type_syn_reftype_history info.context ty with
      | Ok ty -> ty
      | _ -> assert false
    in
    (match op, ty1 with
    | A.Difference, A.Map (_, inf, kt, vt) ->
      (* Map subtraction: remove from the map all keys contained in the set *)
      let name1 = HString.concat2 prefix (HString.mk_hstring "_map_subtraction") in
      let kt = Chk.expand_type_syn_reftype_history info.context kt |> Result.get_ok in
      let vt = Chk.expand_type_syn_reftype_history info.context vt |> Result.get_ok in
      let gids3 = { (empty ()) with
        map_subtractions = [ name1, nexpr1, nexpr2, name2, kt, vt ];
        locals = StringMap.add name2 kt (StringMap.singleton name1 (A.Map (pos, inf, kt, vt)));
      } in
      let nexpr = A.Ident (pos, name1) in
      let gids = List.fold_left union (empty ()) [gids1; gids2; gids3] in
      nexpr, gids, warnings1 @ warnings2
    | _ ->
      let name1 = HString.concat2 prefix (HString.mk_hstring "_set_binop") in
      let ty = match ty1 with Set (_, _, ty) -> ty | _ -> assert false in
      (* The result is possibly infinite as [Chk.set_binop_infinite] says *)
      let inf =
        let inf e =
          match
            Chk.expand_type_syn_reftype_history info.context
              (infer_type info node_id e)
          with
          | Ok (Set (_, inf, _)) -> inf
          | _ -> false
        in
        Chk.set_binop_infinite op (inf expr1) (inf expr2)
      in
      let gids3 = { (empty ()) with
        set_binops = [ name1, nexpr1, nexpr2, name2, op, ty ];
        locals = StringMap.add name2 ty (StringMap.singleton name1 (A.Set (pos, inf, ty)));
      } in
      let nexpr = A.Ident (pos, name1) in
      let gids = List.fold_left union (empty ()) [gids1; gids2; gids3] in
      nexpr, gids, warnings1 @ warnings2)
  (* The value of an operand of an eager Boolean connective only matters when
     the other operand does not decide the result, and the value of a branch
     of an eager conditional only when the branch is selected *)
  | BinaryOp (pos, (And | Or | Impl as op), expr1, expr2) ->
    let neg e = A.UnaryOp (AH.pos_of_expr e, Not, e) in
    let fact1, fact2 = match op with
      | And -> expr2, expr1
      | Or -> neg expr2, neg expr1
      | _ -> neg expr2, expr1
    in
    let nexpr1, gids1, warnings1 =
      normalize_expr ?guard (under_value_fact info fact1) node_id map expr1 in
    let nexpr2, gids2, warnings2 =
      normalize_expr ?guard (under_value_fact info fact2) node_id map expr2 in
    BinaryOp (pos, op, nexpr1, nexpr2), union gids1 gids2, warnings1 @ warnings2
  | BinaryOp (pos, op, expr1, expr2) ->
    let nexpr1, gids1, warnings1 = normalize_expr ?guard info node_id map expr1 in
    let nexpr2, gids2, warnings2 = normalize_expr ?guard info node_id map expr2 in
    BinaryOp (pos, op, nexpr1, nexpr2), union gids1 gids2, warnings1 @ warnings2
  | TernaryOp (pos, Ite, expr1, expr2, expr3) ->
    let nexpr1, gids1, warnings1= normalize_expr ?guard info node_id map expr1 in
    let neg_expr1 = A.UnaryOp (AH.pos_of_expr expr1, Not, expr1) in
    let nexpr2, gids2, warnings2 =
      normalize_expr ?guard (under_value_fact info expr1) node_id map expr2 in
    let nexpr3, gids3, warnings3 =
      normalize_expr ?guard (under_value_fact info neg_expr1) node_id map expr3 in
    let gids = union (union gids1 gids2) gids3 in
    let warnings = warnings1 @ warnings2 @ warnings3 in
    TernaryOp (pos, Ite, nexpr1, nexpr2, nexpr3), gids, warnings
  | TernaryOp (pos, LazyIte, expr1, expr2, expr3) ->
    let nexpr1, gids1, warnings1= normalize_expr ?guard info node_id map expr1 in
    let info2 = { info with
      call_context = (nexpr1, expr1, info.pre_depth) :: info.call_context }
    in
    let nexpr2, gids2, warnings2 = normalize_expr ?guard info2 node_id map expr2 in
    let neg_pos = AH.pos_of_expr expr1 in
    let info3 = { info with call_context =
      (A.UnaryOp (neg_pos, Not, nexpr1),
       process_for_display (A.UnaryOp (neg_pos, Not, expr1)),
       info.pre_depth)
      :: info.call_context }
    in
    let nexpr3, gids3, warnings3 = normalize_expr ?guard info3 node_id map expr3 in
    let gids = union (union gids1 gids2) gids3 in
    let warnings = warnings1 @ warnings2 @ warnings3 in
    TernaryOp (pos, LazyIte, nexpr1, nexpr2, nexpr3), gids, warnings
  | ConvOp (pos, op, expr) ->
    let nexpr, gids, warnings = normalize_expr ?guard info node_id map expr in
    ConvOp (pos, op, nexpr), gids, warnings
  | CompOp (pos, op, expr1, expr2) ->
    let nexpr1, gids1, warnings1 = normalize_expr ?guard info node_id map expr1 in
    let nexpr2, gids2, warnings2 = normalize_expr ?guard info node_id map expr2 in
    CompOp (pos, op, nexpr1, nexpr2), union gids1 gids2, warnings1 @ warnings2
  | TypeAscription _ -> assert false (* desugared earlier in pipeline *)
  | AnyOp _ -> assert false (* desugared earlier in pipeline *)
  | ChooseOp _ -> assert false (* desugared earlier in pipeline *)
  | RecordExpr (pos, id, ps, id_expr_list) ->
    let normalize' info map ?guard (id, expr) =
      let nexpr, gids, warnings = normalize_expr ?guard info node_id map expr in
      (id, nexpr), gids, warnings
    in 
    let nid_expr_list, gids, warnings = normalize_list 
      (normalize' ?guard info map)
      id_expr_list in
    RecordExpr (pos, id, ps, nid_expr_list), gids, warnings
  | GroupExpr (pos, kind, expr_list) ->
    let nexpr_list, gids, warnings = normalize_list
      (normalize_expr ?guard info node_id map)
      expr_list in
    GroupExpr (pos, kind, nexpr_list), gids, warnings
  | StructUpdate (pos, expr1, i, expr2) ->
    let i = 
      List.map (Chk.desugar_generic_index info.context node_id expr1) i 
      |> List.map unwrap 
    in
    if List.exists (fun idx -> match idx with | A.MapIndex _ | A.SetIndex _ -> true | _ -> false) i 
      (* The MapIndex and SetIndex cases are handled specially *)
      then normalize_expr ?guard info node_id map (StructUpdate (pos, expr1, i, expr2)) 
    else 
      (* An index expression is a subexpression like any other: it may hold a
         node call or a read that later passes require to have been abstracted *)
      let normalize_idx ?guard idx = match idx with
        | A.Index (p, e, k) ->
          let ne, gids1, warnings1 = normalize_expr ?guard info node_id map e in
          let gids2, warnings2 = match k, info.emit_obligations with
            (* Checked here as well, which saves inferring the type of the
               array when the obligations are not emitted *)
            | A.ArrayElem, true ->
              let size = match array_size_of info map node_id expr1 with
                | Some size -> size
                | None -> assert false
              in
              mk_array_access_obligation info node_id map p size e ne
            | _ -> empty (), []
          in
          A.Index (p, ne, k), union gids1 gids2, warnings1 @ warnings2
        | A.Label _ as idx -> idx, empty (), []
        (* Map and set updates take their own branches above, and generic
           indices are resolved by desugar_generic_index *)
        | (A.MapIndex _ | A.SetIndex _ | A.GenericIndex _) as idx ->
          idx, empty (), []
      in
      let nexpr1, gids1, warnings1 = normalize_expr ?guard info node_id map expr1 in
      let nexpr2, gids2, warnings2 = match expr2 with 
      | Some expr2 -> 
        let nexpr2, gids2, warnings2 = normalize_expr ?guard info node_id map expr2 in 
        Some nexpr2, gids2, warnings2
      | None -> None, empty (), [] 
      in
      let ni, gids3, warnings3 = normalize_list (normalize_idx ?guard) i in
      A.StructUpdate (pos, nexpr1, ni, nexpr2),
      List.fold_left union (empty ()) [gids1; gids2; gids3],
      warnings1 @ warnings2 @ warnings3
  | IndexAccess (pos, expr1, expr2, kind) ->
    let nexpr1, gids1, warnings1 = normalize_expr ?guard info node_id map expr1 in
    let nexpr2, gids2, warnings2 = normalize_expr ?guard info node_id map expr2 in
    (* An access is user-written while its kind is unresolved: the accesses
       Kind 2 generates, and the normalized ones, have a resolved kind, which
       their type need not be inferred for *)
    let kind', (gids3, warnings3) =
      match kind with
      | A.Unknown -> (
        match get_expr_ty info map node_id expr1 with
        | ArrayType (_, (_, size)) ->
          A.Array, mk_array_access_obligation info node_id map pos size expr2 nexpr2
        | Map _ -> Map, (empty (), [])
        | TupleType _ -> Tuple, (empty (), [])
        | _ -> assert false)
      | kind -> kind, (empty (), [])
    in
    IndexAccess (pos, nexpr1, nexpr2, kind'),
    union_list [gids1; gids2; gids3],
    warnings1 @ warnings2 @ warnings3
  | ArrayComprehension _ -> assert false (* desugared in lustreDesugarArrayComprehensions *)
  | Quantifier (pos, kind, vars, expr) ->
    let ctx =
      List.fold_left (fun ctx (_, i, ty) -> add_binder_to_context ctx i ty)
        info.context vars
    in
    let info = { 
      info with context = ctx;
        quantified_variables = info.quantified_variables @ vars }
    in
    (* [forall (k: T | Q(k)) P(k)] is [forall (k: T) Q(k) ==> P(k)], and
       [exists (k: T | Q(k)) P(k)] is [exists (k: T) Q(k) and then P(k)]: the
       constraints of the type of a variable are a lazy guard of the body, so
       that a call in the body is only made where they hold (see
       [exists_guard]). They are constant expressions, as below. Constraints
       that some value satisfies whatever the constants are left out, since
       they do not change the steps at which the call is made; [exists_guard]
       still binds the variable to them where other guards mention it *)
    let info =
      List.fold_left
        (fun info ((_, _, ty) as var) ->
          match mk_enum_reftype_constraints node_id info [var] with
          | Some _ when has_constant_free_value info ty -> info
          | None -> info
          | Some c ->
            { info with
              call_context = (c, c, info.pre_depth) :: info.call_context })
        info vars
    in
    let nexpr, gids, warnings = normalize_expr ?guard info node_id map expr in
    List.fold_left (fun acc ((p, id, ty) as var) ->
      (* Assume constraints are constant expressions, and thus,
           no normalization is required *)
      let c = mk_enum_reftype_constraints node_id info [var] in 
      match c, kind with
      | None, _ -> A.Quantifier (pos, kind, [var], acc)
      | Some c, A.Exists -> 
        let ty = Chk.expand_type_syn_reftype_history ctx ty |> unwrap in 
        A.Quantifier (pos, kind, [p, id, ty], A.BinaryOp (pos, A.And, c, acc))
      | Some c, A.Forall -> 
        let ty = Chk.expand_type_syn_reftype_history ctx ty |> unwrap in 
        A.Quantifier (pos, kind, [p, id, ty], A.BinaryOp (pos, A.Impl, c, acc))
    ) nexpr (List.rev vars), gids, warnings
  | A.ADTTerm (pos, ty_args, ctor, args) ->
    let nargs, gids, warnings =
      normalize_list (normalize_expr ?guard info node_id map) args
    in
    A.ADTTerm (pos, ty_args, ctor, nargs), gids, warnings
  | A.ADTTester (pos, e, c) ->
    let ne, gids, warnings = normalize_expr ?guard info node_id map e in
    A.ADTTester (pos, ne, c), gids, warnings
  | A.Match _ -> assert false
  (* A placeholder of an instantiated type takes the type's Lustre-level default,
     which canonical-form constraints on ADT values compare against *)
  | A.AbstractSymConst (pos, ty) as e ->
    (match LDAT.default_value info.context info.adt_map pos ty with
    | A.AbstractSymConst _ -> e, empty (), []
    | default -> normalize_expr ?guard info node_id map default)
  in
  fun expr ->
    match List.assq_opt expr !shared_index_free_calls with
    | None -> normalize expr
    | Some normalized ->
      let proj = info.local_group_projection in
      match List.assoc_opt proj !normalized with
      | Some nexpr -> nexpr, empty (), []
      | None ->
        let (nexpr, _, _) as res = normalize expr in
        normalized := (proj, nexpr) :: !normalized;
        res

(* [expr] with the node calls it makes in an array equation over [var]
   expanded into one instance per index (see [expand_node_call]), [count]
   being the size of the dimension [var] ranges over.

   A call under a lazy construct whose condition mentions [var], possibly in
   the operands of a call, is only made
   at the indices where the condition selects it, so the instances cannot be
   selected by an eager conditional below the construct, which would leave
   [var] in the condition the calls are made under. The construct is expanded
   as a whole instead, into one instance per index, where [var] is replaced
   with the index ([index]), and every call it makes is the instance for that
   index. A call in the condition that takes [var] is expanded into the
   selection of its instances over [var], which mentions [var] as well.

   So is a call whose operands make calls of their own: substituting the index
   into the call once its operands are expanded would rebuild the instances of
   those calls, which would lose their indices (see [expanded_call_instances]),
   and so would the properties lifted from them.

   A call whose operands do not mention [var] takes the same value at every
   index, so a single instance of it suffices (see #1755): outside of an
   expansion per index, it is left as is. So is it in each instance of an
   expansion per index ([guarded] being false), when its operands mention no
   index variable of the equation, and it is under no lazy construct of the
   expanded expression, whose condition may select it at some indices only.
   Every instance then holds the same call, which is normalized once (see
   [shared_index_free_calls]). *)
and expand_node_calls_in_place ?index ?(guarded = false) info node_id var count expr =
  let r = expand_node_calls_in_place ?index ~guarded info node_id var count in
  let rg = expand_node_calls_in_place ?index ~guarded:true info node_id var count in
  let vars e = AH.vars_without_node_call_ids e in
  let mentions_var e = A.SI.mem var (vars e) in
  (* Whether the call [call] is left as is, registered as shared by the
     instances of an expansion per index *)
  let index_free call =
    match index with
    | None -> not (mentions_var call)
    | Some _ ->
      not guarded
      && not (A.SI.exists (fun v -> StringMap.mem v info.inductive_variables) (vars call))
      && (if not (List.mem_assq call !shared_index_free_calls) then
            shared_index_free_calls := (call, ref []) :: !shared_index_free_calls;
          true)
  in
  (* The call [call], rebuilt as [call'] with its operands expanded: the
     instance for [index], or the selection of its instances over [var] *)
  let expand_call call call' =
    let instance = call_instance_of_expr call in
    match index with
    | Some k ->
      expanded_call_instances := (call', instance @ [k]) :: !expanded_call_instances;
      call'
    | None -> expand_node_call info (Some node_id) call' instance var count
  in
  match AH.lazy_construct expr with
  | Some (cond, guarded)
    when index = None
      && mentions_var cond
      && List.exists AH.expr_contains_call guarded ->
    expand_per_index info node_id var count expr
  | _ ->
  match expr with
  | BinaryOp (p, ((AndThen | OrElse | LazyImpl) as op), e1, e2) when index <> None ->
    A.BinaryOp (p, op, r e1, rg e2)
  | TernaryOp (p, LazyIte, e1, e2, e3) when index <> None ->
    A.TernaryOp (p, LazyIte, r e1, rg e2, rg e3)
  | A.Ident (p, v) when index <> None && HString.equal v var ->
    mk_index ~pos:p (Option.get index)
  | Quantifier (_, _, ids, _)
    when index <> None && List.exists (fun (_, i, _) -> HString.equal i var) ids ->
    expr
  | A.FieldProject (p, e, i, pk) -> A.FieldProject (p, r e, i, pk)
  | UnaryOp (p, op, e) -> A.UnaryOp (p, op, r e)
  | ConvOp (p, op, e) -> A.ConvOp (p, op, r e)
  | Quantifier (p, k, ids, e) -> A.Quantifier (p, k, ids, r e)
  | Pre (p, e) -> A.Pre (p, r e)
  | BinaryOp (p, op, e1, e2) -> A.BinaryOp (p, op, r e1, r e2)
  | CompOp (p, op, e1, e2) -> A.CompOp (p, op, r e1, r e2)
  | StructUpdate (p, e1, u, e2) ->
    (* An index expression may hold a node call of its own *)
    let u = List.map (function
      | A.Label _ as loi -> loi
      | A.Index (q, e, k) -> A.Index (q, r e, k)
      | A.MapIndex (q, e) -> A.MapIndex (q, r e)
      | A.SetIndex (q, e) -> A.SetIndex (q, r e)
      | A.GenericIndex (q, e) -> A.GenericIndex (q, r e))
      u
    in
    A.StructUpdate (p, r e1, u, Option.map r e2)
  | ArrayConstr (p, e1, e2) -> A.ArrayConstr (p, r e1, r e2)
  | IndexAccess (p, e1, e2, k) -> A.IndexAccess (p, r e1, r e2, k)
  | Arrow (p, e1, e2) -> A.Arrow (p, r e1, r e2)
  | Fby (p, e1, e2) -> A.Fby (p, r e1, r e2)
  | TypeAscription (p, e, ty) -> A.TypeAscription (p, r e, ty)
  | TernaryOp (p, op, e1, e2, e3) -> A.TernaryOp (p, op, r e1, r e2, r e3)
  | GroupExpr (p, ArrayExpr, expr_list) when index = None -> (
    let expr_list = List.map (fun e -> r e) expr_list in
    (* The elements of an array literal whose expansion selects an instance
       of an array type for each index of [var] (see [select_instance]), such
       as the array of the instances of a call over another index variable,
       would make the literal mention [var], which an array literal cannot.
       The literal is transposed instead: its element [j] at index [k] is the
       element [j] of the array of the instances for index [k], and the
       transposed literal is selected by [var]. An element that does not
       mention [var], which is left as is, is the same at every index. *)
    let instances_of e =
      match e with
      | A.IndexAccess (_, A.GroupExpr (_, ArrayExpr, es), A.Ident (_, v), A.Array)
        when HString.equal v var && List.length es = count ->
        Some (Some es)
      | e when not (mentions_var e) -> Some None
      | _ -> None
    in
    let instances = List.map instances_of expr_list in
    if count > 0
       && List.for_all Option.is_some instances
       && List.exists (fun i -> i <> Some None) instances
    then
      let columns =
        List.init count (fun k ->
          A.GroupExpr (p, ArrayExpr,
            List.map2
              (fun e i -> match i with Some (Some es) -> List.nth es k | _ -> e)
              expr_list instances))
      in
      A.IndexAccess (dpos, A.GroupExpr (dpos, ArrayExpr, columns), A.Ident (dpos, var), A.Array)
    else A.GroupExpr (p, ArrayExpr, expr_list)
  )
  | GroupExpr (p, k, expr_list) ->
    let expr_list = List.map (fun e -> r e) expr_list in
    A.GroupExpr (p, k, expr_list)
  | RecordExpr (p, n, ps, expr_list) ->
    let expr_list = List.map (fun (i, e) -> (i, r e)) expr_list in
    A.RecordExpr (p, n, ps, expr_list)
  | ADTTerm (p, ty_args, ctor, expr_list) ->
    A.ADTTerm (p, ty_args, ctor, List.map r expr_list)
  | ADTTester (p, e, ctor) -> A.ADTTester (p, r e, ctor)
  | Extract (p, e, ub, lb) -> A.Extract (p, r e, ub, lb)
  | (Call _ | RestartEvery _) as e when index_free e -> e
  | Call (_, _, _, expr_list) as e
    when index = None && List.exists AH.expr_contains_call expr_list ->
    expand_per_index info node_id var count e
  | RestartEvery (_, _, expr_list, c) as e
    when index = None && List.exists AH.expr_contains_call (c :: expr_list) ->
    expand_per_index info node_id var count e
  | Call (p, ty_args, n, expr_list) as e ->
    expand_call e (A.Call (p, ty_args, n, List.map r expr_list))
  | RestartEvery (p, id, expr_list, e) as e' ->
    expand_call e' (A.RestartEvery (p, id, List.map r expr_list, r e))
  | e -> e

(* [expr], a lazy construct whose condition mentions [var],
   or a call whose operands make calls, as a conditional over the indices of
   [var] selecting the instance of [expr] for each index (see
   [expand_node_calls_in_place]) *)
and expand_per_index info node_id var count expr =
  let ty = infer_type info (Some node_id) expr in
  select_instance info var count ty (fun k ->
    expand_node_calls_in_place ~index:k info node_id var count expr)

and normalize_ty ?(guard = None) ?(id = None) info node_id map ty = 
  match ty with 
  | A.RefinementType (p1, (p2, id2, ty2), expr) -> 
    let id' = match id with 
    | Some id -> id 
    | None -> mk_fresh_dummy_index () 
    in
    let expr = AH.substitute_naive id2 (A.Ident (p1, id')) expr in
    let info = match id with 
    | Some _ -> info
    | None -> add_ty_to_info info id' ty2
    in 
    let info, h_gids, expr = desugar_history info expr in
    let nexpr, gids, warnings = normalize_expr info node_id map expr in
    let gids1 = union h_gids gids in
    let gids2 = match id with 
    | Some _ -> empty () 
    | None -> { gids with locals = StringMap.singleton id' ty2 } 
    in
    A.RefinementType (p1, (p2, id', ty2), nexpr), union gids1 gids2, warnings
  | TupleType (p, tys) -> 
    let tys, gids, warnings = List.map (normalize_ty ~guard ~id info node_id map) tys |> Lib.split3 in
    let gids = List.fold_left union (empty ()) gids in 
    let warnings = List.concat warnings in
    TupleType (p, tys), gids, warnings 
  | GroupType (p, tys) ->
    let tys, gids, warnings = List.map (normalize_ty ~guard ~id info node_id map) tys |> Lib.split3 in
    let gids = List.fold_left union (empty ()) gids in 
    let warnings = List.concat warnings in
    GroupType (p, tys), gids, warnings 
  | RecordType (p, id, tis) -> 
    let tis, gids, warnings = List.map (fun (p, id, ty) -> 
      let ty, gids, warnings = normalize_ty ~guard ~id:(Some id) info node_id map ty in 
      (p, id, ty), gids, warnings 
    ) tis |> Lib.split3 in 
    let gids = List.fold_left union (empty ()) gids in 
    let warnings = List.concat warnings in
    RecordType (p, id, tis), gids, warnings 
  | ArrayType (p, (ty, len)) -> 
    let ty, gids1, warnings1 = normalize_ty ~guard ~id info node_id map ty in 
    let len, gids2, warnings2  = normalize_expr ?guard info node_id  map len in 
    ArrayType (p, (ty, len)), union gids1 gids2, warnings1 @ warnings2
  | TArr (p, ty1, ty2) ->
    let ty1, gids1, warnings1 = normalize_ty ~guard ~id info node_id map ty1 in 
    let ty2, gids2, warnings2 = normalize_ty ~guard ~id info node_id map ty2 in 
    TArr (p, ty1, ty2 ), union gids1 gids2, warnings1 @ warnings2 
  | Map (p, inf, kt, vt) -> 
    let kt, gids1, warnings1 = normalize_ty ~guard ~id info node_id map kt in 
    let vt, gids2, warnings2 = normalize_ty ~guard ~id info node_id map vt in 
    Map (p, inf, kt, vt), union gids1 gids2, warnings1 @ warnings2 
  | Set (p, inf, ty) -> 
    let ty, gids, warnings = normalize_ty ~guard ~id info node_id map ty in 
    Set (p, inf, ty), gids, warnings 
  | ADT (p, name, constructors) ->
    let constructors, gids, warnings = List.map (fun (cname, fields) ->
      let fields, gids, warnings = List.map (fun (fname, ty) ->
        let ty, gids, warnings = normalize_ty ~guard ~id info node_id map ty in
        (fname, ty), gids, warnings
      ) fields |> Lib.split3 in
      let gids = List.fold_left union (empty ()) gids in
      let warnings = List.concat warnings in
      (cname, fields), gids, warnings
    ) constructors |> Lib.split3 in
    let gids = List.fold_left union (empty ()) gids in
    let warnings = List.concat warnings in
    ADT (p, name, constructors), gids, warnings  
  | Int _ | History _ | Bool _ | Real _
  | UserType _ | AbstractType _
  | EnumType _ | SBitVector _ | UBitVector _ -> ty, empty (), []
