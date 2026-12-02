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

module A = LustreAst
module NI = NodeId
module Ctx = TypeCheckerContext
module Chk = LustreTypeChecker
module AH = LustreAstHelpers
module GI = GeneratedIdentifiers

type error_kind =
  (* A restart block, unlike a restart expression, cannot be left for the type
     checker to report the error *)
  | RestartUnknownVariable of HString.t
  | RestartQuantifiedVariable of HString.t
  | RestartPolymorphic
  | RestartMatchScrutinee
  | MatchScrutineeQuantifiedVariable of HString.t
  | MatchScrutineeQuantifier
  | MatchScrutineeInLocalDecl
  | MatchScrutineeUnsupported
  | TemporalBranchQuantifiedVariable of HString.t
  | RefinedConstructionBoundVariable of HString.t
  | RefinedConstructionNotConstant of string
  | RefinedConstructionUnderLazyGuard
  | RefinedConstructionTypeParameter
  | RefinedConstructionNodeVariable
  | RefinedConstructionUninferredTypeArgs

(* The matches whose scrutinee must be shared, as scrutinee_must_be_shared
   classifies them *)
let shared_scrutinee =
  "whose scrutinee calls a node or uses 'any', 'restart', or a temporal 'when' \
   branch"

let error_message = function
  | RestartUnknownVariable id ->
    "The variable '" ^ HString.string_of_hstring id
    ^ "' cannot be used in a restart block, as its type is not known (for \
       instance, it is bound by a pattern of an unknown constructor)"
  | RestartQuantifiedVariable id ->
    "Quantified variable '" ^ HString.string_of_hstring id
    ^ "' is not allowed under a restart"
  | RestartPolymorphic ->
    "A restart cannot apply to values of a type parameter"
  | RestartMatchScrutinee ->
    "A match block " ^ shared_scrutinee ^ " cannot appear under a restart"
  | MatchScrutineeQuantifiedVariable id ->
    "Quantified variable '" ^ HString.string_of_hstring id
    ^ "' is not allowed in a match " ^ shared_scrutinee
  | MatchScrutineeQuantifier ->
    "Quantifiers are not allowed in the arms of a match " ^ shared_scrutinee
  | MatchScrutineeInLocalDecl ->
    "A match " ^ shared_scrutinee
    ^ " cannot appear in the type of a local declaration"
  | MatchScrutineeUnsupported ->
    "A match " ^ shared_scrutinee ^ " is not supported here"
  | TemporalBranchQuantifiedVariable id ->
    "Quantified variable '" ^ HString.string_of_hstring id
    ^ "' is not allowed in a branch of a lazy construct that uses a \
       temporal operator"
  | RefinedConstructionBoundVariable v ->
    "Bound variable '" ^ HString.string_of_hstring v
    ^ "' is not allowed in a record or constructor expression whose field \
       types contain a refinement type"
  | RefinedConstructionNotConstant what ->
    "Illegal " ^ what
    ^ " in a record or constructor expression whose field types contain a \
       refinement type, where a constant expression is expected"
  | RefinedConstructionUnderLazyGuard ->
    "A record or constructor expression whose field types contain a \
     refinement type is not supported under a lazy guard, where a constant \
     expression is expected"
  | RefinedConstructionTypeParameter ->
    "A record or constructor expression whose field types contain a \
     refinement type is not supported where its type mentions a type \
     parameter of a type declaration"
  | RefinedConstructionNodeVariable ->
    "A record or constructor expression whose field types contain a \
     refinement type is not supported where it mentions a variable of the \
     enclosing node"
  | RefinedConstructionUninferredTypeArgs ->
    "A record or constructor expression whose field types contain a \
     refinement type is not supported where its type arguments are left out \
     and cannot be inferred"

type error = [
  | `LustreGenNodesError of Lib.position * error_kind
]

exception Gen_nodes_error of Lib.position * error_kind

(* Refusals reported only once the program is known to be well typed, since a
   type error is what usually prevents the rewrite. Most recent first. *)
let deferred_errors: (Lib.position * error_kind) list ref = ref []

(* The name each binder this pass renames had in the source, so that a message
   about one names the variable the user wrote *)
let renamed_binders: HString.t HString.HStringHashtbl.t =
  HString.HStringHashtbl.create 7

let source_name id =
  match HString.HStringHashtbl.find_opt renamed_binders id with
  | Some id -> id
  | None -> id

(* Leave a match that must be shared as it came in, and refuse the program
   unless type checking rejects it first *)
let defer_match_refusal pos =
  deferred_errors := (pos, MatchScrutineeUnsupported) :: !deferred_errors

(* Refuse a construction whose obligation has nowhere to go, unless type
   checking rejects the program first with a message of its own *)
let defer_construction_refusal pos v =
  deferred_errors :=
    (pos, RefinedConstructionBoundVariable (source_name v)) :: !deferred_errors

(* Refuse a construction that cannot be the definition of the constant that
   would carry its obligation. Deferred, so that an enclosing construct with a
   message of its own (an argument for a constant parameter, say) reports it. *)
let defer_not_constant_refusal pos what =
  deferred_errors := (pos, RefinedConstructionNotConstant what) :: !deferred_errors

(* Refuse a construction under a lazy guard: the obligation a constant carries
   is made at every instant, where the guard holds or not *)
let defer_lazy_guard_refusal pos =
  deferred_errors := (pos, RefinedConstructionUnderLazyGuard) :: !deferred_errors

(* Refuse a construction whose type mentions a type parameter of the type
   declaration it is in: a global constant cannot be polymorphic, and a type
   declaration has no body to hold a variable *)
let defer_type_parameter_refusal pos =
  deferred_errors := (pos, RefinedConstructionTypeParameter) :: !deferred_errors

(* Refuse a construction whose obligation would be carried by a local of the
   enclosing node: a local is checked over the states that node reaches, and
   the honest obligation is over every value its variables may take *)
let defer_node_variable_refusal pos =
  deferred_errors := (pos, RefinedConstructionNodeVariable) :: !deferred_errors

(* Refuse a construction whose type arguments are left out and which the types
   of its fields do not determine: the type the obligation is made over is not
   known. Deferred, since the expression is then one type checking rejects. *)
let defer_uninferred_ty_args_refusal pos =
  deferred_errors := (pos, RefinedConstructionUninferredTypeArgs) :: !deferred_errors

let inserted_ascription_infix = ".subtype_"

(* The line and column of a position, without the surrounding brackets *)
let pos_suffix pos =
  let pos = Lib.string_of_t Lib.pp_print_line_and_column pos in
  String.sub pos 1 (String.length pos - 2)

let mk_fresh_fn_name: ?inserted:bool -> Lib.position -> NI.t -> NI.node_type -> NI.t = 
fun ?(inserted = false) pos node_name node_type -> 
  let pos = pos_suffix pos |> HString.mk_hstring in
  let name = match node_type with
  | Any -> HString.mk_hstring ".any_"
  | Choose -> HString.mk_hstring ".choose_"
  | TypeAscription ->
    (* Ascriptions inserted by Kind 2 are reported as subtype obligations *)
    HString.mk_hstring
      (if inserted then inserted_ascription_infix else ".type_ascription_")
  | ClockedExpr -> HString.mk_hstring ".clocked_expr_"
  | Restarted -> HString.mk_hstring ".restart_"
  | Matched -> HString.mk_hstring ".match_"
  | _ -> assert false
  in
  let name = HString.concat2 name pos |> HString.concat2 (NI.get_name node_name)  in
  NI.mk_node_id ~node_type ~user_name:name name

(* The name of the parameter a generated match node takes its scrutinee as. One
   match per position, so the position makes the name unique. *)
let mk_fresh_scrutinee_param: Lib.position -> HString.t =
fun pos -> HString.mk_hstring (".scrut_" ^ pos_suffix pos)

(* Module state used to guarantee newly created identifiers are unique *)
let i = ref 0

(* The name of the local a match block binds its scrutinee to. The leading
   numeric segment keeps it apart from any user-written identifier. *)
let mk_fresh_scrutinee_local: unit -> HString.t =
fun () ->
  i := !i + 1;
  HString.mk_hstring (string_of_int !i ^ "_" ^ GI.match_scrutinee)

(* The name of the constant that holds the obligation of a construction met
   where an ascription is not allowed. The leading numeric segment keeps it
   apart from any user-written identifier; source names the declaration the
   construction comes from, where that declaration becomes a node of its own. *)
let mk_fresh_const_check: HString.t option -> HString.t =
fun source ->
  i := !i + 1;
  let name = string_of_int !i ^ "_" ^ GI.const_subtype_check in
  HString.mk_hstring (match source with
    | None -> name
    | Some id -> name ^ "_" ^ HString.string_of_hstring id)

let is_user_ascription node_id =
  NI.get_node_type node_id = NI.TypeAscription &&
  let name = NI.get_name node_id |> HString.string_of_hstring in
  let n = String.length name and m = String.length inserted_ascription_infix in
  let rec has_infix i =
    i + m <= n
    && (String.sub name i m = inserted_ascription_infix || has_infix (i + 1))
  in
  not (has_infix 0)

(* Not every identifier occurring in an expression or a type denotes a variable
   that a generated node must take as an argument. Global constants are in
   scope everywhere, and nullary ADT constructors are parsed as identifiers
   even though they denote values. *)
let node_arguments: Ctx.tc_context -> HString.t list -> HString.t list =
fun ctx ids ->
  List.filter (fun i ->
    match Ctx.lookup_const ctx i with
    | Some (_, _, Ctx.Global) -> false
    | _ -> Ctx.lookup_constructor ctx i |> Option.is_none
  ) ids

(* The variables [ids], together with the variables their types mention, such
   as a constant input that is the size of an array. A node generated over the
   variables needs all of them as arguments, so that the types of its inputs
   are well formed. *)
let with_type_vars: Ctx.tc_context -> Ctx.SI.t -> Ctx.SI.t =
fun ctx ids ->
  let rec close acc = function
    | [] -> acc
    | i :: rest when Ctx.SI.mem i acc -> close acc rest
    | i :: rest ->
      let mentioned = match Ctx.lookup_ty ctx i with
        | Some ty -> AH.vars_of_type (Ctx.expand_type_syn ctx ty) |> Ctx.SI.elements
        | None -> []
      in
      close (Ctx.SI.add i acc) (mentioned @ rest)
  in
  close Ctx.SI.empty (Ctx.SI.elements ids)

(* Resolve a match arm before the nodes its body needs are generated, returning
   the arm's pattern, a substitution to apply to its body, and the context the
   body is processed in.

   The arm's variables are bound to the types of the constructor fields they
   stand for, as they are when the arm is type checked later; a variable that
   shadows a global constant is also renamed apart.  Without this a variable
   whose name is a constant's would be taken for that constant, and a node
   generated from the arm body would read the constant instead of the field. *)
(* What this pass could learn about a match scrutinee's type. Illtyped means
   type inference failed in this pass's context, which may lack declarations
   the later pass has; Unknown means inference could not run here at all. *)
type scrutinee = Known of A.lustre_type | Illtyped | Unknown

let resolve_arm: Ctx.tc_context -> scrutinee -> A.pattern
  -> Ctx.tc_context * A.pattern * (HString.t * A.expr) list =
fun ctx scrut pat ->
  (* Only a global constant is renamed away: it is in scope everywhere, so it
     is the one thing a generated node cannot take a parameter for. A binder
     may not share a constructor's name at all, so none is renamed for that. A
     variable of the enclosing node keeps its name, which a match block's own
     shadowing check still reports. *)
  let is_global_const id =
    match Ctx.lookup_const ctx id with
    | Some (_, _, Ctx.Global) -> true
    | Some (_, _, (Ctx.Input | Ctx.Output | Ctx.Local | Ctx.Ghost)) | None -> false
  in
  (* A binder may not share any constructor's name, so the variable patterns
     that bind are exactly those whose name is not a constructor *)
  let renamed =
    AH.pat_bound_vars_with_pos pat
    |> List.filter (fun (id, _) ->
         Ctx.lookup_constructor ctx id |> Option.is_none && is_global_const id)
    |> List.sort_uniq (fun (i, _) (j, _) -> HString.compare i j)
    |> List.map (fun (id, ipos) -> (id, ipos, AH.fresh_bound_ident id))
  in
  List.iter
    (fun (id, _, fresh) -> HString.HStringHashtbl.replace renamed_binders fresh id)
    renamed;
  let pat =
    List.fold_left (fun pat (id, _, fresh) -> AH.rename_pat_var id fresh pat)
      pat renamed
  in
  (* Fall back on the constructors the pattern itself names when the scrutinee
     cannot supply the field types. The types are then the ones the datatype
     declares, so a polymorphic datatype's remain in terms of its type
     parameters, but every variable of the pattern is bound. *)
  let rec bind_from_pattern ctx = function
    | A.VarPat _ -> ctx
    | A.Pat (_, ctor, sub_pats) ->
      match Ctx.lookup_constructor ctx ctor with
      | None -> ctx
      | Some (_, field_tys) ->
        if List.length field_tys <> List.length sub_pats then ctx
        else
          List.fold_left2 (fun ctx ty sub_pat ->
            match sub_pat with
            | A.VarPat (_, i) ->
              if Ctx.lookup_constructor ctx i |> Option.is_some then ctx
              else Ctx.add_ty (Ctx.remove_const ctx i) i ty
            | A.Pat _ -> bind_from_pattern ctx sub_pat
          ) ctx field_tys sub_pats
  in
  (* The scrutinee's type gives the field types instantiated, so it is preferred
     wherever it is available *)
  let ctx, rejected =
    match scrut with
    | Known scrut_ty ->
      (match Chk.bind_pattern_ty ctx scrut_ty pat with
      | Ok (ctx, _) -> ctx, false
      | Error _ -> bind_from_pattern ctx pat, true)
    | Illtyped -> bind_from_pattern ctx pat, true
    | Unknown -> bind_from_pattern ctx pat, false
  in
  (* A binder of a pattern the later pass rejects keeps its own name if nothing
     could type it: renaming it apart would leave the abstractions below unable
     to stand in for an arm body that mentions it, and the program is reported as
     an error either way. The rename is kept when the scrutinee's type is merely
     unknown, since the program may well be sound and reading the shadowed
     constant would prove the wrong thing. *)
  let pat, subst =
    List.fold_left (fun (pat, subst) (id, ipos, fresh) ->
      if rejected && Ctx.lookup_ty ctx fresh |> Option.is_none then
        (AH.rename_pat_var fresh id pat, subst)
      else (pat, (id, A.Ident (ipos, fresh)) :: subst)
    ) (pat, []) renamed
  in
  (ctx, pat, subst)

(* What can be learnt about a match scrutinee's type before the nodes its own
   subexpressions need are generated. *)
let scrutinee_type: Ctx.tc_context -> NI.t -> A.expr -> scrutinee =
fun ctx node_name scrut ->
  match scrut with
  (* An any/choose operator carries its binder's declared type. Type inference
     only runs on these once they are desugared, so read the type off the
     syntax instead. *)
  | A.AnyOp (_, (_, _, ty), _) | A.ChooseOp (_, (_, _, ty), _) -> Known ty
  | _ ->
    (match Chk.infer_type_expr ctx (Some node_name) scrut with
    | Ok (ty, _, _) -> Known ty
    | Error _ -> Illtyped
    (* A pass this expression is not desugared for yet raised, which says
       nothing about whether the program is well typed *)
    | exception _ -> Unknown)

(* A type without the constraint of a refinement type. The output of a
   generated node carries this: the constraint is already checked where the
   value is defined, or on the variable it defines. *)
let base_type ctx ty =
  match Chk.expand_type_syn_reftype_history ctx ty with
  | Ok ty -> ty
  | Error _ -> ty

(* Add the signatures of generated node and function declarations to a context,
   so that the type of a call to one can be inferred. Best-effort: a signature
   that cannot be built here (e.g. because its types still contain operators that
   are desugared below) is simply skipped, and the error, if any, is reported by
   the later type-checking pass. *)
let add_node_sigs: Ctx.tc_context -> A.declaration list -> Ctx.tc_context =
fun ctx decls ->
  let add ctx pos node_decl is_func =
    try
      (* A signature is only read here to infer the type of a call to it, and
         this pass takes the base type of that, so the refinements of its types
         are dropped: one holding a call this pass has yet to desugar would
         otherwise cost the whole signature. *)
      let id, ext, opac, params, inputs, outputs, locals, items, contract =
        node_decl
      in
      let inputs =
        List.map (fun (p, i, ty, c, k) -> p, i, base_type ctx ty, c, k) inputs
      in
      let outputs =
        List.map (fun (p, i, ty, c) -> p, i, base_type ctx ty, c) outputs
      in
      let node_decl =
        id, ext, opac, params, inputs, outputs, locals, items, contract
      in
      match Chk.tc_ctx_of_node_decl pos ctx node_decl is_func with
      | Ok (_, ctx, _) -> Some ctx
      | Error _ -> None
    with _ -> None
  in
  (* A signature may mention nodes declared in any order, so the skipped ones
     are retried until a pass adds nothing *)
  let rec add_all ctx decls =
    let ctx, skipped = List.fold_left (fun (ctx, skipped) decl ->
      let added = match decl with
        | A.NodeDecl (span, node_decl) -> add ctx span.A.start_pos node_decl false
        | A.FuncDecl (span, node_decl, _) -> add ctx span.A.start_pos node_decl true
        | A.TypeDecl _ | A.ConstDecl _ | A.ContractNodeDecl _ | A.NodeParamInst _ -> Some ctx
      in
      match added with
      | Some ctx -> ctx, skipped
      | None -> ctx, decl :: skipped
    ) (ctx, []) decls in
    if List.length skipped < List.length decls then add_all ctx (List.rev skipped)
    else ctx
  in
  add_all ctx decls

(* The type a scrutinee that must be shared is bound at. A scrutinee this pass
   rewrote is typed in its rewritten form when its original form has no type of
   its own (a restart only has one once it is a call), with the signatures
   generated for it at hand. *)
let shared_scrutinee_type:
  Ctx.tc_context -> NI.t -> A.declaration list -> scrutinee -> A.expr -> scrutinee =
fun ctx node_name gen_decls scrut_ty desugared_scrut ->
  match scrut_ty with
  | Known _ -> scrut_ty
  | Illtyped | Unknown ->
    scrutinee_type (add_node_sigs ctx gen_decls) node_name desugared_scrut

(* What abstracting an expression into a call to a fresh internal node gives:
   the call and the declarations of the node and of the nodes its types need,
   or why the expression could not be abstracted *)
type abstraction =
  | Abstracted of A.expr * A.declaration list
  (* A free variable of the expression whose type is not known here *)
  | UnknownVariable of HString.t
  (* The type of the expression cannot be inferred here *)
  | Untyped

(* Map the expressions of a node item, including the guards of its blocks, with
   the variables the item binds around each one: the variables of a match
   pattern *)
let rec map_node_item_exprs f ni =
  let r = map_node_item_exprs f in
  let f_eq = function
    | A.Equation (pos, l, e) -> A.Equation (pos, l, f Ctx.SI.empty e)
    | A.Assert (pos, e) -> A.Assert (pos, f Ctx.SI.empty e)
  in
  match ni with
  | A.Body eq -> A.Body (f_eq eq)
  | A.IfBlock (pos, c, l1, l2) ->
    A.IfBlock (pos, f Ctx.SI.empty c, List.map r l1, List.map r l2)
  | A.WhenBlock (pos, c, l1, l2) ->
    A.WhenBlock (pos, f Ctx.SI.empty c, List.map r l1, List.map r l2)
  | A.MatchBlock (pos, e, arms, ty) ->
    let arms = List.map (fun (pat, items) ->
      let bound = AH.pat_bound_vars_with_pos pat |> List.map fst |> Ctx.SI.of_list in
      let f' b e = f (Ctx.SI.union b bound) e in
      (pat, List.map (map_node_item_exprs f') items)) arms
    in
    A.MatchBlock (pos, f Ctx.SI.empty e, arms, ty)
  | A.RestartBlock (pos, l, c) -> A.RestartBlock (pos, List.map r l, f Ctx.SI.empty c)
  | A.FrameBlock (pos, vars, nes, nis) ->
    A.FrameBlock (pos, vars, List.map f_eq nes, List.map r nis)
  | A.AnnotProperty (pos, name, e, k) ->
    let k = match k with A.Provided g -> A.Provided (f Ctx.SI.empty g) | k -> k in
    A.AnnotProperty (pos, name, f Ctx.SI.empty e, k)
  | A.AnnotMain _ | A.Auto _ -> ni

(* The expressions of node items, with the variables bound around each one *)
let exprs_of_node_items items =
  let found = ref [] in
  List.iter (fun ni ->
    ignore (map_node_item_exprs (fun bound e -> found := (e, bound) :: !found; e) ni)
  ) items;
  List.rev !found

(* The variables whose values the node items use, other than the ones they
   bind themselves *)
let used_vars_of_node_items items =
  List.fold_left (fun acc (e, bound) ->
    Ctx.SI.union acc (Ctx.SI.diff (AH.vars_without_node_call_ids e) bound)
  ) Ctx.SI.empty (exprs_of_node_items items)

(* Whether a callee is known to be a function or a constructor *)
let is_stateless_callee ctx id =
  (Ctx.member_node ctx id && not (Ctx.node_id_is_node ctx id))
  || Option.is_some (Ctx.lookup_constructor ctx (NI.get_name id))

(* A restart only resets state. An expression has none when it has no temporal
   operator and calls only functions and constructors: a call to anything else,
   a node generated by this pass included, is taken to have state *)
let has_state ctx e =
  Option.is_some (AH.has_pre_or_arrow e)
  || NI.Set.exists (fun id -> not (is_stateless_callee ctx id)) (AH.calls_of_expr e)

(* The condition of a restart whose body has no state can be dropped, provided
   it calls nothing, since the obligations of a call (the assumptions of its
   contract, say) must still be checked, and it is well typed, since the type
   checker would not see it any more *)
let droppable_condition ctx node_name r =
  NI.Set.is_empty (AH.calls_of_expr r)
  && (match Chk.infer_type_expr ctx (Some node_name) r with
      | Ok (ty, _, _) ->
        (match Ctx.expand_type_syn ctx ty with A.Bool _ -> true | _ -> false)
      | Error _ | exception _ -> false)

(* Desugaring a match copies its scrutinee into every constructor tester and
   field projection, and each copy of a node call is a separate instance of it:
   the copies can then disagree on which constructor the value has. Such a
   scrutinee must be evaluated once and shared. A call this pass generates is
   classified by the kind of its identifier, since its signature may not have
   reached the context yet. A type ascription is a passthrough, and a function
   call a single UF application, so their copies agree; the expression an
   ascription wraps stays in the scrutinee and is classified on its own. A
   callee the context does not hold is assumed to need sharing: sharing one
   that did not need it only abstracts the match. *)
let scrutinee_must_be_shared ctx e =
  AH.calls_of_expr e |> NI.Set.exists (fun id ->
    match NI.get_node_type id with
    | Any | ClockedExpr | Restarted | Matched -> true
    | Choose | TypeAscription | Contract | Environment | Type
    | DefinedConstant | FreeConstant -> false
    | Component -> not (is_stateless_callee ctx id))

(* Whether the type of a local declaration is being desugared: dependency
   analysis does not look there, so a node generated for it is taken as top level. *)
let in_local_decl: bool ref = ref false

(* The type parameters of each node and the types of its parameters, as its
   declaration writes them. The typing context keeps the latter without the
   refinements that yield the obligations of the arguments, so they are read
   from the declarations. *)
let param_tys: (HString.t list * A.lustre_type list) NI.Map.t ref = ref NI.Map.empty

(* Run a function with the types of a node's local declarations in scope *)
let with_local_decls f =
  let saved = !in_local_decl in
  in_local_decl := true;
  Fun.protect ~finally:(fun () -> in_local_decl := saved) f

(* Abstract the ascription (e : ty) into a call to a fresh node whose output
   has type ty, so that ty yields proof obligations on e *)
let mk_type_ascription: ?inserted:bool -> Ctx.tc_context -> NI.t -> Lib.position -> A.expr -> A.lustre_type -> A.expr * A.declaration =
fun ?(inserted = false) ctx node_name pos e ty ->
    let span = { A.start_pos = pos; A.end_pos = pos; } in
    let node_id = mk_fresh_fn_name ~inserted pos node_name TypeAscription in
    let ip_id = HString.mk_hstring Lib.StringValues.type_ascription_input_name in 
    let op_id = HString.mk_hstring Lib.StringValues.type_ascription_output_name in
    let ip = pos, ip_id, ty, A.ClockTrue, false in
    let mono = Chk.expand_type_syn_reftype_history ctx ty |> Result.get_ok in
    let op = pos, op_id, mono, A.ClockTrue in
    let eq = A.Body (A.Equation (pos, A.StructDef (pos, [A.SingleIdent (pos, op_id)]), A.Ident (pos, ip_id))) in
    (* The generated function might be polymorphic, so we find all the needed type variables *)
    let ty_params = 
      Ctx.SI.union (Ctx.ty_vars_of_type ctx node_name ty) 
                   (Ctx.ty_vars_of_expr ctx node_name e)
      |> Ctx.SI.elements
    in 
    let ty_args = List.map (fun id -> A.UserType (pos, [], id)) ty_params in
    let ty = Ctx.expand_type_syn ctx ty in
    let inputs = AH.vars_of_type ty |> Ctx.SI.elements |> node_arguments ctx in
    let inputs_call = List.map (fun str -> A.Ident (pos, str)) inputs in
    let inputs = List.map (fun input -> (pos, input, Ctx.lookup_ty ctx input, A.ClockTrue)) inputs in
    let inputs = List.map (fun (p, inp, opt, cl) -> match opt with 
      | Some ty -> 
        let is_const = match Ctx.lookup_const ctx inp with | Some _ -> true | None -> false in
        p, inp, ty, cl, is_const 
      | None -> assert false
    ) inputs in
    let decl =
        A.NodeDecl (span, (node_id, false, Transparent, ty_params, ip :: inputs, [op], [], [eq], None)) 
    in 
    A.Call (pos, ty_args, node_id, e :: inputs_call), decl

(* The type of a record or constructor expression e of type name, when the
   types of its fields, instantiated with the type arguments, contain a refinement.
   e must not contain generated calls, as their nodes are not in the context yet. *)
let refined_construction_type: Ctx.tc_context -> NI.t option -> A.expr -> A.ident -> A.lustre_type list -> A.lustre_type list -> A.lustre_type option =
fun ctx nname e name ty_args field_tys ->
  let pos = AH.pos_of_expr e in
  let ty_vars = Ctx.lookup_ty_ty_vars ctx name |> Option.value ~default:[] in
  let field_tys = match ty_args with
    | [] -> Some field_tys
    | _ :: _ ->
      if List.length ty_vars = List.length ty_args then
        let sigma = List.combine ty_vars ty_args in
        Some (List.map (AH.apply_type_subst_in_type sigma) field_tys)
      else None
  in
  match field_tys with
  | None -> None
  | Some field_tys ->
    if not (List.exists (Ctx.type_contains_ref ctx) field_tys) then None
    else match ty_args, ty_vars with
    | _ :: _, _ | [], [] -> Some (A.UserType (pos, ty_args, name))
    | [], _ :: _ ->
      (* The type arguments left out are inferred from the fields, which is
         what type checking does with them. A construction of either form
         comes back as it went in, so only a failure is left over, and the
         construction is refused rather than left unchecked. *)
      match Chk.infer_type_expr ctx nname e with
      | Ok (_, A.RecordExpr (_, _, inferred, _), _) -> Some (A.UserType (pos, inferred, name))
      | Ok (ty, A.ADTTerm _, _) -> Some ty
      | Ok _ | Error _ -> defer_uninferred_ty_args_refusal pos; None

(* What carries the obligation of one construction: a constant where its value
   is constant, a variable defined by an equation where it is not *)
type carrier = Constant | Variable

(* The constructions met where an ascription is not allowed, each with what
   carries its obligation and the type whose refinement must be checked on its
   field values. Collected while a declaration is desugared and drained by the
   caller, which knows the scope the carriers belong to. *)
let hoisted_carriers: (carrier * Lib.position * A.expr * A.lustre_type) list ref = ref []

(* One construction is reached more than once when the type it occurs in is
   desugared again (for a generated node's own signature, or for the body of
   the node whose signature holds it), so one obligation is kept per position
   and type. Two obligations at one position whose types differ are different
   checks, and both are kept. *)
let dedup_hoisted hoisted =
  List.fold_left (fun acc ((_, pos, _, ty) as h) ->
    if List.exists (fun (_, p, _, t) -> Lib.equal_pos p pos && t = ty) acc then acc
    else acc @ [h]
  ) [] hoisted

(* Run the given function and return, besides its result, the constants it
   hoisted. The caller deduplicates, where it combines the lists of the scopes
   it drains. *)
let collecting_hoisted f =
  let saved = !hoisted_carriers in
  hoisted_carriers := [];
  let drain () =
    let hoisted = List.rev !hoisted_carriers in
    hoisted_carriers := saved;
    hoisted
  in
  match f () with
  | r -> let hoisted = drain () in (r, hoisted)
  | exception e -> ignore (drain ()); raise e

(* Record that the obligation of the construction e of type ty is to be carried
   by a fresh declaration. The declaration mentions both e and ty, so a variable
   bound inside either refuses the construction. A constant carries the
   obligation where the value is constant; where it is not, which a measure and
   a refinement predicate allow, a variable defined by an equation does, and
   variable_ok says whether the scope being desugared has somewhere to put one. *)
let hoist_construction ~binders ~guarded ~variable_ok ctx e ty =
  let vars =
    Ctx.SI.union
      (AH.vars_without_node_call_ids e)
      (AH.vars_of_type (Ctx.expand_type_syn ctx ty))
    |> Ctx.SI.elements |> node_arguments ctx
  in
  match List.find_opt (fun v -> Ctx.SI.mem v binders) vars with
  | Some v -> defer_construction_refusal (AH.pos_of_expr e) v
  | None ->
    let hoist carrier =
      hoisted_carriers := (carrier, AH.pos_of_expr e, e, ty) :: !hoisted_carriers
    in
    if List.for_all (fun v -> Option.is_some (Ctx.lookup_const ctx v)) vars then
      match Chk.non_constant_subexpr ctx e with
      | Some (pos, what) -> defer_not_constant_refusal pos what
      | None ->
        if guarded then defer_lazy_guard_refusal (AH.pos_of_expr e)
        else hoist Constant
    else if not variable_ok then ()
    else if guarded then defer_lazy_guard_refusal (AH.pos_of_expr e)
    else hoist Variable

(* The declaration of the constant that carries one hoisted obligation. Its
   position is the construction's, so the obligation is reported there. *)
let const_check_decl ?source (pos, e, ty) =
  A.TypedConst (pos, mk_fresh_const_check source, e, ty)

(* The declaration of the ghost variable that carries one hoisted obligation
   whose value is not constant. Its definition is made where it is declared,
   after the contract is desugared, so the construction in it takes no
   ascription and the declared type is the only obligation. *)
let var_check_decl pos ty = (pos, mk_fresh_const_check None, ty)

(* A type with its synonyms expanded and the refinements wrapping it removed *)
let rec base_ty ctx ty = match Ctx.expand_type_syn ctx ty with
  | A.RefinementType (_, (_, _, ty), _) -> base_ty ctx ty
  | ty -> ty

(* Whether an obligation of ty1 makes the same demands on a value as one of
   ty2: the refinements wrapping a type are checked over the whole value, so
   they cover what a refinement over its base covers *)
let same_obligations ctx ty1 ty2 =
  match AH.syn_type_equal None (base_ty ctx ty1) (base_ty ctx ty2) with
  | Ok equal -> equal
  | Error () -> false

(* The record or constructor expression e is, when the name it constructs
   resolves: the expression the type arguments left out are inferred from, the
   name of the type whose field refinements must be checked, its type arguments
   as written, and its field types. A call without type arguments to a
   constructor's name is a constructor application, before type checking
   resolves it. *)
let construction_parts ctx e =
  match e with
  | A.RecordExpr (_, name, ty_args, _) -> (
    match Ctx.lookup_ty_syn ctx name [] with
    | Some (A.RecordType (_, _, fields)) ->
      Some (e, name, ty_args, List.map (fun (_, _, ty) -> ty) fields)
    | Some _ | None -> None
  )
  | A.ADTTerm (_, ty_args, ctor, _) -> (
    match Ctx.lookup_constructor ctx ctor with
    | Some (name, field_tys) -> Some (e, name, ty_args, field_tys)
    | None -> None
  )
  | A.Call (pos, [], id, args) -> (
    match Ctx.lookup_constructor ctx (NI.get_name id) with
    | Some (name, field_tys) ->
      Some (A.ADTTerm (pos, [], NI.get_name id, args), name, [], field_tys)
    | None -> None
  )
  | A.Call (_, _ :: _, _, _)
  | A.Ident _ | ModeRef _ | Const _ | Last _ | EmptyMap _ | EmptySet _
  | AbstractSymConst _ | FieldProject _ | UnaryOp _ | ConvOp _ | Extract _
  | Pre _ | ADTTester _ | BinaryOp _ | CompOp _ | Arrow _ | Fby _ | Restart _
  | ArrayConstr _ | IndexAccess _ | TernaryOp _ | AnyOp _ | ChooseOp _
  | TypeAscription _ | GroupExpr _ | StructUpdate _ | Quantifier _
  | ArrayComprehension _ | RestartEvery _ | Match _ -> None

(* Where the value of a subexpression goes in the value of the expression
   holding it *)
type covered_position =
  | Field of HString.t      (* a field of a record *)
  | Arg of HString.t * int  (* an argument of a constructor *)
  | Component of int        (* a component of a tuple *)
  | Element                 (* an element of an array, a set or a map *)
  | Same                    (* the whole value, as a set union keeps it *)

(* The declared type of a position whose value becomes part of a value of ty.
   An obligation of ty is made over the whole value, so it covers a
   construction there as well. None where ty holds no such position, or where
   a type that drops the refinements of the value covers it. *)
let covered_ty ctx ty position =
  match base_ty ctx ty, position with
  | A.RecordType (_, _, tis), Field f ->
    List.find_opt (fun (_, g, _) -> HString.equal f g) tis
    |> Option.map (fun (_, _, ty) -> ty)
  | ADT (_, _, ctors), Arg (ctor, i) ->
    List.find_opt (fun (c, _) -> HString.equal c ctor) ctors
    |> Option.map snd
    |> Fun.flip Option.bind (fun flds -> List.nth_opt flds i)
    |> Option.map snd
  | TupleType (_, tys), Component i -> List.nth_opt tys i
  | (ArrayType (_, (ty, _)) | Set (_, ty) | Map (_, _, ty)), Element -> Some ty
  | Set _, Same -> Some ty
  | _, _ -> None

(* A component that an update replaces, and that is then no part of the value
   the update makes. Two indices are told apart only when both are constant. *)
type updated_component =
  | AtIndex of int option
  | AtField of HString.t

(* Whether one of the components the updates met so far replace may be this one *)
let replaced dead c =
  List.exists (fun d -> match c, d with
    | AtIndex (Some i), AtIndex (Some j) -> i = j
    | AtIndex _, AtIndex _ -> true
    | AtField f, AtField g -> HString.equal f g
    | AtIndex _, AtField _ | AtField _, AtIndex _ -> false
  ) dead

(* The component an update of a value of type ty writes, and the position its
   new value takes in that value. An identifier index names a field when the
   value is a record, and a key or an index otherwise; a component of a tuple
   has a type of its own, so an index must be known to reach it. None where no
   single component is named, as for a set insertion. *)
let updated_at ctx ty idx =
  let at_index k =
    let n = AH.get_const_num_value k in
    match base_ty ctx ty, n with
    | A.TupleType _, Some i -> Some (AtIndex n, Component i)
    | A.TupleType _, None -> None
    | _, _ -> Some (AtIndex n, Element)
  in
  match idx with
  | A.Label (_, f) -> Some (AtField f, Field f)
  | Index (_, k, _) | MapIndex (_, k) -> at_index k
  | GenericIndex (_, k) -> (
    match base_ty ctx ty, k with
    | A.RecordType _, A.Ident (_, f) -> Some (AtField f, Field f)
    | _, _ -> at_index k
  )
  | SetIndex _ -> None

(* The positions of the constructions in e whose obligation an obligation of
   the type ty already makes: e is the whole value a declaration of type ty
   covers, and each step goes to a position whose value becomes part of that
   value. Taking a value apart, or replacing the part a position names, stops
   the descent. *)
let rec covered_constructions ctx nname ty e =
  let under position e = match covered_ty ctx ty position with
    | Some ty -> covered_constructions ctx nname ty e
    | None -> []
  in
  (* A construction demanding what an obligation of ty demands needs no
     obligation of its own, and neither do the values of its fields *)
  let construction positions =
    match construction_parts ctx e with
    | Some (orig, name, ty_args, field_tys) -> (
      match refined_construction_type ctx nname orig name ty_args field_tys with
      | Some cty when same_obligations ctx ty cty ->
        AH.pos_of_expr e :: List.concat_map (fun (p, fe) -> under p fe) positions
      | Some _ | None -> []
    )
    | None -> []
  in
  match e with
  | A.RecordExpr (_, _, _, flds) ->
    construction (List.map (fun (f, fe) -> Field f, fe) flds)
  | ADTTerm (_, _, ctor, args) ->
    construction (List.mapi (fun i a -> Arg (ctor, i), a) args)
  | Call (_, _, id, args) ->
    construction (List.mapi (fun i a -> Arg (NI.get_name id, i), a) args)
  | GroupExpr (_, ArrayExpr, es) -> List.concat_map (under Element) es
  | GroupExpr (_, TupleExpr, es) ->
    List.concat (List.mapi (fun i e -> under (Component i) e) es)
  (* Every element of the array is a copy of the value, so an obligation of ty
     covers it; an empty array holds none of it *)
  | ArrayConstr (_, e, len) -> (
    match AH.get_const_num_value len with
    | Some n when n > 0 -> under Element e
    | Some _ | None -> []
  )
  | BinaryOp (_, Plus, e1, e2) -> under Same e1 @ under Same e2
  | StructUpdate (_, e1, idx, e2) -> (
    match idx, e2 with
    (* An insertion replaces nothing, so the whole set it extends is kept *)
    | [A.SetIndex (_, el)], None -> under Same e1 @ under Element el
    | [idx], Some v -> (
      match updated_at ctx ty idx with
      | Some (c, position) ->
        under position v @ covered_in_collection ctx nname ty [c] e1
      | None -> []
    )
    | _, _ -> []
  )
  | BinaryOp _ | GroupExpr (_, ExprList, _)
  | Ident _ | ModeRef _ | Const _ | Last _ | EmptyMap _ | EmptySet _
  | AbstractSymConst _ | FieldProject _ | UnaryOp _ | ConvOp _ | Extract _
  | Pre _ | ADTTester _ | CompOp _ | Arrow _ | Fby _ | Restart _
  | IndexAccess _ | TernaryOp _ | AnyOp _ | ChooseOp _ | TypeAscription _
  | Quantifier _ | ArrayComprehension _ | RestartEvery _ | Match _ -> []

(* The positions of the constructions in the collection that an update of type
   ty extends: every component of it is part of the value the update makes,
   but the ones the updates in dead replace, which keep an obligation of their
   own. The collection itself is no such value, one of its components being
   replaced, so its own position is not covered. *)
and covered_in_collection ctx nname ty dead e =
  let kept c position e =
    if replaced dead c then []
    else
      match covered_ty ctx ty position with
      | Some ty -> covered_constructions ctx nname ty e
      | None -> []
  in
  match e with
  | A.GroupExpr (_, ArrayExpr, es) ->
    List.concat (List.mapi (fun i el -> kept (AtIndex (Some i)) Element el) es)
  | GroupExpr (_, TupleExpr, es) ->
    List.concat (List.mapi (fun i el -> kept (AtIndex (Some i)) (Component i) el) es)
  | RecordExpr (_, _, _, flds) ->
    List.concat_map (fun (f, fe) -> kept (AtField f) (Field f) fe) flds
  | StructUpdate (_, e1, idx, e2) -> (
    match idx, e2 with
    | [idx], Some v -> (
      match updated_at ctx ty idx with
      | Some (c, position) ->
        kept c position v @ covered_in_collection ctx nname ty (c :: dead) e1
      | None -> []
    )
    | _, _ -> []
  )
  | GroupExpr (_, ExprList, _) | ADTTerm _ | Call _ | BinaryOp _
  | Ident _ | ModeRef _ | Const _ | Last _ | EmptyMap _ | EmptySet _
  | AbstractSymConst _ | FieldProject _ | UnaryOp _ | ConvOp _ | Extract _
  | Pre _ | ADTTester _ | CompOp _ | Arrow _ | Fby _ | Restart _
  | ArrayConstr _ | IndexAccess _ | TernaryOp _ | AnyOp _ | ChooseOp _
  | TypeAscription _ | Quantifier _ | ArrayComprehension _ | RestartEvery _
  | Match _ -> []

(* Record that the obligation of a construction met where an ascription is not
   allowed is to be carried by a fresh constant, unless an obligation of a type
   a declaration covers it with already makes the same demands. Shared by the
   node and the global walks, which must agree on what is checked and refused. *)
let hoist_refined_construction ?(covered = []) ~binders ~guarded ~variable_ok ctx nname orig e name ty_args field_tys =
  let pos = AH.pos_of_expr e in
  if List.exists (Lib.equal_pos pos) covered then ()
  else
    match refined_construction_type ctx nname orig name ty_args field_tys with
    | Some ty -> hoist_construction ~binders ~guarded ~variable_ok ctx e ty
    | None -> ()

(* Wrap a record or constructor expression in an inserted ascription to its
   type when its field types contain a refinement, so that the refinement is
   checked on the field values. Where an ascription is not allowed (a constant
   expression is expected), the obligation is carried by a fresh constant of
   that type instead. The generated node takes the variables of the type as
   arguments, so a type mentioning a quantified or index variable (or a
   variable whose type is unknown here) takes no ascription. *)
let ascribe_construction ?covered ~insert ~bound ~binders ~guarded ctx node_name orig e name ty_args field_tys gen_nodes =
  if not insert then (
    (* A node or a contract has somewhere to put the equation of a variable *)
    hoist_refined_construction ?covered ~binders ~guarded ~variable_ok:true
      ctx (Some node_name) orig e name ty_args field_tys;
    e, gen_nodes
  )
  else
    match refined_construction_type ctx (Some node_name) orig name ty_args field_tys with
    | Some ty ->
      let ty_vars = AH.vars_of_type (Ctx.expand_type_syn ctx ty) in
      let unknown = node_arguments ctx (Ctx.SI.elements ty_vars) |> List.exists (fun v ->
        Ctx.SI.mem v bound || Option.is_none (Ctx.lookup_ty ctx v))
      in
      if unknown then e, gen_nodes
      else
        let call, decl =
          mk_type_ascription ~inserted:true ctx node_name (AH.pos_of_expr e) e ty
        in
        call, decl :: gen_nodes
    | None -> e, gen_nodes

(* Every subexpression of a constant expression is constant, so none of its
   constructions can be ascribed: each has its obligation hoisted. The binders
   met on the way are recorded, since a construction mentioning one is refused. *)
let rec hoist_in_const_expr: ?bound:Ctx.SI.t -> ?covered:Lib.position list -> ?guarded:bool -> Ctx.tc_context -> NI.t option -> A.expr -> unit =
fun ?(bound = Ctx.SI.empty) ?(covered = []) ?(guarded = false) ctx nname e ->
  let r = hoist_in_const_expr ~bound ~covered ~guarded ctx nname in
  (* Under a lazy guard, where the obligation of a constant would be made even
     where the guard does not hold *)
  let r_guarded = hoist_in_const_expr ~bound ~covered ~guarded:true ctx nname in
  let r_ty = hoist_in_const_type ~bound ctx nname in
  (* A binder shadows a constant of the same name, which is why it is removed
     from the context as well as recorded *)
  let under_binders ?(guarded = guarded) ids body =
    hoist_in_const_expr ~bound:(Ctx.SI.union bound (Ctx.SI.of_list ids)) ~covered
      ~guarded
      (List.fold_left (fun ctx id -> Ctx.remove_const ctx id) ctx ids) nname body
  in
  let construction () =
    match construction_parts ctx e with
    | Some (orig, name, ty_args, field_tys) ->
      (* A constant definition and a global type declaration have nowhere to
         put the equation of a variable, and need none: their constructions
         are constant expressions *)
      hoist_refined_construction ~covered ~binders:bound ~guarded
        ~variable_ok:false ctx nname orig e name ty_args field_tys
    | None -> ()
  in
  match e with
  | A.RecordExpr (_, _, ty_args, flds) ->
    construction ();
    List.iter r_ty ty_args; List.iter (fun (_, e) -> r e) flds
  | ADTTerm (_, ty_args, _, args) ->
    construction ();
    List.iter r_ty ty_args; List.iter r args
  | Call (_, ty_args, _, args) ->
    construction ();
    List.iter r_ty ty_args; List.iter r args
  | Ident _ | ModeRef _ | Const _ | Last _
  | EmptyMap (_, None) | EmptySet (_, None) -> ()
  | EmptyMap (_, Some (kt, vt)) -> r_ty kt; r_ty vt
  | EmptySet (_, Some ty) | AbstractSymConst (_, ty) -> r_ty ty
  | FieldProject (_, e, _, _) | UnaryOp (_, _, e) | ConvOp (_, _, e)
  | Extract (_, e, _, _) | Pre (_, e) | ADTTester (_, e, _) -> r e
  (* The right operand of a lazy Boolean operator and the branches of a
     when-then-else are evaluated only where the guard says so *)
  | BinaryOp (_, (AndThen | OrElse | LazyImpl), e1, e2) -> r e1; r_guarded e2
  | TernaryOp (_, LazyIte, e1, e2, e3) -> r e1; r_guarded e2; r_guarded e3
  | BinaryOp (_, _, e1, e2) | CompOp (_, _, e1, e2) | Arrow (_, e1, e2)
  | Fby (_, e1, e2) | Restart (_, e1, e2) | ArrayConstr (_, e1, e2)
  | IndexAccess (_, e1, e2, _) -> r e1; r e2
  | TernaryOp (_, _, e1, e2, e3) -> r e1; r e2; r e3
  | AnyOp (_, (_, id, ty), e) | ChooseOp (_, (_, id, ty), e) ->
    r_ty ty; under_binders [id] e
  | TypeAscription (_, e, ty) -> r_ty ty; r e
  | GroupExpr (_, _, es) -> List.iter r es
  | StructUpdate (_, e1, idx, e2) ->
    r e1;
    List.iter (function
      | A.Label _ -> ()
      | A.Index (_, e, _) | A.MapIndex (_, e) | A.SetIndex (_, e)
      | A.GenericIndex (_, e) -> r e) idx;
    Option.iter r e2
  | Quantifier (_, _, tis, e) ->
    List.iter (fun (_, _, ty) -> r_ty ty) tis;
    under_binders (List.map (fun (_, id, _) -> id) tis) e
  | ArrayComprehension (_, bs, e) ->
    List.iter (fun (_, _, n) -> r n) bs;
    under_binders (List.map (fun (_, id, _) -> id) bs) e
  | RestartEvery (_, _, es, e) -> List.iter r es; r e
  | Match (_, e, arms, ty_opt) ->
    r e; Option.iter r_ty ty_opt;
    (* An arm is evaluated only where the scrutinee matches its pattern *)
    List.iter (fun (pat, arm_e) ->
      under_binders ~guarded:true
        (AH.pat_bound_vars_with_pos pat |> List.map fst) arm_e
    ) arms

(* An array's length is a constant expression; a refinement's predicate is not,
   but takes no ascription either. A type synonym is not followed, its own
   declaration is visited. *)
and hoist_in_const_type: ?bound:Ctx.SI.t -> Ctx.tc_context -> NI.t option -> A.lustre_type -> unit =
fun ?(bound = Ctx.SI.empty) ctx nname ty ->
  let r = hoist_in_const_type ~bound ctx nname in
  match ty with
  | A.Bool _ | Int _ | Real _ | SBitVector _ | UBitVector _
  | AbstractType _ | EnumType _ | History _ -> ()
  | UserType (_, ty_args, _) -> List.iter r ty_args
  | TupleType (_, tys) | GroupType (_, tys) -> List.iter r tys
  | RecordType (_, _, tis) -> List.iter (fun (_, _, ty) -> r ty) tis
  | ArrayType (_, (ty, len)) -> r ty; hoist_in_const_expr ~bound ctx nname len
  | TArr (_, ty1, ty2) | Map (_, ty1, ty2) -> r ty1; r ty2
  | Set (_, ty) -> r ty
  | RefinementType (_, (_, id, ty), e) ->
    r ty;
    hoist_in_const_expr ~bound:(Ctx.SI.add id bound) (Ctx.remove_const ctx id) nname e
  | ADT (_, _, ctors) ->
    List.iter (fun (_, flds) -> List.iter (fun (_, ty) -> r ty) flds) ctors

let union_all = List.fold_left Ctx.SI.union Ctx.SI.empty

(* The type names a type mentions as written, type arguments and the types in
   the expressions it holds included. A synonym is not followed: what matters
   is the names a declaration of this type spells out, which must be in scope
   where the declaration goes. *)
let rec ty_names_of_type ty =
  let r = ty_names_of_type in
  match ty with
  | A.UserType (_, ty_args, id) -> Ctx.SI.add id (union_all (List.map r ty_args))
  | AbstractType (_, id) -> Ctx.SI.singleton id
  | Bool _ | Int _ | Real _ | SBitVector _ | UBitVector _
  | EnumType _ | History _ -> Ctx.SI.empty
  | TupleType (_, tys) | GroupType (_, tys) -> union_all (List.map r tys)
  | RecordType (_, _, tis) -> union_all (List.map (fun (_, _, ty) -> r ty) tis)
  | ArrayType (_, (ty, len)) -> Ctx.SI.union (r ty) (ty_names_of_expr len)
  | TArr (_, ty1, ty2) | Map (_, ty1, ty2) -> Ctx.SI.union (r ty1) (r ty2)
  | Set (_, ty) -> r ty
  | RefinementType (_, (_, _, ty), e) -> Ctx.SI.union (r ty) (ty_names_of_expr e)
  | ADT (_, _, ctors) ->
    union_all (List.map (fun (_, flds) ->
      union_all (List.map (fun (_, ty) -> r ty) flds)) ctors)

(* The type names an expression mentions, through the type arguments of its
   constructions and calls and the types annotating it *)
and ty_names_of_expr e =
  let r = ty_names_of_expr in
  let r_ty = ty_names_of_type in
  match e with
  | A.Ident _ | ModeRef _ | Const _ | Last _
  | EmptyMap (_, None) | EmptySet (_, None) -> Ctx.SI.empty
  | EmptyMap (_, Some (kt, vt)) -> Ctx.SI.union (r_ty kt) (r_ty vt)
  | EmptySet (_, Some ty) | AbstractSymConst (_, ty) -> r_ty ty
  | FieldProject (_, e, _, proj) -> (
    match proj with
    | A.Unresolved | RecordField -> r e
    | Selector (_, ty, _) -> Ctx.SI.union (r_ty ty) (r e)
  )
  | UnaryOp (_, _, e) | ConvOp (_, _, e)
  | Extract (_, e, _, _) | Pre (_, e) | ADTTester (_, e, _) -> r e
  | BinaryOp (_, _, e1, e2) | CompOp (_, _, e1, e2) | Arrow (_, e1, e2)
  | Fby (_, e1, e2) | Restart (_, e1, e2) | ArrayConstr (_, e1, e2)
  | IndexAccess (_, e1, e2, _) -> Ctx.SI.union (r e1) (r e2)
  | TernaryOp (_, _, e1, e2, e3) -> union_all [r e1; r e2; r e3]
  | AnyOp (_, (_, _, ty), e) | ChooseOp (_, (_, _, ty), e)
  | TypeAscription (_, e, ty) -> Ctx.SI.union (r_ty ty) (r e)
  | GroupExpr (_, _, es) -> union_all (List.map r es)
  | StructUpdate (_, e1, idx, e2) ->
    union_all (r e1 :: Option.fold ~none:Ctx.SI.empty ~some:r e2
      :: List.map (function
        | A.Label _ -> Ctx.SI.empty
        | A.Index (_, e, _) | A.MapIndex (_, e) | A.SetIndex (_, e)
        | A.GenericIndex (_, e) -> r e) idx)
  | Quantifier (_, _, tis, e) ->
    union_all (r e :: List.map (fun (_, _, ty) -> r_ty ty) tis)
  | ArrayComprehension (_, bs, e) ->
    union_all (r e :: List.map (fun (_, _, n) -> r n) bs)
  | RestartEvery (_, _, es, e) -> union_all (r e :: List.map r es)
  | RecordExpr (_, _, ty_args, flds) ->
    union_all (List.map r_ty ty_args @ List.map (fun (_, e) -> r e) flds)
  | ADTTerm (_, ty_args, _, args) | Call (_, ty_args, _, args) ->
    union_all (List.map r_ty ty_args @ List.map r args)
  | Match (_, e, arms, ty_opt) ->
    union_all (r e :: Option.fold ~none:Ctx.SI.empty ~some:r_ty ty_opt
      :: List.map (fun (_, arm_e) -> r arm_e) arms)

let rec desugar_type: ?bound:Ctx.SI.t -> Ctx.tc_context -> NI.t -> NI.t list -> A.lustre_type -> A.lustre_type * A.declaration list =
fun ?(bound = Ctx.SI.empty) ctx node_name fun_ids ty -> 
  let r = desugar_type ~bound ctx node_name fun_ids in 
  match ty with 
  | Int _ | Bool _ | Real _ | SBitVector _ | UBitVector _ 
  | EnumType _ | AbstractType _ 
  | UserType _ | History _ -> ty, [] 
  | Map (p, kt, vt) -> 
    let kt, gen_nodes1 = r kt in 
    let vt, gen_nodes2 = r vt in
    Map (p, kt, vt), gen_nodes1 @ gen_nodes2
  | Set (p, ty) ->
    let ty, gen_nodes = r ty in
    Set (p, ty), gen_nodes  
  | ArrayType (p, (ty, len)) ->
    let ty, gen_nodes1 = r ty in
    let len, gen_nodes2 = desugar_expr ~insert:false ~bound ctx node_name fun_ids len in
    ArrayType (p, (ty, len)), gen_nodes1 @ gen_nodes2
  | TArr (p, ty1, ty2) ->
    let ty1, gen_nodes1 = r ty1 in
    let ty2, gen_nodes2 = r ty2 in
    TArr (p, ty1, ty2), gen_nodes1 @ gen_nodes2
  | GroupType (p, tys) ->
    let tys, gen_nodes = List.map r tys |> List.split in
    GroupType (p, tys), List.flatten gen_nodes 
  | TupleType (p, tys) ->
    let tys, gen_nodes = List.map r tys |> List.split in
    TupleType (p, tys), List.flatten gen_nodes 
  | RecordType (p, id, tis) ->
    let tis, gen_nodes = List.map (fun (p, id, ty) -> let ty, d = r ty in (p, id, ty), d) tis |> List.split in
    RecordType (p, id, tis), List.flatten gen_nodes
  | RefinementType (p1, (p2, id, ty), e) ->
    let ty, gen_nodes1 = r ty in
    (* The binder is in scope in the predicate, so the nodes the predicate needs
       are generated in a context that holds it *)
    let e, gen_nodes2 =
      desugar_expr ~insert:false ~bound:(Ctx.SI.add id bound)
        (Ctx.add_ty (Ctx.remove_const ctx id) id ty) node_name fun_ids e
    in
    RefinementType (p1, (p2, id, ty), e), gen_nodes1 @ gen_nodes2
  | ADT (p, name, constructors) ->
    let constructors, gen_nodes = List.map (fun (cname, fields) ->
      let fields, gen_nodes = List.map (fun (fn, ty) ->
        let ty', gn = r ty in ((fn, ty'), gn)
      ) fields |> List.split in
      (cname, fields), List.flatten gen_nodes
    ) constructors |> List.split in
    ADT (p, name, constructors), List.flatten gen_nodes

(* Ascriptions are inserted for record and constructor expressions only when
   insert holds, as they are not allowed where a constant expression is
   expected. bound holds the variables bound inside the expression, quant
   those of them bound by a quantifier and not shadowed by an inner binder,
   index those bound by an array comprehension and not shadowed, and varying
   the other ones, bound by a pattern or by 'any' or 'choose', and not
   shadowed. *)
and desugar_expr: ?insert:bool -> ?bound:Ctx.SI.t -> ?quant:Ctx.SI.t -> ?index:Ctx.SI.t -> ?varying:Ctx.SI.t -> ?const_pos:bool list -> ?covered:Lib.position list -> ?guarded:bool -> Ctx.tc_context -> NI.t -> NI.t list -> A.expr -> A.expr * A.declaration list =
fun ?(insert = true) ?(bound = Ctx.SI.empty) ?(quant = Ctx.SI.empty) ?(index = Ctx.SI.empty) ?(varying = Ctx.SI.empty) ?const_pos ?(covered = []) ?(guarded = false) ctx node_name fun_ids expr -> 
  (* const_pos flags the values of the expression that must be constant. Each
     is passed to the sub-expression giving it; shared ones are constant if any is. *)
  let split_insert = insert in
  let rec_split = desugar_expr ~insert:split_insert ~bound ~quant ~index ~varying ?const_pos ~covered ~guarded ctx node_name fun_ids in
  let insert = match const_pos with
    | Some flags -> insert && not (List.exists Fun.id flags)
    | None -> insert
  in
  let rec_call = desugar_expr ~insert ~bound ~quant ~index ~varying ~covered ~guarded ctx node_name fun_ids in
  (* The operands a lazy guard decides the evaluation of *)
  let rec_guarded = desugar_expr ~insert ~bound ~quant ~index ~varying ~covered ~guarded:true ctx node_name fun_ids in
  let rec_split_guarded = desugar_expr ~insert:split_insert ~bound ~quant ~index ~varying ?const_pos ~covered ~guarded:true ctx node_name fun_ids in
  (* Expressions whose arities do not match the flags (as in an ill-typed
     program, rejected later) are treated as constant *)
  (* Each item says of one value the expressions give whether it must be
     constant, and the declared type of the parameter it is an argument for *)
  let desugar_split ~insert es items =
    let slices = match Ctx.split_by_arity ctx es items with
      | Some slices -> slices
      | None -> List.map (fun _ -> [(true, None)]) es
    in
    List.map2 (fun slice e ->
      (* An argument that is the whole value of a constant parameter is covered
         by the obligation of the parameter's own declared type *)
      let covered = match slice with
        | [(true, Some ty)] -> covered_constructions ctx (Some node_name) ty e @ covered
        | _ -> covered
      in
      desugar_expr ~insert ~bound ~quant ~index ~varying
        ~const_pos:(List.map fst slice) ~covered ~guarded ctx node_name fun_ids e
    ) slices es |> List.split
  in
  (* Arguments for constant parameters of node id must be constant expressions.
     ty_args are the type arguments of the call, as written. *)
  let desugar_args ty_args id args =
    let items = match Ctx.lookup_node_param_attr ctx id with
      | Some attrs ->
        (* The parameter types are instantiated with the type arguments of the
           call, which is how the argument is written *)
        let tys = match NI.Map.find_opt id !param_tys with
          | Some (ty_params, tys) when List.length ty_params = List.length ty_args ->
            let sigma = List.combine ty_params ty_args in
            List.map (AH.apply_type_subst_in_type sigma) tys
          | Some (_, tys) -> tys
          | None -> []
        in
        if List.length tys = List.length attrs then
          List.map2 (fun (_, is_const) ty -> (is_const, Some ty)) attrs tys
        else List.map (fun (_, is_const) -> (is_const, None)) attrs
      | None ->
        let is_constructor = Option.is_some (Ctx.lookup_constructor ctx (NI.get_name id)) in
        List.concat_map
          (fun e -> List.init (Ctx.arity_of_expr ctx e) (fun _ -> (not is_constructor, None)))
          args
    in
    (* insert is already false when the call itself is in a constant position *)
    let args, gen_nodes = desugar_split ~insert args items in
    args, List.flatten gen_nodes
  in
  match expr with
  | TypeAscription (pos, e, ty) ->
    let e, gen_nodes1 = rec_call e in
    let ty, gen_nodes2 = desugar_type ~bound ctx node_name fun_ids ty in
    let call, decl = mk_type_ascription ctx node_name pos e ty in
    call, decl :: gen_nodes1 @ gen_nodes2
  | A.ChooseOp (pos, (_, id, ty), expr1)
  | A.AnyOp (pos, (_, id, ty), expr1) -> 
    let ty, ty_gen_nodes = desugar_type ~bound ctx node_name fun_ids ty in
    (* The binder is in scope in the predicate, so the nodes the predicate needs
       are generated in a context that holds it *)
    let expr1, gen_nodes =
      desugar_expr ~insert ~bound:(Ctx.SI.add id bound) ~quant:(Ctx.SI.remove id quant)
        ~index:(Ctx.SI.remove id index) ~varying:(Ctx.SI.add id varying)
        (Ctx.add_ty (Ctx.remove_const ctx id) id ty) node_name fun_ids expr1
    in
    let span = { A.start_pos = pos; A.end_pos = pos } in
    let contract = 
      [A.Guarantee (AH.pos_of_expr expr1, None, false, expr1)] 
    in
    let inputs =
      let vars_of_expr1 = AH.vars_without_node_call_ids expr1 in
      let vars_of_exprs =
        Ctx.SI.diff vars_of_expr1 (Ctx.SI.singleton id)
      in 
      Ctx.SI.union vars_of_exprs (AH.vars_of_type ty)
      |> Ctx.SI.elements |> node_arguments ctx
    in
    let inputs_call = List.map (fun str -> A.Ident (pos, str)) inputs in
    let ctx = Ctx.add_ty ctx id ty in
    let inputs = List.map (fun input -> (pos, input, Ctx.lookup_ty ctx input, A.ClockTrue)) inputs in
    let inputs = List.map (fun (p, inp, opt, cl) -> match opt with 
      | Some ty -> 
        let is_const = match Ctx.lookup_const ctx inp with | Some _ -> true | None -> false in
        p, inp, ty, cl, is_const 
      | None -> assert false
    ) inputs in
    (* The generated imported node might be polymorphic, so we find all the needed type variables *)
    let ty_params = 
      Ctx.SI.union (Ctx.ty_vars_of_type ctx node_name ty) 
                   (Ctx.ty_vars_of_expr ctx node_name expr1)
      |> Ctx.SI.elements
    in 
    let ty_vars = List.map (fun id -> A.UserType (pos, [], id)) ty_params in
    let generated_node, name = match expr with 
    | AnyOp _ -> 
        (* `any` operators are nondeterministic *)
        let name = mk_fresh_fn_name pos node_name Any in
        A.NodeDecl (span, 
        (name, true, A.Opaque, ty_params, inputs,
        [pos, id, ty, A.ClockTrue], [], [], Some (pos, contract))), 
        name
    | ChooseOp _ -> 
        (* `choose` operators are deterministic *)
        let name = mk_fresh_fn_name pos node_name Choose in
        A.FuncDecl (span, 
        (name, true, A.Opaque, ty_params, inputs,
        [pos, id, ty, A.ClockTrue], [], [], Some (pos, contract)), { is_lemma = false; is_rec = false }), 
        name
    | _ -> assert false
    in
    A.Call(pos, ty_vars, name, inputs_call), gen_nodes @ ty_gen_nodes @ [generated_node]

  | Ident _ as e -> e, []
  | Last _ as e -> e, []
  | ModeRef (_, _) as e -> e, []
  | A.EmptySet (pos, None) -> A.EmptySet (pos, None), []
  | A.EmptySet (pos, Some ty) ->
    let ty, gen_nodes = desugar_type ~bound ctx node_name fun_ids ty in
    A.EmptySet (pos, Some ty), gen_nodes
  | A.EmptyMap (pos, None) -> A.EmptyMap (pos, None), []
  | A.EmptyMap (pos, Some (kt, vt)) ->
    let kt', gen_nodes1 = desugar_type ~bound ctx node_name fun_ids kt in
    let vt', gen_nodes2 = desugar_type ~bound ctx node_name fun_ids vt in
    A.EmptyMap (pos, Some (kt', vt')), gen_nodes1 @ gen_nodes2
  | Const (_, _) as e -> e, []
  | FieldProject (pos, e, idx, pk) ->
    let e, gen_nodes = rec_call e in
    FieldProject (pos, e, idx, pk), gen_nodes
  | UnaryOp (pos, op, e) -> 
    let e, gen_nodes = rec_call e in
    UnaryOp (pos, op, e), gen_nodes
  | BinaryOp (pos, (AndThen | OrElse | LazyImpl as op), e1, e2) ->
    (* The right operand of a lazy Boolean operator is evaluated like a
       branch of a when-then-else expression (see below) *)
    let invariant = guard_is_time_invariant ctx quant index varying e1 in
    let e1, gen_nodes1 = rec_call e1 in
    let e2, gen_nodes2 = rec_guarded e2 in
    let e2, gen_nodes2' =
      abstract_lazy_operand ctx node_name fun_ids quant invariant gen_nodes2 e2
    in
    BinaryOp (pos, op, e1, e2), gen_nodes1 @ gen_nodes2 @ gen_nodes2'
  | BinaryOp (pos, op, e1, e2) ->
    let e1, gen_nodes1 = rec_call e1 in
    let e2, gen_nodes2 = rec_call e2 in
    BinaryOp (pos, op, e1, e2), gen_nodes1 @ gen_nodes2
  | TernaryOp (pos, LazyIte, e1, e2, e3) ->
    (* The branches of a when-then-else expression are evaluated under the
       guard clock. When a branch is a temporal expression (it uses '->' or
       'pre'), abstract it into a call to a fresh internal node so that its
       temporal behavior is driven by the guard. *)
    let invariant = guard_is_time_invariant ctx quant index varying e1 in
    let e1, gen_nodes1 = rec_call e1 in
    let e2, gen_nodes2 = rec_split_guarded e2 in
    let e3, gen_nodes3 = rec_split_guarded e3 in
    let e2, gen_nodes2' =
      abstract_lazy_operand ctx node_name fun_ids quant invariant gen_nodes2 e2
    in
    let e3, gen_nodes3' =
      abstract_lazy_operand ctx node_name fun_ids quant invariant gen_nodes3 e3
    in
    TernaryOp (pos, LazyIte, e1, e2, e3),
    gen_nodes1 @ gen_nodes2 @ gen_nodes2' @ gen_nodes3 @ gen_nodes3'
  | TernaryOp (pos, op, e1, e2, e3) ->
    let e1, gen_nodes1 = rec_call e1 in
    let e2, gen_nodes2 = rec_split e2 in
    let e3, gen_nodes3 = rec_split e3 in
    TernaryOp (pos, op, e1, e2, e3), gen_nodes1 @ gen_nodes2 @ gen_nodes3
  | ConvOp (pos, op, e) -> 
    let e, gen_nodes = rec_call e in
    ConvOp (pos, op, e), gen_nodes
  | CompOp (pos, op, e1, e2) ->
    let e1, gen_nodes1 = rec_call e1 in
    let e2, gen_nodes2 = rec_call e2 in
    CompOp (pos, op, e1, e2), gen_nodes1 @ gen_nodes2
  | Extract (pos, e, ub, lb) -> 
    let e, gen_nodes = rec_call e in 
    Extract (pos, e, ub, lb), gen_nodes
  | RecordExpr (pos, ident, ps, expr_list) ->
    let ps, gen_nodes_ty = List.map (desugar_type ~bound ctx node_name fun_ids) ps |> List.split in
    let id_list, exprs_gen_nodes = 
      List.map (fun (i, e) -> (i, (rec_call) e)) expr_list |> List.split 
    in
    let expr_list, gen_nodes = List.split exprs_gen_nodes in
    let e = A.RecordExpr (pos, ident, ps, List.combine id_list expr_list) in
    let gen_nodes = List.flatten gen_nodes_ty @ List.flatten gen_nodes in
    (match construction_parts ctx expr with
    | Some (orig, name, _, field_tys) ->
      ascribe_construction ~covered ~insert ~bound ~guarded
        ~binders:(Ctx.SI.union bound varying) ctx node_name orig e name ps field_tys gen_nodes
    | None -> e, gen_nodes)
  | GroupExpr (pos, ExprList, expr_list) ->
    let expr_list, gen_nodes = match const_pos with
      | Some flags ->
        desugar_split ~insert:split_insert expr_list
          (List.map (fun f -> (f, None)) flags)
      | None -> List.map rec_call expr_list |> List.split
    in
    GroupExpr (pos, ExprList, expr_list), List.flatten gen_nodes
  | GroupExpr (pos, (TupleExpr | ArrayExpr as kind), expr_list) ->
    let expr_list, gen_nodes = List.map (rec_call) expr_list |> List.split in
    GroupExpr (pos, kind, expr_list), List.flatten gen_nodes
  | StructUpdate (pos, e1, idx, Some e2) ->
    let e1, gen_nodes1 = rec_call e1 in
    let idx, gen_nodes_idx = desugar_indices ~insert ~bound ~quant ~index ~varying ~covered ~guarded ctx node_name fun_ids idx in
    let e2, gen_nodes2 = rec_call e2 in
    StructUpdate (pos, e1, idx, Some e2), gen_nodes1 @ gen_nodes_idx @ gen_nodes2
  | StructUpdate (pos, e, idx, None) ->
    let e, gen_nodes1 = rec_call e in
    let idx, gen_nodes2 = desugar_indices ~insert ~bound ~quant ~index ~varying ~covered ~guarded ctx node_name fun_ids idx in
    StructUpdate (pos, e, idx, None), gen_nodes1 @ gen_nodes2
  | ArrayConstr (pos, e1, e2) ->
    let e1, gen_nodes1 = rec_call e1 in
    (* The size must be a constant expression *)
    let e2, gen_nodes2 = desugar_expr ~insert:false ~bound ~quant ~index ~varying ctx node_name fun_ids e2 in
    ArrayConstr (pos, e1, e2), gen_nodes1 @ gen_nodes2
  | IndexAccess (pos, e1, e2, kind) ->
    let e1, gen_nodes1 = rec_call e1 in
    let e2, gen_nodes2 = rec_call e2 in
    IndexAccess (pos, e1, e2, kind), gen_nodes1 @ gen_nodes2
  | Quantifier (pos, kind, tis , e) ->
    let tis, gen_nodes_ty = List.map (fun (p, id, ty) ->
      let ty, gen_nodes = desugar_type ~bound ctx node_name fun_ids ty in
      (p, id, ty), gen_nodes
    ) tis |> List.split in
    (* The binders are in scope in the body, so the nodes the body needs are
       generated in a context that holds them *)
    let body_ctx =
      List.fold_left
        (fun ctx (_, id, ty) -> Ctx.add_ty (Ctx.remove_const ctx id) id ty) ctx tis
    in
    let ids = Ctx.SI.of_list (List.map (fun (_, id, _) -> id) tis) in
    let bound = Ctx.SI.union bound ids in
    let quant = Ctx.SI.union quant ids in
    let index = Ctx.SI.diff index ids in
    let varying = Ctx.SI.diff varying ids in
    let e, gen_nodes = desugar_expr ~insert ~bound ~quant ~index ~varying body_ctx node_name fun_ids e in
    Quantifier (pos, kind, tis, e), List.flatten gen_nodes_ty @ gen_nodes
  | ArrayComprehension (pos, bs, e) ->
    (* The sizes must be constant expressions, as the size of an array
       constructor *)
    let bs, gen_nodes_bs = List.map (fun (p, id, n) ->
      let n, gen_nodes = desugar_expr ~insert:false ~bound ~quant ~index ~varying ctx node_name fun_ids n in
      (p, id, n), gen_nodes
    ) bs |> List.split in
    (* The index variables are integers bound in the body, as the binders of a
       quantifier *)
    let body_ctx =
      List.fold_left
        (fun ctx (p, id, _) -> Ctx.add_ty (Ctx.remove_const ctx id) id (A.Int p)) ctx bs
    in
    let ids = Ctx.SI.of_list (List.map (fun (_, id, _) -> id) bs) in
    let bound = Ctx.SI.union bound ids in
    let quant = Ctx.SI.diff quant ids in
    let index = Ctx.SI.union index ids in
    let varying = Ctx.SI.diff varying ids in
    let e, gen_nodes = desugar_expr ~insert ~bound ~quant ~index ~varying body_ctx node_name fun_ids e in
    ArrayComprehension (pos, bs, e), List.flatten gen_nodes_bs @ gen_nodes
  | Restart (pos, e, r) ->
    let e, gen_nodes1 = rec_split e in
    let r, gen_nodes2 = rec_call r in
    let e, gen_nodes3 = abstract_restart ctx node_name fun_ids quant gen_nodes1 pos e r in
    e, gen_nodes1 @ gen_nodes2 @ gen_nodes3
  | RestartEvery _ -> assert false (* only generated by this pass *)
  | Pre (pos, e) -> 
    let e, gen_nodes = rec_split e in
    Pre (pos, e), gen_nodes
  | Arrow (pos, e1, e2) -> 
    let e1, gen_nodes1 = rec_split e1 in
    let e2, gen_nodes2 = rec_split e2 in
    Arrow (pos, e1, e2), gen_nodes1 @ gen_nodes2
  | Fby (pos, e1, e2) ->
    let e1, gen_nodes1 = rec_split e1 in
    let e2, gen_nodes2 = rec_split e2 in
    Fby (pos, e1, e2), gen_nodes1 @ gen_nodes2
  | Call (pos, ty_args, id, expr_list) ->
    let args, gen_nodes = desugar_args ty_args id expr_list in
    let ty_args, gen_nodes_ty = List.map (desugar_type ~bound ctx node_name fun_ids) ty_args |> List.split in
    let e = A.Call (pos, ty_args, id, args) in
    let gen_nodes = List.flatten gen_nodes_ty @ gen_nodes in
    (match construction_parts ctx expr with
    | Some (orig, name, _, field_tys) ->
      ascribe_construction ~covered ~insert ~bound ~guarded
        ~binders:(Ctx.SI.union bound varying) ctx node_name orig e name [] field_tys gen_nodes
    | None -> e, gen_nodes)
  | Match (pos, e, arms, ty_opt) ->
    (* Each match arm body is evaluated under the clock determined by the
       scrutinee matching the arm's pattern (the match is desugared into a
       lazy if-then-else chain later in the pipeline). When a body is a
       temporal expression (it uses '->' or 'pre'), abstract it into a call
       to a fresh internal node so that its temporal behavior is driven by
       that clock, just as is done for when-then-else branches.

       The arms are resolved against the scrutinee as written, before the nodes
       its own subexpressions need are generated and while its type can still be
       inferred. *)
    let scrut_ty = scrutinee_type ctx node_name e in
    let arms = List.map (fun (pat, arm_e) -> resolve_arm ctx scrut_ty pat, arm_e) arms in
    let invariant = guard_is_time_invariant ctx quant index varying e in
    let e, gen_nodes1 = rec_call e in
    let arms, gen_nodes2 = List.map (fun ((arm_ctx, pat, subst), arm_e) ->
      let arm_e = AH.apply_subst_in_expr subst arm_e in
      (* A pattern variable shadows a quantified variable of the same name.
         Type checking has not run yet, so a variable pattern naming a nullary
         constructor is not a binder (see [resolve_arm]). *)
      let pat_vars =
        AH.pat_bound_vars_with_pos pat |> List.map fst
        |> List.filter (fun id -> Ctx.lookup_constructor ctx id |> Option.is_none)
        |> Ctx.SI.of_list
      in
      let quant = Ctx.SI.diff quant pat_vars in
      let index = Ctx.SI.diff index pat_vars in
      let varying = Ctx.SI.union varying pat_vars in
      let arm_e, gen_nodes =
        (* An arm is evaluated only where the scrutinee matches its pattern *)
        desugar_expr ~insert:split_insert ~bound ~quant ~index ~varying ?const_pos
          ~covered ~guarded:true arm_ctx node_name fun_ids arm_e
      in
      let arm_e, gen_nodes' =
        abstract_lazy_operand arm_ctx node_name fun_ids quant invariant gen_nodes arm_e
      in
      (pat, arm_e), gen_nodes @ gen_nodes'
    ) arms |> List.split in
    let gen_nodes = gen_nodes1 @ List.flatten gen_nodes2 in
    if scrutinee_must_be_shared ctx e then
      let scrut_ty = shared_scrutinee_type ctx node_name gen_nodes scrut_ty e in
      let m, decls =
        abstract_match ctx node_name fun_ids quant gen_nodes scrut_ty pos e arms ty_opt
      in
      m, gen_nodes @ decls
    else
      Match (pos, e, arms, ty_opt), gen_nodes
  | ADTTerm (pos, ty_args, ctor, args) ->
    let ty_args, gen_nodes_ty = List.map (desugar_type ~bound ctx node_name fun_ids) ty_args |> List.split in
    let args, gen_nodes = List.map rec_call args |> List.split in
    let e = A.ADTTerm (pos, ty_args, ctor, args) in
    let gen_nodes = List.flatten gen_nodes_ty @ List.flatten gen_nodes in
    (match construction_parts ctx expr with
    | Some (orig, name, _, field_tys) ->
      ascribe_construction ~covered ~insert ~bound ~guarded
        ~binders:(Ctx.SI.union bound varying) ctx node_name orig e name ty_args field_tys gen_nodes
    | None -> e, gen_nodes)
  | AbstractSymConst _ -> assert false (* never produced before lustreGenNodes runs *)
  | ADTTester (pos, e, c) ->
    let e, gen_nodes = rec_call e in
    ADTTester (pos, e, c), gen_nodes

(* The indices of a structure update hold expressions of their own: the
   element of a set literal and the key of a map literal are indices *)
and desugar_indices ?(insert = true) ?(bound = Ctx.SI.empty) ?(quant = Ctx.SI.empty) ?(index = Ctx.SI.empty) ?(varying = Ctx.SI.empty) ?(covered = []) ?(guarded = false) ctx node_name fun_ids idx =
  let r = desugar_expr ~insert ~bound ~quant ~index ~varying ~covered ~guarded ctx node_name fun_ids in
  List.map (function
    | A.Label _ as l -> l, []
    | A.Index (p, e, k) -> let e, gen_nodes = r e in A.Index (p, e, k), gen_nodes
    | A.MapIndex (p, e) -> let e, gen_nodes = r e in A.MapIndex (p, e), gen_nodes
    | A.SetIndex (p, e) -> let e, gen_nodes = r e in A.SetIndex (p, e), gen_nodes
    | A.GenericIndex (p, e) ->
      let e, gen_nodes = r e in A.GenericIndex (p, e), gen_nodes
  ) idx
  |> List.split
  |> fun (idx, gen_nodes) -> idx, List.flatten gen_nodes

(* Abstract an expression into a call to a fresh internal node of the given
   kind, whose outputs equal the expression and whose arguments are the
   variables used in the expression *)
and abstract_into_node:
  Ctx.tc_context -> NI.t -> NI.t list -> NI.node_type -> A.declaration list -> A.expr
  -> abstraction =
fun ctx node_name fun_ids node_type gen_decls orig_e ->
  (* The expression can call a node generated for one of its own
     subexpressions, which the enclosing context does not know about yet *)
  let ctx = add_node_sigs ctx gen_decls in
  let pos = AH.pos_of_expr orig_e in
  let span = { A.start_pos = pos; A.end_pos = pos } in
  let node_id = mk_fresh_fn_name pos node_name node_type in
  (* A generated node has no modes of its own, so a mode reference becomes a
     boolean parameter and is passed as the reference itself, which resolves at
     the call site *)
  let e, mode_refs = AH.name_mode_refs orig_e in
  (* The variables used in the expression become the node's arguments *)
  let inputs =
    AH.vars_without_node_call_ids e |> with_type_vars ctx
    |> Ctx.SI.elements |> node_arguments ctx
  in
  let inputs_call = List.map (fun str ->
    match List.find_opt (fun (i, _, _) -> HString.equal i str) mode_refs with
    | Some (_, mpos, ids) -> A.ModeRef (mpos, ids)
    | None -> A.Ident (pos, str)
  ) inputs in
  let input_tys = List.map (fun input -> Ctx.lookup_ty ctx input) inputs in
  (* The type of a free variable may not be known here (e.g. a match-arm
     pattern variable that is only substituted by a later pass) *)
  match List.find_opt (fun (_, ty) -> Option.is_none ty) (List.combine inputs input_tys) with
  | Some (input, _) -> UnknownVariable input
  | None ->
  let input_decls, gen_nodes1 = List.map2 (fun input ty ->
    let ty = match ty with Some ty -> ty | None -> assert false in
    let ty, gen_nodes = desugar_type ctx node_name fun_ids ty in
    let is_const = match Ctx.lookup_const ctx input with Some _ -> true | None -> false in
    (pos, input, ty, A.ClockTrue, is_const), gen_nodes
  ) inputs input_tys |> List.split in
  (* The output type is the type of the expression. A failed assertion means
     inference was handed something a pass it precedes does not expect, which
     this pass is in no position to repair either; any other exception is left
     to propagate. *)
  match Chk.infer_type_expr ctx (Some node_name) e with
  | Error _ | exception Assert_failure _ -> Untyped
  | Ok (out_ty, _, _) ->
  (* Choose an output name that does not clash with any of the argument names *)
  let rec fresh_output name =
    if List.exists (fun i -> HString.equal i name) inputs
    then fresh_output (HString.concat2 name (HString.mk_hstring "_"))
    else name
  in
  (* An expression of a group type defines one output per component, so that
     the call standing in for it keeps the expression's width. Groups nest
     whenever a component is itself a group expression, and contribute their
     own width. *)
  let rec flatten_group_ty = function
    | A.GroupType (_, tys) -> List.concat_map flatten_group_ty tys
    | ty -> [ty]
  in
  let out_tys = flatten_group_ty out_ty in
  let op_ids, gen_nodes2 = List.mapi (fun i ty ->
    let name = Lib.StringValues.type_ascription_output_name in
    let name = if i = 0 then name else name ^ string_of_int i in
    let ty, gen_nodes = desugar_type ctx node_name fun_ids (base_type ctx ty) in
    (fresh_output (HString.mk_hstring name), ty), gen_nodes
  ) out_tys |> List.split in
  let ops = List.map (fun (id, ty) -> (pos, id, ty, A.ClockTrue)) op_ids in
  let lhs =
    A.StructDef (pos, List.map (fun (id, _) -> A.SingleIdent (pos, id)) op_ids)
  in
  let eq = A.Body (A.Equation (pos, lhs, e)) in
  (* The generated node might be polymorphic, so find all the needed type variables *)
  let ty_params = Ctx.ty_vars_of_expr ctx node_name e |> Ctx.SI.elements in
  let ty_args = List.map (fun id -> A.UserType (pos, [], id)) ty_params in
  let decl =
    A.NodeDecl (span,
      (node_id, false, A.Transparent, ty_params, input_decls, ops, [], [eq], None))
  in
  Abstracted (A.Call (pos, ty_args, node_id, inputs_call),
    List.flatten gen_nodes1 @ List.flatten gen_nodes2 @ [decl])

(* Abstract a match whose scrutinee must be shared into a call to a fresh
   internal node that takes the scrutinee as a parameter, so that the copies
   the desugaring makes all name the one parameter. The call stands where the
   match stood, so the scrutinee is evaluated under the same clock as before.

   A match that must be shared and cannot be abstracted here is refused, since
   leaving it as it came in would compile independent copies of its
   scrutinee. *)
and abstract_match:
  Ctx.tc_context -> NI.t -> NI.t list -> Ctx.SI.t -> A.declaration list -> scrutinee
  -> Lib.position -> A.expr -> (A.pattern * A.expr) list -> A.lustre_type option
  -> A.expr * A.declaration list =
fun ctx node_name fun_ids quant gen_decls scrut_ty pos scrut arms ty_opt ->
  if !in_local_decl then raise (Gen_nodes_error (pos, MatchScrutineeInLocalDecl));
  match scrut_ty with
  | Illtyped | Unknown -> defer_match_refusal pos; A.Match (pos, scrut, arms, ty_opt), []
  | Known ty ->
    let param = mk_fresh_scrutinee_param pos in
    (* A refinement on the scrutinee is established where it is defined, so the
       parameter only carries the type the arms match on *)
    let ty = base_type ctx ty in
    let ctx = Ctx.add_ty (Ctx.remove_const ctx param) param ty in
    let m = A.Match (pos, A.Ident (pos, param), arms, ty_opt) in
    (* Quantifiers are only allowed in properties and contracts, not in the
       body of the generated node *)
    if List.exists (fun (_, e) -> AH.expr_contains_quantifier e) arms then
      raise (Gen_nodes_error (pos, MatchScrutineeQuantifier));
    (* The arms become the body of a node and the scrutinee its argument, so a
       quantified variable either reads would be passed to a node call *)
    let vars =
      Ctx.SI.union (AH.vars_without_node_call_ids m) (AH.vars_without_node_call_ids scrut)
    in
    match Ctx.SI.min_elt_opt (Ctx.SI.inter vars quant) with
    | Some id -> raise (Gen_nodes_error (pos, MatchScrutineeQuantifiedVariable id))
    | None ->
    match abstract_into_node ctx node_name fun_ids Matched gen_decls m with
    | Abstracted (A.Call (cpos, ty_args, node_id, args), decls) ->
      (* The parameter stands for the scrutinee in the generated node, so the
         scrutinee itself is passed in its place *)
      let args = List.map (function
        | A.Ident (_, i) when HString.equal i param -> scrut
        | arg -> arg) args
      in
      A.Call (cpos, ty_args, node_id, args), decls
    | Abstracted _ -> assert false (* abstract_into_node returns a call *)
    | UnknownVariable _ | Untyped ->
      defer_match_refusal pos;
      A.Match (pos, scrut, arms, ty_opt), []

(* A temporal operand of a lazy construct is only abstracted (see
   [abstract_temporal_branch]) when its guard may change over time. For each
   value of the quantified variables and array indices, a guard that only
   refers to them, to constants, to enum variants and to constructors holds at
   every step or at none. If it holds at every step, the operand evaluated in
   place has the same values as in a node activated by the guard; if it holds
   at none, the value of the operand does not matter. *)
and abstract_lazy_operand:
  Ctx.tc_context -> NI.t -> NI.t list -> Ctx.SI.t -> bool -> A.declaration list
  -> A.expr -> A.expr * A.declaration list =
fun ctx node_name fun_ids quant guard_is_time_invariant gen_decls e ->
  if guard_is_time_invariant then e, []
  else abstract_temporal_branch ctx node_name fun_ids quant gen_decls e

(* A variable bound in the expression (see [desugar_expr]) does not change
   over time when it is in [quant] or [index], and may when it is in [varying],
   even when the context still holds a constant of the same name. The predicate of a
   refinement type is desugared with no bound variables, so the ones bound
   outside it may change over time there. [LustreSyntaxChecks] classifies the
   variables of a guard in the same way. *)
and guard_is_time_invariant ctx quant index varying guard =
  AH.expr_is_time_invariant
    (fun v ->
      if Ctx.SI.mem v quant || Ctx.SI.mem v index then true
      else if Ctx.SI.mem v varying then false
      else
        Option.is_some (Ctx.lookup_const ctx v) || Ctx.is_enum_variant ctx v
        || Option.is_some (Ctx.lookup_constructor ctx v))
    guard

(* When a branch of a when-then-else expression is temporal (it uses '->' or
   'pre'), abstract it into a call to a fresh internal node, so that its
   temporal behavior is driven by the guard. If the branch cannot be abstracted
   here, it is returned as it came in, and the later type-checking pass reports
   the error, if any. The call lies outside the scope of any quantifier around
   the branch, so the branch cannot mention a variable in [quant]; this is
   checked once the branch is known to be well typed, so that a type error in
   the branch is reported as such. *)
and abstract_temporal_branch:
  Ctx.tc_context -> NI.t -> NI.t list -> Ctx.SI.t -> A.declaration list -> A.expr
  -> A.expr * A.declaration list =
fun ctx node_name fun_ids quant gen_decls orig_e ->
  match AH.has_pre_or_arrow orig_e with
  | None -> orig_e, []
  | Some _ ->
    match abstract_into_node ctx node_name fun_ids ClockedExpr gen_decls orig_e with
    | Abstracted (call, decls) -> (
      let vars = AH.vars_without_node_call_ids orig_e in
      match Ctx.SI.min_elt_opt (Ctx.SI.inter vars quant) with
      | Some id ->
        raise (Gen_nodes_error (AH.pos_of_expr orig_e, TemporalBranchQuantifiedVariable id))
      | None -> call, decls)
    | UnknownVariable _ | Untyped -> orig_e, []

(* 'restart e every r': abstract [e] into a call to a fresh internal node, and
   restart the call every time [r] is true. An [e] without state is not
   affected by a restart, and is kept as it is. If the type of [e], or of a
   variable it uses, cannot be inferred here, the expression is left for the
   later type-checking pass to report the error. The call lies outside the
   scope of any quantifier around the restart, so neither [e] nor [r] can
   mention a variable in [quant]. *)
and abstract_restart:
  Ctx.tc_context -> NI.t -> NI.t list -> Ctx.SI.t -> A.declaration list -> Lib.position
  -> A.expr -> A.expr -> A.expr * A.declaration list =
fun ctx node_name fun_ids quant gen_decls pos e r ->
  let sig_ctx = add_node_sigs ctx gen_decls in
  if not (has_state sig_ctx e) && droppable_condition sig_ctx node_name r then e, []
  else
  let vars = Ctx.SI.union (AH.vars_without_node_call_ids e) (AH.vars_without_node_call_ids r) in
  match Ctx.SI.min_elt_opt (Ctx.SI.inter vars quant) with
  | Some id -> raise (Gen_nodes_error (pos, RestartQuantifiedVariable id))
  | None ->
  match abstract_into_node ctx node_name fun_ids Restarted gen_decls e with
  | Abstracted (A.Call (_, [], node_id, args), decls) ->
    A.RestartEvery (pos, node_id, args, r), decls
  | Abstracted _ -> raise (Gen_nodes_error (pos, RestartPolymorphic))
  | UnknownVariable _ | Untyped -> A.Restart (pos, e, r), []

(* 'restart items every r end': abstract the items into a fresh internal node,
   whose outputs are the variables the items define and whose inputs are the
   other variables they use, and define the variables with a call to the node
   that is restarted every time [r] is true *)
and abstract_restart_block:
  Ctx.tc_context -> NI.t -> NI.t list -> Lib.position -> A.node_item list -> A.expr
  -> A.node_item * A.declaration list =
fun ctx node_name fun_ids pos items r ->
  let span = { A.start_pos = pos; A.end_pos = pos } in
  let node_id = mk_fresh_fn_name pos node_name Restarted in
  let outputs =
    List.concat_map AH.defined_vars_with_pos items
    |> List.map snd
    |> List.fold_left (fun acc i ->
         if List.exists (HString.equal i) acc then acc else acc @ [i]) []
  in
  (* A match block under the restart binds its shared scrutinee to a local that
     the generated node would have to define, which this pass cannot type here *)
  if List.exists GI.var_is_match_scrutinee outputs
  then raise (Gen_nodes_error (pos, RestartMatchScrutinee));
  let inputs =
    Ctx.SI.diff
      (used_vars_of_node_items items |> with_type_vars ctx)
      (Ctx.SI.of_list outputs)
    |> Ctx.SI.elements |> node_arguments ctx
  in
  let lookup_ty i = match Ctx.lookup_ty ctx i with
    | Some ty -> ty
    | None -> raise (Gen_nodes_error (pos, RestartUnknownVariable i))
  in
  let tys = List.map lookup_ty (inputs @ outputs) in
  if List.exists (fun ty -> not (Ctx.SI.is_empty (Ctx.ty_vars_of_type ctx node_name ty))) tys
  then raise (Gen_nodes_error (pos, RestartPolymorphic));
  let input_decls, gen_nodes1 = List.map (fun i ->
    let ty, gen_nodes = desugar_type ctx node_name fun_ids (lookup_ty i) in
    let is_const = Option.is_some (Ctx.lookup_const ctx i) in
    (pos, i, ty, A.ClockTrue, is_const), gen_nodes) inputs |> List.split
  in
  let output_decls, gen_nodes2 = List.map (fun i ->
    let ty, gen_nodes = desugar_type ctx node_name fun_ids (base_type ctx (lookup_ty i)) in
    (pos, i, ty, A.ClockTrue), gen_nodes) outputs |> List.split
  in
  let decl =
    A.NodeDecl (span,
      (node_id, false, A.Transparent, [], input_decls, output_decls, [], items, None))
  in
  let lhs = A.StructDef (pos, List.map (fun i -> A.SingleIdent (pos, i)) outputs) in
  let call = A.RestartEvery (pos, node_id, List.map (fun i -> A.Ident (pos, i)) inputs, r) in
  A.Body (A.Equation (pos, lhs, call)),
  List.flatten gen_nodes1 @ List.flatten gen_nodes2 @ [decl]

let desugar_contract_item: Ctx.tc_context -> NI.t -> NI.t list -> A.contract_node_equation -> A.contract_node_equation * A.declaration list =
fun ctx node_name fun_ids ci ->
  let rec_call = desugar_expr ctx node_name fun_ids in
  match ci with
  | A.GhostVars (pos, lhs, e) ->
    let lhs, gen_nodes_ty = match lhs with
      | A.GhostArrayDef _ -> assert false (* introduced after this pass, by lustreDesugarArrayComprehensions *)
      | A.GhostVarDec (p, tis) ->
          let tis, gen_nodes_ty = List.map (fun (p, id, ty) ->
            let ty, gen_nodes = desugar_type ctx node_name fun_ids ty in
            (p, id, ty), gen_nodes
          ) tis |> List.split in
          A.GhostVarDec (p, tis), List.flatten gen_nodes_ty
    in
    let e, gen_nodes = rec_call e in
    A.GhostVars (pos, lhs, e), gen_nodes_ty @ gen_nodes
  | Assume (pos, name, b, e) ->
    let e, gen_nodes = rec_call e in 
    Assume (pos, name, b, e), gen_nodes
  | Guarantee (pos, name, b, e) -> 
    let e, gen_nodes = rec_call e in 
    Guarantee (pos, name, b, e), gen_nodes
  | Decreases (pos, e) ->
    let e, gen_nodes = desugar_expr ~insert:false ctx node_name fun_ids e in
    Decreases (pos, e), gen_nodes
  | Mode (pos, i, reqs, enss) ->
    let (reqs, gen_nodes1) = 
      List.map (fun (pos, id, expr) -> (pos, id, rec_call expr)) reqs |> 
      List.map (fun (pos, id, (expr, decls)) -> ((pos, id, expr), decls)) |> 
      List.split in 
    let (enss, gen_nodes2) = 
      List.map (fun (pos, id, expr) -> (pos, id, rec_call expr)) enss |> 
      List.map (fun (pos, id, (expr, decls)) -> ((pos, id, expr), decls)) |> 
      List.split in 
    Mode (pos, i, reqs, enss), (List.flatten gen_nodes1) @ (List.flatten gen_nodes2)
  | ContractCall (pos, i, ty_args, exprs, ids) ->
    let ty_args, gen_nodes_ty = List.map (desugar_type ctx node_name fun_ids) ty_args |> List.split in
    let (exprs, gen_nodes) = List.map rec_call exprs |> List.split in
    ContractCall (pos, i, ty_args, exprs, ids), List.flatten gen_nodes_ty @ List.flatten gen_nodes
  | A.GhostConst (A.FreeConst (pos, id, ty)) ->
    let ty, gen_nodes = desugar_type ctx node_name fun_ids ty in
    A.GhostConst (A.FreeConst (pos, id, ty)), gen_nodes
  | A.GhostConst (A.TypedConst (pos, id, e, ty)) ->
    let ty, gen_nodes_ty = desugar_type ctx node_name fun_ids ty in
    let covered = covered_constructions ctx (Some node_name) ty e in
    let e, gen_nodes = desugar_expr ~insert:false ~covered ctx node_name fun_ids e in
    A.GhostConst (A.TypedConst (pos, id, e, ty)), gen_nodes_ty @ gen_nodes
  | A.GhostConst (A.UntypedConst (pos, id, e)) ->
    let e, gen_nodes = desugar_expr ~insert:false ctx node_name fun_ids e in
    A.GhostConst (A.UntypedConst (pos, id, e)), gen_nodes
  | AssumptionVars _ as ci -> ci, []

(* A contract's own constant positions hoist into its ghost constants: a node
   local is not visible in a contract. The extra obligations are those of
   another scope that belongs here: those of the signature of a contract node,
   and those of an imported node, whose locals are not compiled. *)
let desugar_contract: ?extra:(carrier * Lib.position * A.expr * A.lustre_type) list -> Ctx.tc_context -> NI.t -> NI.t list -> A.contract option -> A.contract option * A.declaration list =
fun ?(extra = []) ctx node_name fun_ids contract ->
  let const_check_ghosts hoisted =
    List.map (fun (carrier, pos, e, ty) ->
      match carrier with
      | Constant -> A.GhostConst (const_check_decl (pos, e, ty))
      | Variable ->
        A.GhostVars (pos, A.GhostVarDec (pos, [var_check_decl pos ty]), e)
    ) hoisted
  in
  match contract with
  | Some (pos, contract_items) ->
    (* A contract's ghost variables, ghost constants and modes are in scope in
       its own items, so the items are desugared in a context that holds them.
       One declaration at a time, repeating while a pass adds something, so that
       a declaration this pass cannot resolve yet (a call to a contract that is
       type checked later, say) costs only itself, and an order that needs an
       earlier pass to run first still resolves. Best-effort, as for the node
       signatures below: what cannot be added is left to the later
       type-checking pass to report on. *)
    let rec add_decls ctx pending =
      let ctx, unresolved =
        List.fold_left (fun (ctx, unresolved) item ->
          match Chk.tc_ctx_of_contract ctx Ctx.Ghost node_name (pos, [item]) with
          | Ok (_, ctx, _) -> (ctx, unresolved)
          | Error _ -> (ctx, item :: unresolved)
          | exception _ -> (ctx, item :: unresolved)
        ) (ctx, []) pending
      in
      if List.length unresolved = List.length pending then ctx
      else add_decls ctx (List.rev unresolved)
    in
    let ctx = add_decls ctx contract_items in
    let (items, gen_nodes), hoisted =
      collecting_hoisted (fun () ->
        List.map (desugar_contract_item ctx node_name fun_ids) contract_items
        |> List.split)
    in
    Some (pos, items @ const_check_ghosts (dedup_hoisted (extra @ hoisted))),
    List.flatten gen_nodes
  | None ->
    (match extra with
    | [] -> None, []
    | (_, pos, _, _) :: _ -> Some (pos, const_check_ghosts extra), [])

(* The locals the items of the node being desugared need: a match block binds a
   scrutinee that must be shared to one of these. Filled while the items are
   desugared and collected by gen_nodes_of_decls, which declares them. *)
let item_locals: A.node_local_decl list ref = ref []


(* A node item may become several: a restart block whose items have no state
   becomes its items *)
let rec desugar_node_item: ?guarded:bool -> Ctx.tc_context -> NI.t -> NI.t list -> A.node_item -> A.node_item list * A.declaration list =
fun ?(guarded = false) ctx node_name fun_ids ni ->
  let rec_call = desugar_node_item ~guarded ctx node_name fun_ids in
  (* The items of a branch of an if, when, match or frame block are evaluated
     only where its guard says so *)
  let rec_call_guarded = desugar_node_item ~guarded:true ctx node_name fun_ids in
  let rec_calls nis =
    let nis, gen_nodes = List.map rec_call nis |> List.split in
    List.flatten nis, List.flatten gen_nodes
  in
  let rec_calls_guarded nis =
    let nis, gen_nodes = List.map rec_call_guarded nis |> List.split in
    List.flatten nis, List.flatten gen_nodes
  in
  let desugar_expr ?insert ?covered ?(guarded = guarded) ctx node_name fun_ids e =
    desugar_expr ?insert ?covered ~guarded ctx node_name fun_ids e
  in
  match ni with
  | A.Body (Equation (pos, lhs, rhs)) ->
    let rhs, gen_nodes = desugar_expr ctx node_name fun_ids rhs in
    [A.Body (Equation (pos, lhs, rhs))], gen_nodes
  | AnnotProperty (pos, name, e, k) -> 
    let e, gen_nodes = desugar_expr ctx node_name fun_ids e in
    let k, gen_nodes' = match k with
      | A.Provided g ->
        let g, gen_nodes' = desugar_expr ctx node_name fun_ids g in
        A.Provided g, gen_nodes'
      | A.Invariant | A.Reachable _ -> k, []
    in
    [AnnotProperty(pos, name, e, k)], gen_nodes @ gen_nodes'
  | IfBlock (pos, cond, nis1, nis2) -> 
    let nis1, gen_nodes1 = rec_calls_guarded nis1 in
    let nis2, gen_nodes2 = rec_calls_guarded nis2 in
    let cond, gen_nodes3 = desugar_expr ctx node_name fun_ids cond in
    [A.IfBlock (pos, cond, nis1, nis2)], gen_nodes1 @ gen_nodes2 @ gen_nodes3
  | WhenBlock (pos, cond, nis1, nis2) ->
    (* The right-hand side of each equation in a when block branch becomes a
       branch of a lazy if-then-else once the block is desugared (later in the
       pipeline). Abstract a temporal right-hand side into a call to a fresh
       internal node here, while new node declarations can still be generated
       and type checked. *)
    let process_branch_item ni =
      match ni with
      | A.Body (A.Equation (epos, lhs, rhs)) ->
        let rhs, gen_nodes1 = desugar_expr ~guarded:true ctx node_name fun_ids rhs in
        let rhs, gen_nodes2 = abstract_temporal_branch ctx node_name fun_ids Ctx.SI.empty gen_nodes1 rhs in
        [A.Body (A.Equation (epos, lhs, rhs))], gen_nodes1 @ gen_nodes2
      | _ -> rec_call_guarded ni
    in
    let process_branch nis =
      let nis, gen_nodes = List.map process_branch_item nis |> List.split in
      List.flatten nis, List.flatten gen_nodes
    in
    let nis1, gen_nodes1 = process_branch nis1 in
    let nis2, gen_nodes2 = process_branch nis2 in
    let cond, gen_nodes3 = desugar_expr ctx node_name fun_ids cond in
    [A.WhenBlock (pos, cond, nis1, nis2)], gen_nodes1 @ gen_nodes2 @ gen_nodes3
  | MatchBlock (pos, scrut, arms, ty) ->
    (* A match block becomes a chain of when blocks later in the pipeline, so
       its arms need the same temporal abstraction as a when-block branch *)
    let process_branch_item ctx ni =
      match ni with
      | A.Body (A.Equation (epos, lhs, rhs)) ->
        let rhs, gen_nodes1 = desugar_expr ~guarded:true ctx node_name fun_ids rhs in
        let rhs, gen_nodes2 = abstract_temporal_branch ctx node_name fun_ids Ctx.SI.empty gen_nodes1 rhs in
        [A.Body (A.Equation (epos, lhs, rhs))], gen_nodes1 @ gen_nodes2
      | A.Body (A.Assert _) | A.IfBlock _ | A.WhenBlock _ | A.MatchBlock _
      | A.RestartBlock _ | A.FrameBlock _ | A.AnnotMain _ | A.AnnotProperty _
      | A.Auto _ ->
        desugar_node_item ~guarded:true ctx node_name fun_ids ni
    in
    let scrut_ty = scrutinee_type ctx node_name scrut in
    let arms, gen_nodes1 =
      List.map (fun (p, items) ->
        let arm_ctx, p, subst = resolve_arm ctx scrut_ty p in
        let items = List.map (AH.apply_subst_in_node_item subst) items in
        let items, gn = List.map (process_branch_item arm_ctx) items |> List.split in
        (p, List.flatten items), List.flatten gn) arms
      |> List.split
    in
    let scrut, gen_nodes2 = desugar_expr ctx node_name fun_ids scrut in
    (* A match block keeps its arms as items, so the scrutinee is bound by an
       equation placed where the block stood: it is then clocked by the blocks
       the match block is nested in, exactly as its copies were. *)
    let gen_nodes = List.flatten gen_nodes1 @ gen_nodes2 in
    let must_share = scrutinee_must_be_shared ctx scrut in
    let scrut_ty =
      if must_share
      then shared_scrutinee_type ctx node_name gen_nodes scrut_ty scrut
      else scrut_ty
    in
    let bind, scrut, gen_nodes_ty =
      match must_share, scrut_ty with
      | false, (Known _ | Illtyped | Unknown) -> [], scrut, []
      | true, Known sty ->
        let name = mk_fresh_scrutinee_local () in
        let sty, gen_nodes_ty =
          desugar_type ctx node_name fun_ids (base_type ctx sty)
        in
        item_locals := A.NodeVarDecl (pos, (pos, name, sty, A.ClockTrue)) :: !item_locals;
        let lhs = A.StructDef (pos, [A.SingleIdent (pos, name)]) in
        [A.Body (A.Equation (pos, lhs, scrut))], A.Ident (pos, name), gen_nodes_ty
      | true, (Illtyped | Unknown) -> defer_match_refusal pos; [], scrut, []
    in
    bind @ [A.MatchBlock (pos, scrut, arms, ty)], gen_nodes @ gen_nodes_ty
  | RestartBlock (pos, nis, r) ->
    let nis, gen_nodes1 = rec_calls nis in
    let r, gen_nodes2 = desugar_expr ctx node_name fun_ids r in
    let ctx = add_node_sigs ctx gen_nodes1 in
    if not (List.exists (fun (e, _) -> has_state ctx e) (exprs_of_node_items nis))
      && droppable_condition ctx node_name r
    then nis, gen_nodes1 @ gen_nodes2
    else
      let ni, decls = abstract_restart_block ctx node_name fun_ids pos nis r in
      [ni], gen_nodes1 @ gen_nodes2 @ decls
  | FrameBlock (pos, vars, nes, nis) -> 
    (* A frame block's equations are guarded by the oracles that give its
       variables their stuttering value, which is not a guard this pass can
       name, so a construction in one is refused *)
    let nes = List.map (fun x -> A.Body x) nes in
    let nes, gen_nodes1 = rec_calls_guarded nes in
    let nes = List.map (fun ne -> match ne with
      | A.Body (A.Equation _ as eq) -> eq
      | _ -> assert false
    ) nes in
    let nis, gen_nodes2 = rec_calls_guarded nis in
    [FrameBlock(pos, vars, nes, nis)], gen_nodes1 @ gen_nodes2
  | Body (Assert (pos, e)) ->
    let e, gen_nodes = desugar_expr ctx node_name fun_ids e in
    [Body (Assert (pos, e))], gen_nodes
  | AnnotMain _ -> [ni], []
  | Auto _ -> [ni], []
    

let desugar_inputs ctx id fun_ids inputs =
  let inputs, gen_nodes = List.map (fun (p, id', ty, c, b) ->
    let ty, gen_nodes = desugar_type ctx id fun_ids ty in
    (p, id', ty, c, b), gen_nodes
  ) inputs |> List.split in
  inputs, List.flatten gen_nodes

let desugar_outputs ctx id fun_ids outputs =
  let outputs, gen_nodes = List.map (fun (p, id', ty, c) ->
    let ty, gen_nodes = desugar_type ctx id fun_ids ty in
    (p, id', ty, c), gen_nodes
  ) outputs |> List.split in
  outputs, List.flatten gen_nodes

let desugar_locals ctx id fun_ids locals =
  with_local_decls @@ fun () ->
  let locals, gen_nodes = List.map (function
    | A.NodeVarDecl (pos, (p, id', ty, c)) ->
        let ty, gen_nodes = desugar_type ctx id fun_ids ty in
        A.NodeVarDecl (pos, (p, id', ty, c)), gen_nodes
    | A.NodeConstDecl (pos, A.FreeConst (_, id', ty)) ->
        let ty, gen_nodes = desugar_type ctx id fun_ids ty in
        A.NodeConstDecl (pos, A.FreeConst (pos, id', ty)), gen_nodes
    | A.NodeConstDecl (pos, A.TypedConst (_, id', e, ty)) ->
        let ty, gen_nodes = desugar_type ctx id fun_ids ty in
        hoist_in_const_expr ~covered:(covered_constructions ctx (Some id) ty e)
          ctx (Some id) e;
        A.NodeConstDecl (pos, A.TypedConst (pos, id', e, ty)), gen_nodes
    | A.NodeConstDecl (pos, (A.UntypedConst (_, _, e) as cd)) ->
        hoist_in_const_expr ctx (Some id) e;
        A.NodeConstDecl (pos, cd), []
  ) locals |> List.split in
  locals, List.flatten gen_nodes

(* The declaration with the types of its inputs and outputs desugared, the
   declarations generated for them, and the obligations they hoisted *)
let desugar_signature ctx fun_ids decl =
  let io ctx id inputs outputs =
    collecting_hoisted (fun () ->
      let inputs, gen_nodes1 = desugar_inputs ctx id fun_ids inputs in
      let outputs, gen_nodes2 = desugar_outputs ctx id fun_ids outputs in
      inputs, outputs, gen_nodes1 @ gen_nodes2)
  in
  match decl with
  | A.NodeDecl (span, (id, ext, opac, params, inputs, outputs, locals, items, contract)) ->
    let ctx = Chk.add_full_node_ctx ctx id params inputs outputs locals in
    let (inputs', outputs', gen_nodes), hoisted = io ctx id inputs outputs in
    A.NodeDecl (span, (id, ext, opac, params, inputs', outputs', locals, items, contract)),
    gen_nodes, hoisted
  | A.FuncDecl (span, (id, ext, opac, params, inputs, outputs, locals, items, contract), is_rec) ->
    let ctx = Chk.add_full_node_ctx ctx id params inputs outputs locals in
    let (inputs', outputs', gen_nodes), hoisted = io ctx id inputs outputs in
    A.FuncDecl (span, (id, ext, opac, params, inputs', outputs', locals, items, contract), is_rec),
    gen_nodes, hoisted
  | A.ContractNodeDecl (span, (id, params, inputs, outputs, contract)) ->
    let ctx = Chk.add_io_node_ctx ctx id params inputs outputs in
    let (inputs', outputs', gen_nodes), hoisted = io ctx id inputs outputs in
    A.ContractNodeDecl (span, (id, params, inputs', outputs', contract)),
    gen_nodes, hoisted
  | A.TypeDecl _ | A.ConstDecl _ | A.NodeParamInst _ -> decl, [], []

let gen_nodes_of_decls: Ctx.tc_context -> A.declaration list -> A.declaration list =
fun ctx decls ->
  let fun_ids = List.filter_map
    (fun decl -> match decl with | A.FuncDecl (_, (id, _, _, _, _, _, _, _, _), _) -> Some id | _ -> None)
    decls
  in
  (* Which parameters are constant is read from the declarations, so that it
     is known for every node whatever the order of the declarations *)
  let ctx =
    List.fold_left (fun ctx decl ->
      match decl with
      | A.NodeDecl (_, (id, _, _, ty_params, inputs, _, _, _, _))
      | A.FuncDecl (_, (id, _, _, ty_params, inputs, _, _, _, _), _) ->
        param_tys :=
          NI.Map.add id (ty_params, List.map (fun (_, _, ty, _, _) -> ty) inputs)
            !param_tys;
        Ctx.add_node_param_attr ctx id inputs
      | A.TypeDecl _ | A.ConstDecl _ | A.ContractNodeDecl _ | A.NodeParamInst _ -> ctx
    ) ctx decls
  in
  (* The signatures of all nodes and functions are desugared first, and added to
     the context, so that the types of the node calls in an expression that is
     abstracted into a node (a when branch, or a restart) can be inferred: a
     signature that holds an operator this pass desugars cannot be added to the
     context as it is (node/contract type checking happens later in the
     pipeline) *)
  let sigs = List.map (desugar_signature (add_node_sigs ctx decls) fun_ids) decls in
  let ctx = add_node_sigs ctx (List.concat_map (fun (decl, gen_nodes, _) -> gen_nodes @ [decl]) sigs) in
  (* A node's signature and body hoist into its locals, where the constants
     their constant positions mention are in scope. An imported node has no
     locals to compile, so its obligations are left to its contract instead. *)
  let desugar_body ctx id ext locals items sig_hoisted =
    let (locals, items, gen_nodes), hoisted =
      collecting_hoisted (fun () ->
        let locals, gen_nodes1 = desugar_locals ctx id fun_ids locals in
        item_locals := [];
        let items, gen_nodes2 = List.map (desugar_node_item ctx id fun_ids) items |> List.split in
        locals @ List.rev !item_locals, List.flatten items,
        gen_nodes1 @ List.flatten gen_nodes2)
    in
    let hoisted = dedup_hoisted (sig_hoisted @ hoisted) in
    if ext then locals, items, gen_nodes, hoisted
    else
      let consts = List.filter_map (fun (carrier, pos, e, ty) ->
        match carrier with
        | Constant -> Some (A.NodeConstDecl (pos, const_check_decl (pos, e, ty)))
        (* A local of this node would be checked over the states the node
           reaches, which the refinement the construction sits in constrains *)
        | Variable -> defer_node_variable_refusal pos; None
      ) hoisted
      in
      locals @ consts, items, gen_nodes, []
  in
  let decls =
  List.fold_left2 (fun decls decl (sig_decl, sig_gen_nodes, sig_hoisted) ->
    match decl, sig_decl with
    | A.NodeDecl (_, (id, _, _, params, inputs, outputs, locals, items, contract)),
      A.NodeDecl (span, (_, ext, opac, _, inputs', outputs', _, _, _)) ->
      let ctx = Chk.add_full_node_ctx ctx id params inputs outputs locals in
      let locals, items, gen_nodes_body, extra = desugar_body ctx id ext locals items sig_hoisted in
      let contract, gen_nodes3 = desugar_contract ~extra ctx id fun_ids contract in
      let gen_nodes = sig_gen_nodes @ gen_nodes_body @ gen_nodes3 in
      decls @ gen_nodes @ [A.NodeDecl (span, (id, ext, opac, params, inputs', outputs', locals, items, contract))] 
    | A.FuncDecl (_, (id, _, _, params, inputs, outputs, locals, items, contract), _),
      A.FuncDecl (span, (_, ext, opac, _, inputs', outputs', _, _, _), is_rec) ->
      let ctx = Chk.add_full_node_ctx ctx id params inputs outputs locals in
      let locals, items, gen_nodes_body, extra = desugar_body ctx id ext locals items sig_hoisted in
      let contract, gen_nodes2 = desugar_contract ~extra ctx id fun_ids contract in
      let gen_nodes = sig_gen_nodes @ gen_nodes_body in
      decls @ gen_nodes @ gen_nodes2 @
      [A.FuncDecl (span, (id, ext, opac, params, inputs', outputs', locals, items, contract), is_rec)]
    | A.ContractNodeDecl (_, (id, params, inputs, outputs, contract)),
      A.ContractNodeDecl (span, (_, _, inputs', outputs', _)) ->
      let ctx = Chk.add_io_node_ctx ctx id params inputs outputs in
      let contract, gen_nodes =
        desugar_contract ~extra:sig_hoisted ctx id fun_ids (Some contract)
      in
      let contract = match contract with
      | Some contract -> contract
      | None -> assert false in (* Must have a contract *)
      let gen_nodes = sig_gen_nodes @ gen_nodes in
      decls @ gen_nodes @ [A.ContractNodeDecl (span, (id, params, inputs', outputs', contract))] 
    | decl, _ -> decl :: decls
  ) [] decls sigs in 
  decls

(* A global constant definition and the expressions of a global type
   declaration are constant positions that no node declaration reaches, so the
   obligations of the constructions in them are carried by fresh global
   constants. Each is declared before the declaration it comes from, which the
   dependency order already places after everything it mentions. *)
let global_const_subtype_checks: Ctx.tc_context -> A.declaration list -> (A.declaration list * A.declaration list, [> error]) result =
fun ctx decls ->
  let checks_of decl =
    (* The declaration the obligations come from, which names their analyses *)
    let source = match decl with
      | A.ConstDecl (_, (A.TypedConst (_, id, _, _) | A.UntypedConst (_, id, _)
                        | A.FreeConst (_, id, _)))
      | A.TypeDecl (_, (A.AliasType (_, id, _, _) | A.FreeType (_, id))) -> Some id
      | A.NodeDecl _ | A.FuncDecl _ | A.ContractNodeDecl _
      | A.NodeParamInst _ -> None
    in
    (* The type parameters of a polymorphic type declaration are not in scope at
       top level, so an obligation mentioning one has no constant to go on *)
    let ty_params = match decl with
      | A.TypeDecl (_, A.AliasType (_, _, params, _)) -> Ctx.SI.of_list params
      | A.TypeDecl (_, A.FreeType _) | A.ConstDecl _ | A.NodeDecl _
      | A.FuncDecl _ | A.ContractNodeDecl _ | A.NodeParamInst _ -> Ctx.SI.empty
    in
    let in_scope (_, _, e, ty) =
      Ctx.SI.disjoint ty_params
        (Ctx.SI.union (ty_names_of_type ty) (ty_names_of_expr e))
    in
    let (), hoisted = collecting_hoisted (fun () ->
      match decl with
      | A.ConstDecl (_, A.TypedConst (_, _, e, ty)) ->
        hoist_in_const_expr ~covered:(covered_constructions ctx None ty e) ctx None e;
        hoist_in_const_type ctx None ty
      | A.ConstDecl (_, A.UntypedConst (_, _, e)) -> hoist_in_const_expr ctx None e
      | A.ConstDecl (_, A.FreeConst (_, _, ty))
      | A.TypeDecl (_, A.AliasType (_, _, _, ty)) -> hoist_in_const_type ctx None ty
      | A.TypeDecl (_, A.FreeType _) | A.NodeDecl _ | A.FuncDecl _
      | A.ContractNodeDecl _ | A.NodeParamInst _ -> ())
    in
    let kept, out_of_scope = List.partition in_scope (dedup_hoisted hoisted) in
    List.iter (fun (_, pos, _, _) -> defer_type_parameter_refusal pos) out_of_scope;
    let checks =
      List.concat_map (fun (carrier, pos, e, ty) ->
        match carrier with
        | Constant ->
          [A.ConstDecl ({ A.start_pos = pos; A.end_pos = pos },
                        const_check_decl ?source (pos, e, ty))]
        (* The global walk is given no variable carrier: a constant definition
           and a type declaration hold constant expressions only *)
        | Variable -> []
      ) kept
    in
    checks, checks @ [decl]
  in
  (* The global declarations are type checked before this pass, so a refusal
     here stands at once; the ones gen_nodes collects wait for type checking *)
  let saved = !deferred_errors in
  deferred_errors := [];
  let checks, decls = List.map checks_of decls |> List.split in
  let refused = List.rev !deferred_errors in
  deferred_errors := saved;
  match refused with
  | [] -> Ok (List.concat decls, List.concat checks)
  | (pos, kind) :: _ -> Error (`LustreGenNodesError (pos, kind))

let gen_nodes: Ctx.tc_context -> A.declaration list
  -> (A.declaration list * [> error] option, [> error]) result =
fun ctx decls ->
  deferred_errors := [];
  param_tys := NI.Map.empty;
  HString.HStringHashtbl.reset renamed_binders;
  Fun.protect
    ~finally:(fun () ->
      deferred_errors := []; param_tys := NI.Map.empty;
      HString.HStringHashtbl.reset renamed_binders)
  @@ fun () ->
  try
    let decls = gen_nodes_of_decls ctx decls in
    let deferred =
      match List.rev !deferred_errors with
      | [] -> None
      | (pos, kind) :: _ -> Some (`LustreGenNodesError (pos, kind))
    in
    Ok (decls, deferred)
  with Gen_nodes_error (pos, kind) -> Error (`LustreGenNodesError (pos, kind))
