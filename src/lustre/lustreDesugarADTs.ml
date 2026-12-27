(* This file is part of the Kind 2 model checker.

   Copyright (c) 2026 by the Board of Trustees of the University of Iowa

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

(* Desugaring of non-recursive algebraic data types (ADTs) to records.

    For each ADT declaration
      type T = C0 | C1(t1_0, t1_1) | C2(t2_0)
    we produce a discriminant enum type and an equivalent record type:
      type T_tag = C0 | C1 | C2;
      type T = { T_tag: T_tag;
                 C1_0: t1_0; C1_1: t1_1;
                 C2_0: t2_0 }
    where the enum tag field encodes the active constructor and the
    payload fields for non-selected constructors carry the default value of
    their type.  An ADT whose every constructor is nullary has no payload to
    store, so it collapses to the discriminant enum alone; this is how an
    'enum' declaration, parsed as an all-nullary ADT, reaches the rest of the
    pipeline.  Every ADT value is kept in this canonical form: constructor
    applications fill the inactive payload slots with defaults, and free
    values (inputs, oracles, undefined outputs, free constants, quantified
    variables) are constrained with [mk_canonical_exprs].  Equality and
    set/map membership on ADT values can therefore be plain structural
    operations on the record.

    A selector [e.f] applied to a value built with a constructor other than
    the one declaring [f] yields an arbitrary value that is fixed for a given
    ADT value; it is not the default the record holds.  The selector stays
    marked as such ([LA.Selector]); the normalizer, which knows the enclosing
    lazy guards of every selector, turns it into a plain record projection
    when a guard establishes its constructor, and LustreNodeGen compiles the
    other ones into a projection guarded by the tag, with an uninterpreted
    function of the value in the other case.  The projections a match arm
    substitutes for its pattern variables are plain: the arm establishes the
    constructor.

    ADTTerm expressions and Match expressions are desugared during
    normalization: ADTTerm becomes a RecordExpr, and Match becomes
    a nested ITE chain on the tag field.

    This module handles the pre-pass (TypeDecl transformation and context
    update) and exports shared infrastructure used by the normalizer. *)

module LA = LustreAst
module LH = LustreAstHelpers
module LRB = LustreRenameBinders
module Ctx = TypeCheckerContext
module HStringMap = HString.HStringMap

type adt_info = {
  type_name : HString.t;

  (* type parameters of the ADT declaration (for polymorphic ADTs) *)
  type_params : HString.t list;

  (* name of the tag field in the record *)
  disc_field : HString.t;

  (* name of the generated enum type for the discriminant *)
  disc_enum : HString.t;

  (* ordered list of constructor names, also used as enum variant names *)
  ctor_variants : HString.t list;

  (* constructor name -> ordered list of (payload_field_name, field_type) *)
  ctor_fields : (HString.t * LA.lustre_type) list HStringMap.t;

  (* all payload fields across all constructors, in declaration order *)
  all_payload_fields : (HString.t * LA.lustre_type) list;

  (* every payload field as (constructor, user-written name, internal record
     field name) *)
  field_names : (HString.t * HString.t * HString.t) list;

  (* true iff the ADT directly references itself in a constructor field *)
  is_recursive : bool;
}

type adt_map = adt_info HStringMap.t

(* Generated names carry the "." prefix every Kind 2-generated name does: a
   source identifier cannot start with one, so they cannot collide with a
   user-written record field. *)
let generated_name s = HString.mk_hstring ("." ^ s)

let is_generated_type_name id =
  let s = HString.string_of_hstring id in
  String.length s > 0 && s.[0] = '.'

let disc_field_stem type_name = HString.string_of_hstring type_name ^ "_tag"

let disc_field_name type_name = generated_name (disc_field_stem type_name)

(* The internal record field names of the payload fields of an ADT, as
   (constructor, user-written name, internal name, type): the constructor's
   name and the field's joined by "_", made unique when two such names
   coincide with each other or with the discriminant (A_B(x) and A(B_x) both
   give ".A_B_x") by a numeric suffix that no other field's name carries. *)
let payload_field_names type_name ctors =
  let naive ctor fld =
    HString.string_of_hstring ctor ^ "_" ^ HString.string_of_hstring fld
  in
  let fields =
    List.concat_map (fun (ctor, fields) ->
      List.map (fun (fld, ty) -> (ctor, fld, ty, naive ctor fld)) fields
    ) ctors
  in
  let naive_names = List.map (fun (_, _, _, n) -> n) fields in
  let taken = Hashtbl.create 7 in
  Hashtbl.add taken (disc_field_stem type_name) ();
  List.map (fun (ctor, fld, ty, name) ->
    let rec unique k =
      let cand = if k = 0 then name else name ^ "_" ^ string_of_int k in
      if Hashtbl.mem taken cand || (k > 0 && List.mem cand naive_names)
      then unique (k + 1)
      else cand
    in
    let name = unique 0 in
    Hashtbl.add taken name ();
    (ctor, fld, generated_name name, ty)
  ) fields

(* Internal record field name of the payload field [user_fname] of [ctor] *)
let payload_field_name_of info ctor user_fname =
  match
    List.find_opt (fun (c, u, _) ->
      HString.equal c ctor && HString.equal u user_fname
    ) info.field_names
  with
  | Some (_, _, internal) -> internal
  | None -> assert false

(* The constructor whose payload field has the internal name [fname], if
   any (the discriminant field has none) *)
let ctor_of_payload_field info fname =
  List.find_map (fun (c, _, i) ->
    if HString.equal i fname then Some c else None
  ) info.field_names

(* User-written name of the payload field with internal name [fname] *)
let user_field_name_of info fname =
  match List.find_opt (fun (_, _, i) -> HString.equal i fname) info.field_names with
  | Some (_, user, _) -> user
  | None -> assert false

let build_adt_info type_name type_params ctors ~is_recursive =
  let disc_field = disc_field_name type_name in
  let disc_enum = disc_field_name type_name in
  let ctor_variants = List.map fst ctors in
  let named = payload_field_names type_name ctors in
  let ctor_fields =
    List.fold_left (fun m (ctor, _) ->
      let named_fields =
        List.filter_map (fun (c, _, internal, ty) ->
          if HString.equal c ctor then Some (internal, ty) else None
        ) named
      in
      HStringMap.add ctor named_fields m
    ) HStringMap.empty ctors
  in
  let all_payload_fields = List.map (fun (_, _, internal, ty) -> (internal, ty)) named in
  let field_names = List.map (fun (c, u, internal, _) -> (c, u, internal)) named in
  { type_name; type_params; disc_field; disc_enum; ctor_variants; ctor_fields;
    all_payload_fields; field_names; is_recursive }

(* True if any constructor field type directly references type_name itself. *)
let is_directly_recursive = LH.is_directly_recursive_adt

(* Collect all ADT type declarations from a program into an adt_map. *)
let build_adt_map decls =
  List.fold_left (fun m decl ->
    match decl with
    | LA.TypeDecl (_, LA.AliasType (_, name, ty_params, LA.ADT (_, _, ctors))) ->
      let is_recursive = is_directly_recursive name ctors in
      HStringMap.add name (build_adt_info name ty_params ctors ~is_recursive) m
    | _ -> m
  ) HStringMap.empty decls

(* A non-recursive, unparameterized datatype whose every constructor is
   nullary needs no record wrapper: it is its own discriminant enum, which is
   also how an 'enum' declaration reaches the rest of the pipeline. *)
let is_enum_like info =
  not info.is_recursive && info.all_payload_fields = [] && info.type_params = []

(* The name of the enum a non-recursive datatype's constructors are variants
   of: the type itself when it collapses to an enum, else the generated
   discriminant type of its record encoding. *)
let enum_name_of info =
  if is_enum_like info then info.type_name else info.disc_enum

(* The type a non-recursive ADT is encoded as: an enum when every constructor
   is nullary, otherwise a record of the discriminant and the payload fields. *)
let type_of_adt pos ?(ty_args = []) info =
  if is_enum_like info then
    LA.EnumType (pos, info.type_name, info.ctor_variants)
  else
  let subst =
    if List.length info.type_params = List.length ty_args
    then List.combine info.type_params ty_args
    else []
  in
  let disc_fld = (pos, info.disc_field, LA.UserType (pos, [], info.disc_enum)) in
  let payload_flds =
    List.map (fun (fname, ftype) ->
      (pos, fname, LH.apply_type_subst_in_type subst ftype)
    ) info.all_payload_fields
  in
  LA.RecordType (pos, info.type_name, disc_fld :: payload_flds)

(* The discriminant of an expression: the tag field of the record encoding, or
   the value itself when the ADT collapses to an enum. *)
let tag_of pos info scrut =
  if is_enum_like info then scrut
  else LA.FieldProject (pos, scrut, info.disc_field, LA.RecordField)

(* Direct lookup: only matches types that are themselves an ADT name.
   Used by desugar_type so that a UserType aliasing a refinement-of-ADT is
   NOT replaced with the bare record type (the refinement wrapper must be kept). *)
let adt_info_of_type_direct adt_map ty =
  match ty with
  | LA.UserType (_, _, name) -> HStringMap.find_opt name adt_map
  | LA.ADT (_, name, _) -> HStringMap.find_opt name adt_map
  | _ -> None

(* Full lookup: traverses type synonyms and refinement types to find the
   underlying ADT.  Used by desugar_expr (Match) and collect_pattern_constraints
   where the scrutinee may have a refinement type that wraps an ADT. *)
let rec adt_info_of_type ctx adt_map ty =
  match ty with
  | LA.UserType (_, ty_args, name) ->
    (match HStringMap.find_opt name adt_map with
    | Some _ as r -> r
    | None ->
      match Ctx.lookup_ty_syn ctx name ty_args with
      | Some expanded -> adt_info_of_type ctx adt_map expanded
      | None -> None)
  | LA.ADT (_, name, _) -> HStringMap.find_opt name adt_map
  | LA.RefinementType (_, (_, _, inner_ty), _) -> adt_info_of_type ctx adt_map inner_ty
  | _ -> None

(* Recursively collect the conjunction of tag equality conditions and the
   variable->field-projection substitutions imposed by a (possibly nested)
   constructor pattern.  Returns (conditions, substitutions). *)
let rec collect_pattern_constraints pos ctx adt_map info scrut pat =
  match pat with
  | LA.VarPat (_, name) -> ([], [(name, scrut)])
  | LA.Pat (_, name, sub_pats) ->
  if List.mem name info.ctor_variants then
    let ctor = name in
    let outer_cond =
      if info.is_recursive then
        LA.ADTTester (pos, scrut, ctor)
      else
        LA.CompOp (pos, LA.Eq, tag_of pos info scrut, LA.Ident (pos, ctor))
    in
    let ctor_fields =
      match HStringMap.find_opt ctor info.ctor_fields with
      | Some fs -> fs
      | None -> []
    in
    let sub_conds, sub_subs =
      List.fold_left2 (fun (conds, subs) (fname, ftype) sub_pat ->
        let field_expr =
          if info.is_recursive then
            let pk =
              LA.Selector (LA.Kind2Generated, LA.UserType (pos, [], info.type_name), ctor)
            in
            (* Recursive datatypes keep the user-written field names *)
            LA.FieldProject (pos, scrut, user_field_name_of info fname, pk)
          else
            LA.FieldProject (pos, scrut, fname, LA.RecordField)
        in
        match sub_pat with
        | LA.VarPat (_, sub_name) ->
          (conds, subs @ [(sub_name, field_expr)])
        | LA.Pat (_, sub_name, _) ->
          (match adt_info_of_type ctx adt_map ftype with
          | Some sub_info when List.mem sub_name sub_info.ctor_variants ->
            let (c, s) = collect_pattern_constraints pos ctx adt_map sub_info field_expr sub_pat in
            (conds @ c, subs @ s)
          | _ -> assert false)
      ) ([], []) ctor_fields sub_pats
    in
    (outer_cond :: sub_conds, sub_subs)
  else
    ([], [(name, scrut)])

(* Desugar a single match arm into a (condition option, body) pair.
   Substitutes pattern variables with field projections in body.  The body must
   already be desugared: the projections substituted in mention the desugared
   scrutinee, which must not be desugared a second time. *)
let desugar_arm pos ctx adt_map info scrut pat body =
  let (conds, subs) = collect_pattern_constraints pos ctx adt_map info scrut pat in
  let body = LH.apply_subst_in_expr subs body in
  match conds with
  | [] -> (None, body)
  | first :: rest ->
    let cond = List.fold_left (fun acc c -> LA.BinaryOp (pos, LA.And, acc, c)) first rest in
    (Some cond, body)

(* Build a nested ITE from a list of (condition option, body) pairs. *)
let rec build_ite pos arms =
  match arms with
  | [] -> assert false
  (* A catch-all arm is always last: any arm following it is useless, which
     LustreCheckMatchExpressions rejects *)
  | (None, _) :: _ :: _ -> assert false 
  (* The match is exhaustive, so the last arm covers everything left uncovered *)
  | [(_, body)] -> body 
  | (Some cond, body) :: rest ->
    LA.TernaryOp (pos, LA.LazyIte, cond, body, build_ite pos rest)

(* Register an enum type and its variants in the context, as the type checker
   does for an enum declaration: each variant is both a value of the enum type
   and a global constant. *)
let add_enum_to_context ctx pos name variants =
  let enum_user_ty = LA.UserType (pos, [], name) in
  let enum_ty = LA.EnumType (pos, name, variants) in
  let ctx = Ctx.add_enum_variants ctx name variants in
  let ctx = Ctx.add_ty_syn ctx name enum_ty in
  let ctx = Ctx.add_ty_decl ctx name in
  let bindings =
    List.concat_map (fun v ->
      [ Ctx.singleton_ty v enum_user_ty;
        Ctx.singleton_const v (LA.Ident (pos, v)) enum_user_ty Global ]
    ) variants
  in
  List.fold_left Ctx.union ctx bindings

let update_context adt_map ctx =
  HStringMap.fold (fun type_name info acc_ctx ->
    if info.is_recursive then acc_ctx
    else
    let pos = Lib.dummy_pos in
    let acc_ctx = add_enum_to_context acc_ctx pos (enum_name_of info) info.ctor_variants in
    let acc_ctx =
      if is_enum_like info then acc_ctx
      else Ctx.add_ty_syn acc_ctx type_name (type_of_adt pos info)
    in
    List.fold_left Ctx.remove_adt_ctor acc_ctx info.ctor_variants
  ) adt_map ctx

(* A name a source Lustre identifier cannot have, as the generated bound
   variables of a quantifier do *)
let starts_with_digit s = String.length s > 0 && s.[0] >= '0' && s.[0] <= '9'

(* A bound variable is Kind 2-generated, with no name the user wrote, iff its
   name starts with a digit; a source identifier cannot *)
let is_generated_bound_var id = starts_with_digit (HString.string_of_hstring id)

let canonical_var_count = ref 0

let canonical_var_suffix = "_canon"

(* A fresh Kind 2-generated bound variable for the constraints of the
   canonical form, "<n>_canon" *)
let fresh_canonical_var () =
  incr canonical_var_count;
  HString.mk_hstring (string_of_int !canonical_var_count ^ canonical_var_suffix)

(* Whether a bound variable was introduced by [fresh_canonical_var]. The shape
   of the names it generates is spelled out rather than deferred to
   [is_generated_bound_var]: a source identifier may well end in "_canon", and
   a later widening of what counts as generated must not turn one of those
   into a variable the canonical-form restriction skips. *)
let is_canonical_bound_var id =
  let s = HString.string_of_hstring id in
  let n = String.length canonical_var_suffix in
  starts_with_digit s
  && String.length s > n && String.sub s (String.length s - n) n = canonical_var_suffix

(* Generate the default value of a type, held by the payload fields of the
   non-selected constructors of an ADT value in canonical form. *)
let rec default_value ctx adt_map pos ty =
  let ty = desugar_type pos ctx adt_map ty in
  match ty with
  | LA.Bool _ -> LA.Const (pos, LA.False)
  | LA.Int _ -> LA.Const (pos, LA.Num (HString.mk_hstring "0"))
  | LA.SBitVector (_, n) ->
    LA.ConvOp (pos, LA.ToBV n, LA.Const (pos, LA.Num (HString.mk_hstring "0")))
  | LA.UBitVector (_, n) ->
    LA.ConvOp (pos, LA.ToUBV n, LA.Const (pos, LA.Num (HString.mk_hstring "0")))
  | LA.Real _ -> LA.Const (pos, LA.Dec (HString.mk_hstring "0.0"))
  | LA.EnumType (_, _, v :: _) -> LA.Ident (pos, v)
  | LA.EnumType (_, _, []) -> assert false
  | LA.RecordType (_, rname, fields) ->
    LA.RecordExpr (pos, rname, [],
      List.map (fun (_, fname, ftype) -> (fname, default_value ctx adt_map pos ftype)) fields)
  | LA.TupleType (_, tys) ->
    LA.GroupExpr (pos, LA.TupleExpr, List.map (default_value ctx adt_map pos) tys)
  | LA.GroupType (_, tys) ->
    LA.GroupExpr (pos, LA.ExprList, List.map (default_value ctx adt_map pos) tys)
  | LA.ArrayType (_, (ety, size)) ->
    LA.ArrayConstr (pos, default_value ctx adt_map pos ety, size)
  | LA.UserType (_, ty_args, name) -> (
    match HStringMap.find_opt name adt_map with
    (* A recursive ADT stays an SMT-LIB datatype; its default is built from the
       instantiation's field types, so that the term names the right one *)
    | Some info when info.is_recursive ->
      let subst =
        if List.length info.type_params = List.length ty_args
        then List.combine info.type_params ty_args else []
      in
      let ctors =
        List.map (fun ctor ->
          (ctor,
           match HStringMap.find_opt ctor info.ctor_fields with
           | Some fs -> List.map (fun (_, ty) -> LH.apply_type_subst_in_type subst ty) fs
           | None -> [])
        ) info.ctor_variants
      in
      default_adt_term ctx adt_map pos name ty_args
        (declared_and_instance adt_map name ctors)
    | Some _ | None ->
      match Ctx.lookup_ty_syn_body ctx name ty_args with
      | Some (LA.UserType (_, _, name')) when HString.equal name' name -> assert false
      | Some link -> default_value ctx adt_map pos link
      | None -> assert false)
  | LA.Set (_, _, ty) -> LA.EmptySet (pos, Some ty)
  | LA.Map (_, _, kt, vt) -> LA.EmptyMap (pos, Some (kt, vt))
  | LA.RefinementType (_, (_, _, inner_ty), _) -> default_value ctx adt_map pos inner_ty
  | LA.History (_, id) ->
    (match Ctx.lookup_ty ctx id with
    | Some expanded -> default_value ctx adt_map pos expanded
    | None -> assert false)
  | LA.AbstractType _ -> LA.AbstractSymConst (pos, ty)
  | LA.TArr _ -> assert false
  | LA.ADT (_, name, ctors) ->
    let ctors = List.map (fun (ctor, fields) -> (ctor, List.map snd fields)) ctors in
    default_adt_term ctx adt_map pos name []
      (declared_and_instance adt_map name ctors)

(* Each constructor's field types paired with the declared ones: once the type
   arguments are substituted in, only the declaration says which are self-references *)
and declared_and_instance adt_map name ctors =
  let declared ctor =
    match HStringMap.find_opt name adt_map with
    | Some info -> HStringMap.find_opt ctor info.ctor_fields
    | None -> None
  in
  List.map (fun (ctor, ftys) ->
    match declared ctor with
    | Some dfs when List.length dfs = List.length ftys ->
      (ctor, List.combine (List.map snd dfs) ftys)
    | Some _ | None -> (ctor, List.map (fun ty -> (ty, ty)) ftys)
  ) ctors

(* Recursive ADTs stay as SMT-LIB datatypes. Use the first leaf constructor
   (one with no self-recursive fields) as the default "junk" value.  This junk
   is only placed in payload slots of non-recursive ADT records where the
   discriminant guarantees it is never accessed, so any value is correct. *)
and default_adt_term ctx adt_map pos name ty_args ctors =
  let is_self_recursive (declared, _) = LH.is_direct_self_reference name declared in
  match List.find_opt
          (fun (_, fields) -> not (List.exists is_self_recursive fields)) ctors with
  | Some (ctor, fields) ->
    LA.ADTTerm (pos, ty_args, ctor,
      List.map (fun (_, ty) -> default_value ctx adt_map pos ty) fields)
  | None -> assert false

(* Replace every ADT type with its desugared record equivalent. *)
and desugar_type pos ctx adt_map ty =
  match ty with
  | LA.ADT (_, name, cons) ->
    if is_directly_recursive name cons then 
      ty 
    else 
      (* The fields are the instance's, but whether the type collapses to an
         enum depends on the declaration's type parameters *)
      let type_params =
        match HStringMap.find_opt name adt_map with
        | Some info -> info.type_params
        | None -> []
      in
      type_of_adt pos (build_adt_info name type_params cons ~is_recursive:false)
  | LA.RefinementType (p, (p2, id, t), e) ->
    LA.RefinementType (p, (p2, id, desugar_type pos ctx adt_map t), desugar_expr ctx adt_map e)
  | _ ->
  match adt_info_of_type_direct adt_map ty with
  | Some adt_info when adt_info.is_recursive -> ty
  | Some adt_info ->
    let ty_args = match ty with
      | LA.UserType (_, args, _) -> List.map (desugar_type pos ctx adt_map) args
      | _ -> []
    in
    type_of_adt pos ~ty_args adt_info
  | None ->
    let ds = desugar_type pos ctx adt_map in
    match ty with
    | LA.Bool _ | LA.Int _ | LA.Real _
    | LA.SBitVector _ | LA.UBitVector _
    | LA.AbstractType _
    | LA.EnumType _ | LA.History _ -> ty
    | LA.UserType (p, params, name) ->
      LA.UserType (p, List.map ds params, name)
    | LA.TupleType (p, ts) -> LA.TupleType (p, List.map ds ts)
    | LA.GroupType (p, ts) -> LA.GroupType (p, List.map ds ts)
    | LA.RecordType (p, n, fields) ->
      LA.RecordType (p, n,
        List.map (fun (fp, fn, ft) -> (fp, fn, ds ft)) fields)
    | LA.ArrayType (p, (t, e)) -> LA.ArrayType (p, (ds t, desugar_expr ctx adt_map e))
    | LA.TArr (p, t1, t2) -> LA.TArr (p, ds t1, ds t2)
    | LA.Map (p, inf, kt, vt) -> LA.Map (p, inf, ds kt, ds vt)
    | LA.Set (p, inf, t) -> LA.Set (p, inf, ds t)
    | LA.RefinementType _ -> assert false (* handled above *)
    | LA.ADT _ -> assert false (* unreachable: handled above *)

(* Constraints stating that [expr], of type [ty], is the default value of its
   type (see [default_value]), as equalities on the scalar leaves of the value:
   an array is default when all its elements are, a set or map when it is
   empty, and a record, tuple or ADT value when its fields are.  Unlike an
   equality with [default_value ctx adt_map pos ty], this needs no container
   literal and so can be compiled outside of the normalizer. *)
(* The constraints [mk] yields on the components of [expr], of the compound
   type [ty]: the fields of a record, the components of a tuple, the elements
   of an array (under a quantifier over its indexes), the value of a
   refinement type, a type synonym or a history type. None when [ty] is not
   compound in that sense. *)
and over_components ctx adt_map pos mk expr ty =
  match ty with
  | LA.RecordType (_, _, fields) ->
    Some (List.concat_map (fun (_, fname, ftype) ->
      mk (LA.FieldProject (pos, expr, fname, LA.RecordField)) ftype
    ) fields)
  | LA.TupleType (_, tys) | LA.GroupType (_, tys) ->
    Some (List.concat (List.mapi (fun i t ->
      let i = LA.Const (pos, LA.Num (HString.mk_hstring (string_of_int i))) in
      mk (LA.IndexAccess (pos, expr, i, LA.Tuple)) t
    ) tys))
  | LA.ArrayType (_, (ety, len)) ->
    let i = fresh_canonical_var () in
    let ie = LA.Ident (pos, i) in
    let in_bounds =
      LA.BinaryOp (pos, LA.And,
        LA.CompOp (pos, LA.Lte, LA.Const (pos, LA.Num (HString.mk_hstring "0")), ie),
        LA.CompOp (pos, LA.Lt, ie, len))
    in
    Some (List.map (fun c ->
      LA.Quantifier (pos, LA.Forall, [(pos, i, LA.Int pos)],
        LA.BinaryOp (pos, LA.Impl, in_bounds, c))
    ) (mk (LA.IndexAccess (pos, expr, ie, LA.Array)) ety))
  | LA.RefinementType (_, (_, _, t), _) -> Some (mk expr t)
  | LA.History (_, id) ->
    Some (match Ctx.lookup_ty ctx id with Some t -> mk expr t | None -> [])
  (* A recursive ADT is a single SMT-LIB datatype value, not a structure of
     components, and expanding its name does not terminate *)
  | LA.UserType (_, _, name)
    when (match HStringMap.find_opt name adt_map with
          | Some info -> info.is_recursive
          | None -> false) -> None
  | LA.UserType _ ->
    (match Ctx.expand_type_syn ctx ty with
    | LA.UserType _ -> None
    | expanded -> Some (mk expr expanded))
  | LA.ADT _ | LA.TArr _ | LA.Set _ | LA.Map _
  | LA.Bool _ | LA.Int _ | LA.Real _ | LA.EnumType _ | LA.AbstractType _
  | LA.SBitVector _ | LA.UBitVector _ -> None

and mk_is_default ctx adt_map pos expr ty =
  let mk = mk_is_default ctx adt_map pos in
  (* forall (k: kt) not (k in expr) *)
  let empty kind kt =
    let k = fresh_canonical_var () in
    let ke = LA.Ident (pos, k) in
    [LA.Quantifier (pos, LA.Forall, [(pos, k, kt)],
       LA.UnaryOp (pos, LA.Not, LA.BinaryOp (pos, LA.In kind, ke, expr)))]
  in
  let ty = desugar_type pos ctx adt_map ty in
  match ty with
  | LA.Set (_, _, kt) -> empty LA.Set kt
  | LA.Map (_, _, kt, _) -> empty LA.Map kt
  | _ ->
    match over_components ctx adt_map pos mk expr ty with
    | Some cs -> cs
    | None -> [LA.CompOp (pos, LA.Eq, expr, default_value ctx adt_map pos ty)]

(* Constraints stating that every ADT value reachable from [expr], of type
   [ty], is in canonical form: for each constructor other than the active one,
   its payload slots hold the default value of their type (see
   [default_value]).  Values inside records, tuples, arrays, sets and maps are
   reached through projections, and quantifiers over indexes or keys; a set or
   map may only hold canonical keys.  Recursive ADTs are SMT-LIB datatypes with
   no inactive slots, so they contribute nothing.  The bound variables
   introduced here are Kind 2-generated names (see [is_generated_bound_var]). *)
and mk_canonical_exprs ctx adt_map pos expr ty =
  let mk = mk_canonical_exprs ctx adt_map pos in
  let conj = function
    | [] -> LA.Const (pos, LA.True)
    | c :: cs -> List.fold_left (fun acc c -> LA.BinaryOp (pos, LA.And, acc, c)) c cs
  in
  (* forall (x: kt) not canonical(x) => not (x in expr) *)
  let only_canonical_keys kind kt =
    let x = fresh_canonical_var () in
    let xe = LA.Ident (pos, x) in
    match mk xe kt with
    | [] -> []
    | cs ->
      [LA.Quantifier (pos, LA.Forall, [(pos, x, kt)],
         LA.BinaryOp (pos, LA.Impl,
           LA.UnaryOp (pos, LA.Not, conj cs),
           LA.UnaryOp (pos, LA.Not, LA.BinaryOp (pos, LA.In kind, xe, expr))))]
  in
  match ty with
  | LA.RecordType (_, rname, fields)
    when (match HStringMap.find_opt rname adt_map with
          | Some info -> not info.is_recursive
          | None -> false) ->
    let info = HStringMap.find rname adt_map in
    let tag = tag_of pos info expr in
    List.concat_map (fun (_, fname, ftype) ->
      if HString.equal fname info.disc_field then []
      else
        let fexpr = LA.FieldProject (pos, expr, fname, LA.RecordField) in
        let ctor =
          match ctor_of_payload_field info fname with
          | Some c -> c
          | None -> assert false
        in
        let inactive = LA.CompOp (pos, LA.Neq, tag, LA.Ident (pos, ctor)) in
        List.map (fun is_default ->
          LA.BinaryOp (pos, LA.Impl, inactive, is_default)
        ) (mk_is_default ctx adt_map pos fexpr ftype)
        @ mk fexpr ftype
    ) fields
  | LA.Set (_, _, kt) -> only_canonical_keys LA.Set kt
  | LA.Map (_, _, kt, vt) ->
    let values =
      let k = fresh_canonical_var () in
      let ke = LA.Ident (pos, k) in
      List.map (fun c ->
        LA.Quantifier (pos, LA.Forall, [(pos, k, kt)],
          LA.BinaryOp (pos, LA.Impl, LA.BinaryOp (pos, LA.In LA.Map, ke, expr), c))
      ) (mk (LA.IndexAccess (pos, expr, ke, LA.Map)) vt)
    in
    only_canonical_keys LA.Map kt @ values
  | _ ->
    match over_components ctx adt_map pos mk expr ty with
    | Some cs -> cs
    | None -> []

(* Desugar ADTTerm and Match expressions throughout an expression. *)
and desugar_expr ctx adt_map expr =
  let r e = desugar_expr ctx adt_map e in
  let rlist es = List.map r es in
  let rilist ies = List.map (fun (i, e) -> (i, r e)) ies in
  let rloi = function
    | LA.Label _ as l -> l
    | LA.Index (p, e, k) -> LA.Index (p, r e, k)
    | LA.MapIndex (p, e) -> LA.MapIndex (p, r e)
    | LA.SetIndex (p, e) -> LA.SetIndex (p, r e)
    | LA.GenericIndex (p, e) -> LA.GenericIndex (p, r e)
  in
  match expr with
  | LA.Restart _ -> assert false (* desugared in lustreGenNodes *)
  | LA.ADTTerm (pos, ty_args, ctor, args) ->
    let args' = rlist args in
    let adt_info =
      HStringMap.fold (fun _ info acc ->
        match acc with Some _ -> acc | None ->
          if HStringMap.mem ctor info.ctor_fields then Some info else None
      ) adt_map None
      |> (function Some i -> i | None -> assert false)
    in
    if adt_info.is_recursive then
      LA.ADTTerm (pos, ty_args, ctor, args')
    (* A constructor of an ADT that collapses to an enum is an enum variant *)
    else if is_enum_like adt_info then
      LA.Ident (pos, ctor)
    else
    let ty_args' = List.map (desugar_type pos ctx adt_map) ty_args in
    let subst =
      if List.length adt_info.type_params = List.length ty_args'
      then List.combine adt_info.type_params ty_args'
      else []
    in
    let inst_fields fields =
      List.map (fun (fn, ft) -> (fn, LH.apply_type_subst_in_type subst ft)) fields
    in
    let disc_e = LA.Ident (pos, ctor) in
    let this_ctor_fields = inst_fields (
      HStringMap.find_opt ctor adt_info.ctor_fields
      |> (function Some fs -> fs | None -> assert false))
    in
    let arg_map =
      List.combine (List.map fst this_ctor_fields) args'
      |> List.fold_left (fun m (fn, e) -> HStringMap.add fn e m) HStringMap.empty
    in
    let payload_pairs = List.map (fun (fname, ftype) ->
      match HStringMap.find_opt fname arg_map with
      | Some e -> (fname, e)
      | None -> (fname, default_value ctx adt_map pos ftype)
    ) (inst_fields adt_info.all_payload_fields) in
    LA.RecordExpr (pos, adt_info.type_name, ty_args',
      (adt_info.disc_field, disc_e) :: payload_pairs)
  | LA.Match (pos, scrut, arms, scrut_ty_opt) ->
    (* The type checker records the scrutinee's type in every match it checks *)
    let adt_info =
      (match scrut_ty_opt with
      | Some ty -> adt_info_of_type ctx adt_map ty
      | None -> None)
      |> (function Some i -> i | None -> assert false)
    in
    let scrut' = r scrut in
    let desugared_arms = List.map (fun (pat, body) ->
      desugar_arm pos ctx adt_map adt_info scrut' pat (r body)
    ) arms in
    build_ite pos desugared_arms
  | LA.ADTTester (pos, e, c) ->
    let adt_info =
      HStringMap.fold (fun _ info acc ->
        match acc with Some _ -> acc | None ->
          if List.mem c info.ctor_variants then Some info else None
      ) adt_map None
      |> (function Some i -> i | None -> assert false)
    in
    (* A tester on a type that is not encoded as a record stays a tester, so
       that it keeps printing as the user wrote it; LustreNodeGen compiles one
       on an enum to an equality with the constructor. *)
    if adt_info.is_recursive || is_enum_like adt_info then
      LA.ADTTester (pos, r e, c)
    else
      LA.CompOp (pos, LA.Eq,
        tag_of pos adt_info (r e),
        LA.Ident (pos, c))
  | LA.Ident _ | LA.ModeRef _ | LA.Const _ | LA.EmptyMap _ | LA.EmptySet _ | LA.Last _
  | LA.AbstractSymConst _ -> expr
  | LA.FieldProject (p, e, fld, LA.Selector (origin, adt_ty, ctor)) ->
    let e' = r e in
    let info = adt_info_of_type ctx adt_map adt_ty
      |> (function Some i -> i | None -> assert false)
    in
    (* The projection stays marked as a selector even once the ADT is encoded as
       a record, so the obligation can still name the owning constructor. *)
    let pk = LA.Selector (origin, LA.UserType (p, [], info.type_name), ctor) in
    (* Recursive datatypes keep the user-written field name; they are compiled
       to SMT datatypes rather than records *)
    if info.is_recursive then
      LA.FieldProject (p, e', fld, pk)
    else
      LA.FieldProject (p, e', payload_field_name_of info ctor fld, pk)
  | LA.FieldProject (p, e, i, LA.RecordField) ->
    LA.FieldProject (p, r e, i, LA.RecordField)
  | LA.FieldProject (p, e, i, LA.Unresolved) ->
    LA.FieldProject (p, r e, i, LA.Unresolved)
  | LA.UnaryOp (p, op, e) -> LA.UnaryOp (p, op, r e)
  | LA.BinaryOp (p, op, e1, e2) -> LA.BinaryOp (p, op, r e1, r e2)
  | LA.TernaryOp (p, op, e1, e2, e3) -> LA.TernaryOp (p, op, r e1, r e2, r e3)
  | LA.ConvOp (p, op, e) -> LA.ConvOp (p, op, r e)
  | LA.CompOp (p, op, e1, e2) -> LA.CompOp (p, op, r e1, r e2)
  | LA.RecordExpr (p, n, ps, flds) -> LA.RecordExpr (p, n, ps, rilist flds)
  | LA.GroupExpr (p, k, es) -> LA.GroupExpr (p, k, rlist es)
  | LA.StructUpdate (p, e1, idx, Some e2) ->
    LA.StructUpdate (p, r e1, List.map rloi idx, Some (r e2))
  | LA.StructUpdate (p, e, idx, None) ->
    LA.StructUpdate (p, r e, List.map rloi idx, None)
  | LA.ArrayConstr (p, e1, e2) -> LA.ArrayConstr (p, r e1, r e2)
  | LA.IndexAccess (p, e1, e2, k) -> LA.IndexAccess (p, r e1, r e2, k)
  | LA.Pre (p, e) -> LA.Pre (p, r e)
  | LA.Arrow (p, e1, e2) -> LA.Arrow (p, r e1, r e2)
  | LA.Fby (p, e1, e2) -> LA.Fby (p, r e1, r e2)
  | LA.TypeAscription (p, e, ty) -> LA.TypeAscription (p, r e, desugar_type p ctx adt_map ty)
  | LA.Call (p, ty_args, id, es) ->
    LA.Call (p, List.map (desugar_type p ctx adt_map) ty_args, id, rlist es)
  | LA.RestartEvery (p, id, es, e) -> LA.RestartEvery (p, id, rlist es, r e)
  | LA.ArrayComprehension _ -> assert false (* desugared in lustreDesugarArrayComprehensions *)
  | LA.Quantifier (p, k, idents, e) ->
    (* A bound variable of a type involving an ADT ranges over the canonical
       values of that type; LustreNodeGen.compile_quantifier restricts it, so
       that the property keeps its source form *)
    let idents' = List.map (fun (p, id, ty) -> (p, id, desugar_type p ctx adt_map ty)) idents in
    LA.Quantifier (p, k, idents', r e)
  | LA.Extract (p, e, ub, lb) -> LA.Extract (p, r e, ub, lb)
  | LA.AnyOp _ | LA.ChooseOp _ ->
    assert false (* desugared before this pipeline step *)

let desugar_const_decl ctx adt_map = function
  | LA.FreeConst (p, id, ty) -> LA.FreeConst (p, id, desugar_type p ctx adt_map ty)
  | LA.UntypedConst (p, id, e) -> LA.UntypedConst (p, id, desugar_expr ctx adt_map e)
  | LA.TypedConst (p, id, e, ty) ->
    LA.TypedConst (p, id, desugar_expr ctx adt_map e, desugar_type p ctx adt_map ty)

let desugar_contract_item ctx adt_map item =
  let r = desugar_expr ctx adt_map in
  let dt p ty = desugar_type p ctx adt_map ty in
  match item with
  | LA.Assume (p, n, s, e) -> LA.Assume (p, n, s, r e)
  | LA.Guarantee (p, n, s, e) -> LA.Guarantee (p, n, s, r e)
  | LA.Decreases (p, e) -> LA.Decreases (p, r e)
  | LA.Mode (p, n, requires, ensures) ->
    let r3 (p, n, e) = (p, n, r e) in
    LA.Mode (p, n, List.map r3 requires, List.map r3 ensures)
  | LA.ContractCall (p, name, ty_args, inputs, outputs) ->
    LA.ContractCall (p, name, List.map (dt p) ty_args, List.map r inputs, outputs)
  | LA.GhostConst cd -> LA.GhostConst (desugar_const_decl ctx adt_map cd)
  | LA.GhostVars (p, LA.GhostVarDec (p2, tis), e) ->
    let tis' = List.map (fun (p, id, ty) -> (p, id, dt p ty)) tis in
    LA.GhostVars (p, LA.GhostVarDec (p2, tis'), r e)
  | LA.GhostVars (p, LA.GhostArrayDef (p2, (p3, id, ty), is), e) ->
    LA.GhostVars (p, LA.GhostArrayDef (p2, (p3, id, dt p3 ty), is), r e)
  | LA.AssumptionVars _ as a -> a

let rec desugar_node_item ctx adt_map item =
  let r = desugar_expr ctx adt_map in
  match item with
  | LA.RestartBlock _ -> assert false (* desugared in lustreGenNodes *)
  | LA.Auto _ -> item
  | LA.Body (LA.Equation (p, lhs, e)) -> LA.Body (LA.Equation (p, lhs, r e))
  | LA.Body (LA.Assert (p, e)) -> LA.Body (LA.Assert (p, r e))
  | LA.AnnotMain _ as a -> a
  | LA.AnnotProperty (p, n, e, LA.Provided e2) ->
    LA.AnnotProperty (p, n, r e, LA.Provided (r e2))
  | LA.AnnotProperty (p, n, e, k) -> LA.AnnotProperty (p, n, r e, k)
  | LA.IfBlock (p, e, then_items, else_items) ->
    let di = desugar_node_item ctx adt_map in
    LA.IfBlock (p, r e, List.map di then_items, List.map di else_items)
  | LA.WhenBlock (p, e, then_items, else_items) ->
    let di = desugar_node_item ctx adt_map in
    LA.WhenBlock (p, r e, List.map di then_items, List.map di else_items)
  | LA.MatchBlock _ -> assert false (* desugared in lustreDesugarMatchBlocks *)
  | LA.FrameBlock (p, vars, eqs, items) ->
    let di = desugar_node_item ctx adt_map in
    let de = function
      | LA.Assert (p2, e) -> LA.Assert (p2, r e)
      | LA.Equation (p2, lhs, e) -> LA.Equation (p2, lhs, r e)
    in
    LA.FrameBlock (p, vars, List.map de eqs, List.map di items)

(* Bind a declaration's type parameters as abstract types, as the type checker does,
   so that defaults of values whose type mentions them stay placeholders *)
let add_ty_params ctx params =
  List.fold_left (fun acc p -> Ctx.add_ty_syn acc p (LA.AbstractType (Lib.dummy_pos, p)))
    ctx params

let desugar_node ctx adt_map (id, is_extern, opac, params, inputs, outputs, locals, items, contract) =
  let ctx = add_ty_params ctx params in
  let dt p ty = desugar_type p ctx adt_map ty in
  let di (p, id, ty, cl, c) = (p, id, dt p ty, cl, c) in
  let do_ (p, id, ty, cl) = (p, id, dt p ty, cl) in
  let dl = function
    | LA.NodeVarDecl (sp, (p, id, ty, cl)) -> LA.NodeVarDecl (sp, (p, id, dt p ty, cl))
    | LA.NodeConstDecl (sp, cd) -> LA.NodeConstDecl (sp, desugar_const_decl ctx adt_map cd)
  in
  let contract' = Option.map (fun (p, items) ->
    (p, List.map (desugar_contract_item ctx adt_map) items)
  ) contract in
  (id, is_extern, opac, params,
   List.map di inputs,
   List.map do_ outputs,
   List.map dl locals,
   List.map (desugar_node_item ctx adt_map) items,
   contract')

let desugar_contract_node ctx adt_map (id, params, inputs, outputs, (p, body)) =
  let ctx = add_ty_params ctx params in
  let dt pos ty = desugar_type pos ctx adt_map ty in
  let di (p, id, ty, cl, c) = (p, id, dt p ty, cl, c) in
  let do_ (p, id, ty, cl) = (p, id, dt p ty, cl) in
  (id, params,
   List.map di inputs,
   List.map do_ outputs,
   (p, List.map (desugar_contract_item ctx adt_map) body))

(* The record encoding is built from the constructor field types as declared,
   so nothing else reaches the expressions inside them; type names are kept. *)
let desugar_adt_field_types ctx adt_map =
  let field (fname, fty) = (fname, LH.map_lustre_ty (desugar_expr ctx adt_map) fty) in
  HStringMap.map (fun info ->
    { info with
      ctor_fields = HStringMap.map (List.map field) info.ctor_fields;
      all_payload_fields = List.map field info.all_payload_fields }
  ) adt_map

(* Desugar ADTs: TypeDecls → enum + record TypeDecls; ADTTerm/Match → RecordExpr/ITE.
   Returns transformed type/const decls, transformed node/contract decls, and updated context. *)
let desugar_adts ctx type_and_const_decls node_contract_decls =
  let adt_map = build_adt_map (type_and_const_decls @ node_contract_decls) in
  if HStringMap.is_empty adt_map then
    (type_and_const_decls, node_contract_decls, ctx, adt_map)
  else
    let adt_map = desugar_adt_field_types ctx adt_map in
    let ctx' = update_context adt_map ctx in
    let type_and_const_decls' = List.concat_map (fun decl ->
      match decl with
      | LA.TypeDecl (sp, LA.AliasType (_, name, ty_params, LA.ADT (pos, _, _))) ->
        (match HStringMap.find_opt name adt_map with
        | Some info when info.is_recursive -> [decl]
        (* An all-nullary datatype is the enum itself, so no separate
           discriminant type is declared for it *)
        | Some info when is_enum_like info ->
          [LA.TypeDecl (sp, LA.AliasType (pos, name, ty_params, type_of_adt pos info))]
        | Some info ->
          let enum_ty = LA.EnumType (pos, info.disc_enum, info.ctor_variants) in
          let enum_decl = LA.TypeDecl (sp, LA.AliasType (pos, info.disc_enum, [], enum_ty)) in
          let record_ty = type_of_adt pos info in
          let record_decl = LA.TypeDecl (sp, LA.AliasType (pos, name, ty_params, record_ty)) in
          [enum_decl; record_decl]
        | None -> assert false)
      | LA.TypeDecl (sp, LA.AliasType (p, name, ty_params, ty)) ->
        let ty = desugar_type p (add_ty_params ctx' ty_params) adt_map ty in
        [LA.TypeDecl (sp, LA.AliasType (p, name, ty_params, ty))]
      | LA.ConstDecl (p, cd) ->
        [LA.ConstDecl (p, desugar_const_decl ctx' adt_map cd)]
      | _ -> [decl]
    ) type_and_const_decls in
    let node_contract_decls' = List.map (fun decl ->
      match decl with
      | LA.NodeDecl (sp, nd) -> LA.NodeDecl (sp, desugar_node ctx' adt_map nd)
      | LA.FuncDecl (sp, nd, attrs) -> LA.FuncDecl (sp, desugar_node ctx' adt_map nd, attrs)
      | LA.ContractNodeDecl (sp, cnd) ->
        LA.ContractNodeDecl (sp, desugar_contract_node ctx' adt_map cnd)
      | LA.ConstDecl (p, cd) ->
        LA.ConstDecl (p, desugar_const_decl ctx' adt_map cd)
      | _ -> decl
    ) node_contract_decls in
    let ctx' = List.fold_left (fun acc_ctx decl ->
      match decl with
      | LA.TypeDecl (_, LA.AliasType (_, name, _, ty)) when not (HStringMap.mem name adt_map) ->
        Ctx.add_ty_syn acc_ctx name ty
      | LA.ConstDecl (_, LA.TypedConst (_, id, e, ty)) ->
        (match Ctx.lookup_const acc_ctx id with
         | Some (_, _, src) -> Ctx.add_const acc_ctx id e ty src
         | None -> acc_ctx)
      | LA.ConstDecl (_, LA.UntypedConst (_, id, e)) ->
        (match Ctx.lookup_const acc_ctx id with
         | Some (_, Some ty, src) -> Ctx.add_const acc_ctx id e ty src
         | Some (_, None, src) -> Ctx.add_untyped_const acc_ctx id e src
         | None -> acc_ctx)
      | _ -> acc_ctx
    ) ctx' type_and_const_decls' in
    (type_and_const_decls', node_contract_decls', ctx', adt_map)

(* Given an internal payload field name "Ctor_field", recover the user-written
   field name "field" by locating the constructor that owns it and stripping the
   "Ctor_" prefix.  Returns None if the name is not a known payload field. *)
let user_field_of_payload adt_map fname =
  HStringMap.fold (fun _ info acc ->
    match acc with
    | Some _ -> acc
    | None ->
      List.find_map (fun (_, user, internal) ->
        if HString.equal internal fname then Some user else None
      ) info.field_names
  ) adt_map None

(* Return the adt_info whose discriminant (tag) field has this name, if any. *)
let adt_of_disc_field adt_map fname =
  HStringMap.fold (fun _ info acc ->
    match acc with
    | Some _ -> acc
    | None -> if HString.equal info.disc_field fname then Some info else None
  ) adt_map None

(* True if the expression is a discriminant tag projection "e.<Type>_tag". *)
let is_disc_field_proj adt_map = function
  | LA.FieldProject (_, _, fname, _) -> adt_of_disc_field adt_map fname <> None
  | _ -> false

(* Recognize a tag equality "e.<Type>_tag = Ctor" (in either argument order) and
   return the scrutinee and constructor, so it can be rendered as a tester
   "Ctor?(e)".  A tester on an enum-like ADT is never desugared to an equality,
   so it needs no rewriting back. *)
let tag_equality_as_tester adt_map e1 e2 =
  let check proj ctor_e =
    match proj, ctor_e with
    | LA.FieldProject (_, scrut, fname, _), LA.Ident (_, ctor) ->
      (match adt_of_disc_field adt_map fname with
       | Some info when List.mem ctor info.ctor_variants -> Some (scrut, ctor)
       | _ -> None)
    | _ -> None
  in
  match check e1 e2 with Some r -> Some r | None -> check e2 e1


(* Canonical string key for a refinement type, used to recognize a refinement
   type as an instance of a named refinement synonym for display.  Its binders
   are numbered canonically, so that exactly the alpha-equivalent refinements
   share a key; positions are ignored by the pretty-printer.
   Returns None for non-refinement types. *)
let ref_type_canonical_key ty =
  match ty with
  | LA.RefinementType _ ->
    Some (Format.asprintf "%a" LA.pp_print_lustre_type (LRB.canon_names_type ty))
  | _ -> None

(* Rewrite a desugared expression back toward source-level ADT syntax so that
   pp_print_expr renders it without exposing the internal record encoding:
     - RecordExprs whose type name is in adt_map become ADTTerm nodes
       ("Ctor(arg1, arg2)" or just "Ctor");
     - payload field projections "e.Ctor_field" become ADT selectors "e.field";
     - tag equalities "e.<Type>_tag = Ctor" become testers "Ctor?(e)";
     - the always-true discriminant range constraints introduced by enum
       subrange generation ("FirstCtor <= e.<Type>_tag <= LastCtor") are dropped;
     - generated bound-variable names ("69_index"), alpha-renamed or not, are
       renamed to "$1", "$2", ..., numbered locally within this formula.  The "$"
       prefix is not a legal source identifier, so these names cannot clash with
       any variable in the expression;
     - a refinement type matching a named refinement synonym is rendered by name
       (see [ref_type_names] / [ref_type_canonical_key]) rather than its expansion;
     - a payload placeholder of a type that is known by now takes that type's
       default, the value the compiled term holds ([ctx] is what resolves it).
   This is the partial inverse of desugar_expr for display purposes. *)
let rewrite_as_adt_terms ?ctx ref_type_names adt_map expr =
  (* Local counter for renamed bound variables ($1, $2, ...), reset per formula. *)
  let counter = ref 0 in
  let rec go expr =
  let r e = go e in
  let rlist = List.map r in
  let rilist = List.map (fun (i, e) -> (i, r e)) in
  let rloi = function
    | LA.Label _ as l -> l
    | LA.Index (p, e, k) -> LA.Index (p, r e, k)
    | LA.MapIndex (p, e) -> LA.MapIndex (p, r e)
    | LA.SetIndex (p, e) -> LA.SetIndex (p, r e)
    | LA.GenericIndex (p, e) -> LA.GenericIndex (p, r e)
  in
  (* Rewrite a desugared type back toward its source-level named form so that,
     e.g., a quantifier over an ADT prints as "Message" rather than the inline
     record definition, and an enum prints by its declared type name.  Record
     and enum types always carry their declared type name, so a bare UserType
     with that name renders correctly. *)
  let rec rewrite_type ty =
    match ty with
    | LA.RecordType (pos, name, _) -> LA.UserType (pos, [], name)
    | LA.EnumType (pos, name, _) -> LA.UserType (pos, [], name)
    | LA.UserType (pos, args, name) ->
      LA.UserType (pos, List.map rewrite_type args, name)
    | LA.TupleType (pos, ts) -> LA.TupleType (pos, List.map rewrite_type ts)
    | LA.GroupType (pos, ts) -> LA.GroupType (pos, List.map rewrite_type ts)
    | LA.ArrayType (pos, (t, e)) -> LA.ArrayType (pos, (rewrite_type t, r e))
    | LA.TArr (pos, t1, t2) -> LA.TArr (pos, rewrite_type t1, rewrite_type t2)
    | LA.Map (pos, inf, kt, vt) -> LA.Map (pos, inf, rewrite_type kt, rewrite_type vt)
    | LA.Set (pos, inf, t) -> LA.Set (pos, inf, rewrite_type t)
    | LA.RefinementType (pos, (p2, id, t), e) ->
      (* Collapse to the named refinement synonym when the type matches one
          unambiguously. Distinct synonyms can share a canonical key (e.g. two
          separately-declared "subtype { i: int | i > 0 }" aliases): in that
          case we cannot tell which name the quantifier's type came from, so we
          fall back to the expansion rather than guess and risk showing the
          wrong name. *)
      (match ref_type_canonical_key ty with
        | Some key ->
          (match List.filter (fun (k, _) -> String.equal k key) ref_type_names
                |> List.map snd
                |> List.sort_uniq HString.compare
          with
          | [name] -> LA.UserType (pos, [], name)
          | [] | _ :: _ :: _ ->
            LA.RefinementType (pos, (p2, id, rewrite_type t), r e))
        | None -> LA.RefinementType (pos, (p2, id, rewrite_type t), r e))
    | LA.Bool _ | LA.Int _ | LA.Real _ | LA.SBitVector _ | LA.UBitVector _
    | LA.AbstractType _ | LA.History _ | LA.ADT _ -> ty
  in
  match expr with
  | LA.Restart _ -> assert false (* desugared in lustreGenNodes *)
  | LA.RecordExpr (pos, type_name, [], fields) when HStringMap.mem type_name adt_map ->
    let info = HStringMap.find type_name adt_map in
    (match List.assoc_opt info.disc_field fields with
    | Some (LA.Ident (_, ctor_name)) ->
      let ctor_field_names =
        HStringMap.find_opt ctor_name info.ctor_fields
        |> Option.value ~default:[]
        |> List.map fst
      in
      let args = List.filter_map (fun fname ->
        match List.assoc_opt fname fields with
        | Some arg_expr -> Some (r arg_expr)
        | None -> None
      ) ctor_field_names in
      LA.ADTTerm (pos, [], ctor_name, args)
    | _ -> expr)
  | LA.Ident _ | LA.ModeRef _ | LA.Const _ | LA.Last _ -> expr
  (* The element type an empty container is annotated with is a type like any
     other, so it prints by its declared name rather than its encoding *)
  | LA.EmptySet (p, ty) -> LA.EmptySet (p, Option.map rewrite_type ty)
  | LA.EmptyMap (p, kvty) ->
    LA.EmptyMap (p, Option.map (fun (kt, vt) -> (rewrite_type kt, rewrite_type vt)) kvty)
  | LA.FieldProject (p, e, id, pk) ->
    let pk = match pk with
      | LA.Unresolved -> LA.Unresolved
      | LA.RecordField -> LA.RecordField
      | LA.Selector (origin, ty, ctor) ->
        LA.Selector (origin, LH.map_lustre_ty r ty, ctor)
    in
    (* An internal payload field "Ctor_field" prints as the ADT selector "field". *)
    let id = match user_field_of_payload adt_map id with Some u -> u | None -> id in
    LA.FieldProject (p, r e, id, pk)
  | LA.CompOp (p, LA.Eq, e1, e2) ->
    (* A tag equality "e.<Type>_tag = Ctor" prints as the tester "Ctor?(e)". *)
    (match tag_equality_as_tester adt_map e1 e2 with
     | Some (scrut, ctor) -> LA.ADTTester (p, r scrut, ctor)
     | None -> LA.CompOp (p, LA.Eq, r e1, r e2))
  | LA.CompOp (p, op, e1, e2)
    when (match op with LA.Lte | LA.Lt | LA.Gte | LA.Gt -> true | _ -> false)
         && (is_disc_field_proj adt_map e1 || is_disc_field_proj adt_map e2) ->
    (* Drop the always-true discriminant range constraint introduced by enum
       subrange generation; a subsequent And/Impl simplification absorbs it. *)
    LA.Const (p, LA.True)
  | LA.CompOp (p, op, e1, e2) -> LA.CompOp (p, op, r e1, r e2)
  | LA.ADTTester (p, e, id) -> LA.ADTTester (p, r e, id)
  | LA.UnaryOp (p, op, e) -> LA.UnaryOp (p, op, r e)
  | LA.BinaryOp (p, LA.And, e1, e2) ->
    (match r e1, r e2 with
     | LA.Const (_, LA.True), e | e, LA.Const (_, LA.True) -> e
     | e1, e2 -> LA.BinaryOp (p, LA.And, e1, e2))
  | LA.BinaryOp (p, LA.Impl, e1, e2) ->
    (match r e1, r e2 with
     | LA.Const (_, LA.True), e -> e
     | _, (LA.Const (_, LA.True) as t) -> t
     | e1, e2 -> LA.BinaryOp (p, LA.Impl, e1, e2))
  | LA.BinaryOp (p, op, e1, e2) -> LA.BinaryOp (p, op, r e1, r e2)
  | LA.TernaryOp (p, op, e1, e2, e3) -> LA.TernaryOp (p, op, r e1, r e2, r e3)
  | LA.ConvOp (p, op, e) -> LA.ConvOp (p, op, r e)
  | LA.RecordExpr (p, n, ps, flds) -> LA.RecordExpr (p, n, ps, rilist flds)
  | LA.GroupExpr (p, k, es) -> LA.GroupExpr (p, k, rlist es)
  | LA.StructUpdate (p, e1, idx, e2_opt) ->
    LA.StructUpdate (p, r e1, List.map rloi idx, Option.map r e2_opt)
  | LA.ArrayConstr (p, e1, e2) -> LA.ArrayConstr (p, r e1, r e2)
  | LA.IndexAccess (p, e1, e2, k) -> LA.IndexAccess (p, r e1, r e2, k)
  | LA.Pre (p, e) -> LA.Pre (p, r e)
  | LA.Arrow (p, e1, e2) -> LA.Arrow (p, r e1, r e2)
  | LA.Fby (p, e1, e2) -> LA.Fby (p, r e1, r e2)
  | LA.TypeAscription (p, e, ty) -> LA.TypeAscription (p, r e, rewrite_type ty)
  | LA.Call (p, ty_args, id, es) ->
    LA.Call (p, List.map rewrite_type ty_args, id, rlist es)
  | LA.RestartEvery (p, id, es, e) -> LA.RestartEvery (p, id, rlist es, r e)
  (* Restored for printing by [LustreDesugarArrayComprehensions.restore] *)
  | LA.ArrayComprehension (p, bs, e) ->
    LA.ArrayComprehension (p, List.map (fun (ip, i, n) -> (ip, i, r n)) bs, r e)
  | LA.Quantifier (p, k, idents, e) ->
    (* Rename generated bound variables to "$n", substituting the new name for the
       old one in the body before recursing into it. *)
    let subst, idents =
      List.fold_left_map (fun subst (ip, id, ty) ->
        let ty = rewrite_type ty in
        if is_generated_bound_var (LA.original_name id) then begin
          incr counter;
          let nid = HString.mk_hstring ("$" ^ string_of_int !counter) in
          ((id, nid) :: subst, (ip, nid, ty))
        end else (subst, (ip, id, ty))
      ) [] idents
    in
    let e =
      List.fold_left (fun b (old_id, new_id) ->
        LH.substitute_naive old_id (LA.Ident (p, new_id)) b) e subst
    in
    LA.Quantifier (p, k, idents, go e)
  | LA.Extract (p, e, ub, lb) -> LA.Extract (p, r e, ub, lb)
  | LA.AnyOp _ | LA.ChooseOp _ -> expr
  | LA.ADTTerm _ | LA.Match _ -> expr
  | LA.AbstractSymConst (pos, ty) ->
    (* Only an instantiated type has a default to show; one that is still
       abstract keeps the placeholder *)
    (match ctx with
     | None -> expr
     | Some ctx ->
       match default_value ctx adt_map pos ty with
       | LA.AbstractSymConst _ -> expr
       | default -> go default)
  in
  go expr

(* An alpha-renamed binder prints as the name the user wrote *)
let string_of_expr_as_source ?ctx ?(ref_type_names = []) adt_map expr =
  rewrite_as_adt_terms ?ctx ref_type_names adt_map expr
  |> LRB.restore_names_expr |> LA.string_of_expr
