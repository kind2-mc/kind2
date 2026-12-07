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

(** Some helper functions on the surface level parsed AST *)

open LustreAst

(** {1 Helpers} *)

val expr_is_id : expr -> bool
(** Returns whether or not the expression is an Ident variant *)

val expr_is_const : expr -> bool
(** Returns whether or not the expression is a Const variant *)

val expr_is_true : expr -> bool
(** Returns whether or not the expression is a Bool Const variant with the True value *)

val expr_is_false : expr -> bool
(** Returns whether or not the expression is a Bool Const variant with the False value *)

val pos_of_expr : expr -> Lib.position
(** Returns the position of an expression *)

val id_of_expr : expr -> HString.t option
(** Return a lustre id if the expression is an Ident variant or None otherwise *)

val expr_is_droppable : expr -> bool
(** Checks whether the expression can be deleted from the AST without losing a
    proof obligation. The check is a conservative whitelist: an expression form
    it does not explicitly recognize as droppable, including any form added
    later, is reported as not droppable. Answering [false] is always sound, so
    a new expression form only needs to be listed as droppable if the caller
    should be allowed to delete it. *)

val expr_contains_call : expr -> bool
(** Checks if the expression contains a call to a node *)

val expr_builds_set : expr -> bool
(** Checks if the expression contains an empty set, a set insertion, or a set
    union, intersection or difference, other than in a set only tested for
    membership or compared *)

val expr_contains_id : ident -> expr -> bool
(** Checks if the expression contains a particular identifier *)

val expr_contains_quantifier : expr -> bool
(** Checks if the expression contains a quantifier, including in the types it
    mentions *)

val type_arity : lustre_type -> int * int
(** Returns the arity of a type, a function (TArr) has arity `(a, b)`
    where `a` is the number of inputs and `b` is the number of outputs,
    every other type has arity `(0, 0)` *)

val substitute_naive : HString.t -> expr -> expr -> expr
(** Substitute second param for first param in third param.
    Bound variables introduced by match arms, quantifiers and [any]/[choose] are
    alpha-renamed when needed to avoid capture. *)

val apply_subst_in_expr : (HString.t * expr) list -> expr -> expr
(** [apply_subst_in_expr s e] applies the substitution defined by association list [s]
    to the expression [e], including the expressions of the types it carries
    (e.g. explicit type arguments), as {!subst_in_type_exprs} does.
    Bound variables introduced by match arms, quantifiers and [any]/[choose] are
    alpha-renamed when needed to avoid capture. *)

val apply_subst_in_node_item : (HString.t * expr) list -> node_item -> node_item
(** [apply_subst_in_node_item s i] applies the substitution defined by association
    list [s] to every expression of the node item [i], leaving the left-hand sides
    of its equations alone.
    Bound variables introduced by match block arms and by the indices of an array
    definition shadow [s] over the expressions they scope, and those of a match
    block arm are alpha-renamed when needed to avoid capture. *)

val apply_subst_in_type : (HString.t * expr) list -> lustre_type -> lustre_type
(** [apply_subst_in_type s t] applies the substitution defined by association list [s]
    to the expressions of (possibly dependent) type [t]
    AnyOp and Quantifier are not supported due to introduction of bound variables. *)
    
val subst_in_type_exprs : (HString.t * expr) list -> lustre_type -> lustre_type
(** [subst_in_type_exprs s t] applies the substitution [s] to every expression of
    type [t]. A refinement type's binder shadows [s] in its predicate, and is
    alpha-renamed when a substituted expression would be captured by it. *)

val apply_type_subst_in_type : (HString.t * lustre_type) list -> lustre_type -> lustre_type
(** [apply_type_subst_in_type s t] applies the (type-level) substitution defined by association list [s]
    to type [t]. *)

val has_unguarded_pre : expr -> bool
(** Returns true if the expression has unguareded pre's *)

val has_unguarded_pre_no_warn : expr -> bool
(** Returns true if the expression has unguareded pre's. Does not print warning. *)

val has_pre_or_arrow : expr -> Lib.position option
(** Returns true if the expression has a `pre` or a `->`. *)

val contract_has_pre_or_arrow : contract -> Lib.position option
(** Returns true iff a contract mentions a `pre` or a `->`.
    Does not (cannot) check contract calls recursively, checks only inputs and
    outputs. *)

val node_local_decl_has_pre_or_arrow : node_local_decl -> Lib.position option
(** Checks whether a node local declaration has a `pre` or a `->`. *)

val node_item_has_pre_or_arrow : node_item -> Lib.position option
(** Checks whether a node equation has a `pre` or a `->`. *)

val lazy_construct: expr -> (expr * expr list) option
(** [lazy_construct e] returns the condition of [e] and the operands it
    guards, if [e] is a lazy construct: a [when] expression, [and then],
    [or else] or [==>] *)

val vars_of_node_calls: expr -> SI.t
(** [vars_of_node_calls e] returns all variable identifiers within arguments of node calls that
    appear in the expression [e] (while excluding node call identifiers),
    within the restart conditions of restarted node calls, and within the
    conditions of the lazy constructs that guard node calls *)

val vars_without_node_call_ids: expr -> SI.t
(** [vars_without_node_call_ids e] returns all variable identifiers that appear in the expression [e]
    while excluding node call identifiers *)

val vars_without_node_call_ids_current: expr -> SI.t
(** [vars_without_node_call_ids_current e] is like vars_without_node_call_ids, 
    but only those vars that are not under a 'pre' expression *)

val expr_is_time_invariant: (ident -> bool) -> expr -> bool
(** [expr_is_time_invariant is_invariant_var e] holds when [e] contains no
    'pre', '->' or node call, and every variable of [e] satisfies
    [is_invariant_var]. The normalizer rewrites 'pre (a[i])' to '(pre a)[i]'
    only when this holds for [i], and the syntax checks exempt such an index
    from the ban on quantified variables under 'pre', so [is_invariant_var]
    in the syntax checks must not accept a variable the normalizer rejects *)

val vars_of_struct_item_with_pos: struct_item -> (Lib.position * index) list
(** returns all variables that appear in a [struct_item] (the lhs of an equation) with associated positions *)

val vars_of_struct_item: struct_item -> SI.t
(** returns all variables that appear in a [struct_item] (the lhs of an equation) *)

val defined_vars_with_pos: node_item -> (Lib.position * index) list
(** returns all the variables that appear in the lhs of the equation of the node body with associated positions *)

val vars_of_ty_ids: typed_ident -> SI.t
(** returns a singleton set with the only identifier in a typed identifier declaration *)

val calls_of_expr: expr -> NodeId.Set.t 
(** [calls_of_expr e] returns all node/function names for those nodes/functions called in [e] *)

val vars_of_type: ?into_ty_args:bool -> lustre_type -> SI.t
(** [vars_of_type ty] returns all variable identifiers that appear in the type [ty]
    while excluding node call identifiers and refinement type bound variables.
    [into_ty_args] also descends into the type arguments of a user type *)

val rename_self_referencing_binders :
  ?expand:(lustre_type -> lustre_type) ->
  (Lib.position * ident * lustre_type) list -> expr ->
  (Lib.position * ident * lustre_type) list * expr
(** [rename_self_referencing_binders ~expand tis e] alpha-renames, in the
    quantifier binders [tis] and body [e], each variable whose name occurs in a
    binder type, after expansion by [expand], where it does not denote the
    quantified variable *)

val add_exp: Lib.position -> expr -> expr -> expr
(** Return an AST that adds two expressions*)

val abs_diff: Lib.position -> expr -> expr -> expr
(** returns an AST which is the absolute difference of two expr ast*)

val extract_ip_ty: const_clocked_typed_decl -> ident * lustre_type                                                
(** returns  the pair of identifier and its type from the node input streams *)

val extract_op_ty: clocked_typed_decl -> ident * lustre_type
(** returns the pair of identifier and its type from the node output streams *)

val extract_loc_ty: node_local_decl -> ident * lustre_type * expr option
(** returns the pair of identifier and its type from the node local streams *)

val is_const_arg: const_clocked_typed_decl -> bool
(** Returns [true] if the node input stream is a constant  *)

val is_type_or_const_decl: declaration -> bool
(** returns [true] if it is a type or a constant declaration  *)

val flatten_group_types: lustre_type list -> lustre_type list
(** Flatten group type structure  *)
  
val split_program: declaration list -> (declaration list * declaration list)
(** Splits the program into two. First component are the type and constant declarations and
    Second component are the nodes, contract and function declarations. *)

val abstract_pre_subexpressions: expr -> expr
(** Abstracts out the pre expressions into a constant so that the built graph does not create a cycle.*)

val extract_node_equation: node_item -> (eq_lhs * expr) list
(** Extracts out all the node equations as an associated list of rhs and lhs of the equation *)

val get_last_node_name: declaration list -> NodeId.t option
(** Gets the name of the last node declared in the file. *)

val move_node_to_last: NodeId.t -> declaration list -> declaration list
(** Moves the node with given name to the end of the list *)

val sort_typed_ident: typed_ident list -> typed_ident list
(** Sort typed identifiers  *)

val sort_idents: ident list -> ident list
(** Sort identifiers  *)

val syn_expr_equal : int option -> expr -> expr -> (bool, unit) result
(** Check syntactic equality o Lustre expressions (ignoring positions) up to a certain optional depth.
    If the depth is reached, then [Error ()] is returned, otherwise [Ok false] if the
    two expressions are unequal and [Ok true] if they are equal.
    *)

val syn_type_equal : int option -> lustre_type -> lustre_type -> (bool, unit) result
(** Check syntactic equality of Lustre types (ignoring positions) up to a certain optional depth.
    If the depth is reached, then [Error ()] is returned, otherwise [Ok false] if the
    two expressions are unequal and [Ok true] if they are equal.*)

val hash : int option -> expr -> int
(** Compute the hash of an AST expression to the given depth. After the depth limit is reached
    the same hash value is assigned to every sub expression. This function does not include position
    information in the hash. *)

val name_mode_refs : expr -> expr * (ident * Lib.position * ident list) list
(** [name_mode_refs e] replaces each mode reference in [e] by an identifier of the
    same name, and returns the references that were replaced, each with the
    position and path it was written at. *)

val rename_contract_vars : expr -> expr
(** Rename contract variables from internal names (with format #_contract_var) to syntax names *)

val name_of_prop : Lib.position -> HString.t option -> LustreAst.prop_kind -> HString.t
(** Get the name associated with a property *)

val get_const_num_value : expr -> int option

val fold_lustre_ty : ?into_ty_args:bool -> (expr -> 'a) -> 'a -> ('a -> 'a -> 'a) -> lustre_type -> 'a
(** `fold_lustre_ty f init op ty` folds over the type `ty` with initial value `init`,
    combining sub-results with `op` and collecting (sub-)results from Lustre expressions within the types
    with `f` *)

val fold_label_or_index : 'a -> ('a -> 'a -> 'a) -> (expr -> 'a) -> label_or_index list -> 'a
(** `fold_label_or_index empty union f idx` folds `f` over the index expressions
    of a [label_or_index list], as used in the update part of a [StructUpdate]
    (e.g. the key of a map update `m[k := v]`). A [Label] carries no expression
    and contributes `empty`; every other kind holds an arbitrary expression
    that may reference variables or node calls. *)

val map_lustre_ty : (expr -> expr) -> lustre_type -> lustre_type
(** `map_lustre_ty f ty` applies function `f` to each Lustre expression within `ty` *)

val constants_to_calls: ident list -> expr -> expr
(** `constants_to_calls const_func_ids expr` converts each constant `C` in `expr` to a call `C()`, 
     provided that `C` is in `const_func_ids` *)

val constants_to_calls_in_type: ident list -> lustre_type -> lustre_type
(** `constants_to_calls_in_type const_func_ids ty` applies {!constants_to_calls} to the
     expressions of `ty`, except where a refinement type's bound variable shadows a constant *)

val contains_subtype_satisfying: (lustre_type -> bool) -> lustre_type -> bool
(** `contains_subtype_satisfying p ty` returns true iff `ty` contains some subtype satisfying `p ty` *)

val is_direct_self_reference: ident -> lustre_type -> bool
(** `is_direct_self_reference type_name ty` returns true iff `ty` is a reference
    to the type named `type_name` *)

val is_directly_recursive_adt: ident -> (ident * (ident * lustre_type) list) list -> bool
(** `is_directly_recursive_adt type_name ctors` returns true iff some constructor
    in `ctors` (the constructors of the ADT named `type_name`) directly
    references `type_name` in one of its fields *)

val pos_of_type: lustre_type -> Lib.position 
(** `pos_of_type ty` returns the position of `ty` *)

val node_id_of_decl: declaration -> NodeId.t option

val is_recursive_function : declaration -> bool

val pat_bound_vars : pattern -> LustreAst.SI.t

val pat_bound_vars_with_pos : pattern -> (LustreAst.ident * Lib.position) list
(** The variables a pattern binds, each with the position it is bound at. *)

val rename_pat_var : LustreAst.ident -> LustreAst.ident -> pattern -> pattern
(** [rename_pat_var i i' pat] renames the variable [i] bound by [pat] to [i'].
    Before type checking a variable pattern may name a nullary constructor
    rather than a binder, so a caller running that early must pass an [i] it
    knows is a binder. *)

val fresh_bound_ident : LustreAst.ident -> LustreAst.ident
(** A fresh name for an alpha-renamed binder, derived from its current name *)
