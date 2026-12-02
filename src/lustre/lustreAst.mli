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

(** Minimally simplified Lustre abstract syntax tree

    The types in this module closely represent the abstract syntax of
    Lustre. No type checking or simplification is performed when
    constructing the abstract syntax tree, this is done when producing
    the intermediate Lustre representation in {!LustreNodeGen}. 

    Some values are reserved for future use and will cause the
    translation to intermediate Lustre to fail.

    A Lustre file is parsed into a {!declaration} list, where a
    declaration is either

    - a type definition [type t = t'],
    - a constant definition [const c = v], or
    - a node declaration.

    Almost all types are annotated with the position in the input file
    for better error reporting in the translation.

    @author Christoph Sticksel *)

open Lib

module NI = NodeId

(** Error while parsing *)
exception Parser_error

(** {1 Types} *)

(** An identifier *)
type ident = HString.t

module SI: sig
  include (Set.S with type elt = ident)
  val flatten: t list -> t
end



(** A single index *)
type index = HString.t

(** A clock expression *)
type clock_expr =
  | ClockTrue
  | ClockPos of ident
  | ClockNeg of ident
  | ClockConstr of ident * ident

(* Some symbols for lustre expressions *)
type conversion_operator =
  | ToInt 
  | ToReal
  | ToBV of int
  | ToUBV of int

type unary_operator =
  | Not | Uminus
  | BVNot

type in_kind =
  | Unknown 
  | Map
  | Set 

type binary_operator =
  | And | AndThen | Or | OrElse | Xor | Impl | LazyImpl
  | In of in_kind | Mod | Minus | Plus | Div | Times | IntDiv
  | BVAnd | BVOr | BVShiftL | BVShiftR | BVConcat | Union | Intersection
  | Difference

type ternary_operator =
  | Ite
  | LazyIte

type comparison_operator =
  | Eq | Neq  | Lte  | Lt  | Gte | Gt

type constant =
  | True | False
  | Num of HString.t
  | Dec of HString.t

type quantifier =
  | Forall | Exists

type group_expr =
  | ExprList (* List of expressions *)
  | TupleExpr (* Tuple expression *)
  | ArrayExpr (* Array expression *)

type access_kind = Array | Map | Tuple | Unknown

(** Whether an [Index] within a structural update ([StructUpdate])
    replaces a tuple slot or an array element. *)
type struct_update_index_kind = TupleSlot | ArrayElem

(** Only user-written selectors carry a proof obligation *)
type selector_origin = UserWritten | Kind2Generated

(** Pattern for match expressions *)
type pattern =
  | VarPat of position * ident              (** variable binding *)
  | Pat of position * ident * pattern list  (** constructor pattern *)

(** A Lustre type *)
type lustre_type =
  | Bool of position
  | Int of position
  | SBitVector of position * int
  | UBitVector of position * int
  | Real of position
  | UserType of position * lustre_type list * ident
  | AbstractType of position * ident
  | TupleType of position * lustre_type list
  | GroupType of position * lustre_type list
  | RecordType of position * ident * typed_ident list
  | ArrayType of position * (lustre_type * expr)
  | EnumType of position * ident * ident list
  | History of position * ident
  | TArr of position * lustre_type * lustre_type
  (* TArr is always constructed as GroupType -> GroupType
   *  as we can have more than one arguments and return 
   *  values  *)
  | RefinementType of position * typed_ident * expr
  (* A map or a set type: [Map (_, true, _, _)] is [imap], of maps with
     possibly infinitely many keys, and [Set (_, true, _)] [iset], of possibly
     infinite sets; [map] and [set] are of finite ones *)
  | Map of position * bool * lustre_type * lustre_type
  | Set of position * bool * lustre_type
  | ADT of position * ident * (ident * (ident * lustre_type) list) list

and proj_kind =
  | Unresolved
  | RecordField
  (** Origin, the ADT type, and the constructor whose payload holds the field. *)
  | Selector of selector_origin * lustre_type * ident

(** A Lustre expression *)
and expr =
  (* Identifiers *)
  | Ident of position * ident
  | ModeRef of position * ident list
  (* Field projection e.f, used for both record and ADT selector expressions *)
  | FieldProject of position * expr * index * proj_kind
  (* Values *)
  | Const of position * constant
  (* Operators *)
  | UnaryOp of position * unary_operator * expr
  | BinaryOp of position * binary_operator * expr * expr
  | TernaryOp of position * ternary_operator * expr * expr * expr
  | ConvOp of position * conversion_operator * expr
  | CompOp of position * comparison_operator * expr * expr
  | AnyOp of position * typed_ident * expr
  | ChooseOp of position * typed_ident * expr
  | Extract of position * expr * int * int
  (* Structured expressions *)
  | RecordExpr of position * ident * lustre_type list * (ident * expr) list
  | GroupExpr of position * group_expr * expr list
  (* Update of structured expressions *)
  | StructUpdate of position * expr * label_or_index list * expr option
  | EmptyMap of position * (lustre_type * lustre_type) option
  | EmptySet of position * lustre_type option
  | ArrayConstr of position * expr * expr 
  | IndexAccess of position * expr * expr * access_kind
  (* Quantified expressions *)
  | Quantifier of position * quantifier * typed_ident list * expr
  (* '(e foreach i, j)^m^n': the array of size n (of arrays of size m) whose
     element at index i (and j) is e. Each binder is the position and name of
     an index variable, and the size of its dimension, outermost first. *)
  | ArrayComprehension of position * (position * ident * expr) list * expr
  (* 'restart e every r': the state of e is reset to its initial state at
     every step where r is true (desugared by LustreGenNodes into a
     RestartEvery call to a node generated for e) *)
  | Restart of position * expr * expr
  (* Call to a node whose state is reset at every step where the condition is
     true (only generated by LustreGenNodes) *)
  | RestartEvery of position * NI.t * expr list * expr
  (* Temporal operators *)
  | Pre of position * expr
  | Arrow of position * expr * expr
  (* 'e1 fby e2' is 'e1 -> pre e2' (lowered by LustreAstNormalizer, or by
     LustreAstInlineConstants with --lus_push_pre) *)
  | Fby of position * expr * expr
  (* Previous value of a variable in a frame block (desugared early in the
     pipeline by LustreDesugarLast) *)
  | Last of position * ident
  (* Node calls *)
  | Call of position * lustre_type list * NI.t * expr list
  (* Type ascription *)
  | TypeAscription of position * expr * lustre_type
  (* ADT constructor application *)
  | ADTTerm of position * lustre_type list * ident * expr list
  (* Pattern matching on ADT values *)
  | Match of position * expr * (pattern * expr) list * lustre_type option
  (** Symbolic default value for an abstract type, used as a junk payload field
      in desugared ADTs. *)
  | AbstractSymConst of position * lustre_type
  (* ADT tester: C?(e) checks whether e was constructed with C *)
  | ADTTester of position * expr * ident

(** An identifier with a type *)
and typed_ident = position * ident * lustre_type

(** A record field or an array or tuple index *)
and label_or_index = 
  | Label of position * index
  | Index of position * expr * struct_update_index_kind
    (** Set by the type checker from the updated expression's type: whether
        this replaces a whole tuple slot or a single array element. *)
  | MapIndex of position * expr (* expr not restricted to integers *)
  | SetIndex of position * expr
  (* Constructor used at parse time before the index type is known *)
  | GenericIndex of position * expr 

(** {1 Declarations} *)

(** A declaration of an alias or free type *)
type type_decl = 
  | AliasType of position * ident * ident list * lustre_type 
  | FreeType of position * ident

(** An identifier with a type and a clock as used for the type of variables *)
type clocked_typed_decl = position * ident * lustre_type * clock_expr

(** An identifier, possibly flagged as constant, with a type and a
    clock as used for the type of variables *)
type const_clocked_typed_decl = position * ident * lustre_type * clock_expr * bool

(** A constant declaration *)
type const_decl =
  | FreeConst of position * ident * lustre_type
  | UntypedConst of position * ident * expr
  | TypedConst of position * ident * expr * lustre_type

(** A local constant or variable declaration of a node *)
type node_local_decl = 
  | NodeConstDecl of position * const_decl 
  | NodeVarDecl of position * clocked_typed_decl

(** Structural assignment on the left-hand side of an equation *)
type struct_item =
  | SingleIdent of position * ident
  | TupleStructItem of position * struct_item list
  | TupleSelection of position * ident * expr
  | FieldSelection of position * ident * ident
  | ArraySliceStructItem of position * ident * (expr * expr) list
  (* The element-wise definition 'x[i][j] = e' of an array, only introduced by
     LustreDesugarArrayComprehensions for an array comprehension in a node and
     by LustreAstNormalizer. The parser builds it for the source syntax, which
     LustreSyntaxChecks rejects. *)
  | ArrayDef of position * ident * ident list

(** The left-hand side of an equation *)
type eq_lhs = 
  | StructDef of position * struct_item list

(* The left-hand side of an equation in a contract *)
type contract_eq_lhs =
| GhostVarDec of position * typed_ident list
(* A ghost variable of an array type defined element-wise by the equation
   'x[i][j] = e' (only introduced by LustreDesugarArrayComprehensions, for an
   array comprehension in a contract) *)
| GhostArrayDef of position * typed_ident * ident list

(** An equation or assertion in the node body *)
type node_equation =
  | Assert of position * expr
  | Equation of position * eq_lhs * expr 

(** For reachable properties, the user can optionally specify a bound to look
    for a witness from/within/at a certain timestep *)
type prop_bound =
  | From of int
  | Within of int
  | At of int
  | FromWithin of int * int

(** Whether a property is reachable or invariant *)
type prop_kind =
  | Invariant
  | Reachable of prop_bound option
  | Provided of expr

(** An item in a node declaration *)
type node_item =
  | Body of node_equation
  | IfBlock of position * expr * node_item list * node_item list
  | WhenBlock of position * expr * node_item list * node_item list
  | MatchBlock of position * expr * (pattern * node_item list) list * lustre_type option
  (* 'restart items every r end': the state of the items is reset to its
     initial state at every step where r is true (desugared by LustreGenNodes
     into an equation defining the variables of the block with a RestartEvery
     call to a node generated for the items) *)
  | RestartBlock of position * node_item list * expr
  | FrameBlock of position * (position * ident) list * node_equation list * node_item list
  | AnnotMain of position * bool
  | AnnotProperty of position * HString.t option * expr * prop_kind
  | Auto of position (** No-op item, only allowed in the body of a lemma *)

(* A contract ghost constant. *)
type contract_ghost_const = const_decl

(* Multiple contract ghost variables declared simultaneously. *)
type contract_ghost_vars = position * contract_eq_lhs * expr

(* A contract assume. *)
type contract_assume = position * HString.t option * bool (* soft *) * expr

(* A contract guarantee. *)
type contract_guarantee = position * HString.t option * bool (* soft *) * expr

(* A contract requirement. *)
type contract_require = position * HString.t option * expr

(* A contract ensure. *)
type contract_ensure = position * HString.t option * expr

(* A contract mode. *)
type contract_mode =
  position * ident * (contract_require list) * (contract_ensure list)

(* A contract call. *)
type contract_call = position * NI.t * lustre_type list * expr list * ident list

(* Variables for assumption generation *)
type contract_assump_vars = position * (position * HString.t) list

type decreases_clause = position * expr

(* Equations that can appear in a contract node. *)
type contract_node_equation =
  | GhostConst of contract_ghost_const
  | GhostVars of contract_ghost_vars
  | Assume of contract_assume
  | Guarantee of contract_guarantee
  | Mode of contract_mode
  | ContractCall of contract_call
  | AssumptionVars of contract_assump_vars
  | Decreases of decreases_clause

(* A contract is some ghost consts / var, and assumes guarantees and modes. *)
type contract = position * (contract_node_equation list)

  (*   contract_ghost_const list * contract_ghost_var list * ( *)
  (*   contract_assume list * contract_guarantee list * *)
  (*   contract_mode list * contract_call list *)
  (* ) list *)

type opacity =
  | Default
  | Opaque
  | Transparent

(** Declaration of a node or function as a tuple of

    - its identifier,
    - a flag, true if the node / function is extern
    - its opacity
    - its type parameters,
    - the list of its inputs,
    - the list of its outputs,
    - the list of its local constant and variable declarations,
    - its equations, assertions and annotiations, and
    - its optional contract specification *)
type node_decl =
  NI.t
  * bool (* is the node imported *)
  * opacity
  * ident list
  * const_clocked_typed_decl list
  * clocked_typed_decl list
  * node_local_decl list
  * node_item list
  * contract option

(** A contract node declaration as a tuple of

  - its identifier,
  - its type parameters,
  - its inputs,
  - its outputs,
  - its body as a [contract]. *)
type contract_node_decl =
  NI.t
  * ident list
  * const_clocked_typed_decl list
  * clocked_typed_decl list
  * contract

(** An instance of a parametric node as a tuple of the identifier for
    the instance, the identifier of the parametric node and the list of
    type parameters *)
type node_param_inst = ident * ident * lustre_type list

type span = {
  start_pos : position;
  end_pos : position;
}

type func_attrs = {
  is_rec : bool;
  is_lemma : bool;
}

(** A declaration of a type, a constant, a node, a function or an
    instance of a parametric node *)
type declaration =
  | TypeDecl of span * type_decl
  | ConstDecl of span * const_decl
  | NodeDecl of span * node_decl
  | FuncDecl of span * node_decl * func_attrs
  | ContractNodeDecl of span * contract_node_decl
  | NodeParamInst of span * node_param_inst

(** A Lustre program as a list of declarations *) 
type t = declaration list

(** The size of a dimension of an array comprehension that no caret has given
    yet, while parsing *)
val missing_size : position -> expr

(** Whether an expression is [missing_size] *)
val is_missing_size : expr -> bool

(** The size of an index variable without a bound in an array comprehension
    where others have one, while parsing *)
val unbounded_size : position -> expr

(** Whether an expression is [unbounded_size] *)
val is_unbounded_size : expr -> bool

(** Record that the index variable of an array comprehension at the given
    position is bounded by its size in the source, '(e foreach i < n)', while
    parsing *)
val mark_bounded_index : position -> unit

(** Whether the index variable of an array comprehension at the given position
    is bounded by its size in the source *)
val is_bounded_index : position -> bool

(** The set and map types whose containers a quantifier may observe to be
    infinite in the array encoding, expanded to base types (see
    {!LustreTypeChecker.finite_risk_types}). Sets and maps are finite: the
    containers of these types are compiled with the constraints that make
    them finite, kept apart in {!LustreNode.finite_constraints} and applied
    by the analysis only once a counterexample needs them (see
    {!FiniteSets}). *)
val finite_risk_types : lustre_type list ref

(** Whether a character can occur in an identifier *)
val is_ident_char : char -> bool

(** The prefix [".bound_"] of the name of an alpha-renamed binder, as built by
    {!LustreAstHelpers.fresh_bound_ident} *)
val bound_prefix : string

(** [restore_bound_names s] replaces every alpha-renamed binder name
    [".bound_<orig>_<n>"] that starts a token of the message [s] by the name
    [<orig>] the user wrote. After an identifier or a closing bracket,
    [".bound_"] is a field projection and is left alone. Output built from the
    AST restores names on identifiers instead, with {!original_name}. *)
val restore_bound_names : string -> string

(** [original_name i] is the name the user wrote for the alpha-renamed binder
    [i], and [i] itself for any other identifier *)
val original_name : ident -> ident

(** {1 Pretty-printers} *)
val pp_print_node_param_list : Format.formatter -> ident list -> unit
val pp_print_pattern : Format.formatter -> pattern -> unit
val pp_print_ident : Format.formatter -> ident -> unit
val pp_print_label_or_index: Format.formatter -> label_or_index -> unit
val pp_print_expr : Format.formatter -> expr -> unit
val pp_print_array_slice : Format.formatter -> expr * expr -> unit
val pp_print_field_assign : Format.formatter -> ident * expr -> unit
val pp_print_clock_expr : Format.formatter -> clock_expr -> unit
val pp_print_lustre_type : Format.formatter -> lustre_type -> unit
val pp_print_typed_ident : Format.formatter -> typed_ident -> unit
val pp_print_clocked_typed_ident :
  Format.formatter -> Lib.position * ident * lustre_type * clock_expr -> unit
val pp_print_const_clocked_typed_ident :
  Format.formatter -> Lib.position * ident * lustre_type * clock_expr * bool -> unit
val pp_print_type_decl : Format.formatter -> type_decl -> unit
val pp_print_var_decl :
  Format.formatter -> Lib.position * ident * lustre_type * clock_expr -> unit
val pp_print_const_decl : Format.formatter -> const_decl -> unit
val pp_print_node_local_decl_var :
  Format.formatter -> node_local_decl -> unit
val pp_print_node_local_decl_const :
  Format.formatter -> node_local_decl -> unit
val pp_print_node_local_decl :
  Format.formatter -> node_local_decl list -> unit
val pp_print_struct_item : Format.formatter -> struct_item -> unit
val pp_print_eq_lhs: Format.formatter -> eq_lhs -> unit
val pp_print_contract_eq_lhs: Format.formatter -> contract_eq_lhs -> unit
val pp_print_node_body: Format.formatter -> node_equation -> unit
val pp_print_node_item : Format.formatter -> node_item -> unit
val pp_print_declaration : Format.formatter -> declaration -> unit
val pp_print_program : Format.formatter -> t -> unit

val pp_print_contract_item : Format.formatter -> contract_node_equation -> unit
val pp_print_contract_node_decl : Format.formatter -> contract_node_decl -> unit
val string_of_expr: expr -> string
(* 
   Local Variables:
   compile-command: "make -k -C .."
   indent-tabs-mode: nil
   End: 
*)
