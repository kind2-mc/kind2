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

(** Utilty functions for transition systems 

    Functions that use term data structures and can be used by
    any module above {!TransSys} go here.
*)

(*
type invariants = Term.t list
type model = (Var.t * Term.t) list
type path = (StateVar.t * Term.t list) list
type property = (string * Term.t)
type properties = property list
type cex = (property list * path)
type cexs = cex list
*)


(** {2 Default values } *)

(** Return the default value of the type:

    By default, a Boolean value is false, integer and real values are
    zero, values in a range are equal to the lower bound of the
    range. Values of an abstract type default to a canonical free
    constant of that type (see {!abstract_type_default}). Array types
    do not have defaults. The function fails with [Invalid_argument]
    in this case. *)
val default_of_type : Type.t -> Term.t

(** [array_elements leaf select ty x] is the list of the elements of the
    value [x] of type [ty]: [[leaf ty x]] if [ty] is not an array type with
    a Boolean or bit-vector index, or if it has too many elements, and
    otherwise the concatenation of the lists of the elements, in the same
    way, of the element [select ty x i] at each index [i], in the order of
    the indices. The list has at most 256 elements: those of an array with
    an index of 8 bits. *)
val array_elements :
  (Type.t -> 'a -> 'b) -> (Type.t -> 'a -> Term.t -> 'a) -> Type.t -> 'a ->
  'b list

(** Whether {!array_elements} expands a value of the type into its
    elements: the type is an array type with a Boolean or bit-vector index
    and few enough elements *)
val is_expanded_array : Type.t -> bool

(** [elementwise_eq ty a b] is a term equivalent to [a = b], for terms of
    type [ty]: the conjunction of the equalities between the elements of
    [a] and [b] in {!array_elements}, the value of a constant array being
    its element at every index. It is equivalent by extensionality, and is
    [a = b] if [ty] is not an array type that is expanded. The terms may
    have bound variables. *)
val elementwise_eq : Type.t -> Term.t -> Term.t -> Term.t

(** [canonical_array_value ty t] is the array value [t], a constant array
    with stores of constant indices and values, as solvers give the value
    of an array, in a canonical form for the array type [ty]: two values
    are equal exactly if their canonical forms are the same term.

    A store that an outer store of the same index overrides is dropped, and
    so is a store of the value of the constant array. Over a finite index
    type whose indices the stores cover at least half of, the value of the
    constant array is the most frequent value of the elements. The stores
    are in the order of their indices. The indices and values are of the
    types of [ty], a range of integers or an enumeration being an integer,
    as for the solvers: they do not tell signed and unsigned bit-vectors
    apart. Raises [Not_found] for a term of another form. *)
val canonical_array_value : Type.t -> Term.t -> Term.t

(** [array_value_eqs limit ty a t] is the list of equations
    [(select a i) = v] between the elements of the array [a] of type [ty]
    and those of its value [t], in canonical form, over every index [i],
    nested arrays included: by extensionality, they are equivalent to
    [a = t], without the constant array that some solvers do not take. It
    is [None] if the arrays of [ty] have more than [limit] elements, or an
    index type that is not finite. *)
val array_value_eqs :
  int -> Type.t -> Term.t -> Term.t -> Term.t list option

(** Whether a term is an array value: a constant array with stores of
    constant indices and values *)
val is_array_value : Term.t -> bool

(** [abstract_type_default name ty] returns the canonical free constant used
    as the default value for the abstract type [ty] named [name]. The same
    constant is returned for every call with the same [name] (from any
    caller), and it must be declared as a free constant of the transition
    system by the front end that first introduces the abstract type. *)
val abstract_type_default : string -> Type.t -> Var.t


(** {2 Logic fragments } *)

(** A feature of a logic fragment for terms *)
type feature =
  | Q  (** Quantifiers *)
  | RF (** Recursive function definitions *)
  | UF (** Equality over uninterpreted functions *)
  | A  (** Arrays *)
  | DT (** Algebraic datatypes *)
  | IA (** Integer arithmetic *)
  | RA (** Real arithmetic *)
  | LA (** Linear arithmetic *)
  | NA (** Non-linear arithmetic *)
  | BV (** Bit vectors *)

(** Set of features *)
module FeatureSet : Set.S with type elt = feature

(** Logic fragments for terms *)
type features = FeatureSet.t

(** Returns the sup of the logics given as arguments *)
val sup_logics : features list -> features

(** Returns the logic fragment used by a term *)
val logic_of_term : UfSymbol.t list -> Term.t -> features

(** The logic with the features of the terms, which may be more than those of
    the system: the certificates of IC3IA have the operators of the
    interpolants. The functions in the terms must be those of the system. *)
val add_logic_of_terms :
  Term.t list -> ([> `Inferred of features ] as 'a) -> 'a

(** Returns the logic fragment of a type *)
val logic_of_sort : Type.t -> features

(** Logic fragments for terms *)
type logic = [ `None | `Inferred of features | `SMTLogic of string ]

(** Print a logic *)
val pp_print_logic : ?enforce_logic:bool -> Format.formatter -> logic -> unit

(** String correspinding to a logic *)
val string_of_logic : ?enforce_logic:bool -> logic -> string

(** Returns [true] if the logic potentially has arrays *)
val logic_allow_arrays : logic -> bool

(** Gathers signal related stuff. *)
module Signals: sig

  (** Pretty printer for signal info. *)
  val pp_print_signals: Format.formatter -> unit -> unit

  (** Sets the handler for sigalrm to ignore. *)
  val ignore_sigalrm: unit -> unit

  (** Runs something while ignoring [sigalrm]. *)
  val ignoring_sigalrm: (unit -> 'a) -> 'a

  (** Sets the handler for sigint to ignore. *)
  val ignore_sigint: unit -> unit

  (** Sets the handler for sigquit to ignore. *)
  val ignore_sigquit: unit -> unit

  (** Sets the handler for sigterm to ignore. *)
  val ignore_sigterm: unit -> unit

  (** Sets the handler for sigpipe to ignore. *)
  val ignore_sigpipe: unit -> unit

  (** Sets a timeout handler for sigalrm. *)
  val set_sigalrm_timeout: unit -> unit

  (** Sets an exception handler for sigalarm. *)
  val set_sigalrm_exn: unit -> unit

  (** Sets a handler for sigint. *)
  val set_sigint: unit -> unit

  (** Sets a handler for sigquit. *)
  val set_sigquit: unit -> unit

  (** Sets a handler for sigterm. *)
  val set_sigterm: unit -> unit


  (** Sets a timeout. *)
  val set_timeout: float -> unit

  (** Sets a timeout based on the flag value and the total time elapsed this
  far. If no timeout is specified, set an exception handler for [sigalrm]. *)
  val set_sigalrm_timeout_from_flag: unit -> unit

  (** Deactivates timeout. *)
  val unset_timeout: unit -> unit

  (** Raise exception on ctrl+c if true. *)
  val catch_break: bool -> unit

end

val add_quantifiers : logic -> logic
 
(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)

