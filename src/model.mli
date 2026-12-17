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

module MIL : Map.S with type key = int list

(** The term of the index [i] in a dimension of index type [ty], for the
    keys of a {!Map}: an index of [w] bits is the bit-vector of the number
    [i] in [\[0, 2^w)], any other index the integer [i]

    @raise Invalid_argument for a bit-vector type of no known width *)
val term_of_index : Type.t -> int -> Term.t

(** The index of a constant term of an index, the inverse of
    {!term_of_index}: a bit-vector is read as an unsigned number

    @raise Failure for an index that is no OCaml integer *)
val index_of_term : Term.t -> int

(** Term or lambda expression *)
type value =
  | Term of Term.t
  | Lambda of Term.lambda
  | Map of Term.t MIL.t

(** A model has the assignments to the variables, and the values of some
    applications.

    An application has an entry if SMT-LIB leaves its value to the solver, as
    it does for a division by zero: its value is not determined by those of
    the variables. An entry is the application of a symbol to constants, as
    [(div 5 0)], with a constant. *)
type t = {
  vars : value Var.VarHashtbl.t ;
  apps : Term.t Term.TermHashtbl.t
}

(** A path has the assignments to the state variables at each step, and the
    values of applications, as in {!t}. These are the same at all steps. *)
type path = {
  path_vars : value list StateVar.StateVarHashtbl.t ;
  path_apps : Term.t Term.TermHashtbl.t
}

(** A path as association lists *)
type trace = {
  trace_vars : (StateVar.t * value list) list ;
  trace_apps : (Term.t * Term.t) list
}

(** The trace without variables *)
val empty_trace : trace

(** Equality over values of model *)
val equal_value : value -> value -> bool

(** Offset of the variables at each step of a path. *)
val path_offset: Numeral.t

(** Pretty-print a value *)
val pp_print_value : ?as_type:Type.t -> Format.formatter -> value -> unit

(** Pretty-print a value in xml format *)
val pp_print_value_xml : ?as_type:Type.t -> Format.formatter -> value -> unit

(** Pretty-print a value in json format *)
val pp_print_value_json : ?as_type:Type.t -> Format.formatter -> value -> unit

(** Pretty-print a model *)
val pp_print_model : Format.formatter -> t -> unit

(** Pretty-print a path *)
val pp_print_path : Format.formatter -> path -> unit

(** Create a model of the given size *)
val create : int -> t

(** A copy of the model, which is changed without changing the original *)
val copy : t -> t

(** The value of an application to constants, if the model has one *)
val find_application : t -> Term.t -> Term.t option

(** The values of the applications in the model *)
val applications : t -> (Term.t * Term.t) list

(** The applications that have one value only in the list, each once, and
    whether some have several, as the list may come from different models *)
val consistent_applications :
  (Term.t * Term.t) list -> (Term.t * Term.t) list * bool

(** Set the value of an application to constants *)
val set_application : t -> Term.t -> Term.t -> unit

(** Create a path of the given size *)
val create_path : int -> path

(** Import a variable assignment from a different instance *)
val import_value : value -> value

(** Create a model of an association list *)
val of_list : (Var.t * value) list -> t

(** Return an association list with the assignments in the model *)
val to_list : t -> (Var.t * value) list

(** Create a path of a trace *)
val path_of_trace : trace -> path

(** Return the trace of a path *)
val trace_of_path : path -> trace

(** Import a trace from a different instance *)
val import_trace : trace -> trace

(** Convert a model to a path

    [path_from_model s m k] extracts from the model [m] a path of
    values for each of the state variables in [s] from the offset zero
    up to [k]. The lists of values for each state variable are of
    equal length. Values that are not defined in the model are filled
    with {!TermLib.default_of_type}. The path has the values of the
    applications in the model. *)
val path_from_model : StateVar.t list -> t -> Numeral.t -> path

(** Return the length of the value paths 

    All value paths are of equal lengths. *)
val path_length : path -> int

(** Extract values at instant [k] from the path and return a model. The model
    shares the table of applications of the path, which must not be
    changed. *)
val model_at_k_of_path : path -> Numeral.t -> t

(** Return a list of models, one for each step on the path. The models share
    the table of applications of the path, which must not be changed. *)
val models_of_path : path -> t list 

(** Return true if the predicate [p] applies at one step of the path *)
val exists_on_path : (t -> bool) -> path -> bool

(** Return true if the predicate [p] applies at each step of the path *)
val for_all_on_path : (t -> bool) -> path -> bool

(** Add [k] to offset of all variables in model *)
val bump_var : Numeral.t -> t -> t

(** Set offset of all variables in model to [k] *)
val set_var_offset : Numeral.t -> t -> t

(** Combine assignments of two models into one. If a variable has an
    assignment in both models, it gets the assignment in the second
    model. The same goes for the applications. *)
val merge : t -> t -> t 

(** Combine assignments of two models into one as in {!merge}, but
    bump the variables in the second model by the given offset before
    merging. *)
val bump_and_merge : Numeral.t -> t -> t -> t 

(** Returns the bounds / dimension of the array value represented by the map in
    the model*)
val dimension_of_map : Term.t MIL.t -> int list

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   indent-tabs-mode: nil
   End: 
*)
