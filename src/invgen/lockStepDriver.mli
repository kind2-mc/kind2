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


(** Lock Step Driver (LSD).

The LSD is used by invariant generation to split its graph using [base],
discover invariants using [step], and prune trivial invariants using [pruning].

The workflow is that each invariant generation (graph splitting + invariant
discovery at [k]) starts by creating a [base]. Once the graph is stable, the
base checker is transformed into a [step] using [to_step].

To query a step checker one gives a list of [Term.t * 'a] where ['a] is some
information. Typically, it's used to when checking invariants of candidates
coming from equivalence classes. If an equality is invariant, then we can
remove the term from the eq class of the corresponding representative. In this
case the information has type [Term.t * Term.t] and stores the representative
and the term to drop. *)




(** The base checker is used to check whether some candidate invariants hold
[k] steps away from the initial state. *)
type base

(** Kills a base checker. *)
val kill_base : base -> unit

(** Creates a base checker for some system at some depth. *)
val mk_base_checker : 'a InputSystem.t -> TransSys.t -> Numeral.t -> base

(** The terms that hold in the initial states of a system, among some terms
over one state, at offset zero. Leaves out those the solver cannot tell. *)
val hold_initially :
  'a InputSystem.t -> TransSys.t -> Term.t list -> Term.t list

(** Adds some invariants to a base checker.
Second argument is the one-state invariants, third is the two-state ones. *)
val base_add_invariants : base -> bool -> Term.t list -> unit

(** Checks whether some terms are falsifiable [k] states away from the initial
state, where [k] is the internal depth of the base checker.

Returns an option of a model falsifying some of the terms. With [vars], the
model only has the values of these state variables: the terms the model is
for may not read all of them, and an array is read element by element.
Raises [SMTSolver.Too_many_array_elements] if the arrays of the model have
more than [SMTSolver.max_array_elements] elements. *)
val query_base :
  ?vars:StateVar.StateVarSet.t ->
  'a InputSystem.t -> base -> Term.t list -> Model.t option




(** The step checker is used to check whether some candidate invariants hold in
the [k]-inductive step instance. *)
type step

(** Kills a step checker. *)
val kill_step : step -> unit

(** Transforms a base checker into a step checker.

The step checker thus obtained correspond to the [k]-induction step instance
the base checker corresponds to. That is, the transition relation is unrolled
one step further and the initial state constraint is removed. *)
val to_step : base -> step

(** Certificate ([k]) of a step checker. *)
val step_cert : step -> int

(** Adds invariants to a step checker.
Second argument is the one-state invariants, third is the two-state ones. *)
val step_add_invariants : step -> bool -> Term.t list -> unit

(** Queries step.

Takes some [candidates], a list of elements of type [(Term.t, 'a)]. The second
element is understood as some information about the candidate.

The "information" represented by ['a] is used when checking equality candidate
invariants coming from equivalence classes from the graph. The info is then a
pair representative / eq class member meaning that if the candidate is indeed
invariant, we can drop the class member from the equivalence class.

Returns the elements of [candidates] for which the first element of the pair
(the term) is an invariant, and those the solver cannot decide. *)
val query_step :
  bool -> 'a InputSystem.t -> step -> (Term.t * 'b) list ->
  (Term.t * 'b) list * (Term.t * 'b) list

(** Queries step, returns an option of the model, of the state variables
[vars] only if given (see [query_base]). *)
val nu_query_step :
  ?vars:StateVar.StateVarSet.t ->
  bool -> 'a InputSystem.t -> step -> Term.t list -> Model.t option




(** Used to check whether some invariants are implied by the transition
relation alone. That is, [T(0,1) and (not inv(1))] is unsat. *)
type pruning

(** System associated with a pruning checker. *)
val pruning_sys : pruning -> TransSys.t

(** Kills a pruning checker. *)
val kill_pruning : pruning -> unit

(** Creates a pruning checker for a system. *)
val mk_pruning_checker : 'a InputSystem.t -> TransSys.t -> pruning

(** Adds invariants to a pruning checker.
Second argument is the one-state invariants, third is the two-state ones. *)
val pruning_add_invariants : pruning -> bool -> Term.t list -> unit

(** Checks if some terms are trivially implied by the transition relation.

Returns a pair of the trivial and the non-trivial invariants. *)
val query_pruning : 'a InputSystem.t -> pruning -> Term.t list -> ( Term.t list * Term.t list )

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
