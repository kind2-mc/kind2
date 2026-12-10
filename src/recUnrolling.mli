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

(** Unrolling of recursive functions driven by counterexamples

    Outside of compositional analyses, a recursive function is unrolled a
    number of times in the transition system, and the recursive calls past
    those unrollings are left unconstrained (see [LustreTransSys]). A
    counterexample that reaches such a call may be spurious. When one does,
    the function is unrolled once more and the engines run again on the
    system built anew, with what they had established carried over (see
    [Kind2Flow]); this is not an analysis of its own. Once a function is at
    the limit set with [--rec_unrollings], a property whose counterexample
    reaches its cutoff is left unknown.

    This module keeps, for the analysis under way, the functions to unroll
    further and the properties given up on. *)

(** The number of unrollings of a recursive function in the analysis *)
val depth : Analysis.param -> Scope.t -> int

(** Forget the requests and the properties given up on: a new system is
    analyzed *)
val reset : unit -> unit

(** Forget the requests, and count the instances of the recursive
    functions of the system the engines are about to run on, to tell how
    fast the unrollings multiply them *)
val start_round : TransSys.t -> unit

(** A counterexample to the property reached the cutoffs of the functions.
    Those below the limits are requested to be unrolled further; if there
    is none, the property is given up on, and the functions at a limit
    that were not reported yet are returned, to be reported once: first
    those whose next unrolling is expected to exceed the instances allowed
    with [--rec_instances], then those at the limit set with
    [--rec_unrollings]. *)
val request :
  Analysis.param -> string -> Scope.t list ->
  [ `Requested | `At_limit of Scope.t list * Scope.t list ]

(** The functions requested to be unrolled further *)
val requested : unit -> Scope.t list

(** The recursive functions the counterexample to the property may be
    spurious for: a cutoff of theirs is reached by the counterexample, and
    the counterexample is not known to be genuine. It is genuine if the
    functions as they are violate the property with the inputs of the
    counterexample. The supervisor asks a solver for a violation with those
    inputs, evaluates the calls past the unrollings the model executes at
    their concrete arguments, with the definitions of the functions in a
    solver of their own, gives their values back to the query as facts, and
    asks again, until the model only executes calls it knows the values of
    (genuine) or there is no violation left (spurious). A function without a
    definition, a call that cannot be evaluated or a query that cannot be
    decided in time, or a round whose undecided checks, or whose decided
    ones, have taken their budget, leave the counterexample suspect. The supervisor is meant to
    call this.

    The outcome is [`Reached functions] for a suspect counterexample, and
    [`Genuine cex] otherwise. A counterexample that reaches no cutoff is
    given back as it is. One that reaches cutoffs and is shown genuine is
    replaced by the model of the last query, if the solver gives it: an
    execution with the same inputs where the calls past the unrollings that
    it executes have the values of the functions, where the counterexample
    gives them whatever values falsified the property. It is not replaced
    when the system leaves out the finiteness constraints of some
    containers, as the model may have infinite ones. *)
val suspect :
  TransSys.t -> string -> (StateVar.t * Model.value list) list ->
  [ `Reached of Scope.t list
  | `Genuine of (StateVar.t * Model.value list) list ]

(** The formulas that fix the term of a variable to its value in a
    counterexample: an array of known size to the values of its elements;
    the value of another array is left out *)
val fix_value : Term.t -> Model.value -> Term.t list

(** [declare_and_init solver sys k] declares the variables of the system
    up to the instant [k] in the solver, with its sorts and functions, and
    asserts its global constraints and its initial state at [0] *)
val declare_and_init : SMTSolver.t -> TransSys.t -> Numeral.t -> unit

(** The counterexample to the property, which is reported, executes
    instances of recursive functions that their contracts abstract, in a
    compositional and modular analysis. If the functions as they are, rather
    than their contracts, violate the property with the inputs of the
    counterexample, the property is recorded as falsified by the functions
    (see [genuine_properties]): refining the functions, which only replaces
    their contracts by their bodies, cannot prove it. The check is the one of
    [suspect], with the abstracted instances as well as the calls past the
    unrollings, and takes from the same budget; an undecided counterexample
    is not recorded. It is made on the system [sliced ()] gives, the system
    of the analysis sliced to the property, if any, and on the system of the
    analysis otherwise. The supervisor is meant to call this.

    [at_end f] is [Some e] when no analysis can refine the recursive
    function [f] further than in this one, [e] saying why, and [None]
    otherwise. When that holds of every function with an abstracted
    instance in the sliced system, the counterexample is checked in any
    analysis, compositional and modular or not, and if it is not shown
    genuine, the property is given up on (see [is_exhausted]): no refinement
    can rule the counterexample out, and it may rely on outputs the
    functions do not have. The outcome is then [`Give_up functions], with
    the functions not given up on before, each with its [e], for the
    supervisor to leave the property unknown and say why. A later
    counterexample to a property given up on is checked again, and
    reported if it is shown genuine. It is [`Report] otherwise, for the
    supervisor to report the counterexample, and always for a termination
    check, which the contracts of the recursive calls do not constrain:
    its counterexample is checked only in an analysis that refines, as
    before, to record it if it is genuine. *)
val check_abstractions :
  sliced:(unit -> TransSys.t option) ->
  at_end:(Scope.t -> 'a option) ->
  TransSys.t -> string -> (StateVar.t * Model.value list) list ->
  [ `Report | `Give_up of (Scope.t * 'a) list ]

(** The properties recorded by [check_abstractions] since [reset] *)
val genuine_properties : unit -> string list

(** The values of the calls to recursive functions that [check_abstractions]
    evaluated since [reset], while showing a counterexample spurious: each a
    functional symbol of an output of the function, with the concrete
    arguments of the call and its value. These are values the functions do
    have, which the contracts that abstract them allowed to differ (see
    [Analysis.info.learned]). *)
val learned_facts : unit -> (UfSymbol.t * Term.t list * Term.t) list

(** Whether the property was given up on *)
val is_exhausted : string -> bool

(** Whether every property of the system is proved, disproved or given up
    on *)
val all_settled : TransSys.t -> bool
