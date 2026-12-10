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

(** Replace array comprehensions with fresh local variables defined by
    array definitions.

    @author Kind 2 development team *)

type error_kind =
  | BoundVariableInComprehension of HString.t
  | UnsupportedComprehensionPosition of string
  | ComprehensionConstantIn of HString.t * string
  | ComprehensionInRefinedConstruction

val error_message : error_kind -> string

type error = [
  | `LustreDesugarArrayComprehensionsError of Lib.position * error_kind
  | `LustreTypeCheckerError of Lib.position * LustreTypeChecker.error_kind
  | `LustreAstInlineConstantsError of Lib.position * LustreAstInlineConstants.error_kind
]

(** [restore e] replaces in [e] the fresh locals introduced by
    [desugar_array_comprehensions] with the comprehensions they stand for, as
    written, to print [e] as the user wrote it *)
val restore : LustreAst.expr -> LustreAst.expr

(** Replace each array comprehension [(e foreach i, j)^m^n] in the body of a
    node or a function with a fresh local [x] defined by the equation
    [x[i][j] = e], and each one in a contract with a fresh ghost variable
    defined element-wise in the same way. Equal comprehensions without calls
    share a variable in a node body, and in a contract. Returns the context
    with the ghost variables introduced in a contract node among its exports,
    which must be passed on, since they are looked up when the contract is
    imported. Returns an error for a comprehension in a type, a decreases
    clause or a ghost constant of a contract, and for one that mentions a
    variable bound around it. Must run after type checking and after
    [inline_comprehension_constants]. *)
val desugar_array_comprehensions :
  TypeCheckerContext.tc_context -> LustreAst.t ->
  (TypeCheckerContext.tc_context * LustreAst.t, [> error]) result

(** [inline_comprehension_constants ctx consts decls] replaces in the nodes,
    functions and contracts of [decls] the constants whose definition
    contains an array comprehension, possibly through another such constant,
    with their definitions, and removes their declarations from the global
    constant declarations [consts] and from the local constants of the
    nodes. Returns an error if such a constant is used in a type, or in a
    ghost constant or a decreases clause of a contract, where a comprehension
    is not supported, and for one that carries the subtype obligation of a
    construction, which inlining its definition would drop.

    Removing a declaration removes the obligation of a refinement type in its
    declared type too, so a carrier of that type, defined by the same
    expression, is declared in its place. For

    {[ const C: Nat^3 = (0 - i foreach i)^3; ]}

    a function with output [C: Nat^3] joins [decls] and reports the obligation
    (see {!LustreConstantsToFunctions.defined_constant_function}); a local
    constant gets a fresh local of its node, as it does when its type mentions
    a type parameter, whose refinement appears only once the node is
    instantiated. A global carrier has no imported companion, so its type goes
    unchecked for realizability. Returns [ctx] with the carriers among its
    nodes. Must run before [desugar_array_comprehensions]. *)
val inline_comprehension_constants :
  TypeCheckerContext.tc_context -> LustreAst.t -> LustreAst.t ->
  (TypeCheckerContext.tc_context * LustreAst.t * LustreAst.t, [> error]) result
