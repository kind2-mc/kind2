(* This file is part of the Kind 2 model checker.

   Copyright (c) 2023 by the Board of Trustees of the University of Iowa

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

 (** @author Rob Lorch *)

type error_kind =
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

val error_message : error_kind -> string

type error = [
  | `LustreGenNodesError of Lib.position * error_kind
]

(* Whether the node is generated for a type ascription the user wrote, rather
   than for one Kind 2 inserted to check a subtype *)
val is_user_ascription : NodeId.t -> bool

(* Generate nodes/functions for any operators, choose operators, type ascriptions,
   temporal expressions in a clocked position, and restart expressions and
   blocks. Also returns a refusal to report only if the declarations type
   check, since it is usually caused by a type error. *)
val gen_nodes : TypeCheckerContext.tc_context -> 
                         LustreAst.declaration list -> 
                         (LustreAst.declaration list * [> error] option, [> error]) result

(* The global constant and type declarations, with a fresh global constant
   inserted for each record or constructor expression in one of them whose
   field types contain a refinement type. A constant expression is expected
   there, so the refinement cannot be checked by an inserted ascription; the
   declared type of the fresh constant yields the obligation instead. Refuses
   a construction that mentions a variable bound inside it, which no constant
   can be declared for, and leaves unchecked one that mentions a type parameter
   of a polymorphic type declaration, which a global constant cannot carry.
   Returns the declarations, and the fresh constants on their own so that the
   caller can check them as the user's own globals. *)
val global_const_subtype_checks : TypeCheckerContext.tc_context ->
                         LustreAst.declaration list ->
                         (LustreAst.declaration list * LustreAst.declaration list,
                          [> error]) result
