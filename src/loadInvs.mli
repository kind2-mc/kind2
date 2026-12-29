(* This file is part of the Kind 2 model checker.

   Copyright (c) 2015-2019 by the Board of Trustees of the University of Iowa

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

(** Load cached invariants *)
val load_cached_invariants : TransSys.t -> Analysis.param -> TransSys.t

(** Callee scopes abstracted by their contracts in this analysis (the top
   itself excluded), as sorted file-safe atoms. *)
val abstraction_key : Analysis.param -> string list

(** The [(analysis ...)] sections of the cache file at the given path, as
    [((kind, abstraction key), number of invariants, text of the section)],
    in file order. Empty if the file does not exist or cannot be read. *)
val cached_sections : string -> ((string * string list) * int * string) list
