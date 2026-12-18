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


(* Natively, the domains and threads of OCaml *)

module Domain = struct
  type 'a t = 'a Stdlib.Domain.t
  type id = int
  let spawn = Stdlib.Domain.spawn
  let join = Stdlib.Domain.join
  let self () = (Stdlib.Domain.self () :> int)
  let get_id d = (Stdlib.Domain.get_id d :> int)
  let cpu_relax = Stdlib.Domain.cpu_relax
  module DLS = Stdlib.Domain.DLS
end

module Thread = Thread

module Condition = Stdlib.Condition
