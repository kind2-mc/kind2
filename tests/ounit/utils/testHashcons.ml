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
(** The tags of hash-consed values do not depend on when the garbage
    collector runs.

    A value nothing refers to any more keeps its tag until the domain
    reclaims the values it no longer uses, which happens after a number
    of values were added to its tables, and not when the collector
    decides to run. *)

open OUnit2

module H = Hashcons.Make (struct
  type t = string
  type prop = unit
  let equal = String.equal
  let hash = Hashtbl.hash
end)

let table = H.create 251

(* A string built afresh, so that nothing but the table refers to it *)
let fresh s i = String.concat "" [ s; string_of_int i ]

(* The tag of the value for [s], whose representative is not kept *)
let tag_of s = (H.hashcons table s ()).Hashcons.tag

(* Enough values to reach the next reclamation *)
let add_many prefix = for i = 1 to 500_000 do ignore (tag_of (fresh prefix i)) done

(* A value nothing refers to keeps its tag across collections *)
let test_tag_survives_collections _ =
  skip_if Sys.win32 "values are only held weakly on Windows" ;
  let t1 = tag_of (fresh "unused" 0) in
  Gc.full_major () ;
  Gc.compact () ;
  let t2 = tag_of (fresh "unused" 0) in
  assert_equal ~printer:string_of_int t1 t2

(* A value nothing refers to is reclaimed at the next reclamation, and
   gets a new tag when it is built again *)
let test_unused_value_reclaimed _ =
  let t1 = tag_of (fresh "dropped" 0) in
  add_many "filler" ;
  let t2 = tag_of (fresh "dropped" 0) in
  assert_bool "reclaimed value built again with its old tag" (t1 <> t2)

(* A value still in use keeps its tag across reclamations *)
let test_used_value_kept _ =
  let v = H.hashcons table (fresh "used" 0) () in
  add_many "more" ;
  let t2 = tag_of (fresh "used" 0) in
  assert_equal ~printer:string_of_int v.Hashcons.tag t2 ;
  ignore (Sys.opaque_identity v)

let suite =
  "Hashcons" >::: [
    "tag survives collections" >:: test_tag_survives_collections ;
    "unused value reclaimed" >:: test_unused_value_reclaimed ;
    "used value kept" >:: test_used_value_kept ;
  ]

let () = run_test_tt_main suite
