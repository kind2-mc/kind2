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
(** Sharing the subterms of a term with lets.

    Terms are hashconsed, so that a term whose subterms are used twice at each
    level has a tree of a size exponential in its number of levels.
    [Term.share] binds the subterms that occur more than once to variables, so
    that the size of its result is linear in that number, and its value is
    that of the term. *)

open OUnit2

let num = Term.mk_num_of_int
let x = Var.mk_free_var (HString.mk_hstring "x") Type.t_int

(* [a_0 = x] and [a_(i+1) = (if a_i > i then a_i + 1 else a_i - x) div 2] *)
let chain n =
  let rec chain i a =
    if i = n then a
    else
      let a' =
        Term.mk_intdiv [
          Term.mk_ite (Term.mk_gt [a; num i])
            (Term.mk_plus [a; num 1]) (Term.mk_minus [a; Term.mk_var x]);
          num 2 ]
      in
      chain (succ i) a'
  in
  chain 0 (Term.mk_var x)

let value model t =
  Eval.eval_term [] model t |> Eval.num_of_value |> Numeral.to_int

let test_value _ =
  List.iter (fun n ->
    let t = chain n in
    List.iter (fun x_value ->
      let model = Model.of_list [ x, Model.Term (num x_value) ] in
      assert_equal ~printer:string_of_int (value model t)
        (value model (Term.share t))
    ) [ -7; 0; 3; 50 ]
  ) [ 0; 1; 2; 8; 12 ]

(* The number of nodes [Term.map] visits, which visits the terms of a let
   once, and does not unfold them *)
let size t =
  let n = ref 0 in
  ignore (Term.map (fun _ t -> incr n ; t) t) ;
  !n

let test_size _ =
  let s40 = size (Term.share (chain 40)) in
  let s80 = size (Term.share (chain 80)) in
  assert_bool
    (Printf.sprintf "size %d for 40 levels, %d for 80" s40 s80)
    (s80 < 3 * s40)

(* A term without shared subterms is returned as it is *)
let test_unshared _ =
  let t =
    Term.mk_plus [Term.mk_var x; Term.mk_times [num 2; Term.mk_var x]]
  in
  assert_equal ~cmp:Term.equal ~printer:Term.string_of_term t (Term.share t)

let () =
  run_test_tt_main ("share" >::: [
    "value" >:: test_value ;
    "size" >:: test_size ;
    "unshared" >:: test_unshared ;
  ])
