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
(** The evaluation of a division by zero takes the value the model gives to
    it, and the operations on models keep these values. *)

open OUnit2

let num = Term.mk_num_of_int
let dec n = Term.mk_dec (Decimal.of_int n)

let div a b = Term.mk_intdiv [num a; num b]
let rem a b = Term.mk_mod (num a) (num b)
let real_div a b = Term.mk_div [a; b]

let v_x =
  Var.mk_state_var_instance
    (StateVar.mk_state_var "x" ["testZeroDivisor"] Type.t_int) Numeral.zero
let v_y =
  Var.mk_state_var_instance
    (StateVar.mk_state_var "y" ["testZeroDivisor"] Type.t_int) Numeral.zero

let check model expected t =
  assert_equal ~cmp:Term.equal ~printer:Term.string_of_term expected
    (Eval.term_of_value (Eval.eval_term [] model t))

let model () =
  let m =
    Model.of_list [ (v_x, Model.Term (num 7)) ; (v_y, Model.Term (num 0)) ]
  in
  Model.set_application m (div 7 0) (num 3) ;
  Model.set_application m (rem 7 0) (num 4) ;
  Model.set_application m (real_div (dec 7) (dec 0)) (dec 5) ;
  m

let test_values _ =
  let m = model () in
  ignore (Simplify.has_division_by_zero_happened ()) ;
  check m (num 3) (div 7 0) ;
  check m (num 4) (rem 7 0) ;
  check m (dec 5) (real_div (dec 7) (dec 0)) ;
  check m (num 3) (Term.mk_intdiv [Term.mk_var v_x; Term.mk_var v_y]) ;
  (* Other divisors *)
  check m (num 2) (div 7 3) ;
  check m (num 1) (rem 7 3) ;
  assert_bool "the model gives the values"
    (not (Simplify.has_division_by_zero_happened ())) ;
  (* A dividend without a value, and a model without values *)
  check m (num 0) (div 6 0) ;
  check (Model.create 0) (num 0) (div 7 0) ;
  check (Model.create 0) (num 0) (rem 7 0) ;
  assert_bool "a value is taken by default"
    (Simplify.has_division_by_zero_happened ())

(* A fraction is the same dividend however it is computed *)
let test_fraction _ =
  let m = Model.create 0 in
  let d a b = Term.mk_dec Decimal.(of_int a / of_int b) in
  Model.set_application m (real_div (d 1 2) (dec 0)) (dec 9) ;
  check m (dec 9) (real_div (d 2 4) (dec 0))

let test_operations _ =
  let m = model () in
  let keeps m = check m (num 3) (div 7 0) in
  keeps (Model.copy m) ;
  keeps (Model.bump_var Numeral.one m) ;
  keeps (Model.set_var_offset Numeral.one m) ;
  keeps (Model.merge m (Model.create 0)) ;
  keeps (Model.merge (Model.create 0) m) ;
  (* A copy is changed on its own, and the second model has priority *)
  let m' = Model.copy m in
  Model.set_application m' (div 7 0) (num 8) ;
  keeps m ;
  check (Model.merge m m') (num 8) (div 7 0) ;
  keeps (Model.merge m' m)

(* A path and a trace keep the values, and so do the models of its steps *)
let test_paths _ =
  let sv_x = Var.state_var_of_state_var_instance v_x in
  let path = Model.path_from_model [sv_x] (model ()) Numeral.zero in
  let trace = Model.trace_of_path path in
  let check_path path =
    check (Model.model_at_k_of_path path Numeral.zero) (num 3) (div 7 0) ;
    List.iter (fun m -> check m (num 3) (div 7 0)) (Model.models_of_path path)
  in
  check_path path ;
  check_path (Model.path_of_trace trace) ;
  check_path (Model.path_of_trace (Model.import_trace trace))

(* An application with several values has none *)
let test_consistent _ =
  let a, b = div 7 0, div 8 0 in
  let apps, conflicting =
    Model.consistent_applications [a, num 3; b, num 1; a, num 3]
  in
  assert_bool "no conflict" (not conflicting) ;
  assert_equal 2 (List.length apps) ;
  let apps, conflicting =
    Model.consistent_applications [a, num 3; b, num 1; a, num 4; a, num 3]
  in
  assert_bool "conflict" conflicting ;
  assert_equal 1 (List.length apps) ;
  assert_equal ~cmp:Term.equal (num 1) (List.assq b apps)

(* A function symbol without a definition *)
let test_function _ =
  let f = UfSymbol.mk_uf_symbol "f" [Type.t_int] Type.t_int in
  let m = model () in
  Model.set_application m (Term.mk_uf f [num 7]) (num 2) ;
  check m (num 3)
    (Term.mk_plus [num 1; Term.mk_uf f [Term.mk_var v_x]])

let () =
  run_test_tt_main ("division by zero" >::: [
    "values" >:: test_values ;
    "fraction" >:: test_fraction ;
    "operations" >:: test_operations ;
    "paths" >:: test_paths ;
    "consistent" >:: test_consistent ;
    "function" >:: test_function
  ])
