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
(** Extraction of an active path from a formula a model does not decide.

    The model of an array is not evaluated, so neither is an equation between
    two arrays unless they are the same term. [Extract.extract] dropped a
    formula with such an equation, and the conjunction it returned did not
    imply the formula. It must keep the formula, with its Boolean variables
    replaced by their values, as these are eliminated apart. *)

open OUnit2

let mk_var name ty =
  Var.mk_state_var_instance (StateVar.mk_state_var name ["test"] ty) Numeral.zero

let t_array = Type.mk_array Type.t_int Type.t_int
let v_a = mk_var "a" t_array
let v_b = mk_var "b" t_array
let v_p = mk_var "p" Type.t_bool
let v_q = mk_var "q" Type.t_bool
let v_x = mk_var "x" Type.t_int
let p = Term.mk_var v_p
let q = Term.mk_var v_q
let x = Term.mk_var v_x
let arrays_equal = Term.mk_eq [Term.mk_var v_a; Term.mk_var v_b]

let map = Model.Map (Model.MIL.singleton [0] (Term.mk_num_of_int 0))

let model = Model.of_list [
  (v_a, map); (v_b, map);
  (v_p, Model.Term Term.t_true); (v_q, Model.Term Term.t_false);
  (v_x, Model.Term (Term.mk_num_of_int 0)) ]

let printer l = String.concat ", " (List.map Term.string_of_term l)

let check term bool rest _ =
  let cmp l r = Term.TermSet.(equal (of_list l) (of_list r)) in
  let bool', rest' = Extract.extract [] model term in
  assert_equal ~cmp ~printer bool bool';
  assert_equal ~cmp ~printer rest rest'

let tests = "extraction" >::: [
  "decided disjunction" >:: (
    check (Term.mk_or [q; Term.mk_and [p; Term.mk_eq [x; Term.mk_num_of_int 0]]])
      [p] [Term.mk_eq [x; Term.mk_num_of_int 0]]);
  (* A premise and the conclusion may be the same term: the one chosen is the
     premise if the term is false, and the conclusion if it is true *)
  "implication of the same term, false" >:: (
    check (Term.mk_implies [q; q]) [Term.mk_not q] []);
  "implication of the same term, true" >:: (
    check (Term.mk_implies [p; p]) [p] []);
  "implication with two premises, one the same term" >:: (
    check (Term.mk_implies [p; q; q]) [Term.mk_not q] []);
  "undecided disjunction" >:: (
    check (Term.mk_or [q; arrays_equal])
      [Term.mk_not q] [Term.mk_or [Term.t_false; arrays_equal]]);
  "undecided conjunction, negated" >:: (
    check (Term.mk_not (Term.mk_and [p; arrays_equal]))
      [p] [Term.mk_not (Term.mk_and [Term.t_true; arrays_equal])]);
  "undecided condition of an ite" >:: (
    let atom c =
      Term.mk_eq [x; Term.mk_ite c (Term.mk_num_of_int 0) (Term.mk_num_of_int 1)]
    in
    check (Term.mk_and [p; atom (Term.mk_or [q; arrays_equal])])
      [p; Term.mk_not q] [atom (Term.mk_or [Term.t_false; arrays_equal])]);
  (* The evaluation takes the division of 1 by x = 0 as zero, so it makes the
     formula false, but the solver may satisfy it with another value *)
  "formula false in the evaluation" >:: (
    let one = Term.mk_num_of_int 1 in
    let division = Term.mk_eq [one; Term.mk_intdiv [one; x]] in
    check (Term.mk_and [p; Term.mk_or [q; division]])
      [p; Term.mk_not q]
      [Term.mk_and [Term.t_true; Term.mk_or [Term.t_false; division]]]);
]

let () = run_test_tt_main tests
