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

module LA = LustreAst
module AH = LustreAstHelpers
open OUnit2

let dp = Lib.dummy_pos
let id s = HString.mk_hstring s
let v s = LA.Ident (dp, id s)
let num n = LA.Const (dp, LA.Num (id (string_of_int n)))

(* forall (i: int) 0 <= i => a[i] > 0, with i named [i] *)
let quant i =
  LA.Quantifier (dp, LA.Forall, [(dp, id i, LA.Int dp)],
    LA.BinaryOp (dp, LA.Impl, LA.CompOp (dp, LA.Lte, num 0, v i),
      LA.CompOp (dp, LA.Gt, LA.IndexAccess (dp, v "a", v i, LA.Unknown), num 0)))

let compr i = LA.ArrayComprehension (dp, [(dp, id i, num 3)], LA.BinaryOp (dp, LA.Plus, v i, v "a"))

let any i = LA.AnyOp (dp, (dp, id i, LA.Int dp), LA.CompOp (dp, LA.Gt, v i, v "a"))

let mtch i =
  LA.Match (dp, v "t",
    [ (LA.Pat (dp, id "A", [LA.VarPat (dp, id i)]), v i);
      (LA.VarPat (dp, id "B"), num 0) ], None)

let equal_hash name mk =
  name >:: fun _ ->
    let e1 = mk ".bound_i_1" and e2 = mk ".bound_j_2" in
    assert_equal (Ok true) (AH.syn_expr_equal None e1 e2);
    assert_equal (AH.hash None e1) (AH.hash None e2)

let tests = [
  equal_hash "alpha-equivalent quantifiers hash alike" quant;
  equal_hash "alpha-equivalent comprehensions hash alike" compr;
  equal_hash "alpha-equivalent any operators hash alike" any;
  equal_hash "alpha-equivalent match arms hash alike" mtch;
]

let _ = run_test_tt_main ("ast helper tests" >::: tests)
