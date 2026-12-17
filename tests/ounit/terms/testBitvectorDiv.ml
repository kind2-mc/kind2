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
(** Division and remainder of bit-vectors, compared with the definitions of
    SMT-LIB on every pair of 4-bit values: zero operands, the smallest
    negative value and a division by zero included. *)

open OUnit2

let width = 4
let size = 16
let num = Numeral.of_int
let ubv n = Bitvector.num_to_ubv (num width) (num n)

(* The signed value of the bit-vector of an unsigned value *)
let signed n = if n < size / 2 then n else n - size

let values = List.init size Fun.id

(* OCaml's division of machine integers truncates, as that of SMT-LIB *)
let bvudiv a b = if b = 0 then size - 1 else a / b
let bvurem a b = if b = 0 then a else a mod b
let bvsdiv a b =
  let a = signed a and b = signed b in
  if b = 0 then (if a < 0 then 1 else -1) else a / b
let bvsrem a b =
  let a = signed a and b = signed b in
  if b = 0 then a else a mod b

let check name op expected _ =
  List.iter (fun a ->
    List.iter (fun b ->
      let want = ((expected a b mod size) + size) mod size in
      let got = Numeral.to_int (Bitvector.ubv_to_num (op (ubv a) (ubv b))) in
      assert_equal ~printer:string_of_int
        ~msg:(Printf.sprintf "%s %d %d" name a b) want got)
      values)
    values

let tests = "bit-vector division" >::: [
  "bvudiv" >:: check "bvudiv" Bitvector.ubv_div bvudiv;
  "bvurem" >:: check "bvurem" Bitvector.ubv_rem bvurem;
  "bvsdiv" >:: check "bvsdiv" Bitvector.sbv_div bvsdiv;
  "bvsrem" >:: check "bvsrem" Bitvector.sbv_rem bvsrem;
]

let () = run_test_tt_main tests
