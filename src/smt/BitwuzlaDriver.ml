(* This file is part of the Kind 2 model checker.

   Copyright (c) 2020 by the Board of Trustees of the University of Iowa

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

include GenericSMTLIBDriver

(* Configuration for Bitwuzla *)
let cmd_line
    _ (* logic *)
    timeout
    _ (* produce_models *) 
    _ (* produce_proofs *)
    _ (* produce_unsat_cores *)
    _ (* produce_unsat_assumptions *)
    _ (* minimize_cores *) 
    _ (* produce_interpolants *) =
  (* Path and name of Bitwuzla executable *)
  let bitwuzla_bin = Flags.Smt.bitwuzla_bin () in

  (* Timeout based on Flags.timeout_wall has been disabled because
     it seems to cause performance regressions on some models... *)
  let timeout_global =
    None
    (* if Flags.timeout_wall () > 0.
       then Some (Stat.remaining_timeout () +. 1.0)
       else None*)
  in
  let timeout_local =
    if timeout > 0 then Some (float_of_int timeout) else None
  in
  let timeout = Lib.min_option timeout_global timeout_local in

  let base_cmd = [| bitwuzla_bin |] in
  match timeout with
  | None -> base_cmd
  | Some timeout ->
      let timeout = Format.sprintf "--time=%.0f" (timeout |> ceil) in
      Array.append base_cmd [| timeout |]

let check_sat_limited_cmd _ =
  failwith "check-sat with timeout not implemented for Bitwuzla"

let string_of_logic l =
  let open TermLib in
  let open TermLib.FeatureSet in
  match l with
  | `Inferred fs ->
      if mem DT fs || mem IA fs || mem RA fs then
        failwith "Bitwuzla only supports BV logics"
      else
        GenericSMTLIBDriver.string_of_logic l
  | `None -> "ALL"
  | `SMTLogic s ->
      if String.contains s 'I' || String.contains s 'R' then
        failwith "Bitwuzla only supports BV logics"
      else s

let pp_print_logic fmt l = Format.pp_print_string fmt (string_of_logic l)

(* The type of the term [t], if it has no bound variables: those of a let
   binding or a quantifier have no type *)
let type_of_closed_term (t : Term.t) =
  if Term.T.has_bound_vars t then None else Some (Term.type_of_term t)

(* The term [t] with its equalities between arrays of few elements expanded
   into the equalities between their elements (see [TermLib.elementwise_eq]).

   Bitwuzla 0.9 does not support an equality with a constant array under
   Boolean structure, and answers unknown. It also takes a time that triples
   with each step of an unrolling to reason about the equalities between the
   arrays of consecutive states: seconds after a dozen steps on a single
   array of four elements, and milliseconds on the expansion (#1948).

   An equality whose sides both have bound variables is kept: its type is
   not known. *)
let expand_array_eqs t =
  Term.map
    (fun _ t ->
      (* The node, since a bound variable cannot be destructed *)
      match Term.node_of_term t with
      | Term.T.Node (s, [a; b]) when Symbol.node_of_symbol s = `EQ -> (
        let ty =
          match type_of_closed_term a with
          | Some _ as ty -> ty
          | None -> type_of_closed_term b
        in
        match ty with
        | Some ty when Type.is_array ty -> TermLib.elementwise_eq ty a b
        | _ -> t
      )
      | _ -> t)
    t

let pp_print_expr ppf t =
  GenericSMTLIBDriver.pp_print_expr ppf (expand_array_eqs t)

let print_expr = pp_print_expr Format.std_formatter

let string_of_expr t = Lib.string_of_t pp_print_expr t
