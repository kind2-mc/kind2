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

(* The type of the first of the terms [l] whose type is known *)
let rec type_of_some_term = function
  | [] -> None
  | t :: tl -> (
    match type_of_closed_term t with
    | Some _ as ty -> ty
    | None -> type_of_some_term tl
  )

(* The condition and branches of the term [t], if it is an if-then-else *)
let ite_parts t =
  match Term.node_of_term t with
  | Term.T.Node (s, [c; x; y]) when Symbol.node_of_symbol s = `ITE ->
    Some (c, x, y)
  | _ -> None

(* Whether the term [t] is a constant array *)
let is_const_array t =
  match Term.node_of_term t with
  | Term.T.Node (s, [_]) -> (
    match Symbol.node_of_symbol s with `CONST_ARRAY _ -> true | _ -> false
  )
  | _ -> false

(* The list of [f a b] over the consecutive pairs [a], [b] of [l] *)
let rec consecutive_pairs f = function
  | a :: (b :: _ as tl) -> f a b :: consecutive_pairs f tl
  | _ -> []

(* The list of [f a b] over the pairs [a], [b] of [l], [a] before [b] *)
let rec all_pairs f = function
  | a :: tl -> List.map (f a) tl @ all_pairs f tl
  | [] -> []

(* A term equivalent to [a = b] for arrays [a] and [b] of type [ty], whose
   elements are few enough to be expanded (see [TermLib.elementwise_eq]):
   with the if-then-elses at the top of [a] and [b] lifted above the
   equality, and the equalities in their branches, and those with a
   constant array, expanded into the equalities between the elements *)
let array_eq ty a b =
  let rec array_eq under_ite a b =
    match ite_parts a, ite_parts b with
    | Some (c, x, y), _ ->
      Term.mk_ite c (array_eq true x b) (array_eq true y b)
    | None, Some (c, x, y) ->
      Term.mk_ite c (array_eq true a x) (array_eq true a y)
    | None, None ->
      if under_ite || is_const_array a || is_const_array b then
        TermLib.elementwise_eq ty a b
      else Term.mk_eq [a; b]
  in
  array_eq false a b

(* The term [t] with its equalities and disequalities between arrays of few
   enough elements that have an if-then-else or a constant array as an
   argument rewritten with [array_eq]: an equality of several arguments as the equalities between
   consecutive ones, a [distinct] as the negations of the equalities between
   any two.

   Bitwuzla 0.9 does not support an equality with a constant array under
   Boolean structure, and answers unknown; it supports the expansion. It also
   takes a time that triples with each step of an unrolling on a transition
   [a' = ite(c, store(a, i, v), a)] of a single array of four elements,
   15 s after a dozen steps; 1 s with the if-then-else lifted, and 15 ms
   with the equalities in its branches also expanded (#1948).

   Other equalities between arrays are kept: Bitwuzla handles them faster as
   they are than expanded, such as [a' = a] or [a' = store(a, i, v)] at the
   top of a transition, 25 times faster on 16 arrays of 4 elements. So are equalities between arrays of more elements, for which
   lifting an if-then-else made Bitwuzla answer unknown, and equalities
   whose arguments all have bound variables: their type is not known. *)
let expand_array_eqs t =
  Term.map
    (fun _ t ->
      (* The node, since a bound variable cannot be destructed *)
      match Term.node_of_term t with
      | Term.T.Node (s, (_ :: _ :: _ as args))
        when List.exists
               (fun a -> is_const_array a || ite_parts a <> None) args -> (
        let rewrite pairs eq =
          match type_of_some_term args with
          | Some ty when TermLib.is_expanded_array ty ->
            Term.mk_and (pairs (eq ty) args)
          | _ -> t
        in
        match Symbol.node_of_symbol s with
        | `EQ -> rewrite consecutive_pairs array_eq
        | `DISTINCT ->
          rewrite all_pairs (fun ty a b -> Term.mk_not (array_eq ty a b))
        | _ -> t
      )
      | _ -> t)
    t

let pp_print_expr ppf t =
  GenericSMTLIBDriver.pp_print_expr ppf (expand_array_eqs t)

let print_expr = pp_print_expr Format.std_formatter

let string_of_expr t = Lib.string_of_t pp_print_expr t
