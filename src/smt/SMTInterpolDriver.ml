(* This file is part of the Kind 2 model checker.

   Copyright (c) 2022 by the Board of Trustees of the University of Iowa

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

(* SMTInterpol refuses a free sort symbol in a logic without UF *)
let string_of_logic l =
  GenericSMTLIBDriver.string_of_logic (add_uf_for_free_sorts l)

let pp_print_logic fmt l = Format.pp_print_string fmt (string_of_logic l)

(* A version as the major and minor numbers, and the number of commits since
   that release, 0 for the release itself *)

(* The first version known to support machine integers. Version 2.5-1274 does
   not. *)
let machine_integers_version = (2, 5, 1388)

(* The version that renamed the conversions between integers and machine
   integers to the names of SMT-LIB 2.7 *)
let new_conversion_names_version = (2, 5, 1393)

let string_of_version (major, minor, commits) =
  Format.sprintf "%d.%d-%d" major minor commits

(* The version of the JAR, [None] if its output has none *)
let compute_version () =
  let output =
    (* It prints its version to the standard error *)
    Lib.syscall
      (Filename.quote_command "java"
         ["-jar"; Flags.Smt.smtinterpol_jar (); "-version"]
       ^ " 2>&1")
  in
  let version_re =
    Str.regexp
      "SMTInterpol \\([0-9]+\\)\\.\\([0-9]+\\)\\(-\\([0-9]+\\)\\)?"
  in
  (* The JVM may print something before, as it does for the options in
     JAVA_TOOL_OPTIONS *)
  match Str.search_forward version_re output 0 with
  | exception Not_found -> None
  | _ ->
    let number i = int_of_string (Str.matched_group i output) in
    Some (number 1, number 2, try number 4 with Not_found -> 0)

(* The version once known. Several engines may compute it at the same time,
   with the same result. *)
let version = Atomic.make None

let is_at_least v =
  let version =
    match Atomic.get version with
    | Some v -> v
    | None ->
      let v = compute_version () in
      Atomic.set version (Some v) ;
      v
  in
  match version with
  | Some version -> compare version v >= 0
  | None -> false

let supports_machine_integers () = is_at_least machine_integers_version

let check_logic logic =
  let open TermLib in
  let open TermLib.FeatureSet in
  match logic with
  | `Inferred l when mem BV l && not (supports_machine_integers ()) -> (
    let msg =
      Format.asprintf
        "In %a: this version of SMTInterpol does not support machine \
         integers. Use version %s or later"
        Lib.pp_print_kind_module (KEvent.get_module ())
        (string_of_version machine_integers_version)
    in
    failwith msg
  )
  | _ -> ()

(* Configuration for SMTInterpol *)
let cmd_line
    logic
    timeout
    _ (* produce_models *) 
    _ (* produce_proofs *)
    _ (* produce_unsat_cores *)
    _ (* produce_unsat_assumptions *)
    _ (* minimize_cores *) 
    _ (* produce_interpolants *) =

  check_logic logic ;

  (* Path and name of SMTInterpol JAR *)
  let smtinterpol_jar = Flags.Smt.smtinterpol_jar () in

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

  let cmd = [| "java"; "-jar"; smtinterpol_jar; "-q" |] in
  match timeout with
  | None -> cmd
  | Some timeout ->
    let timeout = 
      Format.sprintf "-t %.0f" (timeout |> ceil)
    in
    Array.append cmd [|timeout|]


(* No name of the conversions between integers and machine integers works in
   all versions: the former ones do not know the current names, and the latest
   ones parse the former names, but exit when they are in a get-value. Both
   conversions to machine integers take negative integers too. *)
let pp_print_symbol ?arity ppf s =
  let new_names () = is_at_least new_conversion_names_version in
  match Symbol.node_of_symbol s with
  | `UBV_TO_INT | `BV2NAT ->
    Format.pp_print_string ppf
      (if new_names () then "ubv_to_int" else "bv2nat")
  | `TO_UBV n | `TO_BV n ->
    Format.fprintf ppf "(_ %s %d)"
      (if new_names () then "int_to_bv" else "nat2bv") n
  | n -> GenericSMTLIBDriver.pp_print_symbol_node ?arity ppf n

let string_of_symbol ?arity s = Format.asprintf "%a" (pp_print_symbol ?arity) s

let has_sbv_to_int t =
  let exception Found in
  try
    Term.map
      (fun _ t ->
         match Term.node_of_term t with
         | Term.T.Node (s, _) when Symbol.node_of_symbol s = `SBV_TO_INT ->
           raise Found
         | _ -> t)
      t
    |> ignore ;
    false
  with Found -> true

(* The conversion from a signed machine integer has no former name, and the
   latest versions exit when it is in a get-value.

   Its expansion needs the width of the argument, and a bound variable has no
   type: the variables of the binders are replaced by free ones, and bound
   again. *)
let expand_sbv_to_int t =
  (* [depth] is the number of variables bound around [t] *)
  let rec expand depth t =
    match Term.node_of_term t with
    | Term.T.FreeVar _ | Term.T.BoundVar _ | Term.T.Leaf _ -> t
    | Term.T.Node (s, [b]) when Symbol.node_of_symbol s = `SBV_TO_INT ->
      let b = expand depth b in
      Term.mk_signed_bv2nat (Type.bitvectorsize (Term.type_of_term b)) b
    | Term.T.Node (s, l) -> Term.mk_app s (List.map (expand depth) l)
    | Term.T.Annot (t, a) -> Term.T.mk_annot (expand depth t) a
    | Term.T.Let (lambda, l) ->
      let vars, body = expand_lambda depth lambda in
      Term.mk_let (List.combine vars (List.map (expand depth) l)) body
    | Term.T.Forall lambda ->
      let vars, body = expand_lambda depth lambda in
      Term.mk_forall vars body
    | Term.T.Exists lambda ->
      let vars, body = expand_lambda depth lambda in
      Term.mk_exists vars body
  and expand_lambda depth lambda =
    let Term.T.L (sorts, body) = Term.T.node_of_lambda lambda in
    let n = List.length sorts in
    let vars = List.mapi (fun i ty -> Var.mk_binder_var ty (depth + i)) sorts in
    let body =
      Term.map
        (fun db t ->
           match Term.node_of_term t with
           (* The last variable has the index 1 *)
           | Term.T.BoundVar i when i > db ->
             Term.mk_var (List.nth vars (n - (i - db)))
           | _ -> t)
        body
    in
    vars, expand (depth + n) body
  in
  if has_sbv_to_int t then expand 0 t else t

let pp_print_expr ppf t =
  Term.T.pp_print_term_w pp_print_symbol Var.pp_print_var pp_print_sort ppf
    (expand_sbv_to_int t)

let print_expr = pp_print_expr Format.std_formatter

let string_of_expr t = Lib.string_of_t pp_print_expr t
