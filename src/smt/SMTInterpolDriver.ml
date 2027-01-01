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

(* The first version known to support machine integers, as the number of
   commits since 2.5. Version 2.5-1274 does not. *)
let machine_integers_version = 1388

(* Whether the version of the JAR supports machine integers, once known. Several
   engines may compute it at the same time, with the same result. *)
let machine_integers_supported = Atomic.make None

let supports_machine_integers () =
  match Atomic.get machine_integers_supported with
  | Some b -> b
  | None ->
    let output =
      (* It prints its version to the standard error *)
      Lib.syscall
        (Filename.quote_command "java"
           ["-jar"; Flags.Smt.smtinterpol_jar (); "-version"]
         ^ " 2>&1")
    in
    let b =
      try
        Scanf.sscanf output "SMTInterpol %d.%d-%d" (fun major minor commits ->
          (major, minor) > (2, 5)
          || (major, minor) = (2, 5) && commits >= machine_integers_version)
      with Scanf.Scan_failure _ | Failure _ | End_of_file ->
        (* A release, or an unknown version *)
        try
          Scanf.sscanf output "SMTInterpol %d.%d" (fun major minor ->
            (major, minor) > (2, 5))
        with Scanf.Scan_failure _ | Failure _ | End_of_file -> false
    in
    Atomic.set machine_integers_supported (Some b) ;
    b

let check_logic logic =
  let open TermLib in
  let open TermLib.FeatureSet in
  match logic with
  | `Inferred l when mem BV l && not (supports_machine_integers ()) -> (
    let msg =
      Format.asprintf
        "In %a: this version of SMTInterpol does not support machine \
         integers. Use version 2.5-%d or later"
        Lib.pp_print_kind_module (KEvent.get_module ())
        machine_integers_version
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


(* The conversions between integers and machine integers have the names of
   former versions of SMT-LIB in all the versions of SMTInterpol, and the
   current ones only in the latest. [nat2bv] takes negative integers too. *)
let pp_print_symbol ?arity ppf s =
  match Symbol.node_of_symbol s with
  | `UBV_TO_INT -> Format.pp_print_string ppf "bv2nat"
  | `TO_UBV n | `TO_BV n -> Format.fprintf ppf "(_ nat2bv %d)" n
  | n -> GenericSMTLIBDriver.pp_print_symbol_node ?arity ppf n

let string_of_symbol ?arity s = Format.asprintf "%a" (pp_print_symbol ?arity) s

(* The conversion from a signed machine integer has no former name *)
let expand_sbv_to_int t =
  Term.map
    (fun _ t ->
       match Term.node_of_term t with
       | Term.T.Node (s, [b]) when Symbol.node_of_symbol s = `SBV_TO_INT ->
         let width = Type.bitvectorsize (Term.type_of_term b) in
         Term.mk_signed_bv2nat width b
       | _ -> t)
    t

let pp_print_expr ppf t =
  Term.T.pp_print_term_w pp_print_symbol Var.pp_print_var pp_print_sort ppf
    (expand_sbv_to_int t)

let print_expr = pp_print_expr Format.std_formatter

let string_of_expr t = Lib.string_of_t pp_print_expr t
