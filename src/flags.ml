(* This file is part of the Kind 2 model checker.

   Copyright (c) 2015 by the Board of Trustees of the University of Iowa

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


open Lib

(* Workflow: see [flags.mli]. *)

exception Error

exception SolverNotFound of string
exception UnsupportedSolver of string
exception UsageError of string

(* Raised on unknown flag. Stores the unknown flag. *)
exception UnknownFlag of string
(* Raised on bad argument for existing flag. Stores an explanation, the flag
and the description of the flag. *)
exception BadArg of string * (string * Arg.spec * (Format.formatter -> unit))


(* Strings recognized as the bool value [true]. *)
let true_strings = [ "true" ; "on" ; "t" ]
(* Strings recognized as the bool value [false]. *)
let false_strings = [ "false" ; "off" ; "f" ]

(* Bool formatter. *)
let fmt_bool fmt b =
  Format.fprintf fmt "%s" (if b then "true" else "false")

(* Parses a bool and sets a reference. *)
let bool_arg reference = Arg.Bool (fun b -> reference := b)


(* Prints a flag [(flag, spec, desc)]. *)
let fmt_flag fmt (flag, spec, desc) =
  Format.fprintf
    fmt
    "@[<v>%t@[<v>%t@]@]"
    (fun fmt -> match spec with
      | Arg.Unit _ | Arg.Set _ | Arg.Clear _ ->
        Format.fprintf fmt "\x1b[1m%-10s\x1b[0m " flag
      | Arg.Bool _ ->
        Format.fprintf fmt "\x1b[1m%s <bool>\x1b[0m@   " flag
      | Arg.String _ | Arg.Set_string _ ->
        Format.fprintf fmt "\x1b[1m%s <string>\x1b[0m@   " flag
      | Arg.Int _ | Arg.Set_int _ ->
        Format.fprintf fmt "\x1b[1m%s <int>\x1b[0m@   " flag
      | Arg.Float _ | Arg.Set_float _ ->
        Format.fprintf fmt "\x1b[1m%s <float>\x1b[0m@   " flag
      | _ ->
        failwith "Unsupported Arg.spec (Tuple, Symbol, or Rest)."
    )
    desc

(* Prints all the flags in the input list, given a triples of the flag,
its spec, and its description. *)
let print_flags =
  Format.printf "@[<v>%a@]" (pp_print_list fmt_flag "@ ")


module Make_Spec (_:sig end) = struct
  (* All the flag specification of this module. *)
  let all_specs = ref []
  let format_specs = ref []
  (* The flags of kind2 only: they concern its Lustre front end or the
     analyses only it runs. kmoxi neither shows nor accepts them. *)
  let kind2_only_flags = ref []
  let add_specs specs = all_specs := List.rev_append specs !all_specs
  let add_spec ?(kind2_only = false) flag parse desc =
    all_specs := (flag, parse, desc) :: !all_specs ;
    if kind2_only then kind2_only_flags := flag :: !kind2_only_flags
  let add_format_spec flag parse desc =
    add_spec flag parse desc; format_specs := (flag, parse, desc) :: !format_specs

  (* Returns all the flag specification of this module. *)
  let all_specs () = !all_specs
  let format_specs () = !format_specs

  (* The flag specifications an executable shows and accepts: all of them,
     or all but the ones marked kind2-only *)
  let specs_shown ~with_kind2_only =
    if with_kind2_only then all_specs ()
    else
      List.filter
        (fun (flag, _, _) -> not (List.mem flag !kind2_only_flags))
        (all_specs ())
end

(* Signature of modules for flags. *)
module type FlagModule = sig
  (* Short description of the module. *)
  val desc: string
  (* Explanation of the module. *)
  val fmt_explain: Format.formatter -> unit
  (* Specifications of all the flags in the module. *)
  val all_specs: unit -> (
    string * Arg.spec * (Format.formatter -> unit)
  ) list
end



(* Options related to the underlying SMT solver. *)
module Smt = struct

  include Make_Spec (struct end)
  
  (* Identifier of the module. *)
  let id = "smt"
  (* Short description of the module. *)
  let desc = "SMT solver flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      SMT solvers are the tools Kind 2 relies on to verify systems. Flags@ \
      in this module control which solver Kind 2 uses, the path to the@ \
      binary, and tweak how Kind 2 interacts with the solver at runtime.\
    @]"

  (* Active SMT solver. *)
  type solver = [
    | `Bitwuzla_SMTLIB
    | `cvc5_SMTLIB
    | `MathSAT_SMTLIB
    | `OpenSMT_SMTLIB
    | `SMTInterpol_SMTLIB
    | `Yices2_SMTLIB
    | `Z3_SMTLIB
    | `detect
  ]
  let solver_of_string s =
    match String.lowercase_ascii s with
    | "bitwuzla" -> `Bitwuzla_SMTLIB
    | "cvc5" -> `cvc5_SMTLIB
    | "mathsat" ->  `MathSAT_SMTLIB
    | "opensmt" -> `OpenSMT_SMTLIB
    | "smtinterpol" -> `SMTInterpol_SMTLIB
    | "yices2" -> `Yices2_SMTLIB
    | "yices" ->
      Arg.Bad "Yices 1 is no longer supported; use --smt_solver Yices2" |> raise
    | "z3" -> `Z3_SMTLIB
    | _ -> Arg.Bad "Bad value for --smt_solver" |> raise
  let string_of_solver = function
    | `Bitwuzla_SMTLIB -> "Bitwuzla"
    | `cvc5_SMTLIB -> "cvc5"
    | `MathSAT_SMTLIB -> "MathSAT"
    | `OpenSMT_SMTLIB -> "OpenSMT"
    | `SMTInterpol_SMTLIB -> "SMTInterpol"
    | `Yices2_SMTLIB -> "Yices2"
    | `Z3_SMTLIB -> "Z3"
    | `detect -> "detect"

  (* Suggested order of use (more capabilities, more theories, better performance) *)
  let solver_values = "Z3, cvc5, Yices2, MathSAT, SMTInterpol, OpenSMT, Bitwuzla"
  let solver_default = `detect
  let solver = ref solver_default
  let _ = add_spec
    "--smt_solver"
    (Arg.String (fun str -> solver := solver_of_string str))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          where <string> can be %s@ \
          Set the main SMT solver@ \
          Default: %s\
        @]"
        solver_values
        (string_of_solver solver_default)
    )
  let set_solver s = solver := s
  let solver () = !solver

  type qe_solver = [
    | `cvc5_SMTLIB
    | `Z3_SMTLIB
    | `detect
  ]
  let qe_solver_of_string s =
    match String.lowercase_ascii s with
    | "cvc5" -> `cvc5_SMTLIB
    | "z3" -> `Z3_SMTLIB
    | _ -> Arg.Bad "Bad value for --smt_qe_solver" |> raise
  let string_of_qe_solver = function
    | `cvc5_SMTLIB -> "cvc5"
    | `Z3_SMTLIB -> "Z3"
    | `detect -> "detect"
  let qe_solver_values = "Z3, cvc5"
  let qe_solver_default = `detect
  let qe_solver = ref qe_solver_default
  let _ = add_spec
    "--smt_qe_solver"
    (Arg.String (fun str -> qe_solver := qe_solver_of_string str))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          where <string> can be %s@ \
          Set the SMT solver used for quantifier elimination@ \
          Default: %s\
        @]"
        qe_solver_values
        (string_of_qe_solver qe_solver_default)
    )
  let set_qe_solver s = qe_solver := s
  let qe_solver () = !qe_solver

  type itp_solver = [
    | `cvc5_QE
    | `Bitwuzla_SMTLIB
    | `MathSAT_SMTLIB
    | `OpenSMT_SMTLIB
    | `SMTInterpol_SMTLIB
    | `Z3_QE
    | `detect
  ]
  let itp_solver_of_string s =
    match String.lowercase_ascii s with
    | "cvc5qe" -> `cvc5_QE
    | "bitwuzla" -> `Bitwuzla_SMTLIB
    | "mathsat" -> `MathSAT_SMTLIB
    | "opensmt" -> `OpenSMT_SMTLIB
    | "smtinterpol" -> `SMTInterpol_SMTLIB
    | "z3qe" -> `Z3_QE
    | _ -> Arg.Bad "Bad value for --smt_itp_solver" |> raise
  let string_of_itp_solver = function
    | `Bitwuzla_SMTLIB -> "Bitwuzla"
    | `MathSAT_SMTLIB -> "MathSAT"
    | `OpenSMT_SMTLIB -> "OpenSMT"
    | `SMTInterpol_SMTLIB -> "SMTInterpol"
    | `cvc5_QE -> "cvc5qe"
    | `Z3_QE -> "Z3qe"
    | `detect -> "detect"
  let itp_solver_values = "MathSAT, SMTInterpol, Z3qe, cvc5qe, OpenSMT, Bitwuzla"
  let itp_solver_default = `detect
  let itp_solver = ref itp_solver_default
  let _ = add_spec
    "--smt_itp_solver"
    (Arg.String (fun str -> itp_solver := itp_solver_of_string str))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          where <string> can be %s@ \
          Set the SMT solver used for interpolation@ \
          Default: %s\
        @]"
        itp_solver_values
        (string_of_itp_solver itp_solver_default)
    )
  let set_itp_solver s = itp_solver := s
  let itp_solver () = !itp_solver
  let get_itp_solver () =
    match itp_solver () with
    | `cvc5_QE -> `cvc5_SMTLIB
    | `Bitwuzla_SMTLIB -> `Bitwuzla_SMTLIB
    | `MathSAT_SMTLIB -> `MathSAT_SMTLIB
    | `OpenSMT_SMTLIB -> `OpenSMT_SMTLIB
    | `SMTInterpol_SMTLIB -> `SMTInterpol_SMTLIB
    | `Z3_QE -> `Z3_SMTLIB
    | _ -> failwith "No interpolating SMT solver found"

  (* Activates check-sat with assumptions when supported.
     Domain-local with inheritance: solver drivers may disable it from
     within an engine domain without affecting other engines. *)
  let check_sat_assume_default = true
  let check_sat_assume =
    Domain.DLS.new_key
      ~split_from_parent:(fun r -> ref !r)
      (fun () -> ref check_sat_assume_default)
  let set_check_sat_assume b = Domain.DLS.get check_sat_assume := b
  let _ = add_spec
    "--check_sat_assume"
    (Arg.Bool set_check_sat_assume)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Use check-sat-assuming, or simulate with push/pop@ \
          when false@ \
          Default: %a\
        @]"
      fmt_bool check_sat_assume_default
    )
  let check_sat_assume () = !(Domain.DLS.get check_sat_assume)

  (* Use short name for variables at SMT level. *)
  let short_names_default = true
  let short_names = ref short_names_default
  let _ = add_spec
    "--smt_short_names"
    (bool_arg short_names)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Send short variables names to SMT solver, send full names if false@ \
          Default: %a\
        @]"
      fmt_bool short_names_default
    )
  let set_short_names b = short_names := b
  let short_names () = !short_names


  (* MathSAT binary. *)
  let mathsat_bin_default = "mathsat"
  let mathsat_bin = ref mathsat_bin_default
  let _ = add_spec
    "--mathsat_bin"
    (Arg.Set_string mathsat_bin)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Executable of MathSAT solver@ Default: \"%s\"@]"
        mathsat_bin_default
    )
  let set_mathsat_bin str = mathsat_bin := str
  let mathsat_bin () = !mathsat_bin

  (* OpenSMT binary. *)
  let opensmt_bin_default = "opensmt"
  let opensmt_bin = ref opensmt_bin_default
  let _ = add_spec
    "--opensmt_bin"
    (Arg.Set_string opensmt_bin)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Executable of OpenSMT solver@ Default: \"%s\"@]"
        opensmt_bin_default
    )
  let set_opensmt_bin str = opensmt_bin := str
  let opensmt_bin () = !opensmt_bin

  (* SMTInterpol JAR. *)
  let smtinterpol_jar_default = "smtinterpol.jar"
  let smtinterpol_jar = ref smtinterpol_jar_default
  let _ = add_spec
    "--smtinterpol_jar"
    (Arg.Set_string smtinterpol_jar)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>JAR of SMTInterpol solver@ Default: \"%s\"@]"
        smtinterpol_jar_default
    )
  let set_smtinterpol_jar str = smtinterpol_jar := str
  let smtinterpol_jar () = !smtinterpol_jar

  (* Bitwuzla binary. *)
  let bitwuzla_bin_default = "bitwuzla"
  let bitwuzla_bin = ref bitwuzla_bin_default
  let _ = add_spec
    "--bitwuzla_bin"
    (Arg.Set_string bitwuzla_bin)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Executable of Bitwuzla solver@ Default: \"%s\"@]"
        bitwuzla_bin_default
    )
  let set_bitwuzla_bin str = bitwuzla_bin := str
  let bitwuzla_bin () = !bitwuzla_bin

  (* Z3 binary. *)
  let z3_bin_default = "z3"
  let z3_bin = ref z3_bin_default
  let _ = add_spec
    "--z3_bin"
    (Arg.Set_string z3_bin)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Executable of Z3 solver@ Default: \"%s\"@]"
        z3_bin_default
    )
  let set_z3_bin str = z3_bin := str
  let z3_bin () = ! z3_bin

  (* Domain-local with inheritance: IC3IA instances enable it from
     within their own domain without affecting other engines. *)
  let z3_qe_light =
    Domain.DLS.new_key
      ~split_from_parent:(fun r -> ref !r)
      (fun () -> ref false)
  let set_z3_qe_light b = Domain.DLS.get z3_qe_light := b
  let z3_qe_light () = !(Domain.DLS.get z3_qe_light)

  (* cvc5 binary. *)
  let cvc5_bin_default = "cvc5"
  let cvc5_bin = ref cvc5_bin_default
  let _ = add_spec
    "--cvc5_bin"
    (Arg.Set_string cvc5_bin)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Executable of cvc5 solver@ Default: \"%s\"@]"
        cvc5_bin_default
    )
  let set_cvc5_bin str = cvc5_bin := str
  let cvc5_bin () = !cvc5_bin

  (* Yices 2 binary. *)
  let yices2smt2_bin_default = "yices-smt2"
  let yices2smt2_bin = ref yices2smt2_bin_default
  let _ = add_spec
    "--yices2_bin"
    (Arg.Set_string yices2smt2_bin)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Executable of Yices2 SMT2 solver@ Default: \"%s\"@]"
        yices2smt2_bin_default
    )
  let set_yices2smt2_bin str = yices2smt2_bin := str
  let yices2smt2_bin () = !yices2smt2_bin

  let yices2_smt2models = ref false
  let set_yices2_smt2models b = yices2_smt2models := b
  let yices2_smt2models () = !yices2_smt2models

  (* Until the version of cvc5 shows it computes the value of a variable
     defined as an undecided quantified formula, keep the variable *)
  let cvc5_keep_quantified_vars = ref true
  let set_cvc5_keep_quantified_vars b = cvc5_keep_quantified_vars := b
  let cvc5_keep_quantified_vars () = !cvc5_keep_quantified_vars

  (* Activates logging of SMT interactions. *)
  let trace_default = false
  let trace = ref trace_default
  let _ = add_spec
    "--smt_trace"
    (bool_arg trace)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Write all SMT commands to files@ Default: %a@]"
        fmt_bool trace_default
    )
  let set_trace b = trace := b
  let trace () = !trace

  (* Folder to log the SMT traces into. *)
  let trace_dir = ref "."
  let set_trace_dir s =
    trace_dir := Filename.concat s "smt_trace"
  let trace_dir () = !trace_dir

  let trace_subdir = ref ""
  let set_trace_subdir s =
    trace_subdir := s
  let trace_subdir () = !trace_subdir


  let find_solver ?(filetype="executable") ~fail name bin =
    (* Check if solver executable is on the path, unless the solver runs
       in the program of Kind 2. Where no process can be started, no other
       solver can run. *)
    try
      if SolverProcess.in_process bin then bin
      else if Platform.processes then find_on_path bin
      else raise Not_found
    with
    | Not_found when fail ->
      let msg = Format.sprintf "%s %s %s not found." name filetype bin in
      Log.log L_fatal "@[<v>%s@]" msg;
      raise (SolverNotFound msg)

  
  (* Look for the executable of a solver, and record its full path if found.
     Raise [Not_found] if it is not found, or [SolverNotFound] with [~fail]. *)
  let locate_solver ?(fail = false) = function
    | `Bitwuzla_SMTLIB ->
      find_solver ~fail "Bitwuzla" (bitwuzla_bin ()) |> set_bitwuzla_bin
    | `cvc5_SMTLIB ->
      find_solver ~fail "cvc5" (cvc5_bin ()) |> set_cvc5_bin
    | `MathSAT_SMTLIB ->
      find_solver ~fail "MathSAT" (mathsat_bin ()) |> set_mathsat_bin
    | `OpenSMT_SMTLIB ->
      find_solver ~fail "OpenSMT" (opensmt_bin ()) |> set_opensmt_bin
    | `SMTInterpol_SMTLIB ->
      find_solver ~filetype:"JAR" ~fail "SMTInterpol" (smtinterpol_jar ())
      |> set_smtinterpol_jar
    | `Yices2_SMTLIB ->
      find_solver ~fail "Yices2 SMT2" (yices2smt2_bin ())
      |> set_yices2smt2_bin
    | `Z3_SMTLIB ->
      find_solver ~fail "Z3" (z3_bin ()) |> set_z3_bin
    | `detect -> raise Not_found

  (* The solver whose executable a solver for quantifier elimination or
     interpolation runs *)
  let qe_executable = function
    | `cvc5_SMTLIB -> `cvc5_SMTLIB
    | `Z3_SMTLIB -> `Z3_SMTLIB
    | `detect -> `detect

  let itp_executable = function
    | `cvc5_QE -> `cvc5_SMTLIB
    | `Bitwuzla_SMTLIB -> `Bitwuzla_SMTLIB
    | `MathSAT_SMTLIB -> `MathSAT_SMTLIB
    | `OpenSMT_SMTLIB -> `OpenSMT_SMTLIB
    | `SMTInterpol_SMTLIB -> `SMTInterpol_SMTLIB
    | `Z3_QE -> `Z3_SMTLIB
    | `detect -> `detect

  (* Check that the executable of a solver chosen by the user is found,
     unless it is the one of the main solver, checked already *)
  let check_chosen executable =
    if executable <> solver () then locate_solver ~fail:true executable

  (* Set the role to the first of the solvers whose executable is found, in
     the given order; raise [Not_found] if none is *)
  let rec detect_first set executable = function
    | [] -> raise Not_found
    | s :: rest -> (
      try locate_solver (executable s); set s
      with Not_found -> detect_first set executable rest
    )

  (* Check which SMT solver is available *)
  let check_smtsolver () = match solver () with
    | `detect -> (
      try
        detect_first set_solver (fun s -> s)
          [ `Z3_SMTLIB; `cvc5_SMTLIB; `Yices2_SMTLIB; `MathSAT_SMTLIB;
            `SMTInterpol_SMTLIB; `OpenSMT_SMTLIB; `Bitwuzla_SMTLIB ]
      with Not_found ->
        Log.log L_fatal "No SMT Solver found.";
        raise (SolverNotFound "No SMT Solver found.")
    )
    (* User chose a solver *)
    | s -> locate_solver ~fail:true s

  let check_qe_solver () = match qe_solver () with
    | `detect -> (
      match solver () with
      | `cvc5_SMTLIB -> set_qe_solver `cvc5_SMTLIB;
      | `Z3_SMTLIB -> set_qe_solver `Z3_SMTLIB;
      | _ ->
        try detect_first set_qe_solver qe_executable [ `Z3_SMTLIB; `cvc5_SMTLIB ]
        with Not_found -> () (* We keep `detect to know no qe solver was found *)
    )
    (* User chose a solver *)
    | s -> check_chosen (qe_executable s)

  let check_itp_solver () = match itp_solver () with
    | `detect -> (
      match solver () with
      | `OpenSMT_SMTLIB ->
        (* MathSAT interpolation requires a combination of LIA/LRA,
           which is not currently supported by OpenSMT.
           If the user selects OpenSMT as the main solver, we give
           preference to OpenSMT as the interpolating solver over MathSAT.
        *)
        set_itp_solver `OpenSMT_SMTLIB;
      | _ ->
        try
          detect_first set_itp_solver itp_executable
            [ `MathSAT_SMTLIB; `SMTInterpol_SMTLIB; `Z3_QE; `cvc5_QE;
              `OpenSMT_SMTLIB; `Bitwuzla_SMTLIB ]
        with Not_found -> () (* We keep `detect to know no itp solver was found *)
    )
    (* User chose a solver *)
    | s -> check_chosen (itp_executable s)

  (* Use the given solvers for the solver roles the user left to detection,
     provided their executables are found. A role whose preferred solver is
     not found is left to detection, which then picks the first solver found
     in the usual order. *)
  let prefer_solvers ?solver:main ?itp ?qe () =
    let prefer current preferred executable set =
      match current, preferred with
      | `detect, Some s -> (
        try locate_solver (executable s); set s with Not_found -> ()
      )
      | _ -> ()
    in
    prefer (solver ()) main (fun s -> s) set_solver;
    prefer (itp_solver ()) itp itp_executable set_itp_solver;
    prefer (qe_solver ()) qe qe_executable set_qe_solver
end


(* BMC and k-induction flags. *)
module BmcKind = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "ind"
  (* Short description of the module. *)
  let desc = "BMC / K-induction flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      K-induction is the primary verification technique in Kind 2. It@ \
      consists of two processes:@ \
      > bounded model checking (BMC) explores the reachable states of the\
      @   system looking for a falsification of one of the properties.@ \
      > the (k-inductive) step tries to prove that from `k` succeeding states\
      @   verifying the properties, it not possible to reach a state violating\
      @   any of them. If this holds, then if BMC proved these properties to\
      @   hold in the `k` first states, then by (k-)induction the properties\
      @   hold.@ \
      Internally many techniques such as path compression, multi-property,@ \
      etc. are used to improve the basic scheme described above.@ \
      Flags in this module deal with the behavior of BMC and step.\
    @]"

  let max_default = 0
  let max = ref max_default
  let _ = add_spec
    "--unroll_max"
    (Arg.Set_int max)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Maximal number of iterations for BMC and k-induction@ \
        Default: %d (unlimited: 0)\
      @]"
      max_default
    )
  let max () = !max

  let check_unroll_default = false
  let check_unroll = ref check_unroll_default
  let _ = add_spec
    "--bmc_check_unroll"
    (bool_arg check_unroll)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Check that the unrolling alone is satisfiable@ \
          Default: %a\
        @]"
        fmt_bool check_unroll_default
    )
  let check_unroll () = !check_unroll

  let ind_print_cex_default = false
  let ind_print_cex = ref ind_print_cex_default
  let _ = add_spec
    "--ind_print_cex"
    (bool_arg ind_print_cex)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Print counterexamples to induction@ Default: %a@]"
        fmt_bool ind_print_cex_default
    )
  let ind_print_cex () = !ind_print_cex

  (* Domain-local with inheritance: the inductive step engine may
     disable compression from within its own domain without affecting
     other engines. *)
  let compress_default = true
  let compress =
    Domain.DLS.new_key
      ~split_from_parent:(fun r -> ref !r)
      (fun () -> ref compress_default)
  let set_compress b = Domain.DLS.get compress := b
  let _ = add_spec
    "--ind_compress"
    (Arg.Bool set_compress)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Compress inductive counterexamples@ Default: %a@]"
        fmt_bool compress_default
    )

  let disable_compress () = set_compress false

  let compress () = !(Domain.DLS.get compress)

  let compress_equal_default = true
  let compress_equal = ref compress_equal_default
  let _ = add_spec
    "--ind_compress_equal"
    (bool_arg compress_equal)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Compress inductive counterexamples for states equal modulo inputs@ \
          Default: %a\
        @]"
        fmt_bool compress_equal_default
    )
  let compress_equal () = !compress_equal

  let compress_same_succ_default = false
  let compress_same_succ = ref compress_same_succ_default
  let _ = add_spec
    "--ind_compress_same_succ"
    (bool_arg compress_same_succ)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Compress inductive counterexamples for states with same successors@ \
          Default: %a\
        @]"
        fmt_bool compress_same_succ_default
    )
  let compress_same_succ () = !compress_same_succ

  let compress_same_pred_default = false
  let compress_same_pred = ref compress_same_pred_default
  let _ = add_spec
    "--ind_compress_same_pred"
    (bool_arg compress_same_pred)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Compress inductive counterexamples for states with same predecessors@ \
          Default: %a\
        @]"
        fmt_bool compress_same_pred_default
    )
  let compress_same_pred () = !compress_same_pred

  let lazy_invariants_default = false
  let lazy_invariants = ref lazy_invariants_default
  let _ = add_spec
    "--ind_lazy_invariants"
    (bool_arg lazy_invariants)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Asserts invariants lazily@ Default: %a@]"
        fmt_bool lazy_invariants_default
    )
  let lazy_invariants () = !lazy_invariants

  let split_props_default = false
  let split_props = ref split_props_default
  let _ = add_spec
    "--ind_split_props"
    (bool_arg split_props)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Check the properties one at a time in the inductive step, in@ \
          the order they are given, rather than their conjunction in one@ \
          query. Every property assumes all the others in the previous@ \
          states, and the ones checked before it in the current state as@ \
          well; a pass that falsifies some property is repeated without@ \
          it. Helps when the negation of many quantified properties in@ \
          one query overwhelms the solver.@ \
          Default: %a\
        @]"
        fmt_bool split_props_default
    )
  let split_props () = !split_props

end



(* IC3QE flags. *)
module IC3QE = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "ic3qe"
  (* Short description of the module. *)
  let desc = "IC3-QE flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      The IC3-QE engine is an SMT-based extension of IC3 (a.k.a. PDR) that@ \
      uses quantifier elimination (QE) to generalize counterexamples.@ \
      The QE procedure has its own flags (see module \"qe\").
    @]"

  let check_inductive_default = true
  let check_inductive = ref check_inductive_default
  let _ = add_spec
    "--ic3qe_check_inductive"
    (bool_arg check_inductive)
    (fun fmt ->
    Format.fprintf fmt
      "@[<v>Check inductiveness of blocking clauses@ Default: %a@]"
      fmt_bool check_inductive_default
    )
  let check_inductive () = !check_inductive

  let print_to_file_default = None
  let print_to_file = ref print_to_file_default
  let _ = add_spec
    "--ic3qe_print_to_file"
    (Arg.String (fun str -> print_to_file := Some str))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          where <string> is a file path in an existing directory.@ \
          Output file for blocking clauses@ \
          Default: stdout\
        @]"
    )
  let print_to_file () = !print_to_file

  let inductively_generalize_default = 1
  let inductively_generalize = ref inductively_generalize_default
  let _ = add_spec
    "--ic3qe_inductively_generalize"
    (Arg.Set_int inductively_generalize)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Inductively generalize blocking clauses before forward propagation@ \
          0 = none@ \
          1 = normal IG@ \
          2 = IG with ordering@ \
          Default: %s\
        @]"
        (string_of_int inductively_generalize_default)
    )
  let inductively_generalize () = !inductively_generalize

  let block_in_future_default = true
  let block_in_future = ref block_in_future_default
  let _ = add_spec
    "--ic3qe_block_in_future"
    (bool_arg block_in_future)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Block counterexample in future frames@ Default: %a@]"
        fmt_bool block_in_future_default
    )
  let block_in_future () = !block_in_future

  let block_in_future_first_default = true
  let block_in_future_first = ref block_in_future_first_default
  let _ = add_spec
    "--ic3qe_block_in_future_first"
    (bool_arg block_in_future_first)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Block counterexample in future frames first before returning to@ \
          frame@ \
          Default: %a\
        @]"
        fmt_bool block_in_future_first_default
    )
  let block_in_future_first () = !block_in_future_first

  let fwd_prop_non_gen_default = true
  let fwd_prop_non_gen = ref fwd_prop_non_gen_default
  let _ = add_spec
    "--ic3qe_fwd_prop_non_gen"
    (bool_arg fwd_prop_non_gen)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Also propagate clauses before generalization@ Default: %a@]"
        fmt_bool fwd_prop_non_gen_default
    )
  let fwd_prop_non_gen () = !fwd_prop_non_gen

  let fwd_prop_ind_gen_default = true
  let fwd_prop_ind_gen = ref fwd_prop_ind_gen_default
  let _ = add_spec
    "--ic3qe_fwd_prop_ind_gen"
    (bool_arg fwd_prop_ind_gen)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Inductively generalize all clauses after forward propagation@ \
        Default: %a\
      @]"
      fmt_bool fwd_prop_ind_gen_default
    )
  let fwd_prop_ind_gen () = !fwd_prop_ind_gen

  let fwd_prop_subsume_default = true
  let fwd_prop_subsume = ref fwd_prop_subsume_default
  let _ = add_spec
    "--ic3qe_fwd_prop_subsume"
    (bool_arg fwd_prop_subsume)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Subsumption in forward propagation@ Default: %a@]"
        fmt_bool fwd_prop_subsume_default
    )
  let fwd_prop_subsume () = !fwd_prop_subsume

  let use_invgen_default = true
  let use_invgen = ref use_invgen_default
  let _ = add_spec
    "--ic3qe_use_invgen"
    (bool_arg use_invgen)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Use invariants from invariant generators@ Default: %a@]"
        fmt_bool use_invgen_default
    )
  let use_invgen () = !use_invgen

  type abstr = [ `None | `IA ]
  (*let abstr_of_string = function
    | "None" -> `None
    | "IA" -> `IA
    | _ -> raise (Arg.Bad "Bad value for --ic3_abstr")
  let string_of_abstr = function
    | `IA -> "IA"
    | `None -> "None"
  let abstr_values = [
    `None ; `IA
  ] |> List.map string_of_abstr |> String.concat ", "*)
  let abstr_default = `None
  let abstr = ref abstr_default
  (*let _ = add_spec
    "--ic3_abstr"
    (Arg.String (fun str -> abstr := abstr_of_string str))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          where <string> can be %s@ \
          Choose method of abstraction in IC3@ \
          Default: %s\
        @]"
        abstr_values (string_of_abstr abstr_default)
    )*)
  let abstr () = !abstr

end

(* IC3IA flags. *)
module IC3IA = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "ic3ia"
  (* Short description of the module. *)
  let desc = "IC3-IA flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      The IC3-IA engine is an SMT-based extension of IC3 (a.k.a. PDR) that@ \
      uses implicit (predicate) abstraction (IA).
    @]"

  let max_processes_default = 2
  let max_processes = ref max_processes_default
  let _ = add_spec
    "--ic3ia_max"
    (Arg.Set_int max_processes)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Maximum number of IC3IA parallel processes.@ \
          Each process checks an individual property.@ \
          Default: %d\
        @]"
        max_processes_default
    )
  let max_processes () = !max_processes
end

(* Quantifier elimination module. *)
module QE = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "qe"
  (* Short description of the module. *)
  let desc = "quantifier elimination flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Quantifier elimination (QE) is a technique that, given some variables@ \
      `v_1`, ..., `v_n` and a quantifier-free formula `f`, returns a@ \
      quantifier-free formula equivalent to `(exists (v_1, ..., v_n) f)`.@ \
      The QE method implemented in Kind 2 supports integer arithmetic,@ \
      but not real or machine integer arithmetic. If the solver used is@ \
      Z3 or cvc5 then the solver's QE will be used instead of the internal@ \
      one for systems with real or machine integer variables.@ \
      IC3 and CONTRACTCK are the only Kind 2 technique that uses QE.\
    @]"

  type qe_method = [
    `Precise | `Impl | `Impl2 | `Cooper
  ]
  let qe_method_of_string = function
    | "precise" -> `Precise
    | "impl" -> `Impl
    | "impl2" -> `Impl2
    | "cooper" -> `Cooper
    | _ -> raise (Arg.Bad "Bad value for --qe_method")
  let string_of_qe_method = function
    | `Precise -> "precise"
    | `Impl -> "impl"
    | `Impl2 -> "impl2"
    | `Cooper -> "cooper"
  let qe_method_values = [
    `Precise ; `Impl ; `Impl2 ; `Cooper
  ] |> List.map string_of_qe_method |> String.concat ", "
  (* Domain-local with inheritance: IC3 falls back to another method
     from within its own domain without affecting other engines. *)
  let qe_method_default = `Cooper
  let qe_method =
    Domain.DLS.new_key
      ~split_from_parent:(fun r -> ref !r)
      (fun () -> ref qe_method_default)
  let set_qe_method q = Domain.DLS.get qe_method := q
  let _ = add_spec
    "--qe_method"
    (Arg.String (fun str -> set_qe_method (qe_method_of_string str)))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          where <string> can be %s@ \
          Choose quantifier elimination method@ \
          Default: %s\
        @]"
        qe_method_values (string_of_qe_method qe_method_default)
    )
  let qe_method () = !(Domain.DLS.get qe_method)

  type extract = [ `First | `Vars ]
  let extract_of_string = function
    | "first" -> `First
    | "vars" -> `Vars
    | _ -> raise (Arg.Bad "Bad value for --qe_extract")
  let string_of_extract = function
    | `First -> "first"
    | `Vars -> "vars"
  let extract_values = [
    `First ; `Vars
  ] |> List.map string_of_extract |> String.concat ", "
  let extract_default = `First
  let extract = ref extract_default
  let _ = add_spec
    "--qe_extract"
    (Arg.String (fun str -> extract := extract_of_string str))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          where <string> can be %s@ \
          Heuristics for extraction of implicant@ \
          Default: %s\
        @]"
        extract_values (string_of_extract extract_default)
    )
  let extract () = !extract

  let ae_val_use_ctx_default = true
  let ae_val_use_ctx = ref ae_val_use_ctx_default
  let _ = add_spec
    "--ae_val_use_ctx"
    (bool_arg ae_val_use_ctx)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Use context (premises) in ae_val procedure@ \
        Default: %a\
      @]"
      fmt_bool ae_val_use_ctx_default
    )
  let ae_val_use_ctx () = !ae_val_use_ctx

  let order_var_by_elim_default = false
  let order_var_by_elim = ref order_var_by_elim_default
  let _ = add_spec
    "--order_var_by_elim"
    (bool_arg order_var_by_elim)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Order variables in polynomials by order of elimination@ \
        Default: %a\
      @]"
      fmt_bool order_var_by_elim_default
    )
  let order_var_by_elim () = !order_var_by_elim

  let general_lbound_default = false
  let general_lbound = ref general_lbound_default
  let _ = add_spec
    "--general_lbound"
    (bool_arg general_lbound)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Choose lower bounds containing variables@ \
        Default: %a\
      @]"
      fmt_bool general_lbound_default
    )
  let general_lbound () = !general_lbound
end




(* Contracts flags. *)
module Contracts = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "contracts"
  (* Short description of the module. *)
  let desc = "contract and compositional verification flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Lucent extends Lustre with a syntax for assume-guarantee-like@ \
      contracts. The syntax and semantics of contracts are described in@ \
      Kind 2 documentation.@ \
      Contracts allow to perform compositional verification, where sub-nodes@ \
      with a contract are abstracted away by their specification. Also, the@ \
      test generation technique (see module \"testgen\") relies on contracts@ \
      to generate the testcases.\
    @]"

  let compositional_default = false
  let compositional = ref compositional_default
  let _ = add_spec
    "--compositional"
    (bool_arg compositional)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Abstract subnodes with a contract@ Default: %a@]"
        fmt_bool compositional_default
    )
  let compositional () = !compositional

  let translate_default = None
  let translate = ref translate_default
  let _ = add_spec
    "--translate_contracts"
    ( Arg.String (fun str -> translate := Some str) )
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Translates a contracts in assertions / properties (experimental)@ \
          Default: %t@]"
        (fun fmt ->
          Format.fprintf fmt "%s" (
            match translate_default with
            | None -> "off"
            | Some f -> f
          )
        )
    )
  let translate_contracts () = !translate

  let check_modes_default = true
  let check_modes = ref check_modes_default
  let _ = add_spec
    "--check_modes"
    (bool_arg check_modes)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Checks the modes of a contracts are exhaustive@ \
        Default: %a\
      @]"
      fmt_bool check_modes_default
    )
  let check_modes () = !check_modes

  let check_environment_default = true
  let check_environment = ref check_environment_default
  let _ = add_spec
    "--check_environment"
    (bool_arg check_environment)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Check realizability of contract environments@ \
        Default: %a\
      @]"
      fmt_bool check_environment_default
    )
  let check_environment () = !check_environment

  let check_implem_default = true
  let check_implem = ref check_implem_default
  let _ = add_spec
    "--check_implem"
    (bool_arg check_implem)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Checks the implementation of nodes@ \
        Default: %a\
      @]"
      fmt_bool check_implem_default
    )
  let check_implem () = !check_implem

  let contract_gen_default = false
  let contract_gen = ref contract_gen_default
  let _ = add_spec
    "--contract_gen"
    (bool_arg contract_gen)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Uses invariant generation to infer contracts for a Lucent system.@ \
        Providing contracts, properties and assertion helps but is not@ \
        mandatory. Contracts will be written to the folder specified by@ \
        --output_dir.@ \
        See also --contract_gen_depth and --contract_gen_fine_grain.@ \
        Default: %a\
      @]"
      fmt_bool contract_gen_default
    )
  let contract_gen () = !contract_gen

  let contract_gen_depth_default = 7
  let contract_gen_depth = ref contract_gen_depth_default
  let _ = add_spec
    "--contract_gen_depth"
    (Arg.Int (fun n -> contract_gen_depth := n))
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Controls the depth of exploration used to generate contracts.@ \
        Note that invariant generation is expected to go faster as it@ \
        unrolls (explores) the system.@ \
        Default: %d\
      @]"
      contract_gen_depth_default
    )
  let contract_gen_depth () = !contract_gen_depth


  let assumption_gen_default = false
  let assumption_gen = ref assumption_gen_default
  let _ = add_spec
    "--assumption_gen"
    (bool_arg assumption_gen)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Generates an assumption that blocks all possible violations of@ \
        the invalid properties.@ \
        Default: %a\
      @]"
      fmt_bool assumption_gen_default
    )
  let assumption_gen () = !assumption_gen

  (*let assump_include_outputs_default = true
  let assump_include_outputs = ref assump_include_outputs_default
  let _ = add_spec
    "--outputs_in_assumption"
    (bool_arg assump_include_outputs)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Generated assumptions may include references@ \
        to previous values of output streams.@ \
        Default: %a\
      @]"
      fmt_bool assump_include_outputs_default
    )
  let assump_include_outputs () = !assump_include_outputs*)

  let two_state_assumption_default = false
  let two_state_assumption = ref two_state_assumption_default
  let _ = add_spec
    "--two_state_assumption"
    (bool_arg two_state_assumption)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Generated assumptions may include references@ \
        to previous values of input and output streams.@ \
        Default: %a\
      @]"
      fmt_bool two_state_assumption_default
    )
  let two_state_assumption () = !two_state_assumption

  let assumption_gen_iter_default = 1
  let assumption_gen_iter = ref assumption_gen_iter_default
  let _ = add_spec
    "--assumption_gen_iter"
    (Arg.Int (fun n -> assumption_gen_iter := n))
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Controls the number of iterations used for the generalization of@ \
        the assumption candidate.@ \
        Default: %d\
      @]"
      assumption_gen_iter_default
    )
  let assumption_gen_iter () = !assumption_gen_iter

  let function_realizability_iter_default = 20
  let function_realizability_iter = ref function_realizability_iter_default
  let _ = add_spec
    "--function_realizability_iter"
    (Arg.Int (fun n -> function_realizability_iter := n))
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Maximum number of candidate functions tried when checking whether@ \
        a function contract with temporal operators is realizable by a@ \
        function.@ \
        Default: %d\
      @]"
      function_realizability_iter_default
    )
  let function_realizability_iter () = !function_realizability_iter


  let refinement_default = true
  let refinement = ref refinement_default
  let _ = add_spec
    "--refinement"
    (bool_arg refinement)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        (De)activates refinement in compositional reasoning@ \
        Default: %a\
      @]"
      fmt_bool refinement_default
    )
  let refinement () = !refinement

  (* Unrollings of a recursive function a refinement tries before defining
     it. Two are enough for the proofs whose induction a contract or a lemma
     carries, where the unrolling only has to reach a base case through the
     recursive call; a call whose arguments are constant, or are fixed in a
     counterexample, is evaluated rather than unrolled in a modular
     analysis. *)
  let rec_unrollings_default = 2
  let rec_unrollings = ref rec_unrollings_default
  let _ = add_spec
    "--rec_unrollings"
    (Arg.Set_int rec_unrollings)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Maximum number of unrollings of a recursive function.@ \
        In a compositional and modular analysis, a call to a recursive@ \
        function whose contract does not prove the properties of the@ \
        caller is refined by unrolling the function, once, then up to@ \
        <int> times, with its recursive calls abstracted by the contract.@ \
        In any other analysis, a recursive call past the unrollings of@ \
        its function is left unconstrained, and the function is unrolled@ \
        once more, up to <int> times, when a counterexample reaches@ \
        such a call. In a modular analysis, a call at constant arguments@ \
        to a function proved terminating is evaluated instead, and so is,@ \
        in a compositional one, a call a spurious counterexample fixes@ \
        the arguments of@ \
        Default: %d\
      @]"
      rec_unrollings_default
    )
  let rec_unrollings () = !rec_unrollings

  (* Whether the values of the calls that the check of a spurious
     counterexample evaluated are given to the refinements of the caller *)
  let rec_learn_values_default = true
  let rec_learn_values = ref rec_learn_values_default
  let _ = add_spec
    "--rec_learn_values"
    (bool_arg rec_learn_values)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        In a compositional and modular analysis, give the refinements of@ \
        a caller the values of the calls to recursive functions proved@ \
        terminating that the check of a spurious counterexample evaluated,@ \
        so that they need not unroll the functions as deep as the calls go@ \
        Default: %a\
      @]"
      fmt_bool rec_learn_values_default
    )
  let rec_learn_values () = !rec_learn_values

  (* Instances of recursive functions the unrolling may create *)
  let rec_instances_default = 100
  let rec_instances = ref rec_instances_default
  let _ = add_spec
    "--rec_instances"
    (Arg.Set_int rec_instances)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Maximum number of instances of recursive functions the unrolling@ \
        of the functions may create in a system. It applies to the@ \
        functions whose recursive calls past the unrollings are left@ \
        unconstrained: in a non-compositional analysis, every function not@ \
        declared opaque, and in a compositional one, a function with no@ \
        contract to abstract it with, or declared transparent. It does not@ \
        bound the refinements of a compositional and modular analysis,@ \
        which only --rec_unrollings bounds. A function whose body makes@ \
        several recursive calls, or calls other recursive functions, has@ \
        the instances multiplied at every unrolling; no function is@ \
        unrolled further when the next unrolling is expected to exceed@ \
        <int> instances, and the properties whose counterexamples reach@ \
        their recursive calls are left unknown, as at the limit set with@ \
        --rec_unrollings.@ \
        Default: %d\
      @]"
      rec_instances_default
    )
  let rec_instances () = !rec_instances

  (* Unrollings of a recursive function under its contract when its own
     contract is proved *)
  let rec_contract_unrollings_default = 1
  let rec_contract_unrollings = ref rec_contract_unrollings_default
  let _ = add_spec
    "--rec_contract_unrollings"
    (Arg.Int (fun n ->
       if n < 1 then
         Arg.Bad "--rec_contract_unrollings expects a positive integer" |> raise
       else rec_contract_unrollings := n))
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Number of unrollings of a recursive function in the analysis of the@ \
        function itself, when its recursive calls are abstracted by its@ \
        contract, the induction hypothesis: in a compositional analysis,@ \
        or for an opaque function. A guarantee that the recursive calls@ \
        one level down do not imply, but those <int> levels down do, is@ \
        proved with <int> unrollings@ \
        Default: %d\
      @]"
      rec_contract_unrollings_default
    )
  let rec_contract_unrollings () = !rec_contract_unrollings

  let print_deadlock_default = true
  let print_deadlock = ref print_deadlock_default
  let _ = add_spec
    "--print_deadlock"
    (bool_arg print_deadlock)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Print a deadlocking trace and a conflict when@ \
        a contract is proven unrealizable.@ \
        Default: %a\
      @]"
      fmt_bool print_deadlock_default
    )
  let print_deadlock () = !print_deadlock

  let dump_deadlock_default = false
  let dump_deadlock = ref dump_deadlock_default
  let _ = add_spec
    "--dump_deadlock"
    (bool_arg dump_deadlock)
    (fun fmt ->
      Format.fprintf fmt
        "Dump deadlocking trace to a file. Only in plain text output.@ \
        Default: %b"
        dump_deadlock_default
    )
  let dump_deadlock () = ! dump_deadlock

  let check_contract_is_sat_default = true
  let check_contract_is_sat = ref check_contract_is_sat_default
  let _ = add_spec
    "--check_contract_is_sat"
    (bool_arg check_contract_is_sat)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Check whether a contract proven unrealizable is satisfiable@ \
        Default: %a\
      @]"
      fmt_bool check_contract_is_sat_default
    )
  let check_contract_is_sat () = !check_contract_is_sat

  let print_viable_states_default = false
  let print_viable_states = ref print_viable_states_default
  let _ = add_spec
    "--print_viable_states"
    (bool_arg print_viable_states)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Print a Lucent-like constraint representing the set of@ \
        viable states of a realizable contract.@ \
        Default: %a\
      @]"
      fmt_bool print_viable_states_default
    )
  let print_viable_states () = !print_viable_states

end


(* Certificates and proofs flags. *)
module Certif = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "certif"
  (* Short description of the module. *)
  let desc = "Certification and proof production flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Kind 2 generates (intermediate) certificates in the SMT-LIB 2 format and@ \
      produces proofs in the CPC format.\
    @]"

  (* All the flag specification of this module. *)
  let all_specs = ref []
  (*let add_specs specs = all_specs := List.rev_append specs !all_specs*)
  let add_spec flag parse desc = all_specs := (flag, parse, desc) :: !all_specs

  (* Returns all the flag specification of this module. *)
  let all_specs () = !all_specs

  let certif_default = false
  let certif = ref certif_default
  let _ = add_spec
    "--certif"
    (Arg.Bool (fun b -> certif := b))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Produce SMT-LIB 2 certificates.@ Default: %a@]"
        fmt_bool certif_default
    )

  let proof_default = false
  let proof = ref proof_default
  let _ = add_spec
    "--proof"
    (Arg.Bool (fun b -> proof := b))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Produce CPC proofs.@ Default: %a@]"
        fmt_bool proof_default
    )

  let certif () = !certif
  let proof () = !proof

  type mink = [ `No | `Fwd | `Bwd | `Dicho | `FrontierDicho | `Auto]
  let mink_of_string = function
    | "no" -> `No
    | "fwd" -> `Fwd
    | "bwd" -> `Bwd
    | "dicho" -> `Dicho
    | "frontierdicho" -> `FrontierDicho
    | "auto" -> `Auto
    | _ -> raise (Arg.Bad "Bad value for --certif_mink")
  (* let string_of_mink = function
    | `No -> "no"
    | `Fwd -> "fwd"
    | `Bwd -> "bwd"
    | `Dicho -> "dicho"
    | `FrontierDicho -> "frontierdicho"
    | `Auto -> "auto"*)
  let mink_default = `Auto
  let mink = ref mink_default
  let _ = add_spec
    "--certif_mink"
    (Arg.String (fun str -> mink := mink_of_string str))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          where <string> is no, fwd, bwd, dicho, frontierdicho or auto.@ \
          Select strategy for minimizing k of certificates@ \
          \"no\" for no minimization@ \
          \"fwd\" for a search starting at 1 up to k@ \
          \"bwd\" for a search starting at k and going down to 1@ \
          \"dicho\" for a binary search of the minimum k@ \
          \"frontierdicho\" tries the frontier k/k-1 then employs the dicho stractegy@ \
          \"auto\" to heuristically select the best strategy among the previous ones (default)\
        @]"
    )
  let mink () = !mink


  type mininvs = [ `Easy | `Medium | `MediumOnly | `Hard | `HardOnly ]
  let mininvs_of_string = function
    | "easy" -> `Easy
    | "medium" -> `Medium
    | "mediumonly" -> `MediumOnly
    | "hard" -> `Hard
    | "hardonly" -> `HardOnly
    | _ -> raise (Arg.Bad "Bad value for --certif_mininvs")
  (*let string_of_mininvs = function
    | `Easy -> "easy"
    | `Medium -> "medium"
    | `MediumOnly -> "mediumonly"
    | `Hard -> "hard"
    | `HardOnly -> "hardonly"*)
  let mininvs_default = `Medium
  let mininvs = ref mininvs_default
  let _ = add_spec
    "--certif_mininvs"
    (Arg.String (fun str -> mininvs := mininvs_of_string str))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          where <string> is easy, medium, mediumonly, hard, hardonly.@ \
          Select strategy for minimizing the invariants of certificates@ \
          \"easy\" to only do unsat-core based trimming@ \
          \"medium\" does easy + coarse couter-example based minimization (default)@ \
          \"mediumonly\" does only coarse couter-example based minimization@ \
          \"hard\" does easy + cherry-pick invariants based on couter-examples@ \
          \"hardonly\" only cherry-picks invariants based on couter-examples\
        @]"
    )
  let mininvs () = !mininvs

  (* Certify slicing *)
  let certif_slicing_default = false
  let certif_slicing = ref certif_slicing_default
  let _ = add_spec
    "--certif_slicing"
    (Arg.Bool (fun b -> certif_slicing := b))
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>Produce certificates that slicing is behaviorally equivalent.@ Default: %a@]"
      fmt_bool certif_slicing_default
    )
  let certif_slicing () = !certif_slicing

  (* JKIND binary. *)
  let jkind_bin_default = "jkind"
  let jkind_bin = ref jkind_bin_default
  let _ = add_spec
      "--jkind_bin"
      (Arg.Set_string jkind_bin)
      (fun fmt ->
         Format.fprintf fmt
           "@[<v>Executable of JKind for frontend certificates.@ \
            Default: \"%s\"@]"
           jkind_bin_default
      )
  let jkind_bin () = ! jkind_bin


  let only_user_candidates_default = false
  let only_user_candidates = ref only_user_candidates_default
  let _ = add_spec
    "--only_user_candidates"
    (bool_arg only_user_candidates)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Only use user provided candidates for invariants.@ \
         Default: %a@]"
        fmt_bool only_user_candidates_default
    )
  let only_user_candidates () = !only_user_candidates

end

(* Inductive Validity Cores flags. *)
module IVC = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "ivc"
  (* Short description of the module. *)
  let desc = "Inductive Validity Cores generation flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Kind 2 generates a minimal inductive validity core,@ \
      that is a minimal subset of the model elements sufficient to prove the properties.\
    @]"

  (* All the flag specification of this module. *)
  let all_specs = ref []
  (* let add_specs specs = all_specs := List.rev_append specs !all_specs *)
  let add_spec flag parse desc = all_specs := (flag, parse, desc) :: !all_specs

  (* Returns all the flag specification of this module. *)
  let all_specs () = !all_specs

  let compute_ivc_default = false
  let compute_ivc = ref compute_ivc_default
  let _ = add_spec
    "--ivc"
    (bool_arg compute_ivc)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Enable inductive validity core generation@ \
          Default: %a\
        "
        fmt_bool compute_ivc_default
    )
  let compute_ivc () = !compute_ivc

  type ivc_element =
    [ `NODE_CALL | `CONTRACT_ITEM | `EQUATION | `ASSERTION | `ANNOTATIONS ]
  let ivc_element_of_string = function
    | "node_calls" -> `NODE_CALL
    | "contracts" -> `CONTRACT_ITEM
    | "equations" -> `EQUATION
    | "assertions" -> `ASSERTION
    | "annotations" -> `ANNOTATIONS
    | unexpected -> Arg.Bad (
      Format.sprintf "Unexpected value \"%s\" for flag --ivc_category" unexpected
    ) |> raise
  let ivc_category_default_init = []
  let ivc_category_default_after =
    [`NODE_CALL ; `CONTRACT_ITEM ; `EQUATION ; `ASSERTION ]
  let ivc_category = ref ivc_category_default_init
  let finalize_ivc_elements () =
    (* If [enabled] is unchanged, set it do default after init. *)
    if !ivc_category = ivc_category_default_init then (
      ivc_category := ivc_category_default_after
    )
  let _ = add_spec
    "--ivc_category"
    (Arg.String
      (fun str ->
        let elt = ivc_element_of_string str in
        if List.mem elt !ivc_category |> not
        then ivc_category := elt :: !ivc_category
      )
    )
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> can be 'node_calls', 'contracts', 'equations', 'assertions' or 'annotations'@ \
          Minimize only a specific category of elements, repeat option to minimize multiple categories@ \
          Default: minimize all categories of elements\
        "
    )
  let ivc_category () = !ivc_category


  let ivc_all_default = false
  let ivc_all = ref ivc_all_default
  let _ = add_spec
    "--ivc_all"
    (bool_arg ivc_all)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Compute all the Minimal Inductive Validity Cores.@ \
          Default: %a\
        "
        fmt_bool ivc_all_default
    )
  let ivc_all () = !ivc_all


  let ivc_approximate_default = true
  let ivc_approximate = ref ivc_approximate_default
  let _ = add_spec
    "--ivc_approximate"
    (bool_arg ivc_approximate)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Compute an approximation (superset) of a MIVC.@ \
          Ignored if --ivc_all or --ivc_must_set is true.@ \
          Default: %a\
        "
        fmt_bool ivc_approximate_default
    )
  let ivc_approximate () = !ivc_approximate


  let ivc_smallest_first_default = false
  let ivc_smallest_first = ref ivc_smallest_first_default
  let _ = add_spec
    "--ivc_smallest_first"
    (bool_arg ivc_smallest_first)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Compute a smallest IVC first.@ \
          If --ivc_all is false, the computed IVC will be a smallest one.@ \
          Default: %a\
        "
        fmt_bool ivc_smallest_first_default
    )
  let ivc_smallest_first () = !ivc_smallest_first


  let ivc_only_main_node_default = false
  let ivc_only_main_node = ref ivc_only_main_node_default
  let _ = add_spec
    "--ivc_only_main_node"
    (bool_arg ivc_only_main_node)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Only elements of the main node are considered in the computation@ \
          Default: %a\
        "
        fmt_bool ivc_only_main_node_default
    )
  let ivc_only_main_node () = !ivc_only_main_node


  (*let ivc_per_property_default = true
  let ivc_per_property = ref ivc_per_property_default
  let _ = add_spec
    "--ivc_per_property"
    (bool_arg ivc_per_property)
    (fun fmt ->
      Format.fprintf fmt
        "\
          If true, IVCs will be computed for each property separately@ \
          Default: %a\
        "
        fmt_bool ivc_per_property_default
    )
  let ivc_per_property () = !ivc_per_property*)
  let ivc_per_property () = false


  let ivc_must_set_default = false
  let ivc_must_set = ref ivc_must_set_default
  let _ = add_spec
    "--ivc_must_set"
    (bool_arg ivc_must_set)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Compute the MUST set in addition to the IVCs@ \
          Default: %a\
        "
        fmt_bool ivc_must_set_default
    )
  let ivc_must_set () = !ivc_must_set


  let print_ivc_default = true
  let print_ivc = ref print_ivc_default
  let _ = add_spec
    "--print_ivc"
    (bool_arg print_ivc)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Print the inductive validity core computed@ \
          Default: %a\
        "
        fmt_bool print_ivc_default
    )
  let print_ivc () = !print_ivc


  let print_ivc_compl_default = false
  let print_ivc_compl = ref print_ivc_compl_default
  let _ = add_spec
    "--print_ivc_complement"
    (bool_arg print_ivc_compl)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Print the complement of the inductive validity core computed@ \
          (= the elements that were not necessary to prove the properties)@ \
          Default: %a\
        "
        fmt_bool print_ivc_compl_default
    )
  let print_ivc_compl () = !print_ivc_compl


  type minimize_mode = [ `DO_NOT_MINIMIZE | `VALID_LUCENT | `CONCISE ]

  let mm_of_string = function
    | "no" -> `DO_NOT_MINIMIZE
    (* "valid_lustre" is the former name of the value *)
    | "valid_lucent" | "valid_lustre" -> `VALID_LUCENT
    | "concise" -> `CONCISE
    | _ -> raise (Arg.Bad "Bad value for --minimize_program")

  let minimize_program_default = `DO_NOT_MINIMIZE
  let minimize_program = ref minimize_program_default
  let _ = add_spec
    "--minimize_program"
    (Arg.String (fun str -> minimize_program := mm_of_string str))
    (fun fmt ->
      Format.fprintf fmt
        "\
          Minimize the source Lucent program according to the inductive validity core(s) computed@ \
          \"no\" to disable this feature (default)@ \
          \"valid_lucent\" to replace useless expressions by a valid node call@ \
          (\"valid_lustre\" is accepted as a synonym)@ \
          \"concise\" to replace useless expressions by a '_'\
        "
    )
  let minimize_program () = !minimize_program

  let minimized_program_dir_default = ""
  let minimized_program_dir = ref minimized_program_dir_default
  let _ = add_spec
      "--ivc_output_dir"
      (Arg.Set_string minimized_program_dir)
      (fun fmt ->
         Format.fprintf fmt
           "Output directory for the minimized programs@ \
            Default: <INPUT_FILENAME>"
      )
  let minimized_program_dir () = !minimized_program_dir


  let ivc_precomputed_mcs_default = 0
  let ivc_precomputed_mcs = ref ivc_precomputed_mcs_default
  let _ = add_spec
    "--ivc_precomputed_mcs"
    (Arg.Set_int ivc_precomputed_mcs)
    (fun fmt ->
      Format.fprintf fmt
        "\
          When computing all MIVCs,@ \
          set a cardinality upper bound for the precomputed MCSs@ \
          (helps prune space of candidates).@ \
          Default: %n\
        "
        ivc_precomputed_mcs_default
    )
  let ivc_precomputed_mcs () = !ivc_precomputed_mcs


  let ivc_uc_timeout_default = 0
  let ivc_uc_timeout = ref ivc_uc_timeout_default
  let _ = add_spec
    "--ivc_uc_timeout"
    (Arg.Set_int ivc_uc_timeout)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Set a timeout for each unsat core check sent to the solver.@ \
          Set to 0 to disable timeout.@ \
          Default: %n\
        "
        ivc_uc_timeout_default
    )
  let ivc_uc_timeout () = !ivc_uc_timeout


  let ivc_disable_must_opt_default = false
  let ivc_disable_must_opt = ref ivc_disable_must_opt_default
  let _ = add_spec
    "--ivc_disable_must_opt"
    (bool_arg ivc_disable_must_opt)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Disable the must-set optimization.@ \
          Ignored if --ivc_must_set is true.@ \
          Default: %a\
        "
        fmt_bool ivc_disable_must_opt_default
    )
  let ivc_disable_must_opt () = !ivc_disable_must_opt
  (*let ivc_disable_must_opt () = false*)

end

(* Minimal Cut Sets flags. *)
module MCS = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "mcs"
  (* Short description of the module. *)
  let desc = "Minimal Cut Sets generation flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Kind 2 generates a minimal cut set,@ \
      that is a minimal subset of the model elements@ \
      whose no satisfaction leads to the violation of a property.\
    @]"

  (* All the flag specification of this module. *)
  let all_specs = ref []
  (* let add_specs specs = all_specs := List.rev_append specs !all_specs *)
  let add_spec flag parse desc = all_specs := (flag, parse, desc) :: !all_specs

  (* Returns all the flag specification of this module. *)
  let all_specs () = !all_specs

  (*let compute_mcs_default = false
  let compute_mcs = ref compute_mcs_default
  let _ = add_spec
    "--mcs"
    (bool_arg compute_mcs)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Compute a minimal cut set@ \
          Default: %a\
        "
        fmt_bool compute_mcs_default
    )
  let compute_mcs () = !compute_mcs*)
  let compute_mcs () = false

  type mcs_element =
    [ `NODE_CALL | `CONTRACT_ITEM | `EQUATION | `ASSERTION | `ANNOTATIONS ]
  let mcs_element_of_string = function
    | "node_calls" -> `NODE_CALL
    | "contracts" -> `CONTRACT_ITEM
    | "equations" -> `EQUATION
    | "assertions" -> `ASSERTION
    | "annotations" -> `ANNOTATIONS
    | unexpected -> Arg.Bad (
      Format.sprintf "Unexpected value \"%s\" for flag --mcs_category" unexpected
    ) |> raise
  let mcs_category_default_init = []
  let mcs_category_default_after = [`ANNOTATIONS]
  let mcs_category = ref mcs_category_default_init
  let finalize_mcs_elements () =
    (* If [enabled] is unchanged, set it do default after init. *)
    if !mcs_category = mcs_category_default_init then (
      mcs_category := mcs_category_default_after
    )
  let _ = add_spec
    "--mcs_category"
    (Arg.String
      (fun str ->
        let elt = mcs_element_of_string str in
        if List.mem elt !mcs_category |> not
        then mcs_category := elt :: !mcs_category
      )
    )
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> can be 'node_calls', 'contracts', 'equations', 'assertions' or 'annotations'@ \
          Consider only a specific category of elements, repeat option to consider multiple categories@ \
          Default: annotations\
        "
    )
  let mcs_category () = !mcs_category


  let mcs_only_main_node_default = false
  let mcs_only_main_node = ref mcs_only_main_node_default
  let _ = add_spec
    "--mcs_only_main_node"
    (bool_arg mcs_only_main_node)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Only elements of the main node are considered in the computation@ \
          Default: %a\
        "
        fmt_bool mcs_only_main_node_default
    )
  let mcs_only_main_node () = !mcs_only_main_node


  let mcs_all_default = false
  let mcs_all = ref mcs_all_default
  let _ = add_spec
    "--mcs_all"
    (bool_arg mcs_all)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Specify whether all the Minimal Cut Sets must be computed or just one@ \
          Default: %a\
        "
        fmt_bool mcs_all_default
    )
  let mcs_all () = !mcs_all

  let mcs_approximate_default = true
  let mcs_approximate = ref mcs_approximate_default
  let _ = add_spec
    "--mcs_approximate"
    (bool_arg mcs_approximate)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Compute an approximation of a MCS.@ \
          Ignored if --mcs_all is true.@ \
          Default: %a\
        "
        fmt_bool mcs_approximate_default
    )
  let mcs_approximate () = !mcs_approximate

  let mcs_max_cardinality_default = -1
  let mcs_max_cardinality = ref mcs_max_cardinality_default
  let _ = add_spec
    "--mcs_max_cardinality"
    (Arg.Set_int mcs_max_cardinality)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Only search for MCSs of cardinality lower or equal to this parameter.@ \
          If -1, all MCSs will be considered.@ \
          Default: %i\
        "
        mcs_max_cardinality_default
    )
  let mcs_max_cardinality () = !mcs_max_cardinality


  let print_mcs_default = true
  let print_mcs = ref print_mcs_default
  let _ = add_spec
    "--print_mcs"
    (bool_arg print_mcs)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Print the minimal cut set computed@ \
          Default: %a\
        "
        fmt_bool print_mcs_default
    )
  let print_mcs () = !print_mcs


  let print_mcs_compl_default = false
  let print_mcs_compl = ref print_mcs_compl_default
  let _ = add_spec
    "--print_mcs_complement"
    (bool_arg print_mcs_compl)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Print the complement of the minimal cut set computed@ \
          (this is equivalent to computing a Maximal Unsafe Abstraction)@ \
          Default: %a\
        "
        fmt_bool print_mcs_compl_default
    )
  let print_mcs_compl () = !print_mcs_compl


  let print_mcs_legacy_default = false
  let print_mcs_legacy = ref print_mcs_legacy_default
  let _ = add_spec
    "--print_mcs_legacy"
    (bool_arg print_mcs_legacy)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Print the minimal cut set using the legacy format@ \
          Default: %a\
        "
        fmt_bool print_mcs_legacy_default
    )
  let print_mcs_legacy () = !print_mcs_legacy


  let print_mcs_cex_default = false
  let print_mcs_cex = ref print_mcs_cex_default
  let _ = add_spec
    "--print_mcs_cex"
    (bool_arg print_mcs_cex)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Print a counterexample for each MCS found.@ \
          Ignored if --print_mcs_legacy is true@ \
          Default: %a\
        "
        fmt_bool print_mcs_cex_default
    )
  let print_mcs_cex () = !print_mcs_cex


  let mcs_per_property_default = true
  let mcs_per_property = ref mcs_per_property_default
  let _ = add_spec
    "--mcs_per_property"
    (bool_arg mcs_per_property)
    (fun fmt ->
      Format.fprintf fmt
        "\
          If true, MCSs will be computed for each property separately@ \
          Default: %a\
        "
        fmt_bool mcs_per_property_default
    )
  let mcs_per_property () = !mcs_per_property

end

(* Arrays flags. *)
module Arrays = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "arrays"
  (* Short description of the module. *)
  let desc = "arrays flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Lucent extends Lustre with a syntax for recursive whole arrays@ \
      definitions. The syntax and semantics are described in@ \
      Kind 2 documentation.\
    @]"

  (* All the flag specification of this module. *)
  let all_specs = ref []
  (* let add_specs specs = all_specs := !all_specs @ specs *)
  let add_spec flag parse desc = all_specs := (flag, parse, desc) :: !all_specs

  (* Returns all the flag specification of this module. *)
  let all_specs () = !all_specs

  let smt_default = false
  let smt = ref smt_default
  let _ = add_spec
    "--smt_arrays"
    (bool_arg smt)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Use the builtin theory of arrays in solvers.@ Default: %a@]"
        fmt_bool smt_default
    )
    let set_smt f = smt := f
    let smt () = !smt

  (* Whether the values of arrays in models are read whole, as terms, with
     the theory of arrays: set by kmoxi, whose output prints them so; the
     output of Kind 2 prints arrays element by element. Not an option. *)
  let read_whole = ref false
  let set_read_whole b = read_whole := b
  let read_whole () = !read_whole

  let inline_default = true
  let inline = ref inline_default
  let _ = add_spec
    "--inline_arrays"
    (bool_arg inline)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Inline arrays whose bound is statically known.@ Default: %a@]"
        fmt_bool inline_default
    )
  let inline () = !inline

  let recdef_default = false
  let recdef = ref recdef_default

  let recdef_action b =
    recdef := b;
    match Smt.solver () with
    | `cvc5_SMTLIB -> ()
    | _ when not b -> ()
    | _ ->
      raise (Arg.Bad
               "Recursive encoding of arrays can only be used with cvc5. \
                Use the flag --smt_solver cvc5")

  let _ = add_spec
    "--arrays_rec"
    (Arg.Bool recdef_action)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Define recurvsive functions for arrays (only if previously@ \
         selected cvc5 as the SMT solver).@ Default: %a@]"
        fmt_bool recdef_default
    )
  let recdef () = !recdef

  
  let var_size_default = false
  let var_size = ref var_size_default
  let _ = add_spec
    "--var_array_size"
    (bool_arg var_size)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Allow variable arrays size (Dangerous).@ Default: %a@]"
        fmt_bool var_size_default
    )
  let var_size () = !var_size

end


(* Quantifier handling flags. *)
module Quant = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "quant"
  (* Short description of the module. *)
  let desc = "quantifier instantiation flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Quantifiers coming from a Lucent model may range over types with a@ \
      finite domain: the Booleans, enumerated types, and the tags and@ \
      payloads of the algebraic datatypes built from them. Such quantifiers@ \
      can be eliminated up front by expanding them into a finite conjunction@ \
      (forall) or disjunction (exists) over every value of the domain.\
    @]"

  (* All the flag specification of this module. *)
  let all_specs = ref []
  let add_spec flag parse desc = all_specs := (flag, parse, desc) :: !all_specs

  (* Returns all the flag specification of this module. *)
  let all_specs () = !all_specs

  let inst_finite_default = true
  let inst_finite = ref inst_finite_default
  let _ = add_spec
    "--instantiate_finite_quant"
    (bool_arg inst_finite)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Eliminate quantifiers over finite domains (the Booleans and@ \
         enumerated types) by expanding them into a conjunction/disjunction@ \
         over all the values of the domain.@ Default: %a@]"
        fmt_bool inst_finite_default
    )
  let set_inst_finite b = inst_finite := b
  let inst_finite () = !inst_finite

  let inst_finite_budget_default = 100000
  let inst_finite_budget = ref inst_finite_budget_default
  let _ = add_spec
    "--instantiate_finite_quant_budget"
    (Arg.Set_int inst_finite_budget)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>Maximal size, in term nodes, of the term@ \
         --instantiate_finite_quant may produce for a single quantifier.@ \
         A quantifier whose expansion would be larger than this is left@ \
         untouched.@ Default: %d@]"
        inst_finite_budget_default
    )
  let inst_finite_budget () = !inst_finite_budget

end


(* Testgen flags. *)
module Testgen = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "test"
  (* Short description of the module. *)
  let desc = "test generation flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Test generation uses the contract (see module \"contract\") attached@ \
      to a node to explore the behavior of a node. For each behavior, a@ \
      trace of inputs triggering it is generated and logged as a testcase in@ \
      CSV.\
    @]"

  let active_default = false
  let active = ref active_default
  let _ = add_spec
    "--testgen"
    (bool_arg active)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Activates test generation for systems proved correct@ \
          Default: %a\
        @]"
        fmt_bool active_default
    )
  let active () = !active

  let graph_only_default = false
  let graph_only = ref graph_only_default
  let _ = add_spec
    "--testgen_graph_only"
    (bool_arg graph_only)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Only draw the graph of reachable modes, do not log testcases.@ \
          Default: %a\
        @]"
        fmt_bool graph_only_default
    )
  let graph_only () = !graph_only

  let len_default = 5
  let len = ref len_default
  let _ = add_spec
    "--testgen_len"
    (Arg.Set_int len)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Maximimum length for test generation@ \
          Default: %d\
        @]"
        len_default
    )
  let len () = !len

end


(* Invgen flags. *)
module Invgen = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "invgen"
  (* Short description of the module. *)
  let desc = "invariant generation flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Invariant generation attempts to discover invariants of the form@ \
      `<expr> => <expr>` using expressions mined from the initial and@ \
      transition predicates of the system. The candidates invariants@ \
      considered are selected by an incremental exploration of the reachable@ \
      states.\
    @]"

  let prune_trivial_default = true
  let prune_trivial = ref prune_trivial_default
  let _ = add_spec
    "--invgen_prune_trivial"
    (bool_arg prune_trivial)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Invariant generation will only communicate one-state invariants not implied by@ \
          previous one-state invariants, and two-state invariants not implied by@ \
          previous two-state invariants or the transition relation@ \
          Default: %a\
        @]"
        fmt_bool prune_trivial_default
    )
  let prune_trivial () = !prune_trivial

  let max_depth_default = None
  let max_depth = ref max_depth_default
  let _ = add_spec
    "--invgen_max_depth"
    (Arg.Int (fun n -> max_depth := Some n))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Maximal depth for graph-based invariant generation techniques.@ \
          Default: none\
        @]"
    )
  let set_max_depth n = max_depth := n
  let max_depth () = !max_depth

  let max_succ_default = 1
  let max_succ = ref max_succ_default
  let _ = add_spec
    "--invgen_max_succ"
    (Arg.Int (fun b -> max_succ := b))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Maximal number of successive iterations for subsystems@ \
          Default: %d\
        @]"
        max_succ_default
    )
  let max_succ () = !max_succ

  let lift_candidates_default = false
  let lift_candidates = ref lift_candidates_default
  let _ = add_spec
    "--invgen_lift_candidates"
    (bool_arg lift_candidates)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Invariant generation will instantiate candidates from sub-nodes@ \
          Default: %a\
        @]"
        fmt_bool lift_candidates_default
    )
  let lift_candidates () = !lift_candidates

  let top_only_default = false
  let top_only = ref top_only_default
  let _ = add_spec
    "--invgen_top_only"
    (bool_arg top_only)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Only generate invariants for the top level@ \
          Default: %a\
        @]"
        fmt_bool top_only_default
    )
  let top_only () = !top_only

  let all_out_default = false
  let all_out = ref all_out_default
  let _ = add_spec
    "--invgen_all_out"
    (bool_arg all_out)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Forces invariant generation to consider a huge number of candidates@ \
          Slower, but more likely to succeed.@ \
          Default: %a\
        @]"
        fmt_bool all_out_default
    )
  let all_out () = !all_out

  let mine_trans_default = true
  let mine_trans = ref mine_trans_default
  let _ = add_spec
    "--invgen_mine_trans"
    (bool_arg mine_trans)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Invariant generation will extract candidate terms from the@ \
          transition predicate@ \
          Default: %a\
        @]"
        fmt_bool mine_trans_default
    )
  let mine_trans () = !mine_trans

  let two_state_default = true
  let two_state = ref two_state_default
  let _ = add_spec
    "--invgen_two_state"
    (bool_arg two_state)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Run invariant generion in two state mode\
          Default: %b\
        @]" two_state_default
    )
  let two_state () = !two_state

  let bool_eq_only_default = false
  let bool_eq_only = ref bool_eq_only_default
  let _ = add_spec
    "--invgen_bool_eq_only"
    (bool_arg bool_eq_only)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Forces bool invgen to look for equalities only\
          Default: %b\
        @]" bool_eq_only_default
    )
  let bool_eq_only () = !bool_eq_only

  let arith_eq_only_default = false
  let arith_eq_only = ref arith_eq_only_default
  let _ = add_spec
    "--invgen_arith_eq_only"
    (bool_arg arith_eq_only)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Forces arith invgen to look for equalities only\
          Default: %b\
        @]" arith_eq_only_default
    )
  let arith_eq_only () = !arith_eq_only

  (* Renicing invariant generation is gone with the process it reniced.
     See the note on [renice] in kind2Flow.ml before bringing it back. *)
  (*
  let renice_default = 0
  let renice = ref renice_default
  let _ = add_spec
    "--invgen_renice"
    (Arg.Set_int renice)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Renice invariant generation process. Give a positive argument to@ \
          lower priority\
        @]"
    )
  let renice () = !renice
  *)
end


(* C2I flags. *)
module C2I = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "c2i"
  (* Short description of the module. *)
  let desc = "C2I flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      C2I is an invariant generation technique based on machine-learning.@ \
      The Kind 2 implementation is still experimental and is inactive by@ \
      default.\
    @]"

  let dnf_size_default = 3
  let dnf_size = ref dnf_size_default
  let _ = add_spec
    "--c2i_dnf"
    (Arg.Set_int dnf_size)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Number of disjuncts in the DNF constructed by C2I@ \
          Default %d\
        @]"
        dnf_size_default
    )
  let dnf_size () = !dnf_size

  let int_cube_size_default = 3
  let int_cube_size = ref int_cube_size_default
  let _ = add_spec
    "--c2i_int_cubes"
    (Arg.Set_int int_cube_size)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Number of int cubes in the DNF constructed by C2I@ \
          Default %d\
        @]"
        int_cube_size_default
    )
  let int_cube_size () = !int_cube_size

  let real_cube_size_default = 3
  let real_cube_size = ref real_cube_size_default
  let _ = add_spec
    "--c2i_real_cubes"
    (Arg.Set_int real_cube_size)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Number of real cubes in the DNF constructed by C2I@ \
          Default %d\
        @]"
        real_cube_size_default
    )
  let real_cube_size () = !real_cube_size

  let modes_default = true
  let modes = ref modes_default
  let _ = add_spec
    "--c2i_modes"
    (bool_arg modes)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Activates mode subcandidates. Subsumes \"c2i_dnf_size\"@ \
          Default %a\
        @]"
        fmt_bool modes_default
    )
  let modes () = !modes
end


(* Interpreter flags. *)
module Interpreter = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "interpreter"
  (* Short description of the module. *)
  let desc = "interpreter flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      The interpreter is a special mode where Kind 2 reads inputs from a@ \
      file and prints the outputs of the system at each step.\
    @]"

  let input_file_default = ""
  let input_file = ref input_file_default
  let _ = add_spec
    "--interpreter_input_file"
    (Arg.Set_string input_file)
    (fun fmt ->
      Format.fprintf fmt "@[<v>Read input from file@]"
    )
  let input_file () = !input_file

  let steps_default = 0
  let steps = ref steps_default
  let _ = add_spec
    "--interpreter_steps"
    (Arg.Set_int steps)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Run number of steps, override the number of steps given in the@ \
          input file@ \
          Default: %d\
        @]"
        steps_default
    )
  let steps () = !steps

end



module ContractMonitor = struct

  include Make_Spec (struct end)

  (* Identifier of the module. *)
  let id = "contract_monitor"
  (* Short description of the module. *)
  let desc = "contract monitor flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      The contract monitor is a special mode where Kind 2 reads a @ \ 
model trace (inputs and outputs) from a file and prints the @\ 
truth values of the modes and guarantees of the system at each step.\
    @]"

  let input_file_default = ""
  let input_file = ref input_file_default
  let _ = add_spec
    "--monitor_trace_file"
    (Arg.Set_string input_file)
    (fun fmt ->
      Format.fprintf fmt "@[<v>Read trace from file@]"
    )
  let input_file () = !input_file

  let steps_default = 0
  let steps = ref steps_default
  let _ = add_spec
    "--monitor_steps"
    (Arg.Set_int steps)
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Run number of steps, override the number of steps given in the@ \
          input file@ \
          Default: %d\
        @]"
        steps_default
    ) 
  let steps () = !steps 

end



module Lsp = struct

  include Make_Spec (struct end)
  
  (* Identifier of the module. *)
  let id = "lsp"
  (* Short description of the module. *)
  let desc = "Language Server Protocol (LSP) flags"
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      Flags in this module allow LSP servers to request information,@ \
      and control the internal behaviour of the tool.\
    @]"

  (* LSP mode. *)
  let lsp_default = false

  let lsp = ref lsp_default

  let _ =
    add_spec "--lsp" (bool_arg lsp) (fun fmt ->
        Format.fprintf fmt
          "Provide AST info for language-servers. Only in JSON output.@ Default: %a"
          fmt_bool lsp_default)

  let lsp () = !lsp


  (* Fake filepath. *)
  let fake_filepath_default = ""
  let fake_filepath = ref fake_filepath_default
  let _ = add_spec
    "--fake_filepath"
    (Arg.String (fun str -> fake_filepath := str))
    (fun fmt ->
      Format.fprintf fmt
        "@[<v>\
          Fake filepath for error messages.
        @]"
    )
  let fake_filepath () = !fake_filepath

end

(* ********************************************************************** *)
(* Maps identifiers to modules flag specifications and description        *)
(* ********************************************************************** *)

let usage_msg_header = Filename.basename Sys.executable_name |> Format.sprintf "\
  Usage: \x1b[1m%s [options] [input_file]\x1b[0m\
"

let all_modules_id = "all"

let module_map = [
  (Smt.id,
    (module Smt: FlagModule)
  ) ;
  (BmcKind.id,
    (module BmcKind: FlagModule)
  ) ;
  (IC3QE.id,
    (module IC3QE: FlagModule)
  ) ;
  (IC3IA.id,
    (module IC3IA: FlagModule)
  ) ;
  (Invgen.id,
    (module Invgen: FlagModule)
  ) ;
  (C2I.id,
    (module C2I: FlagModule)
  ) ;
  (Testgen.id,
    (module Testgen: FlagModule)
  ) ;
  (Interpreter.id,
    (module Interpreter: FlagModule)
  ) ;
  (ContractMonitor.id,
    (module ContractMonitor: FlagModule)
  ) ;
  (QE.id,
    (module QE: FlagModule)
  ) ;
  (Contracts.id,
    (module Contracts: FlagModule)
  ) ;
  (IVC.id,
    (module IVC: FlagModule)
  ) ;
  (MCS.id,
    (module MCS: FlagModule)
  ) ;
  (Arrays.id,
    (module Arrays: FlagModule)
  ) ;
  (Quant.id,
    (module Quant: FlagModule)
  ) ;
  (Certif.id,
    (module Certif: FlagModule)
  ) ;
  (Lsp.id,
    (module Lsp: FlagModule)
  ) ;
]

(* Formats an element of [module_map]. *)
let fmt_module_info fmt (id, m0d) =
  let module Flags = (val m0d: FlagModule) in
  Format.fprintf fmt
    "\
      |===| Module \x1b[1m%s\x1b[0m:@.@.\
      @[<v>%t@]\
      @.@.  @[<v>%a@]@.\
    "
    id
    Flags.fmt_explain
    (pp_print_list fmt_flag "@ ")
    (Flags.all_specs () |> List.rev)

(* What an executable shows and accepts on its command line: how its usage
   message describes the input, whether the global flags marked kind2-only
   are registered with the others, and the modules of [module_map] whose
   flags are. *)
type profile = {
  input_desc : string ;
  kind2_only_flags : bool ;
  modules : string list ;
  (* Whether the SMT solvers are checked and detected once the input is
     read, by [check_solvers], rather than by [parse_argv]: the executable
     can then set solver preferences from the input *)
  solvers_after_input : bool ;
  (* What --version prints, and the log starts with *)
  banner : string ;
  (* Whether an error on the command line is raised as [UsageError], for
     the executable to report, rather than printed with the usage *)
  raise_usage_errors : bool ;
}

let kind2_profile = {
  kind2_only_flags = true ;
  input_desc =
    "the Lucent program in <input_file> or from standard input (in Lucent) \
     if no file is given" ;
  modules = List.map fst module_map ;
  solvers_after_input = false ;
  banner = Format.asprintf "%t" pp_print_version ;
  raise_usage_errors = false ;
}

(* kmoxi runs the engines on a MoXI model: the engine (C2I included, which
   reads only the transition system), solver and theory flags apply; the
   Lustre front end, contracts, certificates, IVCs, MCSs, test generation,
   the interpreter and the language server do not *)
let kmoxi_profile = {
  input_desc =
    "the MoXI model in <input_file> or from standard input if no file is \
     given" ;
  kind2_only_flags = false ;
  modules = [
    Smt.id ; BmcKind.id ; IC3QE.id ; IC3IA.id ; Invgen.id ; C2I.id ; QE.id ;
    Arrays.id ; Quant.id
  ] ;
  solvers_after_input = true ;
  (* kmoxi has a version of its own, with the Kind 2 build it is part of *)
  banner =
    Format.sprintf "kMoXI %s (Kind 2 %s)" Version.kmoxi_version
      Version.version ;
  raise_usage_errors = true ;
}

(* The modules of a profile, with their flags *)
let modules_of profile =
  List.filter (fun (id, _) -> List.mem id profile.modules) module_map

(* Prints module info for a list of identifiers. If ["all"] is in the list,
prints info for all modules of the profile.
If the input list is not empty and all identifiers are defined, exits with
status [0]. If some operators are undefined, exits with [2]. Does nothing if
the list is empty. *)
let print_module_info profile = function
| [] -> ()
| (hd :: tl) as ids -> (
  let module_map = modules_of profile in
  Format.printf "%s@.@." usage_msg_header ;
  if List.mem all_modules_id ids then (
    Format.printf
      "%a"
      (pp_print_list fmt_module_info "@.@.")
      module_map
  ) else (
    (
      try (
        let m0d = module_map |> List.assoc hd in
        Format.printf "%a" fmt_module_info (hd, m0d)
      ) with Not_found -> (
        Format.printf
          "Unknown module \"%s\", legal values are@.  all, %a@."
          hd
          (pp_print_list
            (fun fmt (key,_) -> Format.fprintf fmt "%s" key)
            ", "
          ) module_map ;
        raise Error
      )
    ) ;
    tl |> List.iter ( fun id ->
      try (
        let m0d = module_map |> List.assoc id in
        Format.printf "@.%a" fmt_module_info (id, m0d)
      ) with Not_found -> (
        Format.printf
          "Unknown module \"%s\", legal values are@.  all, %a@."
          id
          (pp_print_list
            (fun fmt (key,_) -> Format.fprintf fmt "%s" key)
            ", "
          ) module_map ;
        raise Error
      )
    )
  ) ;
  exit ExitCodes.success
)




(* ********************************************************************** *)
(* Global flags                                                           *)
(* ********************************************************************** *)



(* Global flags. *)
module Global = struct

  include Make_Spec (struct end)

  (* The profile of the running executable, set by [parse_argv] *)
  let profile = ref kind2_profile

  (* Returns the flags the running executable registers: the global flags
     it shows, and those of the modules of its profile. *)
  let registered_specs () = List.fold_left (
    fun l (_, m0d) ->
      let module Flags = (val m0d: FlagModule) in
      l @ (Flags.all_specs ())
  ) (specs_shown ~with_kind2_only:!profile.kind2_only_flags) (modules_of !profile)

  let usage_msg () = Format.sprintf "\
    %s@.\
    Prove properties over %s.@.\
    Global options follow, \
    use \"--help_of\" for module-specific information.\
  " usage_msg_header !profile.input_desc


  (* Prints help. *)
  let print_help () =
    Format.printf "%s@.  " (usage_msg ()) ;
    specs_shown ~with_kind2_only:!profile.kind2_only_flags |> List.rev |> print_flags ;
    Format.printf "@."


  (* All files in the cone of influence of the input file. *)
  let all_input_files = ref []
  let all_input_ids = ref FileId.FileIdSet.empty
  let clear_input_files () = (all_input_files := []; all_input_ids := FileId.FileIdSet.empty)
  let add_input_file file = (
    let id = FileId.get_id file in
    if not (FileId.FileIdSet.mem id !all_input_ids) then (
      all_input_files := file :: ! all_input_files ;
      all_input_ids := FileId.FileIdSet.add (FileId.get_id file) !all_input_ids; true
    ) else false
  )
  let get_all_input_files () = ! all_input_files

  (* Input flag. *)
  let input_file_default = ""
  let input_file = ref input_file_default
  let set_input_file f = (input_file := f; add_input_file f |> ignore)
  let input_file () = !input_file


  (* Print help. *)
  (*let help_requested_default = false
  let help_requested = ref help_requested_default*)
  let _ = add_specs [
    (
      "-h",
      (Arg.Unit
        (fun () -> print_help () ; exit ExitCodes.success)
      ),
      (fun fmt -> Format.fprintf fmt "Prints this message")
    ) ;
    (
      "--help",
      (Arg.Unit
        (fun () -> print_help () ; exit ExitCodes.success)
      ),
      (fun fmt -> Format.fprintf fmt "Prints this message too")
    ) ;
  ]



  (* Explain modules. *)
  let help_of_default = []
  let help_of = ref help_of_default
  let help_of_desc fmt =
    Format.fprintf fmt
      "\
        Explains and shows the flags for a Kind 2 module@ \
        <string> should be a legal module identifier among@   @[<v>\
          %a@ \
          %-15s explanation and flags for all Kind 2 modules\
        @]\
      "
      (pp_print_list
        ( fun fmt (key, m0d) ->
          let module Flags = (val m0d: FlagModule) in
          Format.fprintf fmt
            "%-15s %s" (Format.sprintf "%s" key) Flags.desc
        ) "@ "
      ) (modules_of !profile)
      all_modules_id
  let _ = add_spec
    "--help_of"
    (Arg.String 
      (fun str ->
        if str = all_modules_id || List.mem_assoc str (modules_of !profile)
        then (
          if List.mem str !help_of |> not then help_of := str :: !help_of
        ) else BadArg (
          Format.sprintf "unknown module identifier \"%s\"" str,
          (
            "--help_of",
            Arg.String (fun _ -> ()),
            help_of_desc
          )
        ) |> raise
      )
    )
    help_of_desc
  let help_of () = !help_of


  (* Main lustre node. *)
  (*let lus_main_of_string s = Some s
  let string_of_lus_main = function
    | None -> "(none)"
    | Some s -> s*)
  let lus_main_default = None

  let lus_main = ref lus_main_default
  let _ = add_spec ~kind2_only:true
    "--lus_main"
    (Arg.String (fun str -> lus_main := Some str))
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> is a node identifier from the Lucent input file@ \
          Designate a node as the top node for the analysis or the interpretation@ \
          Default: all nodes with \"--%%MAIN\" annotations in source if any, otherwise@ \
          all nodes that are not depended on by another node\
        "
    )
  let lus_main () = !lus_main
 

  let lus_main_const_default = None

  let lus_main_const = ref lus_main_const_default
  let _ = add_spec ~kind2_only:true
    "--lus_main_const"
    (Arg.String (fun str -> lus_main_const := Some str))
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> is a constant identifier from the Lucent input file@ \
          Designate a constant declaration for which the corresponding generated function@ \
          is the top function for the analysis@ \
          Default: all constant declarations \
        "
    )
  let lus_main_const () = !lus_main_const


  let lus_main_type_default = None

  let lus_main_type = ref lus_main_type_default
  let _ = add_spec ~kind2_only:true
    "--lus_main_type"
    (Arg.String (fun str -> lus_main_type := Some str))
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> is a type alias identifier from the Lucent input file@ \
          Designate a type declaration for which the corresponding generated node@ \
          is the top node for realizability analysis@ \
          Default: all type aliases \
        "
    )
  let lus_main_type () = !lus_main_type


  (* Input format. *)
  type input_format = [
    `Lustre | `Horn | `Native
  ]
  let input_format_of_string = function
    | "extension" -> `Extension
    (* "lustre" is the former name of the format *)
    | "lucent" | "lustre" -> `Lustre
    | "horn" -> `Horn
    | "native" -> `Native
    | _ -> raise (Arg.Bad "Bad value for --input_format")
  let string_of_input_format = function
    | `Extension -> "extension"
    | `Lustre -> "lucent"
    | `Horn -> "horn"
    | `Native -> "native"
  let input_format_values = [
    `Lustre ; `Native; `Extension
  ] |> List.map string_of_input_format |> String.concat ", "
  let input_format_default = `Extension

  let input_format = ref input_format_default
  let _ = add_spec ~kind2_only:true
    "--input_format"
    (Arg.String (fun str -> input_format := input_format_of_string str))
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> can be %s@ \
          Format of input file@ \
          \"extension\" reads files ending in .kind2 as native input, and any@ \
          other file (.luce, .lus) as Lucent@ \
          \"lustre\" is accepted as a synonym of \"lucent\"@ \
          Default: %s\
        "
        input_format_values
        (string_of_input_format input_format_default)
    )

  let set_input_format s =
    if !input_format = `Extension then
      if Filename.check_suffix s ".kind2" then
        input_format := `Native
      else input_format := `Lustre

  let input_format () =
    match !input_format with
    | `Extension -> `Lustre
    | (`Lustre | `Native | `Horn) as f -> f


  (* Output directory. *)
  let output_dir_default = ""
  (* Do not change this ~~~^^
  This is how `set_output_dir` knows this flag was not set by the user. *)
  let output_dir = ref output_dir_default
  let output_dir_action d =
    output_dir := d;
    Smt.set_trace_dir d

  let _ = add_spec
    "--output_dir"
    (Arg.String output_dir_action)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Output directory for the files generated:@ \
          SMT traces, compilation, testgen, certification...@ \
          Default: \"<path_to_filename>.out\"\
        "
    )

  let set_output_dir s = match ! output_dir with
    | "" -> s ^ ".out" |> output_dir_action
    | _ -> ()

  let output_dir () = !output_dir


  let include_dirs = ref []
  let _ = add_spec ~kind2_only:true
    "--include_dir"
    (Arg.String
      (fun dir -> include_dirs := dir :: !include_dirs)
    )
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> is a directory to be included in the search path@ \
          The directory will be searched after the current include directory,@ \
          and any other directory added before it (left-to-right order) when@ \
          an include directive is found\
        "
    )
  let include_dirs () = List.rev (!include_dirs)

  (* Real precision. *)
  type real_precision = [
    `Rational | `Float
  ]
  let real_precision_of_string = function
    | "rational" -> `Rational
    | "float" -> `Float
    | _ -> raise (Arg.Bad "Bad value for --real_precision")
  let string_of_real_precision = function
    | `Rational -> "rational"
    | `Float -> "float"
  let real_precision_values = [
    `Rational ; `Float
  ] |> List.map string_of_real_precision |> String.concat ", "
  let real_precision_default = `Rational

  let real_precision = ref real_precision_default
  let _ = add_spec
    "--real_precision"
    (Arg.String
      (fun str -> real_precision := real_precision_of_string str)
    )
    (fun fmt ->
      Format.fprintf fmt
      "\
        where <string> can be %s@ \
        Adjust precision of real values in model output@ \
        In floating-point format f<nn> means a relative error less than 2^-nn@ \
        Default: %s\
      "
      real_precision_values
      (string_of_real_precision real_precision_default)
    )

  let real_precision () = !real_precision
  let default_arr_elements_printed = 5
  let arr_elements_printed = ref default_arr_elements_printed
  
  (* Array printing *)
  let _ = add_spec
    "--print_container_limit"
    (Arg.Int (fun n -> arr_elements_printed := n))
    (fun fmt ->
      Format.fprintf fmt
        "Maximum number of elements to print for each array, map, or set in plain-text output.@ \
        Set to -1 to always print all elements.@ \
        Default: %d"
        default_arr_elements_printed
    )

  let arr_elements_printed () = !arr_elements_printed
  (* Log invariants. *)
  let log_invs_default = false
  let log_invs = ref log_invs_default
  let _ = add_spec ~kind2_only:true
    "--log_invs"
    (bool_arg log_invs)
    (fun fmt ->
      Format.fprintf fmt
        "Logs strengthening invariants as contracts after minimization.@ \
        Default: %b"
        log_invs_default
    )
  let log_invs () = ! log_invs


  (* Print invariants. *)
  let print_invs_default = false
  let print_invs = ref print_invs_default
  let _ = add_spec
    "--print_invs"
    (bool_arg print_invs)
    (fun fmt ->
      Format.fprintf fmt
        "Prints list of discovered invariants after minimization.@ \
        Default: %b"
        print_invs_default
    )
  let print_invs () = ! print_invs

  let cache_invs_default = false
  let cache_invs = ref cache_invs_default
  let _ = add_spec 
    "--cache_invariants"
    (bool_arg cache_invs)
    (fun fmt ->
      Format.fprintf fmt "\
        Cache invariants in a file for later reuse.@ \
        Default: false")

  let cache_invs () = !cache_invs

  let read_invs_default = false
  let read_invs = ref read_invs_default
  let _ = add_spec
      "--read_invariants"
      (bool_arg read_invs)
      (fun fmt ->
        Format.fprintf fmt "\
        Read invariants from a file to sidestep recalculation.@ \
        Default: false")

  let read_invs () = !read_invs
  
  let print_cex_default = true
  let print_cex = ref print_cex_default
  let _ = add_spec
    "--print_cex"
    (bool_arg print_cex)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Print counterexamples to (disproven) invariant properties.@ \
        Only in plain text output. Default: %a\
      @]"
      fmt_bool print_cex_default
    )
  let print_cex () = !print_cex

  let print_witness_default = false
  let print_witness = ref print_witness_default
  let _ = add_spec
    "--print_witness"
    (bool_arg print_witness)
    (fun fmt ->
      Format.fprintf fmt
      "@[<v>\
        Print witnesses of proven reachability properties.@ \
        Only in plain text output. Default: %a\
      @]"
      fmt_bool print_witness_default
    )
  let print_witness () = !print_witness

  (* Dump counterexample to a file. *)
  let dump_cex_default = false
  let dump_cex = ref dump_cex_default
  let _ = add_spec
    "--dump_cex"
    (bool_arg dump_cex)
    (fun fmt ->
      Format.fprintf fmt
        "Dump counterexamples to a file instead of printing them in stdout.@ \
        Only in plain text output. Implies --print_cex true.@ \
        Default: %b"
        dump_cex_default
    )
  let set_dump_cex b = dump_cex := b
  let dump_cex () = ! dump_cex

  (* Dump witness to a file. *)
  let dump_witness_default = false
  let dump_witness = ref dump_witness_default
  let _ = add_spec
    "--dump_witness"
    (bool_arg dump_witness)
    (fun fmt ->
      Format.fprintf fmt
        "Dump witnesses to a file instead of printing them in stdout.@ \
        Only in plain text output. Implies --print_witness true.@ \
        Default: %b"
        dump_witness_default
    )
  let dump_witness () = ! dump_witness


  (* Timeout. *)
  let timeout_wall_default = 0.
  let timeout_wall = ref timeout_wall_default
  let _ = add_specs ([
    ( "--timeout",
      Arg.Set_float timeout_wall,
      fun fmt ->
        Format.fprintf fmt
          "\
            Wallclock timeout in seconds@ \
            Default: %1.0f\
          "
          timeout_wall_default
    ) ;
    ( "--timeout_wall",
      Arg.Set_float timeout_wall,
      fun fmt ->
        Format.fprintf fmt
          "Same as \"--timeout\", for legacy"
    )
  ])
  let timeout_wall () = !timeout_wall


  (* Timeout. *)
  let timeout_analysis_default = 0.
  let timeout_analysis = ref timeout_analysis_default
  let _ = add_specs ([
    ( "--timeout_analysis",
      Arg.Set_float timeout_analysis,
      fun fmt ->
        Format.fprintf fmt
          "\
            Per-analysis wallclock timeout in seconds (0 for none)@ \
            Default: %1.0f\
          "
          timeout_analysis_default
    )
  ])
  let timeout_analysis () = !timeout_analysis


  (* Memory limit. *)
  let memory_limit_default = 0
  let memory_limit = ref memory_limit_default
  let _ = add_specs ([
    ( "--memory_limit",
      Arg.Int (fun n ->
        if n < 0 then
          Arg.Bad "--memory_limit expects a non-negative integer" |> raise
        else memory_limit := n),
      fun fmt ->
        Format.fprintf fmt
          "@[<v>Memory limit in MB of the analysis, solvers included: past \
             80%% of it,@ the engine whose solvers use the most memory is \
             stopped, so that the others go on.@ 0 is the limit of the \
             cgroup of the process, if any.@ A solver run through a \
             wrapper script is counted only if the script execs it.@ \
             Linux only: elsewhere the memory used is not checked@ \
           Default: %d@]"
          memory_limit_default
    )
  ])
  let memory_limit () = !memory_limit

  (* Only parse mode. *)
  let only_parse_default = false
  let only_parse = ref only_parse_default
  let _ = add_spec
    "--only_parse"
    (bool_arg only_parse)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Only parse and type check the input program. No analysis is performed.@ \
          Default: %a\
        "
        fmt_bool only_parse_default
    )
  let only_parse () = !only_parse

  (* Modules enabled. *)
  type enable = kind_module list
  let kind_module_of_string = function
    | "IC3" -> `IC3
    | "IC3QE" -> `IC3QE
    | "IC3IA" -> `IC3IA
    | "BMC" -> `BMC
    | "BMCSKIP" -> `BMCSKIP
    | "IND" -> `IND
    | "IND2" -> `IND2
    | "INVGEN" -> `INVGEN
    | "INVGENOS" -> `INVGENOS
    | "INVGENINT" -> `INVGENINT
    | "INVGENINTOS" -> `INVGENINTOS
    | "INVGENMACH" -> `INVGENMACH
    | "INVGENMACHOS" -> `INVGENMACHOS
    | "INVGENREAL" -> `INVGENREAL
    | "INVGENREALOS" -> `INVGENREALOS
    | "C2I" -> `C2I
    | "interpreter" -> `Interpreter
    | "contract_monitor" -> `CMonitor
    | "MCS" -> `MCS
    | "CONTRACTCK" -> `CONTRACTCK
    | unexpected -> Arg.Bad (
      Format.sprintf "Unexpected value '%s' for flag --enable" unexpected
    ) |> raise

  let string_of_kind_module = function
    | `IC3 -> "IC3"
    | `IC3QE -> "IC3QE"
    | `IC3IA -> "IC3IA"
    | `BMC -> "BMC"
    | `BMCSKIP -> "BMCSKIP"
    | `IND -> "IND"
    | `IND2 -> "IND2"
    | `INVGEN -> "INVGEN"
    | `INVGENOS -> "INVGENOS"
    | `INVGENINT -> "INVGENINT"
    | `INVGENINTOS -> "INVGENINTOS"
    | `INVGENMACH -> "INVGENMACH"
    | `INVGENMACHOS -> "INVGENMACHOS"
    | `INVGENREAL -> "INVGENREAL"
    | `INVGENREALOS -> "INVGENREALOS"
    | `C2I -> "C2I"
    | `Interpreter -> "interpreter"
    | `CMonitor -> "contract_monitor"
    | `MCS -> "MCS"
    | `CONTRACTCK -> "CONTRACTCK"
  let string_of_enable = function
    | head :: tail -> (
      List.fold_left
        ( fun s m -> s ^ ", " ^ (string_of_kind_module m) )
        ("[" ^ (string_of_kind_module head))
        tail
      ) ^ "]"
    | [] -> "[]"
  let enable_values = [
    `IC3 ; `IC3QE; `IC3IA ; `BMC ; `IND ; `IND2 ;
    `INVGEN ; `INVGENOS ;
    `INVGENINT ; `INVGENINTOS ;
    `INVGENMACH ; `INVGENMACHOS ;
    `INVGENREAL ; `INVGENREALOS ;
    `C2I ; `Interpreter ; `CMonitor ; `MCS ; `CONTRACTCK
  ] |> List.map string_of_kind_module

  let enable_default_init = []
  let disable_default_init = []

  let enable_default_after = [
    `BMC ; `IND ; `IND2 ; `IC3QE ; `IC3IA ;
    `INVGEN ; `INVGENOS ;
    (* `INVGENINT ; *) `INVGENINTOS ; `INVGENMACHOS ;
    (* `INVGENREAL ; *) `INVGENREALOS ;
  ]
  let enabled = ref enable_default_init
  (* Replace the virtual module IC3 with the engines it stands for,
     IC3QE and IC3IA, keeping the first occurrence of each module. *)
  let expand_virtual_modules modules =
    modules
    |> List.concat_map (function
      | `IC3 -> [`IC3QE; `IC3IA]
      | mdl -> [mdl])
    |> List.fold_left
      (fun acc mdl -> if List.mem mdl acc then acc else mdl :: acc)
      []
    |> List.rev
  let disable modul3 =
    let disabled = expand_virtual_modules [modul3] in
    enabled := (! enabled) |> List.filter (
      fun m -> List.mem m disabled |> not
    )
  let disabled = ref disable_default_init
  let finalize_enabled () =
    (* If [enabled] is unchanged, set it do default after init. *)
    if !enabled = enable_default_init then (
      enabled := enable_default_after
    ) 
    else if !enabled = `MCS::enable_default_init then (
      enabled := `MCS::enable_default_after
    ) ;
    (* Remove disabled modules. *)
    let disabled = expand_virtual_modules !disabled in
    enabled := expand_virtual_modules !enabled |> List.filter (
      fun mdl -> List.mem mdl disabled |> not
    )
  let _ = add_spec
    "--enable"
    (Arg.String
      (fun str ->
        let mdl = kind_module_of_string str in
        if List.mem mdl !enabled |> not
        then enabled := mdl :: !enabled
      )
    )
    (fun fmt ->
      Format.fprintf fmt
        "\
          @[<hov>where <string> can be %a@]@ \
          Enable Kind module, repeat option to enable several modules.@ \
          IC3 is a virtual module that enables both IC3QE and IC3IA.@ \
          Default: %s\
        "
        (pp_print_list Format.pp_print_string ",@ ") enable_values
        (string_of_enable enable_default_after)
    )
    
  (* let enable mdl = enabled := mdl :: !enabled *)
  let enabled () = !enabled

  (* Returns the invariant generation techniques enabled. *)
  let invgen_enabled () = enabled () |> List.filter (
    function
    | `INVGEN
    | `INVGENOS
    | `INVGENINT
    | `INVGENINTOS
    | `INVGENMACH
    | `INVGENMACHOS
    | `INVGENREAL
    | `INVGENREALOS -> true
    | _ -> false
  )

  (* Modules disabled. *)
  let _ = add_spec
    "--disable"
    (Arg.String
      (fun str ->
        let mdl = kind_module_of_string str in
        if List.mem mdl !disabled |> not
        then disabled := mdl :: !disabled
      )
    )
    (fun fmt ->
      Format.fprintf fmt
      "\
        @[<hov>where <string> can be %a@]@ \
        Disable a Kind module, repeat option to disable several modules.@ \
        IC3 is a virtual module that disables both IC3QE and IC3IA.\
      "
      (pp_print_list Format.pp_print_string ",@ ") enable_values
    )
  (* let disabled () = !disabled *)

  (* Modular mode. *)
  let modular_default = false
  let modular = ref modular_default
  let _ = add_spec ~kind2_only:true
    "--modular"
    (bool_arg modular)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Bottom-up analysis of each node@ \
          Default: %a\
        "
        fmt_bool modular_default
    )
  let modular () = !modular

  type slice_nodes = [`On | `Off | `Experimental]
  let slice_nodes_of_string = function
    | "on" -> `On
    | "off" -> `Off
    | "experimental" -> `Experimental
    | unexpected -> Arg.Bad (
      Format.sprintf "Unexpected value \"%s\" for flag --slice_nodes" unexpected
    ) |> raise
  let string_of_slice_nodes = function
    | `On -> "on"
    | `Off -> "off"
    | `Experimental -> "experimental"
  let slice_nodes_default = `On
  let slice_nodes = ref slice_nodes_default
  let _ = add_spec ~kind2_only:true
    "--slice_nodes"
    (Arg.String
      (fun str -> slice_nodes := slice_nodes_of_string str)
    )
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> can be on, off, or experimental@ \
          Only equations that are relevant for checking the contract and@ \
          properties of a node are considered during the analysis@ \
          Default: %s\
        "
        (string_of_slice_nodes slice_nodes_default)
    )
  let slice_nodes () = !slice_nodes

  let check_reach_default = true
  let check_reach = ref check_reach_default
  let _ = add_spec ~kind2_only:true
    "--check_reach"
    (bool_arg check_reach)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Check reachability properties (including non-vacuity checks).@ \
          Default: %a\
        "
        fmt_bool check_reach_default
    )
  let set_check_reach b = check_reach := b
  let check_reach () = !check_reach

let check_nonvacuity_default = true
  let check_nonvacuity = ref check_nonvacuity_default
  let _ = add_spec ~kind2_only:true
    "--check_nonvacuity"
    (bool_arg check_nonvacuity)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Check non-vacuity of contract modes and conditional properties.@ \
          Ignored if --check_reach is false.@ \
          Default: %a\
        "
        fmt_bool check_nonvacuity_default
    )
  let set_check_nonvacuity b = check_nonvacuity := b
  let check_nonvacuity () = !check_nonvacuity

  type check_subproperties = [`True | `Relevant | `False]
  let check_subproperties_of_string = function
    | "true" -> `True
    | "relevant" -> `Relevant
    | "false" -> `False
    | unexpected -> Arg.Bad (
      Format.sprintf
        "Unexpected value \"%s\" for flag --check_subproperties" unexpected
    ) |> raise
  let string_of_check_subproperties = function
    | `True -> "true"
    | `Relevant -> "relevant"
    | `False -> "false"
  let check_subproperties_default = `True
  let check_subproperties = ref check_subproperties_default
  let _ = add_spec ~kind2_only:true
    "--check_subproperties"
    (Arg.String
      (fun str -> check_subproperties := check_subproperties_of_string str)
    )
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> can be true, relevant, or false@ \
          Check properties of subnodes in addition to properties of the main node:@ \
          all of them (true), only those in the cone of influence of the@ \
          properties of the main node (relevant), or none (false).@ \
          With relevant, the proof obligations of the subnodes outside of@ \
          that cone, such as the checks of ADT selectors and of array@ \
          accesses, are not checked.@ \
          The properties of the nodes Kind 2 generates for parts of a node,@ \
          such as the temporal branches of lazy constructs, and the@ \
          assumptions of the contracts of the called nodes are checked in@ \
          any case.@ \
          Ignored if --modular is true@ \
          Default: %s\
        "
        (string_of_check_subproperties check_subproperties_default)
    )
  let check_subproperties () = !check_subproperties


  (* Reject unguarded pre's in Lucent file. *)
  let lus_strict_default = false
  let lus_strict = ref lus_strict_default
  let _ = add_spec ~kind2_only:true
    "--lus_strict"
    (bool_arg lus_strict)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Strict mode in Lucent: uninitialized pre expressions@ \
          are not allowed when this flag is present@ \
          Default: %a\
        "
        fmt_bool lus_strict_default
    )
  let lus_strict () = !lus_strict

  (* Reject include directives in Lucent files. *)
  let lus_no_include_default = false
  let lus_no_include = ref lus_no_include_default
  let _ = add_spec ~kind2_only:true
    "--no_include"
    (bool_arg lus_no_include)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Reject include statements in Lucent source files.@ \
          Default: %a\
        "
        fmt_bool lus_no_include_default
    )
  let lus_no_include () = !lus_no_include

  (* Reject unguarded pre's in Lucent file. *)
  let lus_push_pre_default = false
  let lus_push_pre = ref lus_push_pre_default
  let _ = add_spec ~kind2_only:true
    "--lus_push_pre"
    (bool_arg lus_push_pre)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Optional transformation of pre expressions to push them@ \
          deeper into the AST, e.g. `pre (x + y)` becomes `pre x + pre y`@ \
          Default: %a\
        "
        fmt_bool lus_push_pre_default
    )
  let lus_push_pre () = !lus_push_pre

  (* Active debug sections. *)
  let debug_default = []
  let debug_ref = ref debug_default
  let _ = add_spec
    "--debug"
    (Arg.String (fun str -> debug_ref := str :: !debug_ref))
    (fun fmt ->
      Format.fprintf fmt
        "\
          Enable debug output for a section, give one --debug option@ \
          for each section to be enabled\
        "
    )
  let debug () = !debug_ref


  (* Debug messages to file. *)
  let debug_log_default = None
  let debug_log = ref debug_log_default
  let _ = add_spec
    "--debug_log"
    (Arg.String (fun str -> debug_log := Some str))
    (fun fmt ->
      Format.fprintf fmt
      "\
        where <string> is a file path in an existing directory.@ \
        Output debug messages to file@ \
        Default: stdout\
      "
    )
  let debug_log () = ! debug_log

  
  type exit_code_convention = [
    `RESULTS_AND_ERRORS | `ONLY_ERRORS
  ]
  let exit_code_convention_of_string = function
    | "results_and_errors" -> `RESULTS_AND_ERRORS
    | "only_errors" -> `ONLY_ERRORS
    | unexpected -> Arg.Bad (
      Format.sprintf "Unexpected value \"%s\" for flag --exit_code" unexpected
    ) |> raise
  let string_of_exit_code_convention = function
    | `RESULTS_AND_ERRORS -> "results_and_errors"
    | `ONLY_ERRORS -> "only_errors"
  let exit_code_mode_default = `RESULTS_AND_ERRORS
  let exit_code_mode = ref exit_code_mode_default
  let _ = add_spec
    "--exit_code_mode"
    (Arg.String
      (fun str -> exit_code_mode := exit_code_convention_of_string str)
    )
    (fun fmt ->
      Format.fprintf fmt
        "\
          where <string> can be results_and_errors, only_errors@ \
          Select the exit code convention that Kind 2 should follow@ \
          results_and_errors = use exit code to report analysis results and errors@ \
          only_errors = only use a non-zero exit code for errors@ \
          See user documentation for a description of the exit code conventions@ \
          Default: %s\
        "
        (string_of_exit_code_convention exit_code_mode_default)
    )
  let exit_code_mode () = !exit_code_mode

  (* Log level. *)
  let _ = set_log_level default_log_level
  let _ = add_specs ([
    ( "-qq",
      Arg.Unit (fun () -> set_log_level L_off),
      fun fmt ->
        Format.fprintf fmt "Disable output completely"
    ) ;
    ( "-q",
      Arg.Unit (fun () -> set_log_level L_fatal),
      fun fmt ->
        Format.fprintf fmt "Disable output, fatal errors only"
    ) ;
    ( "-s",
      Arg.Unit (fun () -> set_log_level L_error),
      fun fmt ->
        Format.fprintf fmt "Silence output, errors only"
    ) ;
    ( "-v",
      Arg.Unit (fun () -> set_log_level L_info),
      fun fmt ->
        Format.fprintf fmt "Output informational messages"
    ) ;
    ( "-vv",
      Arg.Unit (fun () -> set_log_level L_debug),
      fun fmt ->
        Format.fprintf fmt "Output informational and debug messages"
    ) ;
    ( "-vvv",
      Arg.Unit (fun () -> set_log_level L_trace),
      fun fmt ->
        Format.fprintf fmt "Output informational, debug and trace messages"
    )
  ])
  let log_level () = get_log_level ()

  (** ********************** Log formats ************************* **)

  let log_format_default = Log.get_log_format ()

  (* Use add_format_spec instead of add_spec *)

  (* XML log. *)
  let _ = add_format_spec
    "-xml"
    (Arg.Unit (fun () ->
         Log.set_log_format_xml ()
       ))
    (fun fmt -> Format.fprintf fmt "Output in XML format")
  let log_format_xml () = Log.get_log_format () = Log.F_xml

  (* JSON log. *)
  let _ = add_format_spec
    "-json"
    (Arg.Unit (fun () ->
         Log.set_log_format_json ()
       ))
    (fun fmt -> Format.fprintf fmt "Output in JSON format")
  let log_format_json () = Log.get_log_format () = Log.F_json


  (* JSON incremental log. *)
  let _ = add_format_spec
    "-ijson"
    (Arg.Unit (fun () ->
         Log.set_log_format_ijson ()
       ))
    (fun fmt -> Format.fprintf fmt "Output in incremental JSON format")

    let log_format_ijson () = Log.get_log_format () = Log.F_ijson


  (* Property constraints in output *)
  let show_props_default = Log.get_show_props ()

  let _ = add_spec
    "--show_props"
    (Arg.Bool Log.set_show_props)
    (fun fmt -> Format.fprintf fmt 
      "Show property constraints when printing property summary.@ \
        Default: %a"
      fmt_bool show_props_default
    )

  (** ************************************************************ **)

  (* Colored output *)
  let color_default = true
  let color = ref color_default
  let _ = add_spec
    "--color"
    (bool_arg color)
    (fun fmt ->
      Format.fprintf fmt
        "\
          Display colors in ascii output (deactivated when using -xml or -json)@ \
          Default: %a\
        "
        fmt_bool color_default
    )
  let color () = !color


  (* Version flag. *)
  let _ = add_spec
    "--version"
    (Arg.Unit
      (fun () -> 
        Format.printf "%s@." !profile.banner ;
        exit ExitCodes.success
      )
    )
    (fun fmt -> Format.fprintf fmt "Print version information and exit")

  let only_filename_default = false
  let only_filename = ref only_filename_default
  (* marker to allow files that start with - *)
  let _ = add_spec
    "--"
    (Arg.Set only_filename)
    (fun fmt -> Format.fprintf fmt "What follows on the command line is \
                                    a file name.")

  
end

(* Re-exports. *)
type enable = Global.enable
type input_format = Global.input_format
type real_precision = Global.real_precision
type exit_code_convention = Global.exit_code_convention
type slice_nodes = Global.slice_nodes
type check_subproperties = Global.check_subproperties


(* ********************************************************************** *)
(* Accessor functions for flags                                           *)
(* ********************************************************************** *)

(* |===| The following functions allow to access global flags directly. *)

let output_dir = Global.output_dir
let include_dirs = Global.include_dirs
let arr_elements_printed = Global.arr_elements_printed
let log_invs = Global.log_invs
let print_invs = Global.print_invs
let cache_invs = Global.cache_invs
let read_invs = Global.read_invs
let print_cex = Global.print_cex
let print_witness = Global.print_witness
let dump_cex = Global.dump_cex
let set_dump_cex = Global.set_dump_cex
let dump_witness = Global.dump_witness
let only_parse = Global.only_parse
let enabled = Global.enabled
let invgen_enabled = Global.invgen_enabled
let disable = Global.disable
let lus_strict = Global.lus_strict
let lus_no_include = Global.lus_no_include
let lus_push_pre = Global.lus_push_pre
let modular = Global.modular
let slice_nodes = Global.slice_nodes
let check_reach = Global.check_reach
let check_nonvacuity = Global.check_nonvacuity
let check_subproperties = Global.check_subproperties
let lus_main = Global.lus_main
let lus_main_const = Global.lus_main_const
let lus_main_type = Global.lus_main_type
let debug = Global.debug
let debug_log = Global.debug_log
let exit_code_mode = Global.exit_code_mode
let log_level = Global.log_level
let log_format_xml = Global.log_format_xml
let log_format_json = Global.log_format_json
let log_format_ijson = Global.log_format_ijson
let input_format = Global.input_format
let real_precision = Global.real_precision
let timeout_wall = Global.timeout_wall
let timeout_analysis = Global.timeout_analysis
let memory_limit = Global.memory_limit
let input_file = Global.input_file
let all_input_files = Global.get_all_input_files
let clear_input_files = Global.clear_input_files
let add_input_file = Global.add_input_file
let color = Global.color

(* Path to subdirectory for a system (in the output directory). *)
let subdir_for scope =
  Filename.concat
    (output_dir ())
    (String.concat "_" scope)


(* ********************************************************************** *)
(* Parsing of command-line options into flags                             *)
(* ********************************************************************** *)

let set_input_file s =
  try Global.set_input_file s with Unix.Unix_error _ -> ()

let anon_action s =
  (* An empty input file name is not the standard input, which no file
     name stands for *)
  if s = "" then raise (Arg.Bad "Empty input file name") ;
  match Global.input_file () with
  | "" -> (
    (* filenames that start with - are allowed after the flag -- *)
    if not !Global.only_filename && String.starts_with ~prefix:"-" s then
      raise (UnknownFlag s);
    set_input_file s ;
    Global.set_input_format s;
    Global.set_output_dir s
  )
  | _ ->
    if String.starts_with ~prefix:"-" s then raise (UnknownFlag s)
    else raise (Arg.Bad ("More than one input file given: "^s))


let arg_bool_of_string tuple s =
  if List.mem s true_strings then true else
  if List.mem s false_strings then false else BadArg (
    Format.sprintf "expected bool but got \"%s\"" s,
    tuple
  ) |> raise

let arg_int_of_string tuple s = try (
  int_of_string s
) with _ -> BadArg (
  Format.sprintf "expected int but got \"%s\"" s, tuple
) |> raise

let arg_float_of_string tuple s = try (
  float_of_string s
) with _ -> BadArg (
  Format.sprintf "expected float but got \"%s\"" s, tuple
) |> raise

let parse_clas specs anon_action =
  match Array.to_list Sys.argv with
  | _ :: args ->

    (* Iterates over the specs to find the action for a CLA. *)
    let rec spec_loop clas flag = function
      | ((flag', spec, _) as tuple) :: _ when flag = flag' -> (
        match spec with
        (* Unit specs, applying. *)
        | Arg.Unit f -> f () ; clas
        | Arg.Set b_ref -> b_ref := true ; clas
        | Arg.Clear b_ref -> b_ref := false ; clas
        (* Not unit spec, checking out next CLA. *)
        | _ -> (
          match clas with
          (* Got nothing, bad argument. *)
          | [] -> BadArg ("expected value, got nothing", tuple) |> raise
          (* Got a next argument, matching on spec. *)
          | arg :: clas ->
            (match spec with
              | Arg.Bool f -> arg_bool_of_string tuple arg |> f
              | Arg.String f -> f arg
              | Arg.Set_string s_ref -> s_ref := arg
              | Arg.Int f -> arg_int_of_string tuple arg |> f
              | Arg.Set_int i_ref -> i_ref := arg_int_of_string tuple arg
              | Arg.Float f -> arg_float_of_string tuple arg |> f
              | Arg.Set_float f_ref -> f_ref := arg_float_of_string tuple arg
              | _ ->
                failwith "unsupported specification (Tuple, Symbol, or Rest)"
            ) ;
            clas
        )
      )
      | _ :: tail -> spec_loop clas flag tail
      | [] -> UnknownFlag flag |> raise
    in

    (* Iterates over the CLAs. *)
    let rec cla_loop = function
      | [] -> ()
      | arg :: tail ->
        if !Global.only_filename then begin
          anon_action arg;
          cla_loop tail
        end
        else
          try spec_loop tail arg specs |> cla_loop
          with UnknownFlag flag ->
            anon_action flag;
            cla_loop tail
    in

    let check_format_flags args =
      if Log.get_log_format () = Global.log_format_default then
      (
        (* Look for a non-processed format argument *)
        let format_specs = Global.format_specs () in
        let format_arg_specs = List.fold_left (fun acc arg ->
          try List.find (fun (flag',_,_) -> arg = flag') format_specs :: acc
          with Not_found -> acc
        ) [] args
        in
        (* Last argument prevails over previous ones *)
        match List.rev format_arg_specs with
        | (_, Arg.Unit f, _) :: _ -> f () | _ -> ()
      )
    in

    (* The executable reports the error itself *)
    let raise_usage_error fmt =
      Format.kasprintf (fun msg -> raise (UsageError msg)) fmt
    in

    (
      try args |> cla_loop
      with
      | UnknownFlag flag when !Global.profile.raise_usage_errors ->
        raise_usage_error "unknown flag %s" flag
      | BadArg (error, (flag, _, _)) when !Global.profile.raise_usage_errors ->
        raise_usage_error "error on flag %s: %s" flag error
      | Arg.Bad expl when !Global.profile.raise_usage_errors ->
        raise_usage_error "%s" expl
      | UnknownFlag flag -> (
        check_format_flags args;
        (
          match Log.get_log_format () with
          | Log.F_pt | Log.F_relay -> (
            Global.print_help () ;
            Format.printf "\n\x1b[31;1mError\x1b[0m: unknown flag \"%s\".@." flag
          )
          | Log.F_xml | Log.F_json | Log.F_ijson -> (
            Log.log L_error "Unknown flag '%s'" flag
          )
        );
        exit ExitCodes.usage_error
      )
      | BadArg (error, spec) ->
        check_format_flags args;
        (
          match Log.get_log_format () with
          | Log.F_pt | Log.F_relay -> (
            Format.printf
              "\x1b[31;1mError on flag\x1b[0m@.@[<v>%a@]@.%s@."
              fmt_flag spec error
          )
          | Log.F_xml | Log.F_json | Log.F_ijson -> (
            let flag, _, _ = spec in
            Log.log L_error "Error on flag '%s': %s" flag error
          )
        );
        exit ExitCodes.usage_error
      | Arg.Bad expl ->
        check_format_flags args;
        (
          match Log.get_log_format () with
          | Log.F_pt | Log.F_relay -> (
            Format.printf
              "\x1b[31;1mBad argument\x1b[0m: @[<v>%s.@]@." expl
          )
          | Log.F_xml -> (
            Log.log L_error "Bad argument:@ @[<v>%s@]@." expl
          )
          | Log.F_json | Log.F_ijson -> (
            Log.log L_error "Bad argument: %s" expl
          )
        );
        exit ExitCodes.usage_error
    )

  | [] ->
    failwith "expected at least one argument, got zero"

(* True iff the current solver supports sbv_to_int and ubv_to_int operators *)
let support_new_bv_cast_operators' = ref false
let support_new_bv_cast_operators () = !support_new_bv_cast_operators'

(* True iff a solver in use only has their former names. Recent versions of Z3
   have no int2bv, so this is not the negation of the above, which is also
   false if no solver that has the operators was detected. *)
let requires_former_bv_cast_operators' = ref false
let requires_former_bv_cast_operators () = !requires_former_bv_cast_operators'

let solver_dependent_actions solver =

  (* Run [bin] with the single argument [arg] and extract the version from
     its output. The command is quoted, as the path of the binary may
     contain spaces or other characters special to the shell. *)
  let get_version bin arg =
    let get_rev output idx =
      int_of_string (Str.matched_group idx output)
    in
    let version_re =
      Str.regexp "\\([0-9]+\\)\\.\\([0-9]+\\)\\.\\([0-9]+\\)"
    in
    let output =
      if SolverProcess.in_process bin then SolverProcess.in_process_version bin
      else syscall (Filename.quote_command bin [arg])
    in
    try
      let _ = Str.search_forward version_re output 0 in
      let major_rev = get_rev output 1 in
      let minor_rev = get_rev output 2 in
      let patch_rev = get_rev output 3 in
      Some (major_rev, minor_rev, patch_rev)
    with Not_found -> None
  in

  match solver with
  | `MathSAT_SMTLIB -> (
    match get_version (Smt.mathsat_bin ()) "-version" with
    | Some (major_rev, minor_rev, patch_rev) ->
      if major_rev < 5 || (major_rev = 5 && (minor_rev < 5 || (minor_rev = 5 && patch_rev < 4)))  then (
        if Smt.check_sat_assume () then (
          Log.log L_warn "Detected MathSAT 5.5.3 or older: disabling check_sat_assume";
          Smt.set_check_sat_assume false
        )
      ); if BmcKind.compress () then (
          BmcKind.disable_compress () ;
          Log.log L_warn "Detected MathSAT: disabling ind_compress"
      )
    | None -> Log.log L_warn "Couldn't determine MathSAT version"
  )
  | `OpenSMT_SMTLIB -> (
    if Smt.check_sat_assume () then (
      Log.log L_warn "Detected OpenSMT: disabling check_sat_assume";
      Smt.set_check_sat_assume false
    ) ;
    if BmcKind.compress () then (
      BmcKind.disable_compress () ;
      Log.log L_warn "Detected OpenSMT: disabling ind_compress"
    )
  )
  | `SMTInterpol_SMTLIB -> (
    if Smt.check_sat_assume () then (
      Log.log L_warn "Detected SMTInterpol: disabling check_sat_assume";
      Smt.set_check_sat_assume false
    )
  )
  | `Z3_SMTLIB -> (
    match get_version (Smt.z3_bin ()) "-version" with
    | Some (major_rev, minor_rev, patch_rev) ->
      if major_rev < 4 || (major_rev = 4 && minor_rev < 6) then (
        if Smt.check_sat_assume () then (
          Log.log L_warn "Detected Z3 4.5.x or older: disabling check_sat_assume";
          Smt.set_check_sat_assume false
        )
      );
      if (major_rev > 4) ||
         (major_rev = 4 && (minor_rev > 14 || (minor_rev = 14 && patch_rev >= 1)))
      then support_new_bv_cast_operators' := true
      else requires_former_bv_cast_operators' := true;
    | None -> Log.log L_warn "Couldn't determine Z3 version"
  )
  | `Yices2_SMTLIB -> (
    match get_version (Smt.yices2smt2_bin ()) "--version" with
    | Some (major_rev, minor_rev, patch_rev) ->
      if major_rev < 2 || (major_rev = 2 && minor_rev < 6) then (
        let actions = [] in
        let actions =
          (* The virtual module IC3 has already been replaced with the
             engines it stands for. *)
          let enabled = Global.enabled () in
          if List.mem `IC3QE enabled || List.mem `IC3IA enabled then
            (Global.disable `IC3; "disabling IC3" :: actions)
          else actions
        in
        let actions =
          if Smt.check_sat_assume () then (
            Smt.set_check_sat_assume false;
            "disabling check_sat_assume" :: actions
          )
          else actions
        in
        if actions <> [] then (
          Log.log L_warn "Detected Yices 2.5.x or older: %a"
            (pp_print_list Format.pp_print_string ",@ ") actions
        )
      )
      (* Yices 2.6.2 up to 2.6.x print SMT-LIB models only with
         --smt2-model-format. From 2.7.0 on, they are the default, and the
         option no longer exists. *)
      else if major_rev = 2 && minor_rev = 6 && patch_rev > 1 then (
        Smt.set_yices2_smt2models true
      )
    | None -> Log.log L_warn "Couldn't determine Yices 2 version"
  )
  | `cvc5_SMTLIB -> (
    match get_version (Smt.cvc5_bin ()) "--version" with
    | None ->
        let msg = "Couldn't determine cvc5 version" in
        (* An error, as the run ends on it *)
        Log.log L_error "%s" msg;
        raise (UnsupportedSolver msg)
    | Some (major, minor, patch) ->
        if (major < 1) then (
          let msg =
            Format.sprintf
              "Kind 2 requires cvc5 1.0.0 or later. Found version: %d.%d.%d"
              major minor patch
          in
          Log.log L_error "%s" msg ;
          raise (UnsupportedSolver msg)
        ) ;
        if
          (* The proofs must match the CPC signatures that
             proofs/get-ethos-checker downloads, those of cvc5 1.5.0 *)
          Certif.proof () && not (major > 1 || (major = 1 && minor >= 5))
        then (
          let msg =
            Format.sprintf
              "CPC proof production requires cvc5 >= 1.5.0. Found \
               version: %d.%d.%d"
              major minor patch
          in
          Log.log L_error "%s" msg;
          raise (UnsupportedSolver msg)) ;
        if (major > 1) ||
           (major = 1 && (minor > 3 || (minor = 3 && patch >= 0)))
        then support_new_bv_cast_operators' := true
        else requires_former_bv_cast_operators' := true;
        (* From 1.3.1 on, get-value computes the value of an undecided
           quantified formula with a subsolver (cvc5/cvc5#12002) *)
        Smt.set_cvc5_keep_quantified_vars (
          not ((major > 1) ||
               (major = 1 && (minor > 3 || (minor = 3 && patch >= 1))))
        );
  )
  | _ -> ()


let name_of_category = function
  | `NODE_CALL -> ("node_calls", "nodeCalls")
  | `CONTRACT_ITEM -> ("contracts", "contracts")
  | `EQUATION -> ("equations", "equations")
  | `ASSERTION -> ("assertions", "assertions")
  | `ANNOTATIONS -> ("annotations", "annotations")

(* XML starting with options *)
let print_xml_options () =
    let pp_print_category_str fmt cat =
      Format.fprintf fmt "%s" (name_of_category cat |> fst)
    in
    Format.fprintf !log_ppf "@[<v>\
      <Results \
        xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\" \
        enabled=\"%a\" \
        timeout=\"%f\" \
        bmc_max=\"%d\" \
        compositional=\"%b\" \
        modular=\"%b\"%s%s\
      >@.@.@.\
    "
    (pp_print_list Log.pp_print_kind_module_xml_src ",") (Global.enabled ())
    (Global.timeout_wall ())
    (BmcKind.max ())
    (Contracts.compositional ())
    (Global.modular ())
    (
      if IVC.compute_ivc ()
      then
        Format.asprintf " \
        ivc_category=\"%a\" \
        ivc_all=\"%b\" \
        ivc_approximate=\"%b\" \
        ivc_smallest_first=\"%b\" \
        ivc_only_main_node=\"%b\" \
        ivc_must_set=\"%b\""
        (pp_print_list pp_print_category_str ",") (IVC.ivc_category ())
        (IVC.ivc_all ()) (IVC.ivc_approximate ()) (IVC.ivc_smallest_first ())
        (IVC.ivc_only_main_node ()) (IVC.ivc_must_set ())
      else ""
    )
    (
      if MCS.compute_mcs () || (Global.enabled () |> List.exists (fun m -> m = `MCS))
      then
        Format.asprintf " \
        mcs_category=\"%a\" \
        mcs_all=\"%b\" \
        mcs_only_main_node=\"%b\""
        (pp_print_list pp_print_category_str ",") (MCS.mcs_category ())
        (MCS.mcs_all ()) (MCS.mcs_only_main_node ())
      else ""
    )

let print_json_options () =
    let pp_print_module_str fmt mdl =
      Format.fprintf fmt "\"%s\"" (Lib.short_name_of_kind_module mdl)
    in
    let pp_print_category_str fmt cat =
      Format.fprintf fmt "\"%s\"" (name_of_category cat |> snd)
    in
    Format.fprintf !log_ppf "{@[<v 1>@,\
        \"objectType\" : \"kind2Options\",@,\
        \"enabled\" :@,[@[<v 1>@,%a@]@,],@,\
        \"timeout\" : %f,@,\
        \"bmcMax\" : %d,@,\
        \"compositional\" : %b,@,\
        \"modular\" : %b%s%s\
        @]@.}@.\
    "
    (pp_print_list pp_print_module_str ",@,") (Global.enabled ())
    (Global.timeout_wall ())
    (BmcKind.max ())
    (Contracts.compositional ())
    (Global.modular ())
    (
      if IVC.compute_ivc ()
      then
        Format.asprintf ",@.  \
        \"ivc\" :@,  \
        { @[<v>@,\
        \"ivcCategory\" :@,[@[<v 1>@,%a@]@,],@,\
        \"ivcAll\" : %b,@,\
        \"ivcApproximate\" : %b,@,\
        \"ivcSmallestFirst\" : %b,@,\
        \"ivcOnlyMainNode\" : %b,@,\
        \"ivcMustSet\" : %b\
        @]@.  }"
        (pp_print_list pp_print_category_str ",@,") (IVC.ivc_category ())
        (IVC.ivc_all ()) (IVC.ivc_approximate ()) (IVC.ivc_smallest_first ())
        (IVC.ivc_only_main_node ()) (IVC.ivc_must_set ())
      else ""
    )
    (
      if MCS.compute_mcs () || (Global.enabled () |> List.exists (fun m -> m = `MCS))
      then
        Format.asprintf ",@.  \
        \"mcs\" :@,  \
        { @[<v>@,\
        \"mcsCategory\" :@,[@[<v 1>@,%a@]@,],@,\
        \"mcsAll\" : %b,@,\
        \"mcsOnlyMainNode\" : %b\
        @]@.  }"
        (pp_print_list pp_print_category_str ",@,") (MCS.mcs_category ())
        (MCS.mcs_all ()) (MCS.mcs_only_main_node ())
      else ""
    )

let post_argv_parse_actions () =

  if Lsp.fake_filepath () <> "" then
    set_stdin_id (Lsp.fake_filepath ()) ;

  if Global.log_format_xml () then print_xml_options ();
  if Global.log_format_json () then Format.fprintf !log_ppf "[@.";

  (* Don't print banner if no output at all. *)
  if not (Global.log_level () = L_off) then (
    (* Temporarily set log level to info and output logo. *)
    let old_log_level = get_log_level () in
    set_log_level L_info ;
    Log.log L_info "%s" !Global.profile.banner ;
    if Global.log_format_json () || Global.log_format_ijson () then
      Log.print_json_sep !log_ppf ;
    (* Reset log level. *)
    set_log_level old_log_level ;
  );
  if Global.log_format_json () || Global.log_format_ijson () then
    print_json_options ()


(* Check the solvers given on the command line, and detect the others *)
let detect_solvers () =
  Smt.check_smtsolver ();
  Smt.check_qe_solver ();
  Smt.check_itp_solver ()

(* Adjust the options to the versions of the solvers in use *)
let solver_actions () =
  solver_dependent_actions (Smt.solver ());

  (match Smt.solver (), Smt.qe_solver () with
  | `cvc5_SMTLIB, `cvc5_SMTLIB -> ()
  | `Z3_SMTLIB, `Z3_SMTLIB -> ()
  | _, `cvc5_SMTLIB -> solver_dependent_actions `cvc5_SMTLIB
  | _, `Z3_SMTLIB -> solver_dependent_actions `Z3_SMTLIB
  | _, _ -> ()) ;

  if Certif.proof () then solver_dependent_actions `cvc5_SMTLIB

let check_solvers () =
  detect_solvers ();
  solver_actions ()

let parse_argv ?(profile = kind2_profile) () =
  Global.profile := profile ;

  (* CLAPing. *)
  parse_clas (Global.registered_specs ()) anon_action ;

  (* Colors if flag is not false and not in xml or json mode *)
  let open Format in
  if color () && not (log_format_xml () || log_format_json () || log_format_ijson ()) then begin
    pp_set_tags std_formatter true;
    pp_set_tags err_formatter true;
    pp_set_tags !Lib.log_ppf true;
  end;

  post_argv_parse_actions ();

  (* If any module info was requested, print it and exit. *)
  Global.help_of () |> List.rev |> print_module_info profile ;

  (* Check solver on path *)
  if not profile.solvers_after_input then detect_solvers ();

  (* Finalize the list of enabled module. *)
  Global.finalize_enabled ();

  IVC.finalize_ivc_elements ();
  MCS.finalize_mcs_elements ();

  (* Certificates and proofs are checked by solvers and tools started as
     processes, and those of slicing by running Kind 2 again: none can be
     started in WebAssembly, where trying would end the run in a way that
     cannot be caught *)
  if (Certif.certif () || Certif.proof () || Certif.certif_slicing ())
     && not Platform.processes then (
    let msg =
      "Certificates and proofs (--certif, --proof, --certif_slicing) need \
       to start processes, which Kind 2 cannot do here."
    in
    if !Global.profile.raise_usage_errors then raise (UsageError msg)
    else (Log.log L_fatal "%s" msg ; raise Error)
  ) ;

  if Certif.certif () || Certif.proof () then (
    Smt.set_short_names false;
    BmcKind.disable_compress ();
    Log.log L_warn "Certification post-analysis enabled: disabling ind_compress"
  ) ;

  if not profile.solvers_after_input then solver_actions ();

  if IVC.compute_ivc () && BmcKind.compress () then (
    BmcKind.disable_compress () ;
    Log.log L_warn "IVC post-analysis enabled: disabling ind_compress"
  );

  if Global.check_reach () then (
    if IVC.compute_ivc () then (
      Log.log L_warn "IVC post-analysis enabled: disabling reachability checks";
      Global.set_check_reach false
    ) ;
    if Certif.certif () || Certif.proof () then (
      Log.log L_warn "Certification post-analysis enabled: disabling reachability checks";
      Global.set_check_reach false
    );
    if print_invs () then (
      Log.log L_warn "Invariant printing enabled: disabling reachability checks";
      Global.set_check_reach false
    )
  );

  if (not (Global.check_reach ())) then (
    Global.set_check_nonvacuity false
  )


(*
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End:
*)
