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



(**

Parsing of command line arguments

{1 Workflow}

Flags are separated based on the technique(s) they impact. {e Global flags} are
the ones that don't impact any technique, or impact all of them. Log flags,
help flags, timeout flags... are global flags.

{e NB:} when adding a boolean flag, make sure to parse its value with the
[bool_of_string] function.

{2 Adding a new (non-global) flag to an existing module}

Adding a new flag impacts three pieces of code. The first is the body of the
module you're adding the flag to. Generally speaking, adding a flag looks like

{[
(* Default value of the flag. *)
let my_flag_default = ...
(* Reference storing the value of the flag. *)
let my_flag = ref my_flag_default
(* Add flag specification to module specs. *)
let _ = add_spec (
  (* The actual flag. *)
  "--my_flag",
  (* What to do with the value given to the flag, see other flags. *)
  ...,
  (* Flag description. *)
  fun fmt ->
    Format.fprintf fmt
      "@[<v>Description of my flag.@ Default: %a@]"
      pp_print_default_value_of_my_flag my_flag_default
)
(* Flag value accessor. *)
let my_flag () = !my_flag
]}

At this point your flag is integrated in the Kind 2 flags.

To make it available to the rest of Kind 2, you need to modify the signature of
the module you added the flag to
- in this file, where the module is declared, and
- in [flags.mli].

The update to the signature is typically

{[
  val my_flag : unit -> type_of_my_flag
]}


{b Adding a new flag module}

The template to add a new module is

{[
module MyModule : sig
  include FlagModule
end = struct

  (* Identifier of the module. No space or special characters. *)
  let id = "..."
  (* Short description of the module. *)
  let desc = "..."
  (* Explanation of the module. *)
  let fmt_explain fmt =
    Format.fprintf fmt "@[<v>\
      ...\
    @]"

  (* All the flag specification of this module. *)
  let all_specs = ref []
  let add_specs specs = all_specs := !all_specs @ specs
  let add_spec spec = add_specs [spec]

  (* Returns all the flag specification of this module. *)
  let all_specs () = !all_specs

end
]}

Don't forget to update `flags.mli`:

{[
module MyModule : sig
  include FlagModule
end
]}

You then need to add your module to the [module_map], the association map
between module identifiers and modules. Make sure the identifier for your
module is not used yet.

You can now add modules following the instructions in the previous section.

@author Christoph Sticksel, Adrien Champion *)

exception Error

(** A solver is not found, or not supported; with the message logged *)
exception SolverNotFound of string
exception UnsupportedSolver of string

(** An error on the command line, with its message: raised by {!parse_argv}
    instead of printing the usage, if the profile says so, as kmoxi's
    does *)
exception UsageError of string

(** {1 Accessors for flags} *)


(** {2 Meta flags} *)


(** {2 Generic flags} *)

(** Input file *)
val input_file : unit -> string

(** All lustre files in the cone of influence of the input file. *)
val all_input_files : unit -> string list

(** Clears the lustre files in the cone of influence of the input file. *)
val clear_input_files : unit -> unit

(** Adds a lustre file in the cone of influence of the input file.

    Returns false if the cone of influence already contains the file *)
val add_input_file : string -> bool

(** Main node in Lustre file *)
val lus_main : unit -> string option

(** Main constant identifier in Lustre file *)
val lus_main_const : unit -> string option

(** Main type alias in Lustre file *)
val lus_main_type : unit -> string option

(** Format of input file *)
type input_format = [ `Lustre | `Horn | `Native ]
val input_format : unit -> input_format

(** Output directory for the files Kind 2 generates. *)
val output_dir : unit -> string

val include_dirs : unit -> string list

type real_precision = [`Rational | `Float]
val real_precision : unit -> real_precision

val arr_elements_printed : unit -> int

(** Minimizes and logs invariants as contracts. *)
val log_invs : unit -> bool

(** Prints invariants **)
val print_invs : unit -> bool

(** Caches invariants **)
val cache_invs : unit -> bool

val read_invs : unit -> bool

(** Print counterexamples **)
val print_cex : unit -> bool

(** Print witnesses **)
val print_witness : unit -> bool

(** Dump counterexample to disproven invariant property to a file **)
val dump_cex : unit -> bool

(** Set whether dumping counterexamples *)
val set_dump_cex : bool -> unit

(** Dump witness of proven reachability property to a file **)
val dump_witness : unit -> bool

(** Debug sections to enable *)
val debug : unit -> string list

(** Logfile for debug output  *)
val debug_log : unit -> string option

type exit_code_convention = [`RESULTS_AND_ERRORS | `ONLY_ERRORS]
val exit_code_mode : unit -> exit_code_convention

(** Verbosity level *)
val log_level : unit -> Lib.log_level

(** Output in XML format *)
val log_format_xml : unit -> bool

(** Output in JSON format *)
val log_format_json : unit -> bool

(** Output in incremental JSON format *)
val log_format_ijson : unit -> bool

(** Wallclock timeout. *)
val timeout_wall : unit -> float

(** Per-run wallclock timeout. *)
val timeout_analysis : unit -> float

(** Memory limit in MB of the analysis, solvers included, or 0 for that
    of the cgroup of the process (see {!MemoryWatch}). *)
val memory_limit : unit -> int

(** The Kind modules enabled is a list of [kind_module]s. *)
type enable = Lib.kind_module list

(** Only parse the Lustre program. No analysis is performed. *)
val only_parse : unit -> bool

(** The modules enabled. *)
val enabled : unit -> enable

(** Returns the invariant generation techniques currently enabled. *)
val invgen_enabled : unit -> enable

(** Manually disables a module. *)
val disable : Lib.kind_module -> unit

(** Modular analysis. *)
val modular : unit -> bool

(** Node slicing *)
type slice_nodes = [`On | `Off | `Experimental ]
val slice_nodes : unit -> slice_nodes

(** Check reachability properties *)
val check_reach : unit -> bool

(** Check non-vacuity of contract modes and conditional properties *)
val check_nonvacuity : unit -> bool

(** Check properties of subnodes: all of them, those in the cone of
    influence of the properties of the main node, or none *)
type check_subproperties = [`True | `Relevant | `False]
val check_subproperties : unit -> check_subproperties

(** Strict Lustre mode. *)
val lus_strict : unit -> bool

(** Reject include directives in Lustre files. *)
val lus_no_include : unit -> bool

(** Activates transformation that pushes pre expressions *)
val lus_push_pre : unit -> bool

(** Colored output. *)
val color : unit -> bool

(** True iff the current solver support sbv_to_int and ubv_to_int operators *)
val support_new_bv_cast_operators : unit -> bool

(** True iff a solver in use only supports the former operators, [bv2nat] and
    [int2bv] *)
val requires_former_bv_cast_operators : unit -> bool


(** {2 SMT solver flags} *)
module Smt : sig

  (** Legal SMT solvers. *)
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

  (** Set SMT solver and executable *)
  val set_solver : solver -> unit

  (** Which SMT solver to use. *)
  val solver : unit -> solver

  (** The name of an SMT solver *)
  val string_of_solver : solver -> string

  type qe_solver = [
    | `cvc5_SMTLIB
    | `Z3_SMTLIB
    | `detect
  ]

  (** Set SMT solver for QE *)
  val set_qe_solver : qe_solver -> unit

  (** Which SMT solver for QE to use. *)
  val qe_solver : unit -> qe_solver

  type itp_solver = [
    | `cvc5_QE
    | `Bitwuzla_SMTLIB
    | `MathSAT_SMTLIB
    | `OpenSMT_SMTLIB
    | `SMTInterpol_SMTLIB
    | `Z3_QE
    | `detect
  ]

  (** Set SMT solver for interpolation *)
  val set_itp_solver : itp_solver -> unit

  (** Which SMT solver for interpolation to use. *)
  val itp_solver : unit -> itp_solver

  (** The name of an interpolating solver, as `--smt_itp_solver` takes it *)
  val string_of_itp_solver : itp_solver -> string

  val get_itp_solver : unit -> solver

  (** [prefer_solvers ?solver ?itp ?qe ()] uses the given main, interpolating
      and quantifier-elimination solvers for the roles that were left to
      detection (no [--smt_solver], [--smt_itp_solver], [--smt_qe_solver]),
      provided their executables are found. A role whose preferred solver is
      not found is left to detection. To be called before the solvers are
      checked (see {!check_solvers}). *)
  val prefer_solvers :
    ?solver:solver -> ?itp:itp_solver -> ?qe:qe_solver -> unit -> unit

  (** Use check-sat with assumptions, or simulate with push/pop *)
  val check_sat_assume : unit -> bool

  val set_check_sat_assume : bool -> unit

  (** Send short names to SMT solver *)
  val short_names : unit -> bool

  (** Change sending of short names to SMT solver *)
  val set_short_names : bool -> unit

  (** Executable of Bitwuzla solver *)
  val bitwuzla_bin : unit -> string

  (** Executable of cvc5 solver *)
  val cvc5_bin : unit -> string

  (** Executable of MathSAT solver *)
  val mathsat_bin : unit -> string

  (** Executable of OpenSMT solver *)
  val opensmt_bin : unit -> string

  (** JAR of SMTInterpol solver *)
  val smtinterpol_jar : unit -> string

  (** Executable of Yices2 SMT2 solver *)
  val yices2smt2_bin : unit -> string

  (** Yices 2 binary supports models in SMT2 format **)
  val yices2_smt2models : unit -> bool

  val set_yices2_smt2models : bool -> unit

  (** Keep cvc5 from eliminating a variable defined as a quantified
      formula: true unless the version of cvc5 is 1.3.1 or later *)
  val cvc5_keep_quantified_vars : unit -> bool

  val set_cvc5_keep_quantified_vars : bool -> unit

  (** Executable of Z3 solver *)
  val z3_bin : unit -> string

  (** Whether Z3 qe-light strategy is used in addition to qe *)
  val z3_qe_light : unit -> bool

  (** Specify if Z3 qe-light strategy should be used in addition to qe *)
  val set_z3_qe_light : bool -> unit

  (** Forces SMT traces. *)
  val set_trace: bool -> unit
  
  (** Write all SMT commands to files *)
  val trace : unit -> bool

  (** Path to the smt trace directory. *)
  val trace_dir : unit -> string

  (** Name of subdirectory within the smt trace directory. *)
  val trace_subdir : unit -> string

  val set_trace_subdir : string -> unit

end


(** {2 BMC / k-induction flags} *)
module BmcKind : sig

  (** Maximal number of iterations in BMC. *)
  val max : unit -> int

  (** Check that the unrolling of the system alone is satisfiable. *)
  val check_unroll : unit -> bool

  (** Print counterexamples to induction. *)
  val ind_print_cex : unit -> bool

  (** Compress inductive counterexample. *)
  val compress : unit -> bool

  val set_compress : bool -> unit

  (** Compress inductive counterexample when states are equal modulo inputs. *)
  val compress_equal : unit -> bool

  (** Compress inductive counterexample when states have same successors. *)
  val compress_same_succ : unit -> bool

  (** Compress inductive counterexample when states have same predecessors. *)
  val compress_same_pred : unit -> bool

  (** Lazy assertion of invariants. *)
  val lazy_invariants : unit -> bool

  (** Check the properties one at a time in the inductive step *)
  val split_props : unit -> bool
end


(** {2 IC3QE flags} *)
module IC3QE : sig

  (** Check inductiveness of blocking clauses. *)
  val check_inductive : unit -> bool

  (** File for inductive blocking clauses. *)
  val print_to_file : unit -> string option

  (** Tighten blocking clauses to an unsatisfiable core. *)
  val inductively_generalize : unit -> int

  (** Block counterexample in future frames. *)
  val block_in_future : unit -> bool

  (** Block counterexample in future frames first before returning to frame. *)
  val block_in_future_first : unit -> bool

  (** Also propagate clauses before generalization. *)
  val fwd_prop_non_gen : unit -> bool

  (** Inductively generalize all clauses after forward propagation. *)
  val fwd_prop_ind_gen : unit -> bool

  (** Subsumption in forward propagation. *)
  val fwd_prop_subsume : unit -> bool

  (** Use invariants from invariant generators. *)
  val use_invgen : unit -> bool

  (** DEPRECATED: Legal abstraction mechanisms for in IC3. *)
  type abstr = [ `None | `IA ]

  (** DEPRECATED: Abstraction mechanism IC3 should use. *)
  val abstr : unit -> abstr
end

(** {2 IC3IA flags} *)
module IC3IA : sig

  val max_processes : unit -> int
  
end

(** {2 QE flags} *)
module QE : sig
  (** Methods available for quantifier elimination. *)
  type qe_method = [
    `Precise | `Impl | `Impl2 | `Cooper
  ]

  (** The QE method used. *)
  val qe_method : unit -> qe_method

  (** Set [qe_method]. *)
  val set_qe_method : qe_method -> unit

  (** Supported heuristics for extraction of implicants. *)
  type extract = [ `First | `Vars ]

  (** Heuristic for extraction of implicants. *)
  val extract : unit -> extract

  (** Use context (premises) in ae_val procedure *)
  val ae_val_use_ctx : unit -> bool

  (** Order variables in polynomials by order of elimination **)
  val order_var_by_elim : unit -> bool

  (** Choose lower bounds containing variables **)
  val general_lbound : unit -> bool
end


(** {2 Contracts flags} *)
module Contracts : sig

  (** Compositional analysis. *)
  val compositional : unit -> bool

  (** Translate contracts. *)
  val translate_contracts : unit -> string option

  (** Check modes. *)
  val check_modes : unit -> bool

  (** Check realizability of node environments. *)
  val check_environment : unit -> bool

  (** Check modes. *)
  val check_implem : unit -> bool

  (** Contract generation. *)
  val contract_gen : unit -> bool

  (** Contract generation: max depth. *)
  val contract_gen_depth : unit -> int

  (** Assumption generation. *)
  val assumption_gen : unit -> bool

  (* val assump_include_outputs : unit -> bool *)

  val two_state_assumption: unit -> bool

  (** Assumption generation: generalization iterations *)
  val assumption_gen_iter : unit -> int

  (** Function realizability: maximum number of candidate functions *)
  val function_realizability_iter : unit -> int

  (** Activate refinement. *)
  val refinement : unit -> bool

  (** Unrollings of a recursive function a refinement tries, its recursive
      calls abstracted by its contract, before defining it *)
  val rec_unrollings : unit -> int

  (** Whether the values of the calls that the check of a spurious
      counterexample evaluated are given to the refinements of the caller,
      in a compositional and modular analysis (see
      [Analysis.info.learned]) *)
  val rec_learn_values : unit -> bool

  (** Instances of recursive functions the unrolling of the functions may
      create in a system, outside of compositional analyses *)
  val rec_instances : unit -> int

  (** Unrollings of a recursive function in the analysis of the function
      itself, when its recursive calls are abstracted by its contract *)
  val rec_contract_unrollings : unit -> int

  (** Print deadlocking trace and a conflict *)
  val print_deadlock : unit -> bool

  (** Dump deadlocking trace to a file **)
  val dump_deadlock : unit -> bool

  (** Check whether a unrealizable contract is satisfiable *)
  val check_contract_is_sat : unit -> bool

  (* Print set of viable states as a lustre-like constraint *)
  val print_viable_states : unit -> bool
end


(** {2 Certificates and Proofs} *)
module Certif : sig

  (** Minimization stragegy for k *)
  type mink = [ `No | `Fwd | `Bwd | `Dicho | `FrontierDicho | `Auto]

  (** Minimization stragegy for invariants *)
  type mininvs = [ `Easy | `Medium | `MediumOnly | `Hard | `HardOnly ]

  (** Certification only. *)
  val certif : unit -> bool

  (** Certification only. *)
  val certif_slicing: unit -> bool

  (** Proof production. *)
  val proof : unit -> bool

  (** Minimization stragegy for k *)
  val mink : unit -> mink

  (** Minimization stragegy for invariants *)
  val mininvs : unit -> mininvs

  (** Binary for JKind *)
  val jkind_bin : unit -> string

  val only_user_candidates : unit -> bool

end

(** {2 Inductive Validity Cores} *)
module IVC : sig

  type minimize_mode = [ `DO_NOT_MINIMIZE | `VALID_LUCENT | `CONCISE ]
  type ivc_element =
    [ `NODE_CALL | `CONTRACT_ITEM | `EQUATION | `ASSERTION | `ANNOTATIONS ]

  (** Enable computation of Inductive Validity Cores *)
  val compute_ivc : unit -> bool

  val ivc_all : unit -> bool

  (** Specify on which elements we want to minimize *)
  val ivc_category : unit -> ivc_element list

  (** Print the model elements of the computed IVC *)
  val print_ivc : unit -> bool

  (** Print the model elements NOT in the computed IVC *)
  val print_ivc_compl : unit -> bool

  (** If true, compute an approximation of a MIVC *)
  val ivc_approximate : unit -> bool

  (** If true, compute the MUST set first and compute the IVCs starting from it *)
  val ivc_must_set : unit -> bool

  (** If true, compute a smallest IVC first *)
  val ivc_smallest_first : unit -> bool

  (** If true, compute IVC over elements of the main node only *)
  val ivc_only_main_node : unit -> bool

  (** Parameter k of the UMIVC algorithm.
  Correspond to the parameter 'k' of the implementation UMIVC.
  In particular, the value 0 implements the MARCO algorithm,
  and the value -1 (infinity) implements the CAMUS algorithm.
  *)
  val ivc_precomputed_mcs: unit -> int

  (** If true, IVCs will be computed for each properties separately *)
  val ivc_per_property : unit -> bool

  (** Generate a minimize lustre program *)
  val minimize_program : unit -> minimize_mode

  (** The directory where minimized programs should be saved *)
  val minimized_program_dir : unit -> string

  (** Timeout for unsat core computation *)
  val ivc_uc_timeout : unit -> int

  (** DEBUG flag: disable the must-set optimisation (ignored if ivc_must_set is true) *)
  val ivc_disable_must_opt : unit -> bool

end

(** {2 Minimal Cut Sets} *)
module MCS : sig

  type mcs_element =
    [ `NODE_CALL | `CONTRACT_ITEM | `EQUATION | `ASSERTION | `ANNOTATIONS ]

  (** Enable computation of Minimal Cut Sets *)
  val compute_mcs : unit -> bool

  (** Specify whether all the Minimal Cut Sets must be computed or just one *)
  val mcs_all : unit -> bool

  (** If true, compute an approximation of a MCS *)
  val mcs_approximate : unit -> bool

  (** Specify on which elements we want to minimize *)
  val mcs_category : unit -> mcs_element list

  (** Only search for MCSs of cardinality lower or equal to this parameter *)
  val mcs_max_cardinality : unit -> int

  (** Print the model elements of the computed MCS *)
  val print_mcs : unit -> bool

  (** Print the model elements NOT in the computed MCS *)
  val print_mcs_compl : unit -> bool

  (** Print the MCS using the legacy format *)
  val print_mcs_legacy : unit -> bool

  (** Print the counterexample found for each MCS *)
  val print_mcs_cex : unit -> bool

  (** If true, compute MCS over elements of the main node only *)
  val mcs_only_main_node : unit -> bool

  (** If true, MCSs will be computed for each properties separately *)
  val mcs_per_property : unit -> bool

end

(** {2 Arrays flags} *)
module Arrays : sig

  (** Use builtin theory of arrays in SMT solver *)
  val smt : unit -> bool

  val set_smt : bool -> unit

  (** Whether the values of arrays in models are read whole, as terms, with
      the theory of arrays (see [SMTSolver.get_var_values]), rather than
      element by element. Off by default: the output of Kind 2 prints
      arrays element by element; kmoxi sets it. Not a command-line option. *)
  val read_whole : unit -> bool

  val set_read_whole : bool -> unit

  (** Inline arrays with fixed bounds *)
  val inline : unit -> bool

  (** Define recursive functions for arrays *)
  val recdef : unit -> bool

  (** Allow non constant array sizes  *)
  val var_size : unit -> bool
end

(** {2 Quantifier instantiation flags} *)

module Quant : sig

  (** Expand quantifiers over finite domains (Booleans, enumerated types)
      into conjunctions/disjunctions *)
  val inst_finite : unit -> bool

  val set_inst_finite : bool -> unit

  (** Maximal size, in term nodes, of the term the expansion of a single
      quantifier may produce *)
  val inst_finite_budget : unit -> int
end

(** {2 Testgen flags} *)

module Testgen : sig

  (** Activates test generation. *)
  val active : unit -> bool

  (** Only generate graph of reachable modes, do not log testcases. *)
  val graph_only : unit -> bool

  (** Length of the test case generated. *)
  val len : unit -> int
end


(** {2 Invgen flags} *)
module Invgen : sig

  (** InvGen will remove trivial invariants, i.e. invariants implied by the
      transition relation. *)
  val prune_trivial : unit -> bool

  (** Sets the max depth for invariant generation. *)
  val set_max_depth : int option -> unit
  
  (** Gets the max depth for invariant generation. *)
  val max_depth : unit -> int option

  (** Number of unrollings invariant generation should perform between
    switching to a different systems. *)
  val max_succ : unit -> int

  (** InvGen will lift candidate terms from subsystems. **)
  val lift_candidates : unit -> bool

  (** InvGen will generate invariants only for top level. **)
  val top_only : unit -> bool

  (** Forces invgen to consider a huge number of candidates. *)
  val all_out : unit -> bool

  (** InvGen will look for candidate terms in the transition predicate. *)
  val mine_trans : unit -> bool

  (** InvGen will run in two state mode. *)
  val two_state : unit -> bool

  (** Forces bool invgen to look for equalities only. *)
  val bool_eq_only : unit -> bool

  (** Forces arith invgen to look for equalities only. *)
  val arith_eq_only : unit -> bool

  (* Renicing invariant generation is gone with the process it reniced.
     See the note on [renice] in kind2Flow.ml before bringing it back. *)
  (*
  (** Renice invariant generation process. *)
  val renice : unit -> int
  *)
end


(** {2 C2I flags} *)
module C2I : sig

  (** Number of disjuncts in the DNF constructed by C2I. *)
  val dnf_size : unit -> int

  (** Number of int cubes in the DNF constructed by C2I. *)
  val int_cube_size : unit -> int

  (** Number of real cubes in the DNF constructed by C2I. *)
  val real_cube_size : unit -> int

  (** Whether mode sub candidate is activated in c2i. *)
  val modes : unit -> bool
end


(** {2 Interpreter flags} *)
module Interpreter : sig

  (** Read input from file. *)
  val input_file : unit -> string

  (** Run number of steps, override the number of steps given in the input
    file. *)
  val steps : unit -> int
end

(** {2 ContractMonitor flags} *)
module ContractMonitor : sig

  (** Read input from file. *)
  val input_file : unit -> string

  (** Run number of steps, override the number of steps given in the input
    file. *)
  val steps : unit -> int 
end

(** {2 LSP flags} *)
module Lsp : sig

  (** Provide AST info for language-servers. *)
  val lsp : unit -> bool

  (** Provide fake filepath for error messages. *)
  val fake_filepath : unit -> string

end


(** {1 Convenience functions} *)

(** Path to subdirectory for a system (in the output directory). *)
val subdir_for : string list -> string


(** {1 Parsing of the command line} *)

(** What an executable shows and accepts on its command line: the modules
    whose flags it registers, and how its usage message describes the
    input. The global flags are always registered, less the ones that
    concern kind2 only. *)
type profile

(** kind2: every module *)
val kind2_profile : profile

(** kmoxi: the engine, solver and theory flags, and the global flags that
    are not about the Lustre front end. The SMT solvers are checked and
    detected once the input is read, with {!check_solvers}, and an error on
    the command line is raised as {!UsageError}. *)
val kmoxi_profile : profile

(** Check the SMT solvers given on the command line, detect the others, and
    adjust the options to the solvers in use: what {!parse_argv} does, unless
    its profile leaves it until the input is read, as kmoxi's does. Solver
    preferences ({!Smt.prefer_solvers}) are to be set before. *)
val check_solvers : unit -> unit

(** Parse the command line of the executable of [profile] (kind2 by
    default): a flag outside the profile is unknown. *)
val parse_argv : ?profile:profile -> unit -> unit

(*
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End:
*)
