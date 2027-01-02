(* This file is part of the Kind 2 model checker.

   Copyright (c) 2015-2019 by the Board of Trustees of the University of Iowa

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

module TestGen = TestgenDF
module Num = Numeral
module TSys = TransSys
module ISys = InputSystem
module NI = NodeId

open Res


(** TSys name formatter. *)
let fmt_sys = TSys.pp_print_trans_sys_name

(** Last analysis result corresponding to a scope. *)
let last_result in_sys results scope =
  try
    Ok (Analysis.results_last scope results)
  with
  | Not_found -> Res.error (
    fun fmt ->
      let node_id = InputSystem.get_node_id in_sys scope in
      Format.fprintf fmt "No result available for component %a."
        HString.pp_print_hstring (NI.get_user_name node_id)
  )

(** Signature of modules for post-analysis treatment. *)
module type PostAnalysis = sig
  (** Name of the treatment. (For xml logging.) *)
  val name: string

  (** Title of the treatment. (For plain text logging.) *)
  val title: string

  (** Indicates whether the module is active. *)
  val is_active: unit -> bool

  (** Performs the treatment. *)
  val run:
    (* Input system. *)
    'a ISys.t ->
    (* Analysis parameter. *)
    Analysis.param ->
    (* A function running an analysis with some modules. *)
    (
      bool -> bool -> bool -> Lib.kind_module list -> 'a ISys.t -> Analysis.param -> TSys.t -> unit
    ) ->
    (* Results for the current system. *)
    Analysis.results
    (* Can fail. *)
    -> unit res
end

(** Test generation.
Generates tests for a system if system's was proved correct under the maximal
abstraction. *)
module RunTestGen: PostAnalysis = struct
  let name = "testgen"

  let title = "test generation"

  (** Error head. *)
  let head sys fmt =
    Format.fprintf fmt "Not generating tests for component %a." fmt_sys sys

  (** Checks that system was proved with the maximal abstraction. *)
  let gen_param_and_check in_sys param sys =
    let top = TSys.scope_of_trans_sys sys in

    match param with
    | Analysis.Interpreter _ -> error (
      fun fmt ->
        Format.fprintf fmt
          "%t@ Test generation is not compatible with interpreter mode." (head sys)
    )
    | Analysis.ContractMonitor _ -> error (
      fun fmt ->
        Format.fprintf fmt
          "%t@ Test generation is not compatible with contract check mode." (head sys)
    )
    (* Contract check, node must be abstract. *)
    | Analysis.ContractCheck _ -> error (
      fun fmt ->
        Format.fprintf fmt
          "%t@ Cannot generate tests unless implementation is safe." (head sys)
    )
    | Analysis.Refinement _ -> error (
      fun fmt ->
        Format.fprintf fmt
          "%t@ Component was not proven correct under its maximal abstraction."
          (head sys)
    )
    | Analysis.First _ ->

      if TSys.all_props_proved sys |> not then error (
        fun fmt ->
          Format.fprintf fmt
            "%t@ Component has not been proved safe." (head sys)
      ) else (
        match
          InputSystem.maximal_abstraction_for_testgen
            in_sys top Analysis.assumptions_empty
        with
        | None -> error (
          fun fmt ->
            Format.fprintf fmt
              "System %a has no contracts, skipping test generation."
              fmt_sys sys
        )
        | Some param -> Ok param
      )

  let is_active () = Flags.Testgen.active ()
  let run in_sys param _ results =
    (* Retrieve system from scope. *)
    let top = (Analysis.info_of_param param).Analysis.top in
    last_result in_sys results top
    |> Res.chain (fun { Analysis.sys } ->
      (* Make sure there's at least one mode. *)
      match TSys.get_mode_requires sys |> snd with
      | [] -> (
        match TSys.props_list_of_bound sys Num.zero with
        | [] -> error (
          fun fmt ->
            Format.fprintf fmt "%t@ Component has no contract." (head sys)
        )
        | _ -> error (
          fun fmt ->
            Format.fprintf fmt "%t@ Component has no modes." (head sys)
        )
      )
      | _ -> Ok sys
    )
    |> Res.chain (gen_param_and_check in_sys param)
    |> Res.chain (
      fun param ->
        (* Create root dir if needed. *)
        Flags.output_dir () |> mk_dir ;
        let target = Flags.subdir_for top in
        (* Create system dir if needed. *)
        mk_dir target ;

        (* Tweak analysis uid to avoid clashes with future analyses. *)
        let param = Analysis.param_clone param in

        (* Extracting transition system. *)
        let sys, input_sys_sliced =
          InputSystem.trans_sys_of_analysis
            ~preserve_sig:true in_sys param
        in

        (* Let's do this. *)
        try (
          let node_id = InputSystem.get_node_id in_sys top in
          let tests_target = Format.sprintf "%s/%s" target Paths.testgen in
          mk_dir tests_target ;
          KEvent.log_uncond
            "%sGenerating tests for node '%a' to '%s'."
            TestGen.log_prefix HString.pp_print_hstring (NI.get_user_name node_id) tests_target ;
            
          TestGen.main param input_sys_sliced sys tests_target;
          
          (* Yay, done. Killing stuff. *)
          TestGen.on_exit "yay" ;

          KEvent.log_uncond
            "%sDone with test generation." TestGen.log_prefix ;
          Ok ()
        ) with e -> (
          TestGen.on_exit "T_T" ;
          error (
            fun fmt ->
              Printexc.to_string e
              |> Format.fprintf fmt "during test generation:@ %s"
          )
        )
    )
end


(** Assumption generation. *)
module RunAssumptionGen: PostAnalysis = struct
  let name = "assumptiongen"
  let title = "assumption generation"
  let is_active () = Flags.Contracts.assumption_gen ()
  let run in_sys param analyze results =
    let top = (Analysis.info_of_param param).Analysis.top in
    last_result in_sys results top
    |> Res.chain (fun res ->
      (* The system is built without functional constraints below, so a call
         applied to quantified variables has no symbol to be interpreted with;
         the generalization rests on quantifier elimination besides, which does
         not take an uninterpreted function *)
      if ISys.contain_call_applied_to_quant_vars in_sys top then
        error (
          fun fmt ->
            Format.fprintf fmt
              "Call applied to quantified variables detected, \
               assumption generation disabled."
        )
      else Ok res
    )
    |> Res.chain (fun { Analysis.sys } ->
      (* Check all properties are valid. *)
      let valid, invalid, unknown = TSys.get_split_properties sys in
      let valid_rch =
        valid |> List.filter (fun p ->
          match p.Property.prop_kind with Reachable _ -> true | _ -> false)
      in
      let invalid_inv =
        List.filter (fun p -> p.Property.prop_kind = Invariant) invalid
      in
      match unknown with
      | [] -> (
        match invalid_inv, valid_rch with
        | [], _ -> error (
          fun fmt ->
            Format.fprintf fmt
              "No invalid properties, assumption generation disabled."
        )
        | _, [] -> Ok sys
        | _ -> error (
          fun fmt ->
            Format.fprintf fmt
              "Unreachable property detected, assumption generation disabled."
        )
      )
      | _ -> error (
        fun fmt ->
          Format.fprintf fmt
            "Unknown property detected, assumption generation disabled."
      )
    )
    |> Res.chain (fun sys ->
      try (
        Flags.Smt.set_z3_qe_light true ;

        (* Disable compression. Alternatively, make sure unconstrained_inputs is updated
           when generated assumption is added to transition system *)
        Flags.BmcKind.set_compress false;

        (* Create directories if they don't exist. *)
        let output_dir = Flags.output_dir () in
        mk_dir output_dir;
        let response =
          let one_state =
            not (Flags.Contracts.two_state_assumption ())
          in
          Assumption.generate_assumption ~one_state analyze in_sys param sys
        in
        (match response with
        | Assumption.Unknown ->
          KEvent.log L_warn
            "No assumption could be generated for invalid properties"
        | Assumption.Failure ->
          KEvent.log L_warn
            "No satisfiable assumption was found for invalid properties"
        | Assumption.Success assump ->
          let contract_name = Names.contract_name top in
          let path =
            Filename.concat
              output_dir (Format.sprintf "%s.luce" contract_name)
          in
          let scope = TSys.scope_of_trans_sys sys in
          KEvent.log L_note "Dumping assumption to `%s`..." path ;
          Assumption.dump_contract_for_assumption
            in_sys scope assump path (Names.contract_name top) ;
          KEvent.log L_note "Done"
        ) ;
        Flags.Smt.set_z3_qe_light false ;
        Ok ()
      )
      with e -> error (
        Flags.Smt.set_z3_qe_light false ;
        fun fmt ->
          Format.fprintf fmt "Could not generate assumption:@ %s"
            (Printexc.to_string e)
      )
    )
end

(* 
  Assumption generation post-analysis based on generate_assumption_vg
module RunAssumptionGen: PostAnalysis = struct
  let name = "assumptiongen"
  let title = "assumption generation"
  let is_active () = Flags.Contracts.assumption_gen ()

  let generate_filename_from_prop prop =

    let prop_name = prop.Property.prop_name in
  
    let rindex =
      try Some (String.rindex prop_name '.') with Not_found -> None
    in
  
    let prefix, name = match rindex with
      | None -> "", prop_name
      | Some i -> (
        let len = String.length prop_name in
        String.sub prop_name 0 (i+1),
        String.sub prop_name (i+1) (len-i-1)
      )
    in
  
    let contains_invalid_char s invalid =
      List.exists (fun c -> String.contains s c) invalid
    in
  
    let invalid = [' '; '('; '>'; '<'; '='] in
  
    let rec get_line_and_column prop =
      match prop.Property.prop_source with
      | Property.PropAnnot pos ->
        let _, l, c = file_row_col_of_pos pos in l, c
      | Property.Instantiated (_, p) ->
        get_line_and_column p
      | _ -> failwith "unexpected property"
    in
  
    if contains_invalid_char name invalid then (
      let l, c = get_line_and_column prop in
      Format.asprintf "%sl%dc%d.luce" prefix l c
    )
    else (
      Format.asprintf "%s.luce" prop_name
    )

  let run in_sys param _ results =
    let top = (Analysis.info_of_param param).Analysis.top in
    last_result results top
    |> Res.chain (fun { Analysis.sys } ->
      (* Check all properties are valid. *)
      match TSys.get_split_properties sys with
      | [], [], [] -> error (
        fun fmt ->
          Format.fprintf fmt
            "No properties, assumption generation disabled."
      )
      | _, [], _ -> error (
        fun fmt ->
          Format.fprintf fmt
            "No invalid properties, assumption generation disabled."
      )
      | _, invalid, _ ->  (
        let model_contains_assert =
          ISys.retrieve_lustre_nodes_of_scope in_sys top
          |> List.exists
            (fun { LustreNode.asserts } -> asserts <> [])
        in
        if model_contains_assert then (
          error (fun fmt ->
            Format.fprintf fmt
              "Assumption generation is not compatible \
               with models that contain asserts."
          )
        )
        else if ISys.contain_partially_defined_system in_sys top then (
          error (fun fmt ->
            Format.fprintf fmt
              "Assumption generation is currently not supported for \
               models that contain partially defined nodes/functions."
          )
        )
        else if Analysis.no_system_is_abstract param then (
          let invalid = invalid |> List.map (fun p ->
            match Property.get_prop_status p with
            | Property.PropFalse cex ->
              (p, (Property.length_of_cex cex) - 1)
            | _ -> assert false)
          in
          Ok (sys, invalid)
        )
        else (
          error (fun fmt ->
            Format.fprintf fmt
              "Assumption generation is currently not supported \
               when abstract systems are present."
          )
        )
      )
    )
    |> Res.chain (fun (sys, invalid) ->
      try (
        Flags.Smt.set_z3_qe_light true ;
        let target = Flags.subdir_for top in
        (* Create directories if they don't exist. *)
        Flags.output_dir () |> mk_dir ;
        mk_dir target ;
        invalid |> List.iter (fun (p, _) ->
          KEvent.log L_note "Analyzing %a..."
            Property.pp_print_prop_quiet p;
          let response =
            let var_filters =
              (if Flags.Contracts.assump_include_outputs () then
                (fun in_sys scope vars ->
                 vars
                 |> Assumption.filter_non_input in_sys scope
                 |> Assumption.filter_non_output in_sys scope
                )
              else
                Assumption.filter_non_input
              ),
              Assumption.filter_non_input
            in
            Assumption.generate_assumption_vg in_sys sys var_filters p
          in
          match response with
          | Assumption.Unknown ->
            let prop_name = p.Property.prop_name in
            KEvent.log L_warn
              "No assumption could be generated for property %s" prop_name
          | Assumption.Failure ->
            let prop_name = p.Property.prop_name in
            KEvent.log L_warn
              "No satisfiable assumption was found for property %s" prop_name
          | Assumption.Success assump ->
            let path =
              Filename.concat target (generate_filename_from_prop p)
            in
            let scope = TSys.scope_of_trans_sys sys in
            KEvent.log L_note "Dumping assumption to `%s`..." target ;
            Assumption.dump_contract_for_assumption
              in_sys scope assump path (Names.contract_name top) ;
            KEvent.log L_note "Done with %a" Property.pp_print_prop_quiet p
        );
        Flags.Smt.set_z3_qe_light false ;
        Ok ()
      )
      with e -> error (
        Flags.Smt.set_z3_qe_light false ;
        fun fmt ->
          Format.fprintf fmt "Could not generate assumption:@ %s"
            (Printexc.to_string e)
      )
    )
end*)


(** Contract generation.
Generates contracts by running invariant generation techniques. *)
module RunContractGen: PostAnalysis = struct
  let name = "contractgen"
  let title = "contract generation"
  let is_active () = Flags.Contracts.contract_gen ()
  let run in_sys param analyze _ =
    let top = (Analysis.info_of_param param).Analysis.top in
    KEvent.log L_note
      "Contract generation is a very experimental feature:@ \
      in particular, the modes it generates might not be exhaustive,@ \
      which means that Kind 2 will consider the contract unsafe.@ \
      This can be dealt with by adding a wild card mode:@ \
      mode wildcard () ;" ;
    (* Building transition system and slicing info. *)
    let sys, in_sys_sliced =
      ISys.trans_sys_of_analysis
        ~preserve_sig:true ~slice_nodes:`Off in_sys param
    in
    let target = Flags.subdir_for top in
    (* Create directories if they don't exist. *)
    Flags.output_dir () |> mk_dir ;
    mk_dir target ;
    let target =
      Format.asprintf "%s/%s" target Names.contract_gen_file
    in
    (* Analysis with all invariant generation techniques. *)
    (* Remember previous max depth for invgen. *)
    let old_max_depth = Flags.Invgen.max_depth () in
    (* Set contract generation max depth. *)
    Some (Flags.Contracts.contract_gen_depth ())
    |> Flags.Invgen.set_max_depth ;
    (* Disable logging. *)
    let old_log_level = Lib.get_log_level () in
    Lib.set_log_level L_off ;

    (* Things to backtrack when we're done. *)
    let and_then () =
      Flags.Invgen.set_max_depth old_max_depth ;
      Lib.set_log_level old_log_level
    in

    ( match Flags.invgen_enabled () with
      | [] -> error (
        fun fmt ->
          Format.fprintf fmt "No invariant generation technique enabled."
      )
      | teks -> Ok teks
    )
    |> Res.chain (
      fun teks ->
        Flags.Contracts.contract_gen_depth ()
        |> KEvent.log_uncond "  @[<v>\
          Discovering invariants by running@   @[<v>%a@]@ \
          to depth %d...\
        @]" (
          pp_print_list (
            fun fmt ->
              Format.fprintf fmt "- %a" pp_print_kind_module
          ) "@ "
        ) teks ;
        try
          analyze true false false
            teks
            (* [
              `INVGEN ; `INVGENOS ;
              `INVGENINT ; `INVGENINTOS ;
              `INVGENREAL ; `INVGENREALOS ;
            ] *)
            in_sys_sliced param sys ;
          and_then () ;
          Ok ()
        with e -> and_then () ; error (
          fun fmt ->
            Format.fprintf fmt "Could not run invariant generation:@ %s"
              (Printexc.to_string e)
        )
    )
    |> Res.chain (
      fun () ->
      try (
        LustreContractGen.generate_contracts
          in_sys_sliced param sys target (Names.contract_name top) ;
        Ok ()
      ) with e -> error (
          fun fmt ->
            Format.fprintf fmt "Could not generate contract:@ %s"
              (Printexc.to_string e)
      )
    )
end

(** Invariant print.
Prints invariants used in the proof. *)
module RunInvPrint: PostAnalysis = struct
  let name = "invprint"
  let title = "invariant printing"

  let is_active () = Flags.print_invs ()

  let run in_sys param _ results =
    let top = (Analysis.info_of_param param).Analysis.top in

    last_result in_sys results top
    |> Res.chain (fun { Analysis.sys } ->
      let var_map =
        let aux_vars =
          let usr_name =
            assert (List.length LustreIdent.user_scope = 1) ;
            List.hd LustreIdent.user_scope
          in
          List.filter
            (fun sv ->
              not ( List.mem usr_name (StateVar.scope_of_state_var sv) )
            )
            (TSys.state_vars sys)
        in
        ISys.mk_state_var_to_lustre_name_map in_sys aux_vars
      in

      try (
        let k_min, invs_min =
          CertifChecker.minimize_invariants_with_calls sys None None
        in
        match invs_min with
        | [] -> Ok()
        | _ -> (
          KEvent.log_uncond
          "Minimization result: \
            @[<v>\
              all properties valid by %d-induction@ \
              using %d invariant(s)\
            @]\
          "
          k_min (List.length invs_min) ;
          List.iter
            (fun inv ->
              let fmt_inv =
                LustreExpr.pp_print_term_as_expr_mvar false var_map
              in
              KEvent.log_uncond "%a" fmt_inv inv
            )
          invs_min ;
          Ok ()
        )
      ) with
      | CertifChecker.CouldNotProve err -> error(
        fun fmt ->
          Format.fprintf fmt
            "Could not minimize invariants:@ %a" (fun fmt () -> err fmt) ()
      )
      | e -> error (
        fun fmt -> Format.fprintf fmt
          "Could not minimize invariants:@ %s"
          (Printexc.to_string e)
      )
    )
end

(** Certifies the last proof. *)
module RunCertif: PostAnalysis = struct
  let name = "certification"
  let title = name
  let is_active () = Flags.Certif.certif () || Flags.Certif.proof ()
  let run in_sys param _ results =
    let top = (Analysis.info_of_param param).Analysis.top in
    last_result in_sys results top |> chain (
      fun result ->
        let sys = result.Analysis.sys in
        let uid = (Analysis.info_of_param param).Analysis.uid in
        (
          if Flags.Certif.certif () then
            CertifChecker.generate_smt2_certificates in_sys sys
        ) ;
        ( if Flags.Certif.proof () then
            CertifChecker.generate_all_proofs uid in_sys sys
        ) ;
        Ok ()
    )
end

(** Certifies the slicing algorithm *)
module RunSliceCertif: PostAnalysis = struct
  let name = "slicing_certificate"
  let title = name
  let is_active = Flags.Certif.certif_slicing
  let run in_sys param _ results =
    let top = (Analysis.info_of_param param).Analysis.top in
    last_result in_sys results top |> chain (
      fun result ->
        CertifChecker.generate_slicing_certificates in_sys result.Analysis.sys param;
        Ok ()
    )
end

(** Inductive validity core computation *)
module RunIVC: PostAnalysis = struct
  let name = "ivc"
  let title = "inductive validity core"
  let is_active () = Flags.IVC.compute_ivc ()

  let pp_print_properties fmt = function
  | [] -> ()
  | _::_::_ -> Format.fprintf fmt "all"
  | [{ Property.prop_name = n }] -> Format.fprintf fmt "%s" n

  let run in_sys param analyze results =
    let top = (Analysis.info_of_param param).Analysis.top in
    last_result in_sys results top
    |> Res.chain (fun { Analysis.sys } ->
      try (

        let nb = ref 0 in
        let time = ref (Unix.gettimeofday ()) in

        let props =
          TransSys.get_real_properties sys
          |> List.filter
            (function
            | { Property.prop_status = Property.PropInvariant _ } -> true
            | { Property.prop_name } ->
              KEvent.log L_info "Skipping unproved property %s" prop_name ; false)
        in
        let props =
          if Flags.IVC.ivc_per_property ()
          then List.map (fun x -> [x]) props
          else [props]
        in
        
        let treat_props props =
          if List.length props > 0
          then begin
            let use_umivc = Flags.IVC.ivc_all () || Flags.IVC.ivc_smallest_first () in
            let stop_after = if Flags.IVC.ivc_all () then 0 else 1 in
            let k =
              if Flags.IVC.ivc_smallest_first ()
              then -1
              else Flags.IVC.ivc_precomputed_mcs ()
            in

            let treat_ivc is_must_set ivc =

              let ntime = Unix.gettimeofday () in
              let elapsed = ntime -. !time in
              time := ntime ;

              KEvent.log_with_tag L_warn Pretty.success_tag
                (Format.asprintf "%s generated after %.3fs."
                (if is_must_set && (not (IvcMcs.is_ivc_approx ivc)) then "MUST set"
                else if is_must_set then "Approximate MUST set"
                else if not (IvcMcs.is_ivc_approx ivc)
                then "Minimal IVC" else "Approximate minimal IVC") elapsed) ;

              let pt = ModelElement.pp_print_core_data in_sys param sys in
              let xml = ModelElement.pp_print_core_data_xml in_sys param sys in
              let json fmt = Format.fprintf fmt "%t%a" Log.print_json_sep
                (ModelElement.pp_print_core_data_json in_sys param sys) in

              if Flags.IVC.print_ivc ()
              then begin
                let (filtered_ivc,_) = IvcMcs.separate_ivc_by_category top ivc in
                let cpd = IvcMcs.ivc_to_print_data in_sys sys
                  (if is_must_set then "must" else "ivc") (Some elapsed) filtered_ivc in
                KEvent.log_result pt xml json cpd
              end ;

              if Flags.IVC.print_ivc_compl ()
              then begin
                let not_ivc = IvcMcs.complement_of_ivc in_sys sys ivc in
                let (filtered_not_ivc,_) = IvcMcs.separate_ivc_by_category top not_ivc in
                let cpd = IvcMcs.ivc_to_print_data in_sys sys
                  (if is_must_set then "must complement" else "ivc complement")
                  (Some elapsed) filtered_not_ivc in
                KEvent.log_result pt xml json cpd
              end ;

              if Flags.IVC.minimize_program () <> `DO_NOT_MINIMIZE && not is_must_set
              then begin
                let minimized =
                  ISys.lustre_source_ast in_sys
                  |> IvcMcs.minimize_lustre_ast
                    ~valid_lucent:(Flags.IVC.minimize_program () = `VALID_LUCENT) in_sys ivc
                in
                let dir =
                  match Flags.IVC.minimized_program_dir () with
                  | "" ->
                    Flags.input_file ()
                    |> Filename.remove_extension
                  | str -> str
                in
                (try Unix.mkdir dir 0o755 with _ -> ()) ;
                let filename = Filename.concat dir (Format.asprintf "%a_%n.luce" pp_print_properties props !nb) in
                let print_channel out =
                  let fmt = Format.formatter_of_out_channel out in
                  LustreAst.pp_print_program fmt
                in
                let oc = open_out filename in
                print_channel oc minimized ;
                close_out oc
              end ;

              if not is_must_set then nb := !nb + 1
            in

            let use_must_set =
              if Flags.IVC.ivc_must_set ()
              then Some (treat_ivc true)
              else if Flags.IVC.ivc_disable_must_opt ()
              then None
              else if Flags.IVC.ivc_all ()
              then Some (fun _ -> ())
              else None
            in

            let treat_and_return_lst = function
              | IvcMcs.Solution e -> treat_ivc false e ; (false, [e])
              | _ -> (false, []) in
            let ivc_approximate =
              Flags.IVC.ivc_approximate () && not (Flags.IVC.ivc_must_set ())
            in
            let (complete, res) = match (use_umivc, ivc_approximate) with
              | (false, true) -> treat_and_return_lst (IvcMcs.ivc_uc in_sys ~approximate:false sys props)
              | (false, false) -> treat_and_return_lst (IvcMcs.ivc_ucbf in_sys ~use_must_set param analyze sys props)
              | (true, _) -> IvcMcs.umivc in_sys ~use_must_set ~stop_after param analyze sys props k (treat_ivc false)
            in
            if Flags.IVC.ivc_all ()
            then (
              KEvent.log_with_tag L_note Pretty.note_tag
                (Format.asprintf "Number of minimal IVCs found: %n" (List.length res)) ;
              KEvent.log_result
                (fun fmt b -> if not b then Format.fprintf fmt "This enumeration might be incomplete (some IVCs might be missing).")
                (fun fmt -> Format.fprintf fmt "<ModelSetEnumeration isComplete=\"%b\" />\n")
                (fun fmt -> Format.fprintf fmt "%t{\"objectType\":  \"modelSetEnumeration\", \"isComplete\": %b}" Log.print_json_sep)
                complete
            )
          end
        in
        List.iter treat_props props ;
        Ok ()
      )
      with
      | e -> error (
        fun fmt -> Format.fprintf fmt
          "An error occured:@ %s"
          (Printexc.to_string e)
      )
    )
end

let run_mcs_post_analysis in_sys param analyze sys =
  let scope = TSys.scope_of_trans_sys sys in
  try (
    let max_mcs_cardinality = Flags.MCS.mcs_max_cardinality () in
    let props =
      if Flags.MCS.mcs_per_property ()
      then (
        let props = IvcMcs.mcs_initial_analysis in_sys param analyze ~max_mcs_cardinality sys in
        (* Print proved properties *)
        let pt = ModelElement.pp_print_no_solution in
        let xml = ModelElement.pp_print_no_solution_xml "mcs" in
        let json ~unknown fmt = Format.fprintf fmt "%t%a" Log.print_json_sep
          (ModelElement.pp_print_no_solution_json "mcs" ~unknown) in
        let aux prop =
          match prop.Property.prop_status with
          | PropInvariant _ ->
            if Flags.MCS.print_mcs_legacy ()
            then IvcMcs.pp_print_no_mcs_legacy prop sys
            else KEvent.log_result (pt ~unknown:false) (xml ~unknown:false) (json ~unknown:false) prop
          | PropFalse _ -> ()
          | _ -> (* Unknown *)
            if Flags.MCS.print_mcs_legacy ()
            then IvcMcs.pp_print_no_mcs_legacy prop sys
            else KEvent.log_result (pt ~unknown:true) (xml ~unknown:true) (json ~unknown:true) prop
        in
        List.iter aux (TransSys.get_real_properties sys) ;
        List.map (fun (p,sol) -> ([p], Some sol)) props
      )
      else [TransSys.get_real_properties sys, None]
    in
    let time = ref (Unix.gettimeofday ()) in
    
    let treat_props (props, initial_solution) =

      if List.length props > 0
      then begin
        let treat_mcs mcs =

          let ntime = Unix.gettimeofday () in
          let elapsed = ntime -. !time in
          time := ntime ;

          KEvent.log_with_tag L_warn Pretty.success_tag
            (Format.asprintf "%sMinimal Cut Set generated after %.3fs."
            (if not (IvcMcs.is_mcs_approx mcs) then "" else "Approximate ") elapsed) ;

          let mua = IvcMcs.complement_of_mcs in_sys sys mcs in

          if Flags.MCS.print_mcs_legacy ()
          then begin
            IvcMcs.pp_print_mcs_legacy in_sys param sys mcs mua
          end else begin

            let pt = ModelElement.pp_print_core_data in_sys param sys in
            let xml = ModelElement.pp_print_core_data_xml in_sys param sys in
            let json fmt = Format.fprintf fmt "%t%a" Log.print_json_sep
              (ModelElement.pp_print_core_data_json in_sys param sys) in

            if Flags.MCS.print_mcs ()
            then begin
              let (filtered_mcs,_) = IvcMcs.separate_mcs_by_category scope mcs in
              let cpd = IvcMcs.mcs_to_print_data in_sys sys "mcs" (Some elapsed) filtered_mcs in
              KEvent.log_result pt xml json cpd
            end ;

            if Flags.MCS.print_mcs_compl ()
            then begin
              let (filtered_mua,_) = IvcMcs.separate_mcs_by_category scope mua in
              let cpd = IvcMcs.mcs_to_print_data in_sys sys "mcs complement"
                (Some elapsed) filtered_mua in
              KEvent.log_result pt xml json cpd
            end
          end
        in

        let mcs_all = Flags.MCS.mcs_all () in
        let approx = Flags.MCS.mcs_approximate () in
        let (complete, res) = IvcMcs.mcs in_sys param analyze sys props
          ~initial_solution ~max_mcs_cardinality mcs_all approx treat_mcs in
        if mcs_all
        then (
          KEvent.log_with_tag L_note Pretty.note_tag
            (Format.asprintf "Number of MCS found%s: %n"
            (match props with [{prop_name}] -> " for property "^prop_name | _ -> "")
            (List.length res)) ;
          KEvent.log_result
            (fun fmt b -> if not b then Format.fprintf fmt "This enumeration might be incomplete (some MCS might be missing).")
            (fun fmt -> Format.fprintf fmt "<ModelSetEnumeration isComplete=\"%b\" />\n")
            (fun fmt -> Format.fprintf fmt "%t{\"objectType\":  \"modelSetEnumeration\", \"isComplete\": %b}" Log.print_json_sep)
            complete
        )
      end
    in
    List.iter treat_props props ;
    Ok ()
  )
  with
  | e -> error (
    fun fmt -> Format.fprintf fmt
      "An error occured:@ %s"
      (Printexc.to_string e)
  )


(** Minimal Cut Set computation *)
module RunMCS: PostAnalysis = struct
  let name = "mcs"
  let title = "minimal cut set"
  let is_active () = Flags.MCS.compute_mcs ()

  let run in_sys param analyze results =
    let top = (Analysis.info_of_param param).Analysis.top in
    last_result in_sys results top
    |> Res.chain (fun { Analysis.sys } ->
      run_mcs_post_analysis in_sys param analyze sys
    )
end

(* Input newest first. Keeps the newest entry per key, returns oldest first. *)
let dedupe_by_key items =
  let seen = Hashtbl.create 8 in
  List.filter
    (fun (k, _) ->
       if Hashtbl.mem seen k then false else (Hashtbl.add seen k () ; true))
    items
  |> List.rev

let analysis_kind = function
  | Analysis.ContractCheck _ -> "contract-check"
  | Analysis.First _ -> "first"
  | Analysis.Refinement _ -> "refinement"
  | _ -> "other"

let analysis_text ~kind ~abstract ~system ~invs =
  String.concat "\n"
    ( [ "(analysis";
        "(kind " ^ kind ^ ")";
        "(abstract" ^ String.concat "" (List.map (fun a -> " " ^ a) abstract) ^ ")";
        system ]
      @ invs
      @ [ ")" ] )

  

module CacheInvs = struct
  let name = "cacheinvs"
  let title = "cache invariants"
  let is_active () = Flags.cache_invs ()

  let sv_key sv = Format.asprintf "%a" StateVar.pp_print_state_var sv

  let pp_inv fmt inv =
    let svs = Term.state_vars_of_term inv |> StateVar.StateVarSet.elements in
    Format.fprintf fmt "(inv (%a) %a)"
      (pp_print_list
         (fun fmt sv ->
            (* The debug printer tells signed and unsigned machine
               integers apart (see [LoadInvs.type_text]) *)
            Format.fprintf fmt "(%s %a)" (sv_key sv)
              Type.pp_print_type_debug (StateVar.type_of_state_var sv))
         "@ ")
      svs
      NativeInput.pp_print_term inv

  (* Only one-state invariants are cached: a two-state one (offsets -1
     and 0) cannot be printed in the native format, and the loader adds
     candidates as one-state terms. *)
  let one_state inv =
    match Term.var_offsets_of_term inv with
    | Some lo, Some hi -> Numeral.equal lo hi
    | _ -> true

  let inv_line inv =
    NativeInput.strip_call_ids (Format.asprintf "%a" pp_inv inv)

  (* All the one-state invariants of [sys], unminimized. *)
  let all_invariants sys =
    TSys.get_invariants sys |> Invs.get_os |> Term.TermSet.elements

  (* Some property of [sys] is not proved: minimization would keep only what
     the proved ones need. *)
  let some_unproved sys =
    TSys.get_properties sys
    |> List.exists (fun p ->
        not (Property.is_candidate p)
        && (match p.Property.prop_status with
            | Property.PropInvariant _ -> false
            | _ -> true))

  (* The invariants to cache for [sys]: the minimized ones if every property
     is proved and minimization succeeds, all of them otherwise. *)
  let invariants_to_cache ~minimize sys =
    if not minimize || some_unproved sys then all_invariants sys
    else
      try snd (CertifChecker.minimize_invariants_with_calls sys None None) with
      | (TimeoutWall | Signal _) as e -> raise e
      | e ->
        let msg =
          match e with
          | CertifChecker.CouldNotProve err -> Format.asprintf "%t" err
          | e -> Printexc.to_string e
        in
        KEvent.log L_info
          "Could not minimize the invariants of one analysis of this node \
           (%s); caching all of them." msg ;
        all_invariants sys

  (* Writes the cache file of the node analyzed by [variants], a list of
     analyses of the node, newest first. With [~keep_others], sections of the
     current file for analyses not in [variants] are kept. A section with no
     invariant never replaces one with invariants. *)
  let write_node ~minimize ~keep_others scope variants =
    mk_dir (Flags.output_dir ()) ;
    let path = NativeInput.cache_file_of_scope scope in
    let old = LoadInvs.cached_sections path in
    let sections, failed =
      variants
      |> List.map (fun (param, sys) ->
          ((analysis_kind param, LoadInvs.abstraction_key param), sys))
      |> dedupe_by_key
      |> List.fold_left
        (fun (ok, bad) ((kind, abstract) as key, sys) ->
           try
             let invs =
               invariants_to_cache ~minimize sys |> List.filter one_state
             in
             let text =
               match invs, List.find_opt (fun (k, n, _) -> k = key && n > 0) old with
               | [], Some (_, _, text) -> text
               | _ ->
                 analysis_text ~kind ~abstract
                   ~system:(NativeInput.structural_form sys)
                   ~invs:(List.map inv_line invs)
             in
             ((key, text) :: ok, bad)
           with
           | (TimeoutWall | Signal _) as e -> raise e
           | e -> (ok, Printexc.to_string e :: bad))
        ([], [])
    in
    let sections = List.rev sections in
    let sections =
      if not keep_others then sections
      else
        List.filter_map
          (fun (k, _, text) ->
             if List.mem_assoc k sections then None else Some (k, text))
          old
        @ sections
    in
    List.iter
      (fun msg ->
         KEvent.log L_warn "Could not cache one analysis of this node:@ %s" msg)
      failed ;
    if sections <> [] then
      NativeInput.write_cache_file path (List.map snd sections)

  let run _in_sys param _ results =
    let top = (Analysis.info_of_param param).Analysis.top in
    let past = try Analysis.results_find top results with Not_found -> [] in
    match past with
    | [] -> Ok ()
    | newest :: _ ->
      if not (Flags.cache_invs ()) then Ok ()
      else (
        write_node ~minimize:true ~keep_others:false
          (TSys.scope_of_trans_sys newest.Analysis.sys)
          (List.map (fun r -> (r.Analysis.param, r.Analysis.sys)) past) ;
        Ok ())
end

module RunCacheInvs : PostAnalysis = CacheInvs

(* Called when the run stops at the wallclock timeout, before the
   post-analysis of the node being analyzed. Its analyses, the one running
   ([current]) and the finished ones in [results], are cached without
   minimization. *)
let cache_invariants_at_timeout current results =
  if Flags.cache_invs () then
    match current with
    | None -> ()
    | Some (param, sys) -> (
      try
        let top = (Analysis.info_of_param param).Analysis.top in
        let past =
          try Analysis.results_find top results with Not_found -> []
        in
        CacheInvs.write_node ~minimize:false ~keep_others:true
          (TSys.scope_of_trans_sys sys)
          ((param, sys)
           :: List.map (fun r -> (r.Analysis.param, r.Analysis.sys)) past) ;
        KEvent.log L_note
          "Timeout: cached the invariants found so far for %a, without \
           minimization."
          Scope.pp_print_scope_internal top
      with e ->
        KEvent.log L_warn "Could not cache invariants at timeout: %s"
          (Printexc.to_string e))

(** List of post-analysis modules. *)
let post_analysis = [
  (module RunInvPrint: PostAnalysis) ;
  (module RunIVC: PostAnalysis) ;
  (module RunCertif: PostAnalysis) ;
  (module RunSliceCertif: PostAnalysis) ;
  (module RunContractGen: PostAnalysis) ;
  (module RunTestGen: PostAnalysis) ;
  (module RunAssumptionGen: PostAnalysis) ;
  (module RunMCS: PostAnalysis) ;
  (module RunCacheInvs: PostAnalysis) ;
]

(** Runs the post-analysis things on a system and its results.

Stops analysis time count. *)
let run i_sys top analyze results =
  let log_exn e =
    match e with
    | Failure msg -> (
      KEvent.log L_fatal "Failure: %s" msg
    )
    | CertifChecker.CouldNotProve err -> (
      KEvent.log L_fatal "Caught CertifChecker.CouldNotProve in \
        post-analysis treatment: @[%t@]" err
    )
    | _ -> (
      KEvent.log L_fatal
        "Caught %s in post-analysis treatment."
        (Printexc.to_string e)
    )
  in
  Stat.record_time Stat.analysis_time ;
  let post () = Stat.unpause_time Stat.analysis_time in
  try (
    let param = (Analysis.results_last top results).Analysis.param in
    post_analysis |> List.iter (
      fun m ->
        let module Module = (val m: PostAnalysis) in
        if Module.is_active () then (
          KEvent.log_post_analysis_start Module.name Module.title ;
          (* KEvent.log_uncond "Running @{<b>%s@}." Module.title ; *)
          ( try
              ( match
                  Module.run
                    i_sys (Analysis.param_clone param) analyze results
                with
                | Ok () -> ()
                | Error err -> KEvent.log L_warn "@[<v>%t@]" err
              ) ;
              KEvent.log_post_analysis_end ()
            with
            | (TimeoutWall | Signal _) as e ->
              (* The timer fires only once: let the timeout stop the run *)
              KEvent.log_post_analysis_end () ;
              raise e
            | e ->
              (* Notify exception and move to next post-analysis *)
              log_exn e;
              KEvent.log_post_analysis_end () ;
          ) ;
          (* Kill all solvers just in case. *)
          SMTSolver.destroy_all ()
        )
    )
  ) with
  | (TimeoutWall | Signal _) as e ->
    post () ;
    SMTSolver.destroy_all () ;
    raise e
  | e -> ( log_exn e ) ;
  post () ;
  SMTSolver.destroy_all ()

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
