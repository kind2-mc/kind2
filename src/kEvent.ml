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

open Pretty
open Lib

module TSet = Term.TermSet
module SMap = Scope.Map
module NI = NodeId

include Log

(* Termination message received *)
exception Terminate

(* Indicates an [AnalysisStart] tag has been printed but [AnalysisStop] was
   not. *)
let analysis_start_not_closed = ref false



(* ********************************************************************** *)
(* Events passed on to callers                                            *)
(* ********************************************************************** *)


(* Warning issued if model reconstruction triggers a division by zero. *)
let div_by_zero_text prop_name = [
  "Division by zero detected in model reconstruction." ;
  Format.sprintf
    "Counterexample for property '%s' may be inconsistent."
    prop_name
]

(* Messages to be relayed between processes *)
type event =
  | Invariant of string list * Term.t * Certificate.t * bool
  | PropStatus of string * Property.prop_status
  | StepCex of string * Model.trace


(* Rebuild the hash-consed values of an event in the tables of the
   calling domain.

   Every domain has tables of its own, so a term another engine built
   is numbered for the tables of that engine and means nothing here:
   the tag it carries belongs to one of our terms, and comparing the
   two would silently answer about the wrong pair. Importing gives the
   value back in our own numbering, and is what the engines did with
   the messages they received when they were separate processes.

   Every event coming from another domain must go through this. *)

let import_event = function

  | Invariant (scope, term, (k, phi), two_state) ->
    Invariant
      (scope, Term.import term, (k, Term.import phi), two_state)

  | PropStatus (p, Property.PropInvariant (k, phi)) ->
    PropStatus (p, Property.PropInvariant (k, Term.import phi))

  | PropStatus (p, Property.PropFalse cex) ->
    PropStatus (p, Property.PropFalse (Model.import_trace cex))

  | StepCex (p, cex) -> StepCex (p, Model.import_trace cex)

  (* Nothing hash-consed to rebuild *)
  | PropStatus (_, (Property.PropUnknown | Property.PropKTrue _)) as e -> e


(* Pretty-print an event *)
let pp_print_event ppf = function 

  | Invariant (s, t, _, two_state) -> 
    Format.fprintf ppf "@[<hv>Invariant for %a%s@ %a@]"
      (pp_print_list Format.pp_print_string ".") s
      (if two_state then " (2-state)" else "")
      Term.pp_print_term t

  | PropStatus (p, Property.PropUnknown) -> 
    Format.fprintf ppf "@[<hv>Property %s is unknown@]" p 

  | PropStatus (p, Property.PropKTrue k) -> 
    Format.fprintf ppf "@[<hv>Property %s true for %d steps@]" p k

  | PropStatus (p, Property.PropInvariant (k, _)) -> 
    Format.fprintf ppf "@[<hv>Property %s invariant (%d-inductive)@]" p k

  | PropStatus (p, Property.PropFalse { Model.trace_vars = [] }) -> 
    Format.fprintf ppf "@[<hv>Property %s false@]" p

  | PropStatus (p, Property.PropFalse cex) ->
    Format.fprintf 
      ppf
      "@[<hv>Property %s false at step %d@]" 
      p
      ((Property.length_of_cex cex) - 1)

  | StepCex (p, cex) ->
    Format.fprintf 
      ppf
      "@[<hv>Step cex for property %s at step %d@]" 
      p
      (Property.length_of_cex cex)


(* Module as input to Messaging.Make functor

   Events are passed between domains by reference: terms and other
   hashconsed values are shared, so no serialization is needed. *)
module EventMessage =
struct

  type t = event

  (* Pretty-print a message *)
  let pp_print_message = pp_print_event

end

(* Instantiate messaging system with event messages *)
module EventMessaging = Messaging.Make (EventMessage)


(* ********************************************************************** *)
(* Initialization for the messaging system                                *)
(* ********************************************************************** *)


(* Module currently running. Domain-local: each engine domain runs a
   different module. *)
let this_module =
  Domain.DLS.new_key
    ~split_from_parent:(fun r -> ref !r)
    (fun () -> ref `Parser)

(* Set module currently running *)
let set_module mdl = Domain.DLS.get this_module := mdl

(* Get module currently running *)
let get_module () = !(Domain.DLS.get this_module)

(* Setup of the messaging system, created by the supervisor *)
type messaging_setup = EventMessaging.ctx

type mworker = EventMessaging.worker

(* Create the messaging system in the supervisor *)
let setup () = EventMessaging.init_im ()


(* Create and register the mailbox of an engine with the given
   identifier. Called in the supervisor, before the engine domain is
   spawned, so that no message sent from then on is missed. *)
let register_worker proc id msg_setup =
  EventMessaging.init_worker proc id msg_setup


(* Start messaging for a process. Called in the domain of the engine
   with the registration returned by [register_worker]. *)
let run_process mworker = EventMessaging.run_worker mworker


(* Unregister the mailbox of an engine from the supervisor: an engine
   that never ran because its domain could not be spawned, or one that
   outlived the analysis it belongs to *)
let unregister_worker mworker = EventMessaging.disconnect mworker


(* Send a termination message to the engine with the given identifier *)
let terminate_worker id = EventMessaging.send_term_message_to id


(* Start messaging for invariant manager *)
let run_im : messaging_setup -> unit = fun ctx -> EventMessaging.run_im ctx


(* ********************************************************************** *)
(* Received statistics                                                    *)
(* ********************************************************************** *)


(* Map of kind_module *)
module MdlMap = 
  Map.Make
    (struct 
      type t = kind_module 
          
      let compare m1 m2 = 
        compare (int_of_kind_module m1) (int_of_kind_module m2)
    end)


(* Association list of module to last statistics message *)
let last_stats = ref MdlMap.empty

(* Return last statistics in order *)
let all_stats () = 
  List.rev
    (MdlMap.fold
       (fun mdl stats accum -> (mdl, stats) :: accum)
       !last_stats
       [])
       

(* ********************************************************************** *)
(* Plain text output                                                      *)
(* ********************************************************************** *)
(* Pretty-print kind module for plain text output *)
let pp_print_kind_module_pt =
  pp_print_kind_module


(* Output message as plain text *)
let printf_pt level fmt =
  (ignore_or_fprintf level)
    !log_ppf ("%a @[<hov>" ^^ fmt ^^ "@]@.@.") tag_of_level level

(* Output with a tag *)
let tag_pt level tag str = 

  (ignore_or_fprintf level)
    !log_ppf
    ("@[<hov>%t %s@.@.")
    tag
    str

(* Output proved property as plain text *)
let proved_pt mdl level trans_sys k prop = 

  let property = TransSys.property_of_name trans_sys prop in
  (* Only output if status was unknown *)
  if 
    not (Property.prop_status_known (Property.get_prop_status property))
  then (
    let prop_type = match Property.get_prop_original_source property with 
      | Candidate { source = None ; _ } -> "Candidate property"
      | Candidate { source = Some (Generated _) ; _ } ->
        "Generated candidate property"
      | Generated _ -> "Generated property"
      | _ -> "Property"
    in
    let k_val = (function ppf -> match k with
      | None -> ()
      | Some k -> Format.fprintf ppf "for k=%d " k) in
    let kind = TransSys.get_prop_kind trans_sys prop in
    (match kind with
      | Property.Invariant ->
        (ignore_or_fprintf level)
        !log_ppf
        "@[<hov>%t %s @{<blue_b>%s@} is valid %tby %a after %.3fs.@.@."
        success_tag
        prop_type
        prop
        k_val
        pp_print_kind_module_pt mdl
        (Stat.get_float Stat.analysis_time)
      | Property.Reachable Some (From ts) -> 
        (ignore_or_fprintf level)
        !log_ppf
        ("@[<hov>%t %s @{<blue_b>%s@} is unreachable in %d steps or more %tby %a after %.3fs.@.@.")
        failure_tag
        prop_type
        prop
        ts
        k_val
        pp_print_kind_module_pt mdl
        (Stat.get_float Stat.analysis_time)
      | Property.Reachable Some (Within ts) -> 
        (ignore_or_fprintf level)
        !log_ppf
        "@[<hov>%t %s @{<blue_b>%s@} is unreachable in %d steps or less %tby %a after %.3fs.@.@."
        failure_tag
        prop_type
        prop
        ts
        k_val
        pp_print_kind_module_pt mdl
        (Stat.get_float Stat.analysis_time)
      | Property.Reachable Some (At ts) -> 
        (ignore_or_fprintf level)
        !log_ppf
        "@[<hov>%t %s @{<blue_b>%s@} is unreachable at step %d %tby %a after %.3fs.@.@."
        failure_tag
        prop_type
        prop
        ts
        k_val
        pp_print_kind_module_pt mdl
        (Stat.get_float Stat.analysis_time)
      | Property.Reachable Some (FromWithin (ts1, ts2)) -> 
        (ignore_or_fprintf level)
        !log_ppf
        "@[<hov>%t %s @{<blue_b>%s@} is unreachable between steps %d and %d %tby %a after %.3fs.@.@."
        failure_tag
        prop_type
        prop
        ts1
        ts2
        k_val
        pp_print_kind_module_pt mdl
        (Stat.get_float Stat.analysis_time)
      | Property.Reachable None -> 
        (ignore_or_fprintf level)
        !log_ppf
        "@[<hov>%t %s @{<blue_b>%s@} is unreachable %tby %a after %.3fs.@.@."
        failure_tag
        prop_type
        prop
        k_val
        pp_print_kind_module_pt mdl
        (Stat.get_float Stat.analysis_time)
    )
  )

let unknown_pt mdl level trans_sys prop = 
  (* Only ouptut if status was unknown *)
  if 
    not (Property.prop_status_known (TransSys.get_prop_status trans_sys prop))
  then 
    (ignore_or_fprintf level)
      !log_ppf
      ("@[<hov>%t %s @{<blue_b>%s@} is unknown by %a after %.3fs.@.@.")
      warning_tag
      (if TransSys.is_candidate trans_sys prop then
         "Candidate" else "Property")
      prop
      pp_print_kind_module_pt mdl
      (Stat.get_float Stat.analysis_time)


(* Atomic so that counterexample identifiers generated concurrently in
   different domains are distinct *)
let cex_id_counter =
  let last = Atomic.make 0 in
  (fun () -> Atomic.fetch_and_add last 1 + 1)


let slice_trans_sys_and_cex_to_property
  input_sys analysis trans_sys prop_name cex
=
  match prop_name with
  | Some prop_name -> (
    (* Get property by name *)
    let prop =
      TransSys.property_of_name trans_sys prop_name
    in
    let trans_sys, instances, cex, _, input_sys =
      InputSystem.slice_to_abstraction_and_property
        input_sys
        analysis
        trans_sys
        cex
        prop
    in
    trans_sys, instances, cex, input_sys
  )
  | None -> (
    trans_sys, [], cex,
    InputSystem.slice_to_abstraction
      input_sys
      analysis
      trans_sys
  )


(* Pretty-print a trace *)
(* Write [print] to a new file of the trace directory of the output
   directory, with the margin of [ppf], and return the path of the file *)
let dump_to_trace_file ppf print =
  let dirname =
    Filename.concat (Flags.output_dir ()) "trace"
  in
  (* Create directories if they don't exist. *)
  Flags.output_dir () |> mk_dir ; mk_dir dirname ;
  let path =
    let filename = Format.asprintf "%d.txt" (cex_id_counter ()) in
    Filename.concat dirname filename
  in
  let out_channel = open_out path in
  let fmt = Format.formatter_of_out_channel out_channel in
  Format.pp_set_margin fmt (Format.pp_get_margin ppf ());
  print fmt ;
  Format.pp_print_flush fmt ();
  close_out out_channel ;
  path

let dump_pt level title ppf print =
  let path = dump_to_trace_file ppf print in
  (ignore_or_fprintf level)
    !log_ppf
    ("@[<hov>%t %s written to '%s'@.")
    note_tag title path

let pp_print_trace_pt ?(title="Counterexample") ?(color="red")
  dump level input_sys analysis trans_sys prop_name disproved ppf
trace
= match trace.Model.trace_vars with
| [] -> ()
| _ -> (

  (* Slice trace and transitions system to property *)
  let trans_sys, _, trace, input_sys =
    slice_trans_sys_and_cex_to_property
      input_sys analysis trans_sys prop_name trace
  in

  let print_trace fmt = 
    Format.fprintf fmt
      "@{<%s>%s@}:@,  @[<v>%a@]"
      color
      title
      (InputSystem.pp_print_path_pt ?prop_name input_sys trans_sys disproved)
      (Model.path_of_trace trace);
  in

  if dump then (
    match prop_name with
    | Some prop_name -> (
      let path = dump_to_trace_file ppf print_trace in
      (ignore_or_fprintf level)
        !log_ppf
        ("@[<hov>%t %s of @{<blue_b>%s@} written to '%s'@.")
        note_tag title prop_name path
    )
    | None -> dump_pt level title ppf print_trace
  )
  else (
    print_trace ppf
  )
)


(* Output execution path without slicing *)
let pp_print_path_pt ?(full_contract = false) input_sys trans_sys ppf path = 
  (* Output path *)
  Format.fprintf ppf 
    "%a"
    (InputSystem.pp_print_path_pt ~full_contract input_sys trans_sys true)
    (Model.path_of_trace path)


(* Output execution path as plain text *)
let execution_path_pt level input_sys trans_sys path full_contract= 
  (ignore_or_fprintf level)
    !log_ppf 
    ("@[<v>@{<b>Execution@}:@,\
      %a@]@.")
    (pp_print_path_pt ~full_contract input_sys trans_sys) path


(* Output cex for a property as plain text *)
let cex_pt ?(wa_model=[]) mdl level input_sys analysis trans_sys prop cex disproved =

  (* Only ouptut if status was unknown *)
  if 

    not (Property.prop_status_known (TransSys.get_prop_status trans_sys prop))

  then (
    (* Reset division by zero indicator. *)
    Simplify.has_division_by_zero_happened () |> ignore ;

    (* Don't show counterexamples for candidates *)
    if TransSys.is_candidate trans_sys prop then begin
      if disproved then
        (ignore_or_fprintf level)
          !log_ppf 
          "@[<v>%t Candidate %s disproved by %a %tafter %.3fs.@]@.@."
          warning_tag
          prop
          pp_print_kind_module_pt mdl
          (function ppf -> match cex.Model.trace_vars with
             | [] -> ()
             | ((_, c) :: _) -> Format.fprintf ppf "for k=%d " (List.length c))
          (Stat.get_float Stat.analysis_time)
          (* (pp_print_counterexample_pt *)
          (*    (log_level_of_int (int_of_log_level level + 2)) *)
          (*    input_sys analysis trans_sys prop disproved) *)
          (* cex *)
    end
    else
      let kind = TransSys.get_prop_kind trans_sys prop in
      let title, color, print, dump =
        match kind with
        | Property.Invariant ->
          "Counterexample", "red",
          Flags.print_cex () || Flags.dump_cex (), Flags.dump_cex ()
        | Property.Reachable _ ->
          "Witness", "green",
          Flags.print_witness () || Flags.dump_witness (), Flags.dump_witness ()
      in
      (* Output cex. *)
      (ignore_or_fprintf level)
        !log_ppf 
      "@[<v>%t Property @{<blue_b>%s@} %s %tafter %.3fs.@,@,%t%t@]"
        (if disproved then (if kind = Property.Invariant then failure_tag else success_tag) else warning_tag)
        prop
        (
          match disproved, kind with
            | true, Property.Invariant ->
              Format.asprintf "is invalid by %a" pp_print_kind_module_pt mdl
            | false, Property.Invariant -> "has a step k-induction counterexample"
            | true, Property.Reachable Some (From ts) ->
              Format.asprintf "is reachable in %d steps or more by %a" 
              ts 
              pp_print_kind_module_pt mdl
            | true, Property.Reachable Some (Within ts) ->
              Format.asprintf "is reachable in %d steps or less by %a" 
              ts 
              pp_print_kind_module_pt mdl
            | true, Property.Reachable Some (At ts) ->
              Format.asprintf "is reachable at step %d by %a" 
              ts 
              pp_print_kind_module_pt mdl
            | true, Property.Reachable Some (FromWithin (ts1, ts2)) ->
              Format.asprintf "is reachable between steps %d and %d by %a" 
              ts1
              ts2
              pp_print_kind_module_pt mdl
            | true, Property.Reachable None ->
              Format.asprintf "is reachable by %a" 
              pp_print_kind_module_pt mdl
            | false, Property.Reachable _ -> "has a step k-induction witness"
        )
        (function ppf -> match cex.Model.trace_vars with
           | [] -> ()
         | ((_, c) :: _) ->
           (List.length c) - 1 |> Format.fprintf ppf "for k=%d ")
        (Stat.get_float Stat.analysis_time)
        (fun ppf ->
           let pp_sep ppf () = Format.fprintf ppf "@," in
           let pp_print_weak_assumptions color title assumps ppf =
             Format.fprintf ppf "@{<%s>%s weak assumptions:@}@,%a@," color title
              (Format.pp_print_list ~pp_sep (fun ppf (id, _) ->
                 Format.fprintf ppf "@{<blue_b>%s@}" id)) assumps

           in
           let sat, unsat = List.partition (fun (_,v) -> v) wa_model in
           let pp_print_unsatisfied_wa =
             pp_print_weak_assumptions "red" "Unsatisfied" unsat
           in
           let pp_print_satisfied_wa =
             pp_print_weak_assumptions "green" "Satisfied" sat
           in
           match sat, unsat with
           | [], [] -> ()
           | [], _ -> (
             Format.fprintf ppf "%t@," pp_print_unsatisfied_wa
           )
           | _, [] -> (
             Format.fprintf ppf "%t@," pp_print_satisfied_wa
           )
           | _, _ -> (
             Format.fprintf ppf "%t@,%t@,"
               pp_print_satisfied_wa pp_print_unsatisfied_wa
           )
        )
        (function ppf ->
          if print then
            Format.fprintf ppf "%a@."
              (pp_print_trace_pt
                ~title ~color dump
                level input_sys analysis trans_sys (Some prop) disproved)
              cex
        ) ;

    (* Output warning if division by zero happened in simplification. *)
    if Simplify.has_division_by_zero_happened () then
      div_by_zero_text prop
      |> printf_pt L_warn
        "@[<v>%a@]"
        (pp_print_list Format.pp_print_string "@,")

  ) else

    Debug.event "Status of property %s already known" prop

(* Output statistics section as plain text *)
let stat_pt mdl level stats =

  (ignore_or_fprintf level)
    !log_ppf 
    "@[<v>@{<b>Statistics for %a@}@,@,%a@]@."
    pp_print_kind_module mdl
    (pp_print_list
       (function ppf -> function (section, items) -> 
          Format.fprintf ppf "[%s]@,%a@," 
            section
            Stat.pp_print_snapshots items)
       "@,")
    stats

(*
(* Output statistics section as plain text *)
let progress_pt mdl level k =

  (ignore_or_fprintf level)
    !log_ppf 
    "@[<v>@{<b>Progress by %a@}: %d@]@."
    pp_print_kind_module mdl
    k
 *)
let pp_print_status_of_prop = (function ppf -> (function
                  | Property.PropUnknown, _ -> 
                    Format.fprintf ppf "@{<red>unknown@}"

                  | Property.PropKTrue n, Property.Invariant -> 
                    Format.fprintf ppf "@{<yellow>true up to %d steps@}" n

                  | Property.PropKTrue n, Property.Reachable _ -> 
                    Format.fprintf ppf "@{<yellow>unreachable up to %d steps@}" n

                  | Property.PropInvariant (n, _), Property.Invariant -> 
                    Format.fprintf ppf "@{<green_b>valid (k=%d)@}" n

                  | Property.PropInvariant (n, _), Property.Reachable Some (From ts) -> 
                    Format.fprintf ppf "@{<red_b>unreachable in %d steps or more (k=%d)@}" ts n

                  | Property.PropInvariant (n, _), Property.Reachable Some (Within ts) -> 
                    Format.fprintf ppf "@{<red_b>unreachable in %d steps or less (k=%d)@}" ts n

                  | Property.PropInvariant (n, _), Property.Reachable Some (At _) -> 
                    Format.fprintf ppf "@{<red_b>unreachable at step %d@}" n

                  | Property.PropInvariant (n, _), Property.Reachable Some (FromWithin (ts1, ts2)) -> 
                    Format.fprintf ppf "@{<red_b>unreachable between steps %d and %d (k=%d)@}" ts1 ts2 n

                  | Property.PropInvariant (n, _), Property.Reachable None -> 
                    Format.fprintf ppf "@{<red_b>unreachable (k=%d)@}" n 
          
                  | Property.PropFalse { Model.trace_vars = [] }, Property.Invariant -> 
                    Format.fprintf ppf "@{<red_b>invalid@}"

                  | Property.PropFalse { Model.trace_vars = [] }, Property.Reachable Some (From ts) -> 
                    Format.fprintf ppf "@{<green_b>reachable in %d steps or more@}" ts

                  | Property.PropFalse { Model.trace_vars = [] }, Property.Reachable Some (Within ts) -> 
                    Format.fprintf ppf "@{<green_b>reachable in %d steps or less@}" ts

                  | Property.PropFalse { Model.trace_vars = [] }, Property.Reachable Some (At ts) -> 
                    Format.fprintf ppf "@{<green_b>reachable at step %d@}" ts

                  | Property.PropFalse { Model.trace_vars = [] }, Property.Reachable Some (FromWithin (ts1, ts2)) -> 
                    Format.fprintf ppf "@{<green_b>reachable between steps %d and %d@}" ts1 ts2

                  | Property.PropFalse cex, Property.Invariant -> 
                    Format.fprintf 
                      ppf
                      "@{<red_b>invalid after %d steps@}"
                      ((Property.length_of_cex cex) - 1)

                  | Property.PropFalse cex, Property.Reachable None -> 
                    Format.fprintf 
                      ppf
                      "@{<green_b>reachable after %d steps@}"
                      ((Property.length_of_cex cex) - 1)
                  
                  | Property.PropFalse cex, Property.Reachable Some (From ts) -> 
                    Format.fprintf 
                      ppf
                      "@{<green_b>reachable in %d steps or more (at %d)@}"
                      ts
                      ((Property.length_of_cex cex) - 1)

                  | Property.PropFalse cex, Property.Reachable Some (Within ts) -> 
                    Format.fprintf 
                      ppf
                      "@{<green_b>reachable in %d steps or less (at %d)@}"
                      ts
                      ((Property.length_of_cex cex) - 1)

                  | Property.PropFalse _, Property.Reachable Some (At ts) -> 
                    Format.fprintf 
                      ppf
                      "@{<green_b>reachable at step %d@}"
                      ts

                  | Property.PropFalse cex, Property.Reachable Some (FromWithin (ts1, ts2)) -> 
                    Format.fprintf 
                      ppf
                      "@{<green_b>reachable between steps %d and %d (at %d)@}"
                      ts1
                      ts2
                      ((Property.length_of_cex cex) - 1)
                )
              )
          
let prop_status_pt level trans_sys prop_status_kind =

  let pp_property_block ppf (name, status, kind) =
    let property = TransSys.property_of_name trans_sys name in
    let sexpr =
      match property.prop_expr with
      | Some e -> e
      | None -> ""
    in
    let pp_expr ppf sexpr =
      if Log.get_show_props () && sexpr != "" then
        Format.fprintf ppf "@,@[<v 2>  %s@]@]@,"  sexpr
      else
        ()
    in
    Format.fprintf
      ppf
      "@[<v>@{<blue_b>%s@}: %a\
      %a"
      name
      pp_print_status_of_prop
      (status, kind)
      pp_expr sexpr
  in

  (ignore_or_fprintf level)
    !log_ppf
    "@[<v>%a@{<b>Summary of Properties@}:@,%a%a@,%a@]@."
    Pretty.print_line ()
    Pretty.print_line ()
    (pp_print_list pp_property_block "@,")
    prop_status_kind
    Pretty.print_double_line ()


(* ********************************************************************** *)
(* XML specific functions                                                 *)
(* ********************************************************************** *)

let prop_attributes_xml trans_sys prop_name =
  let prop = TransSys.property_of_name trans_sys prop_name in

  let pp_print_fname ppf fname =
    if fname = "" then () else
    Format.fprintf ppf " file=\"%s\"" (Lib.escape_xml_string fname)
  in

  let rec get_attributes = function
    | Property.PropAnnot pos ->
        let fname, lnum, cnum = file_row_col_of_pos pos in
        Format.asprintf " line=\"%d\" column=\"%d\" source=\"PropAnnot\"%a"
        lnum cnum pp_print_fname fname
    | Property.Generated (pos, _, _) -> (
        match pos with
        | None -> " source=\"Generated\"" 
        | Some pos ->
          let fname, lnum, cnum = file_row_col_of_pos pos in
          Format.asprintf " line=\"%d\" column=\"%d\" source=\"Generated\"%a"
            lnum cnum pp_print_fname fname
    )
    | Property.Candidate { source = None ; _ } -> ""
    | Property.Candidate { source = Some source ; _ } -> get_attributes source
    | Property.Instantiated (_, prop) -> get_attributes prop.Property.prop_source
    | Property.Assumption (pos, (scope, _)) ->
        let fname, lnum, cnum = file_row_col_of_pos pos in
        Format.asprintf " line=\"%d\" column=\"%d\" scope=\"%s\" source=\"Assumption\"%a"
          lnum cnum (Lib.escape_xml_string (String.concat "." scope)) pp_print_fname fname
    | Property.Guarantee (pos, scope) ->
        let fname, lnum, cnum = file_row_col_of_pos pos in
        Format.asprintf " line=\"%d\" column=\"%d\" scope=\"%s\" source=\"Guarantee\"%a"
          lnum cnum (Lib.escape_xml_string (String.concat "." scope)) pp_print_fname fname
    | Property.GuaranteeOneModeActive (pos, scope) ->
        let fname, lnum, cnum = file_row_col_of_pos pos in
        Format.asprintf " line=\"%d\" column=\"%d\" scope=\"%s\" source=\"OneModeActive\"%a"
          lnum cnum (Lib.escape_xml_string (String.concat "." scope)) pp_print_fname fname
    | Property.GuaranteeModeImplication (pos, scope) ->
        let fname, lnum, cnum = file_row_col_of_pos pos in
        Format.asprintf " line=\"%d\" column=\"%d\" scope=\"%s\" source=\"Ensure\"%a"
          lnum cnum (Lib.escape_xml_string (String.concat "." scope)) pp_print_fname fname
    | Property.NonVacuityCheck (pos, scope) ->
        let fname, lnum, cnum = file_row_col_of_pos pos in
        Format.asprintf " line=\"%d\" column=\"%d\" scope=\"%s\" source=\"NonVacuityCheck\"%a"
          lnum cnum (Lib.escape_xml_string (String.concat "." scope)) pp_print_fname fname
    | Property.TerminationCheck pos ->
        let fname, lnum, cnum = file_row_col_of_pos pos in
        Format.asprintf " line=\"%d\" column=\"%d\" source=\"Termination\"%a"
          lnum cnum pp_print_fname fname
  in

  " isCandidate=\"" ^ (string_of_bool (Property.is_candidate prop)) 
  ^ "\"" ^ get_attributes prop.Property.prop_source


(* Output proved property as XML *)
let proved_xml mdl level trans_sys k prop_name =

  let prop = TransSys.property_of_name trans_sys prop_name in
  (* Only ouptut if status was unknown *)
  if 

    not (Property.prop_status_known (Property.get_prop_status prop))

  then 

    let comment =
      match prop.Property.prop_source with
      | Property.GuaranteeOneModeActive (_, _) ->
        Some "contract modes are exhaustive"
      | _ -> None
    in

    (ignore_or_fprintf level)
      !log_ppf 
      ("@[<hv 2><Property name=\"%s\"%s>@,\
        <Runtime unit=\"sec\" timeout=\"false\">%.3f</Runtime>@,\
        %t\
        <Answer source=\"%a\"%t>%s</Answer>@;<0 -2>\
        </Property>@]@.")
      (Lib.escape_xml_string prop_name) 
      (prop_attributes_xml trans_sys prop_name)
      (Stat.get_float Stat.analysis_time)
      (function ppf -> match k with 
         | None -> () 
         | Some k -> Format.fprintf ppf "<K>%d</K>@," k)
      pp_print_kind_module_xml_src mdl
      (function ppf -> match comment with
         | None -> ()
         | Some msg -> Format.fprintf ppf " comment=\"%s\"" msg
      )
      (match prop.prop_kind with
      | Property.Invariant -> "valid"
      | Property.Reachable _ -> "unreachable"
    )


let unknown_xml mdl level trans_sys prop_name =

  let prop = TransSys.property_of_name trans_sys prop_name in
  (* Only ouptut if status was unknown *)
  if 
    not (Property.prop_status_known (Property.get_prop_status prop))
  then 
    (ignore_or_fprintf level)
      !log_ppf 
      ("@[<hv 2><Property name=\"%s\"%s>@,\
        <Runtime unit=\"sec\" timeout=\"true\">%.3f</Runtime>@,\
        <Answer source=\"%a\">unknown</Answer>@;<0 -2>\
        </Property>@]@.")
      (Lib.escape_xml_string prop_name) 
      (prop_attributes_xml trans_sys prop_name)
      (Stat.get_float Stat.analysis_time)
      pp_print_kind_module_xml_src mdl

(* Pretty-print a trace already sliced to the property *)
let pp_print_sliced_trace_xml
    ?(tag = "CounterExample") input_sys trans_sys prop_name disproved ppf trace
=
  Format.fprintf ppf
    "@[<hv 2>\ <%s>%a@]@,</%s>"
    tag
    (InputSystem.pp_print_path_xml ?prop_name input_sys trans_sys disproved)
    (Model.path_of_trace trace)
    tag

(* Pretty-print a trace

   The trace is sliced before anything is printed, so that a timeout
   during the slicing leaves the output of the caller as it was. *)
let pp_print_trace_xml
    ?tag
    input_sys
    analysis
    trans_sys
    prop_name
    disproved
    ppf
    trace =

  match trace.Model.trace_vars with

    | [] -> ()

    | _ ->
      (
        (* Slice trace and transitions system to property *)
        let trans_sys, _, trace, input_sys =
          slice_trans_sys_and_cex_to_property
            input_sys analysis trans_sys prop_name trace
        in
        pp_print_sliced_trace_xml
          ?tag input_sys trans_sys prop_name disproved ppf trace
      )


(* Output execution path without slicing *)
let pp_print_path_xml input_sys trans_sys ppf path = 

  (* Output path *)
  Format.fprintf ppf 
    "%a"
    (InputSystem.pp_print_path_xml input_sys trans_sys true)
    (Model.path_of_trace path)


(* Output execution path as XML *)
let execution_path_xml level input_sys trans_sys path = 

  (ignore_or_fprintf level)
    !log_ppf 
    ("@[<hv 2><Execution>@,\
      %a@;<0 -2>\
      </Execution>@]@.")
    (pp_print_path_xml input_sys trans_sys) path
  

(* Output disproved property as XML *)
let cex_xml
?(wa_model=[]) mdl level input_sys analysis trans_sys prop_name (
  cex : Model.trace
) disproved = 

  let prop = TransSys.property_of_name trans_sys prop_name in
  (* Only ouptut if status was unknown *)
  if 

    not (Property.prop_status_known (Property.get_prop_status prop))

  then (
    (* Reset division by zero indicator. *)
    Simplify.has_division_by_zero_happened () |> ignore ;

    let prop_kind = TransSys.get_prop_kind trans_sys prop_name in
    let answer =
      match mdl with
      | `IND -> "unknown"
      | _ -> (match prop_kind with
      | Property.Invariant -> "falsifiable"
      | Property.Reachable _ -> "reachable"
    )
    in

    let comment =
      match prop.Property.prop_source with
      | Property.GuaranteeOneModeActive (_, _) -> (
        match mdl with
        | `IND -> None
        | _ -> Some "contract has non-exhaustive modes"
      )
      | _ -> None
    in

    let tag =
      match prop_kind with
      | Property.Invariant -> "CounterExample"
      | Property.Reachable _ -> "Witness"
    in

    (* Slice trace and transition system to property before printing
       anything: a timeout during the slicing then prints nothing, and
       the property stays unknown. Nothing is sliced when the output is
       ignored. *)
    let sliced_cex =
      match cex.Model.trace_vars with
      | [] -> None
      | _ when not (output_on_level level) -> None
      | _ ->
        Some (
          slice_trans_sys_and_cex_to_property
            input_sys analysis trans_sys (Some prop_name) cex
        )
    in

    (* Output cex. *)
    (ignore_or_fprintf level)
      !log_ppf
      ("@[<hv 2><Property name=\"%s\"%s>@,\
        <Runtime unit=\"sec\" timeout=\"false\">%.3f</Runtime>@,\
        %t\
        <Answer source=\"%a\"%t>%s</Answer>@,\
        %t\
        %a@;<0 -2>\
        </Property>@]@.") 
      (Lib.escape_xml_string prop_name) 
      (prop_attributes_xml trans_sys prop_name)
      (Stat.get_float Stat.analysis_time)
      (function ppf -> match cex.Model.trace_vars with 
         | [] -> () 
         | _ ->
          (Property.length_of_cex cex) - 1 |> Format.fprintf ppf "<K>%d</K>@,")
      pp_print_kind_module_xml_src mdl
      (function ppf -> match comment with
         | None -> ()
         | Some msg -> Format.fprintf ppf " comment=\"%s\"" msg
      )
      answer
      (function ppf -> match wa_model with
         | [] -> ()
         | _ -> (
           let pp_sep ppf () = Format.fprintf ppf "@," in
           Format.fprintf ppf "@[<hv 2><WeakAssumptions>@,%a@]@,</WeakAssumptions>@,"
             (Format.pp_print_list ~pp_sep (fun ppf (id, vl) ->
                Format.fprintf ppf "<WeakAssumption name=\"%s\" satisfied=\"%b\" />" id vl))
             wa_model
         )
      )
      (fun ppf -> function
         | None -> ()
         | Some (trans_sys', _, cex', input_sys') -> (
           try
             pp_print_sliced_trace_xml
               ~tag input_sys' trans_sys' (Some prop_name) disproved ppf cex'
           with TimeoutWall -> (
             Format.fprintf ppf "@]@,</%s>@;<0 -2></Property>@]@." tag ;
             raise TimeoutWall
           )
         )
      )
      sliced_cex ;

    (* Output warning if division by zero happened in simplification. *)
    if Simplify.has_division_by_zero_happened () then
      div_by_zero_text prop_name
      |> printf_xml mdl L_warn
        "@[<v>%a@]"
        (pp_print_list Format.pp_print_string "@,")
  )
  

(* Output statistics section as XML *)
let stat_xml mdl level stats =

  (ignore_or_fprintf level)
    !log_ppf
    "@[<hv 2><Stat source=\"%a\">@,%a@;<0 -2></Stat>@]@."
    pp_print_kind_module_xml_src mdl
    (pp_print_list
       (function ppf -> function (section, items) ->
          Format.fprintf ppf 
            "@[<hv 2><Section>@,<name>%s</name>@,%a@;<0 -2></Section>@]"
            section
            Stat.pp_print_snapshots_xml items)
       "@,")
    stats


(* Output progress as XML *)
let progress_xml mdl level k =

  (ignore_or_fprintf level)
    !log_ppf
    "@[<hv 2><Progress source=\"%a\">%d@;<0 -2></Progress>@]@."
    pp_print_kind_module_xml_src mdl
    k

(* Pretty-print a list of properties and their status *)
let prop_status_xml level trans_sys prop_status_kind =
  (* Filter unknown properties. *)
  prop_status_kind
  |> List.filter (fun (_, status, _) ->
    not (Property.prop_status_known status)
  ) |> (ignore_or_fprintf level)
    !log_ppf
    "@[<v>%a@]@."
    (pp_print_list 
       (fun ppf ((p, s, k)) -> 

            Format.fprintf 
              ppf
              "@[<hv 2><Property name=\"%s\"%s>@,\
               @[<hv 2><Answer>@,%a@;<0 -2></Answer>@]@,\
               %a@,\
               @;<0 -2></Property>@]"
              (Lib.escape_xml_string p) 
              (prop_attributes_xml trans_sys p)
              (function ppf -> function 
                 | Property.PropUnknown
                 | Property.PropKTrue _ -> Format.fprintf ppf "unknown"
                 | Property.PropInvariant _ when k = Property.Invariant -> Format.fprintf ppf "valid"
                 | Property.PropInvariant _ -> Format.fprintf ppf "unreachable"
                 | Property.PropFalse { Model.trace_vars = [] } 
                 | Property.PropFalse _ when k = Property.Invariant -> Format.fprintf ppf "falsifiable"
                 | Property.PropFalse _ -> Format.fprintf ppf "reachable")
              s
              (function ppf -> function
                 | Property.PropUnknown
                 | Property.PropInvariant _
                 | Property.PropFalse { Model.trace_vars = [] } -> ()
                 | Property.PropKTrue n when k = Property.Invariant -> 
                   Format.fprintf 
                     ppf 
                     "@,@[<hv 2><TrueFor>@,%d@;<0 -2></TrueFor>@]"
                     n
                 | Property.PropKTrue n -> 
                   Format.fprintf 
                     ppf 
                     "@,@[<hv 2><UnreachableFor>@,%d@;<0 -2></UnreachableFor>@]"
                     n
                 | Property.PropFalse cex when k = Property.Invariant -> 
                   Format.fprintf 
                     ppf 
                     "@,@[<hv 2><FalseAt>@,%d@;<0 -2></FalseAt>@]"
                     ((Property.length_of_cex cex) - 1)
                 | Property.PropFalse cex -> 
                   Format.fprintf 
                   ppf 
                   "@,@[<hv 2><ReachableAt>@,%d@;<0 -2></ReachableAt>@]"
                   ((Property.length_of_cex cex) - 1))
              s)
       "@,")



(* ********************************************************************** *)
(* JSON specific functions                                                *)
(* ********************************************************************** *)

let pp_print_list_attrib pp ppf = function
  | [] -> Format.fprintf ppf " []"
  | lst -> Format.fprintf ppf
    "@,[@[<v 1>@,%a@]@,]" (pp_print_list pp ",@,") lst


let prop_attributes_json ppf trans_sys prop_name =
  let prop = TransSys.property_of_name trans_sys prop_name in

  let pp_print_fname ppf fname =
    if fname = "" then () else
    Format.fprintf ppf "\"file\" : \"%s\",@," (Lib.escape_json_string fname)
  in

  let print_attributes pos scope source =
    let fname, lnum, cnum = file_row_col_of_pos pos in
    Format.fprintf ppf
      "\"scope\" : \"%s\",@,%a\"line\" : %d,@,\"column\" : %d,@,\"source\" : \"%s\",@,"
      (Lib.escape_json_string (String.concat "." scope))
      pp_print_fname fname lnum cnum source
  in

  let rec get_attributes = function
    | Property.PropAnnot pos ->
        let fname, lnum, cnum = file_row_col_of_pos pos in
        Format.fprintf ppf
          "%a\"line\" : %d,@,\"column\" : %d,@,\"source\" : \"PropAnnot\",@,"
          pp_print_fname fname lnum cnum
    | Property.Instantiated (_, prop) ->
        get_attributes prop.Property.prop_source
    | Property.Assumption (pos, (scope, _)) -> print_attributes pos scope "Assumption"
    | Property.Guarantee (pos, scope) -> print_attributes pos scope "Guarantee"
    | Property.GuaranteeOneModeActive (pos, scope) -> print_attributes pos scope "OneModeActive"
    | Property.GuaranteeModeImplication (pos, scope) -> print_attributes pos scope "Ensure"
    | Property.NonVacuityCheck (pos, scope) -> print_attributes pos scope "NonVacuityCheck"
    | Property.Generated (pos, _, _) -> (
        match pos with
        | None -> Format.fprintf ppf "\"source\" : \"Generated\",@,"
        | Some pos ->
          let fname, lnum, cnum = file_row_col_of_pos pos in
          Format.fprintf ppf
            "%a\"line\" : %d,@,\"column\" : %d,@,\"source\" : \"Generated\",@,"
            pp_print_fname fname lnum cnum
    )
    | Property.Candidate { source = None ; _ } -> ()
    | Property.Candidate { source = Some source ; _ } -> get_attributes source
    | Property.TerminationCheck pos ->
        let fname, lnum, cnum = file_row_col_of_pos pos in
        Format.fprintf ppf
          "%a\"line\" : %d,@,\"column\" : %d,@,\"source\" : \"Termination\",@,"
          pp_print_fname fname lnum cnum
  in

  Format.fprintf ppf "\"isCandidate\" : %b,@,"
      (Property.is_candidate prop);
  (match prop.Property.prop_expr with 
  | Some expr -> 
  Format.fprintf ppf "\"expr\" : \"%s\",@,"
      (Lib.escape_json_string expr)
  | None -> ());
  get_attributes prop.Property.prop_source


(* Output proved property as JSON *)
let proved_json mdl level trans_sys k prop =

  (* Only ouptut if status was unknown *)
  if

    not (Property.prop_status_known (TransSys.get_prop_status trans_sys prop))

  then
    let kind = TransSys.get_prop_kind trans_sys prop in
    (ignore_or_fprintf level)
      !log_ppf
      "%t{@[<v 1>@,\
        \"objectType\" : \"property\",@,\
        \"name\" : \"%s\",@,\
        %t\
        \"runtime\" : {\
          \"unit\" : \"sec\", \
          \"timeout\" : false, \
          \"value\" : %.3f\
        },@,\
        %t\
        \"answer\" : {\
          \"source\" : \"%s\", \
          \"value\" : \"%s\"\
        }\
        @]@.}@.\
      "
      Log.print_json_sep
      (Lib.escape_json_string prop)
      (function ppf -> prop_attributes_json ppf trans_sys prop)
      (Stat.get_float Stat.analysis_time)
      (function ppf -> match k with
         | None -> ()
         | Some k -> Format.fprintf ppf "\"k\" : %d,@," k)
      (short_name_of_kind_module mdl)
      (match kind with
        | Property.Invariant -> "valid"
        | Property.Reachable _ -> "unreachable"
      )


let unknown_json mdl level trans_sys prop =

  (* Only ouptut if status was unknown *)
  if
    not (Property.prop_status_known (TransSys.get_prop_status trans_sys prop))
  then
    (ignore_or_fprintf level)
      !log_ppf
      "%t{@[<v 1>@,\
        \"objectType\" : \"property\",@,\
        \"name\" : \"%s\",@,\
        %t\
        \"runtime\" : {\
          \"unit\" : \"sec\", \
          \"timeout\" : true, \
          \"value\" : %.3f\
        },@,\
        \"answer\" : {\
          \"source\" : \"%s\", \
          \"value\" : \"unknown\"\
        }\
        @]@.}@.\
      "
      Log.print_json_sep
      (Lib.escape_json_string prop)
      (function ppf -> prop_attributes_json ppf trans_sys prop)
      (Stat.get_float Stat.analysis_time)
      (short_name_of_kind_module mdl)

(* Pretty-print a counterexample already sliced to the property *)
let pp_print_sliced_trace_json
    ?(object_name = "counterExample")
    input_sys trans_sys prop_name disproved ppf trace
=
  Format.fprintf ppf
    "\"%s\" :%a"
    object_name
    (InputSystem.pp_print_path_json ?prop_name input_sys trans_sys disproved)
    (Model.path_of_trace trace)

(* Pretty-print a counterexample

   The trace is sliced before anything is printed, so that a timeout
   during the slicing leaves the output of the caller as it was. *)
let pp_print_trace_json
    ?object_name
    input_sys
    analysis
    trans_sys
    prop_name
    disproved
    ppf
    trace =

  match trace.Model.trace_vars with

    | [] -> ()

    | _ ->
      (
        (* Slice trace and transitions system to property *)
        let trans_sys, _, trace, input_sys =
          slice_trans_sys_and_cex_to_property
            input_sys analysis trans_sys prop_name trace
        in
        pp_print_sliced_trace_json
          ?object_name input_sys trans_sys prop_name disproved ppf trace
      )


(* Output disproved property as JSON *)
let cex_json ?(wa_model=[]) mdl level input_sys analysis trans_sys prop cex disproved =

  (* Only output if status was unknown *)
  if

    not (Property.prop_status_known (TransSys.get_prop_status trans_sys prop))

  then (
    (* Reset division by zero indicator. *)
    Simplify.has_division_by_zero_happened () |> ignore ;
    let kind = TransSys.get_prop_kind trans_sys prop in
    let answer =
      match mdl with
      | `IND -> "unknown"
      | _ -> (match kind with
        | Property.Invariant -> "falsifiable"
        | Property.Reachable _ -> "reachable"
      )
    in

    let object_name =
      match kind with
      | Property.Invariant -> "counterExample"
      | Property.Reachable _ -> "witness"
    in

    (* Slice trace and transition system to property before printing
       anything: a timeout during the slicing then prints nothing, and
       the property stays unknown. Nothing is sliced when the output is
       ignored. *)
    let sliced_cex =
      match cex.Model.trace_vars with
      | [] -> None
      | _ when not (output_on_level level) -> None
      | _ ->
        Some (
          slice_trans_sys_and_cex_to_property
            input_sys analysis trans_sys (Some prop) cex
        )
    in

    (* Output cex. *)
    (ignore_or_fprintf level)
      !log_ppf
      "%t{@[<v 1>@,\
        \"objectType\" : \"property\",@,\
        \"name\" : \"%s\",@,\
        %t\
        \"runtime\" : {\
          \"unit\" : \"sec\", \
          \"timeout\" : false, \
          \"value\" : %.3f\
        },@,\
        %t\
        \"answer\" : {\
          \"source\" : \"%s\", \
          \"value\" : \"%s\"\
        },@,\
        %t\
        %a\
        @]@.}@.\
      "
      Log.print_json_sep
      (Lib.escape_json_string prop)
      (function ppf -> prop_attributes_json ppf trans_sys prop)
      (Stat.get_float Stat.analysis_time)
      (function ppf -> match cex.Model.trace_vars with
         | [] -> ()
         | _ -> let k = (Property.length_of_cex cex) - 1 in
           Format.fprintf ppf "\"k\" : %d,@," k)
      (short_name_of_kind_module mdl) answer
      (function ppf -> match wa_model with
         | [] -> ()
         | _ -> (
           let pp_sep ppf () = Format.fprintf ppf ",@," in
           Format.fprintf ppf "\"weakAssumptions\" : @,[@[<v 1>@,%a@]@,],@,"
             (Format.pp_print_list ~pp_sep (fun ppf (id, vl) ->
                Format.fprintf ppf
                   "{@[<v 1>@,\
                    \"name\" : \"%s\",@,\
                    \"satisfied\" : \"%b\"\
                    @]@,}\
                   "
                   id vl)
             )
             wa_model
         )
      )
      (fun ppf -> function
         | None -> ()
         | Some (trans_sys', _, cex', input_sys') -> (
           try
             pp_print_sliced_trace_json
               ~object_name input_sys' trans_sys' (Some prop) disproved ppf cex'
           with TimeoutWall -> (
             Format.fprintf ppf " []@.}@.";
             raise TimeoutWall
           )
         )
      )
      sliced_cex
      ;

    (* Output warning if division by zero happened in simplification. *)
    if Simplify.has_division_by_zero_happened () then
      div_by_zero_text prop
      |> printf_json mdl L_warn
        "@[<v>%a@]"
        (pp_print_list Format.pp_print_string "@,")
  )


(* Output execution path without slicing as JSON *)
let execution_path_json level input_sys trans_sys path=

  (ignore_or_fprintf level)
    !log_ppf
    "%t{@[<v 1>@,\
        \"objectType\" : \"execution\",@,\
        \"trace\" :%a\
       @]@.}@.\
    "
    Log.print_json_sep
    (InputSystem.pp_print_path_json input_sys trans_sys true)
    (Model.path_of_trace path)


(* Pretty-print a list of properties and their status *)
let prop_status_json level trans_sys prop_status_kind =

  (* Filter unknown properties. *)
  let unknown_props = prop_status_kind
    |> List.filter (fun (_, status, _) ->
      not (Property.prop_status_known status)
    )
  in

  if unknown_props <> [] then (
    (ignore_or_fprintf level)
      !log_ppf
      "@[<v>%a@]@."
      (pp_print_list
         (fun ppf ((p, s, k)) ->
           Format.fprintf
             ppf
             "%t{@[<v 1>@,\
               \"objectType\" : \"property\",@,\
               \"name\" : \"%s\",@,\
               %t\
               %t\
               \"answer\" : {\
                 \"value\" : \"unknown\"\
               }\
               @]@.}\
             "
             Log.print_json_sep
             (Lib.escape_json_string p)
             (function ppf -> prop_attributes_json ppf trans_sys p)
             (function ppf -> match s with
                | Property.PropKTrue n when k = Property.Invariant ->
                  Format.fprintf ppf "\"trueFor\" : %d,@," n
                | Property.PropKTrue n ->
                  Format.fprintf ppf "\"unreachableFor\" : %d,@," n
                | Property.PropFalse cex when k = Property.Invariant -> 
                  Format.fprintf ppf "\"falseAt\" : %d,@," ((Property.length_of_cex cex) - 1)
                | Property.PropFalse cex ->
                  Format.fprintf ppf "\"reachableAt\" : %d,@," ((Property.length_of_cex cex) - 1)
                | _ -> ()
             )
         )
       "@,")
       unknown_props
  )


(* Output statistics section as JSON *)
let stat_json mdl level stats =

  (ignore_or_fprintf level)
    !log_ppf
    "%t{@[<v 1>@,\
        \"objectType\" : \"stat\",@,\
        \"source\" : \"%s\",@,\
        \"sections\" :%a\
      @]@.}@.\
    "
    Log.print_json_sep
    (short_name_of_kind_module mdl)
    (pp_print_list_attrib (fun ppf (section, items) ->
      Format.fprintf ppf
        "{@[<v 1>@,\
         \"name\" : \"%s\",@,\
         \"items\" :%a\
         @]@,}\
        "
        section Stat.pp_print_snapshots_json items
      )
    )
    stats


(* Output progress as JSON *)
let progress_json mdl level k =

  (ignore_or_fprintf level)
    !log_ppf
    "%t{@[<v 1>@,\
        \"objectType\" : \"progress\",@,\
        \"source\" : \"%s\",@,\
        \"k\" : %d\
      @]@.}@.\
    "
    Log.print_json_sep
    (short_name_of_kind_module mdl) k



(* ********************************************************************** *)
(* Relay output to invariant manager                                      *)
(* ********************************************************************** *)


(* Send an event to the log *)
let [@ocaml.warning "-27"] log (mdl : kind_module) (lvl : log_level) (msg : string) = 

  try 

    (* Send log event message *)
    EventMessaging.send_output_message 
      (EventMessaging.Log (int_of_log_level lvl, msg))

  (* Don't fail if not initialized *) 
  with Messaging.NotInitialized -> ()


(* Send message to invariant manager *)
let printf_relay mdl level fmt =

  (* Format the message into a fresh buffer: [Format.str_formatter]
     belongs to the initial domain and engines relay messages
     concurrently from their own domains *)
  let buf = Buffer.create 80 in
  let ppf = Format.formatter_of_buffer buf in

  (ignore_or_kfprintf level)
    (function ppf ->

      Format.pp_print_flush ppf () ;

      if output_on_level level then log mdl level (Buffer.contents buf))

    ppf
    fmt


(* (\* Relay log messages to invariant manager *\) *)
(* let set_relay_log () = Log.set_relay_log printf_relay *)


module ELog = Log.Make (struct let printf_relay = printf_relay end)
include ELog


(* ********************************************************************** *)
(* Specialized logging functions                                          *)
(* ********************************************************************** *)

(* Whether the outcome of a property is kept out of the output. That of a
   candidate Kind 2 generated for itself is, in every format: it is only
   there to help prove the other properties, and its failure is reported
   through them (a violated assumption is a property of its own). Nothing is
   looked up in relay mode, where nothing is written either: the property may
   be unknown to the system there (a step counterexample is relayed without
   a handler for that case). *)
let silenced trans_sys prop =
  get_log_format () <> F_relay
  && not (TransSys.property_of_name trans_sys prop |> Property.is_reported)

(* Log a message with source and log level *)
let log_proved mdl level trans_sys k prop =
  if not (silenced trans_sys prop) then (
    match get_log_format () with 
    | F_pt -> proved_pt mdl level trans_sys k prop
    | F_xml -> proved_xml mdl level trans_sys k prop
    | F_ijson
    | F_json -> proved_json mdl level trans_sys k prop
    | F_relay -> ()
  )

let log_unknown mdl level trans_sys prop =
  if not (silenced trans_sys prop) then (
    match get_log_format () with 
    | F_pt -> unknown_pt mdl level trans_sys prop
    | F_xml -> unknown_xml mdl level trans_sys prop
    | F_ijson
    | F_json -> unknown_json mdl level trans_sys prop
    | F_relay -> ()
  )

(* Log a message with a tag, only in the plain text output *)
let log_with_tag level tag str =
  match get_log_format () with 
    | F_pt -> tag_pt level tag str
    | F_xml -> ()
    | F_ijson -> ()
    | F_json -> ()
    | F_relay -> ()

(* Log a message with source and log level *)
let log_cex ?(wa_model=[]) disproved mdl level input_sys analysis trans_sys prop cex =
  if not (silenced trans_sys prop) then (
    match get_log_format () with 
    | F_pt ->
      cex_pt ~wa_model mdl level input_sys analysis trans_sys prop cex disproved
    | F_xml ->
      cex_xml ~wa_model mdl level input_sys analysis trans_sys prop cex disproved
    | F_json
    | F_ijson ->
      cex_json ~wa_model mdl level input_sys analysis trans_sys prop cex disproved
    | F_relay -> ()
  )

(* Log a message with source and log level *)
let log_disproved mdl level input_sys analysis trans_sys prop cex =
  log_cex true mdl level input_sys analysis trans_sys prop cex

(* Log a step counterexample. *)
let log_step_cex mdl level input_sys analysis trans_sys prop cex =
  log_cex false mdl level input_sys analysis trans_sys prop cex


(* Log an exection path *)
let log_execution_path level input_sys full_contract trans_sys path  =

  (match get_log_format () with 
    | F_pt -> execution_path_pt level input_sys trans_sys path full_contract
    | F_xml -> execution_path_xml level input_sys trans_sys path
    | F_ijson
    | F_json -> execution_path_json level input_sys trans_sys path
    | F_relay -> ())


(* Output summary of status of properties *)
let log_prop_status level trans_sys prop_status_kind =
  match get_log_format () with 
    | F_pt -> prop_status_pt level trans_sys prop_status_kind
    | F_xml -> prop_status_xml level trans_sys prop_status_kind
    | F_ijson
    | F_json -> prop_status_json level trans_sys prop_status_kind
    | F_relay -> ()


(* Output statistics of a section of a source *)
let log_stat mdl level stats =

  match get_log_format () with 
    | F_pt -> stat_pt mdl level stats
    | F_xml -> stat_xml mdl level stats
    | F_json
    | F_ijson -> stat_json mdl level stats
    | F_relay -> ()
  

(* Output progress indicator of a source *)
let log_progress mdl level k = 
  match get_log_format () with 
    | F_pt -> ()
    | F_xml -> progress_xml mdl level k
    | F_ijson
    | F_json -> progress_json mdl level k
    | F_relay -> ()
  

let pp_print_user_node_name in_sys ppf scope = 
  match InputSystem.get_lustre_node in_sys scope with
  | Some { LustreNode.node_id; } -> 
    NI.pp_print_node_id_user_name ppf node_id
  | None -> Scope.pp_print_scope_internal ppf scope

(* A user-facing node name, escaped for the format it is written into. The
   name of a monomorphized node carries its type arguments in angle
   brackets, which an XML attribute value may not hold raw. *)
let pp_print_node_id_escaped escape ppf node_id =
  Format.pp_print_string ppf
    (escape (string_of_t NI.pp_print_node_id_user_name node_id))

let pp_print_node_id_xml ppf = pp_print_node_id_escaped escape_xml_string ppf
let pp_print_node_id_json ppf = pp_print_node_id_escaped escape_json_string ppf

let pp_print_hstring_escaped escape ppf hs =
  Format.pp_print_string ppf (escape (HString.string_of_hstring hs))

let pp_print_hstring_xml ppf = pp_print_hstring_escaped escape_xml_string ppf
let pp_print_hstring_json ppf = pp_print_hstring_escaped escape_json_string ppf

(* Logs the end of a run. *)
let log_run_end in_sys results =
  match get_log_format () with
  | F_pt ->
    (* Printing a short, human readable version of all the results. *)
    if Flags.Contracts.compositional () then
      Format.fprintf !log_ppf
        "@{<b>%a@}@{<b>Analysis breakdown, total runtime %.3fs seconds@}:@   \
          @[<v>%a@]@.@.\
        "
        Pretty.print_line ()
        (Stat.get_float Stat.total_time)
        (pp_print_list (Analysis.pp_print_result_quiet (pp_print_user_node_name in_sys)) "@ ") (
          results
          |> if Flags.modular () then List.filter (
            fun { Analysis.sys } ->
              (TransSys.get_split_properties sys) <> ([], [], [])
          ) else identity
        )

  | F_xml -> ()

  | F_json 
  | F_ijson -> ()

  | F_relay -> failwith "can only be called by supervisor"

let split_abstract_and_concrete_systems info =
  Scope.Map.fold (fun sys is_abstract (a,c) ->
    if is_abstract then sys :: a, c else a, sys :: c
  ) info.Analysis.abstraction_map ([],[])


let number_of_subsystem_assumptions info =
  info.Analysis.assumptions
  |> Analysis.assumptions_fold (fun map key _ ->
    let cpt = try (Scope.Map.find key map) + 1 with Not_found -> 1 in
    Scope.Map.add key cpt map
  ) Scope.Map.empty
  |> Scope.Map.bindings

let log_contractck_analysis_start in_sys scope =
  let node_id = InputSystem.get_node_id in_sys scope in
  if Flags.log_level () <> L_off then (
    match get_log_format () with
    | F_pt -> (
      Format.fprintf !log_ppf "\
        @.%a@{<b>Checking@} %s @{<blue>%a@}@.@."
        Pretty.print_double_line ()
        (match (NI.get_node_type node_id) with 
        | Environment -> "environment of"
        | Contract -> "contract of"
        | Type -> "type"
        | Component ->
          if InputSystem.is_lemma in_sys scope then "contract of lemma"
          else "contract of imported node"
        | Any -> "'any' operator"
        | TypeAscription -> "type ascription operator"
        | FreeConstant -> "global constant"
        | DefinedConstant -> "global constant"
        | ClockedExpr -> "clocked expression"
        | Restarted -> "restart"
        | Matched -> "match expression"
        | Choose -> "'choose' operator")
        NI.pp_print_node_id_user_name node_id
    )
    | F_xml -> (
      Format.fprintf !log_ppf "@.@.\
          <AnalysisStart \
            top=\"%a\" \
            context=\"%s\" \
          />@.@.\
        "
        pp_print_node_id_xml node_id
        (match (NI.get_node_type node_id) with 
        | Environment -> "environment"
        | Type -> "type"
        | Contract | Component -> "contract"
        | Any -> "'any' operator"
        | TypeAscription -> "type ascription operator"
        | DefinedConstant -> "global constant"
        | FreeConstant -> "global constant"
        | ClockedExpr -> "clocked expression"
        | Restarted -> "restart"
        | Matched -> "match expression"
        | Choose -> "'choose' operator");
      analysis_start_not_closed := true
    )
    | F_ijson
    | F_json -> (
      Format.fprintf !log_ppf "\
          %t{@[<v 1>@,\
          \"objectType\" : \"analysisStart\",@,\
          \"top\" : \"%a\",@,\
          \"context\" : \"%s\"\
          @]@.}@.\
        "
        Log.print_json_sep
        pp_print_node_id_json node_id
        (match (NI.get_node_type node_id) with 
        | Environment -> "environment"
        | Type -> "type"
        | Contract | Component -> "contract"
        | Any -> "'any' operator"
        | TypeAscription -> "type ascription operator"
        | DefinedConstant -> "global constant"
        | FreeConstant -> "global constant"
        | ClockedExpr -> "clocked expression"
        | Restarted -> "restart"
        | Matched -> "match expression"
        | Choose -> "'choose' operator");
      analysis_start_not_closed := true

    )
    | F_relay -> failwith "can only be called by supervisor"
  )

(* Logs the start of an analysis. *)
let log_analysis_start in_sys sys param =
  if Flags.log_level () <> L_off then begin
    let param = Analysis.shrink_param_to_sys param sys in
    let info = Analysis.info_of_param param in
    let node_id = InputSystem.get_node_id in_sys info.Analysis.top in
    match get_log_format () with
    | F_pt ->
      Format.fprintf !log_ppf "\
        @.@.%a@{<b>Analyzing @{<blue>%a@}@}@   with %a\
      @.@."
      Pretty.print_double_line ()
      NI.pp_print_node_id_user_name node_id
      (Analysis.pp_print_param false sys (pp_print_user_node_name in_sys)) param

    | F_xml ->
      (* Splitting abstract and concrete systems. *)
      let abstract, concrete = split_abstract_and_concrete_systems info in
      let concrete = 
         List.filter (fun sc -> TransSys.scope_is_visible sc sys) concrete
      |> List.map (InputSystem.get_node_id in_sys) 
      |> List.map NI.get_user_name 
      in
      let abstract = 
         List.filter (fun sc -> TransSys.scope_is_visible sc sys) abstract
        |> List.map (InputSystem.get_node_id in_sys) 
        |> List.map NI.get_user_name
      in
      (* Counting the number of assumption for each subsystem. *)
      let assumption_count = number_of_subsystem_assumptions info in
      (* Opening [analysis] tag and printing info. *)
      Format.fprintf !log_ppf "@.@.\
          <AnalysisStart \
            top=\"%a\" \
            concrete=\"%a\" \
            abstract=\"%a\" \
            assumptions=\"%a\"\
          />@.@.\
        "
        pp_print_node_id_xml node_id
        (pp_print_list pp_print_hstring_xml ",") concrete
        (pp_print_list pp_print_hstring_xml ",") abstract
        (pp_print_list (fun fmt (scope, cpt) ->
            let node_id = InputSystem.get_node_id in_sys scope in
            Format.fprintf fmt "(%a,%d)" pp_print_node_id_xml node_id cpt
          )
          ","
        ) assumption_count ;
      analysis_start_not_closed := true
    | F_ijson
    | F_json ->
      (* Splitting abstract and concrete systems. *)
      let abstract, concrete = split_abstract_and_concrete_systems info in
      let concrete = 
           List.filter (fun sc -> TransSys.scope_is_visible sc sys) concrete
        |> List.map (InputSystem.get_node_id in_sys) 
        |> List.map NI.get_user_name      
      in
      let abstract = 
           List.filter (fun sc -> TransSys.scope_is_visible sc sys) abstract
        |> List.map (InputSystem.get_node_id in_sys) 
        |> List.map NI.get_user_name
      in
      (* Counting the number of assumption for each subsystem. *)
      let scopes, assumptions = number_of_subsystem_assumptions info |> List.split in
      let names = List.map (InputSystem.get_node_id in_sys) scopes 
        |> List.map NI.get_user_name         
      in
      let pp_print_quoted_hstring ppf hs =
        Format.fprintf ppf "\"%a\"" pp_print_hstring_json hs
      in
      (* Opening [analysis] tag and printing info. *)
      Format.fprintf !log_ppf "\
          %t{@[<v 1>@,\
          \"objectType\" : \"analysisStart\",@,\
          \"top\" : \"%a\",@,\
          \"concrete\" :%a,@,\
          \"abstract\" :%a,@,\
          \"assumptions\" :%a\
          @]@.}@.\
        "
        Log.print_json_sep
        pp_print_node_id_json node_id
        (pp_print_list_attrib pp_print_quoted_hstring) concrete
        (pp_print_list_attrib pp_print_quoted_hstring) abstract
        (pp_print_list_attrib (fun fmt (name, cpt) ->
            Format.fprintf fmt "[\"%a\",%d]" pp_print_hstring_json name cpt
          )
        ) (List.combine names assumptions);
      analysis_start_not_closed := true

    | F_relay -> failwith "can only be called by supervisor"
  end

(** Logs the end of an analysis.
    [log_analysis_start result] logs the end of an analysis. *)
let log_analysis_end () =
  if Flags.log_level () <> L_off then begin
    match get_log_format () with
    | F_pt -> ()
    | F_xml ->
      if !analysis_start_not_closed then (
        (* Closing [analysis] tag. *)
        Format.fprintf !log_ppf "<AnalysisStop/>@.@." ;
        analysis_start_not_closed := false
      ) ;
    | F_ijson
    | F_json ->
      if !analysis_start_not_closed then (
        Format.fprintf !log_ppf "%t{\"objectType\" : \"analysisStop\"}@." Log.print_json_sep;
        analysis_start_not_closed := false
      ) ;

    | F_relay -> failwith "can only be called by supervisor"
  end

(** Logs the start of a post-analysis treatment. *)
let log_post_analysis_start name title =
  match get_log_format () with
  | F_pt ->
    Format.fprintf !log_ppf "%a@{<b>Post-analysis@}: @{<blue>%s@}@.@."
      Pretty.print_line () title
  | F_xml ->
    Format.fprintf !log_ppf "<PostAnalysisStart name=\"%s\"/>@.@."
      name
  | F_ijson
  | F_json ->
    Format.fprintf !log_ppf
      "%t{@[<v 1>@,\
        \"objectType\" : \"postAnalysisStart\",@,\
        \"name\" : \"%s\"\
        @]@.}@.\
      "
      Log.print_json_sep
      name
  | F_relay -> failwith "can only be called by supervisor"

(** Logs the end of a post-analysis treatment. *)
let log_post_analysis_end () =
  match get_log_format () with
  | F_pt ->
    Format.fprintf !log_ppf "%a@." Pretty.print_line ()
  | F_xml ->
    Format.fprintf !log_ppf "<PostAnalysisEnd/>@.@."
  | F_ijson
  | F_json ->
    Format.fprintf !log_ppf "%t{\"objectType\" : \"postAnalysisEnd\"}@." Log.print_json_sep
  | F_relay -> failwith "can only be called by supervisor"

(* Terminate log output *)
let terminate_log () = 
  ( match get_log_format () with 
    | F_pt -> ()
    | F_xml ->
      log_analysis_end () ;
      print_xml_trailer ()
    | F_json ->
      log_analysis_end () ;
      (* ENDING SQUARE BRACKET *)
      Format.fprintf !log_ppf "]@."
    | F_ijson ->
      log_analysis_end ()
    | F_relay -> () ) ;
  Format.pp_print_flush !log_ppf () ;
  Format.print_flush ()

(** Logs a timeout. *)
let log_timeout b =
  let pref = if b then "Wallclock" else "CPU" in
  match get_log_format () with
  | F_pt ->
    if Flags.log_level () = L_off |> not then
      Format.printf "%t %s timeout.@.@." timeout_tag pref 
  | F_xml ->
    log L_fatal "%s timeout." pref
  | F_ijson
  | F_json ->
    log L_fatal "%s timeout." pref
  | F_relay -> failwith "can only be called by supervisor"

(** Logs a timeout. *)
let log_interruption signal =
  let txt =
    Format.sprintf "Caught signal%s. Terminating." (
      match signal with
      | 0 -> ""
      | _ -> Format.asprintf " %s" (string_of_signal signal)
    )
  in
  match get_log_format () with
  | F_pt ->
    if Flags.log_level () = L_off |> not then
      Format.printf "%t %s@.@." interruption_tag txt
  | F_xml ->
    log L_fatal "%s" txt
  | F_json 
  | F_ijson ->
    log L_fatal "%s" txt
  | F_relay -> failwith "can only be called by supervisor"




(* ********************************************************************** *)
(* Events                                                                 *)
(* ********************************************************************** *)


(* Broadcast a scoped invariant *)
let invariant scope term cert two_state = 
  (* Update time in case we are not running in parallel mode *)
  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;
  try
    (* Send invariant message *)
    Invariant (scope, term, cert, two_state)
    |> EventMessaging.send_relay_message
  (* Don't fail if not initialized *) 
  with Messaging.NotInitialized -> ()


let check_sofar_invariance trans_sys pos =
  match TransSys.get_sofar_term trans_sys pos with
  | Some (sofar_term, is_invariant) when is_invariant -> (
    let cert = (1, sofar_term) in
    (* Add invariant to transtion system *)
    Some (TransSys.add_invariant trans_sys sofar_term cert false)
  )
  | _ -> None


(* Broadcast a property is invariant, and infer new invariants *)
let prop_invariant trans_sys prop_name cert =

  (* Update time in case we are not running in parallel mode *)
  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;

  let mdl = get_module () in

  (* Get property by name *)
  let prop = TransSys.property_of_name trans_sys prop_name in

  log_proved mdl L_warn trans_sys None prop_name ;

  (* Update status of property (of all instances with name [prop_name]) *)
  let status = Property.PropInvariant cert in
  TransSys.set_prop_status trans_sys prop_name status;

  (* Add property as invariant to transtion system *)
  TransSys.add_invariant trans_sys prop.prop_term cert false |> ignore ;

  (try

    (* Send status message *)
    EventMessaging.send_relay_message (PropStatus (prop_name, status))

  (* Don't fail if not initialized *)
  with Messaging.NotInitialized -> () ) ;

  match prop.Property.prop_source with
  | Property.Assumption (_, (_, pos)) -> (
    (* If property was proven invariant and it is a contract assumption
       that a caller had to prove, check whether the other assumptions
       have been proved invariant too. If so, set SoFar(assumptions)
       invariant in transition system.

       There is a similar check in [update_trans_sys_sub] that updates
       the transition system in the other processes.
    *)
    match check_sofar_invariance trans_sys pos with
    | None -> TSet.empty
    | Some inv -> TSet.singleton inv
  )
  | _ -> TSet.empty


(* Broadcast a property status *)
let prop_status status input_sys analysis trans_sys prop =
  
  (* Update time in case we are not running in parallel mode *)
  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;
  
  let mdl = get_module () in

  (match status with
    | Property.PropInvariant _ -> log_proved mdl L_warn trans_sys None prop
    | Property.PropFalse cex -> 
      log_cex true mdl L_warn input_sys analysis trans_sys prop cex

    | _ -> ());

  (* Update status of property in transition system *)
  TransSys.set_prop_status trans_sys prop status;

  try
    
    (* Send status message *)
    EventMessaging.send_relay_message (PropStatus (prop, status))

  (* Don't fail if not initialized *) 
  with Messaging.NotInitialized -> ()


let cex_wam cex wa_model input_sys analysis trans_sys prop =

  (* Update time in case we are not running in parallel mode *)
  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;

  let mdl = get_module () in

  log_cex ~wa_model true mdl L_warn input_sys analysis trans_sys prop cex;

  (* Update status of property in transition system *)
  TransSys.set_prop_status trans_sys prop (Property.PropFalse cex)

let proved_wam (k, t) trans_sys prop =

  (* Update time in case we are not running in parallel mode *)
  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;

  let mdl = get_module () in

  log_proved mdl L_warn trans_sys (Some k) prop ;

  (* Update status of property in transition system *)
  TransSys.set_prop_status trans_sys prop (Property.PropInvariant (k, t))

let unknown_wam trans_sys prop =

  (* Update time in case we are not running in parallel mode *)
  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;

  let mdl = get_module () in

  log_unknown mdl L_warn trans_sys prop

(* Broadcast a step cex *)
let step_cex input_sys analysis trans_sys prop cex =
  
  (* Update time in case we are not running in parallel mode *)
  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;

  log_cex true (get_module ()) L_warn input_sys analysis trans_sys prop cex ;

  try
    
    (* Send status message *)
    EventMessaging.send_relay_message (StepCex (prop, cex))

  (* Don't fail if not initialized *) 
  with Messaging.NotInitialized -> ()


(* Broadcast a counterexample for some properties *)
let execution_path ?(full_contract = false) input_sys = 

  (* Update time in case we are not running in parallel mode *)
  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;
  
  log_execution_path L_warn input_sys full_contract


(* Send progress indicator *)
let progress k =

  (* Update time in case we are not running in parallel mode *)
  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;
  
  let mdl = get_module () in

  log_progress mdl L_info k;

  try 

    (* Send progress message *)
    EventMessaging.send_output_message
         (EventMessaging.Progress k)

  (* Don't fail if not initialized *) 
  with Messaging.NotInitialized -> ()


(* Send statistics *)
let stat stats =

  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;

  let mdl = get_module () in

  (* Snapshot the domain-local values of the items *)
  let stats = Stat.snapshot_of_stats stats in

  log_stat mdl L_info stats;

  try

    (* Send message *)
    EventMessaging.send_output_message
      (EventMessaging.Stat (Marshal.to_string stats []))

  (* Don't fail if not initialized *)
  with Messaging.NotInitialized -> ()
  

(* Broadcast termination message *)
let terminate () = 

  try

    (* Send termination message. Delivery to the mailboxes of the
       engines is immediate; there is nothing to wait for. *)
    EventMessaging.send_term_message ()

  (* Don't fail if not initialized *)
  with Messaging.NotInitialized -> ()



(* ********************************************************************** *)
(* Receiving events                                                       *)
(* ********************************************************************** *)


(* Receive all queued messages *)
let recv () = 

  Stat.update_time Stat.total_time ;
  Stat.update_time Stat.analysis_time ;
  
  try

    List.rev
      (List.fold_left 
         (function accum -> 
           (function 

             (* Terminate on TERM message *)
             | (_, EventMessaging.ControlMessage EventMessaging.Terminate) ->

               raise Terminate

             (* Output log message *)
             | _, 
               EventMessaging.OutputMessage (EventMessaging.Log (lvl, msg)) ->

               let lines = Str.(split (regexp "\n") msg) in

               log (log_level_of_int lvl) "@[<hov>%a@]" (
                pp_print_list Format.pp_print_string "@ "
               ) lines ;

               (* No relay message *)
               accum

             (* Output statistics *)
             | mdl, EventMessaging.OutputMessage (EventMessaging.Stat stats) -> 

               (* Unmarshal statistics *)
               let stats : (string * Stat.snapshot list) list =
                 Marshal.from_string stats 0
               in

               (* Output on log levels info and below *)
               log_stat mdl L_debug stats;

               (* Store last received statistics *)
               last_stats := MdlMap.add mdl stats !last_stats;

               (* No relay message *)
               accum

             (* Output progress *)
             | mdl, EventMessaging.OutputMessage (EventMessaging.Progress k) -> 

               log_progress mdl L_info k;

               (* No relay message *)
               accum

             (* Return event message *)
             | mdl, EventMessaging.RelayMessage msg ->

               (* The message was built by another domain, in tables
                  that are not ours: rebuild it in ours. *)
               (mdl, import_event msg) :: accum

           )
         )
         []
         (EventMessaging.recv ()))

  (* Don't fail if not initialized *)
  with Messaging.NotInitialized -> []


(* Block until a message is queued for the calling domain. Termination
   requests arrive as messages too, so a waiting engine is woken up on
   shutdown and raises {!Terminate} in its next call to {!recv}. *)
let wait_for_message () =
  try EventMessaging.wait_for_message ()
  (* Don't fail if not initialized. No message can ever arrive then:
     sleep so that callers waiting in a loop do not spin. *)
  with Messaging.NotInitialized -> minisleep 0.01

let purge_im : messaging_setup -> unit =
  fun ctx ->
  try EventMessaging.purge_im_mailbox ctx
  with Messaging.NotInitialized -> ()

(* Terminates if a termination message was received. Does NOT modified
   received messages. *)
let check_termination () =
  if EventMessaging.check_termination ()
  then raise Terminate else ()


(* Update transition system from event list *)
let update_trans_sys_sub input_sys analysis trans_sys events =
  let insert_inv scope map two_state term =
    let sets =
      ( try SMap.find scope map with Not_found -> TSet.empty, TSet.empty )
      |> fun (os, ts) ->
        if two_state then os, TSet.add term ts else TSet.add term os, ts
    in
    SMap.add scope sets map
  in

  (* Tail-recursive iteration *)
  let rec update_trans_sys' trans_sys invars prop_status = function 

    (* No more events, return new invariants and changed property status *)
    | [] -> (invars, prop_status)

    (* Invariant discovered *)
    | (m, Invariant (s, t, cert, two_state)) :: tl -> 

      (* Property status if received invariant is a property. A two-state
         invariant says nothing about the initial state, even if it only
         mentions one state: it does not prove the property. *)
      let tl' =
        if two_state then tl else
        TransSys.props_list_of_bound trans_sys Numeral.zero
        |> List.fold_left (
          fun accum (p, t') -> 
            (* Invariant is equal to property term? *)
            if Term.equal t t' then
              (* Inject property status event *)
              (m, PropStatus (p, Property.PropInvariant cert)) :: accum
            else
              accum
        ) tl
      in
      
      let invars =
        (* Add invariant to transtion system *)
        TransSys.add_scoped_invariant trans_sys s t cert two_state
        |> insert_inv s invars two_state
      in

      (* Continue with invariant added to accumulator *)
      update_trans_sys'
        trans_sys
        invars
        prop_status
        tl'

    (* Property found unknown *)
    | (_, PropStatus (_, Property.PropUnknown)) :: tl -> 

      (* Continue without changes *)
      update_trans_sys' trans_sys invars prop_status tl

    (* Property found true for k steps *)
    | (m, PropStatus (p, (Property.PropKTrue k as s))) :: tl -> (

      try (
        (* Change property status in transition system *)
        TransSys.set_prop_ktrue trans_sys k p;

        (* Continue with property status added to accumulator *)
        update_trans_sys'
          trans_sys
          invars
          ((m, (p, s)) :: prop_status)
          tl
      )
      with TransSys.PropertyNotFound _->
        (* Continue without changes *)
        update_trans_sys' trans_sys invars prop_status tl
    )
    (* Property found invariant *)
    | (m, PropStatus (p, (Property.PropInvariant cert as s))) :: tl -> (

      try (
        (* Output proved property *)
        log_proved m L_warn trans_sys None p;

        (* Change property status (of all instances with name [p]) *)
        TransSys.set_prop_invariant trans_sys p cert;

        let term =
          TransSys.props_list_of_bound trans_sys Numeral.zero
          |> List.assoc p
        in

        (* Retrieve scope to add to invariants. *)
        let scope = TransSys.scope_of_trans_sys trans_sys in

        let invars =
          try (* Add proved property as invariant *)
            TransSys.add_invariant trans_sys term cert false
            |> insert_inv scope invars false
          with Not_found -> (* Skip if named property not found *)
            invars
        in

        let invars =
          (* Get property by name *)
          let prop = TransSys.property_of_name trans_sys p in
          match prop.Property.prop_source with
          | Property.Assumption (_, (_, pos)) -> (
            (* If property is a contract assumption that a caller had to prove,
              check whether the other assumptions have been proved invariant too.
              If so, set SoFar(assumptions) invariant in transition system.
            *)
            match check_sofar_invariance trans_sys pos with
            | Some inv -> insert_inv scope invars false inv
            | None -> invars
          )
          | _ -> invars
        in

        (* Continue with property status added to accumulator *)
        update_trans_sys'
          trans_sys
          invars
          ( (m, (p, s)) :: prop_status )
          tl
      )
      with TransSys.PropertyNotFound _->
        (* Continue without changes *)
        update_trans_sys' trans_sys invars prop_status tl
    )
    (* Property found false *)
    | (m, PropStatus (p, (Property.PropFalse cex as s))) :: tl -> (

      try (
        (* Output disproved property *)
        log_cex true m L_warn input_sys analysis trans_sys p cex ;

        (* Change property status in transition system *)
        TransSys.set_prop_false trans_sys p cex;

        (* Continue with property status added to accumulator *)
        update_trans_sys'
          trans_sys
          invars
          ((m, (p, s)) :: prop_status)
          tl
      )
      with TransSys.PropertyNotFound _->
        (* Continue without changes *)
        update_trans_sys' trans_sys invars prop_status tl
    )
    (* Property found false *)
    | (m, StepCex (p, cex)) :: tl -> 

      (* remove uninterresting first state for step counterexamples *)
      let cex =
        { cex with
          Model.trace_vars =
            List.map (function
              | (_, []) as c -> c
              | (sv, _::vl) -> sv, vl) cex.Model.trace_vars }
      in

      (* Output disproved property *)
      log_cex false m L_warn input_sys analysis trans_sys p cex ;

      (* Continue with unchanged accumulator *)
      update_trans_sys' 
        trans_sys
        invars
        prop_status
        tl

  in
 (* trans_sys invars prop_status kind *)
  update_trans_sys' trans_sys SMap.empty [] events


(* Filter list of invariants with their scope for invariants of empty
   (top) scope *)
let top_invariants_of_invariants sys invariants = 
  let top = TransSys.scope_of_trans_sys sys in
  try
    SMap.find top invariants
  with Not_found -> TSet.empty, TSet.empty

let update_trans_sys input_sys analysis trans_sys events =
  match
    (* Calling the scoped update function. *)
    update_trans_sys_sub input_sys analysis trans_sys events
  with
  | invs, valids ->
    (* Filtering top level invariants. *)
    top_invariants_of_invariants trans_sys invs, valids


let exit t = EventMessaging.exit t


(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
