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

module type GraphSig = InvGenGraph.Graph



(* |===| Module and type aliases *)


(* LSD module. *)
module Lsd = LockStepDriver

(* Term set. *)
module Set = Term.TermSet

module NI = NodeId


(*

(* Attempt at an implementation similar to Term.TermSet using HashTbl. *)

module Set = struct
  type t = unit Map.t
  let empty () = Map.create 107
  let remove term set = Map.remove set term ; set
  let add term set = Map.replace set term () ; set
  let of_set set =
    Term.TermSet.cardinal set
    |> Map.create
    |> Term.TermSet.fold (
      fun t set -> add t set
    ) set
  let cardinal = Map.length
  let is_empty set = cardinal set = 0
  let iter f set = Map.iter (fun t _ -> f t) set
  let fold f = Map.fold (fun t _ acc -> f t acc)
  exception Found of Term.t
  let choose set =
    try (
      match fold (fun t _ -> raise (Found t)) set [] with
      | [] -> raise Not_found
      | _ -> failwith "unreachable: choose function over sets"
    ) with Found t -> t
  let union lft rgt =
    (* Want to fold over the smallest set. *)
    let lft, rgt =
      if cardinal rgt > cardinal lft then rgt, lft else lft, rgt
    in
    rgt |> fold (fun t lft -> add t lft) lft
  let elements set = fold (fun e l -> e :: l) set []
  let mem t set = Map.mem set t
  exception NotTrue
  let for_all f set =
    try (
      iter (fun t -> if f t |> not then raise NotTrue) set ;
      true
    ) with NotTrue -> false
end *)

(* Transition system module. *)
module Sys = TransSys
(* System hash table. *)
module SysMap = Sys.Hashtbl

(* Numerals. *)
module Num = Numeral

(* Term. *)
(* type term = Term.t *)
(* A representative is just a term. *)
(* type rep = term *)

(* Maps terms to something. *)
(* type 'a map = 'a Map.t *)
(* Set of terms. *)
(* type set = Set.t *)

(* Term formatter. *)
let fmt_term = Term.pp_print_term



(* |===| Communication stuff. *)

(** Name of a transition system. *)
let sys_name in_sys sys =
  let node_name = InputSystem.get_node_internal_name in_sys (Sys.scope_of_trans_sys sys) in
  node_name |> LustreIdent.string_of_ident true



(* |===| Functor stuff *)

(** Signature of the module returned by the [Make] invariant generation functor
when given a module with signature [In]. *)
module type Out = sig
  (** Runs the invariant generator. *)
  val main :
    Num.t option -> bool -> bool -> bool -> 'a InputSystem.t ->
    Analysis.param -> Sys.t -> (
      Sys.t * Set.t * Set.t
    ) list

  (** Clean exit for the invariant generator. *)
  val exit : 'a -> unit
end



(** Constructs an invariant generation module from a value module.

The central notion used in the graph splitting algorithm is "chains". A chain
is just a list of representative / value pairs that represent the new nodes
obtained after splitting an old node.

Throughout the different algorithms, a chain is ordered by decreasing values.

Once a node is split, the chain is inserted in all the parents of the old node.
The update algorithm is designed such that a node is split iff all its parents
have already be split (that is, their value is known).

Inserting a chain in the parents consists in extracting the longest prefix from
the chain such that all the values are greater than that of the parent. So for
instance when inserting the chain [7, 3, 2, -1] (omitting the representatives)
for a parent with value 1, then the longest prefix is [7, 3, 2]. The graph is
thus updated by linking the parent to the representative with value 2. The rest
of the chain ([-1]) is inserted in all the parents of the parent. *)
module Make (Graph : GraphSig) : Out = struct

  (* Domain we're working with. *)
  module Domain = Graph.Domain

  (* The references below are domain-local: the one-state and two-state
     variants of the same graph module run concurrently in separate
     domains and must not share the LSD instances they use. Each
     accessor returns the domain-local reference. [Domain] is that of
     the graph here: the keys are those of Kind2platform, whose domains
     are fibers in WebAssembly, rather than of Stdlib, which has only one
     domain there. *)
  module DLS = Kind2platform.Concurrency.Domain.DLS

  (* Reference to base checker for clean exit. *)
  let base_ref =
    let key = DLS.new_key (fun () -> ref None) in
    fun () -> DLS.get key
  (* Reference to step checker for clean exit. *)
  let step_ref =
    let key = DLS.new_key (fun () -> ref None) in
    fun () -> DLS.get key
  (* Reference to pruning checkers for clean exit. *)
  let prune_ref =
    let key = DLS.new_key (fun () -> ref []) in
    fun () -> DLS.get key

  (* Kills the LSD instance. *)
  let no_more_lsd () =
    ( match !(base_ref ()) with
      | None -> ()
      | Some lsd -> try Lsd.kill_base lsd with _ -> () ) ;
    ( match !(step_ref ()) with
      | None -> ()
      | Some lsd -> try Lsd.kill_step lsd with _ -> () ) ;
    !(prune_ref ()) |> List.iter (
      fun lsd -> try Lsd.kill_pruning lsd with _ -> ()
    )

  (* Clean exit: only cleans up. The engine runs in a domain of the
     Kind 2 process, so it must unwind normally instead of exiting the
     process. *)
  let exit _ = no_more_lsd ()

  (* Stops the invariant generation engine: clean up and unwind. *)
  let quit () = no_more_lsd () ; raise Exit

  (** Prefix used for logging two state invariants. *)
  let pref_s two_state =
    if two_state then Format.sprintf "[%s Inv Gen 2]" Domain.name
    else Format.sprintf "[%s Inv Gen 1]" Domain.name

  (* Instantiates [invariants] for all the systems calling [sys] and
  communicates them to the framework. Also adds invariants to relevant pruning
  checker from the [sys -> pruning_checker] map [sys_map].

  Returns the number of top level invariants sent and the invariants for
  [sys], one state and two state. *)
  let communicate_invariants top_sys sys_map two_state sys invs =
    (* Function adding invariant to pruner. *)
    let pruner_add_of sys =
      try (
        let pruning_checker = SysMap.find sys_map sys in
        fun inv ->
          Lsd.pruning_add_invariants pruning_checker two_state [inv]
      ) with Not_found -> (
        (* System is abstract, skipping. *)
        ignore
      )
    in

    match invs with
    | [] -> 0, []
    | invars_certs when top_sys == sys ->
      let pruner_add = pruner_add_of sys in
      (* No instantiation in this case. *)
      invars_certs |> List.fold_left (
        fun (cnt, invs) (inv, cert) ->
          let cnt = cnt + 1 in
          (* Adding top level invariants to transition system. *)
          let inv = Sys.add_invariant top_sys inv cert two_state in
          (* Add to pruner. *)
          pruner_add inv ;
          (* Communicate invariant. *)
          KEvent.invariant (Sys.scope_of_trans_sys top_sys) inv cert two_state ;
          cnt, inv :: invs
      ) (0, [])

    | invars_certs -> invars_certs |> List.fold_left (
      fun (cnt, invs) ( inv_c ) ->

        (* All intermediary invariants and top level ones, obtained by
        instantiating invariant at all levels. *)
        let (top_invariants, intermediary_invariants) =
          Sys.instantiate_term_cert_all_levels 
            top_sys Sys.prop_base (Sys.scope_of_trans_sys sys) inv_c two_state
        in

        (* Add intermediary invariants to sys and pruner, broadcast, add to
        [os] and [ts] for [sys]. *)
        top_invariants :: intermediary_invariants |> List.fold_left (
          fun (cnt, invs) (sub_sys, term_certs) ->
            let pruner_add = pruner_add_of sub_sys in
            (* Are we at top level? *)
            let at_top_sys = sub_sys == sys in

            term_certs |> List.fold_left (
              fun (cnt, invs) (inv, cert) ->
                (* Add to transition system. *)
                let inv = Sys.add_invariant sub_sys inv cert two_state in
                (* Add to pruner. *)
                pruner_add inv ;
                (* Broadcast. *)
                KEvent.invariant
                  (Sys.scope_of_trans_sys sub_sys) inv cert two_state ;
                (* Remember if at top sys. *)
                if at_top_sys then cnt + 1, inv :: invs else cnt, invs
            ) (cnt, invs)
        ) (cnt, invs)
    ) (0, [])


  (** The invariants that prove a property of [sys], among some invariants.

  The two-state version does not check the initial state, so this is done here.
  The terms returned are one-state invariants. *)
  let proved_properties two_state in_sys sys invs =
    let props =
      Sys.props_list_of_bound sys Num.zero |> List.map snd |> Set.of_list
    in
    match List.filter (fun inv -> Set.mem inv props) invs with
    | [] -> []
    | invs when two_state -> Lsd.hold_initially in_sys sys invs
    | invs -> invs


  (** Communicates some invariants and adds them to the trans sys. The trivial
  ones are left out, except for those that prove a property. *)
  let communicate_and_add
    two_state in_sys top_sys sys_map sys k blah non_trivial trivial
  =
    (* Format.printf "trivial: @[<v>%a@]@.@."
      (pp_print_list fmt_term "@ ") trivial ;
    Format.printf "non trivial: @[<v>%a@]@.@."
      (pp_print_list fmt_term "@ ") non_trivial ; *)
    let node_id = InputSystem.get_node_id in_sys (Sys.scope_of_trans_sys sys) in
    ( match (non_trivial, trivial) with
      | [], [] -> ()
      | _, [] ->
        KEvent.log L_info
          "%s @[<v>\
            On system [%a] at %a: %s@ \
            found %d non-trivial invariants:@   @[<v>%a@]\
          @]"
          (pref_s two_state)
          NI.pp_print_node_id_user_name node_id
          Num.pp_print_numeral k
          blah
          (List.length non_trivial)
          (pp_print_list fmt_term "@ ") non_trivial
      | [], _ ->
        KEvent.log L_info
          "%s @[<v>\
            On system [%a] at %a: %s@ \
            found %d trivial invariants\
          @]"
          (pref_s two_state)
          NI.pp_print_node_id_user_name node_id
          Num.pp_print_numeral k
          blah
          (List.length trivial)
      | _, _ ->
        KEvent.log L_info
          "%s @[<v>\
            On system [%a] at %a: %s@ \
            found %d non-trivial invariants and %d trivial ones:\
            @   @[<v>%a@]\
          @]"
          (pref_s two_state)
          NI.pp_print_node_id_user_name node_id
          Num.pp_print_numeral k
          blah
          (List.length non_trivial)
          (List.length trivial)
          (pp_print_list fmt_term "@ ") non_trivial
    ) ;
    (* The step query assumes all its candidates together, so an invariant
       it finds is (k+1)-inductive only together with the others it found,
       the trivial ones included: those are pruned from what is communicated,
       not from the induction. The certificate of each is their conjunction.
       Certifying each by itself left out the trivial invariants it relied
       on, and the conjunction of the certificates of the system could then
       be not inductive (#1929). *)
    let all = non_trivial @ trivial in
    (* The rest of the framework learns that a property holds when it is
       communicated as a one-state invariant. It is not redundant then, even
       if it is trivial. *)
    let properties = proved_properties two_state in_sys sys all in
    (* The two-state version does not check the initial state, and the others
       may be false there. The certificate has to hold in it, so they are
       guarded with the init flag. Their conjunction is still inductive, as the
       step query does not assume them in its first state. Certification does
       the same with the terms over two states.

       With the guards, the certificate says little about the state in which
       the init flag is true, and may need one more step for it. So it also has
       that the initial state constraint holds there. Certification adds this
       for the top system, but not for a called one. *)
    let guard inv =
      if
        not two_state || List.memq inv properties
        || CertifChecker.is_two_state inv
      then inv
      else Term.mk_or [ Sys.init_flag_of_bound sys Num.zero ; inv ]
    in
    let cert =
      let invs = List.map guard all in
      Numeral.to_int k + 1,
      Term.mk_and (
        if two_state && sys != top_sys then
          Term.mk_implies [
            Sys.init_flag_of_bound sys Num.zero ;
            Sys.init_of_bound None sys Num.zero
          ] :: invs
        else invs
      )
    in
    let others =
      List.filter (fun inv -> not (List.memq inv properties)) non_trivial
    in
    let communicate two_state invs =
      List.map (fun i -> i, cert) invs
      |> communicate_invariants top_sys sys_map two_state sys
    in
    let cnt, invs = communicate false properties in
    let cnt', invs' = communicate two_state others in
    cnt + cnt', invs @ invs'


  (** Receives messages from the rest of the framework.

  Updates all transition systems through [top_sys].

  Adds the new invariants to the pruning solvers in the transition system /
  pruning solver map [sys_map].

  Returns the new invariants for the system [sys]. *)
  let recv_and_update input_sys aparam top_sys sys_map sys =

    let update_pruning_checkers map =
      Scope.Map.fold (
        fun scope (os, ts) acc ->
          let this_sys = Sys.find_subsystem_of_scope top_sys scope in
          let os, ts = Set.elements os, Set.elements ts in
          (* Retrieving pruning checker for this system. *)
          (
            try (
              let pruning_checker = SysMap.find sys_map this_sys in
              Lsd.pruning_add_invariants pruning_checker false os ;
              Lsd.pruning_add_invariants pruning_checker true ts
            ) with Not_found -> (
              (* System is abstract or was discarded, skipping it. *)
            )
          ) ;
        if this_sys == sys then (os, ts) else acc
      ) map ([], [])
    in

    (* Receiving messages. *)
    KEvent.recv ()
    (* Updating transition system. *)
    |> KEvent.update_trans_sys_sub input_sys aparam top_sys
    |> fst
    (* Update everything. *)
    |> update_pruning_checkers


  (** Queries step to identify invariants, prunes trivial ones away,
  communicates non-trivial ones and adds them to the transition system.

  Also returns the candidates the solver cannot decide. *)
  let find_invariants
    blah two_state in_sys lsd sys_map top_sys sys pruner k f candidates
  =
    (* Format.printf "find_invariants (%d)@.@." (List.length candidates) ;
    Format.printf "  query_step@.@." ; *)
    let invs, undecided = Lsd.query_step two_state in_sys lsd candidates in
    
    (* Applying client function. *)
    let invs = f invs in

    (* Extracting non-trivial invariants. *)
    (* Format.printf "  pruning@.@." ; *)
    let (non_trivial, trivial) =
      if Flags.Invgen.prune_trivial () then
        Lsd.query_pruning in_sys pruner invs
      else (invs, [])
    in

    (* Communicating and adding to trans sys. *)
    let top_level_inc, invs =
      communicate_and_add
        two_state in_sys top_sys sys_map sys k blah non_trivial trivial
    in

    (* Adding sanitized non-trivial to step checker. *)
    Lsd.step_add_invariants lsd two_state invs ;

    non_trivial, trivial, List.map fst undecided, top_level_inc

  let candidate_count = 200

  let rec take res count = function
  | head :: tail when count <= candidate_count ->
    take (head :: res) (count + 1) tail
  | rest -> res, rest

  let controlled_find_invariants
    blah two_state in_sys lsd sys_map top_sys sys pruner k f
  =
    let rec loop non_trivial trivial non_invs top_level_inc candidates =
      let candidates, postponed = take non_invs 1 candidates in
      (* Format.printf "find_invariants %d (%d postponed)@.@."
        (List.length candidates) (List.length postponed) ; *)
      let non_trivial', trivial', undecided, top_level_inc' =
        find_invariants
          blah two_state in_sys lsd sys_map top_sys sys pruner k f candidates
      in
      (* The candidates to check again, together with the next ones. Those the
         solver cannot decide are left out, as they would only cause the next
         ones to be split. *)
      let non_invs =
        candidates |> List.fold_left (
          fun acc ((eq, _) as pair) ->
            if (
              List.memq eq non_trivial'
            ) || (
              List.memq eq trivial'
            ) || (
              List.memq eq undecided
            ) then acc else pair :: acc
        ) []
      in
      let non_trivial, trivial, top_level_inc =
        List.rev_append non_trivial' non_trivial,
        List.rev_append trivial' trivial,
        top_level_inc + top_level_inc'
      in
      match postponed with
      | [] -> non_trivial, trivial, non_invs, top_level_inc
      | _ -> loop non_trivial trivial non_invs top_level_inc postponed
    in

    loop [] [] [] 0


  (** Destroys the pruning solvers in a sys map. *)
  let kill_solvers sys_map =
    SysMap.iter (
      fun _ pruner -> Lsd.kill_pruning pruner
    ) sys_map ;
    no_more_lsd ()


  (** Goes through all the (sub)systems for the current [k]. Then loops
  after incrementing [k]. *)
  let rec system_iterator
    max_depth two_state
    input_sys param top_sys res memory
    k sys_map top_level_count
  = function

  | (sys, graph, non_trivial, trivial) :: graphs ->
    let node_id = InputSystem.get_node_id input_sys (Sys.scope_of_trans_sys sys) in
    let blah = if sys == top_sys then " (top)" else "" in
    KEvent.log L_info
      "%s Running on %a%s at %a (%d candidate terms, %d classes)"
      (pref_s two_state) NI.pp_print_node_id_user_name node_id blah
      Num.pp_print_numeral k (Graph.term_count graph)
      (Graph.class_count graph) ;

    (* Receiving messages, don't care about new invariants for now as we
    haven't create the base/step checker yet. *)
    let _ = recv_and_update input_sys param top_sys sys_map sys in

    (* Retrieving pruning checker for this system. *)
    let pruning_checker =
      try SysMap.find sys_map sys with Not_found -> (
        KEvent.log L_fatal
          "%s could not find pruning checker for system [%s]"
          (pref_s two_state) (sys_name input_sys sys) ;
        quit ()
      )
    in

    (* Creating base checker. *)
    let lsd = Lsd.mk_base_checker input_sys sys k in
    (* Memorizing LSD instance for clean exit. *)
    base_ref () := Some lsd ;

    (* Format.printf "LSD instance is at %a@.@." Num.pp_print_numeral (Lsd.get_k lsd sys) ; *)

    (* Prunes known invariants from a list of candidates. *)
    let is_inv cand =
         Set.mem cand non_trivial
      || Set.mem cand trivial
      || Sys.is_inv sys cand
    in

    let one_state_running = Domain.is_os_running () in
    (* Prunes known invariants and irrelevant ones. *)
    let prune =
      if two_state then (
        fun cand -> is_inv cand || (
          match Term.var_offsets_of_term cand with
          | (Some lo, Some hi)
          when Num.(lo = hi) && (
            one_state_running || Num.(lo = ~- one)
          ) -> true
          | (None, None) -> true
          | _ -> false
        )
      ) else is_inv
    in

    (* Format.printf "%s stabilizing graph...@.@." (pref_s two_state) ; *)

    (* Checking if we should terminate before doing anything. *)
    KEvent.check_termination () ;

    (* Stabilize graph.

    Note that we use `is_inv` here and not `prune`. The latter also removes
    terms that **might** be invariant in the one-state version, but which at
    this stage might cause the graph to split. *)
    Graph.stabilize graph input_sys sys is_inv lsd ;

    (* InvGenGraph.write_dot_to
      "./" "classes" "after"
      Graph.fmt_graph_classes_dot graph ; *)

    (* Format.printf "%s done stabilizing graph@.@." (pref_s two_state) ; *)
    
    (* KEvent.log_uncond
      "%s Done stabilizing graph, checking consistency" (pref_s two_state) ;
    if Graph.check_graph graph |> not then
      failwith "inconsistent graph" ;
    KEvent.log_uncond "%s Done checking consistency" (pref_s two_state) ; *)

    let lsd = Lsd.to_step lsd in
    base_ref () := None ;
    step_ref () := Some lsd ;

    (* Receiving messages. *)
    let new_os, new_ts =
      recv_and_update input_sys param top_sys sys_map sys
    in
    Lsd.step_add_invariants lsd false new_os ;
    Lsd.step_add_invariants lsd true new_ts ;

    (* Check class equivalence first. *)
    let equalities = Graph.equalities_of graph prune in
    (* Extract invariants. *)
    (* Format.printf "(equality) checking for invariants (%d)@.@." (List.length equalities) ; *)
    let non_trivial_eqs, trivial_eqs, non_inv_eqs, top_level_inc =
      controlled_find_invariants
        ( Format.asprintf
            "class equalities (%d candidates)"
            (List.length equalities)
        )
        two_state input_sys lsd sys_map top_sys sys pruning_checker k
        (
          List.map (
            fun (eq, (rep, term)) ->
              Graph.drop_class_member graph rep term ;
              eq
          )
        )
        equalities
    in

    (* Extract non invariant equality candidates to check with edges
    candidates. *)
    (* let non_inv_eqs =
      equalities |> List.fold_left (
        fun acc (eq, _) ->
          if (
            List.memq eq non_trivial_eqs
          ) || (
            List.memq eq trivial_eqs
          ) then acc else (eq, ()) :: acc
      ) []
    in *)

    (* Updating set of non-trivial invariants for this system. *)
    let non_trivial =
      non_trivial_eqs |> List.fold_left (
        fun non_trivial inv -> Set.add inv non_trivial
      ) non_trivial
    in

    (* Updating set of trivial invariants for this system. *)
    let trivial =
      trivial_eqs |> List.fold_left (
        fun trivial inv -> Set.add inv trivial
      ) trivial
    in

    let top_level_count = top_level_count + top_level_inc in

    (* Checking graph edges now. *)
    let relations =
      Graph.relations_of graph
        ( List.map (fun (eq, _) -> eq, ()) non_inv_eqs ) prune
    in
    (* Extracting invariants. *)
    (* Format.printf "(relations) checking for invariants@.@." ; *)
    let non_trivial_rels, trivial_rels, _, top_level_inc =
      controlled_find_invariants
        ( Format.asprintf
            "graph relations (%d candidates)"
            (List.length relations)
        )
        two_state input_sys lsd sys_map top_sys sys pruning_checker k
        (List.map fst) 
        relations
    in

    (* Updating set of non-trivial invariants for this system. *)
    let non_trivial =
      non_trivial_rels |> List.fold_left (
        fun non_trivial inv -> Set.add inv non_trivial
      ) non_trivial
    in

    (* Updating set of trivial invariants for this system. *)
    let trivial =
      trivial_rels |> List.fold_left (
        fun trivial inv -> Set.add inv trivial
      ) trivial
    in

(*  
    (* Next is step graph stabilization. deactivated for now. *)

    let invs =
      Format.printf "step_stabilize:@." ;
      Graph.step_stabilize
        two_state graph sys prune lsd (
          fun l -> Format.printf "  found %d eq invariants@." (List.length l)
        )
    in

    communicate_and_add
      two_state top_sys sys_map sys k "blah" invs [] ;

    Format.printf "  found %d rel invariants@.@." (List.length invs) ; *)

    (* Not adding to lsd, we won't use it anymore. *)
    (* Destroying LSD. *)
    Lsd.kill_step lsd ;
    (* Unmemorizing LSD instance. *)
    step_ref () := None ;

    let top_level_count = top_level_count + top_level_inc in


    (* Format.printf "%s non_trivial: @[<v>%a@]@.@."
      pref (pp_print_list fmt_term "@ ") (Set.elements non_trivial) ;

    Format.printf "%s trivial: @[<v>%a@]@.@."
      pref (pp_print_list fmt_term "@ ") (Set.elements trivial) ; *)

    (* let suff =
      Format.asprintf "%a_%s" Num.pp_print_numeral k (sys_name sys)
    in
    InvGenGraph.write_dot_to
      "./dot" "graph" suff Graph.fmt_graph_dot graph ;
    InvGenGraph.write_dot_to
      "./dot" "classes" suff Graph.fmt_graph_classes_dot graph ; *)

    let memory, res = (sys, graph, non_trivial, trivial) :: memory, res
    in

    (* Looping. *)
    system_iterator
      max_depth two_state input_sys param top_sys
      res memory k sys_map top_level_count graphs

  | [] -> (
    (* Done for all systems for this k, incrementing. *)
    let k = Num.succ k in
    match max_depth with
    | Some kay when Num.(k > kay) ->
      KEvent.log L_info "%s Reached max depth (%a), stopping."
        (pref_s two_state) Num.pp_print_numeral kay ;
      kill_solvers sys_map ;
      memory |> List.map (fun (sys, _, nt, t) -> sys, nt, t)
    | _ -> (
      match memory with
      | [] ->
        KEvent.log L_info
          "%s No more system to run on, stopping."
          (pref_s two_state) ;
        kill_solvers sys_map ;
        res
      | _ ->
        (* Format.printf
          "%s Looking for invariants at %a (%d)@.@."
          (pref_s two_state) Num.pp_print_numeral k
          (List.length memory) ; *)
        List.rev memory
        |> system_iterator
          max_depth two_state
          input_sys param top_sys res [] k sys_map top_level_count
    )
  )


  (** Invariant generation entry point. *)
  let main max_depth top_only _modular two_state input_sys aparam sys =
    try (
    
      (* Format.printf "Starting (%b)@.@." two_state ; *)

      (* Initial [k]. *)
      let k = if two_state then Num.one else Num.zero in

      (* Maps systems to their pruning solver. *)
      let sys_map = SysMap.create 107 in

      (* Generating the candidate terms and building the graphs. Result is a
      list of quadruples: system, graph, non-trivial invariants, trivial
      invariants. *)
      Graph.mine top_only two_state aparam sys (
        fun sys ->
          let pruning_checker = Lsd.mk_pruning_checker input_sys sys in
          prune_ref () := pruning_checker :: (!(prune_ref ())) ;
          SysMap.replace sys_map sys pruning_checker
      )
      |> List.filter (
        fun (_, graph, _, _) ->
          Graph.has_svars graph
      )
      (* If in modular mode, we already ran on the subsystems.
      Might as well start with the current top system since it's new. *)
      (* Update: If in monolithic mode, also start with the current top system
      since it is not clear that starting from the bottom really helps *)
      (*|> ( if modular then identity else List.rev )*)
      |> function
        | [] ->
          KEvent.log L_info "%s no candidate to run on" (pref_s two_state) ;
          quit ()
        | graphs ->
          system_iterator
            max_depth two_state input_sys aparam sys [] [] k sys_map 0 graphs

    ) with
    | KEvent.Terminate -> quit ()
    (* The arrays of a model are too large to read *)
    | SMTSolver.Too_many_array_elements ->
      KEvent.log L_warn
        "Invariant generation stops: a model of the system has arrays of \
         more than %d elements, too many to read" SMTSolver.max_array_elements ;
      quit ()
    (* Whether the candidates hold in the base case is unknown *)
    | SMTSolver.Unknown ->
      if not (EngineDomains.is_terminating ()) then
        KEvent.log L_warn
          "%s Invariant generation stops: the solver cannot tell whether some \
           candidates hold" (pref_s two_state) ;
      quit ()
    (* [quit] itself unwinds with [Exit], e.g. when there is no
       candidate to run on: normal termination, not an error *)
    | Exit -> quit ()
    (* The supervisor killed the solvers to stop the engine *)
    | SMTSolver.Killed -> quit ()
    | Failure msg -> (
      (* During coordinated termination, failures are a consequence of
         solvers being killed under the engine: quit silently. *)
      if not (EngineDomains.is_terminating ()) then (
        let msg =
          if msg = "SMT solver failed: Arrays with Bool as argument are not supported" ||
             msg = "SMT solver failed: Higher-order compound types not supported" then
          (
            "MathSAT does not support maps, sets, or arrays over bool"
          )
          else msg
        in
        KEvent.log L_fatal "Caught failure in invariant generator: %s" msg
      ) ;
      quit ()
    )
    | e -> (
      if not (EngineDomains.is_terminating ()) then
        KEvent.log L_fatal "Caught exception in invariant generator: %s"
          (Printexc.to_string e) ;
      quit ()
    )

end


(* |===| Actual invariant generators. *)

(** Boolean invariant generation. *)
module BoolInvGen = Make(InvGenGraph.Bool)

(** Integer invariant generation. *)
module IntInvGen = Make(InvGenGraph.Int)

(** Real invariant generation. *)
module RealInvGen = Make(InvGenGraph.Real)

(** Graph modules for equivalence-only invgen. *)
module EqOnly = struct

  (** Graph of booleans. *)
  module BoolInvGen = Make( InvGenGraph.EqOnly.Bool )

  (** Graph of integers. *)
  module IntInvGen = Make( InvGenGraph.EqOnly.Int )

  (** Graph of signed bitvectors. *)
  module BVInvGen(IS : sig val length : int end) = Make( InvGenGraph.EqOnly.BV(IS) )

  (** Graph of unsigned bitvectors. *)
  module UBVInvGen(IS : sig val length : int end) = Make( InvGenGraph.EqOnly.UBV(IS) )

  (** Graph of reals. *)
  module RealInvGen = Make( InvGenGraph.EqOnly.Real )

end



let max_depth () = match Flags.Invgen.max_depth () with
  | Some n -> Some Num.(of_int n)
  | None -> None

let run_main eq_cond eq_main main two_state in_sys param sys =
    (
      if eq_cond () then eq_main else main
    ) (
      max_depth ()
    ) (
      Flags.Invgen.top_only ()
    ) (
      Flags.modular ()
    )
    two_state in_sys param sys
    |> ignore

let main_bool two_state in_sys param sys =
  run_main Flags.Invgen.bool_eq_only EqOnly.BoolInvGen.main BoolInvGen.main
           two_state in_sys param sys

let main_int two_state in_sys param sys =
  run_main Flags.Invgen.arith_eq_only EqOnly.IntInvGen.main IntInvGen.main
           two_state in_sys param sys

let main_bv two_state width in_sys param sys =
  let module BVInvGen = Make(InvGenGraph.BV(struct let length = width end)) in
  let module BVInvGenEqOnly = EqOnly.BVInvGen(struct let length = width end) in
  run_main Flags.Invgen.arith_eq_only BVInvGenEqOnly.main BVInvGen.main
          two_state in_sys param sys

let main_ubv two_state width in_sys param sys =
  let module UBVInvGen = Make(InvGenGraph.UBV(struct let length = width end)) in
  let module UBVInvGenEqOnly = EqOnly.UBVInvGen(struct let length = width end) in
  run_main Flags.Invgen.arith_eq_only UBVInvGenEqOnly.main UBVInvGen.main
            two_state in_sys param sys

let main_real two_state in_sys param sys =
  run_main Flags.Invgen.arith_eq_only EqOnly.RealInvGen.main RealInvGen.main
           two_state in_sys param sys

let exit _ =
  ( if Flags.Invgen.bool_eq_only () then
      EqOnly.BoolInvGen.exit ()
    else
      BoolInvGen.exit ()
  ) ;
  if Flags.Invgen.arith_eq_only () then (
    EqOnly.IntInvGen.exit () ;
    EqOnly.RealInvGen.exit ()
  ) else (
    IntInvGen.exit () ;
    RealInvGen.exit ()
  )




(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
