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

module TSys = TransSys
module SM = Map.Make (String)
module HS = HStringSExpr
module SS = Set.Make (String)

let add_as_candidate os_invs sys =
  let _cnt = ref 0 in
  let cnt () =
    _cnt := !_cnt + 1 ;
    !_cnt
  in
  let create_candidate t =
    Property.{
      prop_name = Format.sprintf "%%inv_%i" (cnt ()) ;
      prop_source = Property.Candidate {source = None; report = false} ;
      prop_term = t ;
      prop_status = PropUnknown ;
      prop_kind = Invariant ;
      prop_expr = None;
    }
  in
  let known = TSys.get_invariants sys |> Invs.get_os in
  let os_invs = List.filter (fun t -> not (Term.TermSet.mem t known)) os_invs in
  let props = List.map create_candidate os_invs in
  let props = props @ (TSys.get_properties sys) in
  TSys.set_subsystem_properties sys (TSys.scope_of_trans_sys sys) props

let str = HString.string_of_hstring

let rec sexp_str = function
  | HS.Atom a -> str a
  | HS.List l -> "(" ^ String.concat " " (List.map sexp_str l) ^ ")"

(* Identity of a state variable: the same printer the cache writer uses. *)
let sv_key sv = Format.asprintf "%a" StateVar.pp_print_state_var sv

(* Text of a type in the signatures of cached invariants. The debug printer
   tells signed and unsigned machine integers apart, which the SMT-LIB
   printer does not. Whitespace is normalized so that the text can be
   compared with a type read back from a cache file. *)
let normalize_space s =
  let b = Buffer.create (String.length s) in
  let pending = ref false in
  String.iter
    (fun c ->
       match c with
       | ' ' | '\n' | '\t' | '\r' -> pending := true
       | ')' -> pending := false ; Buffer.add_char b c
       | _ ->
         let len = Buffer.length b in
         if !pending && len > 0 && Buffer.nth b (len - 1) <> '(' then
           Buffer.add_char b ' ' ;
         pending := false ;
         Buffer.add_char b c)
    s ;
  Buffer.contents b

let type_text t = normalize_space (Type.string_of_type_debug t)

let current_signature sys =
  TSys.state_vars sys
  |> List.fold_left
       (fun m sv ->
          SM.add (sv_key sv) (type_text (StateVar.type_of_state_var sv)) m)
       SM.empty

(* Do all variables of one cached invariant exist, with the same type? The
   types are compared as text, so a type is never parsed back: a cache file
   from an older build, or a type the parser does not know, only makes the
   invariant be dropped. *)
type verdict = Keep | Missing of string | Retyped of string

let check_signature cur sigs =
  let rec go = function
    | [] -> Keep
    | HS.List [HS.Atom n; ty] :: rest -> (
      let n = str n in
      match SM.find_opt n cur with
      | None -> Missing n
      | Some t ->
        if String.equal t (normalize_space (sexp_str ty)) then go rest
        else Retyped n)
    | _ -> Missing "<malformed signature>"
  in
  go sigs

type mapping = {
  v_fwd : string SM.t ; v_bwd : string SM.t ;  (* variables, old <-> new *)
  n_fwd : string SM.t ; n_bwd : string SM.t ;  (* callee node names, old <-> new *)
}

let empty_mapping =
  { v_fwd = SM.empty ; v_bwd = SM.empty ; n_fwd = SM.empty ; n_bwd = SM.empty }

let rec match_sexp ~old_vars ~new_vars st o n =
  match o, n with
  | HS.Atom a, HS.Atom b -> (
    let a = str a and b = str b in
    match SS.mem a old_vars, SS.mem b new_vars with
    | true, true -> (
      match SM.find_opt a st.v_fwd, SM.find_opt b st.v_bwd with
      | None, None ->
        Some { st with v_fwd = SM.add a b st.v_fwd ; v_bwd = SM.add b a st.v_bwd }
      | Some b', Some a' when b' = b && a' = a -> Some st
      | _ -> None)
    | false, false -> (
      match NativeInput.split_call_symbol a, NativeInput.split_call_symbol b with
      | Some (pa, na), Some (pb, nb) when pa = pb -> (
        (* Call symbols: one consistent, one-to-one mapping on node names,
           even when the names are identical, so injectivity is enforced. *)
        match SM.find_opt na st.n_fwd, SM.find_opt nb st.n_bwd with
        | None, None ->
          Some { st with n_fwd = SM.add na nb st.n_fwd ; n_bwd = SM.add nb na st.n_bwd }
        | Some nb', Some na' when nb' = nb && na' = na -> Some st
        | _ -> None)
      | None, None when a = b -> Some st
      | _ -> None)
    | _ -> None)
  | HS.List os, HS.List ns when List.length os = List.length ns ->
    List.fold_left2
      (fun acc o n ->
         Option.bind acc (fun st -> match_sexp ~old_vars ~new_vars st o n))
      (Some st) os ns
  | _ -> None

let rec restore_calls table = function
  | HS.Atom a as s -> (
    match SM.find_opt (str a) table with
    | Some full -> HS.Atom (HString.mk_hstring full)
    | None -> s)
  | HS.List l -> HS.List (List.map (restore_calls table) l)

let rec call_atoms acc = function
  | HS.Atom a ->
    if NativeInput.is_call_symbol (str a) then str a :: acc else acc
  | HS.List l -> List.fold_left call_atoms acc l

let rec rename_all sigma nmap = function
  | HS.Atom a as s -> (
    match SM.find_opt (str a) sigma with
    | Some b -> HS.Atom (HString.mk_hstring b)
    | None -> (
      match NativeInput.split_call_symbol (str a) with
      | Some (p, n) -> (
        match SM.find_opt n nmap with
        | Some n' -> HS.Atom (HString.mk_hstring (p ^ "_" ^ n'))
        | None -> s)
      | None -> s))
  | HS.List l -> HS.List (List.map (rename_all sigma nmap) l)

let head_is name = function
  | HS.List (HS.Atom h :: _) -> str h = name
  | _ -> false

(* Variable names declared in a (system (vars (decl ...)) ...) entry. *)
let decl_names parts =
  match List.find_opt (head_is "vars") parts with
  | Some (HS.List [_; HS.List decls]) ->
    List.filter_map
      (function HS.List (HS.Atom n :: _) -> Some (str n) | _ -> None)
      decls
  | _ -> []

(* Variable names of the system and of all its callees. *)
let var_names_of_system = function
  | HS.List (_ :: parts) ->
    let callees =
      List.filter_map
        (function
          | HS.List (HS.Atom h :: sub) when str h = "callee" -> Some sub
          | _ -> None)
        parts
    in
    SS.of_list (List.concat (List.map decl_names (parts :: callees)))
  | _ -> SS.empty

let parse_one s =
  match SExprParser.sexps SExprLexer.main (Lexing.from_string s) with
  | [x] -> Some x
  | _ -> None
  | exception _ -> None

(* ---------- Myers O(ND) diff ---------- *)
type 'a edit = Same of 'a | Del of 'a | Ins of 'a

(* Edit scripts longer than this are not computed: renames are then not
   guessed. The trace kept for backtracking grows with the square of the
   length of the script. *)
let max_edit_distance = 2000

(* A shortest edit script from [a] to [b], or [None] if it has more than
   [max_d] edits. *)
let myers_diff ?(max_d = max_edit_distance) ~(eq : 'a -> 'a -> bool)
    (a : 'a array) (b : 'a array) : 'a edit list option =
  let n = Array.length a and m = Array.length b in
  let max = n + m in
  let off = max in
  let v = Array.make ((2 * max) + 2) 0 in
  (* trace.(d) holds the entries k = -d .. d of [v] at the start of step d:
     the only ones that step d reads, and that backtracking needs. *)
  let trace = ref [] in
  let found = ref false in
  let d = ref 0 in
  while not !found && !d <= max && !d <= max_d do
    let dd = !d in
    trace := Array.sub v (off - dd) ((2 * dd) + 1) :: !trace ;
    let k = ref (- dd) in
    while not !found && !k <= dd do
      let kk = !k in
      let x0 =
        if kk = - dd || (kk <> dd && v.(off + kk - 1) < v.(off + kk + 1))
        then v.(off + kk + 1)
        else v.(off + kk - 1) + 1
      in
      let x = ref x0 in
      let y = ref (x0 - kk) in
      while !x < n && !y < m && eq a.(!x) b.(!y) do incr x ; incr y done ;
      v.(off + kk) <- !x ;
      if !x >= n && !y >= m then found := true ;
      k := kk + 2
    done ;
    if not !found then incr d
  done ;
  if not !found then None
  else
  let trace = Array.of_list (List.rev !trace) in
  let x = ref n and y = ref m and acc = ref [] in
  for dd = !d downto 1 do
    let vd = trace.(dd) in
    let get k = vd.(k + dd) in
    let k = !x - !y in
    let prev_k =
      if k = -dd || (k <> dd && get (k - 1) < get (k + 1))
      then k + 1 else k - 1
    in
    let prev_x = get prev_k in
    let prev_y = prev_x - prev_k in
    while !x > prev_x && !y > prev_y do
      acc := Same a.(!x - 1) :: !acc ; decr x ; decr y
    done ;
    if !x = prev_x then acc := Ins b.(!y - 1) :: !acc
    else acc := Del a.(!x - 1) :: !acc ;
    x := prev_x ; y := prev_y
  done ;
  while !x > 0 && !y > 0 do
    acc := Same a.(!x - 1) :: !acc ; decr x ; decr y
  done ;
  Some !acc

(* ---------- Declarations and rename extraction ---------- *)
type decl = { name : string; ty : string; flags : string }
let shape d = d.ty ^ " " ^ d.flags

type var_diff = {
  renamed : (string * string) list;  (* old, new *)
  removed : string list;
  added : string list;
  retyped : (string * string * string) list;
  reflagged : (string * string * string) list;
}

(* Within one changed hunk, pair deletions with insertions of the same
   shape, in order, but only when the counts for that shape are equal. *)
let pair_hunk dels inss =
  let shapes = List.sort_uniq compare (List.map (fun d -> shape d) dels) in
  let renamed, paired_old, paired_new =
    List.fold_left
      (fun (r, po, pn) sh ->
         let ds = List.filter (fun d -> shape d = sh) dels in
         let is = List.filter (fun d -> shape d = sh) inss in
         if List.length ds = List.length is then
           (r @ List.map2 (fun o n -> (o.name, n.name)) ds is,
            po @ ds, pn @ is)
         else (r, po, pn))
      ([], [], []) shapes
  in
  let not_in l x = not (List.memq x l) in
  (renamed,
   List.filter (not_in paired_old) dels,
   List.filter (not_in paired_new) inss)

let diff_vars old_decls new_decls =
  let find n l = List.find_opt (fun d -> d.name = n) l in

  (* Same name on both sides, different type. *)
  let retyped =
    List.filter_map
      (fun o ->
         match find o.name new_decls with
         | Some n when n.ty <> o.ty -> Some (o.name, o.ty, n.ty)
         | _ -> None)
      old_decls
  in

  (* Same name and type, different flags. *)
  let reflagged =
    List.filter_map
      (fun o ->
         match find o.name new_decls with
         | Some n when n.ty = o.ty && n.flags <> o.flags ->
           Some (o.name, o.flags, n.flags)
         | _ -> None)
      old_decls
  in

  let eq a b = a.name = b.name && a.ty = b.ty && a.flags = b.flags in
  let edits =
    match
      myers_diff ~eq (Array.of_list old_decls) (Array.of_list new_decls)
    with
    | Some edits -> edits
    | None ->
      (* Too many changes to guess renames: every old declaration is
         removed and every new one added. *)
      List.map (fun d -> Del d) old_decls @ List.map (fun d -> Ins d) new_decls
  in
  let ren = ref [] and rem = ref [] and add = ref [] in

  let flush dels inss =
    (* A name present on both sides is retyped, reflagged or moved,
       never renamed, so keep it out of the pairing. *)
    let dels =
      List.filter (fun d -> find d.name new_decls = None) (List.rev dels) in
    let inss =
      List.filter (fun d -> find d.name old_decls = None) (List.rev inss) in
    let r, d, i = pair_hunk dels inss in
    ren := !ren @ r ;
    rem := !rem @ d ;
    add := !add @ i
  in

  let dels, inss =
    List.fold_left
      (fun (dels, inss) -> function
         | Same _ -> flush dels inss ; ([], [])
         | Del x -> (x :: dels, inss)
         | Ins x -> (dels, x :: inss))
      ([], []) edits
  in
  flush dels inss ;

  { renamed = !ren;
    retyped;
    reflagged;
    removed = List.map (fun d -> d.name) !rem;
    added = List.map (fun d -> d.name) !add }

(* ---------- Reading declarations from the cached system ---------- *)

let decls_of = function
  | HS.List (_ :: parts) -> (
    match List.find_opt (head_is "vars") parts with
    | Some (HS.List [_; HS.List decls]) ->
      List.filter_map
        (function
          | HS.List (HS.Atom n :: ty :: flags) ->
            Some { name = str n;
                   ty = sexp_str ty;
                   flags = String.concat " " (List.map sexp_str flags) }
          | _ -> None)
        decls
    | _ -> [])
  | _ -> []

(* ---------- Node names ---------- *)
let node_of name =
  match String.index_opt name '.' with
  | Some i when i > 0 -> Some (String.sub name 0 i)
  | _ -> None

let strip_node name =
  match String.index_opt name '.' with
  | Some i -> String.sub name (i + 1) (String.length name - i - 1)
  | None -> name

(* The one node prefix shared by every declaration, if there is exactly one. *)
let node_of_decls decls =
  match List.sort_uniq compare (List.map (fun d -> node_of d.name) decls) with
  | [Some n] -> Some n
  | _ -> None

let rebase ~old_node ~new_node name =
  match node_of name with
  | Some n when n = old_node ->
    new_node
    ^ String.sub name (String.length n) (String.length name - String.length n)
  | _ -> name

(* N.usr.c -> M.usr.c: a change in the node prefix and nothing else. *)
let is_node_only_rename a b =
  node_of a <> node_of b && strip_node a = strip_node b

type node_change = Node_same | Node_renamed of string * string | Node_unknown

let diff_nodes old_decls new_decls =
  match node_of_decls old_decls, node_of_decls new_decls with
  | Some o, Some n -> if o = n then Node_same else Node_renamed (o, n)
  | _ -> Node_unknown

type full_diff = {
  node : node_change;
  sigma : string SM.t;  (* old variable name -> new name, for every old variable *)
  vars : var_diff;      (* reported with old names rebased onto the new node *)
}

let diff_system old_decls new_decls =
  let node = diff_nodes old_decls new_decls in
  let norm =
    match node with
    | Node_renamed (o, n) -> rebase ~old_node:o ~new_node:n
    | _ -> (fun x -> x)
  in
  let old_norm = List.map (fun d -> { d with name = norm d.name }) old_decls in
  let vars = diff_vars old_norm new_decls in
  let renames =
    List.fold_left (fun m (a, b) -> SM.add a b m) SM.empty vars.renamed in
  let sigma =
    List.fold_left
      (fun m d ->
         let nd = norm d.name in
         let target = match SM.find_opt nd renames with Some b -> b | None -> nd in
         SM.add d.name target m)
      SM.empty old_decls
  in
  { node; sigma; vars }

let read_cache_file path =
  match open_in path with
  | exception Sys_error _ -> None
  | ic ->
    let r =
      try Some (SExprParser.sexps SExprLexer.main (Lexing.from_channel ic))
      with _ -> None
    in
    close_in ic ;
    r

let label i = function
  | HS.Atom a ->
      Printf.sprintf "atom[%d](%s)" i (str a)
  | HS.List (HS.Atom h :: _) ->
      Printf.sprintf "list[%d](%s)" i (str h)
  | HS.List [] ->
      Printf.sprintf "list[%d](empty)" i
  | HS.List _ ->
      Printf.sprintf "list[%d]" i

let head_name = function
  | HS.Atom a -> str a
  | HS.List (HS.Atom h :: _) -> str h
  | HS.List _ -> "<list>"

let rec explain ~old_vars ~new_vars path st o n =
  let here msg = Error (String.concat " > " (List.rev path), msg) in
  match o, n with
  | HS.Atom a, HS.Atom b -> (
    let a = str a and b = str b in
    match SS.mem a old_vars, SS.mem b new_vars with
    | true, true -> (
      match SM.find_opt a st.v_fwd, SM.find_opt b st.v_bwd with
      | None, None ->
        Ok { st with v_fwd = SM.add a b st.v_fwd ; v_bwd = SM.add b a st.v_bwd }
      | Some b', Some a' when b' = b && a' = a -> Ok st
      | Some b', _ when b' <> b ->
        here (Printf.sprintf "%s was already matched to %s, but here it is %s" a b' b)
      | _ -> here (Printf.sprintf "%s is already the image of another variable" b))
    | false, false -> (
      match NativeInput.split_call_symbol a, NativeInput.split_call_symbol b with
      | Some (pa, na), Some (pb, nb) ->
        if pa <> pb then here (Printf.sprintf "call symbol %s vs %s (init vs trans)" a b)
        else (
          match SM.find_opt na st.n_fwd, SM.find_opt nb st.n_bwd with
          | None, None ->
            Ok { st with n_fwd = SM.add na nb st.n_fwd ; n_bwd = SM.add nb na st.n_bwd }
          | Some nb', Some na' when nb' = nb && na' = na -> Ok st
          | Some nb', _ when nb' <> nb ->
            here (Printf.sprintf "callee %s was already matched to %s, but here it is %s" na nb' nb)
          | _ -> here (Printf.sprintf "callee %s is already the image of another callee" nb))
      | None, None ->
        if a = b then Ok st else here (Printf.sprintf "symbol %s vs %s" a b)
      | _ -> here (Printf.sprintf "symbol %s vs %s (call symbol on one side only)" a b))
    | true, false -> here (Printf.sprintf "variable %s vs non-variable %s" a b)
    | false, true -> here (Printf.sprintf "non-variable %s vs variable %s" a b))
  | HS.List os, HS.List ns ->
    let rec go i st os ns =
      match os, ns with
      | [], [] -> Ok st
      | o :: os', n :: ns' -> (
        match explain ~old_vars ~new_vars (label i o :: path) st o n with
        | Ok st -> go (i + 1) st os' ns'
        | Error _ as e -> e)
      | o :: _, [] ->
        here (Printf.sprintf "old has %d more element(s) from index %d, starting with %s"
                (List.length os) i (head_name o))
      | [], n :: _ ->
        here (Printf.sprintf "new has %d more element(s) from index %d, starting with %s"
                (List.length ns) i (head_name n))
    in
    go 0 st os ns
  | HS.Atom a, HS.List _ -> here (Printf.sprintf "atom %s vs a list" (str a))
  | HS.List _, HS.Atom b -> here (Printf.sprintf "a list vs atom %s" (str b))

type cache_match =
  | Exact of mapping * node_change
  | Approx of full_diff * string
  | Unrelated  (* no usable (system ...) entry *)

let classify_cache sys sexps =
  match List.filter (head_is "system") sexps,
        parse_one (NativeInput.structural_form sys) with
  | [old_system], Some new_system -> (
    let old_decls = decls_of old_system and new_decls = decls_of new_system in
    let old_vars = var_names_of_system old_system
    and new_vars = var_names_of_system new_system in
    match match_sexp ~old_vars ~new_vars empty_mapping old_system new_system with
    | Some m -> Exact (m, diff_nodes old_decls new_decls)
    | None ->
      let reason =
        match explain ~old_vars ~new_vars ["system"] empty_mapping
                old_system new_system with
        | Error (path, msg) -> path ^ ": " ^ msg
        | Ok _ -> "no difference found"
      in
      Approx (diff_system old_decls new_decls, reason))
  | _ -> Unrelated

let install_cached sys sexps plan =
  let inv_entries = List.filter (fun e -> not (head_is "system" e)) sexps in
  let cur = current_signature sys in
  (* Canonical call symbol -> this analysis's symbol. Names with more than one
   candidate are left out, so invariants mentioning them are dropped. *)
  let call_table =
    List.fold_left
      (fun m (c, l) -> match l with [f] -> SM.add c f m | _ -> m)
      SM.empty (NativeInput.call_symbols sys)
  in

  let sigma, nmap =
  match plan with
  | Exact (m, node) ->
    if not (SM.exists (fun a b -> a <> b) m.v_fwd
            || SM.exists (fun a b -> a <> b) m.n_fwd) then
      KEvent.log L_debug "Cache: system unchanged."
    else (
      ( match node with
        | Node_renamed (o, n) ->
          KEvent.log L_debug "Cache: node renamed %s -> %s." o n
        | Node_same | Node_unknown -> () ) ;
      SM.iter
        (fun a b -> if a <> b then KEvent.log L_debug "Cache: callee node renamed %s -> %s" a b)
        m.n_fwd ;
      SM.iter
        (fun a b ->
           if a <> b && not (is_node_only_rename a b) then
             KEvent.log L_debug "Cache: renamed %s -> %s" a b)
        m.v_fwd
    ) ;
    (Some m.v_fwd, m.n_fwd)
  | Approx (fd, reason) ->
    KEvent.log L_debug
      "Cache: system differs by more than variable names (%s)." reason ;
    ( match fd.node with
      | Node_renamed (o, n) ->
        KEvent.log L_debug "Cache: node renamed %s -> %s." o n
      | Node_same | Node_unknown -> () ) ;
    List.iter (fun n -> KEvent.log L_debug "Cache: %s was removed" n)
      fd.vars.removed ;
    List.iter (fun n -> KEvent.log L_debug "Cache: %s was added" n)
      fd.vars.added ;
    List.iter (fun (n, o, t) ->
        KEvent.log L_debug "Cache: %s changed type %s -> %s" n o t)
      fd.vars.retyped ;
    List.iter (fun (n, o, f) ->
        KEvent.log L_debug "Cache: %s changed flags '%s' -> '%s'" n o f)
      fd.vars.reflagged ;
    List.iter (fun (a, b) ->
        KEvent.log L_debug "Cache: guessed rename %s -> %s" a b)
      fd.vars.renamed ;
    (Some fd.sigma, SM.empty)
  | Unrelated ->
    KEvent.log L_debug
      "Cache: no system recorded; keeping invariants whose variables \
       still exist." ;
    (None, SM.empty)
in
  let kept = ref [] and dropped = ref 0 in
  let drop fmt =
    incr dropped ;
    Format.kasprintf
      (fun s -> KEvent.log L_debug "Cached invariant dropped: %s" s) fmt
  in
  List.iter
    (fun entry ->
       (* A bad entry is dropped; it never stops the analysis. *)
       try
         let entry =
           match sigma with Some s -> rename_all s nmap entry | None -> entry
         in
         match entry with
         | HS.List [HS.Atom tag; HS.List sigs; term] when str tag = "inv" -> (
           match check_signature cur sigs with
           | Keep -> (
             match
               List.filter (fun c -> not (SM.mem c call_table)) (call_atoms [] term)
             with
             | missing :: _ ->
               drop "calls %s, which has no unique symbol in this system" missing
             | [] ->
               kept := NativeInput.term_of_sexpr (restore_calls call_table term)
                       :: !kept)
           | Missing v -> drop "%s no longer exists" v
           | Retyped v -> drop "%s changed type" v)
         | _ -> drop "old-format or malformed entry"
       with
       | (Lib.TimeoutWall | Lib.Signal _) as e -> raise e
       | e -> drop "cannot read (%s)" (Printexc.to_string e))
    inv_entries ;
  KEvent.log L_debug "Cached invariants: %d loaded as candidates, %d dropped."
    (List.length !kept) !dropped ;
  add_as_candidate (List.rev !kept) sys

let distance a b =
  let sa = SS.of_list a and sb = SS.of_list b in
  SS.cardinal (SS.union (SS.diff sa sb) (SS.diff sb sa))

let rank = function Exact _ -> 0 | Approx _ -> 1 | Unrelated -> 2

let show_scopes l = "[" ^ String.concat ", " l ^ "]"

let abstraction_key param =
  let info = Analysis.info_of_param param in
  Scope.Map.fold
    (fun scope abstracted acc ->
       if abstracted && scope <> info.Analysis.top
       then NativeInput.scope_atom scope :: acc else acc)
    info.Analysis.abstraction_map []
  |> List.sort_uniq compare

let analyses_of sexps =
  let split rest =
    let abstract =
      match List.find_opt (head_is "abstract") rest with
      | Some (HS.List (_ :: names)) ->
        List.filter_map (function HS.Atom a -> Some (str a) | _ -> None) names
      | _ -> []
    in
    let kind =
      match List.find_opt (head_is "kind") rest with
      | Some (HS.List [_; HS.Atom k]) -> str k
      | _ -> ""
    in
    (kind, List.sort_uniq compare abstract,
     List.filter
       (fun e -> not (head_is "abstract" e) && not (head_is "kind" e)) rest)
  in
  match
    List.filter_map
      (function
        | HS.List (HS.Atom h :: rest) when str h = "analysis" -> Some rest
        | _ -> None)
      sexps
  with
  | [] -> if sexps = [] then [] else [ ("", [], sexps) ]
  | l -> List.map split l

let choose_analysis ~classify ~kind current analyses =
  List.mapi
    (fun i (k, abs, entries) ->
       let plan = classify entries in
       let kind_penalty = if k = "" || k = kind then 0 else 1 in
       ((rank plan, kind_penalty, distance abs current, i),
        (i, k, abs, entries, plan)))
    analyses
  |> List.sort (fun (a, _) (b, _) -> compare a b)
  |> function (_, best) :: _ -> Some best | [] -> None

let analysis_kind = function
  | Analysis.ContractCheck _ -> "contract-check"
  | Analysis.First _ -> "first"
  | Analysis.Refinement _ -> "refinement"
  | _ -> "other"

let has_prefix p s =
  String.length s >= String.length p && String.sub s 0 (String.length p) = p

let has_suffix x s =
  let ls = String.length s and lx = String.length x in
  ls >= lx && String.sub s (ls - lx) lx = x

(* Other nodes' cache files, for finding the cache of a renamed node. *)
let sibling_cache_files ~except =
  let prefix = NativeInput.cache_file_prefix () in
  let dir = Filename.dirname prefix in
  let base = Filename.basename prefix ^ "." in
  match Sys.readdir dir with
  | exception Sys_error _ -> []
  | names ->
    Array.to_list names
    |> List.filter (fun f ->
        has_prefix base f && has_suffix ".inv" f
        && f <> Filename.basename except)
    |> List.sort compare
    |> List.map (Filename.concat dir)

(* The top-level s-expressions of [text], as text. Parentheses inside quoted
   symbols |...| and strings "..." are skipped. *)
let split_top_level text =
  let n = String.length text in
  let res = ref [] and depth = ref 0 and start = ref 0 and i = ref 0 in
  let skip_to c = incr i ; while !i < n && text.[!i] <> c do incr i done in
  while !i < n do
    ( match text.[!i] with
      | '|' -> skip_to '|'
      | '"' -> skip_to '"'
      | '(' -> if !depth = 0 then start := !i ; incr depth
      | ')' when !depth > 0 ->
        decr depth ;
        if !depth = 0 then
          res := String.sub text !start (!i - !start + 1) :: !res
      | _ -> () ) ;
    incr i
  done ;
  List.rev !res

let cached_sections path =
  match In_channel.with_open_bin path In_channel.input_all with
  | exception Sys_error _ -> []
  | text ->
    split_top_level text
    |> List.filter_map (fun chunk ->
        match parse_one chunk with
        | Some (HS.List (HS.Atom h :: _) as sexp) when str h = "analysis" -> (
          match analyses_of [sexp] with
          | [ (kind, abstract, entries) ] ->
            let n_invs = List.length (List.filter (head_is "inv") entries) in
            Some ((kind, abstract), n_invs, chunk)
          | _ -> None)
        | _ -> None)

let load_cached_invariants sys param =
  let own = NativeInput.cache_file_of_scope (TSys.scope_of_trans_sys sys) in
  let current = abstraction_key param in
  let kind = analysis_kind param in
  if Sys.file_exists own then (
    match read_cache_file own with
    | None ->
      KEvent.log L_note "Cache: could not read %s." own ;
      sys
    | Some sexps -> (
      match
        choose_analysis ~classify:(classify_cache sys) ~kind current
          (analyses_of sexps)
      with
      | None ->
        KEvent.log L_note "Cache: %s holds no analyses." own ;
        sys
      | Some (i, k, abs, entries, plan) ->
        KEvent.log L_note
          "Cache: using recorded analysis %d (%s, abstracted: %s)%s." (i + 1)
          (if k = "" then "kind unknown" else k)
          (show_scopes abs)
          ( if distance abs current = 0 then ""
            else
              Format.sprintf "; this analysis abstracts %s" (show_scopes current) ) ;
        install_cached sys entries plan))
  else
    (* No file under this node's name: it may have been renamed. Accept only
       an exact structural match, in any recorded analysis of another file. *)
    let rec first_exact = function
      | [] -> None
      | (_, _, entries) :: more -> (
        match classify_cache sys entries with
        | Exact _ as plan -> Some (entries, plan)
        | Approx _ | Unrelated -> first_exact more)
    in
    let rec try_siblings = function
      | [] ->
        KEvent.log L_note
          "Cache: nothing cached for node %s, and no other node's cache \
           matches it up to renaming."
          (String.concat "." (TSys.scope_of_trans_sys sys)) ;
        sys
      | f :: rest -> (
        match read_cache_file f with
        | None -> try_siblings rest
        | Some sexps -> (
          match first_exact (analyses_of sexps) with
          | Some (entries, plan) ->
            KEvent.log L_note
              "Cache: no file for this node; using %s (matches up to renaming)." f ;
            install_cached sys entries plan
          | None -> try_siblings rest))
    in
    try_siblings (sibling_cache_files ~except:own)