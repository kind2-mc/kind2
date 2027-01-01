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
open Format
  
(*

type invariants = Term.t list

type property = (string * Term.t)
type properties = property list
type cex = (property list * Model.path)
type cexs = cex list

*)

(* ********************************************************************** *)
(* Properties of transition systems                                       *)
(* ********************************************************************** *)

let abstract_type_default ty_name ty =
  let name = Format.sprintf "abstract_type_default_%s" ty_name in
  let sv = StateVar.mk_state_var
    ~is_input:false ~is_const:true ~for_inv_gen:true
    name ["res"] ty
  in
  Var.mk_const_state_var sv

(* Return the default value of the type *)
let rec default_of_type t =

  match Type.node_of_type t with

    (* Booleans are false by default *)
    | Type.Bool -> Term.t_false

    (* Integers are zero by default *)
    | Type.Int -> Term.mk_num Numeral.zero

    (* Fixed-width integers are zero by default *)
    | Type.UBV i -> Term.mk_ubv (Bitvector.zero i)
    | Type.BV i -> Term.mk_bv (Bitvector.zero i)

    (* Integer range values are their lower bound by default *)
    | Type.IntRange (Some l, _) -> Term.mk_num l
    | Type.IntRange (_, Some r) -> Term.mk_num r
    | Type.IntRange _ -> Term.mk_num Numeral.zero

    | Type.Enum (l, _) -> Term.mk_num l

    (* Reals are zero by default *)
    | Type.Real -> Term.mk_dec Decimal.zero

    (* Apply the first non-self-recursive constructor with default field values *)
    | Type.Datatype (_, ctors, _) ->
      let is_self_recursive ty = Type.is_datatype_ref ty in
      let ctor_name, fields =
        match List.find_opt (fun (_, fs) -> not (List.exists is_self_recursive fs)) ctors with
        | Some c -> c
        | None -> List.hd ctors
      in
      let ctor_sym = UfSymbol.mk_uf_symbol ctor_name fields t in
      Term.mk_uf ctor_sym (List.map default_of_type fields)

    (* A bare self-reference placeholder should never reach here: it only ever
       appears as a field type inside its own datatype's constructor list, and
       the case above never recurses into a self-recursive field. *)
    | Type.DatatypeRef _ -> invalid_arg "default_of_type: unresolved self-reference"

    (* Abstract types default to a canonical free constant of that type *)
    | Type.Abstr ident -> Term.mk_var (abstract_type_default ident t)

    (* No default *)
    | Type.Array _ -> invalid_arg "default_of_type"



(*******************)
(* Logic fragments *)
(*******************)


(* A feature of a logic fragment for terms *)
type feature =
  | Q  (* Quantifiers *)
  | RF (* Recursive function definitions *)
  | UF (* Equality over uninterpreted functions *)
  | A  (* Arrays *)
  | DT (* Algebraic datatypes *)
  | IA (* Integer arithmetic *)
  | RA (* Real arithmetic *)
  | LA (* Linear arithmetic *)
  | NA (* Non-linear arithmetic *)
  | BV (* Bit vectors*)


(* Set of features *)
module FeatureSet = Set.Make (struct
    type t = feature
    let compare = Stdlib.compare
  end)


(* Logic fragments for terms *)
type features = FeatureSet.t

(* Try to remove top level quantifief by instantiating with fresh symbols *)
let remove_top_level_quantifier t =
  match Term.T.node_of_t t with
  | Term.T.Forall lam | Term.T.Exists lam ->
    Term.T.sorts_of_lambda lam
    |> List.map (fun t ->
        (UfSymbol.mk_fresh_uf_symbol [] t
         |> Term.mk_uf) @@ [] )
    |> Term.T.instantiate lam
  | _ -> t

(* find the smallest encompassing logic of a sort *)
let rec logic_of_sort ty =
  let open FeatureSet in
  match Type.node_of_type ty with
  | Bool | Abstr _ -> empty
    
  | Int | IntRange _ | Enum _ -> singleton IA
  
  | UBV _ | BV _ -> singleton BV
                          
  | Real -> singleton RA
              
  | Array (ta, tr) ->
    union (logic_of_sort ta) (logic_of_sort tr)
    |> add A

  | Datatype (_, ctors, _) ->
    let field_logic =
      List.concat_map snd ctors
      |> List.fold_left (fun acc t -> FeatureSet.union acc (logic_of_sort t)) empty
    in
    FeatureSet.union field_logic (FeatureSet.singleton DT)

  | DatatypeRef _ -> singleton DT


let s_abs = Symbol.mk_symbol `ABS
let s_intdiv = Symbol.mk_symbol `INTDIV

(* check if there is at most one term that is not a numeral or decimal *)
let at_most_one_non_num l =
  let rec aux found = function
  | [] -> true
  | t :: l when Term.is_numeral t || Term.is_decimal t ->
    aux found l
  | _ :: l ->
    if found then raise Exit
    else aux true l
  in

  try aux false l with Exit -> false
      
(* perform union of a list of logics *)
let sup_logics =
  let open FeatureSet in
  List.fold_left union empty

(* the logic of a flat term given the logics of its subterms *)
let logic_of_flat fun_symbols t acc =
  let open Term.T in
  let open FeatureSet in
  match t with

  (* | Attr _ -> sup_logics acc *)
  
  | Var v -> Var.type_of_var v |> logic_of_sort |> union @@ sup_logics acc

  | Const s | App (s, []) ->
    if Symbol.is_uf s then
      Symbol.uf_of_symbol s
      |> UfSymbol.res_type_of_uf_symbol
      |> logic_of_sort
      |> union @@ sup_logics acc
    else if Symbol.is_numeral s then add IA (sup_logics acc)
    else if Symbol.is_decimal s then add RA (sup_logics acc)
    else if Symbol.is_bitvector s then add BV (sup_logics acc)
    else if Symbol.is_ubitvector s then add BV (sup_logics acc)
    else sup_logics acc

  | App (s, _) when Symbol.(s == s_plus || s == s_minus) ->
    add LA (sup_logics acc)

  | App (s, l) when s == Symbol.s_times && at_most_one_non_num l ->
    add LA (sup_logics acc)

  | App (s, _ :: l) when Symbol.(s == s_div || s == s_intdiv || s == s_mod) &&
     List.for_all (fun t -> Term.is_numeral t || Term.is_decimal t) l ->
     add LA (sup_logics acc)

  | App (s, [n]) when s == s_abs &&
     (Term.is_numeral n || Term.is_decimal n) ->
     add LA (sup_logics acc)

  | App (s, _) when Symbol.(s == s_div || s == s_times || s == s_abs ||
                            s == s_intdiv || s == s_mod) ->
    add NA (sup_logics acc)

  | App (s, _) when Symbol.(s == s_lt || s == s_gt ||
                            s == s_leq || s == s_geq) ->
    add LA (sup_logics acc)

  | App (s, _) when Symbol.(is_select s || s == s_store) ->

    let l = sup_logics acc |> add A in
    if Symbol.is_uf s then add UF l else l

  | App (s, _) when Symbol.is_uf s ->

    if List.mem (Symbol.uf_of_symbol s) fun_symbols then sup_logics acc
    else add UF (sup_logics acc)

  | App (s, _) when Symbol.(s == s_to_int || s == s_to_real || s == s_ubv_to_int ||
                            s == s_sbv_to_int || s == s_bv2nat || is_divisible s) ->
    sup_logics acc |> add LA |> add IA |> add RA

  | App (s, _) when Symbol.(is_to_bv s || is_to_ubv s) ->
    add BV (sup_logics acc)

  | App _ -> sup_logics acc

  

let check_add_Q t l =
  if Term.has_quantifier t then
    FeatureSet.add Q l
  else l
                                                        
(* Returns the logic fragment used by a term *)
let logic_of_term fun_symbols t =
  (* The sorts of the bound variables, which the body of a quantifier
     may not mention: a variable may be unused, or shadowed by a later
     binder of the same quantifier *)
  let binder_logic = ref FeatureSet.empty in
  let remove_quantifier _ t =
    (match Term.T.node_of_t t with
     | Term.T.Forall lam | Term.T.Exists lam ->
       binder_logic :=
         Term.T.sorts_of_lambda lam
         |> List.map logic_of_sort
         |> sup_logics
         |> FeatureSet.union !binder_logic
     | _ -> ());
    remove_top_level_quantifier t
  in
  t
  |> Term.map remove_quantifier
  |> Term.eval_t ~fail_on_quantifiers:false (logic_of_flat fun_symbols)
  |> FeatureSet.union !binder_logic
  |> check_add_Q t


let add_logic_of_terms terms = function
  | `Inferred l ->
    (* The functions are those of the system, which [l] accounts for if they
       are uninterpreted *)
    let features t = FeatureSet.remove UF (logic_of_term [] t) in
    `Inferred (sup_logics (l :: List.map features terms))
  | l -> l



module L = FeatureSet


let pp_print_features ?(enforce_logic=false) fmt l =
  if not (L.mem Q l) then fprintf fmt "QF_"
  else if L.cardinal l = 1 then fprintf fmt "UF";
  if L.is_empty l then fprintf fmt "UF";
  let smt_arrays =
    L.mem A l && (enforce_logic || Flags.Arrays.smt ())
  in
  if smt_arrays then fprintf fmt "A";
  if L.mem UF l || (L.mem A l && not smt_arrays) then fprintf fmt "UF";
  if L.mem DT l then fprintf fmt "DT";
  if L.mem BV l then fprintf fmt "BV";
  if L.mem NA l then fprintf fmt "N"
  else if L.mem LA l || L.mem IA l || L.mem RA l then fprintf fmt "L";
  if L.mem IA l then fprintf fmt "I";
  if L.mem RA l then fprintf fmt "R";
  if L.mem IA l || L.mem RA l then fprintf fmt "A"


(* let string_of_features l = asprintf "%a" pp_print_features l *)


type logic = [ `None | `Inferred of features | `SMTLogic of string ]

let pp_print_logic ?(enforce_logic=false) fmt = function
  | `None -> pp_print_string fmt "ALL"
  | `Inferred l ->
      (* Recursive function definitions are accepted by the solvers under
         an erratic subset of the named logics only (Z3 takes them in
         UFLIA and AUFNIA but not in UFNIA or AUFLIA, for instance) *)
      if (L.mem BV l && (L.mem IA l || L.mem RA l))
         || L.mem DT l || L.mem RF l then
        pp_print_string fmt "ALL"
      else pp_print_features ~enforce_logic fmt l
  | `SMTLogic s -> pp_print_string fmt (if s = "" then "ALL" else s)


let string_of_logic ?(enforce_logic=false) l =
  asprintf "%a" (pp_print_logic ~enforce_logic) l


let logic_allow_arrays = function
  | `None | `SMTLogic _ -> true
  | `Inferred l -> L.mem A l


module Signals = struct

  type handler = | Ignore | Exn | Timeout

  let pp_print_handler fmt = function
    | Ignore -> Format.fprintf fmt "ignore"
    | Exn -> Format.fprintf fmt "raise exception"
    | Timeout -> Format.fprintf fmt "raise timeout"

  type t = {
    (* Signals. *)
    mutable sigalrm: handler ;
    mutable sigint:  handler ;
    mutable sigquit: handler ;
    mutable sigterm: handler ;
    mutable sigpipe: handler ;

    (* Timeout value. *)
    mutable timeout: float option ;

    (* Raise [Break] on ctrl+c. *)
    mutable break: bool ;
  }

  let signals = {
      sigalrm = Ignore ;
      sigint  = Ignore ;
      sigterm = Ignore ;
      sigquit = Ignore ;
      sigpipe = Ignore ;
      timeout = None   ;
      break   = false  ;
  }

  let pp_print_signals fmt () =
    Format.fprintf
      fmt
      "Signals: @[<v>\
       sigalrm | %a@ \
       sigint  | %a@ \
       sigquit | %a@ \
       sigterm | %a@ \
       sigpipe | %a@ \
       timeout | %a@ \
       break   | %b@]"
      pp_print_handler signals.sigalrm
      pp_print_handler signals.sigint
      pp_print_handler signals.sigquit
      pp_print_handler signals.sigterm
      pp_print_handler signals.sigpipe
      (pp_print_option Format.pp_print_float)
      signals.timeout
      signals.break

  let catch_break b =
    if signals.break = b then ()
    else (
      signals.break <- b ;
      Sys.catch_break b
    )

  (* Return true if a handler can be installed for the signal on this
     platform. Windows only supports the signals of the C runtime;
     installing a handler for the others raises Invalid_argument.
     WebAssembly has none. The functions below are no-ops for a signal
     that is not available. *)
  let signal_available s =
    Platform.signals
    && (not Sys.win32
        || s = Sys.sigint || s = Sys.sigterm || s = Sys.sigabrt
        || s = Sys.sigfpe || s = Sys.sigill || s = Sys.sigsegv)

  (* Sets the handler to ignore for some signal. *)
  let ignore_sig s =
    if signal_available s then
      Sys.set_signal s Sys.Signal_ignore

  (* Sets the handler for sigalrm to ignore. *)
  let ignore_sigalrm () =
    if signals.sigalrm = Ignore then ()
    else (
      signals.sigalrm <- Ignore ;
      ignore_sig Sys.sigalrm
    )

  (* Runs something while ignoring [sigalrm]. *)
  let ignoring_sigalrm f =
    let old = signals.sigalrm in
    ignore_sigalrm () ;
    let res =
      try f () with e ->
        signals.sigalrm <- old ;
        raise e
    in
    signals.sigalrm <- old ;
    res

  (* Sets the handler for sigint to ignore. *)
  let ignore_sigint () =
    if signals.sigint = Ignore then ()
    else (
      signals.sigint <- Ignore ;
      ignore_sig Sys.sigint
    )

  (* Sets the handler for sigquit to ignore. *)
  let ignore_sigquit () =
    if signals.sigquit = Ignore then ()
    else (
      signals.sigquit <- Ignore ;
      ignore_sig Sys.sigquit
    )

  (* Sets the handler for sigterm to ignore. *)
  let ignore_sigterm () =
    if signals.sigterm = Ignore then ()
    else (
      signals.sigterm <- Ignore ;
      ignore_sig Sys.sigterm
    )

  (* Sets the handler for sigpipe to ignore.

     Always sets the disposition: the bookkeeping record starts at
     [Ignore] while the actual disposition of the process is still the
     system default (termination), so skipping the call when the record
     already says [Ignore] would leave the default in place. *)
  let ignore_sigpipe () =
    signals.sigpipe <- Ignore ;
    ignore_sig Sys.sigpipe

(*    
  (* Ignore all signals. *)
  let ignore_all_sigs () =
    ignore_sigalrm () ;
    ignore_sigint () ;
    ignore_sigquit () ;
    ignore_sigterm () ;
    ignore_sigpipe () ;
    catch_break false
*)

  (* Sets a handler for a signal. *)
  let set_sig s f =
    if signal_available s then
      Sys.set_signal s ( Sys.Signal_handle f )


  (* Sets a handler for sigalrm. *)
  let set_sigalrm_timeout () =
    signals.sigalrm <- Timeout ;
    set_sig Sys.sigalrm (fun _ -> raise TimeoutWall)


  (* Sets a handler for sigalrm. *)
  let set_sigalrm_exn () =
    signals.sigalrm <- Exn ;
    set_sig Sys.sigalrm exception_on_signal

  (* Sets a handler for sigint. *)
  let set_sigint () =
    signals.sigint <- Exn ;
    set_sig Sys.sigint exception_on_signal

  (* Sets a handler for sigquit. *)
  let set_sigquit () =
    signals.sigquit <- Exn ;
    set_sig Sys.sigquit exception_on_signal

  (* Sets a handler for sigterm. *)
  let set_sigterm () =
    signals.sigterm <- Exn ;
    set_sig Sys.sigterm exception_on_signal


  (* Sets a timeout. On Windows and in WebAssembly there are no interval
     timers and no SIGALRM: the wall clock timeout is enforced by the
     polling loop of the supervisor instead. *)
  let set_timeout_value ?(interval = 0.) value =
    set_sigalrm_timeout () ;
    SolverProcess.set_timeout value ;
    if Platform.timers then
      (* Set timer. *)
      Unix.setitimer
        Unix.ITIMER_REAL
        { Unix.it_interval = interval ;
          Unix.it_value = value }
      |> ignore

  (* Sets a timeout. *)
  let set_timeout value =
    signals.timeout <- Some(value) ;
    set_timeout_value value

  (* Deactivates timeout. *)
  let unset_timeout () =
    set_timeout_value 0. ;
    signals.timeout <- None ;
    set_sigalrm_exn ()

  (* Sets a timeout based on the flag value and the total time elapsed this
  far. *)
  let set_sigalrm_timeout_from_flag () =
    match Flags.timeout_wall () with
    | timeout when timeout > 0. ->
      let elapsed = Stat.get_float Stat.total_time in
      if timeout < elapsed then raise TimeoutWall
      else timeout -. elapsed |> set_timeout
    | _ ->
      unset_timeout ()

  end


(* ********************************************************************** *)
(* Values of arrays                                                       *)
(* ********************************************************************** *)

(* A type as the solvers know it: a range of integers, or an enumeration,
   is an integer *)
let rec solver_type ty = match Type.node_of_type ty with
  | Type.IntRange _ | Type.Enum _ -> Type.t_int
  | Type.Array (e, i) -> Type.mk_array (solver_type e) (solver_type i)
  | _ -> ty

(* The number of values of an index type, if it is finite and small *)
let index_values ty = match Type.node_of_type ty with
  | Type.Bool -> Some [ Term.t_false ; Term.t_true ]
  | Type.UBV w | Type.BV w when w < 20 ->
    let mk = if Type.is_ubitvector ty then Term.mk_ubv else Term.mk_bv in
    Some (List.init (1 lsl w) (fun i ->
      mk (Bitvector.num_to_ubv (Numeral.of_int w) (Numeral.of_int i))))
  | _ -> None

let domain_size ty = match Type.node_of_type ty with
  | Type.Bool -> Some 2
  | Type.UBV w | Type.BV w when w < 62 -> Some (1 lsl w)
  | _ -> None

(* Most elements an array is expanded into (see [array_elements]): those of
   an array with an index of 8 bits *)
let max_expanded_elements = 256

(* The elements of the value [x] of type [ty], with [leaf] giving the result
   for a value of a type that is not expanded, and [select ty x i] the
   element of [x], of the array type [ty], at the index [i]: [x] itself if
   [ty] is not an array type whose index is Boolean or a bit-vector, or if
   it has too many elements, and otherwise the elements of the element at
   each index, in the order of the indices. At most [max_expanded_elements]
   elements in all. *)
let array_elements leaf select ty x =
  let rec expand budget ty x =
    let indices =
      if Type.is_array ty then
        let index_ty = Type.index_type_of_array ty in
        match domain_size index_ty with
        | Some n when n <= budget -> (
          match index_values index_ty with
          | Some indices -> Some (n, indices)
          | None -> None
        )
        | _ -> None
      else None
    in
    match indices with
    | None -> [ leaf ty x ]
    | Some (n, indices) ->
      let elem_ty = Type.elem_type_of_array ty in
      List.concat_map
        (fun i -> expand (budget / n) elem_ty (select ty x i))
        indices
  in
  expand max_expanded_elements ty x

let is_expanded_array ty =
  match array_elements (fun _ () -> ()) (fun _ () _ -> ()) ty () with
  | [ _ ] -> false
  | _ -> true

(* The element of the array [a] of type [ty] at the index [i], the value of
   [a] if it is a constant array. Built with the type [ty], since that of
   [a] cannot be computed if [a] has bound variables *)
let select_elem ty a i =
  match Term.node_of_term a with
  | Term.T.Node (s, [v])
    when (match Symbol.node_of_symbol s with
          | `CONST_ARRAY _ -> true
          | _ -> false) -> v
  | _ -> Term.mk_app (Symbol.mk_symbol (`SELECT ty)) [a; i]

let elementwise_eq ty a b =
  array_elements
    (fun _ (a, b) -> Term.mk_eq [a; b])
    (fun ty (a, b) i -> (select_elem ty a i, select_elem ty b i))
    ty (a, b)
  |> Term.mk_and

let rec canonical_array_value ty t =
  let ty = solver_type ty in
  let index_ty = Type.index_type_of_array ty in
  let elem_ty = Type.elem_type_of_array ty in
  let value ty t =
    if Type.is_array ty then canonical_array_value ty t
    else if Type.is_ubitvector ty then Term.mk_ubv (Term.bitvector_of_term t)
    else if Type.is_bitvector ty then Term.mk_bv (Term.bitvector_of_term t)
    else if Term.is_numeral t && Type.is_real ty then
      Term.mk_dec
        (Decimal.of_big_int (Numeral.to_big_int (Term.numeral_of_term t)))
    else if Term.is_numeral t || Term.is_decimal t || Term.is_bool t then t
    else raise Not_found
  in
  (* The stores from the outermost one, which overrides the inner ones of
     the same index, and the value of the constant array *)
  let rec walk seen acc t =
    match Term.destruct t with
    | Term.T.App (sym, [a; i; v]) when Symbol.node_of_symbol sym = `STORE ->
      let i = value index_ty i in
      if Term.TermSet.mem i seen then walk seen acc a
      else walk (Term.TermSet.add i seen) ((i, value elem_ty v) :: acc) a
    | Term.T.App (sym, [d]) -> (
      match Symbol.node_of_symbol sym with
      | `CONST_ARRAY _ -> acc, value elem_ty d
      | _ -> raise Not_found )
    | _ -> raise Not_found
  in
  let stores, default =
    try walk Term.TermSet.empty [] t
    with Invalid_argument _ | Failure _ -> raise Not_found
  in
  let stores = List.filter (fun (_, v) -> not (Term.equal v default)) stores in
  (* Over an index type of n values, a value with fewer than n/2 stores has
     its default as the value of most indices, so no other representation
     of the array has fewer stores with another default. With more stores,
     the default is the most frequent value of the elements. *)
  let stores, default =
    match domain_size index_ty with
    | Some n when 2 * List.length stores >= n ->
      let indices =
        match index_values index_ty with Some l -> l | None -> raise Not_found
      in
      let stored = Term.TermHashtbl.create 17 in
      List.iter (fun (j, v) -> Term.TermHashtbl.replace stored j v) stores ;
      let values =
        List.map (fun i ->
          i, try Term.TermHashtbl.find stored i with Not_found -> default)
          indices
      in
      let counts = Term.TermHashtbl.create 17 in
      List.iter (fun (_, v) ->
        let c = try Term.TermHashtbl.find counts v with Not_found -> 0 in
        Term.TermHashtbl.replace counts v (c + 1)) values ;
      (* The most frequent value, the least one among those as frequent *)
      let default =
        Term.TermHashtbl.fold (fun v c (best, cb) ->
          if c > cb || (c = cb && Term.compare v best < 0) then (v, c)
          else (best, cb)) counts (default, 0)
        |> fst
      in
      List.filter (fun (_, v) -> not (Term.equal v default)) values, default
    | _ -> stores, default
  in
  stores
  |> List.sort (fun (i, _) (j, _) -> Term.compare i j)
  |> List.fold_left (fun a (i, v) -> Term.mk_store a i v)
       (Term.mk_const_array ty default)

(* The equations of the elements of the array value [t] of [ty], over every
   index, nested arrays included, if there are at most [limit] *)
let array_value_eqs limit ty a t =
  let ty = solver_type ty in
  (* The number of elements of an array type, if at most [limit] *)
  let rec elements ty =
    if not (Type.is_array ty) then Some 1
    else
      match
        domain_size (Type.index_type_of_array ty),
        elements (Type.elem_type_of_array ty)
      with
      | Some n, Some m when n > 0 && m <= limit / n -> Some (n * m)
      | _ -> None
  in
  (* The element of index [i] of an array value *)
  let rec element t i =
    match Term.destruct t with
    | Term.T.App (sym, [a; j; v]) when Symbol.node_of_symbol sym = `STORE ->
      if Term.equal i j then v else element a i
    | Term.T.App (sym, [d]) -> (
      match Symbol.node_of_symbol sym with
      | `CONST_ARRAY _ -> d
      | _ -> raise Not_found )
    | _ -> raise Not_found
  in
  let rec eqs ty a t acc =
    if not (Type.is_array ty) then Term.mk_eq [a; t] :: acc
    else
      match index_values (Type.index_type_of_array ty) with
      | None -> raise Not_found
      | Some indices ->
        List.fold_left (fun acc i ->
          eqs (Type.elem_type_of_array ty) (Term.mk_select a i) (element t i)
            acc)
          acc indices
  in
  match elements ty with
  | Some _ -> ( try Some (List.rev (eqs ty a t [])) with Not_found -> None )
  | None -> None

(* Whether a term is an array value: a constant array with stores of
   constant indices and values *)
let rec is_array_value t =
  let is_value t =
    Term.is_numeral t || Term.is_decimal t || Term.is_bool t
    || Term.is_bitvector t || is_array_value t
  in
  match Term.destruct t with
  | Term.T.App (sym, [a; i; v]) when Symbol.node_of_symbol sym = `STORE ->
    is_array_value a && is_value i && is_value v
  | Term.T.App (sym, [d]) -> (
    match Symbol.node_of_symbol sym with
    | `CONST_ARRAY _ -> is_value d
    | _ -> false )
  | _ -> false


(* Add quantifiers to logic *)
let add_quantifiers = function
  | `None -> `None
  | `Inferred l -> `Inferred (FeatureSet.add Q l)
  | `SMTLogic s as l ->
    try
      let s =
        if String.sub s 0 3 = "QF_" then
          String.sub s 3 (String.length s - 3)
        else s in
      `SMTLogic s
    with Invalid_argument _ -> l


(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
  

