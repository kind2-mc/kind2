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

module SVT = StateVar.StateVarHashtbl
module VT = Var.VarHashtbl

(* Offset of the variables at each step of a path. *)
let path_offset = Numeral.zero

module MIL = Map.Make
    (struct
      type t = int list
      let compare = List.compare Int.compare
    end)

(* The keys of a map are the indices from the outermost array in. An index
   of [w] bits is a number in [0, 2^w), whether the bit-vector is signed or
   not, so that the keys follow the order of the indices. *)
let term_of_index ty i =
  if Type.is_ubitvector ty || Type.is_bitvector ty then
    match Type.get_bv_size ty with
    | Some size ->
      Bitvector.num_to_ubv (Numeral.of_int size) (Numeral.of_int i)
      |> Term.mk_ubv
    | None -> invalid_arg "term_of_index"
  else Term.mk_num_of_int i

let index_of_term t =
  if Term.is_bitvector t then
    Numeral.to_int (Bitvector.ubv_to_num (Term.bitvector_of_term t))
  else Numeral.to_int (Term.numeral_of_term t)


(* Hashconsed term or hashconsed lambda expression *)
type value =
  | Term of Term.t
  | Lambda of Term.lambda
  | Map of Term.t MIL.t


let equal_value v1 v2 = match v1, v2 with
  | Term t1, Term t2 -> Term.equal t1 t2
  | Lambda _, Lambda _ -> assert false (* TODO *)
  | Map m1, Map m2 -> MIL.equal Term.equal m1 m2
  | _ -> false


(* Assignments to variables, and the values of applications to constants *)
type t = {
  vars : value VT.t ;
  apps : Term.t Term.TermHashtbl.t
}

(* The assignments to the state variables at each step, and the values of
   applications to constants, which are the same at all steps *)
type path = {
  path_vars : value list SVT.t ;
  path_apps : Term.t Term.TermHashtbl.t
}

(* A path as association lists *)
type trace = {
  trace_vars : (StateVar.t * value list) list ;
  trace_apps : (Term.t * Term.t) list
}

let empty_trace = { trace_vars = [] ; trace_apps = [] }


let pp_print_decimal =
  match (Flags.real_precision ()) with
  | `Rational -> Decimal.pp_print_decimal
  | `Float -> Decimal.pp_print_decimal_approximation


(* Pretty-print a value *)
let pp_print_term ppf term =
  (* if Term.is_bool term then *)
  (*   if Term.bool_of_term term then *)
  (*     Format.fprintf ppf "✓" (\* "true" *\) *)
  (*   else Format.fprintf ppf "✗" (\* "false" *\) *)
  (* else *)
  (* Term.pp_print_term ppf term *)

  (* TODO do we not want legal lustre values? *)
  
  (* We expect values to be constants *)
  if Term.is_numeral term then 

    (* Pretty-print as a numeral *)
    Numeral.pp_print_numeral 
      ppf
      (Term.numeral_of_term term)

  (* Constant is a decimal? *)
  else if Term.is_decimal term then 
    
    (* Pretty-print as a decimal *)
    pp_print_decimal
      ppf
      (Term.decimal_of_term term)
      
  else
    
  (LustreExpr.pp_print_expr false) ppf
    (LustreExpr.unsafe_expr_of_term term)


let pp_print_term ppf term =
  if Term.(equal term t_false || equal term (mk_num_of_int 0)) then
        if Flags.log_format_json () || Flags.log_format_ijson () then
          Format.fprintf ppf "%a" pp_print_term term
        else
          Format.fprintf ppf "@{<black_b>%a@}" pp_print_term term
  else pp_print_term ppf term


let width_val_of_map m =
  MIL.fold (fun _ v ->
      max (width_of_string (string_of_t pp_print_term v))
    ) m 0


(* The source name of the constructor a datatype value is built with, and its
   arguments paired with the types the constructor declares for them *)
let destruct_datatype_value ty t =
  let flat = Term.destruct t in
  let ctor = match flat with
    | Term.T.Const sym | Term.T.App (sym, _) -> (
      match Symbol.node_of_symbol sym with
      | `UF uf_sym -> Some (UfSymbol.name_of_uf_symbol uf_sym)
      | _ -> None)
    | Term.T.Var _ -> None
  in
  match ctor with
  | None -> None
  | Some ctor_name ->
    let args = match flat with
      | Term.T.App (_, args) -> args
      | Term.T.Const _ | Term.T.Var _ -> []
    in
    let field_types =
      match List.assoc_opt ctor_name (Type.constructors_of_datatype ty) with
      | Some tys -> tys
      | None -> []
    in
    (* A field that is a self-reference has the datatype's own type *)
    let resolve_field_type fty =
      if Type.is_datatype_ref fty && Type.name_of_datatype_ref fty = Type.name_of_datatype ty
      then ty else fty
    in
    let args_as_type =
      if List.length args = List.length field_types then
        List.map (fun fty -> Some (resolve_field_type fty)) field_types
      else List.map (fun _ -> None) args
    in
    Some (Type.source_ctor_name ctor_name, List.combine args args_as_type)

let rec pp_print_value_term as_type ppf t = match as_type with
  | Some ty when Type.is_datatype ty -> (
    match destruct_datatype_value ty t with
    | None -> pp_print_term ppf t
    | Some (ctor_name, args) ->
      Format.pp_print_string ppf ctor_name;
      if args <> [] then
        Format.fprintf ppf "(%a)"
          (pp_print_list (fun ppf (a, aty) -> pp_print_value_term aty ppf a) ", ")
          args
  )
  | Some ty when Term.is_numeral t && Type.is_enum ty -> (
    try (
      Term.numeral_of_term t
      |> Type.get_constr_of_num
      |> Format.pp_print_string ppf
    ) with Not_found ->
      (* If value is out of range, we assume value is not on clock
         (see sample_streams_on_clock in lustrePath). If it is not
         the case, there is something wrong with problem encoding!
      *)
      Format.pp_print_string ppf "_"
  )
  | Some ty when Type.is_bitvector ty ->
    let bv = Term.bitvector_of_term t in
      Bitvector.pp_print_signed_machine_integer ppf bv

  | Some ty when Type.is_ubitvector ty ->
    let ubv = Term.bitvector_of_term t in
      Bitvector.pp_print_unsigned_machine_integer ppf ubv
  | Some ty when Type.is_bool ty ->
    if t == Term.mk_true () then
      Format.pp_print_string ppf "tt"
    else 
      Format.fprintf ppf "@{<black_b>%s@}" "ff"
  | _ -> (*Type.pp_print_type2 ppf (Term.type_of_term t);*)pp_print_term ppf t

     
(* Show map as an array in counteexamples *)
let pp_print_map_as_array as_type ppf m =
  if MIL.is_empty m then Format.fprintf ppf "[]"
  else
    let val_width = width_val_of_map m in
    let dim = MIL.choose m |> fst |> List.length in
    let current = Array.make dim 0 in
    let prev = Array.make dim 0 in
    for _ = 1 to dim do
      Format.fprintf ppf "[@[<hov 0>";
    done;
    let first = ref true in
    let num_printed = ref 0 in
    let over_printed = ref false in
    let max_printed = Flags.arr_elements_printed () in
    MIL.iter (fun l v ->
        if (!num_printed >= max_printed) && max_printed != -1 then over_printed := true else (
        Array.blit current 0 prev 0 dim;
        Array.blit (Array.of_list l) 0 current 0 dim;
        let cpt = ref 0 in
        for i = dim - 2 downto 0 do
          if current.(i) <> prev.(i) then (Format.fprintf ppf "@]]"; incr cpt);
        done;
        (* if !cpt <> !nopen then  Format.fprintf ppf ";"; *)
        if !cpt > 0 then Format.fprintf ppf ",@ "
        else if not !first then Format.fprintf ppf ",";
        for _ = 1 to !cpt do
          Format.fprintf ppf "@[<hov 0>[";
        done;
        let w = width_of_string (string_of_t pp_print_term v) in
        let ty =
          match as_type with
          | Some ty when Type.is_array ty ->
            Some (Type.last_elem_type_of_array ty)
          | _ -> None
        in
        Format.fprintf ppf "%*s%a"
          (val_width - w) "" (pp_print_value_term ty) v;
        incr num_printed;
        first := false;
      )) m;
    if !over_printed then
      Format.fprintf ppf "%s..."
        (if !num_printed >= 1 then ", " else "");
    for _ = 1 to dim do
      Format.fprintf ppf "]@]";
    done


type array_model =
  | ItemValue of Term.t
  | ItemArray of int * array_model array


let rec allocate_model sizes =
  match sizes with
  | [] ->
    ItemValue (Term.t_false)

  | s :: rs ->
    ItemArray
      (s,
       Array.init s (fun _ -> allocate_model rs))


let dimension_of_map m =
  MIL.fold (fun l _ acc -> List.map2 max acc l)
    m (fst @@ MIL.choose m)
  |> List.map succ


let rec add_at_indexes l v arm =
  match l, arm with
  | [], ItemValue _ -> ItemValue v
  | i :: l, ItemArray (_, a) ->
    let new_a_i = add_at_indexes l v a.(i) in
    a.(i) <- new_a_i;
    arm
  | _ -> assert false

let map_to_array_model m =
  allocate_model (dimension_of_map m)
  |> MIL.fold add_at_indexes m


let rec pp_print_value_term_xml as_type ppf t = match as_type with
  | Some ty when Type.is_datatype ty -> (
    match destruct_datatype_value ty t with
    | None -> pp_print_term ppf t
    | Some (ctor_name, args) ->
      Format.pp_print_string ppf ctor_name;
      if args <> [] then
        Format.fprintf ppf "(%a)"
          (pp_print_list (fun ppf (a, aty) -> pp_print_value_term_xml aty ppf a) ", ")
          args
  )
  | Some ty when Term.is_numeral t && Type.is_enum ty -> (
    try (
      Term.numeral_of_term t
      |> Type.get_constr_of_num
      |> Format.pp_print_string ppf
    ) with Not_found ->
      (* If value is out of range, we assume value is not on clock
         (see sample_streams_on_clock in lustrePath). If it is not
         the case, there is something wrong with problem encoding!
      *)
      Format.pp_print_string ppf "_"
  )
  | Some ty when Type.is_bitvector ty || Type.is_ubitvector ty -> (
    let bv = Term.bitvector_of_term t in
    let bv_num =
      try
        if Type.is_bitvector ty then Bitvector.bv_to_num bv
        else Bitvector.ubv_to_num bv
      with
        Bitvector.NonStandardBVSize -> raise LustreExpr.Type_mismatch
    in
    Numeral.pp_print_numeral ppf bv_num
  )
  | _ -> pp_print_term ppf t


let rec pp_print_array_model_as_xml as_type top_level ppf index it =
  if not top_level then
    Format.fprintf ppf "@[<hv 2><Item index=\"%d\">@," index;
  begin match it with
  | ItemValue v -> (
    Format.fprintf ppf "@[<hv 2>%a@]" (pp_print_value_term_xml as_type) v
  )
  | ItemArray (s, a) ->
    Format.fprintf ppf
      "@[<hv 2><Array size=\"%d\">@,%a@;<0 -2></Array>@]"
      s
      (pp_print_listi (pp_print_array_model_as_xml as_type false) "@,") (Array.to_list a)
  end;
  if not top_level then Format.fprintf ppf "@;<0 -2></Item>@]"


(* Show map as xml in counteexamples *)
let pp_print_map_as_xml as_type ppf m =
  if MIL.is_empty m then
    Format.fprintf ppf "@[<hv 2><Array size=\"0\"></Array>@]"
  else
    let arm = map_to_array_model m in
    let as_type =
      match as_type with
      | Some ty when Type.is_array ty ->
        Some (Type.last_elem_type_of_array ty)
      | _ -> None
    in
    pp_print_array_model_as_xml as_type true ppf 0 arm


(* A value that JSON has no literal of its own for -- the name of a value of
   an uninterpreted sort, say -- printed as a JSON string. A bare term is a
   JSON value only when it happens to be a number or a Boolean. *)
let pp_print_term_as_json_value ppf t =
  if Term.is_numeral t || Term.is_bool t then pp_print_term ppf t
  else
    Format.fprintf ppf "\"%s\""
      (escape_json_string (string_of_t pp_print_term t))

let rec pp_print_value_term_json as_type ppf t = match as_type with
  | Some ty when Term.is_numeral t && Type.is_enum ty -> (
    let num_str =
      try Type.get_constr_of_num (Term.numeral_of_term t)
      with Not_found -> "_"
    in
    Format.fprintf ppf "\"%s\"" (escape_json_string num_str)
  )
  (* An enum keeps the rendering of an enum wherever it is held, so that the
     sort its field has inside a recursive datatype stays an encoding detail *)
  | Some ty when Type.is_enum_field_sort ty -> (
    match destruct_datatype_value ty t with
    | None -> pp_print_term_as_json_value ppf t
    | Some (ctor_name, _) ->
      Format.fprintf ppf "\"%s\"" (escape_json_string ctor_name)
  )
  | Some ty when Type.is_datatype ty -> (
    match destruct_datatype_value ty t with
    | None -> pp_print_term_as_json_value ppf t
    | Some (ctor_name, args) ->
      Format.fprintf ppf "{\"constructor\" : \"%s\", \"args\" : [%a]}"
        (escape_json_string ctor_name)
        (pp_print_list (fun ppf (a, aty) -> pp_print_value_term_json aty ppf a) ", ")
        args
  )
  | _ when Term.is_decimal t -> (
    let d = Term.decimal_of_term t in
    Decimal.pp_print_decimal_as_json ppf d
  )
  | Some ty when Type.is_bitvector ty || Type.is_ubitvector ty -> (
    let bv = Term.bitvector_of_term t in
    let bv_num =
      try
        if Type.is_bitvector ty then Bitvector.bv_to_num bv
        else Bitvector.ubv_to_num bv
      with
        Bitvector.NonStandardBVSize -> raise LustreExpr.Type_mismatch
    in
    Numeral.pp_print_numeral ppf bv_num
  )
  | _ -> pp_print_term_as_json_value ppf t


let rec pp_print_array_model_as_json as_type ppf _ it =
  match it with
  | ItemArray (_, a) -> (
    Format.fprintf ppf "[%a]"
      (pp_print_listi
        (pp_print_array_model_as_json as_type) ", ")
      (Array.to_list a)
  )
  | ItemValue v ->
    Format.fprintf ppf "%a" (pp_print_value_term_json as_type) v

let pp_print_map_as_json as_type ppf m =
  if MIL.is_empty m then
    Format.fprintf ppf " []"
  else
    let arm = map_to_array_model m in
    let as_type =
      match as_type with
      | Some ty when Type.is_array ty ->
        Some (Type.last_elem_type_of_array ty)
      | _ -> None
    in
    pp_print_array_model_as_json as_type ppf 0 arm

(* Print a value of the model *)
let pp_print_value ?as_type ppf = function
  | Term t -> pp_print_value_term as_type ppf t
  | Lambda l -> Term.pp_print_lambda ppf l
  | Map m ->
   Format.fprintf ppf "@[<hov 0>%a@]"
       (pp_print_map_as_array as_type) m

let pp_print_value_xml ?as_type ppf = function
  | Term t -> pp_print_value_term_xml as_type ppf t
  | Lambda l -> Term.pp_print_lambda ppf l
  | Map m ->
      try pp_print_map_as_xml as_type ppf m
      with Not_found -> ()

let pp_print_value_json ?as_type ppf = function
  | Term t -> pp_print_value_term_json as_type ppf t
  | Lambda l -> Term.pp_print_lambda ppf l
  | Map m ->
      try pp_print_map_as_json as_type ppf m
      with Not_found -> ()

(* Pretty-print the values of applications *)
let pp_print_applications ppf apps =
  Term.TermHashtbl.iter
    (fun app value ->
      Format.fprintf ppf
        "@[<hv 2>%a =@ %a@]@." Term.pp_print_term app Term.pp_print_term value
    )
    apps

(* Pretty-print a model *)
let pp_print_model ppf model = 
  VT.iter
    (fun v value ->
      Format.fprintf ppf
        "@[<hv 2>%a =@ %a@]@."
        Var.pp_print_var v
        (pp_print_value ~as_type:(Var.type_of_var v)) value
    )
    model.vars ;
  pp_print_applications ppf model.apps

(* The values of the applications in the model *)
let applications model =
  Term.TermHashtbl.fold
    (fun app value acc -> (app, value) :: acc) model.apps []

(* The applications with one value only, each once, and whether some have
   several *)
let consistent_applications apps =
  let values = Term.TermHashtbl.create 7 in
  let conflicting =
    List.filter (fun (app, value) ->
      match Term.TermHashtbl.find_opt values app with
      | Some value' -> not (Term.equal value value')
      | None -> Term.TermHashtbl.add values app value ; false
    ) apps
  in
  List.iter (fun (app, _) -> Term.TermHashtbl.remove values app) conflicting ;
  Term.TermHashtbl.fold (fun app value acc -> (app, value) :: acc) values [],
  conflicting <> []

(* Pretty-print a path *)
let pp_print_path ppf path = 
  SVT.iter
    (fun sv l ->
      Format.fprintf ppf
        "@[<hv 2>%a =@ %a@]@ " 
        StateVar.pp_print_state_var sv
        (pp_print_list (pp_print_value
                          ~as_type:(StateVar.type_of_state_var sv)) ", ") l
    )
    path.path_vars ;
  pp_print_applications ppf path.path_apps

(* Create a model of the given size *)
let create sz =
  { vars = VT.create sz ; apps = Term.TermHashtbl.create 0 }

(* The value of an application to constants, if the model has one *)
let find_application model app = Term.TermHashtbl.find_opt model.apps app

(* Set the value of an application to constants *)
let set_application model app value =
  Term.TermHashtbl.replace model.apps app value

(* A copy of the model, to change it without changing the original *)
let copy model =
  { vars = VT.copy model.vars ; apps = Term.TermHashtbl.copy model.apps }

(* Create a path of the given size *)
let create_path sz =
  { path_vars = SVT.create sz ; path_apps = Term.TermHashtbl.create 0 }

(* Import a variable assignment from a different instance *)
let import_value = function
  | Term t -> Term (Term.import t)
  | Lambda l -> Lambda (Term.import_lambda l)
  | Map m ->
    Map (MIL.fold (fun l v acc ->
        MIL.add l (Term.import v) acc)
        m MIL.empty)


(* Create a model of an association list *)
let of_list l = 

  (* Create hash table of initial size *)
  let model = create 7 in

  (* Add associations from list to hash table *)
  List.iter 
    (fun (v, t) -> VT.add model.vars v t)
    l;

  (* Return hash table *)
  model


(* Return an association list with the assignments in the model *)
let to_list m = 

  VT.fold
    (fun v t_or_l a -> (v, t_or_l) :: a)
    m.vars
    []


(* Create a path of a trace *)
let path_of_trace { trace_vars ; trace_apps } =
  let path = create_path 7 in
  List.iter (fun (sv, values) -> SVT.add path.path_vars sv values) trace_vars ;
  List.iter
    (fun (app, value) -> Term.TermHashtbl.replace path.path_apps app value)
    trace_apps ;
  path


(* Return the trace of a path *)
let trace_of_path { path_vars ; path_apps } =
  { trace_vars =
      SVT.fold (fun sv values acc -> (sv, values) :: acc) path_vars [] ;
    trace_apps =
      Term.TermHashtbl.fold
        (fun app value acc -> (app, value) :: acc) path_apps [] }


(* Import a trace from a different instance. [rev_map] rather than [map]: a
   trace can be long enough for the stack to matter. *)
let import_trace { trace_vars ; trace_apps } =
  { trace_vars =
      List.rev_map (fun (sv, values) ->
        StateVar.import sv, List.rev_map import_value values |> List.rev
      ) trace_vars
      |> List.rev ;
    trace_apps =
      List.map (fun (app, value) -> Term.import app, Term.import value)
        trace_apps }


let find_value_vi vi model =
  let rec find prev vi =
    try
      let va = VT.find model.vars vi in
      match va with
      | Term t when Term.is_free_var t ->
        find (Some va) (Term.free_var_of_term t)
      | _ -> va
    with Not_found ->
      match prev with
      | None -> raise Not_found
      | Some va -> va
  in
  find None vi


(* Extract a path in the transition system, return an association list
   of state variables to a list of their values *)
let path_from_model state_vars model k =

  (* Initialize hash table with a size equal to the number of
     variables *)
  let path = SVT.create (List.length state_vars) in

  (* Add the model at each step to the path *)
  let rec path_from_model' state_vars = function 

    (* Terminate after the base instant *)
    | i when Numeral.(i < zero) -> ()

    | i -> 

      (* Iterate over state variables, not all state variables are
         necessarily in a partial model *)
      List.iter
        (fun state_var -> 
           
           (* Value for variable at i *)
           let value = 
             try 

               (* Find value in model *)
               find_value_vi (Var.mk_state_var_instance state_var i) model

             with Not_found ->

               (* Use default value if not defined in model *)
               let ty = StateVar.type_of_state_var state_var in
               match Type.node_of_type ty with
               | Type.Array (te, ti) ->
                 Lambda (Term.mk_lambda
                           [Var.mk_fresh_var ti]
                           (TermLib.default_of_type te))
               | _ ->
                 Term (TermLib.default_of_type ty)

           in

           (* At the first offset? *)
           if Numeral.(equal i k) then 
             
             (* Start path with value for variable *)
             SVT.add path state_var [value]
               
           else

             (
               
               try 

                 (* Get current path for variable *)
                 let var_values = SVT.find path state_var in

                 (* Append value to path for variable *)
                 SVT.replace path state_var (value :: var_values)

               (* Skip if no model for variable *)
               with Not_found -> ()

             )

        )
        state_vars;

      (* Add values until i = 0 *)
      path_from_model' state_vars Numeral.(pred i)

  in

  (* Add values of all variables at instants 0 to k to path *)
  path_from_model' state_vars k;

  (* Return path *)
  { path_vars = path ; path_apps = Term.TermHashtbl.copy model.apps }


(* Return the length of the paths *)
let path_length path = 

  (* There is no Hashtbl.S.choose, and no way to get a single key as
     of now, so we need to iterate over all entries anyways. Then we
     can just as well check if all lists are of equal length. *)
  SVT.fold
    (fun _ l a -> 
       let r = List.length l in
       assert (a < 0 || r = a);
       r)
    path.path_vars
    (- 1)


(* Extract value at instant [k] from the path and return a model *)
let model_at_k_of_path path k = 

  (* Convert numeral to integer *)
  let k_int = Numeral.to_int k in

  (* Create hash table of same size *)
  let model =
    { vars = VT.create (SVT.length path.path_vars) ;
      apps = path.path_apps }
  in

  (* Iterate over path and add to model *)
  SVT.iter

    (fun sv p -> 

       (* Get k-th value from path *)
       let t_or_l = 
         try 
           List.nth p k_int
         with Failure _ ->  
           raise (Invalid_argument "model_from_path")
       in

       (* Create variable at instant *)
       let var = 
         Var.mk_state_var_instance sv k
       in

       (* Add assignment to variable to model *)
       VT.add model.vars var t_or_l)

    path.path_vars;

  (* Return created model *)
  model


(* Convert a path to a set of models *)
let models_of_path path = 

  SVT.fold

    (* Apply to each state variable and its list of values *)
    (fun sv sv_path accum -> 

       (* Initialize list of models if empty *)
       let models = 

         if accum = [] then 

           (* Create a model for each step in the path *)
           List.map
             (fun _ ->
                { vars = VT.create (SVT.length path.path_vars) ;
                  apps = path.path_apps })
             sv_path 

         else

           (

             (* Ensure that this path is as long as previous paths *)
             assert (List.length sv_path = List.length accum);
             
             (* Continue with list of models created so far *)
             accum

           )

       in

       (* Discard length of path *)
       let _ = 

         List.fold_left2

           (* Apply to each assignment at a step in the path and the
              respective model *)
           (fun i t_or_l m -> 

              (* Add assignment to variable to model *)
              VT.add m.vars (Var.mk_state_var_instance sv path_offset) t_or_l;

              (* Increment counter for zero: ACTUALLY UNUSED *)
              Numeral.(succ i))

           (* Start first model at offset zero: ACTUALLY UNUSED *)
           Numeral.zero

           (* Assignments to state variable on path *)
           sv_path

           (* One model for each offset *)
           models

       in

       (* Continue with models modified in place *)
       models)

    (* Assignments to all state variables *)
    path.path_vars

    (* Initialize list of models *)
    []


(* Return true if the predicate [p] applies at one step of the path *)
let exists_on_path p path = 

  (* Convert path to a list of models *)
  let models = models_of_path path in

  (* Does predicate hold on each step? *)
  List.exists p models  
  

(* Return true if the predicate [p] applies at each step of the path *)
let for_all_on_path p path = 

  (* Convert path to a list of models *)
  let models = models_of_path path in

  (* Does predicate hold on each step? *)
  List.for_all p models  


(* Apply a function to variable and its assignment *)
let map f_var f_val model = 

  (* Create a hash table of the same size *)
  let vars = VT.create (VT.length model.vars) in

  (* Apply functions to each variable and assignment and add results
     to fresh table *)
  VT.iter
    (fun v t_or_l -> 
       VT.add 
         vars
         (f_var v) 
         (f_val t_or_l))
    model.vars;

  (* Return fresh model. The applications have no variables *)
  { vars ; apps = Term.TermHashtbl.copy model.apps }


(* Add [k] to offset of all variables in model *)
let bump_var k model = 
  map
    (fun v -> Var.bump_offset_of_state_var_instance v k) 
    identity model


(* Add [k] to offset of all variables in model *)
let set_var_offset k model = 

  map
    (fun v -> 
       let sv = Var.state_var_of_state_var_instance v in
       Var.mk_state_var_instance sv k)
    identity 
    model


(* Apply function to variables and assignments in second model and
   combine with assignments of th first model. If a variable has an
   assignment in both models, it gets the assignment in the second
   model. *)
let apply_and_merge f model1 model2 = 

  (* Make a deep copy of the hash tables, except that the models of the steps
     of a path share their table of applications (see [models_of_path]) *)
  let same_apps = model1.apps == model2.apps in
  let model' =
    if same_apps then { model1 with vars = VT.copy model1.vars }
    else copy model1
  in

  (* Add all assignments from second model, replace possibly existing
     assignments in first model *)
  VT.iter
    (fun v t_or_l -> 
       let v', t_or_l' = f v t_or_l in
       VT.replace model'.vars v' t_or_l')
    model2.vars;

  if not same_apps then
    Term.TermHashtbl.iter (set_application model') model2.apps ;

  (* Return fresh model *)
  model'

(* Combine assignments of two models into one. If a variable has an
    assignment in both models, it gets the assignment in the second
    model. *)
let merge model1 model2 = 
  apply_and_merge (fun a b -> (a, b)) model1 model2

       
(* Combine assignments of two models into one with the offsets of
    variables in the second model bumped. If a variable has an
    assignment in both models, it gets the assignment in the second
    model. *)
let bump_and_merge k model1 model2 = 
  apply_and_merge 
    (fun v t_or_l -> Var.bump_offset_of_state_var_instance v k, t_or_l)
    model1 
    model2
  

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   indent-tabs-mode: nil
   End: 
*)
