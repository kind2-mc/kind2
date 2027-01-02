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

(* We have three hashconsed types: uninterpreted function symbols,
   symbols and terms. Hashconsing has been extended to store a record
   of properties with each value, here we store mainly type
   information. 

   Uninterpreted function symbols are hashconsed separately, since
   they need to be declared in each solver instance. A hashconsed
   uninterpreted function symbol stores its type and by iterating over
   or folding the hashcons table we can obtain the necessary
   declarations.

   Symbols are hashconsed so that we can rely on physical equality for
   comparison, as of now there are no useful properties to be stored
   alongside symbols. In particular the `NUMERAL i, `DECIMAL f and
   `SYM (s, t) symbols need to be hashconsed for physical equality. 

   Terms are hashconsed for maximal sharing, comparison with physical
   equality and to store type information.

   For all three types hashtables, maps and set are provided. *)


(* ********************************************************************* *)
(* Types and hash-consing                                                *)
(* ********************************************************************* *)


(* Basic types for terms, input module for {!Ltree.Make} functor *)
module BaseTypes =
struct 

  (* Hashconsed symbols *)
  type symbol = Symbol.t

  (* Hashconsed variables *)
  type var = Var.t

  (* Hashconsed types *)
  type sort = Type.t

  (* Hashconsed attributes *)
  type attr = TermAttr.t

  (* Hash value of a symbol *)
  let hash_of_symbol = Symbol.hash_symbol 

  (* Hash value of a variable *)
  let hash_of_var = Var.hash_var 

  (* Hash value of a sort *)
  let hash_of_sort = Type.hash_type 

  (* Hash value of an attribute *)
  let hash_of_attr = TermAttr.hash_attr 

  (* Get sort of a variable *)
  let sort_of_var = Var.type_of_var

  let mk_fresh_var = Var.mk_fresh_var

  let mk_binder_var = Var.mk_binder_var
  
  let import_symbol = Symbol.import 

  let import_var = Var.import 

  let import_sort = Type.import 

  (* Pretty-print a symbol *)
  let pp_print_symbol = Symbol.pp_print_symbol

  (* Pretty-print a variable *)
  let pp_print_var = Var.pp_print_var

  (* Pretty-print a type *)
  let pp_print_sort = Type.pp_print_type

  (* Pretty-print an attribute *)
  let pp_print_attr = TermAttr.pp_print_attr

end


(* AST with base types *)
module T = Ltree.Make (BaseTypes)

(* Hashconsed term over symbols, variables and sorts *)
type t = T.t

(* Hashconsed lambda expression *)
type lambda = T.lambda

let stats = T.stats

(* Return the node of the hashconsed term *)
let node_of_term = T.node_of_t


(* Flatten top node of term *)
let destruct = T.destruct

let has_quantifier = T.has_quantifier


(* Return true if the term is a free variable *)
let is_free_var t = match node_of_term t with
  | T.FreeVar _ -> true 
  | _ -> false 


(* Return the variable of a free variable term *)
let free_var_of_term t = match node_of_term t with
  | T.FreeVar v -> v
  | _ -> invalid_arg "free_var_of_term"


(* Return true if the term is a bound variable *)
let is_bound_var t = match node_of_term t with
  | T.BoundVar _ -> true 
  | _ -> false 


(* Return true if the term is a leaf symbol *)
let is_leaf t = match node_of_term t with
  | T.Leaf _ -> true 
  | _ -> false 


(* Return the symbol of a leaf term *)
let leaf_of_term t = match node_of_term t with
  | T.Leaf s -> s
  | _ -> invalid_arg "leaf_of_term"


(* Return true if the term is a function application *)
let is_node t = match node_of_term t with
  | T.Node _ -> true 
  | _ -> false


(* Return the symbol of a function application *)
let node_symbol_of_term t = match node_of_term t with
  | T.Node (s, _) -> s 
  | _ -> invalid_arg "node_symbol_of_term"


(* Return the arguments of a function application *)
let node_args_of_term t = match node_of_term t with
  | T.Node (_, l) -> l 
  | _ -> invalid_arg "node_args_of_term"


(* Return true if the term is a let binding *)
let is_let t = match node_of_term t with
  | T.Let _ -> true 
  | _ -> false 


(* Return true if the term is an existential quantifier *)
let is_exists t = match node_of_term t with
  | T.Exists _ -> true 
  | _ -> false 


(* Return true if the term is a universal quantifier *)
let is_forall t = match node_of_term t with
  | T.Forall _ -> true 
  | _ -> false 


(* Return true if the term is a named term *)
let is_named t =  match node_of_term t with
  | T.Annot (_, a) when TermAttr.is_named a -> true
  | _ -> false

let is_interp_group t =  match node_of_term t with
  | T.Annot (_, a) when TermAttr.is_interp_group a -> true
  | _ -> false

(* Return the term of a named term *)
let term_of_named t =  match node_of_term t with
  | T.Annot (t, a) when TermAttr.is_named a -> t
  | _ -> invalid_arg "term_of_named"

let term_of_interp_group t =  match node_of_term t with
  | T.Annot (t, a) when TermAttr.is_interp_group a -> t
  | _ -> invalid_arg "term_of_interp_group"


(* Return the name of a named term *)
let name_of_named t =  match node_of_term t with
  | T.Annot (_, a) when TermAttr.is_named a ->

    (* Get name of term *)
    let (s, n) = TermAttr.named_of_attr a in

    (* Fail if not in term namespace, otherwise return integer *)
    if s <> "t" then invalid_arg "name_of_named" else n
      
  | _ -> invalid_arg "name_of_named"


let name_of_interp_group t =  match node_of_term t with
  | T.Annot (_, a) when TermAttr.is_interp_group a ->

    TermAttr.interp_group_of_attr a

  | _ -> invalid_arg "name_of_interp_group"


(* Return true if the term is an integer constant *)
let rec is_numeral t = match destruct t with 

  (* Term is a numeral constant *)
  | T.Const s when Symbol.is_numeral s -> true

  (* Term is a decimal constant coinciding with an integer *)
  | T.Const s when 
      Symbol.is_decimal s && Decimal.is_int (Symbol.decimal_of_symbol s) -> 

    true

  (* Term is a negated numeral constant *)
  | T.App (s, [a]) when s == Symbol.s_minus && is_numeral a -> true

  | _ -> false


(** Return true if the term is a negative integer constant *)
let is_negative_numeral term = match T.destruct term with
  | T.App (s, [ sub_expr ]) -> s == Symbol.s_minus && is_numeral sub_expr
  | _ -> false

(* NOTE: Use these if you want to check whether
the bitvector is a constant. If you want 
to differentiate between signed and 
usigned bitvectors, do it using the functions in 
Type: 
  Type.is_ubitvector (Term.type_of_term arg)
or
  Type.is_bitvector (Term.type_of_term arg)*)

(* Return true if the term is a (sign-agnostic) 
   bitvector constant *)
let is_bitvector t = match destruct t with

  (* Term is a bitvector constant *)
  | T.Const s when Symbol.is_bitvector s -> true

  | T.Const s when Symbol.is_ubitvector s -> true

  | _ -> false


(* Return true if the term is a signed bitvector constant *)
let is_sbitvector t = match destruct t with

  (* Term is a signed bitvector constant *)
  | T.Const s when Symbol.is_bitvector s -> true

  | _ -> false


(* Return true if the term is an unsigned bitvector constant *)
let is_ubitvector t = match destruct t with

  (* Term is an unsigned bitvector constant *)
  | T.Const s when Symbol.is_ubitvector s -> true

  | _ -> false

(* Return integer constant of a term *)
let rec numeral_of_term t = match destruct t with 

  (* Term is a numeral constant *)
  | T.Const s when Symbol.is_numeral s -> Symbol.numeral_of_symbol s

  (* Term is a decimal constant coinciding with an integer *)
  | T.Const s when 
      Symbol.is_decimal s && Decimal.is_int (Symbol.decimal_of_symbol s) -> 

    Numeral.of_big_int (Decimal.to_big_int (Symbol.decimal_of_symbol s))

  (* Term is a negated numeral constant *)
  | T.App (s, [a]) when s == Symbol.s_minus && is_numeral a -> 

    Numeral.(~- (numeral_of_term a))

  | _ -> invalid_arg "numeral_of_term"


(* Given input n, return an integer representing a bit width sufficiently 
   large to store n as an unsigned machine integer. *)
let sufficiently_large_bit_width (n : int) : int =
  if n < 0 then invalid_arg "sufficiently_large_bit_width: input must be non-negative"
  else if n = 0 then 1
  else
    let rec aux count value =
      if value = 0 then count
      else aux (count + 1) (value lsr 1)
    in
    aux 0 n

(* Return bitvector constant of a term *)
(* This function is to be used for terms that are 
   returned from the SMT solver. As a result, 
   it doesn't differentiate between signed 
   and unsigned BVs. type.ml is to be used to 
   do that. *)
let bitvector_of_term t = match destruct t with

  (* Term is a bitvector constant *)
  | T.Const s when Symbol.is_bitvector s -> 
      Symbol.bitvector_of_symbol s

  | T.Const s when Symbol.is_ubitvector s -> 
      Symbol.ubitvector_of_symbol s

  | T.Const s when Symbol.is_numeral s ->
      let num = Symbol.numeral_of_symbol s in
      let width = sufficiently_large_bit_width (num |> Numeral.to_int) |> Numeral.of_int in
      Bitvector.num_to_ubv width num

  | _ -> invalid_arg "bitvector_of_term"


(* Return signed bitvector constant of a term *)
(* This function is to be used for terms before 
   they are sent to the SMT solver. *)
let sbitvector_of_term t = match destruct t with

  (* Term is a signed bitvector constant *)
  | T.Const s when Symbol.is_bitvector s -> Symbol.bitvector_of_symbol s

  | _ -> invalid_arg "sbitvector_of_term"


(* Return unsigned bitvector constant of a term *)
(* This function is to be used for terms before 
   they are sent to the SMT solver. *)
let ubitvector_of_term t = match destruct t with

  (* Term is an unsigned bitvector constant *)
  | T.Const s when Symbol.is_ubitvector s -> Symbol.ubitvector_of_symbol s

  | _ -> invalid_arg "ubitvector_of_term"


(* Return decimal constant of a term *)
let rec decimal_of_term t = 

  match node_of_term t with 

  (* Term is a decimal constant *)
  | T.Leaf s when Symbol.is_decimal s -> Symbol.decimal_of_symbol s

  (* Term is a negated decimal constant *)
  | T.Node (s, [a]) when s == Symbol.s_minus && is_decimal a -> 
    Decimal.(~- (decimal_of_term a))

  (* Term is an integer division *)
  | T.Node (s, [n; d]) when 
      s == Symbol.s_div && is_numeral n && is_numeral d ->

    let n' = 
      Decimal.of_big_int 
        (Numeral.to_big_int 
           (numeral_of_term n))
    in

    let d' = 
      Decimal.of_big_int 
        (Numeral.to_big_int 
           (numeral_of_term d))
    in

    Decimal.(n' / d')

  | _ -> invalid_arg "decimal_of_term"


(* Return true if the term is a decimal constant *)
and is_decimal t = match node_of_term t with 

  (* Term is a decimal constant *)
  | T.Leaf s when Symbol.is_decimal s -> true

  (* Term is a negated decimal constant *)
  | T.Node (s, [a]) when s == Symbol.s_minus && is_decimal a -> true

  (* Term is an integer division *)
  | T.Node (s, [n; d]) when 
      s == Symbol.s_div && 
      (is_numeral n || is_decimal n && Decimal.is_int (decimal_of_term n)) && 
      (is_numeral d || is_decimal d && Decimal.is_int (decimal_of_term d)) ->
    
    true

  | _ -> false


(* Return true if the term is a Boolean constant *)
let rec is_bool t = match node_of_term t with 

  (* Term is a Boolean constant *)
  | T.Leaf s when Symbol.is_bool s -> true

  (* Term is a negated Boolean constant *)
  | T.Node (s, [a]) when s == Symbol.s_not && is_bool a -> true

  | _ -> false


(* Return Boolean constant of a term *)
let rec bool_of_term t = match node_of_term t with 

  (* Term is a Boolean constant *)
  | T.Leaf s when Symbol.is_bool s -> Symbol.bool_of_symbol s

  (* Term is a negated numeral constant *)
  | T.Node (s, [a]) when s == Symbol.s_not && is_bool a -> 
    not (bool_of_term a)

  | _ -> invalid_arg "bool_of_term"

(* Return true if the term is an application of the select operator *)
let is_select t = match node_of_term t with

  (* Top symbol is a select operator *)
  | T.Node (s, _ :: _ ) -> Symbol.is_select s
                                 
  | _ -> false

(* Return true if the term is an application of the store operator *)
let is_store t = match node_of_term t with

  (* Top symbol is a select operator *)
  | T.Node (s, _ :: _ ) -> s == Symbol.s_store
                                 
  | _ -> false

(* Return true if the term is an application of the ite operator *)
let is_ite t = match node_of_term t with

  (* Top symbol is an ite operator *)
  | T.Node (s, _) -> Symbol.is_ite s

  | _ -> false

(* Return the indexes of the select operator 

   The array argument of a select is either another select operation
   or a variable. For the expression [(select (select A j) k)] return
   the pair [A] and [[j; k]]. *)
let rec indexes_and_var_of_select' accum t =
  match node_of_term t with 
  | T.FreeVar v -> (v, accum)
  | T.Node (s, a :: li) when Symbol.is_select s -> 
    indexes_and_var_of_select' (li @ accum) a
  | T.Annot (t, _) ->  indexes_and_var_of_select' accum t
  |  _ -> invalid_arg "indexes_of_select"

(* Return the indexes of the select operator *)
let indexes_and_var_of_select t = indexes_and_var_of_select' [] t

let rec array_and_indexes_of_select' accum t =
  match node_of_term t with 
  | T.Node (s, a :: li) when Symbol.is_select s -> 
    array_and_indexes_of_select' (li @ accum) a
  | T.Annot (t, _) ->  array_and_indexes_of_select' accum t
  | _ -> t, accum

(* Return the indexes of the select operator *)
let array_and_indexes_of_select t = array_and_indexes_of_select' [] t


let rec var_of_select_store t =
  match node_of_term t with 
  | T.FreeVar v -> v
  | T.Node (s, a :: _) when Symbol.is_select s -> var_of_select_store a
  | T.Node (s, a :: _) when s == Symbol.s_store -> var_of_select_store a
  | T.Annot (t, _) -> var_of_select_store t
  |  _ -> invalid_arg "var_of_select_store"


(* ********************************************************************* *)
(* Hashtables, maps and sets                                             *)
(* ********************************************************************* *)


(* Comparison function on terms *)
let compare = T.compare


(* Equality function on terms *)
let equal = T.equal


(* Hashing function on terms *)
let hash = T.hash 


(* Unique identifier for term *)
let tag = T.tag


(* Hashtable *)
module TermHashtbl = Hashtbl.Make (T)


(* Set 

   TODO: Try patricia trees over hashcons tags for sets *)
module TermSet = Set.Make (T)


(* Map *)
module TermMap = Map.Make (T)


(* ********************************************************************* *)
(* Pretty-printing                                                       *)
(* ********************************************************************* *)


(* Pretty-print a term *)
let pp_print_term ppf t = T.pp_print_term ppf t

(* Pretty-print a hashconsed term to the standard formatter *)
let print_term t = pp_print_term Format.std_formatter t

(* Return a string representation of a term *)
let string_of_term t = string_of_t pp_print_term t

(* Pretty-print a term *)
let pp_print_lambda ppf t = T.pp_print_lambda ppf t

(* Pretty-print a hashconsed term to the standard formatter *)
let print_lambda t = pp_print_lambda Format.std_formatter t

(* Return a string representation of a term *)
let string_of_lambda t = string_of_t pp_print_lambda t


(* ********************************************************************* *)
(* Folding and utility functions on terms                                *)
(* ********************************************************************* *)

(*
(* Evaluate a term bottom-up right-to-left *)
let eval = T.eval 
*)

(* Evaluate a term bottom-up right-to-left, given the flattened term
   as argument *)
let eval_t = T.eval_t 

(* Evaluate a term bottom-up right-to-left, given the flattened term
   as argument *)
let eval_lambda = T.eval_lambda

(* Partialy evaluate a term bottom-up right-to-left, given the flattened term
   as argument *)
let partial_eval_lambda = T.partial_eval_lambda

(* Bottom-up right-to-left map of the term 

   Must hashcons bottom-up since term was destructed and not all terms
   are necessarily in the hashcons table. *)
let map = T.map


(* ********************************************************************* *)
(* Type checking for terms                                               *)
(* ********************************************************************* *)


(* Return the type of a term node 

   TODO: handle IntRange type correctly 
*)
let rec type_of_term' t = match T.destruct t with

  (* Return declared type of variable *)
  | T.Var v -> Var.type_of_var v

  (* Return type of a constant *)
  | T.Const s -> 

    (

      (* Get symbol *)
      match Symbol.node_of_symbol s with 

        (* Boolean constants *)
        | `TRUE 
        | `FALSE -> Type.mk_bool ()
            
        (* Integer constant *)
        | `NUMERAL _ -> Type.mk_int ()

        (* Real constant *)
        | `DECIMAL _ -> Type.mk_real ()

        (* Unsigned bitvector constant *)
        | `UBV b -> Type.mk_ubv (Bitvector.length_of_bitvector b)

        (* Bitvector constant *)
        | `BV b -> Type.mk_bv (Bitvector.length_of_bitvector b)
        
        (* Uninterpreted constant *)
        | `UF s -> UfSymbol.res_type_of_uf_symbol s

        (* No other symbols are nullary *)
        | _ -> assert false 

    )

  (* Return type of a function application *)
  | T.App (s, l) -> 
    
    (

      (* Get symbol *)
      match Symbol.node_of_symbol s with 

        (* Boolean-valued functions *)
        | `NOT 
        | `IMPLIES
        | `AND
        | `OR
        | `XOR
        | `IS_INT
        | `EQ
        | `DISTINCT
        | `LEQ
        | `LT
        | `GEQ
        | `GT
        | `DIVISIBLE _ -> Type.mk_bool ()

        | `BVULT 
        | `BVULE
        | `BVUGT
        | `BVUGE
        | `BVSLT 
        | `BVSLE
        | `BVSGT
        | `BVSGE -> Type.mk_bool ()

        (* Integer-valued functions *)
        | `TO_INT
        | `SBV_TO_INT
        | `MOD
        | `ABS
        | `INTDIV
        | `BV2NAT
        | `UBV_TO_INT -> Type.mk_int ()
        | `TO_UBV n -> Type.mk_ubv n

        | `TO_BV n -> Type.mk_bv n

        (* Real-valued functions *)
        | `TO_REAL
        | `DIV -> Type.mk_real ()
      
            
        (* Array-valued function *)
        | `SELECT _ (* ty_array *) ->
             
          (match l with
           | a :: _ -> Type.elem_type_of_array (type_of_term' a)
           | _ -> assert false)

        (* The array type of a constant array, not the type of its
           value *)
        | `CONST_ARRAY ty_array ->

          (match l with
           | [_] -> ty_array
           | _ -> assert false)

        (* Bitvector-valued function *)
        | `BVEXTRACT (i, j) -> 
          
          (match l with

          | [a] -> (match (Type.node_of_type (type_of_term' a)) with

            | Type.BV _ -> 
              (* Compute width of resulting bitvector *)
              Type.mk_bv ((Numeral.to_int i) - (Numeral.to_int j) + 1)
            | Type.UBV _ -> 
              (* Compute width of resulting bitvector *)
              Type.mk_ubv ((Numeral.to_int i) - (Numeral.to_int j) + 1)
            | _ -> assert false)

          | _ -> assert false)

        | `BVCONCAT -> 

          (match l with 

            | fst :: _ ->

              let new_size =
                List.fold_left (fun acc a ->
                  match Type.get_bv_size (type_of_term' a) with
                  | Some s -> acc + s
                  | None -> assert false
                ) 0 l
              in

              if Type.is_bitvector (type_of_term' fst) then
                Type.mk_bv new_size
              else
                Type.mk_ubv new_size

            | _ -> assert false)

        | `BVSIGNEXT i | `BVZEROEXT i ->

          (match l with
          
            | [a] ->
              
              (match Type.node_of_type (type_of_term' a) with
                | Type.BV j -> Type.mk_bv ((Numeral.to_int i) + j)
                | Type.UBV j -> Type.mk_ubv ((Numeral.to_int i) + j)
                | _ -> assert false)
                
            | _ -> assert false)
      
        (* Return type of first argument *)
        | `MINUS
        | `PLUS
        | `TIMES -> 

          (match l with 
              
            (* Function must be at least binary *)
            | a :: _ -> type_of_term' a
            | _ -> assert false)


        | `BVNOT
        | `BVNEG -> 
          (match l with 

            (* Function must be unary *)
            | [a] -> type_of_term' a
            | _ -> assert false) 

        | `BVAND
        | `BVOR
        | `BVXOR
        | `BVADD
        | `BVSUB
        | `BVMUL
        | `BVUDIV
        | `BVSDIV
        | `BVUREM
        | `BVSREM
        | `BVSMOD
        | `BVSHL
        | `BVLSHR 
        | `BVASHR ->

          (match l with

            (* Function must be binary *)
            | a :: _ -> type_of_term' a
            | _ -> assert false)

        | `STORE -> 

          (match l with 
              
            (* Function must be ternary *)
            | [a; _; _] -> type_of_term' a
            | _ -> assert false)


        (* Return type of second argument *)
        | `ITE -> 

          (match l with 

            (* ite must be ternary *)
            | [_; a; _] -> type_of_term' a
            | _ ->
              (* Format.eprintf "%a@." pp_print_term t; *)
              assert false)
            
        (* ADT tester: always returns bool *)
        | `IsConstructor _ -> Type.mk_bool ()

        (* ADT selector: result type is stored in the symbol *)
        | `Selector (_, result_type) -> result_type

        (* Uninterpreted constant *)
        | `UF s -> UfSymbol.res_type_of_uf_symbol s
  
        (* Ill-formed terms *)
        | `TRUE
        | `FALSE
        | `NUMERAL _
        | `DECIMAL _ 
        | `UBV _ 
        | `BV _ -> assert false

    )

  (* Return type of term *)
  (* | T.Attr (t, _) -> type_of_term t *)

let type_of_term t =
  match node_of_term t with
  | T.Exists _ | T.Forall _ -> Type.t_bool
  | _ -> type_of_term' t

(* Type checking disabled

   TODO: re-implement this with a function Types.subtype and allow
   IntRange as subtype of Int etc.

(* Return true of the list of types is valid for the symbol *)
let type_check_app s a = 

  match Symbol.node_of_symbol with

    (* Nullary function symbols *)
    | `TRUE
    | `FALSE
    | `NUMERAL _
    | `DECIMAL _
    | `UBV _
    | `BV _
        when List.length a = 0 -> true

    (* Unary polymorphic function symbols *)
    | `ATTR _
        when List.length a = 1 -> true

    (* Unary function of Boolean arguments *)
    | `NOT
        when a = [Type.Bool] -> true

    (* Unary function symbols of integer arguments *)
    | `ABS 
    | `TO_REAL 
    | `DIVISIBLE _ 
        when a = [Type.Int] -> true

    (* Unary function symbols of real arguments *)
    | `IS_INT 
    | `TO_INT 
        when a = [Type.Real] -> true

    (* Variadic, but at least binary function symbols of Boolean arguments *)
    | `IMPLIES 
    | `AND 
    | `OR 
    | `XOR 
        when 
          (List.for_all (Type.compatible Type.Bool) a) && 
            List.length a >= 2 -> true

    (* Ternary function symbol with first argument boolean and second
     and third arguments of identical type *)
    | `ITE -> 
      (match a with 
        | [p; t; f] 
            when 
              p = Type.Bool && 
              (Type.compatible t f) && 
              (Type.compatible f t) -> true
        | _ -> false)
        
  (* Polymorphic, variadic but at least binary function symbols with
     arguments of equal types *)
  | { Hashcons.node = `EQ }
  | { Hashcons.node = `DISTINCT }
      when List.length a >= 2 
        && (List.for_all (Type.compatible (List.hd a)) a) -> true

  (* Variadic but at least unary function symbols of all real or all
     integer arguments *)
  | { Hashcons.node = `MINUS }
      when List.length a >= 1 
        && 
          (match List.hd a with 
            | Type.Real 
            | Type.Int -> true 
            | _ -> false)
        && (List.for_all (Type.compatible (List.hd a)) a) -> true
    
  (* Variadic, but at least binary function symbols of all real or all
     integer arguments *)
  | { Hashcons.node = `PLUS }
  | { Hashcons.node = `TIMES }
  | { Hashcons.node = `LEQ }
  | { Hashcons.node = `LT }
  | { Hashcons.node = `GEQ }
  | { Hashcons.node = `GT }
      when List.length a >= 2
        && 
          (match List.hd a with 
            | Type.Real 
            | Type.Int -> true 
            | _ -> false)
        && (List.for_all (Type.compatible (List.hd a)) a) -> true

  (* Variadic, but at least binary function symbols of real arguments *)
  | { Hashcons.node = `DIV }
      when (List.for_all (Type.compatible Type.Real) a) && List.length a >= 2 -> true
    
  (* Variadic, but at least binary function symbols of integer arguments *)
  | { Hashcons.node = `INTDIV }
  | { Hashcons.node = `MOD }
      when (List.for_all (Type.compatible Type.Int) a) && List.length a >= 2 -> true


  (* Function symbol with a defined signature of fixed arity *)
  | { Hashcons.node = `UF s }
      when (UfSymbol.arg_type_of_uf_symbol s) = a -> true

  | _ -> false

*)

(* ********************************************************************* *)
(* Constructors                                                          *)
(* ********************************************************************* *)


(* Return a hashconsed constant *)
let mk_const = T.mk_const


(* Return a hashconsed variable with an empty index *)
let mk_var = T.mk_var


(* Return a hashconsed function application

   TODO: type check arguments *)
let mk_app = T.mk_app
      

(* Return a hashconsed tree *)
let mk_term = T.mk_term


(* Return a hashconsed tree *)
let mk_lambda = T.mk_lambda


(* Return a hashconsed let binding *)
let mk_let  = T.mk_let

(* Return a hashconsed chain of let bindings *)
let mk_let_chain = T.mk_let_chain


(* Return a hashconsed existentially quantified term *)
let mk_exists ?(fundef=false) vars t =
  let t =
    if fundef then T.mk_annot t TermAttr.fundef
    else t
  in
  T.mk_exists vars t


(* Return a hashconsed universally quantified term *)
let mk_forall ?(fundef=false) vars t =
  let t =
    if fundef then T.mk_annot t TermAttr.fundef
    else t
  in
  T.mk_forall vars t


(* Import a term from a different instance into this hashcons table *)
let import = T.import 

(* Import a term from a different instance into this hashcons table *)
let import_lambda = T.import_lambda 

(* Flatten top node of term *)
let construct = T.construct

(* Returns true if the lamda expression is the identity, i.e. lambda x.x *)
let is_lambda_identity l =
  try
    let v = Var.mk_fresh_var Type.t_bool in
    let tv = mk_var v in
    let lv = eval_lambda l [tv]
             |> destruct
             |> construct
    in
    equal tv lv
  with Invalid_argument _ -> false


(* The subterms of a term without lets that it uses more than once, each
   counted once *)
let count_uses t =
  let uses = TermHashtbl.create 97 in
  let rec count t =
    match T.destruct t with
    | T.App (_, args) ->
      let n = try TermHashtbl.find uses t with Not_found -> 0 in
      TermHashtbl.replace uses t (n + 1) ;
      if n = 0 then List.iter count args
    | _ -> ()
  in
  count t ;
  uses

let share_subterms t =
  let uses = count_uses t in
  if not (TermHashtbl.fold (fun _ n shared -> shared || n > 1) uses false)
  then t
  else (
    (* Rebuild the term bottom up with a variable for each shared subterm,
       bound at the level after the levels of the shared subterms it
       uses, so that each is in the scope of the ones it needs *)
    let rebuilt = TermHashtbl.create 97 in
    let bindings = ref [] in
    let rec rebuild t =
      match TermHashtbl.find_opt rebuilt t with
      | Some r -> r
      | None ->
        let r =
          match T.destruct t with
          | T.App (s, args) ->
            let args = List.map rebuild args in
            let level = List.fold_left (fun l (l', _) -> max l l') 0 args in
            let t' = mk_app s (List.map snd args) in
            if TermHashtbl.find uses t > 1 then (
              let v = Var.mk_fresh_var (type_of_term t) in
              bindings := (level, v, t') :: !bindings ;
              level + 1, mk_var v
            )
            else level, t'
          | _ -> 0, t
        in
        TermHashtbl.add rebuilt t r ;
        r
    in
    let depth, body = rebuild t in
    let at_level = Array.make depth [] in
    List.iter (fun (l, v, t') -> at_level.(l) <- (v, t') :: at_level.(l))
      !bindings ;
    mk_let_chain (Array.to_list at_level) body
  )

(* One traversal, with the term of each let binding evaluated once for
   all its uses: destructing every node would distribute each let over
   its body, from every let of a chain down, as a solver writes a formula
   with shared subterms. The atoms of a subterm are a set, empty under an
   application that is not Boolean. The evaluation substitutes the lets,
   so an atom is given its lets back for the subterms it shares, as
   compact to write as it was read. *)
let get_atoms t =
  let is_bool t = type_of_term t == Type.mk_bool () in
  eval_t
    (fun flat atoms ->
      let t = T.construct flat in
      match flat with
      | T.Const _ | T.Var _ ->
        if is_bool t then TermSet.singleton t else TermSet.empty
      | T.App _ ->
        if is_bool t then
          let atoms = List.fold_left TermSet.union TermSet.empty atoms in
          if TermSet.is_empty atoms then TermSet.singleton (share_subterms t)
          else atoms
        else TermSet.empty)
    t


(* Is the term a Boolean atom? *)
let is_atom t = match T.destruct t with 

  (* Function application *)
  | T.App (_, l) -> 

    (* Must be of Boolean type *)
    (type_of_term t == Type.mk_bool ()) &&

    (* All subterms must be not Boolean *)
    (List.for_all
       (function e -> 
         T.eval_t ~fail_on_quantifiers:false 
           (function 

             (* Function application *)
             | T.App (_, l) as f -> 

               (function r -> 

                 (* Must not be of Boolean type *)
                 (not 
                    (type_of_term (T.construct f) == 
                       Type.mk_bool ())) &&

                 (* All subterms must not be of Boolean type *)
                 (List.for_all
                    (function t -> 
                      not (type_of_term t == Type.mk_bool ()))
                    l) &&

                 (* All subterms must be atoms *)
                 (List.fold_left (fun a e -> a && e) true r))

             (* Constant must not be of Boolean type *)
             | T.Const _ as f -> 

               (function 
                 | [] -> 
                   (not 
                      (type_of_term (T.construct f) == 
                         Type.mk_bool ()))
                 | _ -> assert false)

             (* Variable must not be of Boolean type *)
             | T.Var v -> 

               (function 
                 | [] -> 
                   (not (Var.type_of_var v == Type.mk_bool ()))
                 | _ -> assert false)

             (* Annotated term *)
             (* | T.Attr (t, _) -> (function _ -> is_atom t) *))

           e)
       l)

  (* A constant is a Boolean atom if it is of Boolean type *)
  | T.Const _ -> type_of_term t == Type.mk_bool ()

  (* A variable is a Boolean atom if it is of Boolean type *)
  | T.Var v -> Var.type_of_var v == Type.mk_bool ()

  (* Annotated term *)
  (* | T.Attr (t, _) -> is_atom t *)



(* Return true if the top symbol of the term is a negation *)
let is_negated term = match T.destruct term with
  | T.App (s, _) when s == Symbol.s_not -> true
  | _ -> false


(* Return a hashconsed constant *)
let mk_const_of_symbol_node s = 

  (* Hashcons the symbol and construct a constant term *)
  let s' = Symbol.mk_symbol s in mk_const s'


(* Return a hashconsed function application *)
let mk_app_of_symbol_node s a = 

  (* Hashcons the symbol and construct an application term *)
  let s' = Symbol.mk_symbol s in mk_app s' a


(* Return the hashconsed propositional constant true *)
let mk_true () = mk_const_of_symbol_node `TRUE


(* Keep a the hashconsed true as a value *)
let t_true = mk_true ()


(* Return the hashconsed propositional constant false *)
let mk_false () = mk_const_of_symbol_node `FALSE


(* Keep a the hashconsed false as a value *)
let t_false = mk_false ()


(* Hashcons a unary negation *)
let mk_not t = mk_app_of_symbol_node `NOT [t]


(* Hashcons an implication *)
let mk_implies = function
  | [] -> mk_false ()
  | [a] -> a
  | a -> mk_app_of_symbol_node `IMPLIES a


(* Hashcons an conjunction, accept nullary and unary conjunctions and
   convert to a propositional constant and return the single argument,
   respectively. *)
let mk_and = function
  | [] -> mk_true ()
  | [a] -> a
  | a -> mk_app_of_symbol_node `AND a 


(* Hashcons a disjunction, accept nullary and unary disjunctions and
   convert to a propositional constant and return the single argument,
   respectively. *)
let mk_or = function 
  | [] -> mk_false ()
  | [a] -> a 
  | a -> mk_app_of_symbol_node `OR a 


(* Hashcons an exclusive disjunction, fail if list of arguments is
   empty and if only one argument given return it. *)
let mk_xor = function
  | [] -> invalid_arg "Term.mk_xor"
  | [a] -> a
  | a -> mk_app_of_symbol_node `XOR a 


(* Hashcons an equation, a chain of equations for arity greater than
   binary *)
let mk_eq a = mk_app_of_symbol_node `EQ a


(* Hashcons an pairwise disjointness predicate *)
let mk_distinct a = mk_app_of_symbol_node `DISTINCT a


(* Hashcons a ternary if-then-else expression *)
let mk_ite p l r = mk_app_of_symbol_node `ITE [p; l; r]

(* Hashcons a unary minus or higher arity minus *)
let mk_minus a = mk_app_of_symbol_node `MINUS a

(* Hashcons an integer numeral *)
let mk_num n = (* mk_const_of_symbol_node (`NUMERAL n) *)
                
  (* Positive numeral or zero *)                
  if Numeral.(n >= zero) then           
                
    mk_const_of_symbol_node (`NUMERAL n)                
                
  else          
                
    (* Wrap a negative numeral in a unary minus *)              
    mk_minus [(mk_const_of_symbol_node (`NUMERAL (Numeral.(~- n))))]


(* Hashcons an integer numeral given an integer *)
let mk_num_of_int i = mk_num (Numeral.of_int i)


let mk_constr c = mk_num (Type.get_num_of_constr c)


(* Hashcons a real decimal *)
(* let mk_dec d = mk_const_of_symbol_node (`DECIMAL d) *)
let mk_dec d =

  (* Positive rational or zero *)               
  if Decimal.(d >= zero) then           
                
    mk_const_of_symbol_node (`DECIMAL d)                
                
  else          
                
    (* Wrap a negative rational in a unary minus *)             
    mk_minus [(mk_const_of_symbol_node (`DECIMAL (Decimal.(~- d))))]

(*

(* Hashcons a floating-point decimal given a float *)
let mk_dec_of_float = function

  (* Positive decimal *)
  | f when f >= 0. -> 
    mk_const_of_symbol_node (`DECIMAL (decimal_of_float f))

  (* Negative decimal *)
  | f -> 
    mk_minus [mk_const_of_symbol_node (`DECIMAL (decimal_of_float (-. f)))]
*)


(* Hashcons an unsigned bitvector *)
let mk_ubv b = mk_const_of_symbol_node (`UBV b)

(* Hashcons a bitvector *)
let mk_bv b = mk_const_of_symbol_node (`BV b)


(* Hashcons a signed bitvector addition *)
let mk_bvadd = function
  | [] -> invalid_arg "Term.mk_bvadd"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVADD a

(* Hashcons a signed bitvector subtraaction *)
let mk_bvsub = function
  | [] -> invalid_arg "Term.mk_bvsub"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVSUB a

(* Hashcons a bitvector multiplication *)
let mk_bvmul = function
  | [] -> invalid_arg "Term.mk_bvmul"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVMUL a

(* Hashcons a bitvector division *)
let mk_bvudiv = function
  | [] -> invalid_arg "Term.mk_bvdiv"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVUDIV a

(* Hashcons a bitvector signed division *)
let mk_bvsdiv = function
  | [] -> invalid_arg "Term.mk_bvsdiv"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVSDIV a

(* Hashcons a bitvector modulus *)
let mk_bvurem = function
  | [] -> invalid_arg "Term.mk_bvurem"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVUREM a

(* Hashcons a bitvector signed modulus *)
let mk_bvsrem = function
  | [] -> invalid_arg "Term.mk_bvsrem"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVSREM a

(* Hashcons a signed bitvector remainder with the sign of the divisor *)
let mk_bvsmod = function
  | [] -> invalid_arg "Term.mk_bvsmod"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVSMOD a

(* Hashcons a bitvector conjunction *)
let mk_bvand = function
  | [] -> invalid_arg "Term.mk_bvand"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVAND a

(* Hashcons a bitvector disjunction *)
let mk_bvor = function
  | [] -> invalid_arg "Term.mk_bvor"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVOR a

let mk_bvxor = function
  | [] -> invalid_arg "Term.mk_bvxor"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVXOR a

(* Hashcons a BV concatenation *)
let mk_bvconcat a b = mk_app_of_symbol_node `BVCONCAT [a;b]

(* Hashcons a bitwise negation *)
let mk_bvnot t = mk_app_of_symbol_node `BVNOT [t]

(* Hashcons a bitvector negation (2's complement) *)
let mk_bvneg t = mk_app_of_symbol_node `BVNEG [t]

(* Hashcons a bitvector left shift *)
let mk_bvshl = function
  | [] -> invalid_arg "Term.mk_bvshl"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVSHL a

(* Hashcons a bitvector logical right shift *)
let mk_bvlshr = function
  | [] -> invalid_arg "Term.mk_bvlrshr"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVLSHR a

(* Hashcons a bitvector arithmetic right shift *)
let mk_bvashr = function
  | [] -> invalid_arg "Term.mk_bvarshr"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVASHR a

(* Hashcons an unsigned bitvector less-than comparison *)
let mk_bvult = function
  | [] -> invalid_arg "Term.mk_bvult"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVULT a

(* Hashcons an unsigned bitvector less-than-or-equal-to comparison *)
let mk_bvule = function
  | [] -> invalid_arg "Term.mk_bvule"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVULE a

(* Hashcons an unsigned bitvector greater-than comparison *)
let mk_bvugt = function
  | [] -> invalid_arg "Term.mk_bvugt"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVUGT a

(* Hashcons an unsigned bitvector greater-than-or-eqaul-to comparison *)
let mk_bvuge = function
  | [] -> invalid_arg "Term.mk_bvuge"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVUGE a

(* Hashcons a bitvector less-than comparison *)
let mk_bvslt = function
  | [] -> invalid_arg "Term.mk_bvslt"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVSLT a

(* Hashcons a bitvector less-than-or-equal-to comparison *)
let mk_bvsle = function
  | [] -> invalid_arg "Term.mk_bvsle"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVSLE a

(* Hashcons a bitvector greater-than comparison *)
let mk_bvsgt = function
  | [] -> invalid_arg "Term.mk_bvsgt"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVSGT a

(* Hashcons a bitvector greater-than-or-eqaul-to comparison *)
let mk_bvsge = function
  | [] -> invalid_arg "Term.mk_bvsge"
  | [a] -> a
  | a -> mk_app_of_symbol_node `BVSGE a

(* Hashcons an addition *)
let mk_plus = function
  | [] -> invalid_arg "Term.mk_plus"
  | [a] -> a
  | a -> mk_app_of_symbol_node `PLUS a


(* Hashcons a multiplication *)
let mk_times = function
  | [] -> invalid_arg "Term.mk_times"
  | [a] -> a
  | a -> mk_app_of_symbol_node `TIMES a


(* Hashcons a real division *)
let mk_div = function
  | [] -> invalid_arg "Term.mk_div"
  | [a] -> a
  | a -> mk_app_of_symbol_node `DIV a


(* Hashcons an integer division *)
let mk_intdiv = function
  | [] -> invalid_arg "Term.mk_intdiv"
  | [a] -> a
  | a -> mk_app_of_symbol_node `INTDIV a


(* Hashcons a binary modulus operator *)
let mk_mod a b = mk_app_of_symbol_node `MOD [a; b]


(* Hashcons a unary absolute value function *)
let mk_abs t = mk_app_of_symbol_node `ABS [t]


(* Hashcons a binary less than or equal relation, a chain of relation
   for higher arities *)
let mk_leq = function
  | [] | [_] -> invalid_arg "Term.mk_leq"
  | a -> mk_app_of_symbol_node `LEQ a


(* Hashcons a binary less than relation, a chain of relation for higher
   arities *)
let mk_lt  = function
  | [] | [_] -> invalid_arg "Term.mk_lt"
  | a -> mk_app_of_symbol_node `LT a


(* Hashcons a binary greater than or equal relation, a chain of relations
   for higher arities *)
let mk_geq  = function
  | [] | [_] -> invalid_arg "Term.mk_geq"
  | a -> mk_app_of_symbol_node `GEQ a


(* Hashcons a binary greater than relation, a chain of relations for
   higher arities *)
let mk_gt  = function
  | [] | [_] -> invalid_arg "Term.mk_gt"
  | a -> mk_app_of_symbol_node `GT a


(* Hashcons a unary conversion to a real decimal *)
let mk_to_real t = mk_app_of_symbol_node `TO_REAL [t]


(* Hashcons a unary conversion to an integer numeral *)
let mk_to_int t = mk_app_of_symbol_node `TO_INT [t]

(* Hashcons a unary conversion to an unsigned bv numeral *)
let mk_to_ubv n t = mk_app_of_symbol_node (`TO_UBV n) [t]

(* Hashcons a unary conversion to a signed bv numeral *)
let mk_to_bv n t = mk_app_of_symbol_node (`TO_BV n) [t]

(* Hashcons a BV extraction *)
let mk_bvextract i j t = mk_app_of_symbol_node (`BVEXTRACT (i, j)) [t]

(* Hashcons a BV sign extension *)
let mk_bvsignext i t = mk_app_of_symbol_node (`BVSIGNEXT i) [t]

(* Hashcons a zero extension of a bitvector by [i] bits *)
let mk_bvzeroext i t = mk_app_of_symbol_node (`BVZEROEXT i) [t]

(* Hashcons a unary conversion from unsigned bitvector to an integer numeral *)
let mk_ubv_to_int t = 
  if Flags.support_new_bv_cast_operators () then
    mk_app_of_symbol_node `UBV_TO_INT [t]
  else 
    mk_app_of_symbol_node `BV2NAT [t]

let mk_bv2nat t = 
  mk_app_of_symbol_node `BV2NAT [t]

(* The value of a signed bitvector, from that of the unsigned one *)
let mk_signed_bv2nat bit_width t =
  (* 2^64 is not an OCaml integer *)
  let max_val =
    Numeral.of_big_int Big_int.(shift_left_big_int unit_big_int bit_width)
  in
  let width_minus_1 = bit_width - 1 |> Numeral.of_int in
  mk_ite (mk_eq [mk_bvextract width_minus_1 width_minus_1 t; mk_ubv (Bitvector.zero 1)])
         (mk_bv2nat t) 
         (mk_minus [mk_bv2nat t; mk_num max_val])

(* Hashcons a unary conversion from a signed bitvector to an integer numeral *)
let mk_bv_to_int bit_width t = 
  if Flags.support_new_bv_cast_operators () then
    mk_app_of_symbol_node `SBV_TO_INT [t]
  else 
    mk_signed_bv2nat bit_width t

(* Hashcons a predicate for coincidence of a real with an integer *)
let mk_is_int t = mk_app_of_symbol_node `IS_INT [t]


(* Hashcons a divisibility predicate for the given divisor *)
let mk_divisible n t = mk_app_of_symbol_node (`DIVISIBLE n) [t]

(* Hashcons an array read *)
let mk_select a i = mk_app_of_symbol_node (`SELECT (type_of_term a)) [a; i]

(* Hashcons array store *)
let mk_store a i v =
  mk_app_of_symbol_node `STORE [a; i; v]

let mk_const_array t v = mk_app_of_symbol_node (`CONST_ARRAY t) [v]

(* Generate a new tag, in the range of the calling domain, so that the
   names of the named terms of two domains stay apart without either
   depending on the other. *)
let newid_key =
  Domain.DLS.new_key (fun () -> ref (Lib.fresh_name_base ()))

let newid () =
  let r = Domain.DLS.get newid_key in
  r := !r + 1 ;
  !r


(* Hashcons a named term *)
let mk_named t = 

  (* Name term with its unique tag *)
  let n = newid () in

  (* Return name and named term

     Order pair in this way to put it an association list *)
  (n, T.mk_annot t (TermAttr.mk_named "t" n))


let set_inter_group t g =
  T.mk_annot t (TermAttr.mk_interp_group g)


(* Hashcons a named term *)
let mk_named_unsafe t s n = 

  (* Reject namespace used by mk_named to avoid clashes *)
  if s = "t" then raise (Invalid_argument "mk_named_unsafe") else
    
    (* Return named term *)
    T.mk_annot t (TermAttr.mk_named s n)


let mk_is_constructor ctor_name arg =
  mk_app_of_symbol_node (`IsConstructor ctor_name) [arg]

let mk_selector selector_name result_type arg =
  mk_app_of_symbol_node (`Selector (selector_name, result_type)) [arg]

(* Hashcons an uninterpreted function or constant *)
let mk_uf s = function 

  (* Create a constant for an empty list of arguments *)
  | [] -> mk_const_of_symbol_node (`UF s)

  (* Create a function application for non-empty list of arguments *)
  | a -> mk_app_of_symbol_node (`UF s) a

   
(* Hashcons a propositional constant *)
let mk_bool = function 
  | true -> mk_const_of_symbol_node `TRUE
  | false -> mk_const_of_symbol_node `FALSE


(* Hashcons an increment of the term one *)
let mk_succ t = mk_app_of_symbol_node `PLUS [t; (mk_num_of_int 1)]


(* Hashcons a decrement of the term by one *)
let mk_pred t = mk_app_of_symbol_node `MINUS [t; (mk_num_of_int 1)]


(* Hashcons a negation of the term, avoiding double negation *)
let negate t = match T.destruct t with 

  (* Top symbol is a negation, then remove negation 

     Must hashcons bottom-up since term was destructed and not all
     terms are necessarily in the hashcons table. *)
  | T.App (s, [t]) when s == Symbol.s_not -> t

  (* Top symbol is not a negation, then negate given term *)
  | _ -> mk_not t



(* Negates a term by modifying the top node if it is a uminus or an
   arithmetic constant. *)
let mk_minus_simplify t = match T.destruct t with

  | T.Const symb ->
     ( match Symbol.node_of_symbol symb with

       (* Int constants. *)
       | `NUMERAL n -> mk_num Numeral.(~- n)
       (* Real constants. *)
       | `DECIMAL n -> mk_dec Decimal.(~- n)
       | _ -> mk_minus [ t ] )

  | T.App (symb, kids) ->
     ( match Symbol.node_of_symbol symb, kids with

       (* Top symbol is a unary minus, removing it. *)
       | `MINUS, [term] -> term

       | _ -> mk_minus [ t ] )

  (* Top symbol is not a negation, then negate given term *)
  | _ -> mk_minus [ t ]


(* Negates a term by modifying the top node if it is a bvneg or an
   machine integer constant. *)
let mk_bvneg_simplify t = match T.destruct t with

  | T.Const symb ->
     ( match Symbol.node_of_symbol symb with

       | `BV bv -> mk_bv (Bitvector.sbv_neg bv)

       | _ -> mk_bvneg t )

  | T.App (symb, kids) ->
     ( match Symbol.node_of_symbol symb, kids with

       (* Top symbol is a unary bvneg, removing it. *)
       | `BVNEG, [term] -> term

       | _ -> mk_bvneg t )

  (* Top symbol is not a negation, then negate given term *)
  | _ -> mk_bvneg t


(* Negates a term by modifying the top node if it is a not, true,
   false, or an arithmetic inequality. *)
let negate_simplify t = match T.destruct t with

  | T.Const symb ->
     ( match Symbol.node_of_symbol symb with

       (* Bool constants. *)
       | `TRUE -> t_false
       | `FALSE -> t_true
                     
       | _ -> mk_not t )

  | T.App (symb, kids) ->
     ( match Symbol.node_of_symbol symb, kids with

       (* Top symbol is a negation, removing it. *)
       | `NOT, [term] -> term

       (* Aritmetic inequalities. *)
       | `LEQ, kids -> mk_gt kids
       | `LT, kids -> mk_geq kids
       | `GT, kids -> mk_leq kids
       | `GEQ, kids -> mk_lt kids

       | _ -> mk_not t )

  (* Top symbol is not a negation, then negate given term *)
  | _ -> mk_not t


(* Remove negation if it is the topmost symbol *)
let unnegate t = match T.destruct t with

  (* Top symbol is a negation, then remove negation 

     Must hashcons bottom-up since term was destructed and not all
     terms are necessarily in the hashcons table. *)
  | T.App (s, [t]) when s == Symbol.s_not -> t

  (* Top symbol is not a negation, then return unchanged *)
  | _ -> t 


(* Convert (= 0 (mod t n)) to (divisble n t) *)
let mod_to_divisible term = 

  let mod_to_divisible' t_mod = 
    
    match T.node_of_t t_mod with 
      
      (* Term is (mod t s) *)
      | T.Node (s_mod, [t; t_const]) when s_mod = Symbol.s_mod ->
        
        (match T.node_of_t t_const with 
          
          (* Term is a numeral *)
          | T.Leaf n when Symbol.is_numeral n ->
            
            (* Return (divisible n t) *)
            mk_divisible (Symbol.numeral_of_symbol n) t
              
          (* Keep other terms unchanged *)
          | _ -> term)
        
      (* Keep other terms unchanged *)
      | _ -> term

  in
  
  match T.node_of_t term with
    
    (* Term is (= 0 t) or (= t 0) *)
    | T.Node (s_eq, [l; r])
      when s_eq == Symbol.s_eq && l == (mk_num_of_int 0) -> 

      mod_to_divisible' r

    | T.Node (s_eq, [l; r])
      when s_eq == Symbol.s_eq && r == (mk_num_of_int 0) ->

      mod_to_divisible' l
      
  (* Keep other terms unchanged *)
  | _ -> term


(* Convert (divisble n t) to (= 0 (mod t n)) *)
let divisible_to_mod term = 

  match T.node_of_t term with
    
    (* Term is a unary function application *)
    | T.Node (s_divisble, [t]) -> 

      (* Symbol is a divisibility symbol?  *)
      (match Symbol.node_of_symbol s_divisble with

        (* Convert to (= (mod t n) 0) *)
        | `DIVISIBLE n -> mk_eq [mk_mod t (mk_num n); mk_num_of_int 0]

        (* Keep other terms unchanged *)
        | _ -> term)

    (* Keep other terms unchanged *)
    | _ -> term 


(* Convert negative numerals and decimals to negative terms *)
let nums_to_pos_nums term = match T.node_of_t term with 

  | T.Leaf s -> 

    (match Symbol.node_of_symbol s with 

      (* Negative numeral *)
      | `NUMERAL n when Numeral.(n < zero) ->
        mk_minus [mk_num Numeral.(abs n)]
        
      (* Negative decimal *)
      | `DECIMAL n when Decimal.(n < zero) -> 
        mk_minus [mk_dec Decimal.(abs n)]

     (* Return other terms unchanged *)
      | _ -> term)

  (* Return other terms unchanged *)
  | _ -> term 


(* Add to offset of state variable instances *)
let bump_state i term = 

  (* Bump offset of state variables *)
  T.map
    (function _ -> function 
       | t when is_free_var t -> 
         mk_var 
           (let v = free_var_of_term t in
            Var.bump_offset_of_state_var_instance v i)
       | t -> t)
    term


(* Apply function to term for instants 0..k *)
let bump_and_apply_k f k term =

  let rec loop lbound ubound =
    if Numeral.(lbound > ubound) then ()
    else (
      bump_state lbound term |> f ;
      loop Numeral.(succ lbound) ubound
    )
  in

  if Numeral.(k >= zero)
  then loop Numeral.zero k
  else loop k Numeral.zero


(* Return all state variables in term *)
let state_vars_of_term term  = 

  eval_t ~fail_on_quantifiers:false 
    (function 
      | T.Var v -> 
        (function 
          | [] ->
            if Var.is_state_var_instance v || Var.is_const_state_var v then
              StateVar.StateVarSet.singleton 
                (Var.state_var_of_state_var_instance v)
            else StateVar.StateVarSet.empty
          | _ -> assert false)
      | T.Const _ -> 
        (function [] -> StateVar.StateVarSet.empty | _ -> assert false)
      | T.App _ ->
        List.fold_left
          StateVar.StateVarSet.union
          StateVar.StateVarSet.empty)
    term


(* Return all variables in term *)
let vars_of_term term = 

  (* Collect all variables in a set.

     Folding a quantified subterm opens it, so the variables it binds are met
     as free variables. They are not variables of [term], so drop them. *)
  eval_t ~fail_on_quantifiers:false 
    (function 
      | T.Var v when Var.is_binder_var v ->
        (function [] -> Var.VarSet.empty | _ -> assert false)
      | T.Var v -> 
        (function [] -> Var.VarSet.singleton v | _ -> assert false)
      | T.Const _ -> 
        (function [] -> Var.VarSet.empty | _ -> assert false)
      | T.App _ -> List.fold_left Var.VarSet.union Var.VarSet.empty)
    term


let select_symbols_of_term term =
  let selm = ref Symbol.SymbolSet.empty in
  map
    (fun _ t -> match node_of_term t with
      | T.Node (s, _) when Symbol.is_select s ->
        selm := Symbol.SymbolSet.add s !selm;
        t
      | _ -> t
    ) term
  |> ignore;
  !selm

(* Return true if a select occurs in the term, as [select_symbols_of_term]
   would find one, without rebuilding the term: each shared subterm is
   visited once, and the traversal stops at the first select *)
let has_select term =
  let exception Found in
  let visited = Hashtbl.create 97 in
  let rec has t =
    let tag = T.tag_of_t t in
    if not (Hashtbl.mem visited tag) then (
      Hashtbl.add visited tag ();
      match node_of_term t with
      | T.FreeVar _ | T.BoundVar _ | T.Leaf _ -> ()
      | T.Node (s, args) ->
        if Symbol.is_select s then raise Found;
        List.iter has args
      | T.Let (l, args) -> has_lambda l; List.iter has args
      | T.Exists l | T.Forall l -> has_lambda l
      | T.Annot (t, _) -> has t)
  and has_lambda l =
    let T.L (_, t) = T.node_of_lambda l in
    has t
  in
  try has term; false with Found -> true

(* Return the uninterpreted function symbols applied in a term; a symbol of
   arity zero is applied as a constant, i.e. a leaf *)
let uf_symbols_of_term term =
  let ufs = ref UfSymbol.UfSymbolSet.empty in
  map
    (fun _ t -> match node_of_term t with
      | T.Leaf s | T.Node (s, _) when Symbol.is_uf s ->
        ufs := UfSymbol.UfSymbolSet.add (Symbol.uf_of_symbol s) !ufs;
        t
      | _ -> t
    ) term
  |> ignore;
  !ufs

let select_terms term =
  eval_t ~fail_on_quantifiers:false
    (function 
      | T.App (s, _) as t when Symbol.is_select s ->
        fun _ -> TermSet.singleton (construct t)
      | _ -> List.fold_left TermSet.union TermSet.empty)
    term

(* Return set of state variables at given offsets in term *)
let state_vars_at_offset_of_term i term = 

  (* Collect all variables in a set *)
  eval_t ~fail_on_quantifiers:false
    (function 
      | T.Var v 
        when 
          Var.is_state_var_instance v &&
          Numeral.(Var.offset_of_state_var_instance v = i) -> 
        (function 
          | [] -> 
            StateVar.StateVarSet.singleton
              (Var.state_var_of_state_var_instance v)
          | _ -> assert false)
      | T.Var _ 
      | T.Const _ -> 
        (function [] -> StateVar.StateVarSet.empty | _ -> assert false)
      | T.App _ ->
        List.fold_left StateVar.StateVarSet.union StateVar.StateVarSet.empty)
    term

let indexes_of_state_var sv term =
  eval_t ~fail_on_quantifiers:false
    (fun t acc -> match t with
      | T.App (s, x :: indexes) when
          Symbol.is_select s &&
          ((match acc with [] :: _ -> false | _ -> true) ||
           (is_free_var x &&
            let vx = free_var_of_term x in
            Var.is_state_var_instance vx &&
            let svx = Var.state_var_of_state_var_instance vx in
            StateVar.equal_state_vars sv svx)) ->
        (match acc with
         | x :: r ->
           List.rev_append indexes (List.flatten x) :: (List.flatten r)
         | _ -> List.flatten acc)
      | _ -> List.flatten acc)
    term
  |> List.filter (fun l -> l <> [])

(* let indexes_of_state_var sv term = *)
(*   let inds = indexes_of_state_var sv term in *)
(*   Format.eprintf "indexes of %a IN %a ==@." *)
(*     StateVar.pp_print_state_var sv *)
(*     pp_print_term term; *)
(*   List.iter (fun l -> *)
(*       Format.eprintf "--@."; *)
(*       List.iter (Format.eprintf "  %a,@." pp_print_term) l) inds; *)
(*   inds *)


let push_select term =
  let rec push_select' i t =
    match destruct t with
    | T.App (s, args) -> (
      match Symbol.node_of_symbol s, args with
      | `ITE, [p; l; r] -> (
        mk_ite
          p
          (push_select' i l)
          (push_select' i r)
      )
      (* Array axiom: select (store a k v) i = ite (i = k) v (select a i).
         Left alone under the theory of arrays, which handles store natively *)
      | `STORE, [a; k; v] when not (Flags.Arrays.smt ()) -> (
        mk_ite
          (mk_eq [i; k])
          v
          (push_select' i a)
      )
      | _ -> (mk_select t i)
    )
    | _ -> (mk_select t i)
  in
  match destruct term with
  | T.App (s, args) -> (
    match Symbol.node_of_symbol s, args with
    | `SELECT _, [a; i] -> (
      push_select' i a
    )
    | _ -> term
  )
  | _ -> term


(* Return set of state variables at given offsets in term *)
let vars_at_offset_of_term i term = 

  (* Collect all variables in a set *)
  eval_t ~fail_on_quantifiers:false
    (function 
      | T.Var v 
        when 
          Var.is_state_var_instance v &&
          Numeral.(Var.offset_of_state_var_instance v = i) -> 
        (function 
          | [] -> Var.VarSet.singleton v
          | _ -> assert false)
      | T.Var _ 
      | T.Const _ -> 
        (function [] -> Var.VarSet.empty | _ -> assert false)
      | T.App _ -> 
        List.fold_left Var.VarSet.union Var.VarSet.empty
      (*| T.Attr (t, _) -> 
        (function [s] -> s | _ -> assert false)*))
    term


(* Return minimal and maximal offsets of state variable instances in term *)
let var_offsets_of_term expr = 
  
  let max_none e1 e2 = match e1, e2 with 
    | None, None -> None 
    | None, Some e 
    | Some e, None -> Some e
    | Some e1, Some e2 -> Some Numeral.(max e1 e2)
  in
      
  let min_none e1 e2 = match e1, e2 with 
    | None, None -> None 
    | None, Some e 
    | Some e, None -> Some e
    | Some e1, Some e2 -> Some Numeral.(min e1 e2)
  in
      
  let min_max_none (l1, u1) (l2, u2) = 
    (min_none l1 l2, max_none u1 u2) 
  in

  eval_t ~fail_on_quantifiers:false
    (function 
      | T.Var v when Var.is_state_var_instance v -> 
        (function 
          | [] -> 
            let o = Var.offset_of_state_var_instance v in
            (Some o, Some o)
          | _ -> assert false)

      | T.Const _
      | T.Var _ -> 
        (function [] -> (None, None) | _ -> assert false)

      | T.App _ -> 
        (function l -> List.fold_left min_max_none (None, None) l)

      (*| T.Attr _ -> (function [v] -> v | _ -> assert false)*))
    expr


(* Infix notation for constructors *)
module Abbrev = 
struct

  let ( ?%@ ) i = mk_num_of_int i

  let ( !@ ) t = mk_not t

  let ( =>@ ) a b = mk_implies [a; b]

  let ( &@ ) a b = mk_and [a; b]

  let ( |@ ) a b = mk_or [a; b]

  let ( =@ ) a b = mk_eq [a; b]

  let ( ~@ ) a = mk_minus [a]

  let ( -@ ) a b = mk_minus [a; b]

  let ( +@ ) a b = mk_plus [a; b]

  let ( *@ ) a b = mk_times [a; b]

  let ( //@ ) a b = mk_div [a; b]

  let ( /%@ ) a b = mk_div [a; b]

  let ( <=@ ) a b = mk_leq [a; b]

  let ( <@ ) a b = mk_lt [a; b]

  let ( >=@ ) a b = mk_geq [a; b]

  let ( >@ ) a b = mk_gt [a; b]

end

(*

(* Gets the term corresponding to [var] in [map] and bumps it if [var]
   is not a constant. Raises [Not_found] if [var] is not defined in
   [map]. *)
let term_of_var map var =
  
  (* Getting the state variable. *)
  let sv = Var.state_var_of_state_var_instance var in
  (* Getting corresponding state variable. *)
  let sv' = List.assq sv map in
  
  if StateVar.is_const sv
  then
    (* Original state var is a constant, new one should be to. *)
    Var.mk_const_state_var sv'
    |> mk_var
  else if StateVar.is_const sv' then
    (* New state var is a constant. *)
    Var.mk_const_state_var sv'
    |> mk_var
  else
    (* None of the state variables is constant. *)
    Var.mk_state_var_instance
      sv'
      (Var.offset_of_state_var_instance var)
    |> mk_var


(* Substitute state variables according a mapping. *)
let substitute_vars map =
  ( fun _ term ->

    (* Is the term a free variable? *)
    if is_free_var term then
      try
        (* Extracting state variable. *)
        free_var_of_term term
        (* Getting corresponding variable as a term, bumping if
           necessary. *)
        |> term_of_var map
      with
        (* Variable is not in map, nothing to do. *)
        Not_found -> term

    else
      (* Term is not a var, nothing to do. *)
      term )

(* Substitutes the free variables appearing in a term according to a
   state var mapping. *)
let substitute_variables mapping =
  substitute_vars mapping |> map

*)


(* Replace each state variable in the term *)
let map_state_vars f term = 

  map

    (fun  _ t -> 

       (* Only map free variables *)
       if is_free_var t then 

         (* Get free variable of term *)
         let v = free_var_of_term t in

         (* Return term of variable *)
         Var.map_state_var f v |> mk_var

       (* Return other terms unchanged *)
       else t)

    term

(* Replace each variable instance in the term *)
let map_vars f term = 

  map

    (fun  _ t -> 

       (* Only map free variables *)
       if is_free_var t then 

         (* Get free variable of term *)
         let v = free_var_of_term t in

         mk_var (f v)

       (* Return other terms unchanged *)
       else t)

    term


let convert_select term =

   (*Format.eprintf "convert select : %a : %a @." 
     pp_print_term term 
     Type.pp_print_type (type_of_term term); *)
  
  (* Don't encode if using the theory of arrays *)
  if Flags.Arrays.smt () then term
  else    
    map (fun _ t ->
        (* Term is a select operation, and not encoded already? The array of an
           encoded one may not be a variable any more: certification writes a
           state variable as a function of the step. *)
        if is_select t && not (Symbol.is_uf (node_symbol_of_term t)) then
          (* Get array variable and indexes of term *)
          let var, indexes = indexes_and_var_of_select t in
          (* Get indexes of type of variable *)
          let index_types =
            Var.type_of_var var |> Type.all_index_types_of_array in
          (* Skip if not all indexes of array in term *)
          if List.length indexes < List.length index_types then t
          else begin
            (* must not have more indexes than defined in type *)
            assert (List.length indexes = List.length index_types);
            (* Uninterpreted function application for array : first parameter is
               array and following parameters are indexes *)
            mk_uf (Var.encode_select var) (mk_var var :: indexes)
          end
        else t
      )
      term



let inst_bvars term =
  let vars = ref [] in
  let t' =
    map (fun _ t -> match node_of_term t with
        | T.BoundVar db ->
          let var =
            try List.assoc db !vars
            with Not_found ->
              let v = Var.mk_fresh_var Type.t_int
              (* TODO: (type_of_term t) *) in
              vars := (db, v) :: !vars;
              v in
          mk_var var
        | _ -> t
      ) term in
  let nvars = List.rev_map snd !vars in
  t', nvars



let partial_selects term =
  
  if Flags.Arrays.smt () || not (Flags.Arrays.recdef ()) then term, []
  else
    let partials_ufs = ref [] in
    let acc = ref [] in
    map (fun db t ->
        match node_of_term t with
        | T.Node (s, _ :: il) when Symbol.is_select s && db <> 0 ->
          let ufs = Symbol.uf_of_symbol s in
          let ty = UfSymbol.res_type_of_uf_symbol ufs in
          let ty_il = List.tl (UfSymbol.arg_type_of_uf_symbol ufs) in
          let partial_s_a = UfSymbol.mk_fresh_uf_symbol ty_il ty in
          let t' = mk_uf partial_s_a il in
          let partial_s_a_def = mk_eq [t'; t] in
          partials_ufs := partial_s_a :: !partials_ufs;
          acc := inst_bvars partial_s_a_def :: !acc;
          t'

        | T.Forall _ | T.Exists _ when !acc <> [] ->
          let cstrs = !acc in
          acc := [];
          mk_and (t ::
                  List.map (fun (t, vs) ->
                      if vs = [] then t else mk_forall vs t) cstrs)
          
        | _ -> t
      ) term,
    !partials_ufs



let reinterpret_select term =

  (* Don't decode if using the theory of arrays *)
  if Flags.Arrays.smt () then term
  else    
    map (fun _ t ->
        match node_of_term t with
        | T.Node (s, a :: il) when Symbol.is_select s ->
          (* Top symbol is a select operator *)
          List.fold_left mk_select a il
        | _ -> t
      )
      term


(* Subterms under a binder are not visited, so that no bound variable is
   taken out of its scope *)
let share term =
  let occurrences = TermHashtbl.create 17 in
  let rec count t =
    match node_of_term t with
    | T.Node (_, args) -> (
      match TermHashtbl.find_opt occurrences t with
      | Some n -> TermHashtbl.replace occurrences t (succ n)
      | None ->
        TermHashtbl.add occurrences t 1 ;
        List.iter count args)
    | _ -> ()
  in
  count term ;
  let rebuilt = TermHashtbl.create 17 in
  (* The bindings of each level, which use the variables of those below *)
  let levels = Hashtbl.create 17 in
  let fresh = ref 0 in
  (* The term with the variables of its subterms, and the number of levels
     it is in the scope of *)
  let rec rebuild t =
    match node_of_term t with
    | T.Node (s, args) -> (
      match TermHashtbl.find_opt rebuilt t with
      | Some res -> res
      | None ->
        let args, args_levels = List.map rebuild args |> List.split in
        let t' = mk_app s args in
        let level = List.fold_left max 0 args_levels in
        let res =
          if TermHashtbl.find occurrences t = 1 then t', level
          else (
            let v = Var.mk_binder_var (type_of_term t) !fresh in
            incr fresh ;
            let bindings =
              Hashtbl.find_opt levels level |> Option.value ~default:[]
            in
            Hashtbl.replace levels level ((v, t') :: bindings) ;
            mk_var v, succ level)
        in
        TermHashtbl.add rebuilt t res ;
        res)
    | _ -> t, 0
  in
  let term', depth = rebuild term in
  if depth = 0 then term
  else mk_let_chain (List.init depth (Hashtbl.find levels)) term'


let apply_subst sigma term =
  map (fun _ t ->
      match node_of_term t with
      | T.FreeVar v ->
        (try List.find (fun (v', _) -> Var.equal_vars v v') sigma |> snd
         with Not_found -> t)
      | _ -> t
    ) term




(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)


      
