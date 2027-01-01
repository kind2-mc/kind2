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

module HSM = HString.HStringMap

(* ********************************************************************** *)
(* Dummy and default values                                               *)
(* ********************************************************************** *)

(* Command line options *)
let cmd_line _ _ _ _ _ _ _ _ = [| |]

(* Dummy implementation *)
let check_sat_limited_cmd _ = failwith "Not implemented"

(* Dummy implementation *)
let check_sat_assuming_cmd _ = "check-sat-assuming"

(* Dummy implementation *)
let check_sat_assuming_supported () = Flags.Smt.check_sat_assume ()

(* Headers to send after creating solver instance *)
let headers _ = []

(* top level declaration to add to the solver *)
let prelude = []

(* Extension for trace file *)
let trace_extension = "smt2"

(* Comment deliminters for trace file *)
let comment_delims = ";;", ""


(* ********************************************************************** *)
(* Non-SMTLIB specific functions                                          *)
(* ********************************************************************** *)


(* Convert a hashconsed string to a Boolean value *)
let bool_of_hstring s = bool_of_string (HString.string_of_hstring s) 


(* SMTLIB keywords and operators recognized in S-expressions *)
let s_let = HString.mk_hstring "let"
let s_forall = HString.mk_hstring "forall"
let s_exists = HString.mk_hstring "exists"
let s_div = HString.mk_hstring "/"
let s_minus = HString.mk_hstring "-"
let s_index = HString.mk_hstring "_"
let s_as = HString.mk_hstring "as"
let s_const = HString.mk_hstring "const"
let s_int_to_bv = HString.mk_hstring "int_to_bv"
let s_int2bv = HString.mk_hstring "int2bv"
let s_nat2bv = HString.mk_hstring "nat2bv"
let s_extract = HString.mk_hstring "extract"
let s_is = HString.mk_hstring "is"
let s_signext = HString.mk_hstring "sign_extend"
let s_zeroext = HString.mk_hstring "zero_extend"
let s_define_fun = HString.mk_hstring "define-fun"
let s_declare_fun = HString.mk_hstring "declare-fun"


(* Conversions for gen_expr_of_string_sexpr

   Defaults for vanilla SMTLIB format are below, override in specific
   input formats.
*)
type expr_of_string_sexpr_conv =

  { (* String constant for prime symbol if there is one *) 
    prime_symbol : HString.t option;

    (* Conversion of an S-expression atom to a term *)
    const_of_atom : Var.t HSM.t -> HString.t -> Term.t;

    (* Conversion of a string to a symbol *)
    symbol_of_atom : HString.t -> Symbol.t;

    (* Conversion of an S-expression to a type *)
    type_of_sexpr : HStringSExpr.t -> Type.t;

    (* Conversion of an S-expression to an expression *)
    expr_of_string_sexpr : 
      expr_of_string_sexpr_conv -> 
      Var.t HSM.t ->
      HStringSExpr.t -> 
      Term.t;

    (* Conversion of an S-expression to a lambda abstraction *)
    expr_or_lambda_of_string_sexpr : 
      expr_of_string_sexpr_conv -> 
      Var.t HSM.t ->
      HStringSExpr.t -> 
      (HString.t * Model.value)
  }


module HSS = HString.HStringSet

(* The atoms of an S-expression that are not bound by a let or a quantifier
   in it, added to [acc]: a superset of the symbols it takes from the
   enclosing scope, since operators and constants are atoms too *)
let rec free_atoms bound acc = function
  | HStringSExpr.Atom a -> if HSS.mem a bound then acc else HSS.add a acc
  | HStringSExpr.List [HStringSExpr.Atom s; HStringSExpr.List v; t]
    when s == s_let || s == s_forall || s == s_exists ->
    let acc =
      if s == s_let then
        List.fold_left (fun acc -> function
          | HStringSExpr.List [_; e] -> free_atoms bound acc e
          | e -> free_atoms bound acc e)
          acc v
      else acc
    in
    let bound =
      List.fold_left (fun bound -> function
        | HStringSExpr.List (HStringSExpr.Atom n :: _) -> HSS.add n bound
        | _ -> bound)
        bound v
    in
    free_atoms bound acc t
  | HStringSExpr.List l -> List.fold_left (free_atoms bound) acc l


(* Convert a list of typed variables *)
let rec gen_bound_vars_of_string_sexpr
    ({ type_of_sexpr } as conv)
    b
    accum =

  function 

    (* All bindings consumed: return accumulator in original order *)
    | [] -> List.rev accum

    (* Take first binding *)
    | HStringSExpr.List [HStringSExpr.Atom v; t] :: tl -> 

      (* Get the type of the expression *)
      let var_type = type_of_sexpr t in

      (* Create a variable of the identifier and the type of the expression *)
      let tvar = Var.mk_free_var v var_type in

      (* Add bound expresssion to accumulator *)
      gen_bound_vars_of_string_sexpr conv b (tvar :: accum) tl

    (* Expression must be a pair *)
    | e :: _ -> 

      failwith 
        ("Invalid expression in let binding: " ^
         (string_of_t HStringSExpr.pp_print_sexpr e))


(* Normalize abstract type constant names to our convention *)
let normalize_abstract_const_name type_name smt_name =
  let s = HString.string_of_hstring smt_name in
  (* Try to extract a number from the SMT name *)
  let num =
    let regexp = Str.regexp "[0-9]+" in
    try
      (* Find the first occurrence of one or more digits *)
      let _ = Str.search_forward regexp s 0 in
      let matched = Str.matched_string s in
      int_of_string matched
    with
    | _ -> failwith ("Invalid abstract type value: " ^ s)
  in
  HString.mk_hstring (type_name ^ "." ^ string_of_int num)


(* The symbol [name] stands for applied to [arg], if it is a selector or a
   tester of the datatype of [arg]: neither is declared as an uninterpreted
   function. A tester is (_ is C) in SMT-LIB 2.6, but is-C before it. *)
let datatype_symbol name arg =
  let dt = Term.type_of_term arg in
  if not (Type.is_datatype dt) then None else
    Type.constructors_of_datatype dt
    |> List.find_map (fun (ctor, fields) ->
        if name = "is-" ^ ctor then
          Some (Symbol.mk_symbol (`IsConstructor ctor))
        else
          List.find_mapi (fun i ft ->
              if name <> Type.selector_name ctor i then None
              else
                Some (Symbol.mk_symbol
                  (`Selector (name, Type.resolve_datatype_ref dt ft))))
            fields)


(* Convert a string S-expression to an expression *)
let gen_expr_of_string_sexpr' 
    ({ prime_symbol;
       const_of_atom; 
       symbol_of_atom;
       expr_of_string_sexpr } as conv)
    bound_vars =

  function 

    (* An empty list *)
    | HStringSExpr.List [] -> 

      (* Cannot convert to an expression *)
      failwith "Invalid Nil in S-expression"


    (* A singleton list: treat as atom *)
    | HStringSExpr.List [e] -> 

      expr_of_string_sexpr conv bound_vars e

    (* A let binding, and the chain of lets directly nested in it.

       A solver writes a formula with shared subterms as a chain of
       thousands of lets of one binding each. Built one at a time, the
       lets take a time that grows faster than the square of their
       number, since a let is built by traversing its body; the chain is
       built at once with [Term.mk_let_chain], its bindings regrouped by
       dependency level (see [LetChain]). A let on its own is one level
       as it is. *)
    | HStringSExpr.List 
        ((HStringSExpr.Atom s) :: [HStringSExpr.List v; t]) 
      when s == s_let -> 

      let rec chain acc = function
        | HStringSExpr.List [HStringSExpr.Atom s; HStringSExpr.List v; t]
          when s == s_let -> chain (v :: acc) t
        | t -> List.rev acc, t
      in
      let lets, body = chain [v] t in
      let binding = function
        | HStringSExpr.List [HStringSExpr.Atom name; e] -> name, e
        | e ->
          failwith
            ("Invalid expression in let binding: " ^
             (string_of_t HStringSExpr.pp_print_sexpr e))
      in
      let levels =
        match List.map (List.map binding) lets with
        | [bindings] -> [bindings]
        | chain ->
          LetChain.segments ~name:Fun.id ~free:(free_atoms HSS.empty HSS.empty)
            chain
          |> LetChain.levels
      in

      (* Convert the bindings of each level in the scope of the levels
         before it *)
      let bound_vars, lets =
        List.fold_left (fun (bound_vars, lets) bindings ->
          let bindings =
            List.map (fun (name, e) ->
              let e = expr_of_string_sexpr conv bound_vars e in
              Var.mk_free_var name (Term.type_of_term e), e)
              bindings
          in
          let bound_vars =
            List.fold_left (fun bound_vars (v, _) ->
              HSM.add (Var.hstring_of_free_var v) v bound_vars)
              bound_vars bindings
          in
          bound_vars, bindings :: lets)
          (bound_vars, []) levels
      in

      Term.mk_let_chain (List.rev lets) (expr_of_string_sexpr conv bound_vars body)


    (* A universal or existential quantifier *)
    | HStringSExpr.List 
        ((HStringSExpr.Atom s) :: [HStringSExpr.List v; t]) 
      when s == s_forall || s == s_exists -> 

      (* Get list of variables bound by the quantifier *)
      let quantified_vars = 
        gen_bound_vars_of_string_sexpr conv bound_vars [] v 
      in

      (* Convert bindings to an association list from strings to
         variables *)
      let bound_vars' =
        List.fold_left
          (fun bound_vars v -> HSM.add (Var.hstring_of_free_var v) v bound_vars)
          bound_vars quantified_vars
      in

      (* Parse the subterm, giving an association list of bound variables
         and return a universally or existenially quantified term *)
      (if s == s_forall then Term.mk_forall 
       else if s == s_exists then Term.mk_exists
       else assert false)
        quantified_vars
        (expr_of_string_sexpr conv bound_vars' t)


    (* Parse (/ n d) as rational constant *)
    | HStringSExpr.List
        [HStringSExpr.Atom s; HStringSExpr.Atom n; HStringSExpr.Atom d] 
      when s == s_div && 
           (try
              let _ =
                Numeral.of_string (HString.string_of_hstring n) 
              in
              true
            with _ -> false) &&
           (try
              let _ =
                Numeral.of_string (HString.string_of_hstring d) 
              in
              true
            with _ -> false) ->

      Term.mk_dec
        Decimal.
          ((HString.string_of_hstring n |> of_string) /
           (HString.string_of_hstring d |> of_string))


    (* Parse (/ (- n) d) as rational constant *)
    | HStringSExpr.List
        [HStringSExpr.Atom s2;
         HStringSExpr.List [HStringSExpr.Atom s1; HStringSExpr.Atom n]; 
         HStringSExpr.Atom d] 
      when s1 == s_minus && 
           s2 == s_div && 
           (try
              let _ =
                Numeral.of_string (HString.string_of_hstring n) 
              in
              true
            with _ -> false) &&
           (try
              let _ =
                Numeral.of_string (HString.string_of_hstring d) 
              in
              true
            with _ -> false) ->

      Term.mk_dec
        Decimal.
          (- 
          (HString.string_of_hstring n |> of_string) /
          (HString.string_of_hstring d |> of_string))


    (* Atom *)
    | HStringSExpr.Atom s ->

      (* Leaf in the symbol tree *)
      (const_of_atom bound_vars s)

    (* Prime symbol if it exists *)
    | HStringSExpr.List [HStringSExpr.Atom s; e]
      when (match prime_symbol with
          | None -> false
          | Some s' -> s == s') -> 

      expr_of_string_sexpr conv bound_vars e |> Term.bump_state Numeral.one

    (* Bit-vector constant of the form (_ bvX n) where X and n are numerals, i.e. (_ bv13 32) *)
    | HStringSExpr.List [HStringSExpr.Atom s1; HStringSExpr.Atom s2; HStringSExpr.Atom n]
      when s1 == s_index && HString.sub s2 0 2 = "bv" -> (

      let size =
        try Numeral.of_string (HString.string_of_hstring n)
        with _ -> failwith ("Invalid bit-vector constant (size)")
      in

      let num =
        try
          HString.sub s2 2 (HString.length s2 - 2)
          |> Numeral.of_string
        with _ -> failwith ("Invalid bit-vector constant (value)")
      in

      let bv = Bitvector.num_to_ubv size num in

      Term.mk_bv bv

    )
    (* Parse (as const type) *)
    | HStringSExpr.List [HStringSExpr.Atom s; HStringSExpr.Atom c; HStringSExpr.Atom ty]
      when s == s_as ->

      (* Parse the type *)
      let typ = conv.type_of_sexpr (HStringSExpr.Atom ty) in

      (* Normalize name for abstract types *)
      let c' = match Type.node_of_type typ with
        | Type.Abstr type_name -> normalize_abstract_const_name type_name c
        | _ -> c
      in

      (* Create a UF symbol for the constant *)
      let uf = UfSymbol.mk_uf_symbol (HString.string_of_hstring c') [] typ in

      (* Return the constant *)
      Term.mk_uf uf []

    (* A constant array, ((as const (Array I E)) v), as solvers give the
       value of an array *)
    | HStringSExpr.List
        [HStringSExpr.List [HStringSExpr.Atom s; HStringSExpr.Atom c; ty]; v]
      when s == s_as && c == s_const ->
      Term.mk_const_array (conv.type_of_sexpr ty)
        (expr_of_string_sexpr conv bound_vars v)

    (*  A list with more than one element *)
    | HStringSExpr.List ((HStringSExpr.Atom h) :: tl) -> 

      (

        let name = Lib.unquote_smtlib_symbol (HString.string_of_hstring h) in

        let undeclared () =
          (* Cannot convert to an expression *)
          failwith
            (Format.sprintf
              "Undeclared uninterpreted function symbol %s in S-expression"
              name)
        in

        (* Symbol from string, none for a selector or a tester of a
           datatype, which only one argument is applied to *)
        let s =

          try

            (* Map the string to an interpreted function symbol *)
            Some (symbol_of_atom h)

          with

            (* Function symbol is uninterpreted *)
            | Not_found ->

              try

                (* Get the uninterpreted symbol of the string *)
                Some (Symbol.mk_symbol (`UF (UfSymbol.uf_symbol_of_string name)))

              with Not_found when List.length tl = 1 -> None

                 | Not_found -> undeclared ()

          in

          (* parse arguments *)
          let args = List.map (expr_of_string_sexpr conv bound_vars) tl in

          let s = match s, args with

            (* Add correct type to select *)
            | Some s, [a; _]
              when (match Symbol.node_of_symbol s with
                  | `SELECT _ -> true
                  | _ -> false) ->
              Symbol.mk_symbol (`SELECT (Term.type_of_term a))

            | Some s, _ -> s

            | None, [a] ->
              (match datatype_symbol name a with
               | Some s -> s
               | None -> undeclared ())

            | None, _ -> undeclared ()
          in
        
          (* Create an application of the function symbol to the subterms *)
          let t = Term.mk_app s args in

          (* Convert (= 0 (mod t n)) to (t divisible n) *)
          Term.mod_to_divisible t
          (* |> Term.reinterpret_select *)

      )

    (* Parse ((_ int_to_bv n) x), or with a former name: nat2bv, which
       SMTInterpol uses in interpolants, or int2bv *)
    | HStringSExpr.List
        (HStringSExpr.List [HStringSExpr.Atom s1; HStringSExpr.Atom s2;
                            HStringSExpr.Atom n;] :: tl)
      when s1 == s_index && (s2 == s_int_to_bv || s2 == s_int2bv || s2 == s_nat2bv) ->

        (* parse arguments *)
        let args = List.map (expr_of_string_sexpr conv bound_vars) tl in

        let len = (int_of_string (HString.string_of_hstring n)) in 
        if len > 0 then 
          Term.mk_app (Symbol.s_to_ubv len) args
        else failwith "Invalid S-expression"

    (* Parse ((_ sign_extend i) x) or ((_ zero_extend i) x) *)
    | HStringSExpr.List
      (HStringSExpr.List [HStringSExpr.Atom s1; HStringSExpr.Atom s2;
                          HStringSExpr.Atom i;] :: tl)
      when s1 == s_index && (s2 = s_signext || s2 == s_zeroext) ->

      let i_n = Numeral.of_string (HString.string_of_hstring i) in

      (* parse arguments *)
      let args = List.map (expr_of_string_sexpr conv bound_vars) tl in

      let symbol =
        if s2 = s_signext then Symbol.s_signext i_n
        else (* s2 == s_zeroext *) Symbol.s_zeroext i_n
      in

      Term.mk_app symbol args

    (* Parse ((_ extract i j) x) *)
    | HStringSExpr.List
        (HStringSExpr.List [HStringSExpr.Atom s1; HStringSExpr.Atom s2;
                            HStringSExpr.Atom i; HStringSExpr.Atom j;] :: tl)
      when s1 == s_index && s2 = s_extract ->

        (* parse indices *)
        let i_n = Numeral.of_string (HString.string_of_hstring i) in
        let j_n = Numeral.of_string (HString.string_of_hstring j) in
        
        (* parse arguments *)
        let args = List.map (expr_of_string_sexpr conv bound_vars) tl in

        Term.mk_app (Symbol.s_extract i_n j_n) args

    (* Parse ((_ is C) x), a tester of a datatype constructor, as solvers
       give it in the result of a quantifier elimination *)
    | HStringSExpr.List
        [HStringSExpr.List [HStringSExpr.Atom s1; HStringSExpr.Atom s2;
                            HStringSExpr.Atom c;]; e]
      when s1 == s_index && s2 == s_is ->

        let ctor = Lib.unquote_smtlib_symbol (HString.string_of_hstring c) in

        Term.mk_is_constructor ctor (expr_of_string_sexpr conv bound_vars e)

    (* A list with a list as first element *)
    | HStringSExpr.List (HStringSExpr.List _ :: _) -> 

      (* Cannot convert to an expression *)
      failwith "Invalid S-expression"


(* Convert a string S-expression to a lambda abstraction *)
let gen_expr_or_lambda_of_string_sexpr'
    conv bound_vars = 

  function 

    (* (define-fun c () Bool t) *)
    | HStringSExpr.List 
        [HStringSExpr.Atom s; (* define-fun *)
         HStringSExpr.Atom i; (* identifier *)
         HStringSExpr.List []; (* Parameters *)
         ty; (* Result type *)
         t (* Expression *)
        ]
      when s == s_define_fun -> 

      (* Register the new symbol with its type if it does not exist *)
      (try UfSymbol.uf_symbol_of_string (HString.string_of_hstring i)
       with Not_found ->
         UfSymbol.mk_uf_symbol
           (HString.string_of_hstring i) [] (conv.type_of_sexpr ty))
      |> ignore;

      (i, 
       Model.Term
         (gen_expr_of_string_sexpr' conv bound_vars t))


    (* (define-fun A ((x1 Int) (x2 Int)) Bool t) *)
    | HStringSExpr.List 
        [HStringSExpr.Atom s; (* define-fun *)
         HStringSExpr.Atom i; (* identifier *)
         HStringSExpr.List v; (* Parameters *)
         ty; (* Result type *)
         t (* Expression *)
        ]
      when s == s_define_fun -> 

      (* Get list of variables bound by the quantifier *)
      let vars = gen_bound_vars_of_string_sexpr conv bound_vars [] v in

      (* Convert bindings to an association list from strings to
         variables *)
      let bound_vars' =
        List.fold_left
          (fun bound_vars v -> HSM.add (Var.hstring_of_free_var v) v bound_vars)
          bound_vars vars
      in

      (* Register the new symbol with its type if it does not exist *)
      (try UfSymbol.uf_symbol_of_string (HString.string_of_hstring i)
       with Not_found ->
         UfSymbol.mk_uf_symbol
           (HString.string_of_hstring i)
           (List.map Var.type_of_var vars)
           (conv.type_of_sexpr ty))
      |> ignore;


      (i,
       Model.Lambda
         (Term.mk_lambda
            vars
            (gen_expr_of_string_sexpr' conv bound_vars' t)))


    (* delcare-fun f () ty *)
    | HStringSExpr.List
        [HStringSExpr.Atom s; (* define-fun *)
         HStringSExpr.Atom i; (* identifier *)
         HStringSExpr.List []; (* Parameters *)
         ty; (* Result type *)
        ]
      when s == s_declare_fun ->

      (* Register the new symbol with its type *)
      UfSymbol.mk_uf_symbol
        (HString.string_of_hstring i)
        []
        (conv.type_of_sexpr ty)
      |> ignore;

      (* and move on to the next element of the model *)
      raise Not_found
      

    (* (unsupported ... *)
    | _ -> raise Not_found
      

    (* | _ -> invalid_arg "gen_expr_of_lambda_string_sexpr" *)


(* Call function with an empty list of bound variables and no prime symbol *)
let gen_expr_of_string_sexpr conv =
  gen_expr_of_string_sexpr' conv HSM.empty

(* Call function with an empty list of bound variables *)      
let gen_expr_or_lambda_of_string_sexpr conv = 
  gen_expr_or_lambda_of_string_sexpr' conv HSM.empty


(* ********************************************************************** *)
(* SMTLIB specific conversions                                            *)
(* ********************************************************************** *)

(* Convert a logic to a string *)
let string_of_logic = TermLib.string_of_logic ~enforce_logic:false

(* The logic with UF if there is a sort to declare.
   [TransSys.declare_sorts] declares every uninterpreted sort that is
   still in the table of types, including those that no term uses any
   more, and the inferred logic does not count them. Some solvers refuse
   a free sort symbol in a logic without UF. *)
let add_uf_for_free_sorts = function
  | `Inferred fs when Type.get_all_abstr_types () <> [] ->
    `Inferred (TermLib.FeatureSet.add TermLib.UF fs)
  | l -> l

(* Pretty-print a logic identifier *)
let pp_print_logic = TermLib.pp_print_logic ~enforce_logic:false


(* Convert type *)
let rec interpr_type t = match Type.node_of_type t with
  | Type.IntRange _ | Type.Enum _ -> Type.mk_int ()
  | Type.Bool | Type.Int
  | Type.UBV _ | Type.BV _
  | Type.Real | Type.Abstr _
  | Type.Datatype _ | Type.DatatypeRef _ -> t
  | Type.Array (te, ti) ->
    let ti', te' = interpr_type ti, interpr_type te in
    if Type.equal_types ti ti' && Type.equal_types te te' then t
    else Type.mk_array te' ti'


(* Pretty-print a sort *)
let rec pp_print_sort ppf t =
  let t = interpr_type t in
  (* Print array types with an abstract sort *)
  match Type.node_of_type t with
  | Type.Array (te, ti) ->
    if Flags.Arrays.smt () then
      Format.fprintf ppf "(Array %a %a)" pp_print_sort ti pp_print_sort te
    else
      Format.fprintf ppf "(FArray %a %a)" pp_print_sort ti pp_print_sort te
  | _ -> Type.pp_print_type ppf t

(* Return a string representation of a sort *)
let string_of_sort = string_of_t pp_print_sort


(* Association list of strings to function symbols *) 
let smtlib_string_symbol_list =
  [("not", Symbol.mk_symbol `NOT);
   ("=>", Symbol.mk_symbol `IMPLIES);
   ("and", Symbol.mk_symbol `AND);
   ("or", Symbol.mk_symbol `OR);
   ("xor", Symbol.mk_symbol `XOR);
   ("=", Symbol.mk_symbol `EQ);
   ("distinct", Symbol.mk_symbol `DISTINCT);
   ("ite", Symbol.mk_symbol `ITE);
   ("-", Symbol.mk_symbol `MINUS);
   ("+", Symbol.mk_symbol `PLUS);
   ("*", Symbol.mk_symbol `TIMES);
   ("/", Symbol.mk_symbol `DIV);
   ("div", Symbol.mk_symbol `INTDIV);
   ("div_total", Symbol.mk_symbol `INTDIV);
   ("mod", Symbol.mk_symbol `MOD);
   ("mod_total", Symbol.mk_symbol `MOD);
   ("abs", Symbol.mk_symbol `ABS);
   ("<=", Symbol.mk_symbol `LEQ);
   ("<", Symbol.mk_symbol `LT);
   (">=", Symbol.mk_symbol `GEQ);
   (">", Symbol.mk_symbol `GT);
   ("to_real", Symbol.mk_symbol `TO_REAL);
   ("to_int", Symbol.mk_symbol `TO_INT);
   ("sbv_to_int", Symbol.mk_symbol `SBV_TO_INT);
   ("ubv_to_int", Symbol.mk_symbol `UBV_TO_INT);
   ("bv2int", Symbol.mk_symbol `BV2NAT);     
   ("bv2nat", Symbol.mk_symbol `BV2NAT);     
   ("is_int", Symbol.mk_symbol `IS_INT);

   ("bvnot", Symbol.mk_symbol `BVNOT);
   ("bvneg", Symbol.mk_symbol `BVNEG);
   ("bvand", Symbol.mk_symbol `BVAND);
   ("bvor", Symbol.mk_symbol `BVOR);
   ("bvxor", Symbol.mk_symbol `BVXOR);
   ("bvadd", Symbol.mk_symbol `BVADD);
   ("bvsub", Symbol.mk_symbol `BVSUB);
   ("bvmul", Symbol.mk_symbol `BVMUL);
   ("bvudiv", Symbol.mk_symbol `BVUDIV);
   ("bvsdiv", Symbol.mk_symbol `BVSDIV);
   ("bvurem", Symbol.mk_symbol `BVUREM);
   ("bvsrem", Symbol.mk_symbol `BVSREM);
   ("bvsmod", Symbol.mk_symbol `BVSMOD);
   ("bvudiv_i", Symbol.mk_symbol `BVUDIV);
   ("bvsdiv_i", Symbol.mk_symbol `BVSDIV);
   ("bvurem_i", Symbol.mk_symbol `BVUREM);
   ("bvsrem_i", Symbol.mk_symbol `BVSREM);
   ("bvshl", Symbol.mk_symbol `BVSHL);
   ("bvlshr", Symbol.mk_symbol `BVLSHR);
   ("bvashr", Symbol.mk_symbol `BVASHR);
   ("bvult", Symbol.mk_symbol `BVULT);
   ("bvule", Symbol.mk_symbol `BVULE);
   ("bvugt", Symbol.mk_symbol `BVUGT);
   ("bvuge", Symbol.mk_symbol `BVUGE);
   ("bvslt", Symbol.mk_symbol `BVSLT);
   ("bvsle", Symbol.mk_symbol `BVSLE);
   ("bvsgt", Symbol.mk_symbol `BVSGT);
   ("bvsge", Symbol.mk_symbol `BVSGE);
   ("sbv_to_int", Symbol.mk_symbol `SBV_TO_INT);
   ("ubv_to_int", Symbol.mk_symbol `UBV_TO_INT);
   ("bv2nat", Symbol.mk_symbol `BV2NAT);
   ("bv2int", Symbol.mk_symbol `BV2NAT); 
   ("concat", Symbol.mk_symbol `BVCONCAT);

   ("select", Symbol.mk_symbol
      (`SELECT (Type.mk_array Type.t_int Type.t_int))); (* placeholder *)
   (* uninterpreted select *)
   (* ("uselect", Symbol.mk_symbol (`SELECT Type.t_int)); *)

   ("store", Symbol.mk_symbol `STORE);

   ("const", Symbol.mk_symbol
      (`CONST_ARRAY (Type.mk_array Type.t_int Type.t_int))); (* placeholder *)

  ]

(* Reserved words that we don't support *)
let smtlib_reserved_word_list = 
  List.map 
    HString.mk_hstring 
    ["par"; "!"; "as" ]

(* Hashtable for hashconsed strings to function symbols *)
let hstring_symbol_table = HString.HStringHashtbl.create 50 

(* Populate hashtable with hashconsed strings and their symbol *)
let _ = 
  List.iter
    (function (s, v) -> 
      HString.HStringHashtbl.add 
        hstring_symbol_table 
        (HString.mk_hstring s)
        v)
    smtlib_string_symbol_list 

(* Pretty-print a symbol *)
let [@ocaml.warning "-27"] rec pp_print_symbol_node ?arity ppf = function 

  | `TRUE -> Format.pp_print_string ppf "true"
  | `FALSE -> Format.pp_print_string ppf "false"
  | `NOT -> Format.pp_print_string ppf "not"
  | `IMPLIES -> Format.pp_print_string ppf "=>"
  | `AND  -> Format.pp_print_string ppf "and"
  | `OR -> Format.pp_print_string ppf "or"
  | `XOR -> Format.pp_print_string ppf "xor"

  | `EQ -> Format.pp_print_string ppf "="
  | `DISTINCT -> Format.pp_print_string ppf "distinct"
  | `ITE -> Format.pp_print_string ppf "ite" 

  | `NUMERAL i -> Numeral.pp_print_numeral_sexpr ppf i
  | `DECIMAL f -> Decimal.pp_print_decimal_sexpr ppf f

  | `UBV b -> Bitvector.pp_smtlib_print_bitvector_b ppf b 
  | `BV b -> Bitvector.pp_smtlib_print_bitvector_b ppf b

  | `MINUS -> Format.pp_print_string ppf "-"
  | `PLUS -> Format.pp_print_string ppf "+"
  | `TIMES -> Format.pp_print_string ppf "*"
  | `DIV -> Format.pp_print_string ppf "/"
  | `INTDIV -> Format.pp_print_string ppf "div"
  | `MOD -> Format.pp_print_string ppf "mod"
  | `ABS -> Format.pp_print_string ppf "abs"

  | `LEQ -> Format.pp_print_string ppf "<="
  | `LT -> Format.pp_print_string ppf "<"
  | `GEQ -> Format.pp_print_string ppf ">="
  | `GT -> Format.pp_print_string ppf ">"

  | `TO_REAL -> Format.pp_print_string ppf "to_real"
  | `TO_INT -> Format.pp_print_string ppf "to_int"
  | `BV2NAT -> Format.pp_print_string ppf "bv2nat" 
  | `UBV_TO_INT ->
    Format.pp_print_string ppf
      (if Flags.requires_former_bv_cast_operators () then "bv2nat"
       else "ubv_to_int")
  | `SBV_TO_INT -> Format.pp_print_string ppf "sbv_to_int"
  | `TO_UBV n | `TO_BV n ->
    Format.fprintf ppf "(_ %s %d)"
      (if Flags.requires_former_bv_cast_operators () then "int2bv"
       else "int_to_bv") n
  | `IS_INT -> Format.pp_print_string ppf "is_int"

  | `DIVISIBLE n -> 
    Format.pp_print_string ppf "divisible";
    Format.pp_print_space ppf ();
    Numeral.pp_print_numeral ppf n

  | `BVNOT -> Format.pp_print_string ppf "bvnot"
  | `BVNEG -> Format.pp_print_string ppf "bvneg"
  | `BVAND -> Format.pp_print_string ppf "bvand"
  | `BVOR -> Format.pp_print_string ppf "bvor"
  | `BVXOR -> Format.pp_print_string ppf "bvxor"
  | `BVADD -> Format.pp_print_string ppf "bvadd"
  | `BVSUB -> Format.pp_print_string ppf "bvsub"
  | `BVMUL -> Format.pp_print_string ppf "bvmul"
  | `BVUDIV -> Format.pp_print_string ppf "bvudiv"
  | `BVSDIV -> Format.pp_print_string ppf "bvsdiv"
  | `BVUREM -> Format.pp_print_string ppf "bvurem"
  | `BVSREM -> Format.pp_print_string ppf "bvsrem"
  | `BVSMOD -> Format.pp_print_string ppf "bvsmod"
  | `BVSHL -> Format.pp_print_string ppf "bvshl"
  | `BVLSHR -> Format.pp_print_string ppf "bvlshr"
  | `BVASHR -> Format.pp_print_string ppf "bvashr"
  | `BVULT -> Format.pp_print_string ppf "bvult"
  | `BVULE -> Format.pp_print_string ppf "bvule"
  | `BVUGT -> Format.pp_print_string ppf "bvugt"
  | `BVUGE -> Format.pp_print_string ppf "bvuge"
  | `BVSLT -> Format.pp_print_string ppf "bvslt"
  | `BVSLE -> Format.pp_print_string ppf "bvsle"
  | `BVSGT -> Format.pp_print_string ppf "bvsgt"
  | `BVSGE -> Format.pp_print_string ppf "bvsge"
  | `BVCONCAT -> Format.pp_print_string ppf "concat"
  | `BVEXTRACT (i, j) -> 
      Format.fprintf 
        ppf 
        "(_ extract %a %a)" 
        Numeral.pp_print_numeral i
        Numeral.pp_print_numeral j
  | `BVSIGNEXT i -> 
      Format.fprintf
        ppf
        "(_ sign_extend %a)"
        Numeral.pp_print_numeral i
  | `BVZEROEXT i ->
      Format.fprintf
        ppf
        "(_ zero_extend %a)"
        Numeral.pp_print_numeral i
  | `SELECT ty_array ->

    if Flags.Arrays.smt () then
      Format.pp_print_string ppf "select"
        
    else

      (match Type.node_of_type ty_array with
       (* | Type.Array (t1, t2) -> *)
       (*   Format.fprintf ppf "|uselect(%a,%a)|" *)
       (*     Type.pp_print_type t1 Type.pp_print_type t2 *)
       | _ -> assert false
      )

  | `STORE -> Format.pp_print_string ppf "store"

  | `CONST_ARRAY ty_array ->
    (* The sort as the solver knows it, as for a declaration: a range of
       integers is an integer *)
    Format.fprintf
      ppf
      "(as const %a)"
      pp_print_sort ty_array

  | `UF u -> UfSymbol.pp_print_smtlib_uf_symbol ppf u
  | `IsConstructor s -> Format.fprintf ppf "(_ is %s)" s
  | `Selector (s, _) -> Format.pp_print_string ppf s


(* Pretty-print a hashconsed symbol *)
and pp_print_symbol ?arity ppf s =
  pp_print_symbol_node ?arity ppf (Symbol.node_of_symbol s)


(* Return a string representation of a hashconsed symbol *)
let string_of_symbol ?arity s = string_of_t (pp_print_symbol ?arity) s


let pp_print_term ppf t =
  Term.T.pp_print_term_w pp_print_symbol Var.pp_print_var pp_print_sort ppf t
        
    
(* Pretty-print an expression *)
let pp_print_expr = pp_print_term


(* Pretty-print an expression to the standard formatter *)
let print_expr = pp_print_expr Format.std_formatter


(* Return a string representation of an expression *)
let string_of_expr t = string_of_t pp_print_expr t


let is_select_hstring hs =
  let s = HString.string_of_hstring hs in
  try Scanf.sscanf s "_select%s" (fun _ -> true)
  with Scanf.Scan_failure _ -> false


(* Lookup symbol of a hashconsed string *)
let symbol_of_smtlib_atom s = 
  try 
    (* Map hashconsed string to symbol *)
    HString.HStringHashtbl.find hstring_symbol_table s
  (* String is not one of our symbols *)
  with Not_found -> 
    (* Check if string is a reserved word *)
    if List.memq s smtlib_reserved_word_list then 
      (* Cannot parse S-expression *)
      raise 
        (Invalid_argument 
           (Format.sprintf 
              "Unsupported reserved word '%s' in S-expression"
              (HString.string_of_hstring s)))
    else
      (* String is not a symbol *)
      raise Not_found 


(* Convert a string to a postive numeral or decimal

   The first argument is an association list of strings to variables
   that are currently bound to distinguish between uninterpreted
   function symbols and variables. *)

let const_of_smtlib_atom b t = 
  let res = 
    (* Empty strings are invalid *)
    if HString.length t = 0 then
      (* String is empty *)
      raise (Invalid_argument "num_expr_of_smtlib_token")
    else
      try
        (* Return numeral of string *)
        Term.mk_num (Numeral.of_string (HString.string_of_hstring t))
      (* String is not a decimal *)
      with Invalid_argument _ -> 
        try 
          (* Return decimal of string *)
          Term.mk_dec (Decimal.of_string (HString.string_of_hstring t))
        with Invalid_argument _ -> 
          try 
            (* Return decimal of string *)
            Term.mk_dec (Decimal.of_rational_string
                           (HString.string_of_hstring t))
          with
            Invalid_argument _ | Failure _ -> 
            try 
              (* Return bitvector of string *)
              Term.mk_bv (Bitvector.bitvector_of_hstring t)
            with Invalid_argument _ -> 
              try 
                (* Return unsigned bitvector of string *)
                Term.mk_ubv (Bitvector.bitvector_of_hstring t)
              with Invalid_argument _ ->
                try
                  (* Return symbol of string *)
                  Term.mk_bool (bool_of_hstring t)
                (* String is not an interpreted symbol *)
                with Invalid_argument _ -> 
                  try 
                    (* Return bound symbol *)
                    Term.mk_var (HSM.find t b)
                  (* String is not a bound variable *)
                  with Not_found -> 
                    try 
                      (* Name of state variable *)
                      let state_var_name = HString.string_of_hstring t in

                      (* State variable of name and given scope *)
                      let state_var = 
                        StateVar.state_var_of_long_string state_var_name in

                      (* State variable at instant zero *)
                      let var = 
                        Var.mk_state_var_instance state_var Numeral.zero in

                      (* Return term *)
                      Term.mk_var var

                    (* String is not a state variable *)
                    with Not_found -> 

                    try 

                      (* Return uninterpreted constant *)
                      Term.mk_uf 
                        (UfSymbol.uf_symbol_of_string
                          (HString.string_of_hstring t))
                        []
                    with Not_found -> 
                    (* Try to handle abstract type constants *)
                    let s = HString.string_of_hstring t in
                    if String.contains s '!' then
                      (* Looks like an abstract constant, try to normalize *)
                      let type_name, normalized = 
                        (* z3 style: S!val!0 *)
                        let parts = String.split_on_char '!' s in
                        match parts with
                        | [type_name; "val"; num] -> type_name, type_name ^ "." ^ num
                        | _ -> "Unknown", s
                      in
                      let typ = if type_name = "Unknown" then Type.t_int else Type.mk_abstr type_name in
                      let uf = UfSymbol.mk_uf_symbol normalized [] typ in
                      Term.mk_uf uf []
                    else
                      (Debug.smtexpr
                        "const_of_smtlib_token %s failed" 
                        (HString.string_of_hstring t);
                      failwith "Invalid constant symbol in S-expression")
  in

  Debug.smtexpr 
    "const_of_smtlib_token %s is %a" 
    (HString.string_of_hstring t)
    pp_print_term res;
  res


(* Static hashconsed strings *)
let s_int = HString.mk_hstring "Int" 
let s_real = HString.mk_hstring "Real" 
let s_bool = HString.mk_hstring "Bool" 
let s_array () =
  if Flags.Arrays.smt () then HString.mk_hstring "Array"
  else HString.mk_hstring "FArray"
let s_bitvector = HString.mk_hstring "BitVec"


(* Convert an S-expression to a sort *)
let rec type_of_smtlib_sexpr = function 
  | HStringSExpr.Atom s when s == s_int -> Type.t_int
  | HStringSExpr.Atom s when s == s_real -> Type.t_real
  | HStringSExpr.Atom s when s == s_bool -> Type.t_bool 
  | HStringSExpr.List [HStringSExpr.Atom s; si; se] when s == s_array () ->
    let ti, te = type_of_smtlib_sexpr si, type_of_smtlib_sexpr se in
    Type.mk_array te ti
  | HStringSExpr.List [_; HStringSExpr.Atom si; HStringSExpr.Atom se] when si == s_bitvector -> Type.mk_bv (HString.string_of_hstring se |> int_of_string)
  | HStringSExpr.Atom s ->
    (* SMTLIB allows quoting of identifiers with |, remove them *)
    let name = Lib.unquote_smtlib_symbol (HString.string_of_hstring s) in
    (* A datatype declared to the solver, the sort of a variable bound in
       the term, or else an abstract type *)
    (match Type.datatype_of_name name with
     | Some dt -> dt
     | None -> Type.mk_abstr name)
  | HStringSExpr.List _ -> 
    (* Cannot convert to a type *)
    failwith "Invalid S-expression for type"


(* Conversions for SMTLIB *)
let smtlib_string_sexpr_conv = 

  { prime_symbol = None;
    const_of_atom = const_of_smtlib_atom;
    symbol_of_atom = symbol_of_smtlib_atom;
    type_of_sexpr = type_of_smtlib_sexpr;
    expr_of_string_sexpr = gen_expr_of_string_sexpr';
    expr_or_lambda_of_string_sexpr = gen_expr_or_lambda_of_string_sexpr' }
 

(* Convert an S-expression in SMTLIB format to a term *)
let expr_of_string_sexpr = 
  gen_expr_of_string_sexpr smtlib_string_sexpr_conv

(* Convert an S-expression in SMTLIB format to a lambda abstraction *)
let expr_or_lambda_of_string_sexpr = 
  gen_expr_or_lambda_of_string_sexpr smtlib_string_sexpr_conv

