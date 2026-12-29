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

(** Parse a file in native input format into a transition system 

    @author Christoph Sticksel, Alain Mebsout
*)


(** {2 Printing from native input format } *)
  
(** Parse from the channel *)
val of_channel : in_channel -> TransSys.t SubSystem.t

(** Parse from the file *)
val of_file : string -> TransSys.t SubSystem.t


(** {2 Printing to native format } *)
  
(** Print a transition system in native format *)
val pp_print_native : Format.formatter -> TransSys.t -> unit

(** Dump a transition system to a given file in native format *)
val dump_native_to : TransSys.t -> string -> unit

(** Dump a transition system to a file in native format *)
val dump_native : TransSys.t -> unit

(** {3 Caching invariants }*)

val term_of_sexpr : HStringSExpr.t -> Term.t

val pp_print_term : Format.formatter -> Term.t -> unit

val structural_form : TransSys.t -> string

val conv_type_of_sexpr : HStringSExpr.t -> Type.t

val cache_file_prefix : unit -> string

val cache_file_of_scope : string list -> string

val strip_call_ids : string -> string

val split_call_symbol : string -> (string * string) option

val is_call_symbol : string -> bool

val call_symbols : TransSys.t -> (string * string list) list

val scope_atom : string list -> string

val write_cache_file : string -> string list -> unit

(* 
   Local Variables:
   compile-command: "make -C .. -k"
   tuareg-interactive-program: "./kind2.top -I ./_build -I ./_build/SExpr"
   indent-tabs-mode: nil
   End: 
*)
