(** Sexp.ml - S-expression type for parsing

    This is a lightweight representation used during parsing.
    It's essentially equivalent to Value.t but without the runtime
    function types. After parsing, we convert directly to Value.t
    for interpretation or analysis.
*)

open! Core

(** S-expression - the intermediate form between parsing and evaluation/analysis.
    We use Value.t directly since Elisp is homoiconic. *)
type t = Value.t

(** Convert parsed sexp to value (identity since we use the same type) *)
let to_value (sexp : t) : Value.t = sexp

(** Create a symbol *)
let symbol = Value.symbol

(** Create a proper list *)
let list = Value.of_list

(** Create a cons cell *)
let cons car cdr = Value.Cons { car; cdr }

(** Quote reader macro expansion *)
let quote expr = list [symbol "quote"; expr]

(** Quasiquote reader macro expansion *)
let quasiquote expr = list [symbol "quasiquote"; expr]

(** Unquote reader macro expansion *)
let unquote expr = list [symbol "unquote"; expr]

(** Unquote-splicing reader macro expansion *)
let unquote_splicing expr = list [symbol "unquote-splicing"; expr]

(** Function reader macro expansion (#') *)
let function_ expr = list [symbol "function"; expr]
