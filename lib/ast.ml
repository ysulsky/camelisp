(** ast.ml - Typed Abstract Syntax Tree

    The AST is produced by the analyzer from parsed Value.t expressions.
    Each node carries its inferred type and is ready for code generation.
*)

open! Core

(** Binding information for let/let* forms *)
type binding = {
  name : string;
  init : t;
  is_mutated : bool;  (** Set by mutation analysis *)
}

(** The typed AST *)
and t =
  | Literal of { value : Value.t; typ : Types.t }
  (** Literal values: numbers, strings, characters, keywords *)

  | Quote of { value : Value.t; typ : Types.t }
  (** Quoted data *)

  | Var of { name : string; typ : Types.t }
  (** Variable reference *)

  | If of { cond : t; then_ : t; else_ : t option; typ : Types.t }
  (** Conditional expression *)

  | Progn of { forms : t list; typ : Types.t }
  (** Sequential expressions *)

  | Let of { bindings : binding list; body : t list; typ : Types.t }
  (** Parallel let binding *)

  | LetStar of { bindings : binding list; body : t list; typ : Types.t }
  (** Sequential let* binding *)

  | Setq of { name : string; value : t; typ : Types.t }
  (** Variable assignment *)

  | Lambda of { args : Types.arg_spec; body : t list; typ : Types.t }
  (** Anonymous function *)

  | Defun of {
      name : string;
      args : Types.arg_spec;
      body : t list;
      fun_typ : Types.t;  (** Type of the function itself *)
      typ : Types.t;      (** Type of the defun expression (symbol) *)
    }
  (** Function definition *)

  | Cond of { clauses : (t * t list) list; typ : Types.t }
  (** Cond expression *)

  | Call of { func : t; args : t list; typ : Types.t }
  (** Function call *)
[@@deriving sexp_of]

(** Get the inferred type of an AST node *)
let typeof = function
  | Literal { typ; _ } -> typ
  | Quote { typ; _ } -> typ
  | Var { typ; _ } -> typ
  | If { typ; _ } -> typ
  | Progn { typ; _ } -> typ
  | Let { typ; _ } -> typ
  | LetStar { typ; _ } -> typ
  | Setq { typ; _ } -> typ
  | Lambda { typ; _ } -> typ
  | Defun { typ; _ } -> typ
  | Cond { typ; _ } -> typ
  | Call { typ; _ } -> typ

(** Check if a variable is mutated within an AST node *)
let rec is_mutated_in name = function
  | Literal _ | Quote _ | Var _ -> false
  | Setq { name = n; value; _ } ->
    String.equal name n || is_mutated_in name value
  | If { cond; then_; else_; _ } ->
    is_mutated_in name cond ||
    is_mutated_in name then_ ||
    Option.value_map else_ ~default:false ~f:(is_mutated_in name)
  | Progn { forms; _ } ->
    List.exists forms ~f:(is_mutated_in name)
  | Let { bindings; body; _ } ->
    (* Check initializers *)
    List.exists bindings ~f:(fun b -> is_mutated_in name b.init) ||
    (* Check body unless name is shadowed *)
    (not (List.exists bindings ~f:(fun b -> String.equal b.name name)) &&
     List.exists body ~f:(is_mutated_in name))
  | LetStar { bindings; body; _ } ->
    let rec check_bindings = function
      | [] -> List.exists body ~f:(is_mutated_in name)
      | b :: rest ->
        is_mutated_in name b.init ||
        (not (String.equal b.name name) && check_bindings rest)
    in
    check_bindings bindings
  | Lambda { args; body; _ } ->
    (* Lambda shadows its arguments *)
    not (List.mem (Types.arg_names args) name ~equal:String.equal) &&
    List.exists body ~f:(is_mutated_in name)
  | Defun { body; args; _ } ->
    not (List.mem (Types.arg_names args) name ~equal:String.equal) &&
    List.exists body ~f:(is_mutated_in name)
  | Cond { clauses; _ } ->
    List.exists clauses ~f:(fun (test, body) ->
        is_mutated_in name test ||
        List.exists body ~f:(is_mutated_in name))
  | Call { func; args; _ } ->
    is_mutated_in name func ||
    List.exists args ~f:(is_mutated_in name)
