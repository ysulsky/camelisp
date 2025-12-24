(** types.ml - Type inference types for the transpiler *)

open! Core

(** Inferred types for Elisp expressions.
    Used during analysis to track what types values might have. *)
type t =
  | Any           (** Could be any type (top) *)
  | Unknown       (** Type not yet determined *)
  | Nil           (** The nil value *)
  | Bool          (** T or Nil *)
  | Int           (** Integer *)
  | Float         (** Float *)
  | Char          (** Character *)
  | String        (** String *)
  | Symbol        (** Symbol *)
  | Keyword       (** Keyword *)
  | Cons of { car : t; cdr : t }  (** Cons cell with known element types *)
  | Vector of t   (** Vector with element type *)
  | Function of { args : t list option; ret : t }  (** Function type *)
  | Var of string (** Type variable for polymorphism *)
  | Union of t list  (** Union of multiple types *)
[@@deriving compare, sexp]

(** Pretty print a type *)
let rec to_string = function
  | Any -> "any"
  | Unknown -> "?"
  | Nil -> "nil"
  | Bool -> "bool"
  | Int -> "int"
  | Float -> "float"
  | Char -> "char"
  | String -> "string"
  | Symbol -> "symbol"
  | Keyword -> "keyword"
  | Cons { car; cdr } ->
    sprintf "(cons %s %s)" (to_string car) (to_string cdr)
  | Vector elem ->
    sprintf "(vector %s)" (to_string elem)
  | Function { args = None; ret } ->
    sprintf "(-> ... %s)" (to_string ret)
  | Function { args = Some args; ret } ->
    let arg_strs = List.map args ~f:to_string in
    sprintf "(-> (%s) %s)" (String.concat ~sep:" " arg_strs) (to_string ret)
  | Var v -> "'" ^ v
  | Union types ->
    let type_strs = List.map types ~f:to_string in
    sprintf "(or %s)" (String.concat ~sep:" " type_strs)

(** Normalize a union type: flatten nested unions, remove duplicates *)
let rec normalize_union types =
  let flattened = List.concat_map types ~f:(function
      | Union inner -> inner
      | t -> [t])
  in
  (* Remove duplicates while preserving order *)
  let unique = List.dedup_and_sort flattened ~compare in
  match unique with
  | [] -> Nil
  | [t] -> t
  | _ when List.mem unique Any ~equal:(fun a b -> compare a b = 0) -> Any
  | _ when List.mem unique Unknown ~equal:(fun a b -> compare a b = 0) -> Unknown
  | ts -> Union ts

(** Join two types (compute their union) *)
let join t1 t2 =
  if compare t1 t2 = 0 then t1
  else match t1, t2 with
    | Any, _ | _, Any -> Any
    | Unknown, _ | _, Unknown -> Unknown
    | Union ts1, Union ts2 -> normalize_union (ts1 @ ts2)
    | Union ts, t | t, Union ts -> normalize_union (t :: ts)
    | _ -> normalize_union [t1; t2]

(** Argument specification for functions *)
type arg_spec = {
  required : string list;
  optional : (string * Value.t option) list;  (** Optional args with defaults *)
  rest : string option;  (** Rest parameter name *)
} [@@deriving sexp]

(** Create an arg spec with only required arguments *)
let args_required names = { required = names; optional = []; rest = None }

(** Parse an argument list from a Value.t list *)
let parse_arg_spec (args : Value.t list) : arg_spec =
  let rec loop state required optional rest args =
    match state, args with
    | _, [] -> { required = List.rev required; optional = List.rev optional; rest }
    | `Required, Value.Symbol "&optional" :: rest_args ->
      loop `Optional required optional rest rest_args
    | `Required, Value.Symbol "&rest" :: rest_args ->
      loop `Rest required optional rest rest_args
    | `Optional, Value.Symbol "&rest" :: rest_args ->
      loop `Rest required optional rest rest_args
    | `Required, Value.Symbol name :: rest_args ->
      loop `Required (name :: required) optional rest rest_args
    | `Optional, Value.Symbol name :: rest_args ->
      loop `Optional required ((name, None) :: optional) rest rest_args
    | `Optional, Value.Cons { car = Value.Symbol name; cdr } :: rest_args ->
      let default = match Value.to_list cdr with
        | Some [d] -> Some d
        | _ -> None
      in
      loop `Optional required ((name, default) :: optional) rest rest_args
    | `Rest, Value.Symbol name :: [] ->
      { required = List.rev required; optional = List.rev optional; rest = Some name }
    | _, arg :: _ ->
      failwith (sprintf "Invalid argument: %s" (Value.to_string arg))
  in
  loop `Required [] [] None args

(** Get all argument names from an arg spec *)
let arg_names spec =
  spec.required @
  List.map spec.optional ~f:fst @
  Option.to_list spec.rest
