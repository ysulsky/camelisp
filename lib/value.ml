(** Value.ml - Runtime representation of Elisp values *)

open! Core

(** The core value type representing all Elisp values at runtime. *)
type t =
  | Nil
  | T
  | Int of int
  | Float of float
  | Char of char
  | String of string
  | Symbol of string
  | Keyword of string
  | Cons of { mutable car : t; mutable cdr : t }
  | Vector of t array
  | Function of (t list -> t)
  | Builtin of string * (t list -> t)  (* name for debugging *)
[@@deriving sexp_of]

(* Custom sexp_of for function types *)
let sexp_of_t = function
  | Function _ -> Sexp.Atom "#<function>"
  | Builtin (name, _) -> Sexp.Atom (sprintf "#<builtin:%s>" name)
  | other -> sexp_of_t other

(** Construct a symbol *)
let symbol name = Symbol name

(** Check if value is nil *)
let is_nil = function Nil -> true | _ -> false

(** Check if value is truthy (anything except nil) *)
let is_truthy v = not (is_nil v)

(** Convert a boolean to T or Nil *)
let of_bool b = if b then T else Nil

(** Convert an OCaml list to a proper Lisp list *)
let rec of_list = function
  | [] -> Nil
  | x :: xs -> Cons { car = x; cdr = of_list xs }

(** Convert an OCaml list with a tail to a (possibly dotted) Lisp list *)
let rec of_list_with_tail items tail =
  match items with
  | [] -> tail
  | x :: xs -> Cons { car = x; cdr = of_list_with_tail xs tail }

(** Try to convert a Lisp list to an OCaml list. Returns None for improper lists. *)
let rec to_list = function
  | Nil -> Some []
  | Cons { car; cdr } ->
    (match to_list cdr with
     | Some rest -> Some (car :: rest)
     | None -> None)
  | _ -> None

(** Convert a Lisp list to OCaml list, raising on improper lists *)
let to_list_exn v =
  match to_list v with
  | Some l -> l
  | None -> failwith "Expected proper list"

(** Append an OCaml list to a Lisp list *)
let rec append_list prefix suffix =
  match prefix with
  | [] -> suffix
  | x :: xs -> Cons { car = x; cdr = append_list xs suffix }

(** Pretty-print a value in Lisp syntax *)
let rec to_string = function
  | Nil -> "nil"
  | T -> "t"
  | Int i -> Int.to_string i
  | Float f -> Float.to_string f
  | Char c -> sprintf "?%c" c
  | String s -> sprintf "%S" s
  | Symbol s -> s
  | Keyword k -> ":" ^ k
  | Cons { car; cdr } -> "(" ^ cons_to_string car cdr ^ ")"
  | Vector arr ->
    let elems = Array.to_list arr |> List.map ~f:to_string in
    "[" ^ String.concat ~sep:" " elems ^ "]"
  | Function _ -> "#<function>"
  | Builtin (name, _) -> sprintf "#<builtin:%s>" name

and cons_to_string car cdr =
  let car_str = to_string car in
  match cdr with
  | Nil -> car_str
  | Cons { car = next_car; cdr = next_cdr } ->
    car_str ^ " " ^ cons_to_string next_car next_cdr
  | _ -> car_str ^ " . " ^ to_string cdr

(** Structural equality comparison *)
let rec equal v1 v2 =
  match v1, v2 with
  | Nil, Nil -> true
  | T, T -> true
  | Int i1, Int i2 -> i1 = i2
  | Float f1, Float f2 -> Float.equal f1 f2
  | Char c1, Char c2 -> Char.equal c1 c2
  | String s1, String s2 -> String.equal s1 s2
  | Symbol s1, Symbol s2 -> String.equal s1 s2
  | Keyword k1, Keyword k2 -> String.equal k1 k2
  | Cons c1, Cons c2 -> equal c1.car c2.car && equal c1.cdr c2.cdr
  | Vector a1, Vector a2 ->
    Array.length a1 = Array.length a2 &&
    Array.for_alli a1 ~f:(fun i v -> equal v a2.(i))
  | _, _ -> false

(** Physical equality (for eq) *)
let eq v1 v2 =
  match v1, v2 with
  | Nil, Nil | T, T -> true
  | Int i1, Int i2 -> i1 = i2
  | Float f1, Float f2 -> Float.equal f1 f2
  | Char c1, Char c2 -> Char.equal c1 c2
  | Symbol s1, Symbol s2 -> String.equal s1 s2
  | Keyword k1, Keyword k2 -> String.equal k1 k2
  | _ -> phys_equal v1 v2
