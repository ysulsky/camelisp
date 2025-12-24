(** builtins.ml - Built-in function implementations *)

open! Core

(** Error helpers *)
let type_error expected v =
  failwith (sprintf "Type error: expected %s, got %s" expected (Value.to_string v))

let arity_error expected got =
  failwith (sprintf "Arity error: expected %d args, got %d" expected got)

let check_arity n args =
  if List.length args <> n then arity_error n (List.length args)

(** Cons cell operations *)
let cons = function
  | [a; b] -> Value.Cons { car = a; cdr = b }
  | args -> arity_error 2 (List.length args)

let car = function
  | [Value.Cons { car; _ }] -> car
  | [Value.Nil] -> Value.Nil
  | [v] -> type_error "cons or nil" v
  | args -> arity_error 1 (List.length args)

let cdr = function
  | [Value.Cons { cdr; _ }] -> cdr
  | [Value.Nil] -> Value.Nil
  | [v] -> type_error "cons or nil" v
  | args -> arity_error 1 (List.length args)

let setcar = function
  | [Value.Cons cell; v] -> cell.car <- v; v
  | [v; _] -> type_error "cons" v
  | args -> arity_error 2 (List.length args)

let setcdr = function
  | [Value.Cons cell; v] -> cell.cdr <- v; v
  | [v; _] -> type_error "cons" v
  | args -> arity_error 2 (List.length args)

let list args = Value.of_list args

(** Arithmetic *)
let to_float = function
  | Value.Int i -> Float.of_int i
  | Value.Float f -> f
  | v -> type_error "number" v

let to_int = function
  | Value.Int i -> i
  | Value.Float f -> Int.of_float f
  | v -> type_error "number" v

let has_float args =
  List.exists args ~f:(function Value.Float _ -> true | _ -> false)

let plus = function
  | [] -> Value.Int 0
  | args when has_float args ->
    Value.Float (List.fold args ~init:0.0 ~f:(fun acc v -> acc +. to_float v))
  | args ->
    Value.Int (List.fold args ~init:0 ~f:(fun acc v -> acc + to_int v))

let minus = function
  | [] -> failwith "- requires at least 1 argument"
  | [v] when has_float [v] -> Value.Float (-. to_float v)
  | [v] -> Value.Int (- to_int v)
  | args when has_float args ->
    let first = to_float (List.hd_exn args) in
    let rest = List.tl_exn args in
    Value.Float (List.fold rest ~init:first ~f:(fun acc v -> acc -. to_float v))
  | args ->
    let first = to_int (List.hd_exn args) in
    let rest = List.tl_exn args in
    Value.Int (List.fold rest ~init:first ~f:(fun acc v -> acc - to_int v))

let multiply = function
  | [] -> Value.Int 1
  | args when has_float args ->
    Value.Float (List.fold args ~init:1.0 ~f:(fun acc v -> acc *. to_float v))
  | args ->
    Value.Int (List.fold args ~init:1 ~f:(fun acc v -> acc * to_int v))

let divide = function
  | [] -> failwith "/ requires at least 1 argument"
  | [v] when has_float [v] -> Value.Float (1.0 /. to_float v)
  | [v] -> Value.Int (1 / to_int v)
  | args when has_float args ->
    let first = to_float (List.hd_exn args) in
    let rest = List.tl_exn args in
    Value.Float (List.fold rest ~init:first ~f:(fun acc v -> acc /. to_float v))
  | args ->
    let first = to_int (List.hd_exn args) in
    let rest = List.tl_exn args in
    Value.Int (List.fold rest ~init:first ~f:(fun acc v -> acc / to_int v))

(** Type predicates *)
let predicate f = function
  | [v] -> Value.of_bool (f v)
  | args -> arity_error 1 (List.length args)

let consp = predicate (function Value.Cons _ -> true | _ -> false)
let atom = predicate (function Value.Cons _ -> false | _ -> true)
let null_ = predicate (function Value.Nil -> true | _ -> false)
let integerp = predicate (function Value.Int _ -> true | _ -> false)
let floatp = predicate (function Value.Float _ -> true | _ -> false)
let stringp = predicate (function Value.String _ -> true | _ -> false)
let symbolp = predicate (function Value.Symbol _ -> true | _ -> false)
let keywordp = predicate (function Value.Keyword _ -> true | _ -> false)
let vectorp = predicate (function Value.Vector _ -> true | _ -> false)
let functionp = predicate (function Value.Function _ | Value.Builtin _ -> true | _ -> false)

let listp = predicate (fun v ->
    let rec is_list = function
      | Value.Nil -> true
      | Value.Cons { cdr; _ } -> is_list cdr
      | _ -> false
    in
    is_list v)

(** Equality *)
let eq = function
  | [a; b] -> Value.of_bool (Value.eq a b)
  | args -> arity_error 2 (List.length args)

let equal = function
  | [a; b] -> Value.of_bool (Value.equal a b)
  | args -> arity_error 2 (List.length args)

(** List operations *)
let length = function
  | [v] ->
    let rec len acc = function
      | Value.Nil -> acc
      | Value.Cons { cdr; _ } -> len (acc + 1) cdr
      | _ -> failwith "length: not a proper list"
    in
    Value.Int (len 0 v)
  | args -> arity_error 1 (List.length args)

let nth = function
  | [Value.Int n; lst] ->
    let rec find i = function
      | Value.Nil -> Value.Nil
      | Value.Cons { car; cdr } ->
        if i = 0 then car else find (i - 1) cdr
      | _ -> failwith "nth: not a proper list"
    in
    find n lst
  | [v; _] -> type_error "integer" v
  | args -> arity_error 2 (List.length args)

let assoc = function
  | [key; alist] ->
    let rec find = function
      | Value.Nil -> Value.Nil
      | Value.Cons { car = Value.Cons { car = k; _ } as pair; cdr } ->
        if Value.equal key k then pair else find cdr
      | Value.Cons { cdr; _ } -> find cdr
      | _ -> failwith "assoc: not a proper alist"
    in
    find alist
  | args -> arity_error 2 (List.length args)

(** Comparison *)
let compare_num op = function
  | [a; b] when has_float [a; b] ->
    Value.of_bool (op (Float.compare (to_float a) (to_float b)) 0)
  | [a; b] ->
    Value.of_bool (op (Int.compare (to_int a) (to_int b)) 0)
  | args -> arity_error 2 (List.length args)

let lt = compare_num ( < )
let gt = compare_num ( > )
let le = compare_num ( <= )
let ge = compare_num ( >= )

(** All built-ins as a list *)
let all : (string * (Value.t list -> Value.t)) list = [
  (* List operations *)
  "cons", cons;
  "car", car;
  "cdr", cdr;
  "setcar", setcar;
  "setcdr", setcdr;
  "list", list;
  "length", length;
  "nth", nth;
  "assoc", assoc;
  (* Arithmetic *)
  "+", plus;
  "-", minus;
  "*", multiply;
  "/", divide;
  (* Comparison *)
  "<", lt;
  ">", gt;
  "<=", le;
  ">=", ge;
  (* Type predicates *)
  "consp", consp;
  "atom", atom;
  "null", null_;
  "integerp", integerp;
  "floatp", floatp;
  "stringp", stringp;
  "symbolp", symbolp;
  "keywordp", keywordp;
  "vectorp", vectorp;
  "functionp", functionp;
  "listp", listp;
  (* Equality *)
  "eq", eq;
  "equal", equal;
]
