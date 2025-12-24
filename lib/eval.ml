(** eval.ml - Direct interpreter for Elisp *)

open! Core

(** Evaluation environment - list of frames, each frame is var -> value ref *)
type env = (string, Value.t ref) List.Assoc.t list

(** Empty environment *)
let empty_env : env = []

(** Look up a variable in the environment *)
let rec lookup_var (env : env) name =
  match env with
  | [] -> Runtime.lookup name  (* Fall back to globals *)
  | frame :: rest ->
    match List.Assoc.find frame name ~equal:String.equal with
    | Some r -> !r
    | None -> lookup_var rest name

(** Find a variable's ref (for mutation) *)
let rec find_var_ref (env : env) name =
  match env with
  | [] -> None
  | frame :: rest ->
    match List.Assoc.find frame name ~equal:String.equal with
    | Some r -> Some r
    | None -> find_var_ref rest name

(** Set a variable *)
let set_var env name value =
  match find_var_ref env name with
  | Some r -> r := value; value
  | None -> Runtime.set_global name value

(** Add bindings to environment (new frame) *)
let extend_env env bindings =
  let frame = List.map bindings ~f:(fun (name, value) -> (name, ref value)) in
  frame :: env

(** Evaluate an expression *)
let rec eval (env : env) (expr : Value.t) : Value.t =
  match expr with
  (* Self-evaluating *)
  | Value.Nil | Value.T | Value.Int _ | Value.Float _ | Value.Char _
  | Value.String _ | Value.Keyword _ | Value.Vector _
  | Value.Function _ | Value.Builtin _ -> expr

  (* Symbol - variable lookup *)
  | Value.Symbol name -> lookup_var env name

  (* Cons - special form or function call *)
  | Value.Cons { car; cdr } -> eval_form env car cdr

(** Evaluate a form *)
and eval_form env car cdr =
  match car with
  | Value.Symbol "quote" ->
    (match Value.to_list cdr with
     | Some [data] -> data
     | _ -> failwith "quote: expected 1 argument")

  | Value.Symbol "quasiquote" ->
    (match Value.to_list cdr with
     | Some [template] -> eval_quasiquote env template
     | _ -> failwith "quasiquote: expected 1 argument")

  | Value.Symbol "if" ->
    (match Value.to_list cdr with
     | Some [c; t] ->
       if Value.is_truthy (eval env c) then eval env t else Value.Nil
     | Some [c; t; e] ->
       if Value.is_truthy (eval env c) then eval env t else eval env e
     | _ -> failwith "if: expected 2 or 3 arguments")

  | Value.Symbol "progn" ->
    let forms = Value.to_list_exn cdr in
    eval_progn env forms

  | Value.Symbol "let" ->
    (match Value.to_list cdr with
     | Some (bindings :: body) -> eval_let env bindings body
     | _ -> failwith "let: expected bindings and body")

  | Value.Symbol "let*" ->
    (match Value.to_list cdr with
     | Some (bindings :: body) -> eval_let_star env bindings body
     | _ -> failwith "let*: expected bindings and body")

  | Value.Symbol "setq" ->
    eval_setq env (Value.to_list_exn cdr)

  | Value.Symbol "lambda" ->
    (match Value.to_list cdr with
     | Some (arg_list :: body) -> eval_lambda env arg_list body
     | _ -> failwith "lambda: expected argument list and body")

  | Value.Symbol "defun" ->
    (match Value.to_list cdr with
     | Some (Value.Symbol name :: arg_list :: body) ->
       eval_defun env name arg_list body
     | _ -> failwith "defun: expected name, argument list, and body")

  | Value.Symbol "cond" ->
    eval_cond env (Value.to_list_exn cdr)

  (* Function call *)
  | Value.Symbol name ->
    let func = Runtime.lookup name in
    let args = Value.to_list_exn cdr |> List.map ~f:(eval env) in
    Runtime.apply func args

  | _ ->
    let func = eval env car in
    let args = Value.to_list_exn cdr |> List.map ~f:(eval env) in
    Runtime.apply func args

(** Evaluate progn *)
and eval_progn env = function
  | [] -> Value.Nil
  | [last] -> eval env last
  | form :: rest -> ignore (eval env form : Value.t); eval_progn env rest

(** Evaluate quasiquote *)
and eval_quasiquote env template =
  match template with
  | Value.Cons { car = Value.Symbol "unquote"; cdr } ->
    (match Value.to_list cdr with
     | Some [expr] -> eval env expr
     | _ -> failwith "unquote: expected 1 argument")

  | Value.Cons { car = Value.Symbol "unquote-splicing"; _ } ->
    failwith "unquote-splicing: must be in list context"

  | Value.Cons { car; cdr } ->
    (match car with
     | Value.Cons { car = Value.Symbol "unquote-splicing"; cdr = splice_cdr } ->
       let splice_expr = match Value.to_list splice_cdr with
         | Some [e] -> e
         | _ -> failwith "unquote-splicing: expected 1 argument"
       in
       let spliced = eval env splice_expr in
       let rest = eval_quasiquote env cdr in
       Value.append_list (Value.to_list_exn spliced) rest
     | _ ->
       let car' = eval_quasiquote env car in
       let cdr' = eval_quasiquote env cdr in
       Value.Cons { car = car'; cdr = cdr' })

  | Value.Vector arr ->
    Value.Vector (Array.map arr ~f:(eval_quasiquote env))

  | atom -> atom

(** Parse a let binding *)
and parse_binding env b =
  match b with
  | Value.Symbol name -> (name, Value.Nil)
  | Value.Cons { car = Value.Symbol name; cdr } ->
    (match Value.to_list cdr with
     | Some [init] -> (name, eval env init)
     | _ -> failwith "Invalid let binding")
  | _ -> failwith "Invalid let binding"

(** Evaluate let *)
and eval_let env bindings_val body =
  let bindings = Value.to_list_exn bindings_val in
  let parsed = List.map bindings ~f:(parse_binding env) in
  let new_env = extend_env env parsed in
  eval_progn new_env body

(** Evaluate let* *)
and eval_let_star env bindings_val body =
  let bindings = Value.to_list_exn bindings_val in
  let final_env = List.fold bindings ~init:env ~f:(fun current_env b ->
      let (name, value) = parse_binding current_env b in
      extend_env current_env [(name, value)])
  in
  eval_progn final_env body

(** Evaluate setq *)
and eval_setq env args =
  let rec process result = function
    | [] -> result
    | Value.Symbol name :: value_expr :: rest ->
      let value = eval env value_expr in
      ignore (set_var env name value : Value.t);
      process value rest
    | _ -> failwith "setq: expected symbol and value pairs"
  in
  process Value.Nil args

(** Evaluate lambda *)
and eval_lambda env arg_list_val body =
  let arg_names = Value.to_list_exn arg_list_val |> List.map ~f:(function
      | Value.Symbol name -> name
      | _ -> failwith "lambda: invalid argument")
  in
  Value.Function (fun args ->
      if List.length args <> List.length arg_names then
        Builtins.arity_error (List.length arg_names) (List.length args);
      let bindings = List.zip_exn arg_names args in
      let new_env = extend_env env bindings in
      eval_progn new_env body)

(** Evaluate defun *)
and eval_defun env name arg_list body =
  let func = eval_lambda env arg_list body in
  Runtime.register name func;
  Value.Symbol name

(** Evaluate cond *)
and eval_cond env = function
  | [] -> Value.Nil
  | clause :: rest ->
    match Value.to_list clause with
    | Some (test :: body) ->
      let test_result = eval env test in
      if Value.is_truthy test_result then
        if List.is_empty body then test_result
        else eval_progn env body
      else
        eval_cond env rest
    | _ -> failwith "cond: invalid clause"

(** Evaluate a list of top-level expressions *)
let eval_toplevel exprs =
  eval_progn empty_env exprs
