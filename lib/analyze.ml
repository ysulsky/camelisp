(** analyze.ml - Type analysis and AST construction

    Converts parsed Value.t expressions into typed AST nodes.
    Performs type inference and mutation analysis.
*)

open! Core

(** Type of quoted data *)
let rec type_of_quoted = function
  | Value.Nil -> Types.Nil
  | Value.T -> Types.Bool
  | Value.Int _ -> Types.Int
  | Value.Float _ -> Types.Float
  | Value.Char _ -> Types.Char
  | Value.String _ -> Types.String
  | Value.Symbol _ -> Types.Symbol
  | Value.Keyword _ -> Types.Keyword
  | Value.Cons { car; cdr } ->
    Types.Cons { car = type_of_quoted car; cdr = type_of_quoted cdr }
  | Value.Vector arr ->
    let elem_types = Array.map arr ~f:type_of_quoted |> Array.to_list in
    let elem_type = List.fold elem_types ~init:Types.Nil ~f:Types.join in
    Types.Vector elem_type
  | Value.Function _ | Value.Builtin _ ->
    Types.Function { args = None; ret = Types.Any }

(** Built-in function type signatures *)
let builtin_sig = function
  (* Arithmetic - return type depends on args, simplified to Any for now *)
  | "+" | "-" | "*" | "/" -> Some Types.(Function { args = None; ret = Any })
  (* List operations *)
  | "cons" ->
    Some Types.(Function {
        args = Some [Var "a"; Var "b"];
        ret = Cons { car = Var "a"; cdr = Var "b" }
      })
  | "car" ->
    Some Types.(Function {
        args = Some [Cons { car = Var "a"; cdr = Any }];
        ret = Var "a"
      })
  | "cdr" ->
    Some Types.(Function {
        args = Some [Cons { car = Any; cdr = Var "a" }];
        ret = Var "a"
      })
  | "list" -> Some Types.(Function { args = None; ret = Any })
  (* Type predicates *)
  | "consp" | "listp" | "atom" | "null" | "integerp" | "floatp"
  | "stringp" | "symbolp" | "keywordp" | "vectorp" | "functionp" ->
    Some Types.(Function { args = Some [Any]; ret = Bool })
  (* Equality *)
  | "eq" | "equal" ->
    Some Types.(Function { args = Some [Any; Any]; ret = Bool })
  (* Other *)
  | "assoc" | "apply" | "funcall" ->
    Some Types.(Function { args = None; ret = Any })
  | _ -> None

(** Analyze an expression and produce a typed AST *)
let rec analyze (env : Env.Type.t) (expr : Value.t) : Ast.t =
  match expr with
  (* Self-evaluating literals *)
  | Value.Nil -> Ast.Literal { value = expr; typ = Types.Nil }
  | Value.T -> Ast.Literal { value = expr; typ = Types.Bool }
  | Value.Int _ -> Ast.Literal { value = expr; typ = Types.Int }
  | Value.Float _ -> Ast.Literal { value = expr; typ = Types.Float }
  | Value.Char _ -> Ast.Literal { value = expr; typ = Types.Char }
  | Value.String _ -> Ast.Literal { value = expr; typ = Types.String }
  | Value.Keyword _ -> Ast.Literal { value = expr; typ = Types.Keyword }
  | Value.Vector _ -> Ast.Literal { value = expr; typ = type_of_quoted expr }
  | Value.Function _ | Value.Builtin _ ->
    Ast.Literal { value = expr; typ = Types.(Function { args = None; ret = Any }) }

  (* Symbol - variable reference *)
  | Value.Symbol name ->
    let typ = match Env.Type.lookup env name with
      | Some t -> t
      | None -> Types.Any  (* Global or unknown *)
    in
    Ast.Var { name; typ }

  (* Cons cell - either special form or function call *)
  | Value.Cons { car; cdr } ->
    analyze_form env car cdr

(** Analyze a form (car . cdr) *)
and analyze_form env car cdr =
  match car with
  | Value.Symbol "quote" ->
    (match Value.to_list cdr with
     | Some [data] -> Ast.Quote { value = data; typ = type_of_quoted data }
     | _ -> failwith "quote: expected 1 argument")

  | Value.Symbol "if" ->
    (match Value.to_list cdr with
     | Some [c; t] -> analyze_if env c t None
     | Some [c; t; e] -> analyze_if env c t (Some e)
     | _ -> failwith "if: expected 2 or 3 arguments")

  | Value.Symbol "progn" ->
    let forms = Value.to_list_exn cdr in
    analyze_progn env forms

  | Value.Symbol "let" ->
    (match Value.to_list cdr with
     | Some (bindings :: body) -> analyze_let env bindings body
     | _ -> failwith "let: expected bindings and body")

  | Value.Symbol "let*" ->
    (match Value.to_list cdr with
     | Some (bindings :: body) -> analyze_let_star env bindings body
     | _ -> failwith "let*: expected bindings and body")

  | Value.Symbol "setq" ->
    (match Value.to_list cdr with
     | Some [Value.Symbol name; value] -> analyze_setq env name value
     | Some args when List.length args >= 2 && List.length args % 2 = 0 ->
       (* Multiple setq: (setq a 1 b 2) -> analyze as sequence *)
       let pairs = List.chunks_of args ~length:2 in
       let last_setq = List.last_exn pairs in
       (match last_setq with
        | [Value.Symbol name; value] -> analyze_setq env name value
        | _ -> failwith "setq: expected symbol and value pairs")
     | _ -> failwith "setq: expected symbol and value")

  | Value.Symbol "lambda" ->
    (match Value.to_list cdr with
     | Some (arg_list :: body) -> analyze_lambda env arg_list body
     | _ -> failwith "lambda: expected argument list and body")

  | Value.Symbol "defun" ->
    (match Value.to_list cdr with
     | Some (Value.Symbol name :: arg_list :: body) ->
       analyze_defun env name arg_list body
     | _ -> failwith "defun: expected name, argument list, and body")

  | Value.Symbol "cond" ->
    let clauses = Value.to_list_exn cdr in
    analyze_cond env clauses

  (* Function call *)
  | _ ->
    let func = analyze env car in
    let args = Value.to_list_exn cdr |> List.map ~f:(analyze env) in
    let ret_type = match car with
      | Value.Symbol name ->
        (match builtin_sig name with
         | Some Types.(Function { ret; _ }) -> ret
         | _ -> Types.Any)
      | _ -> Types.Any
    in
    Ast.Call { func; args; typ = ret_type }

(** Analyze if expression *)
and analyze_if env cond_expr then_expr else_expr_opt =
  let cond = analyze env cond_expr in
  let then_ = analyze env then_expr in
  let else_ = Option.map else_expr_opt ~f:(analyze env) in
  let then_type = Ast.typeof then_ in
  let else_type = match else_ with
    | None -> Types.Nil
    | Some e -> Ast.typeof e
  in
  Ast.If { cond; then_; else_; typ = Types.join then_type else_type }

(** Analyze progn expression *)
and analyze_progn env forms =
  let analyzed = List.map forms ~f:(analyze env) in
  let typ = match List.last analyzed with
    | None -> Types.Nil
    | Some last -> Ast.typeof last
  in
  Ast.Progn { forms = analyzed; typ }

(** Parse a let binding *)
and parse_binding env (b : Value.t) : string * Ast.t =
  match b with
  | Value.Symbol name -> (name, Ast.Literal { value = Value.Nil; typ = Types.Nil })
  | Value.Cons { car = Value.Symbol name; cdr } ->
    (match Value.to_list cdr with
     | Some [init] -> (name, analyze env init)
     | _ -> failwith "Invalid let binding")
  | _ -> failwith "Invalid let binding"

(** Analyze let expression *)
and analyze_let env bindings_val body =
  let binding_list = Value.to_list_exn bindings_val in
  (* Analyze initializers in outer environment *)
  let parsed = List.map binding_list ~f:(parse_binding env) in
  (* Create inner environment *)
  let inner_env = List.fold parsed ~init:env ~f:(fun e (name, init) ->
      Env.Type.extend e name (Ast.typeof init))
  in
  (* Analyze body in inner environment *)
  let body_asts = List.map body ~f:(analyze inner_env) in
  let typ = match List.last body_asts with
    | None -> Types.Nil
    | Some last -> Ast.typeof last
  in
  (* Check for mutations *)
  let bindings = List.map parsed ~f:(fun (name, init) ->
      let is_mutated = List.exists body_asts ~f:(Ast.is_mutated_in name) in
      Ast.{ name; init; is_mutated })
  in
  Ast.Let { bindings; body = body_asts; typ }

(** Analyze let* expression *)
and analyze_let_star env bindings_val body =
  let binding_list = Value.to_list_exn bindings_val in
  (* Analyze bindings sequentially, building environment *)
  let rec process_bindings env acc = function
    | [] -> (env, List.rev acc)
    | b :: rest ->
      let (name, init) = parse_binding env b in
      let new_env = Env.Type.extend env name (Ast.typeof init) in
      process_bindings new_env ((name, init) :: acc) rest
  in
  let (final_env, parsed) = process_bindings env [] binding_list in
  (* Analyze body *)
  let body_asts = List.map body ~f:(analyze final_env) in
  let typ = match List.last body_asts with
    | None -> Types.Nil
    | Some last -> Ast.typeof last
  in
  (* Check for mutations - need to check in subsequent bindings AND body *)
  let bindings = List.mapi parsed ~f:(fun i (name, init) ->
      let subsequent = List.drop parsed (i + 1) in
      let is_mutated =
        List.exists subsequent ~f:(fun (_, ast) -> Ast.is_mutated_in name ast) ||
        List.exists body_asts ~f:(Ast.is_mutated_in name)
      in
      Ast.{ name; init; is_mutated })
  in
  Ast.LetStar { bindings; body = body_asts; typ }

(** Analyze setq expression *)
and analyze_setq env name value_expr =
  let value = analyze env value_expr in
  Ast.Setq { name; value; typ = Ast.typeof value }

(** Analyze lambda expression *)
and analyze_lambda env arg_list_val body =
  let args = Value.to_list_exn arg_list_val |> Types.parse_arg_spec in
  (* Create environment with argument bindings *)
  let arg_bindings = List.map (Types.arg_names args) ~f:(fun n -> (n, Types.Any)) in
  let inner_env = Env.Type.extend_many env arg_bindings in
  (* Analyze body *)
  let body_asts = List.map body ~f:(analyze inner_env) in
  let ret_type = match List.last body_asts with
    | None -> Types.Nil
    | Some last -> Ast.typeof last
  in
  let arg_types = List.map (Types.arg_names args) ~f:(fun _ -> Types.Any) in
  let typ = Types.Function { args = Some arg_types; ret = ret_type } in
  Ast.Lambda { args; body = body_asts; typ }

(** Analyze defun expression *)
and analyze_defun env name arg_list_val body =
  let args = Value.to_list_exn arg_list_val |> Types.parse_arg_spec in
  (* Create environment with argument bindings and recursive reference *)
  let arg_bindings = List.map (Types.arg_names args) ~f:(fun n -> (n, Types.Any)) in
  let fun_type_placeholder = Types.Function { args = None; ret = Types.Any } in
  let inner_env =
    Env.Type.extend_many env ((name, fun_type_placeholder) :: arg_bindings)
  in
  (* Analyze body *)
  let body_asts = List.map body ~f:(analyze inner_env) in
  let ret_type = match List.last body_asts with
    | None -> Types.Nil
    | Some last -> Ast.typeof last
  in
  let arg_types = List.map (Types.arg_names args) ~f:(fun _ -> Types.Any) in
  let fun_typ = Types.Function { args = Some arg_types; ret = ret_type } in
  Ast.Defun { name; args; body = body_asts; fun_typ; typ = Types.Symbol }

(** Analyze cond expression *)
and analyze_cond env clauses =
  let analyzed_clauses = List.map clauses ~f:(fun clause ->
      match Value.to_list clause with
      | Some (test :: body) ->
        let test_ast = analyze env test in
        let body_asts = List.map body ~f:(analyze env) in
        (test_ast, body_asts)
      | _ -> failwith "Invalid cond clause")
  in
  let result_types = List.map analyzed_clauses ~f:(fun (test, body) ->
      match List.last body with
      | Some last -> Ast.typeof last
      | None -> Ast.typeof test)
  in
  let typ = List.fold result_types ~init:Types.Nil ~f:Types.join in
  Ast.Cond { clauses = analyzed_clauses; typ }

(** Analyze a list of top-level expressions *)
let analyze_toplevel exprs =
  let env = Env.Type.empty in
  let rec process env acc = function
    | [] -> List.rev acc
    | expr :: rest ->
      let ast = analyze env expr in
      (* Update environment for defun *)
      let new_env = match ast with
        | Ast.Defun { name; fun_typ; _ } ->
          Env.Type.extend env name fun_typ
        | _ -> env
      in
      process new_env (ast :: acc) rest
  in
  process env [] exprs
