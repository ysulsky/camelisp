(** codegen.ml - OCaml code generation from typed AST *)

open! Core

(** Box a value from native representation to Value.t *)
let box_int code = sprintf "(Value.Int (%s))" code
let box_float code = sprintf "(Value.Float (%s))" code
let box_bool code = sprintf "(if %s then Value.T else Value.Nil)" code

let box repr code =
  match repr with
  | Env.R_Int -> box_int code
  | Env.R_Float -> box_float code
  | Env.R_Bool -> box_bool code
  | Env.R_Value -> code

(** Unbox a Value.t to native representation *)
let unbox_int code =
  sprintf "(match %s with Value.Int i -> i | v -> Runtime.type_error \"int\" v)" code

let unbox_float code =
  sprintf "(match %s with Value.Float f -> f | v -> Runtime.type_error \"float\" v)" code

let unbox_bool code =
  sprintf "(Value.is_truthy %s)" code

let unbox repr code =
  match repr with
  | Env.R_Int -> unbox_int code
  | Env.R_Float -> unbox_float code
  | Env.R_Bool -> unbox_bool code
  | Env.R_Value -> code

(** Convert between representations *)
let convert ~from ~to_ code =
  if Env.equal_repr from to_ then code
  else match from, to_ with
    | Env.R_Int, Env.R_Value -> box_int code
    | Env.R_Float, Env.R_Value -> box_float code
    | Env.R_Bool, Env.R_Value -> box_bool code
    | Env.R_Value, Env.R_Int -> unbox_int code
    | Env.R_Value, Env.R_Float -> unbox_float code
    | Env.R_Value, Env.R_Bool -> unbox_bool code
    | Env.R_Int, Env.R_Float -> sprintf "(Float.of_int %s)" code
    | Env.R_Float, Env.R_Int -> sprintf "(Int.of_float %s)" code
    | Env.R_Bool, Env.R_Int -> sprintf "(if %s then 1 else 0)" code
    | Env.R_Bool, Env.R_Float -> sprintf "(if %s then 1.0 else 0.0)" code
    | Env.R_Int, Env.R_Bool -> sprintf "(%s <> 0)" code
    | Env.R_Float, Env.R_Bool -> sprintf "(Float.(<>) %s 0.0)" code

(** Generate code for a quoted value *)
let rec quote_value = function
  | Value.Nil -> "Value.Nil"
  | Value.T -> "Value.T"
  | Value.Int i -> sprintf "(Value.Int %d)" i
  | Value.Float f -> sprintf "(Value.Float %F)" f
  | Value.Char c -> sprintf "(Value.Char %C)" c
  | Value.String s -> sprintf "(Value.String %S)" s
  | Value.Symbol s -> sprintf "(Value.Symbol %S)" s
  | Value.Keyword k -> sprintf "(Value.Keyword %S)" k
  | Value.Cons { car; cdr } ->
    sprintf "(Value.Cons { car = %s; cdr = %s })"
      (quote_value car) (quote_value cdr)
  | Value.Vector arr ->
    let elems = Array.to_list arr |> List.map ~f:quote_value in
    sprintf "(Value.Vector [|%s|])" (String.concat ~sep:"; " elems)
  | Value.Function _ -> "(Value.Builtin (\"<quoted-fn>\", fun _ -> Value.Nil))"
  | Value.Builtin _ -> "(Value.Builtin (\"<quoted-builtin>\", fun _ -> Value.Nil))"

(** Generate code for an AST node, targeting a specific representation *)
let rec generate (env : Env.Trans.t) (target : Env.repr) (ast : Ast.t) : string =
  let code, repr = generate_node env ast in
  convert ~from:repr ~to_:target code

(** Generate code for an AST node, returning code and its representation *)
and generate_node (env : Env.Trans.t) (ast : Ast.t) : string * Env.repr =
  match ast with
  | Ast.Literal { value; typ } ->
    generate_literal value typ

  | Ast.Quote { value; _ } ->
    (quote_value value, Env.R_Value)

  | Ast.Var { name; typ } ->
    generate_var env name typ

  | Ast.If { cond; then_; else_; typ } ->
    generate_if env cond then_ else_ typ

  | Ast.Progn { forms; _ } ->
    generate_progn env forms

  | Ast.Let { bindings; body; typ = _ } ->
    generate_let env bindings body

  | Ast.LetStar { bindings; body; typ = _ } ->
    generate_let_star env bindings body

  | Ast.Setq { name; value; _ } ->
    generate_setq env name value

  | Ast.Lambda { args; body; typ } ->
    (generate_lambda env args body typ, Env.R_Value)

  | Ast.Defun { name; _ } ->
    (sprintf "(Value.Symbol %S)" name, Env.R_Value)

  | Ast.Cond { clauses; typ } ->
    generate_cond env clauses typ

  | Ast.Call { func; args; typ } ->
    generate_call env func args typ

(** Generate code for a literal *)
and generate_literal value typ =
  match typ with
  | Types.Int ->
    (match value with Value.Int i -> (Int.to_string i, Env.R_Int) | _ -> assert false)
  | Types.Float ->
    (match value with Value.Float f -> (Float.to_string f, Env.R_Float) | _ -> assert false)
  | Types.Nil -> ("false", Env.R_Bool)
  | Types.Bool ->
    (match value with Value.T -> ("true", Env.R_Bool) | _ -> ("false", Env.R_Bool))
  | _ -> (quote_value value, Env.R_Value)

(** Generate code for a variable reference *)
and generate_var env name typ =
  match Env.Trans.lookup env name with
  | Some info ->
    let access = if info.is_mutated || info.needs_boxing
      then sprintf "!%s" info.ocaml_name
      else info.ocaml_name
    in
    let repr = if info.needs_boxing then Env.R_Value else info.repr in
    (access, repr)
  | None ->
    (* Global variable *)
    let repr = Env.repr_of_type typ in
    (sprintf "(Runtime.lookup %S)" name, repr)

(** Generate code for if expression *)
and generate_if env cond then_ else_ typ =
  let cond_code = generate env Env.R_Bool cond in
  let target_repr = Env.repr_of_type typ in
  let then_code = generate env target_repr then_ in
  let else_code = match else_ with
    | Some e -> generate env target_repr e
    | None -> convert ~from:Env.R_Bool ~to_:target_repr "false"
  in
  let code = sprintf "(if %s then %s else %s)" cond_code then_code else_code in
  (code, target_repr)

(** Generate code for progn *)
and generate_progn env forms =
  match forms with
  | [] -> ("Value.Nil", Env.R_Value)
  | [form] -> generate_node env form
  | _ ->
    let init = List.drop_last_exn forms in
    let last = List.last_exn forms in
    let init_stmts = List.map init ~f:(fun f ->
        sprintf "ignore (%s : Value.t)" (generate env Env.R_Value f))
    in
    let last_code, last_repr = generate_node env last in
    let code = sprintf "(%s; %s)"
        (String.concat ~sep:"; " init_stmts)
        last_code
    in
    (code, last_repr)

(** Generate code for let binding *)
and generate_let env bindings body =
  let env_ref = ref env in
  let binding_stmts = List.map bindings ~f:(fun b ->
      let ocaml_name = Env.Trans.fresh_name b.Ast.name in
      let repr = Env.repr_of_type (Ast.typeof b.init) in
      let init_code = generate env repr b.init in
      let use_ref = b.is_mutated in
      env_ref := Env.Trans.add !env_ref
          ~elisp_name:b.name
          ~ocaml_name
          ~repr
          ~is_mutated:b.is_mutated
          ~needs_boxing:false;
      if use_ref then
        sprintf "let %s = ref (%s) in" ocaml_name init_code
      else
        sprintf "let %s = %s in" ocaml_name init_code)
  in
  let body_code, body_repr = generate_progn !env_ref body in
  let code = sprintf "(%s\n%s)" (String.concat ~sep:"\n" binding_stmts) body_code in
  (code, body_repr)

(** Generate code for let* binding *)
and generate_let_star env bindings body =
  let rec build_env env = function
    | [] -> generate_progn env body
    | b :: rest ->
      let ocaml_name = Env.Trans.fresh_name b.Ast.name in
      let repr = Env.repr_of_type (Ast.typeof b.init) in
      let init_code = generate env repr b.init in
      let use_ref = b.is_mutated in
      let new_env = Env.Trans.add env
          ~elisp_name:b.name
          ~ocaml_name
          ~repr
          ~is_mutated:b.is_mutated
          ~needs_boxing:false
      in
      let rest_code, rest_repr = build_env new_env rest in
      let binding = if use_ref
        then sprintf "let %s = ref (%s) in" ocaml_name init_code
        else sprintf "let %s = %s in" ocaml_name init_code
      in
      (sprintf "(%s\n%s)" binding rest_code, rest_repr)
  in
  build_env env bindings

(** Generate code for setq *)
and generate_setq env name value =
  let value_code, value_repr = generate_node env value in
  match Env.Trans.lookup env name with
  | Some info when info.is_mutated ->
    let rhs = if info.needs_boxing || not (Env.equal_repr info.repr value_repr)
      then convert ~from:value_repr ~to_:(if info.needs_boxing then Env.R_Value else info.repr) value_code
      else value_code
    in
    (sprintf "(%s := %s; %s)" info.ocaml_name rhs value_code, value_repr)
  | Some _ ->
    failwith (sprintf "Cannot setq immutable variable: %s" name)
  | None ->
    (* Global variable *)
    let boxed = convert ~from:value_repr ~to_:Env.R_Value value_code in
    (sprintf "(Runtime.set_global %S %s)" name boxed, Env.R_Value)

(** Generate code for lambda *)
and generate_lambda env args body typ =
  let buf = Buffer.create 256 in
  Buffer.add_string buf "(Value.Function (fun __args__ ->\n";

  (* Arity check *)
  let min_args = List.length args.Types.required in
  let has_rest = Option.is_some args.rest in
  let max_args = if has_rest then None
    else Some (min_args + List.length args.optional)
  in
  Buffer.add_string buf (sprintf "  let __n__ = List.length __args__ in\n");
  (match max_args with
   | None ->
     Buffer.add_string buf (sprintf "  if __n__ < %d then Runtime.arity_error %d __n__;\n" min_args min_args)
   | Some max when max = min_args ->
     Buffer.add_string buf (sprintf "  if __n__ <> %d then Runtime.arity_error %d __n__;\n" min_args min_args)
   | Some max ->
     Buffer.add_string buf (sprintf "  if __n__ < %d || __n__ > %d then Runtime.arity_error %d __n__;\n" min_args max min_args));

  (* Bind arguments *)
  let env_ref = ref env in
  let idx = ref 0 in

  (* Required args *)
  List.iter args.required ~f:(fun name ->
      let ocaml_name = Env.Trans.fresh_name name in
      Buffer.add_string buf (sprintf "  let %s = List.nth_exn __args__ %d in\n" ocaml_name !idx);
      env_ref := Env.Trans.add !env_ref
          ~elisp_name:name ~ocaml_name ~repr:Env.R_Value
          ~is_mutated:false ~needs_boxing:false;
      incr idx);

  (* Optional args *)
  List.iter args.optional ~f:(fun (name, default) ->
      let ocaml_name = Env.Trans.fresh_name name in
      let default_code = match default with
        | Some v -> quote_value v
        | None -> "Value.Nil"
      in
      Buffer.add_string buf (sprintf "  let %s = if __n__ > %d then List.nth_exn __args__ %d else %s in\n"
                               ocaml_name !idx !idx default_code);
      env_ref := Env.Trans.add !env_ref
          ~elisp_name:name ~ocaml_name ~repr:Env.R_Value
          ~is_mutated:false ~needs_boxing:false;
      incr idx);

  (* Rest arg *)
  Option.iter args.rest ~f:(fun name ->
      let ocaml_name = Env.Trans.fresh_name name in
      Buffer.add_string buf (sprintf "  let %s = Value.of_list (List.drop __args__ %d) in\n"
                               ocaml_name !idx);
      env_ref := Env.Trans.add !env_ref
          ~elisp_name:name ~ocaml_name ~repr:Env.R_Value
          ~is_mutated:false ~needs_boxing:false);

  (* Generate body *)
  let body_code = generate !env_ref Env.R_Value (Ast.Progn { forms = body; typ }) in
  Buffer.add_string buf (sprintf "  %s\n))" body_code);

  Buffer.contents buf

(** Generate code for cond *)
and generate_cond env clauses typ =
  let target_repr = Env.repr_of_type typ in
  let rec build = function
    | [] -> convert ~from:Env.R_Bool ~to_:target_repr "false"
    | (test, body) :: rest ->
      let test_code = generate env Env.R_Bool test in
      let body_forms = if List.is_empty body then [test] else body in
      let body_code = generate env target_repr (Ast.Progn { forms = body_forms; typ }) in
      sprintf "(if %s then %s else %s)" test_code body_code (build rest)
  in
  (build clauses, target_repr)

(** Generate code for function call *)
and generate_call env func args typ =
  let target_repr = Env.repr_of_type typ in

  (* Check for optimizable arithmetic *)
  let optimized = match func, args with
    | Ast.Var { name = "+"; _ }, [a; b] when Env.equal_repr target_repr Env.R_Int ->
      Some (sprintf "(%s + %s)" (generate env Env.R_Int a) (generate env Env.R_Int b), Env.R_Int)
    | Ast.Var { name = "-"; _ }, [a; b] when Env.equal_repr target_repr Env.R_Int ->
      Some (sprintf "(%s - %s)" (generate env Env.R_Int a) (generate env Env.R_Int b), Env.R_Int)
    | Ast.Var { name = "*"; _ }, [a; b] when Env.equal_repr target_repr Env.R_Int ->
      Some (sprintf "(%s * %s)" (generate env Env.R_Int a) (generate env Env.R_Int b), Env.R_Int)
    | Ast.Var { name = "/"; _ }, [a; b] when Env.equal_repr target_repr Env.R_Int ->
      Some (sprintf "(%s / %s)" (generate env Env.R_Int a) (generate env Env.R_Int b), Env.R_Int)
    | Ast.Var { name = "cons"; _ }, [a; b] ->
      Some (sprintf "(Value.Cons { car = %s; cdr = %s })"
              (generate env Env.R_Value a) (generate env Env.R_Value b), Env.R_Value)
    | _ -> None
  in

  match optimized with
  | Some result -> result
  | None ->
    let func_code = generate env Env.R_Value func in
    let arg_codes = List.map args ~f:(generate env Env.R_Value) in
    let call = sprintf "(Runtime.apply %s [%s])"
        func_code (String.concat ~sep:"; " arg_codes)
    in
    (call, Env.R_Value)

(** Generate a complete module from top-level AST nodes *)
let generate_module asts =
  let buf = Buffer.create 4096 in

  Buffer.add_string buf "(* Generated by Camelisp *)\n\n";
  Buffer.add_string buf "open! Core\n\n";

  (* Generate definitions *)
  Buffer.add_string buf "let run () =\n";
  Buffer.add_string buf "  let __env__ = String.Table.create () in\n";

  let env = Env.Trans.empty in
  List.iter asts ~f:(fun ast ->
      match ast with
      | Ast.Defun { name; args; body; typ; _ } ->
        let lambda_code = generate_lambda env args body typ in
        Buffer.add_string buf (sprintf "  let %s = %s in\n"
                                 (Env.Trans.fresh_name name) lambda_code);
        Buffer.add_string buf (sprintf "  Hashtbl.set __env__ ~key:%S ~data:%s;\n"
                                 name (Env.Trans.fresh_name name))
      | _ ->
        let code = generate env Env.R_Value ast in
        Buffer.add_string buf (sprintf "  ignore (%s : Value.t);\n" code));

  Buffer.add_string buf "  Hashtbl.to_alist __env__\n\n";

  Buffer.add_string buf "let () = Compiler.set_result (run ())\n";

  Buffer.contents buf
