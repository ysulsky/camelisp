(** runtime.ml - Runtime support for Camelisp *)

open! Core

(** Global environment *)
let globals : Value.t String.Table.t = String.Table.create ()

(** Initialize globals with built-in functions *)
let () =
  List.iter Builtins.all ~f:(fun (name, f) ->
      Hashtbl.set globals ~key:name ~data:(Value.Builtin (name, f)));
  Hashtbl.set globals ~key:"nil" ~data:Value.Nil;
  Hashtbl.set globals ~key:"t" ~data:Value.T

(** Look up a global variable *)
let lookup name =
  match Hashtbl.find globals name with
  | Some v -> v
  | None -> failwith (sprintf "Void variable: %s" name)

(** Set a global variable *)
let set_global name value =
  Hashtbl.set globals ~key:name ~data:value;
  value

(** Register a global function/value *)
let register name value =
  Hashtbl.set globals ~key:name ~data:value

(** Get all global symbol names *)
let global_names () = Hashtbl.keys globals

(** Apply a function to arguments *)
let apply func args =
  match func with
  | Value.Function f -> f args
  | Value.Builtin (_, f) -> f args
  | _ -> failwith (sprintf "Not a function: %s" (Value.to_string func))

(** Type error helper (used by generated code) *)
let type_error expected v =
  failwith (sprintf "Type error: expected %s, got %s" expected (Value.to_string v))

(** Arity error helper (used by generated code) *)
let arity_error expected got =
  failwith (sprintf "Arity error: expected %d args, got %d" expected got)

(** Funcall built-in *)
let funcall = function
  | [] -> failwith "funcall: requires at least 1 argument"
  | func :: args ->
    let f = match func with
      | Value.Function _ | Value.Builtin _ -> func
      | Value.Symbol name -> lookup name
      | _ -> failwith (sprintf "funcall: not a function: %s" (Value.to_string func))
    in
    apply f args

(** Apply built-in *)
let apply_builtin = function
  | [func; args_list] ->
    let f = match func with
      | Value.Function _ | Value.Builtin _ -> func
      | Value.Symbol name -> lookup name
      | _ -> failwith (sprintf "apply: not a function: %s" (Value.to_string func))
    in
    let args = Value.to_list_exn args_list in
    apply f args
  | args -> Builtins.arity_error 2 (List.length args)

(** Register funcall and apply *)
let () =
  register "funcall" (Value.Builtin ("funcall", funcall));
  register "apply" (Value.Builtin ("apply", apply_builtin))

(** Compile/interpret implementation hooks *)
let compile_impl : (Value.t list -> (string * Value.t) list) option ref = ref None
let interpret_impl : (Value.t list -> Value.t) option ref = ref None

let register_compile f = compile_impl := Some f
let register_interpret f = interpret_impl := Some f

(** Compile built-in *)
let compile = function
  | [code] ->
    (match !compile_impl with
     | None -> failwith "compile: implementation not registered"
     | Some f ->
       let exprs = Value.to_list_exn code in
       let result = f exprs in
       Value.of_list (List.map result ~f:(fun (name, v) ->
           Value.Cons { car = Value.Symbol name; cdr = v })))
  | args -> Builtins.arity_error 1 (List.length args)

(** Interpret built-in *)
let interpret = function
  | [code] ->
    (match !interpret_impl with
     | None -> failwith "interpret: implementation not registered"
     | Some f ->
       let exprs = Value.to_list_exn code in
       f exprs)
  | args -> Builtins.arity_error 1 (List.length args)

let () =
  register "compile" (Value.Builtin ("compile", compile));
  register "interpret" (Value.Builtin ("interpret", interpret))
