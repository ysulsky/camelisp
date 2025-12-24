(** main.ml - Camelisp REPL *)

open! Core
open Camelisp

(** Language keywords for completion *)
let keywords = [
  "quote"; "quasiquote"; "unquote"; "unquote-splicing"; "function";
  "if"; "cond"; "progn"; "let"; "let*"; "setq"; "lambda"; "defun";
  "nil"; "t";
  "compile"; "interpret"; "exit";
]

(** Check if character is a delimiter *)
let is_delimiter c =
  String.mem " \t\n\r()[]'\",`" c

(** Get the atom fragment before cursor for completion *)
let get_atom_fragment text =
  match String.rfindi text ~f:(fun _ c -> is_delimiter c) with
  | None -> text
  | Some i -> String.subo text ~pos:(i + 1)

(** Completion generator *)
let complete text =
  let fragment = get_atom_fragment text in
  if String.is_empty fragment && not (String.is_empty text) then
    Readline.Empty
  else
    let globals = Runtime.global_names () in
    let all = List.dedup_and_sort (keywords @ globals) ~compare:String.compare in
    let matches = List.filter all ~f:(String.is_prefix ~prefix:fragment) in
    if List.is_empty matches then
      Readline.Empty
    else
      Readline.Custom (List.map matches ~f:(fun s -> (s, ' ')))

(** Check if input has balanced delimiters *)
let is_balanced s =
  let rec check chars parens brackets in_string in_char =
    match chars with
    | [] -> parens = 0 && brackets = 0 && not in_string && not in_char
    | ';' :: rest when not in_string && not in_char ->
      check (List.drop_while rest ~f:(fun c -> not (Char.equal c '\n')))
        parens brackets in_string in_char
    | '\\' :: _ :: rest when in_string || in_char ->
      check rest parens brackets in_string in_char
    | '"' :: rest when not in_char ->
      check rest parens brackets (not in_string) in_char
    | '?' :: _ :: rest when not in_string ->
      check rest parens brackets in_string false
    | '(' :: rest when not in_string && not in_char ->
      check rest (parens + 1) brackets in_string in_char
    | ')' :: rest when not in_string && not in_char ->
      if parens <= 0 then false
      else check rest (parens - 1) brackets in_string in_char
    | '[' :: rest when not in_string && not in_char ->
      check rest parens (brackets + 1) in_string in_char
    | ']' :: rest when not in_string && not in_char ->
      if brackets <= 0 then false
      else check rest parens (brackets - 1) in_string in_char
    | _ :: rest ->
      check rest parens brackets in_string in_char
  in
  check (String.to_list s) 0 0 false false

(** Main REPL loop *)
let run_repl () =
  let continue = ref true in

  (* Register exit *)
  Runtime.register "exit" (Value.Builtin ("exit", fun _ ->
      continue := false;
      Value.Nil));

  (* Register compile/interpret implementations *)
  Runtime.register_compile Compiler.compile_elisp;
  Runtime.register_interpret Eval.eval_toplevel;

  (* Verbose settings *)
  Runtime.register "set-compile-verbose"
    (Value.Builtin ("set-compile-verbose", function
         | [v] -> Compiler.verbose := Value.is_truthy v; v
         | _ -> failwith "set-compile-verbose: expected 1 argument"));

  Runtime.register "set-keep-compile-artifacts"
    (Value.Builtin ("set-keep-compile-artifacts", function
         | [v] -> Compiler.keep_artifacts := Value.is_truthy v; v
         | _ -> failwith "set-keep-compile-artifacts: expected 1 argument"));

  Readline.init ();

  printf "Welcome to Camelisp REPL!\n";
  printf "Use (exit) or Ctrl+D to quit.\n";
  printf "Use TAB for completion.\n%!";

  let buffer = Buffer.create 256 in
  let prompt = ref "> " in

  while !continue do
    match Readline.readline ~prompt:!prompt ~completion_fun:complete () with
    | None ->
      continue := false;
      printf "\n%!"
    | Some line ->
      Buffer.add_string buffer line;
      Buffer.add_char buffer '\n';

      let input = Buffer.contents buffer in
      let trimmed = String.strip input in

      if String.is_empty trimmed then begin
        Buffer.clear buffer;
        prompt := "> "
      end else if not (is_balanced input) then begin
        prompt := "... "
      end else begin
        match Parse.from_string input with
        | Error msg ->
          printf "Parse error: %s\n%!" msg;
          Buffer.clear buffer;
          prompt := "> "
        | Ok expr ->
          if not (String.is_empty trimmed) then
            Readline.add_history trimmed;

          Buffer.clear buffer;
          prompt := "> ";

          begin try
              let result = Eval.eval Eval.empty_env expr in
              printf "%s\n%!" (Value.to_string result)
            with
            | Failure msg -> printf "Error: %s\n%!" msg
            | exn -> printf "Error: %s\n%!" (Exn.to_string exn)
          end
      end
  done;

  printf "Goodbye!\n%!"

let () = run_repl ()
