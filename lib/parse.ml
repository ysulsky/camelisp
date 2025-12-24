(** parse.ml - High-level parsing interface *)

open! Core

exception Parse_error of string

(** Parse a single expression from a lexbuf *)
let from_lexbuf lexbuf =
  try
    Ok (Parser.main Lexer.token lexbuf)
  with
  | Failure msg -> Error msg
  | Parser.Error ->
    let pos = lexbuf.Lexing.lex_curr_p in
    Error (sprintf "Syntax error at line %d, column %d"
             pos.pos_lnum (pos.pos_cnum - pos.pos_bol + 1))

(** Parse a single expression from a string *)
let from_string ?(filename = "<string>") s =
  let lexbuf = Lexing.from_string s in
  lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = filename };
  from_lexbuf lexbuf

(** Parse a single expression from a channel *)
let from_channel ?(filename = "<channel>") ic =
  let lexbuf = Lexing.from_channel ic in
  lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = filename };
  from_lexbuf lexbuf

(** Parse for REPL - returns None on EOF *)
let repl_parse lexbuf =
  try
    Parser.repl Lexer.token lexbuf
  with
  | Failure msg -> raise (Parse_error msg)
  | Parser.Error ->
    let pos = lexbuf.Lexing.lex_curr_p in
    raise (Parse_error (sprintf "Syntax error at line %d, column %d"
                          pos.pos_lnum (pos.pos_cnum - pos.pos_bol + 1)))

(** Parse multiple expressions from a string *)
let many_from_string ?(filename = "<string>") s =
  let lexbuf = Lexing.from_string s in
  lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = filename };
  let rec loop acc =
    match repl_parse lexbuf with
    | None -> Ok (List.rev acc)
    | Some sexp -> loop (sexp :: acc)
    | exception Parse_error msg -> Error msg
  in
  loop []
