(** lexer.mll - Lexical analyzer for Elisp *)
{
open Parser

(** Unescape a character literal *)
let unescape_char s =
  if String.length s = 1 then s.[0]
  else match s.[1] with
    | 'n' -> '\n'
    | 't' -> '\t'
    | 'r' -> '\r'
    | 'b' -> '\b'
    | '\\' -> '\\'
    | '"' -> '"'
    | 's' -> ' '
    | '0'..'7' as c ->
      (* Octal escape *)
      let code = ref (Char.code c - Char.code '0') in
      for i = 2 to min 3 (String.length s - 1) do
        if s.[i] >= '0' && s.[i] <= '7' then
          code := !code * 8 + (Char.code s.[i] - Char.code '0')
      done;
      Char.chr (min 255 !code)
    | c -> c

(** Unescape a string literal *)
let unescape_string s =
  let buf = Buffer.create (String.length s) in
  let i = ref 0 in
  let len = String.length s in
  while !i < len do
    if s.[!i] = '\\' && !i + 1 < len then begin
      let c = match s.[!i + 1] with
        | 'n' -> '\n'
        | 't' -> '\t'
        | 'r' -> '\r'
        | 'b' -> '\b'
        | '\\' -> '\\'
        | '"' -> '"'
        | '0'..'7' ->
          let start = !i + 1 in
          let stop = ref start in
          while !stop < len && !stop < start + 3 &&
                s.[!stop] >= '0' && s.[!stop] <= '7' do
            incr stop
          done;
          let code = int_of_string ("0o" ^ String.sub s start (!stop - start)) in
          i := !stop - 2;  (* Adjust for outer increment *)
          Char.chr (min 255 code)
        | c -> c
      in
      Buffer.add_char buf c;
      i := !i + 2
    end else begin
      Buffer.add_char buf s.[!i];
      incr i
    end
  done;
  Buffer.contents buf
}

(* Regular expression definitions *)
let digit = ['0'-'9']
let int_lit = ['-' '+']? digit+
let float_lit = ['-' '+']? (digit+ ('.' digit* (['e' 'E'] ['-' '+']? digit+)? | ['e' 'E'] ['-' '+']? digit+) | '.' digit+ (['e' 'E'] ['-' '+']? digit+)?)

let symbol_start = ['a'-'z' 'A'-'Z' '*' '+' '/' '<' '=' '>' '?' '!' '_' '$' '%' '&' '~' '^' '-']
let symbol_char = symbol_start | digit | '.' | ':'
let symbol_lit = symbol_start symbol_char*

let keyword_lit = ':' symbol_char+
let char_escape = '\\' (['n' 't' 'r' 'b' '\\' '"' 's'] | ['0'-'7'] ['0'-'7']? ['0'-'7']? | _)
let char_lit = '?' (_ | char_escape)

(* Main lexer rule *)
rule token = parse
  | [' ' '\t' '\n' '\r']+  { token lexbuf }
  | ';' [^'\n']* ('\n'|eof) { token lexbuf }
  | "#|"                    { block_comment 1 lexbuf }

  | '('     { LPAREN }
  | ')'     { RPAREN }
  | '['     { LBRACKET }
  | ']'     { RBRACKET }
  | '.'     { DOT }
  | '\''    { QUOTE }
  | '`'     { BACKQUOTE }
  | ','     { COMMA }
  | ",@"    { COMMA_AT }
  | "#'"    { FUNCTION }

  | "nil"   { NIL }
  | "t"     { T }

  | int_lit as s {
      try INT (int_of_string s)
      with _ -> SYMBOL s
    }
  | float_lit as s {
      try FLOAT (float_of_string s)
      with _ -> SYMBOL s
    }
  | '"' ([^'"' '\\'] | '\\' _)* '"' as s {
      let content = String.sub s 1 (String.length s - 2) in
      STRING (unescape_string content)
    }
  | keyword_lit as s {
      KEYWORD (String.sub s 1 (String.length s - 1))
    }
  | char_lit as s {
      let char_part = String.sub s 1 (String.length s - 1) in
      CHAR (unescape_char char_part)
    }
  | symbol_lit as s { SYMBOL s }

  | eof { EOF }
  | _ as c {
      failwith (Printf.sprintf "Lexer error: unexpected character '%c'" c)
    }

(* Nested block comment handling *)
and block_comment level = parse
  | "#|" { block_comment (level + 1) lexbuf }
  | "|#" { if level = 1 then token lexbuf else block_comment (level - 1) lexbuf }
  | eof  { failwith "Unterminated block comment" }
  | _    { block_comment level lexbuf }
