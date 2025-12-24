(** parser.mly - Grammar for Elisp S-expressions *)
%{
open Value

(** Helper to build reader macro expansions *)
let reader_macro name expr =
  of_list [symbol name; expr]
%}

(* Token declarations *)
%token <int> INT
%token <float> FLOAT
%token <string> STRING
%token <string> SYMBOL
%token <string> KEYWORD
%token <char> CHAR
%token LPAREN RPAREN LBRACKET RBRACKET
%token DOT QUOTE BACKQUOTE COMMA COMMA_AT FUNCTION
%token NIL T
%token EOF

(* Entry point *)
%start <Value.t> main
%start <Value.t option> repl

%type <Value.t> sexp atom
%type <Value.t> list_content vector_content
%type <Value.t list> sexp_list

%%

(* Parse one sexp then EOF (for file parsing) *)
main:
  | sexp EOF { $1 }
  ;

(* Parse one sexp or EOF (for REPL) *)
repl:
  | EOF      { None }
  | sexp     { Some $1 }
  ;

sexp:
  | atom                          { $1 }
  | LPAREN list_content RPAREN    { $2 }
  | LBRACKET vector_content RBRACKET { $2 }
  | QUOTE sexp                    { reader_macro "quote" $2 }
  | BACKQUOTE sexp                { reader_macro "quasiquote" $2 }
  | COMMA sexp                    { reader_macro "unquote" $2 }
  | COMMA_AT sexp                 { reader_macro "unquote-splicing" $2 }
  | FUNCTION sexp                 { reader_macro "function" $2 }
  ;

atom:
  | NIL     { Nil }
  | T       { T }
  | INT     { Int $1 }
  | FLOAT   { Float $1 }
  | STRING  { String $1 }
  | SYMBOL  { symbol $1 }
  | KEYWORD { Keyword $1 }
  | CHAR    { Char $1 }
  ;

list_content:
  | (* empty *)           { Nil }
  | sexp_list             { of_list $1 }
  | sexp_list DOT sexp    { of_list_with_tail $1 $3 }
  ;

vector_content:
  | (* empty *)  { Vector [||] }
  | sexp_list    { Vector (Array.of_list $1) }
  ;

sexp_list:
  | sexp           { [$1] }
  | sexp_list sexp { $1 @ [$2] }
  ;

%%
