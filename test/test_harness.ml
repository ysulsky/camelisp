(** test/test_harness.ml - Test harness comparing Camelisp with Emacs *)

open Core
open Core_unix

module Value = Camelisp.Value
module Parse = Camelisp.Parse
module Eval = Camelisp.Eval
module Runtime = Camelisp.Runtime
module Compiler = Camelisp.Compiler

(** Register implementations *)
let () =
  Runtime.register_compile Compiler.compile_elisp;
  Runtime.register_interpret Eval.eval_toplevel

(** Run a shell command and capture output *)
let run_cmd cmd =
  let proc = open_process_full ~env:(environment ()) cmd in
  let stdout = In_channel.input_all proc.stdout |> String.strip in
  let stderr = In_channel.input_all proc.stderr in
  match close_process_full proc with
  | Ok () -> Ok stdout
  | Error _ -> Error stderr

(** Start Emacs daemon for testing *)
let server_name = sprintf "camelisp-test-%d" (Pid.to_int (getpid ()))

let () =
  ignore (run_cmd (sprintf "emacs --daemon=%s" server_name));
  at_exit (fun () ->
      ignore (run_cmd (sprintf "emacsclient -n -s %s --eval '(kill-emacs)'" server_name)))

(** Run expression in Camelisp *)
let run_camelisp expr =
  match Parse.many_from_string expr with
  | Error msg -> Error ("parse error: " ^ msg)
  | Ok exprs ->
    try
      let result = Eval.eval_toplevel exprs in
      Ok (String.strip (Value.to_string result))
    with exn -> Error ("runtime error: " ^ Exn.to_string exn)

(** Run expression in Emacs *)
let run_emacs expr =
  let elisp = sprintf "(princ (eval (car (read-from-string %S))))" expr in
  match run_cmd (sprintf "emacsclient -n -s %s -e %S" server_name elisp) with
  | Ok out -> Ok out
  | Error stderr ->
    if String.is_prefix stderr ~prefix:"emacsclient: can't find socket" then
      run_cmd (sprintf "emacs --batch --eval %S" elisp)
    else
      Error stderr

(** Compare results *)
let compare_case expr =
  match run_camelisp expr, run_emacs expr with
  | Ok mine, Ok theirs when String.equal mine theirs -> ()
  | Ok mine, Ok theirs ->
    failwithf "%s mismatch:\n  camelisp -> %S\n  emacs -> %S" expr mine theirs ()
  | Error e, _ -> failwithf "camelisp error on %S: %s" expr e ()
  | _, Error e -> failwithf "emacs error on %S: %s" expr e ()

(** Test cases *)
let () =
  let cases = [
    "(+ 1 2)";
    "(- 10 3)";
    "(* 2 3)";
    "(/ 8 2)";
    "(+ 0.5 2)";
    "(list 1 2 3)";
    "(car '(a b c))";
    "(cdr '(a b c))";
    "(cons 1 '(2 3))";
    "(eq 'a 'a)";
    "(eq 1 1)";
    "(equal '(1 2) '(1 2))";
    "(integerp 42)";
    "(floatp 3.14)";
    "(stringp \"hello\")";
    "(symbolp 'foo)";
    "(keywordp :bar)";
    "(vectorp [1 2 3])";
    "(null nil)";
    "(atom 'foo)";
    "(progn 1 2 3)";
    "(let ((x 2) (y 3)) (+ x y))";
    "(let* ((x 2) (y (+ x 1))) y)";
    "((lambda (a b) (* a b)) 3 4)";
    "(apply '+ '(1 2 3))";
    "(apply 'list '(1 2 3 4))";
    "(let ((a 1)) (setq a 2) a)";
    "((lambda (x) (setq x (* x 2)) x) 5)";
  ] in
  let tests =
    List.map cases ~f:(fun expr -> expr, `Quick, fun () -> compare_case expr)
  in
  Alcotest.run "camelisp vs emacs" [ "golden", tests ]
