(** compiler.ml - Dynamic OCaml compilation *)

open! Core

(** Compilation settings *)
let verbose = ref false
let keep_artifacts = ref false

(** Result from dynamically loaded module *)
let result : (string * Value.t) list option ref = ref None

(** Set the result (called by generated code) *)
let set_result r = result := Some r

(** Unique module name generator *)
let module_counter = ref 0

let fresh_module_name () =
  incr module_counter;
  sprintf "Camelisp_gen_%d" !module_counter

(** Run a shell command, return success *)
let run_command cmd =
  if !verbose then printf "Running: %s\n%!" cmd;
  Sys_unix.command cmd = 0

(** Compile OCaml code string and load it *)
let compile_and_load (code : string) : (string * Value.t) list =
  let name = fresh_module_name () in
  let ml_file = Filename_unix.temp_file name ".ml" in
  let base = Filename.chop_extension ml_file in
  let cmx_file = base ^ ".cmx" in
  let o_file = base ^ ".o" in
  let cmi_file = base ^ ".cmi" in
  let cmxs_file = base ^ ".cmxs" in

  result := None;

  let cleanup () =
    if not !keep_artifacts then begin
      List.iter [ml_file; cmx_file; o_file; cmi_file; cmxs_file]
        ~f:(fun f -> try Sys_unix.remove f with _ -> ())
    end else
      printf "Keeping artifacts: %s.*\n%!" base
  in

  Exn.protect ~f:(fun () ->
      (* Write source *)
      Out_channel.write_all ml_file ~data:code;

      (* Compile to native object *)
      let compile_cmd = sprintf
          "ocamlfind ocamlopt -package core,camelisp -linkpkg -I _build/default/lib/ -c %s"
          ml_file
      in
      if not (run_command compile_cmd) then
        failwith (sprintf "Compilation failed: %s" compile_cmd);

      (* Link to shared library *)
      let link_cmd = sprintf
          "ocamlfind ocamlopt -package core,camelisp -shared -I _build/default/lib/ -o %s %s"
          cmxs_file cmx_file
      in
      if not (run_command link_cmd) then
        failwith (sprintf "Linking failed: %s" link_cmd);

      (* Load dynamically *)
      begin
        try Dynlink.loadfile cmxs_file
        with Dynlink.Error err ->
          failwith (sprintf "Dynlink error: %s" (Dynlink.error_message err))
      end;

      (* Get result *)
      match !result with
      | None -> failwith "Module did not set result"
      | Some r -> r

    ) ~finally:cleanup

(** Compile Elisp expressions *)
let compile_elisp (exprs : Value.t list) : (string * Value.t) list =
  let asts = Analyze.analyze_toplevel exprs in
  let code = Codegen.generate_module asts in
  if !verbose then printf "Generated code:\n%s\n%!" code;
  let env = compile_and_load code in
  (* Register definitions in runtime *)
  List.iter env ~f:(fun (name, value) ->
      Runtime.register name value);
  env
