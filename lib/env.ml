(** env.ml - Environments for analysis and translation *)

open! Core

(** Type environment for analysis *)
module Type = struct
  type t = (string * Types.t) list

  let empty : t = []

  let lookup (env : t) name =
    List.Assoc.find env name ~equal:String.equal

  let extend (env : t) name typ : t =
    (name, typ) :: env

  let extend_many (env : t) bindings : t =
    bindings @ env
end

(** Representation for translated values *)
type repr =
  | R_Value   (** Boxed as Value.t *)
  | R_Int     (** Native int *)
  | R_Float   (** Native float *)
  | R_Bool    (** Native bool *)
[@@deriving equal, sexp_of]

(** Variable info for translation *)
type var_info = {
  ocaml_name : string;
  repr : repr;
  is_mutated : bool;
  needs_boxing : bool;  (** True if type changes require Value.t *)
}

(** Translation environment *)
module Trans = struct
  type t = var_info String.Map.t

  let empty : t = String.Map.empty

  let lookup (env : t) name = Map.find env name

  let add (env : t) ~elisp_name ~ocaml_name ~repr ~is_mutated ~needs_boxing : t =
    Map.set env ~key:elisp_name ~data:{ ocaml_name; repr; is_mutated; needs_boxing }

  (** Generate a unique OCaml variable name *)
  let counter = ref 0

  let fresh_name prefix =
    incr counter;
    let safe_prefix = String.concat_map prefix ~f:(fun c ->
        if Char.is_alphanum c || Char.equal c '_' then String.make 1 c
        else "_")
    in
    let safe_prefix =
      if String.is_empty safe_prefix || not (Char.is_alpha safe_prefix.[0])
      then "v_" ^ safe_prefix
      else safe_prefix
    in
    sprintf "%s_%d" safe_prefix !counter
end

(** Choose representation based on inferred type *)
let repr_of_type = function
  | Types.Int -> R_Int
  | Types.Float -> R_Float
  | Types.Bool | Types.Nil -> R_Bool
  | _ -> R_Value
