(* The answer to a line: the section of the rule and the entry that it asks. Definition. README.md has the format as a table. *)
open Bigint
open Word_spec

let[@def] reply (l : word list) : t option list =
  match l with
  | Word (Some section) :: Word (Some entry) :: _ -> if section = 5Z && entry = 315Z then Engine_spec.engine_reply l else Cell_spec.refuse 2Z
  | _ -> Cell_spec.refuse 2Z
