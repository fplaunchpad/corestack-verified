(* The answer to a line: the section of the rule and the entry that it asks. Definition. README.md has the formats as tables. *)
open Bigint
open Word_spec

let[@def] reply (l : word list) : t option list =
  match l with
  | Word (Some section) :: Word (Some entry) :: _ ->
    if section = 2Z && entry = 299Z then Slopes_spec.slopes_reply l
    else if section = 3Z && entry = 317Z then Spells_spec.spells_reply l
    else if section = 4Z && entry = 320Z then Fish_spec.fish_reply l
    else Cell_spec.refuse 2Z
  | _ -> Cell_spec.refuse 2Z
