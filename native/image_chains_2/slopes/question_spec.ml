(* The answer to a line: the first word says which question it is. Definition. README.md has the formats as tables. *)
open Bigint
open Word_spec

let[@def] reply (l : word list) : t option list =
  match l with
  | Word (Some k) :: _ -> if k = 1Z then Slope_spec.steep_reply l else if k = 2Z then Slope_spec.label_reply l else Cell_spec.refuse 2Z
  | _ -> Cell_spec.refuse 2Z
