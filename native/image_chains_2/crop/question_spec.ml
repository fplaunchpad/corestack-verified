(* The answer to a line: that of its question, or 2 alone when it says none. Definition. *)
open Bigint
open Word_spec
open Crop_form

let[@def] answer (q : crop) : t option list =
  if not (Crop_spec.is_even q) then Cell_spec.refuse 2Z else let why = Crop_spec.refusal q in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: Crop_spec.figures q
let[@def] reply (l : word list) : t option list = match crop_in l with Some q -> answer q | None -> Cell_spec.refuse 2Z
