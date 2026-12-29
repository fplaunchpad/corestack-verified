(* The answer to a line: that of its question, or 2 alone when it says none. Definition. *)
open Bigint
open Word_spec
open Asked_spec

let[@def] answer (q : question) : t option list = let why = Range_spec.refusal_of q in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: Index_spec.figures q
let[@def] reply (l : word list) : t option list = match reading l with Some q -> answer q | None -> Cell_spec.refuse 2Z
