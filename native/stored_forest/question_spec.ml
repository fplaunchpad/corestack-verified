(* The answer to a line: 2 alone when it is no question, the name of its refusal alone, or a 0 and three values for each pixel. Definition. *)
open Bigint
open Word_spec
open Asked_spec

let[@def] answer (q : question) : t option list = let why = Range_spec.refusal_of q in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: Forest_spec.figures q
let[@def] reply (l : word list) : t option list = match Sheet_spec.reading l with Some s -> answer (Sheet_spec.question_of s) | None -> Cell_spec.refuse 2Z
