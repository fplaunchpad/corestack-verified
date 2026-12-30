(* The answer to a line: that of its question, a reason alone when the question is refused, or 2 alone when the line says none. Definition. *)
open Bigint
open Word_spec
open Asked_form

let[@def] refusal (q : question) : t = match q with Areas s -> Areas_spec.areas_refusal s | Villages v -> Villages_spec.villages_refusal v
let[@def] answer (q : question) : t option list = match q with Areas s -> Areas_spec.areas_answer s | Villages v -> Villages_spec.villages_answer v
let[@def] answered (q : question) : t option list = let why = refusal q in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: answer q
let[@def] reply (l : word list) : t option list = match Reading.question_in l with Question q -> answered q | Nothing -> Cell_spec.refuse 2Z
