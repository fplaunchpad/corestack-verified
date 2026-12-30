(* The answer to a line: that of its question, a reason alone when the question is refused, or 2 alone when the line says none. Definition. *)
open Bigint
open Word_spec
open Asked_form

let[@def] refusal (q : question) : t = match q with Towns s -> Towns_spec.towns_refusal s | Round b -> Round_spec.basin_refusal b | Named n -> Named_spec.named_refusal n
let[@def] answer (q : question) : t option list = match q with Towns s -> Towns_spec.towns_answer s | Round b -> Round_spec.basin_answer b | Named n -> Named_spec.named_answer n
let[@def] answered (q : question) : t option list = let why = refusal q in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: answer q
let[@def] reply (l : word list) : t option list = match Reading.question_in l with Question q -> answered q | Nothing -> Cell_spec.refuse 2Z
