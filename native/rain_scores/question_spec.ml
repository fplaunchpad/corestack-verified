(* The answer to a line: that of its question, or 2 alone when it says none. Definition. *)
open Bigint
open Word_spec
open Asking_spec

let[@def] figures (n : ask) : t option list = match n with Score r -> Gamma_spec.score_figures r | Area q -> Area_spec.area_figures q
let[@def] answer (n : ask) : t option list = let why = Limits_spec.refusal_of n in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: figures n
let[@def] reply (l : word list) : t option list = match asked_in l with Some n -> answer n | None -> Cell_spec.refuse 2Z
