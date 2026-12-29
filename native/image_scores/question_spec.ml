(* The answer to a line: that of its question, or 2 alone when it says none. Definition. *)
open Bigint
open Word_spec
open Asked_spec

let[@def] figures (n : question) : t option list = match n with Rain r -> Rain_spec.rain_figures r | Green g -> Green_spec.green_figures g | Cells q -> Cells_spec.cells_figures q
let[@def] answer (n : question) : t option list = let why = Range_spec.refusal_of n in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: figures n
let[@def] reply (l : word list) : t option list = match reading l with Some n -> answer n | None -> Cell_spec.refuse 2Z
