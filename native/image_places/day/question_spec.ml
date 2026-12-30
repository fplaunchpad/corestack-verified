(* The answer to a line: that of its question, or 2 alone when it says none. Definition. *)
open Bigint
open Word_spec
open Day_asked

let[@def] answer (c : day) : t option list = let why = Day_spec.refusal c in if why <> 0Z then Cell_spec.refuse why else Day_spec.told_with c (Day_spec.zone_touched (outline_of c.area) c.zones)
let[@def] reply (l : word list) : t option list = match day_in l with Some c -> answer c | None -> Cell_spec.refuse 2Z
