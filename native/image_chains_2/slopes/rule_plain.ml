(* The section as a whole, said a second time: what is right for a line. The first word says which question it is. *)
open Bigint
open Word_spec
open Plain

(* [a] is right for the line [l]. *)
let[@def] right (l : word list) (a : t option list) : bool =
  let k = number_at l 0Z in if k = 1Z then Plain_slope.steep_right l a else if k = 2Z then Plain_slope.label_right l a else alone a 2Z
