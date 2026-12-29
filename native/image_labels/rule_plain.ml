(* The rule as a whole, said a second time: what is right for a line. The first word says which question it is, and each has its own file. *)
open Bigint
open Word_spec
open Plain

(* [a] is right for the line [l]. *)
let[@def] right (l : word list) (a : t option list) : bool =
  let k = number_at l 0Z in
  if k = 1Z then Vote_plain.vote_right l a
  else if k = 2Z then Vote_plain.counted_right l a
  else if k = 3Z then Step_plain.steps_right l a
  else if k = 4Z then Centre_plain.nearest_right l a
  else if k = 5Z then Water_plain.water_right l a
  else if k = 6Z then Tree_plain.trees_right l a
  else if k = 7Z then Year_plain.label_right l a
  else if k = 8Z then Year_plain.water_images_right l a
  else if k = 9Z then Year_plain.trees_images_right l a
  else alone a 2Z
