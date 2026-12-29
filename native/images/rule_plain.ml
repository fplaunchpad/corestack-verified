(* Both rules as a whole, said a second time: what is right for a line. The first word says which question it is, and each has its own file. *)
open Bigint
open Word_spec
open Plain

(* [a] is right for the line [l]. *)
let[@def] right (l : word list) (a : t option list) : bool =
  let k = number_at l 0Z in
  if k = 1Z then Window_plain.windows_right l a
  else if k = 2Z then Window_plain.images_right l a
  else if k = 3Z then Figure_plain.figure_right l a
  else if k = 4Z then Class_plain.class_right l a
  else if k = 5Z then Month_plain.month_right l a
  else if k = 6Z then Value_plain.difference_right l a
  else if k = 7Z then Value_plain.speed_right l a
  else if k = 8Z then Value_plain.valid_right l a
  else if k = 9Z then Gap_plain.gap_right l a
  else if k = 10Z then Figures_plain.figures_right l a
  else if k = 11Z then Months_plain.months_right l a
  else alone a 2Z
