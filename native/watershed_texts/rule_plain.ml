(* The rule as a whole, said a second time: what is right for a line. Each section has its own file with the same four questions: is it a question, is an
   argument wrong, is a length wrong, is a cell wrong; and with what the figures have to be. *)
open Bigint
open Word_spec
open Plain
open Pattern_plain

let[@def] right_in (kind : t) (l : word list) (a : t option list) : bool =
  if kind = 3Z then settled (Group_plain.group_question l) (Group_plain.group_argument l) (Group_plain.group_size l) (Group_plain.group_range l) (Group_plain.group_says l a) a
  else if kind = 4Z then settled (Circle_plain.circle_question l) false false (Circle_plain.circle_range l) (Circle_plain.circle_says l a) a
  else if kind = 5Z then settled (Side_plain.side_question l) (Side_plain.side_argument l) false (Side_plain.side_range l) (Side_plain.side_says l a) a
  else if kind = 6Z then settled (Largest_plain.largest_question l) (Largest_plain.largest_argument l) (Largest_plain.largest_size l) (Largest_plain.largest_range l) (Largest_plain.largest_says l a) a
  else if kind = 7Z then settled (Mix_plain.mix_question l) (Mix_plain.mix_argument l) (Mix_plain.mix_size l) (Mix_plain.mix_range l) (Mix_plain.mix_says l a) a
  else if kind = 8Z then settled (Parts_plain.parts_question l) (Parts_plain.parts_argument l) (Parts_plain.parts_size l) (Parts_plain.parts_range l) (Parts_plain.parts_says l a) a
  else if kind = 9Z then
    settled (Drought_plain.drought_question l) (Drought_plain.drought_argument l) (Drought_plain.drought_size l) (Drought_plain.drought_range l 8Z (amount l)) (Drought_plain.drought_says l a) a
  else if kind = 10Z then settled (Water_plain.water_question l) (Water_plain.water_argument l) false (Water_plain.water_range l) (Water_plain.water_says l a) a
  else if kind = 11Z then settled (Latest_plain.latest_question l) (Latest_plain.latest_argument l) (Latest_plain.latest_size l) (Latest_plain.latest_range l) (Latest_plain.latest_says l a) a
  else if kind = 12Z then settled (pattern_question l) (pattern_argument l) (pattern_size l) (pattern_range l) (pattern_says l a) a
  else if kind = 15Z then settled (Rows_plain.rows_question l) (Rows_plain.rows_argument l) (Rows_plain.rows_size l) (Rows_plain.rows_range l) (Rows_plain.rows_says l a) a
  else if kind = 16Z then settled (Names_plain.names_question l) (Names_plain.names_argument l) (Names_plain.names_size l) (Names_plain.names_range l) (Names_plain.names_says l a) a
  else if kind = 17Z then Entry_plain.right_entry (number_at l 1Z) l a
  else alone a 2Z
(* [a] is right for the line [l]. The number of the section comes first in a line, 12 also for one that starts with 120. *)
let[@def] right (l : word list) (a : t option list) : bool = let q = in_full l in if is_number q 0Z then right_in (number_at q 0Z) q a else alone a 2Z
