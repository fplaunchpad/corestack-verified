(* The rule as a whole, said a second time: what is right for a line. Each section has its own file with the same five: is it a question, is an argument, a size or
   a range wrong, and what the numbers of the answer have to be. *)
open Bigint
open Plain
open Ask_plain

let[@def] right_in (section : t) (entry : t) (l : t option list) (a : t list) : bool =
  if section = 5Z && entry = 324Z then settled (Works_plain.works_question l) (Works_plain.works_argument l) (Works_plain.works_size l) (Works_plain.works_range l) (Works_plain.works_says l a) a
  else if section = 6Z && entry = 322Z then settled (Reach_plain.reach_question l) (Reach_plain.reach_argument l) (Reach_plain.reach_size l) (Reach_plain.reach_range l) (Reach_plain.reach_says l a) a
  else if section = 7Z && entry = 326Z then settled (Homes_plain.homes_question l) (Homes_plain.homes_argument l) (Homes_plain.homes_size l) (Homes_plain.homes_range l) (Homes_plain.homes_says l a) a
  else if section = 8Z && entry = 319Z then settled (Marked_plain.marked_question l) (Marked_plain.marked_argument l) (Marked_plain.marked_size l) (Marked_plain.marked_range l) (Marked_plain.marked_says l a) a
  else alone a 2Z
let[@def] right (l : t option list) (a : t list) : bool = if odd_at l 0Z || odd_at l 1Z then alone a 2Z else right_in (number_at l 0Z) (number_at l 1Z) l a
