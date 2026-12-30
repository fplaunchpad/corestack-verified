(* Section 7 a second time. A line is [7 326 gaps 0 0 0], from place 6 on 1, how many records, and the names of the records, and behind them 1, how many, and the
   cells of the households. Which records are one group, and the order of the groups, is said by [group_of] and [first_of_group] of native/village_texts. *)
open Bigint
open Plain
open Plain_answers
open Ask_plain

let[@def] cells_at (l : t option list) : t = behind_table l 6Z 0Z 2Z + 2Z

(* {1 Groups}  [q] is the place of a record and [i] that of its cell, and [m] is how many records there are from it on. *)

(* What the records of group [n] add up to: [what] is 1 for the records, 2 for those with known households, and 3 for the households. *)
let[@def] brings_in (l : t option list) (n : t) (what : t) (q : t) (i : t) : t = if group_of l q <> n then 0Z else if what = 3Z then worth l i else yes (what = 1Z || number_at l (i + 1Z) = 0Z)
let[@def] rec brought_in (l : t option list) (n : t) (what : t) (q : t) (i : t) (m : t) : t = if m <= 0Z then 0Z else brought_in l n what (behind_line l q 0Z 2Z) (i + 2Z) (m - 1Z) + brings_in l n what q i
[@@decreases if m < 0Z then 0Z else m]
(* Why the first household of the group that is not known is not. *)
let[@def] rec first_unknown (l : t option list) (n : t) (q : t) (i : t) (m : t) : t =
  if m <= 0Z then 0Z else if group_of l q = n && number_at l (i + 1Z) <> 0Z then number_at l (i + 1Z) else first_unknown l n (behind_line l q 0Z 2Z) (i + 2Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] home_says (l : t option list) (n : t) (a : t list) (o : t) : bool =
  let m = number_at l 7Z in let all (what : t) = brought_in l n what 8Z (cells_at l) m in
  out a o = first_of_group l n 8Z m 1Z && out a (o + 1Z) = all 1Z && is_figure a (o + 2Z) (why_gaps (number_at l 2Z) (all 1Z) (all 2Z) (first_unknown l n 8Z (cells_at l) m)) (all 3Z) && out a (o + 4Z) = all 2Z
let[@def] rec homes_say (l : t option list) (n : t) (last : t) (a : t list) (o : t) : bool = if last < n then size a = o else home_says l n a o && homes_say l (n + 1Z) last a (o + 5Z)
[@@decreases if n <= last then last - n + 1Z else 0Z]
let[@def] homes_says (l : t option list) (a : t list) : bool = homes_say l 1Z (all_groups l 8Z (number_at l 7Z)) a 1Z

(* {1 The question} *)

let[@def] homes_question (l : t option list) : bool =
  let h = behind_table l 6Z 0Z 2Z in let zero (i : t) = not (odd_at l i) && number_at l i = 0Z in
  zero 3Z && zero 4Z && zero 5Z && number_at l 6Z = 1Z && behind_table l h 2Z 0Z = amount l && number_at l h = 1Z && number_at l (h + 1Z) = number_at l 7Z && not (some_no_text l 8Z 0Z 2Z (number_at l 7Z))
let[@def] homes_argument (l : t option list) : bool = odd_at l 2Z || outside 0Z (number_at l 2Z) 1Z
let[@def] homes_size (l : t option list) : bool = 1_000_001Z <= number_at l 7Z || some_long l 8Z 0Z 2Z (number_at l 7Z) 1_000Z
let[@def] homes_range (l : t option list) : bool = some_odd_line l (cells_at l) 2Z 0Z (number_at l 7Z) || some_wrong_cell l (cells_at l) (cells_at l + 2Z * number_at l 7Z) 0Z 10_000_000Z
