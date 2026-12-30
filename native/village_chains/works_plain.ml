(* Section 5 a second time. A line is [5 324 gaps absent low high top low high top F], and from place 11 on 1, how many villages, and the villages. A village has
   4 + 2 F numbers and a name. Eleven numbers of the answer are for one village. *)
open Bigint
open Plain
open Plain_texts
open Plain_answers
open Ask_plain

let[@def] wide_line (l : t option list) : t = 4Z + 2Z * number_at l 10Z

(* {1 A village}  It stands from place [p] on. *)

(* 3 below [low], 2 from there to [high], and 1 above. With [top] = 1 [high] belongs to 2. *)
let[@def] level (low : t) (high : t) (top : t) (v : t) : t = if low <= v && (v < high || (v = high && top = 1Z)) then 2Z else if v < low then 3Z else 1Z
let[@def] points (class_ : t) : t = if class_ = 1Z then 100Z else if class_ = 2Z then 66Z else 33Z
let[@def] name_of (l : t option list) (p : t) : t = named_class l (p + wide_line l)
let[@def] why_water (l : t option list) (p : t) : t = if name_of l p = 0Z then number_at l (p + 1Z) else if name_of l p = -1Z then 6Z else 0Z
let[@def] water_class (l : t option list) (p : t) : t = if name_of l p = 0Z then level (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l p) else name_of l p
let[@def] works_known (l : t option list) (p : t) : t = known_cells l (p + 4Z) (p + wide_line l) (number_at l 3Z)
let[@def] works_sum (l : t option list) (p : t) : t = worth_cells l (p + 4Z) (p + wide_line l)
let[@def] why_works (l : t option list) (p : t) : t = why_gaps (number_at l 2Z) (number_at l 10Z) (works_known l p) (first_lack l (p + 4Z) (p + wide_line l) (number_at l 3Z))
let[@def] level_of_works (l : t option list) (p : t) : t = level (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) (works_sum l p)
let[@def] village_says (l : t option list) (p : t) (a : t list) (o : t) : bool =
  is_quotient a o (or_else (number_at l (p + 3Z)) (why_works l p)) (number_at l (p + 2Z) + 10_000Z * points (level_of_works l p)) 2Z
  && class_says (why_water l p) (water_class l p) a (o + 2Z) && class_says (why_works l p) (level_of_works l p) a (o + 5Z)
  && is_figure a (o + 8Z) (why_works l p) (works_sum l p) && out a (o + 10Z) = works_known l p
let[@def] rec all_villages_say (l : t option list) (p : t) (m : t) (a : t list) (o : t) : bool =
  if m <= 0Z then size a = o else village_says l p a o && all_villages_say l (behind_line l p (wide_line l) 1Z) (m - 1Z) a (o + 11Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] works_says (l : t option list) (a : t list) : bool = all_villages_say l 13Z (number_at l 12Z) a 1Z

(* {1 The question} *)

let[@def] works_question (l : t option list) : bool =
  not (odd_at l 10Z) && 0Z <= number_at l 10Z && number_at l 11Z = 1Z && behind_table l 11Z (wide_line l) 1Z = amount l && not (some_no_text l 13Z (wide_line l) 1Z (number_at l 12Z))
let[@def] bad_limits (l : t option list) (i : t) : bool = number_at l i < 0Z || 1_000_000_000Z < number_at l (i + 1Z) || number_at l (i + 1Z) < number_at l i || outside 0Z (number_at l (i + 2Z)) 1Z
let[@def] works_argument (l : t option list) : bool = some_odd l 2Z 10Z || outside 0Z (number_at l 2Z) 1Z || outside 0Z (number_at l 3Z) 1Z || bad_limits l 4Z || bad_limits l 7Z
let[@def] works_size (l : t option list) : bool =
  let m = number_at l 12Z in m <= 0Z || 100_001Z <= m || number_at l 10Z <= 0Z || 1_001Z <= number_at l 10Z || some_long l 13Z (wide_line l) 1Z m 1_000Z
let[@def] rec some_wrong_village (l : t option list) (p : t) (m : t) : bool =
  0Z < m && (some_wrong_cell l p (p + wide_line l) 0Z 1_000_000Z || some_wrong_village l (behind_line l p (wide_line l) 1Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] works_range (l : t option list) : bool = some_odd_line l 13Z (wide_line l) 1Z (number_at l 12Z) || some_wrong_village l 13Z (number_at l 12Z)
