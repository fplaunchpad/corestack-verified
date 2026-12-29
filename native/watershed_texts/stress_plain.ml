(* Section 17, entry 311, a second time: groundwater under stress. Places: 4 turn, 5 gaps, 6 crit, 7 unknown, 8 unrated, and the names from 9 on, for each watershed
   that of its aquifer and that of its stage of extraction. Behind them there are for each watershed its area and the change of each year. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Names_plain
open Grid_plain
open Marked_plain

let[@def] stress_size (l : word list) : t = watershed_size l 1Z 1Z
(* The place of the first area. *)
let[@def] first_area (l : word list) : t = names_end l 9Z (2Z * number_at l 2Z)
let[@def] stress_years (l : word list) (p : t) : row = { x = p + 2Z; x_step = 2Z; y = -1Z; y_step = 0Z; n = number_at l 3Z }
let[@def] stress_trend (l : word list) (p : t) : t = trend l (stress_years l p) (number_at l 4Z) (number_at l 6Z)
let[@def] stress_open (l : word list) (p : t) : t = trend_why l (stress_years l p) (number_at l 4Z) (number_at l 5Z)

(* {1 A watershed}  Its two names start at place [q], and its cells at place [p]. *)

let[@def] class_at (l : word list) (q : t) : t = code_at l 1Z (name_end l q)
let[@def] class_reason (l : word list) (q : t) : t = code_reason l 1Z (name_end l q)
(* The stage is another one than safe. One that was not assessed counts as such, or is blank with unrated = 1. *)
let[@def] is_not_safe (l : word list) (q : t) : condition = { open_ = or_else (class_reason l q) (if class_at l q = 4Z && number_at l 8Z = 1Z then 4Z else 0Z); met = class_at l q <> 0Z }
let[@def] is_sinking (l : word list) (p : t) : condition = { open_ = stress_open l p; met = stress_trend l p = -1Z }
let[@def] stress_reason (l : word list) (q : t) (p : t) : t = both_reason (number_at l 7Z) (is_not_safe l q) (is_sinking l p)
let[@def] is_stressed (l : word list) (q : t) (p : t) : bool = both_hold (is_not_safe l q) (is_sinking l p)
(* Nothing is said of the extraction in hard rock, which is 0. In alluvium it is the stage, from 1 on. *)
let[@def] is_hard (l : word list) (q : t) : bool = code_reason l 0Z q = 0Z && code_at l 0Z q = 0Z
let[@def] extraction_reason (l : word list) (q : t) : t = if is_hard l q then 0Z else or_else (code_reason l 0Z q) (or_else (class_reason l q) (no_answer_if (class_at l q = 4Z)))
let[@def] extraction_code (l : word list) (q : t) : t = if is_hard l q then 0Z else class_at l q + 1Z

let[@def] next_names (l : word list) (q : t) : t = name_end l (name_end l q)
let[@def] rec stress_parts (l : word list) (q : t) (p : t) (n : t) : part list =
  if n <= 0Z then [] else { lack_ = or_else (stress_reason l q p) (why l p); marked = is_stressed l q p; area = number_at l p } :: stress_parts l (next_names l q) (p + stress_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec stress_items (l : word list) (q : t) (p : t) (n : t) : item list =
  if n <= 0Z then []
  else
    Figure (stress_reason l q p, flag (is_stressed l q p), 1Z) :: Figure (extraction_reason l q, extraction_code l q, 1Z) :: Figure (class_reason l q, class_at l q, 1Z) :: Figure (stress_open l p, stress_trend l p, 1Z)
    :: stress_items l (next_names l q) (p + stress_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

(* {1 A question} *)

let[@def] stress_question (l : word list) : bool =
  9Z <= amount l && is_number l 2Z && is_number l 3Z && 0Z <= number_at l 2Z && 0Z <= number_at l 3Z && names_fit l 9Z (2Z * number_at l 2Z) && amount l = first_area l + number_at l 2Z * stress_size l
let[@def] stress_argument (l : word list) : bool =
  bad_argument l 4Z 1Z 2Z || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1_000_000_000Z || bad_argument l 7Z 0Z 1Z || bad_argument l 8Z 0Z 1Z
let[@def] stress_wrong_size (l : word list) : bool = yearly_size l || some_long_name l 9Z (2Z * number_at l 2Z)
let[@def] stress_range (l : word list) : bool =
  some_bad_name l 9Z (2Z * number_at l 2Z) || bad_areas l (first_area l) 2Z 1Z (stress_size l) || bad_amounts l (first_area l + 2Z) 2Z (number_at l 3Z) (stress_size l)
let[@def] all_stress_items (l : word list) : item list =
  let w = number_at l 2Z in marked_items (number_at l 5Z) (stress_parts l 9Z (first_area l) w) (stress_items l 9Z (first_area l) w)
let[@def] stress_says (l : word list) (a : t option list) : bool = shows a 1Z (all_stress_items l)
