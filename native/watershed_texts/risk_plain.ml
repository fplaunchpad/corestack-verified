(* Section 17, entry 316, a second time: irrigation at risk. Places: 4 gaps, 5 crit, 6 unknown, 7 c and 8 d, and from 9 on for each watershed its area and then
   year by year the surface in rabi and the whole one. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain
open Marked_plain

let[@def] risk_size (l : word list) : t = watershed_size l 1Z 2Z
let[@def] rabi_in_whole (l : word list) (p : t) : row = { x = p + 2Z; x_step = 4Z; y = p + 4Z; y_step = 4Z; n = number_at l 3Z }
let[@def] whole_surface (l : word list) (p : t) : row = { x = p + 4Z; x_step = 4Z; y = -1Z; y_step = 0Z; n = number_at l 3Z }
(* The mean of rabi / whole over the years is the first of these over the second. *)
let[@def] ratio_top (l : word list) (p : t) : t = let r = rabi_in_whole l p in quotient_total l r (shared l r 1Z) 1Z
let[@def] ratio_under (l : word list) (p : t) : t = let r = rabi_in_whole l p in quotient_count l r 1Z * shared l r 1Z
let[@def] ratio_reason (l : word list) (p : t) : t = let r = rabi_in_whole l p in or_else (row_why l r (number_at l 4Z)) (no_answer_if (quotient_count l r 1Z = 0Z))
let[@def] surface_trend (l : word list) (p : t) : t = trend l (whole_surface l p) 1Z (number_at l 5Z)
let[@def] shrink_reason (l : word list) (p : t) : t = trend_why l (whole_surface l p) 1Z (number_at l 4Z)

(* Little is left in rabi, and the surface becomes smaller. *)
let[@def] little_left (l : word list) (p : t) : condition = { open_ = ratio_reason l p; met = ratio_top l p * number_at l 8Z < number_at l 7Z * ratio_under l p }
let[@def] is_shrinking (l : word list) (p : t) : condition = { open_ = shrink_reason l p; met = surface_trend l p = -1Z }
let[@def] risk_reason (l : word list) (p : t) : t = both_reason (number_at l 6Z) (little_left l p) (is_shrinking l p)
let[@def] is_at_risk (l : word list) (p : t) : bool = both_hold (little_left l p) (is_shrinking l p)

let[@def] rec risk_parts (l : word list) (p : t) (n : t) : part list =
  if n <= 0Z then [] else { lack_ = or_else (risk_reason l p) (why l p); marked = is_at_risk l p; area = number_at l p } :: risk_parts l (p + risk_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec risk_items (l : word list) (p : t) (n : t) : item list =
  if n <= 0Z then []
  else Figure (risk_reason l p, flag (is_at_risk l p), 1Z) :: Figure (ratio_reason l p, 1_000_000Z * ratio_top l p, ratio_under l p) :: Figure (shrink_reason l p, surface_trend l p, 1Z) :: risk_items l (p + risk_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] risk_argument (l : word list) : bool =
  bad_argument l 4Z 0Z 1Z || bad_argument l 5Z 0Z 1_000_000_000Z || bad_argument l 6Z 0Z 1Z || bad_argument l 7Z 0Z (number_at l 8Z) || bad_argument l 8Z 1Z 1_000Z
let[@def] risk_range (l : word list) : bool = bad_areas l 9Z 2Z 1Z (risk_size l) || bad_areas l 11Z 4Z (number_at l 3Z) (risk_size l) || bad_areas l 13Z 4Z (number_at l 3Z) (risk_size l)
let[@def] all_risk_items (l : word list) : item list = marked_items (number_at l 4Z) (risk_parts l 9Z (number_at l 2Z)) (risk_items l 9Z (number_at l 2Z))
let[@def] risk_says (l : word list) (a : t option list) : bool = shows a 1Z (all_risk_items l)
