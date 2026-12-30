(* Section 4 a second time: good for fish. Places: 1 the entry, 2 W, 3 Y, 4 gaps, 5 unknown, 6 crit, 7 c, 8 d, 9 dry, and from 10 on for each watershed its area and
   then year by year the surface in rabi, that in zaid and that of the whole year. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain
open Marked_plain

let[@def] fish_size (l : word list) : t = watershed_size l 1Z 3Z

(* {1 The water of a watershed}  Its area stands at place [p]. A season is 1 for rabi and 2 for zaid. *)

let[@def] season_in_whole (l : word list) (p : t) (season : t) : row = { x = p + 2Z * season; x_step = 6Z; y = p + 6Z; y_step = 6Z; n = number_at l 3Z }
let[@def] whole_water (l : word list) (p : t) : row = { x = p + 6Z; x_step = 6Z; y = -1Z; y_step = 0Z; n = number_at l 3Z }
(* The mean over the years: a year of no water adds nothing to the sum, and is one of the years only when that is asked for. *)
let[@def] water_years (l : word list) (p : t) (season : t) : t = let r = season_in_whole l p season in if number_at l 9Z = 1Z then used_from l r 1Z else quotient_count l r 1Z
let[@def] water_top (l : word list) (p : t) (season : t) : t = let r = season_in_whole l p season in quotient_total l r (shared l r 1Z) 1Z
let[@def] water_under (l : word list) (p : t) (season : t) : t = water_years l p season * shared l (season_in_whole l p season) 1Z
let[@def] water_reason (l : word list) (p : t) (season : t) : t = or_else (row_why l (season_in_whole l p season) (number_at l 4Z)) (no_answer_if (water_years l p season = 0Z))
let[@def] water_trend (l : word list) (p : t) : t = trend l (whole_water l p) 1Z (number_at l 6Z)
let[@def] trend_reason (l : word list) (p : t) : t = trend_why l (whole_water l p) 1Z (number_at l 4Z)

(* {1 The three tests}  The score is what is left of 100 when each test that is not met takes its points away. *)

let[@def] is_much (l : word list) (p : t) (season : t) : condition = { open_ = water_reason l p season; met = number_at l 7Z * water_under l p season < water_top l p season * number_at l 8Z }
let[@def] is_steady (l : word list) (p : t) : condition = { open_ = trend_reason l p; met = water_trend l p <> -1Z }
let[@def] fish_reason (l : word list) (p : t) : t =
  if number_at l 5Z = 1Z then 0Z else or_else (is_much l p 1Z).open_ (or_else (is_much l p 2Z).open_ (is_steady l p).open_)
let[@def] fish_score (l : word list) (p : t) : t =
  100Z - (if is_true (is_much l p 1Z) then 0Z else 34Z) - (if is_true (is_much l p 2Z) then 0Z else 33Z) - (if is_true (is_steady l p) then 0Z else 33Z)
let[@def] is_good (l : word list) (p : t) : bool = is_true (is_much l p 1Z) && is_true (is_much l p 2Z) && is_true (is_steady l p)

(* {1 All watersheds}  The [n] from place [p] on. *)

let[@def] rec good_parts (l : word list) (p : t) (n : t) : part list =
  if n <= 0Z then [] else { lack_ = or_else (fish_reason l p) (why l p); marked = is_good l p; area = number_at l p } :: good_parts l (p + fish_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec score_items (l : word list) (p : t) (n : t) (rest : item list) : item list =
  if n <= 0Z then rest else Figure (fish_reason l p, fish_score l p, 1Z) :: Figure (fish_reason l p, flag (is_good l p), 1Z) :: score_items l (p + fish_size l) (n - 1Z) rest
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec water_items (l : word list) (p : t) (n : t) : item list =
  if n <= 0Z then []
  else
    Figure (water_reason l p 1Z, 1_000_000Z * water_top l p 1Z, water_under l p 1Z) :: Figure (water_reason l p 2Z, 1_000_000Z * water_top l p 2Z, water_under l p 2Z)
    :: Figure (trend_reason l p, water_trend l p, 1Z) :: water_items l (p + fish_size l) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] fish_items (l : word list) : item list =
  let w = number_at l 2Z in let m = good_parts l 10Z w in let r = parts_reason (number_at l 4Z) m in
  Figure (or_else r (no_answer_if (used_area m <= 0Z)), 1_000_000Z * marked_area m, used_area m) :: Figure (r, marked_area m, 1Z) :: score_items l 10Z w (Number (used_parts m) :: water_items l 10Z w)

let[@def] fish_argument (l : word list) : bool =
  bad_argument l 4Z 0Z 1Z || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1_000_000_000Z || bad_argument l 7Z 0Z (number_at l 8Z) || bad_argument l 8Z 1Z 1_000Z || bad_argument l 9Z 0Z 1Z
let[@def] fish_range (l : word list) : bool =
  let size = fish_size l in let y = number_at l 3Z in bad_areas l 10Z 2Z 1Z size || bad_areas l 12Z 6Z y size || bad_areas l 14Z 6Z y size || bad_areas l 16Z 6Z y size
let[@def] fish_says (l : word list) (a : t option list) : bool = shows a 1Z (fish_items l)
