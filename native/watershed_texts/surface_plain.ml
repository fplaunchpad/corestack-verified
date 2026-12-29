(* Section 17, entry 306, a second time: water surface. Places: 4 w, 5 filled, 6 gaps, 7 weeks, 8 edge, 9 on, 10 crit, and from 11 on for each
   watershed its area and then for each year four surfaces and the weeks of moderate and of severe drought. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain

let[@def] surface_size (l : word list) : t = watershed_size l 1Z 6Z
(* The first watershed's surface in year [y] and season [s], which is 1 kharif, 2 rabi, 3 zaid and 4 the whole year. *)
let[@def] surface_at (y : t) (s : t) : t = 11Z + 12Z * (y - 1Z) + 2Z * s
(* The area of the watershed that is asked for. *)
let[@def] own_area (l : word list) : t = 11Z + (number_at l 4Z - 1Z) * surface_size l

(* {1 The latest year}  Of the [n] cells from place [p] on, one for each watershed, some is filled, and all have no layer. *)

let[@def] has_surface (l : word list) (p : t) : bool = why l p = 0Z && (number_at l 5Z = 1Z || number_at l p <> 0Z)
let[@def] rec some_filled_at (l : word list) (p : t) (n : t) : bool = 1Z <= n && (has_surface l p || some_filled_at l (p + surface_size l) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec no_layer_at (l : word list) (p : t) (n : t) : bool = n <= 0Z || (why l p = 1Z && no_layer_at l (p + surface_size l) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
(* The last of the years from [y] on whose whole surface some watershed has, 0 when there is none. *)
let[@def] rec latest_from (l : word list) (y : t) : t =
  if number_at l 3Z < y then 0Z else let later = latest_from l (y + 1Z) in if later <> 0Z then later else if some_filled_at l (surface_at y 4Z) (number_at l 2Z) then y else 0Z
[@@decreases if number_at l 3Z < y then 0Z else number_at l 3Z - y + 1Z]
let[@def] rec never_a_layer (l : word list) (y : t) : bool = number_at l 3Z < y || (no_layer_at l (surface_at y 4Z) (number_at l 2Z) && never_a_layer l (y + 1Z))
[@@decreases if number_at l 3Z < y then 0Z else number_at l 3Z - y + 1Z]
let[@def] own_surface (l : word list) (y : t) : t = surface_at y 4Z + (number_at l 4Z - 1Z) * surface_size l
let[@def] surface_reason (l : word list) (y : t) : t = if y = 0Z then (if never_a_layer l 1Z then 1Z else 5Z) else why l (own_surface l y)
let[@def] surface_value (l : word list) (y : t) : t = if y = 0Z then 0Z else number_at l (own_surface l y)

(* {1 Shares}  What a row of surfaces adds up to in what a row of areas or whole surfaces does. *)

let[@def] share_item (l : word list) (r : row) : item =
  let whole = weights l r 1Z in Figure (or_else (row_why l r (number_at l 6Z)) (no_answer_if (whole <= 0Z)), 1_000_000Z * worths l r 1Z, whole)
(* The years of the watershed that is asked for, each beside its area, and the watersheds of a year, each beside its whole surface. *)
let[@def] own_season (l : word list) (s : t) : row = { x = own_area l + 2Z * s; x_step = 12Z; y = own_area l; y_step = 0Z; n = number_at l 3Z }
let[@def] all_in_year (l : word list) (y : t) (s : t) : row = { x = surface_at y s; x_step = surface_size l; y = surface_at y 4Z; y_step = surface_size l; n = number_at l 2Z }
let[@def] rec year_items (l : word list) (y : t) : item list =
  if number_at l 3Z < y then [] else share_item l (all_in_year l y 1Z) :: share_item l (all_in_year l y 2Z) :: share_item l (all_in_year l y 3Z) :: year_items l (y + 1Z)
[@@decreases if number_at l 3Z < y then 0Z else number_at l 3Z - y + 1Z]

(* {1 The fall from kharif to rabi}  A year of the watershed that is asked for, from the place of its kharif on, is a season of 308: the surface in kharif stands for the
   rain there and that in rabi for the runoff, and there is no change. So the sums over a group of years are those of 308. *)

let[@def] is_drought_year (l : word list) (p : t) : bool = satisfies (if number_at l 8Z = 0Z then 5Z else 3Z) (number_at l (p + 8Z) + number_at l (p + 10Z)) (number_at l 7Z)
let[@def] water_year (l : word list) (p : t) : Seasons_plain.season =
  let no_weeks = or_else (why l (p + 8Z)) (why l (p + 10Z)) in
  { Seasons_plain.group = (if no_weeks <> 0Z then 2Z else if is_drought_year l p then 0Z else 1Z); no_weeks; no_rain = why l p; rain = number_at l p; no_runoff = why l (p + 2Z); runoff = number_at l (p + 2Z); no_change = 0Z; change = 0Z }
let[@def] rec water_years (l : word list) (p : t) (n : t) : Seasons_plain.season list = if n <= 0Z then [] else water_year l p :: water_years l (p + 12Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] own_years (l : word list) : Seasons_plain.season list = water_years l (own_area l + 2Z) (number_at l 3Z)

(* What a group of years has in kharif, what of it is not there in rabi, and how many years have both. *)
type loss = { reason : t; before : t; gone : t; years : t }
let[@def] loss_of (gaps : t) (g : t) (y : Seasons_plain.season list) : loss =
  let before = Seasons_plain.rain_total 3Z g y in { reason = Seasons_plain.reason_for gaps 3Z g y; before; gone = before - Seasons_plain.runoff_total g y; years = Seasons_plain.counting 3Z g y }
let[@def] share_reason (x : loss) : t = or_else x.reason (no_answer_if (x.before <= 0Z))
let[@def] loss_items (x : loss) (rest : item list) : item list = Figure (share_reason x, 1_000_000Z * x.gone, x.before) :: Number x.years :: Figure (x.reason, x.gone, x.years) :: rest

let[@def] kharif_row (l : word list) : row = { x = own_area l + 2Z; x_step = 12Z; y = -1Z; y_step = 0Z; n = number_at l 3Z }
let[@def] kharif_trend (l : word list) : t = trend l (kharif_row l) 1Z (number_at l 10Z)
let[@def] kharif_reason (l : word list) : t = trend_why l (kharif_row l) 1Z (number_at l 6Z)
(* The losses are compared as areas for on = 1, and for on = 2 when the trend is upwards. *)
let[@def] is_by_area (l : word list) : bool = number_at l 9Z = 1Z || (number_at l 9Z = 2Z && kharif_trend l = 1Z)
let[@def] harder_item (l : word list) (d : loss) (o : loss) : item =
  let r = if number_at l 9Z = 2Z then kharif_reason l else 0Z in
  if is_by_area l then Figure (or_else r (or_else d.reason o.reason), Seasons_plain.direction (d.gone * o.years - o.gone * d.years), 1Z)
  else Figure (or_else r (or_else (share_reason d) (share_reason o)), Seasons_plain.direction (d.gone * o.before - o.gone * d.before), 1Z)
let[@def] fall_items (l : word list) (rest : item list) : item list =
  let y = own_years l in let d = loss_of (number_at l 6Z) 0Z y in let o = loss_of (number_at l 6Z) 1Z y in
  loss_items d (loss_items o (harder_item l d o :: Figure (kharif_reason l, kharif_trend l, 1Z) :: Number (Seasons_plain.in_group 0Z y) :: Number (Seasons_plain.in_group 1Z y) :: Number (Seasons_plain.in_group 2Z y) :: rest))

let[@def] surface_items (l : word list) : item list =
  let y = latest_from l 1Z in let r = surface_reason l y in let v = surface_value l y in let area = number_at l (own_area l) in
  Number y :: Figure (r, v, 1Z) :: Figure (or_else (or_else r (why l (own_area l))) (no_answer_if (area <= 0Z)), 1_000_000Z * v, area) :: share_item l (own_season l 2Z) :: share_item l (own_season l 3Z) :: fall_items l (year_items l 1Z)
let[@def] surface_argument (l : word list) : bool = bad_argument l 4Z 1Z (number_at l 2Z) || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1Z || bad_argument l 7Z 0Z 100Z || bad_argument l 8Z 0Z 1Z || bad_argument l 9Z 0Z 2Z || bad_argument l 10Z 0Z 1_000_000_000Z
let[@def] surface_range (l : word list) : bool =
  some_bad l 11Z (amount l) 0Z 100_000_000_000_000Z || bad_in_watersheds l 21Z 12Z (number_at l 3Z) (surface_size l) (number_at l 2Z) 0Z 100Z || bad_in_watersheds l 23Z 12Z (number_at l 3Z) (surface_size l) (number_at l 2Z) 0Z 100Z
let[@def] surface_says (l : word list) (a : t option list) : bool = shows a 1Z (surface_items l)
