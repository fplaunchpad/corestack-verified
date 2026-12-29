(* Section 17, entry 306, a second time: water surface. Places: 4 w, 5 filled, 6 gaps, and from 7 on for each watershed its area and four surfaces for each year. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain

let[@def] surface_size (l : word list) : t = watershed_size l 1Z 4Z
(* The first watershed's surface in year [y] and season [s], which is 1 kharif, 2 rabi, 3 zaid and 4 the whole year. *)
let[@def] surface_at (y : t) (s : t) : t = 7Z + 8Z * (y - 1Z) + 2Z * s
(* The area of the watershed that is asked for. *)
let[@def] own_area (l : word list) : t = 7Z + (number_at l 4Z - 1Z) * surface_size l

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
let[@def] own_season (l : word list) (s : t) : row = { x = own_area l + 2Z * s; x_step = 8Z; y = own_area l; y_step = 0Z; n = number_at l 3Z }
let[@def] all_in_year (l : word list) (y : t) (s : t) : row = { x = surface_at y s; x_step = surface_size l; y = surface_at y 4Z; y_step = surface_size l; n = number_at l 2Z }
let[@def] rec year_items (l : word list) (y : t) : item list =
  if number_at l 3Z < y then [] else share_item l (all_in_year l y 1Z) :: share_item l (all_in_year l y 2Z) :: share_item l (all_in_year l y 3Z) :: year_items l (y + 1Z)
[@@decreases if number_at l 3Z < y then 0Z else number_at l 3Z - y + 1Z]

let[@def] surface_items (l : word list) : item list =
  let y = latest_from l 1Z in let r = surface_reason l y in let v = surface_value l y in let area = number_at l (own_area l) in
  Number y :: Figure (r, v, 1Z) :: Figure (or_else (or_else r (why l (own_area l))) (no_answer_if (area <= 0Z)), 1_000_000Z * v, area) :: share_item l (own_season l 2Z) :: share_item l (own_season l 3Z) :: year_items l 1Z
let[@def] surface_argument (l : word list) : bool = bad_argument l 4Z 1Z (number_at l 2Z) || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1Z
let[@def] surface_range (l : word list) : bool = some_bad l 7Z (amount l) 0Z 100_000_000_000_000Z
let[@def] surface_says (l : word list) (a : t option list) : bool = shows a 1Z (surface_items l)
