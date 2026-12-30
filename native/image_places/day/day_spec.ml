(* `evapotranspiration of a day` of rule_11.md: the weather at the pixel from the stored cells, the zone that the area touches, and the figure. Definition, and also the code, but
   for the zone, which index.ml finds in a quicker way. The line between four cells, the features and the trees are those of native/stored_forest, and [touch] is that of native/places. *)
open Bigint
open Asked_spec
open Forest_spec
open Pet_asked
open Day_asked
open Place_spec

(* {1 The number of a cell in one image}  It is [total] / [count], and none when [count] is 0. *)

let[@def] none_held (u : unit) : held = { total = 0Z; count = 0Z }
(* The numbers that are there among 2 by 2 cells of GLDAS: their sum, and how many. *)
let[@def] group_of (b : block) (l : t option list) (column : t) (row : t) : held =
  with_number (with_number (with_number (with_number (none_held ()) (stored_at b l column row)) (stored_at b l (column + 1Z) row)) (stored_at b l column (row + 1Z))) (stored_at b l (column + 1Z) (row + 1Z))
(* The weight of a group with [n] numbers, from 1 to 4. *)
let[@def] weight_of (code : bool) (n : t) : t = if not code then n else if n = 1Z then 64Z else if n = 2Z then 128Z else if n = 3Z then 191Z else 255Z
(* 12 / [n]. So 12 times the mean of a group is a whole number. *)
let[@def] twelfths (n : t) : t = if n = 1Z then 12Z else if n = 2Z then 6Z else if n = 3Z then 4Z else 3Z
let[@def] with_group (code : bool) (y : held) (g : held) : held =
  if g.count = 0Z then y else let w = weight_of code g.count in { total = y.total + w * (twelfths g.count * g.total); count = y.count + 12Z * w }
(* A cell of a whole degree stands on 4 by 4 cells of GLDAS, in four groups. *)
let[@def] degree_held (code : bool) (b : block) (l : t option list) (column : t) (row : t) : held =
  let c = 4Z * column in let r = 4Z * row in
  with_group code (with_group code (with_group code (with_group code (none_held ()) (group_of b l c r)) (group_of b l (c + 2Z) r)) (group_of b l c (r + 2Z))) (group_of b l (c + 2Z) (r + 2Z))
let[@def] number_held (c : day) (l : t option list) (column : t) (row : t) : held =
  if c.degree then degree_held c.code c.block l column row else with_number (none_held ()) (stored_at c.block l column row)

(* {1 The day}  The sum of the numbers of a cell over the images of the day that have one, and how many these are. *)

type sum = { over : fraction; images : t }
(* From 12 hours before the pixel up to and without 12 hours behind it. *)
let[@def] is_near (time : t) (taken : t) : bool = time - 43_200_000Z <= taken && taken < time + 43_200_000Z
let[@def] with_mean (y : sum) (h : held) : sum =
  if h.count = 0Z then y else { over = { top = y.over.top * h.count + h.total * y.over.low; low = y.over.low * h.count }; images = y.images + 1Z }
let[@def] rec list_at (k : t) (l : t option list list) : t option list = match l with [] -> [] | v :: r -> if k <= 0Z then v else list_at (k - 1Z) r
(* Quantity [k] of the cell. *)
let[@def] rec sum_over (c : day) (k : t) (column : t) (row : t) (l : sheets list) (y : sum) : sum =
  match l with [] -> y | i :: r -> sum_over c k column row r (if is_near c.time i.at then with_mean y (number_held c (list_at k i.stored) column row) else y)
let[@def] no_sum (u : unit) : sum = { over = { top = 0Z; low = 1Z }; images = 0Z }
(* The mean over the images, as a fraction, and 0 / 0 when none has a number. *)
let[@def] mean_held (c : day) (k : t) (column : t) (row : t) : held =
  let y = sum_over c k column row c.weather (no_sum ()) in { total = y.over.top; count = y.over.low * y.images }
let[@def] rec has_image (time : t) (l : sheets list) : bool = match l with [] -> false | i :: r -> is_near time i.at || has_image time r

(* {1 At the pixel} *)

let[@def] cells_in_degree (c : day) : t = if c.degree then 1Z else 4Z
let[@def] spread_at (c : day) : spread = spread_of (cells_in_degree c) (place_of c.spot)
let[@def] four_held (c : day) (s : spread) (k : t) : held_four =
  { h1 = mean_held c k s.left (s.upper + 1Z); h2 = mean_held c k (s.left + 1Z) (s.upper + 1Z); h3 = mean_held c k s.left s.upper; h4 = mean_held c k (s.left + 1Z) s.upper }
(* The quantities from [k] on. *)
let[@def] rec quantities_from (c : day) (s : spread) (k : t) : held_four list = if 17Z <= k then [] else let h = four_held c s k in h :: quantities_from c s (k + 1Z)
[@@decreases if 17Z <= k then 0Z else 17Z - k]
(* The question of native/stored_forest with the arguments of this one and without a list, and its pixel: the four centres are 0 and [whole] to the right, and 0 and [whole] upward. *)
let[@def] arguments (c : day) (s : spread) : question =
  { leave = c.leave; scale = c.scale; time = c.time; place = { left = 0Z; right = s.whole; below = 0Z; above = s.whole }; zones = []; images = []; forests = []; pixels = [] }
let[@def] pixel_of (c : day) (s : spread) : pixel =
  let b = c.bands in { x = s.right; y = s.whole - s.down; b1 = b.b1; b2 = b.b2; b3 = b.b3; b4 = b.b4; b5 = b.b5; b6 = b.b6; b7 = b.b7; heat = b.heat }

(* {1 The zone} *)

(* The first of the list that the area touches. *)
let[@def] rec zone_touched (area : Form_spec.outline) (l : zone list) : t option =
  match l with [] -> None | z :: r -> if Shape_spec.touch area (outline_of z.outline) then Some z.number else zone_touched area r

(* {1 The answer}  A 0, the figure, the reason and the zone. *)

let[@def] told_for (c : day) (zone : t option) : told =
  match zone with
  | None -> without 1Z
  | Some z ->
    (match trees_for z (forests_said c) with
      | None -> without 2Z
      | Some trees -> let s = spread_at c in pixel_told (arguments c s) (quantities_from c s 0Z) (has_image c.time c.weather) trees (pixel_of c s))
let[@def] told_with (c : day) (zone : t option) : t option list = let a = told_for c zone in [ Some 0Z; a.number; Some a.why; zone ]

(* {1 Which questions are refused} *)

let[@def] rec corners_in (l : ring list) : t = match l with [] -> 0Z | c :: r -> many c.corners + corners_in r
let[@def] rec corners_on (l : piece list) : t = match l with [] -> 0Z | c :: r -> corners_in c.rings + corners_on r
let[@def] rec corners_all (l : zone list) : t = match l with [] -> 0Z | z :: r -> corners_on z.outline.parts + corners_all r
let[@def] rec all_times (l : sheets list) : image list = match l with [] -> [] | i :: r -> { taken = i.at; quantities = [] } :: all_times r
let[@def] rec values_in (l : t option list) : bool = match l with [] -> true | v :: r -> Range_spec.weather_in v && values_in r
let[@def] rec sheets_in (l : t option list list) : bool = match l with [] -> true | v :: r -> values_in v && sheets_in r
let[@def] rec all_weather (l : sheets list) : bool = match l with [] -> true | i :: r -> sheets_in i.stored && all_weather r
(* A cell of the grid that is used: with `degree` all its 16 cells are in the block. *)
let[@def] has_whole (c : day) (column : t) (row : t) : bool =
  let b = c.block in if c.degree then has_cell b (4Z * column) (4Z * row) && has_cell b (4Z * column + 3Z) (4Z * row + 3Z) else has_cell b column row
(* The cells with a weight above 0: the left ones and the upper ones have one always, the right ones when the pixel is not on their left, and the lower ones when it is not above. *)
let[@def] has_all (c : day) (s : spread) : bool =
  let k = s.left in let r = s.upper in let right = s.right <> 0Z in let down = s.down <> 0Z in
  has_whole c k r && (not right || has_whole c (k + 1Z) r) && (not down || has_whole c k (r + 1Z)) && (not (right && down) || has_whole c (k + 1Z) (r + 1Z))
let[@def] mark_in (c : mark) : bool =
  Range_spec.in_ (-180_000_000_000_000_000Z) c.east 180_000_000_000_000_000Z && Range_spec.in_ (-60_000_000_000_000_000Z) c.north 60_000_000_000_000_000Z
let[@def] rec marks_in (l : mark list) : bool = match l with [] -> true | c :: r -> mark_in c && marks_in r
let[@def] rec rings_in (l : ring list) : bool = match l with [] -> true | c :: r -> marks_in c.corners && rings_in r
let[@def] rec parts_in (l : piece list) : bool = match l with [] -> true | c :: r -> rings_in c.rings && parts_in r
let[@def] rec lands_in (l : zone list) : bool = match l with [] -> true | z :: r -> parts_in z.outline.parts && lands_in r
let[@def] rec numbers_of (l : zone list) : t list = match l with [] -> [] | z :: r -> z.number :: numbers_of r
(* 11 Size, 12 Scene, 13 Time, 14 Position, 15 Block, 16 Weather, 17 Cells, 18 Outline, 19 Zone, 20 Tree and 21 Scale, the first that holds, and 0 for none. *)
let[@def] refusal (c : day) : t =
  let s = spread_at c in let forests = forests_said c in
  if not (many c.weather <= 100Z && many c.zones <= 100Z && many c.stock <= 20Z && corners_on c.area.parts + corners_all c.zones <= 1_000_000Z) then 11Z
  else if not (Range_spec.scenes_in [ pixel_of c s ]) then 12Z else if not (Range_spec.time_in c.time && Range_spec.times_rise (-100_000_000_000_001Z) (all_times c.weather)) then 13Z
  else if not (spot_in_range c.spot) then 14Z else if not (block_in_grid c.block) then 15Z else if not (all_weather c.weather) then 16Z else if not (has_all c s) then 17Z
  else if not (parts_in c.area.parts && lands_in c.zones) then 18Z else if not (Range_spec.zones_in (numbers_of c.zones) && Range_spec.zones_in (Range_spec.zones_of forests)) then 19Z
  else if not (Range_spec.forests_in forests) then 20Z else if not (Range_spec.scale_in c.scale) then 21Z else 0Z
