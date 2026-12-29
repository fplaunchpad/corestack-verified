(* From the numbers of the files to crops, drought, runoff and water balance of one watershed.
   Specification.

   A pixel is a row and a column of the grid of the land cover maps. Everything is said of pixels
   by these two numbers, for all of them, so no map, window or layer of the program is named. *)
open Stages
open Parts
open Shared_whole
open Exact

(* {1 What is given} *)

(* The land cover map of a crop year: a byte for each pixel, 1 to 13 for a class of land. *)
type cover = { year : int; frame : frame; raster : Outline_map.raster }

(* The bins of slope. Slopes are in hundredths of a degree. Bin [k] begins at [starts.(k)] and has
   the gradient [middles.(k)], in millionths. *)
type bins = { starts : int iarray; middles : int iarray }

(* The area of a pixel of each row of a grid from row [first] on, in square centimetres. *)
type ground = { frame : frame; first : int; cm2 : int iarray }

(* The daily rain from 26 June 2017 in micrometres, the evapotranspiration of each fortnight from
   1 July 2017, and the weather of the seasons. The indices of drought are in [weather]. *)
type climate = { name : string; rain : int iarray; et : int iarray; weather : Season_spec.weather }

type outline = (number * number) list list list

type input = {
  name : string;       (* of the watershed *)
  outline : outline;   (* parts, each an outer ring and its holes, each the corners in order *)
  covers : cover list;
  soil : sheet;        (* codes of the soil map *)
  slope : sheet;
  bins : bins;
  ground : ground;
  climate : climate;
}

(* {1 The scene}  The same with every place in units. *)

let[@def] rec ring_of (l : (number * number) list) : Outline_spec.ring =
  match l with [] -> [] | (x, y) :: rest -> { x = units x; y = units y } :: ring_of rest
let[@def] rec part_of (l : (number * number) list list) : Outline_spec.part =
  match l with [] -> [] | r :: rest -> ring_of r :: part_of rest
let[@def] rec region_of (l : outline) : Outline_spec.region =
  match l with [] -> [] | p :: rest -> part_of p :: region_of rest

type scene = {
  grid : Outline_spec.grid;
  region : Outline_spec.region;
  covers : cover list;
  soil : layer;
  slope : layer;
  bins : bins;
}

let[@def] scene_of (i : input) : scene =
  { grid = grid_of (i.ground : ground).frame; region = region_of i.outline; covers = i.covers; soil = layer_of i.soil;
    slope = layer_of i.slope; bins = i.bins }

(* {1 A pixel} *)

let[@def] rec cover_of (l : cover list) (j : int) : cover option =
  match l with [] -> None | t :: rest -> if j = 0 then Some t else cover_of rest (j - 1)

let[@def] rec years_of (l : cover list) = match l with [] -> 0 | _ :: rest -> 1 + years_of rest

(* The code of a pixel in year [j], as in [Zone]. Its centre decides whether it is inside, and the
   value is the one in the same row and column of the map. *)
let[@def] code (s : scene) (j : int) (r : int) (c : int) =
  match cover_of s.covers j with
  | Some t -> Zone.meaning (Outline_spec.belongs s.grid s.region r c) (Outline_map.value_at t.raster r c)
  | None -> 15

(* The bin of a slope: the last one, from bin [k] on, that begins at it or below. *)
let[@def] rec bin_from (b : bins) (slope : int) (k : int) : int =
  if 0 <= k && k < Iarray.length b.starts - 1 && Join_spec.cell b.starts (k + 1) <= slope then bin_from b slope (k + 1) else k
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length b.starts then Iarray.length b.starts - k else 0]

(* The gradient that stands for a slope. A slope that is missing or above 90 degrees has none. *)
let[@def] gradient (b : bins) (slope : int) =
  if 0 <= slope && slope <= 9_000 then Join_spec.cell b.middles (bin_from b slope 0) else -1

let[@def] land_at (s : scene) (j : int) (r : int) (c : int) : Land_spec.land_ =
  { kind = Land_spec.kind_of (code s j r c); soil = under s.soil s.grid r c; gradient =
    gradient s.bins (under s.slope s.grid r c) }

(* The area of a pixel of row [r], as the input gives it. Everything below takes the areas as an argument, [cm2]: they are
   these, or those that native/source/grounded works out. *)
let[@def] ground_at : ground -> (int -> int) @ total = fun g r -> Join_spec.cell g.cm2 (r - g.first)

(* {1 Sums over all pixels}  A measure weighs a pixel, as in [Land_spec]. *)

(* The weight of a pixel under [m], and 0 when it is outside or has no data for [m]. It counts for that times its area. *)
let[@def] share : Land_spec.measure -> scene -> int -> (Shared_sums.place -> int) @ total = fun m s j p ->
  if Land_spec.counts (code s j p.r p.c) then Land_spec.weight m (land_at s j p.r p.c) else 0
let[@def] times : (int -> int -> int) @ total = fun weight area -> Arith.times weight area

(* All pixels less than a million million rows and columns from the corner of the grid. An outline
   with a pixel further away is refused. *)
let[@def] total (m : Land_spec.measure) (s : scene) (cm2 : (int -> int) @ total) (j : int) =
  let at = share m s j in Shared_sums.sum times at cm2

let[@def] class_ (s : scene) (cm2 : (int -> int) @ total) (j : int) (g : int) = total (Land_spec.Class g) s cm2 j

(* All land of the year, with data or without. *)
let[@def] zone_of (s : scene) (cm2 : (int -> int) @ total) (j : int) = total Land_spec.Land s cm2 j + class_ s cm2 j 0

(* {1 Crops}  Class 0 is land without data. *)

let[@def] is_year (y : Crops_spec.year) (s : scene) (cm2 : (int -> int) @ total) (j : int) =
  y.kharif = class_ s cm2 j 8 && y.other = class_ s cm2 j 9 && y.double = class_ s cm2 j 10 && y.triple = class_ s cm2 j 11
  && y.gap = class_ s cm2 j 0 && y.zone = total Land_spec.Land s cm2 j + class_ s cm2 j 0

(* The list holds the years from [j] up to and without [m]. *)
let[@def] rec are_years (ys : Crops_spec.good list) (s : scene) (cm2 : (int -> int) @ total) (j : int) (m : int) =
  match ys with
  | [] -> m <= j
  | y :: rest -> j < m && is_year y s cm2 j && are_years rest s cm2 (j + 1) m

(* {1 Drought} *)

(* The rule in words, with examples: ../AREA_SOWN.md. *)

(* The pixel has data in each of the first [n] years. *)
let[@def] rec data_before (s : scene) (n : int) (r : int) (c : int) =
  if 0 < n then Pixel_spec.has_data (code s (n - 1) r c) && data_before s (n - 1) r c else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The common land of season [j] has the pixels with data in each of the eight years from 2017 and in year [j]. *)
let[@def] is_common (s : scene) (j : int) (r : int) (c : int) = data_before s 8 r c && Pixel_spec.has_data (code s j r c)

(* All of the common land, or the pixels of it that have a crop in kharif in a year. *)
let[@def] in_part (s : scene) (j : int) (q : Pixel_spec.part) (r : int) (c : int) =
  is_common s j r c && (match q with Common -> true | Sown k -> Pixel_spec.is_kharif (code s k r c))

let[@def] part_share : Pixel_spec.part -> scene -> int -> (Shared_sums.place -> int) @ total = fun q s j p ->
  if in_part s j q p.r p.c then 1 else 0
let[@def] part_area (s : scene) (cm2 : (int -> int) @ total) (j : int) (q : Pixel_spec.part) =
  let at = part_share q s j in Shared_sums.sum times at cm2

(* The areas of the first [n] years with a crop in kharif, on the common land of season [j]. *)
let[@def] rec sown_years (s : scene) (cm2 : (int -> int) @ total) (j : int) (n : int) =
  if 0 < n then sown_years s cm2 j (n - 1) + part_area s cm2 j (Sown (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The area sown and the usual area of season [j], both given 8 times, because the usual area is the mean of 8 years. Both are
   missing, -1, when the common land has no area. *)
let[@def] sown_area (s : scene) (cm2 : (int -> int) @ total) (j : int) =
  if part_area s cm2 j Common <= 0 then -1 else 8 * part_area s cm2 j (Sown j)
let[@def] usual_area (s : scene) (cm2 : (int -> int) @ total) (j : int) =
  if part_area s cm2 j Common <= 0 then -1 else sown_years s cm2 j 8

(* How much was compared: the area of the common land of a season, and that of all land of the watershed. The
   common land is part of that land, and what is sown of it is part of the common land. The numbers of a machine wrap around,
   so that this is said beside the two sums. *)
let[@def] is_compared (a : Pixel_spec.compared) (s : scene) (cm2 : (int -> int) @ total) (j : int) =
  a.common = part_area s cm2 j Common && a.land_ = zone_of s cm2 j && 0 <= a.common && a.common <= a.land_
  && (let sown = part_area s cm2 j (Sown j) in 0 <= sown && sown <= a.common)
  && (let eight = sown_years s cm2 j 8 in 0 <= eight && eight <= 8 * a.common)

(* The list holds the years from [j] up to and without [m]. *)
let[@def] rec are_compared (l : Pixel_spec.compared list) (s : scene) (cm2 : (int -> int) @ total) (j : int) (m : int) =
  match l with
  | [] -> m <= j
  | a :: rest -> j < m && is_compared a s cm2 j && are_compared rest s cm2 (j + 1) m

(* The season of year [j], cut out of the weather, with its area sown and its usual area. *)
let[@def] is_season (z : Drought_spec.season) (x : Season_spec.weather) (s : scene) (cm2 : (int -> int) @ total) (j : int) =
  z.onset = Season_spec.onset_of (Join_spec.cell x.onset j)
  && Iarray.length z.rain = 25 && Iarray.length z.normal = 25 && Iarray.length z.spi = 22
  && Iarray.length z.vci = 22 && Iarray.length z.mai = 22
  && Season_spec.weeks z.rain x.rain j 25 && Season_spec.weeks z.normal x.normal j 25
  && Season_spec.indices z.spi x j 22 && Season_spec.windows z.vci x.vci j 22 && Season_spec.windows z.mai x.mai j 22
  && z.sown = sown_area s cm2 j && z.usual = usual_area s cm2 j

let[@def] is_drought (d : Season_join.drought) (x : Season_spec.weather) (s : scene) (cm2 : (int -> int) @ total) (j : int) =
  d.ok && is_season d.season x s cm2 j && Pixel_kernel.same d.labels (Season_spec.labels d.season)
  && Pixel_kernel.same d.windows (Season_spec.classes d.season) && d.dry_spell = Season_spec.spell d.season

let[@def] rec are_droughts (ds : Season_join.drought list) (x : Season_spec.weather) (s : scene) (cm2 : (int -> int) @ total)
    (j : int) (m : int) =
  match ds with
  | [] -> m <= j
  | d :: rest -> j < m && is_drought d x s cm2 j && are_droughts rest x s cm2 (j + 1) m

(* {1 Runoff}  As in [Join_spec], with sums over all pixels. *)

let[@def] day_in (s : scene) (cm2 : (int -> int) @ total) (wet : bool) (rain : int iarray) (j : int) (q : int) (d : int) =
  if Spec.at rain d < 0 || Spec.gaps rain d > 0 then -1
  else if total Land_spec.Land s cm2 j <= 0 then -1
  else
    Arith.over
      (total (Land_spec.Volume (wet, q, Join_spec.column (Spec.wetness (Spec.five rain d)), Spec.at rain d)) s cm2 j)
      (total Land_spec.Land s cm2 j)

(* The runoff of day [d]. With [wet] rain on water runs off. *)
let[@def] day (s : scene) (cm2 : (int -> int) @ total) (wet : bool) (rain : int iarray) (d : int) =
  let j = Join_spec.year_of d 0 in day_in s cm2 wet rain j (Join_spec.season_of d j) d

(* [q] has the runoff of the days from 1 July 2017, which is day 5. *)
let[@def] rec holds_days (q : int iarray) (s : scene) (cm2 : (int -> int) @ total) (wet : bool) (rain : int iarray) (k : int)
    (m : int) =
  if 0 <= k && k < m then Join_spec.cell q k = day s cm2 wet rain (k + 5) && holds_days q s cm2 wet rain (k + 1) m else true
[@@decreases let k : int = k in let m : int = m in if 0 <= k && k < m then m - k else 0]

(* The land without data of the years from [j] up to and without [m]. *)
let[@def] rec are_gaps (l : int list) (s : scene) (cm2 : (int -> int) @ total) (j : int) (m : int) =
  match l with [] -> m <= j | a :: rest -> j < m && a = class_ s cm2 j 0 && are_gaps rest s cm2 (j + 1) m

(* {1 What is refused} *)

type condition =
  | Names     (* the outline and the climate have one name, which is not empty *)
  | Numbers   (* every number of a place is a whole number of units, and pixels have a size *)
  | Years     (* the maps are those of 2017, 2018 and so on, from 1 to 80 *)
  | Frames    (* the maps and the ground areas are of one grid, and the maps have one size *)
  | Bytes     (* each map has a byte for each pixel *)
  | Cells     (* soil and slope have as many cells in each row as they say *)
  | Bins      (* the bins begin at 0, each after the one before, and each has a gradient *)

let[@def] byte_of (s : string) (i : int) =
  if 0 <= i && i < Outline_map.size s then
    let i : {i : int | 0 <= i && i < Outline_map.size s} = i in Outline_map.code (Outline_map.byte s i)
  else -1

(* The first [n] bytes are the same. *)
let[@def] rec same_bytes (a : string) (b : string) (n : int) =
  if 0 < n then byte_of a (n - 1) = byte_of b (n - 1) && same_bytes a b (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] same_name (a : string) (b : string) =
  1 <= Outline_map.size a && Outline_map.size a = Outline_map.size b && same_bytes a b (Outline_map.size a)

let[@def] rec ring_exact (l : (number * number) list) =
  match l with [] -> true | (x, y) :: rest -> exact x && exact y && ring_exact rest
let[@def] rec part_exact (l : (number * number) list list) = match l with [] -> true | r :: rest -> ring_exact r
  && part_exact rest
let[@def] rec outline_exact (l : outline) = match l with [] -> true | p :: rest -> part_exact p && outline_exact rest
let[@def] rec covers_exact (l : cover list) = match l with [] -> true | t :: rest -> frame_exact t.frame && covers_exact rest

let[@def] rec years_from (l : cover list) (year : int) =
  match l with [] -> true | t :: rest -> year <= 2096 && t.year = year && years_from rest (year + 1)

let[@def] same_frame (a : frame) (b : frame) =
  Bigint.( = ) (units a.left) (units b.left) && Bigint.( = ) (units a.top) (units b.top)
  && Bigint.( = ) (units a.wide) (units b.wide) && Bigint.( = ) (units a.high) (units b.high)

let[@def] rec one_frame (l : cover list) (f : frame) (across : int) (down : int) =
  match l with
  | [] -> true
  | t :: rest -> same_frame t.frame f && t.raster.across = across && t.raster.down = down && one_frame rest f across down

let[@def] rec all_whole (l : cover list) = match l with [] -> true | t :: rest -> Outline_map.whole t.raster && all_whole rest

(* Each number from place [i] on is larger than the one before. *)
let[@def] rec rising (a : int iarray) (i : int) =
  if 0 < i && i < Iarray.length a then Join_spec.cell a (i - 1) < Join_spec.cell a i && rising a (i + 1) else true
[@@decreases let i : int = i in if 0 < i && i < Iarray.length a then Iarray.length a - i else 0]

let[@def] good_bins (b : bins) =
  1 <= Iarray.length b.starts && Iarray.length b.starts <= 9_001 && Iarray.length b.middles = Iarray.length b.starts
  && Join_spec.cell b.starts 0 = 0 && rising b.starts 1 && Join_spec.within b.middles 0 1_000_000_000 0

let[@def] has_cells (s : sheet) = sized s && Land_spec.has_shape s.cells (Iarray.length s.cells) s.across 0

let[@def] holds (c : condition) (i : input) =
  match c with
  | Names -> same_name i.name i.climate.name
  | Numbers -> frame_exact i.ground.frame && halves i.ground.frame && frame_exact i.soil.frame && frame_exact i.slope.frame
    && covers_exact i.covers && outline_exact i.outline
  | Years -> (match i.covers with [] -> false | _ :: _ -> years_from i.covers 2017)
  | Frames -> (match i.covers with [] -> true | t :: _ -> one_frame i.covers i.ground.frame t.raster.across t.raster.down)
  | Bytes -> all_whole i.covers
  | Cells -> has_cells i.soil && has_cells i.slope
  | Bins -> good_bins i.bins

let[@def] good (i : input) = holds Names i && holds Numbers i && holds Years i && holds Frames i && holds Bytes i
  && holds Cells i && holds Bins i

type refusal =
  | Not of condition
  | No_window of Outline_answer.answer      (* the outline is more than 40,000 rows or columns wide, or too far from the grid *)
  | No_area of Outline_answer.window * int  (* this row of the outline has no area, or one that is not from 1 to 2,000,000,000 *)

let[@def] is_area (a : int) = 1 <= a && a <= 2_000_000_000

let[@def] refusal_right (i : input) (f : refusal) =
  let s = scene_of i in
  match f with
  | Not c -> holds c i = false
  | No_window a -> Outline_answer.right s.grid s.region a && (match a with Outline _ -> false | _ -> true)
  | No_area (w, r) -> Outline_answer.window_right s.grid s.region w && Outline_answer.smallest s.grid s.region w
    && w.row <= r && r < w.row + w.height && is_area ((ground_at i.ground) r) = false

(* {1 What the figures need}  The finished stages ask this of their input. *)

let[@def] inside (s : scene) (r : int) (c : int) = Outline_spec.belongs s.grid s.region r c
let[@def] soil_known (s : scene) (r : int) (c : int) = 0 <= Join_spec.group (under s.soil s.grid r c)
let[@def] slope_known (s : scene) (r : int) (c : int) = 0 <= Join_spec.slope (gradient s.bins (under s.slope s.grid r c))

(* Soil and slope are known for each pixel inside among the [n] of row [r] from column [col] on. *)
let[@def] rec known_line (s : scene) (r : int) (col : int) (n : int) =
  if 0 < n then
    let c : int = col + (n - 1) in
    (inside s r c = false || (soil_known s r c && slope_known s r c)) && known_line s r col (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec known_lines (s : scene) (row : int) (n : int) (col : int) (width : int) =
  if 0 < n then known_line s (row + (n - 1)) col width && known_lines s row (n - 1) col width else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The land with data of the first [m] years is at most 200 km2 in each. *)
let[@def] rec land_fits (s : scene) (cm2 : (int -> int) @ total) (m : int) =
  if 0 < m then total Land_spec.Land s cm2 (m - 1) <= 2_000_000_000_000 && land_fits s cm2 (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

(* There is rain for the 5 days before 1 July 2017 and for each day of the fortnights, and a map for each day. *)
let[@def] days_fit (rain : int) (fortnights : int) (years : int) =
  0 <= fortnights && fortnights <= 2_800 && rain <= 40_000 && 14 * fortnights + 5 <= rain
  && 14 * fortnights + 5 <= Join_spec.july years

(* Up to 2 m a day and 1 km a fortnight. -1 is a missing value. *)
let[@def] good_rain (rain : int iarray) = Join_spec.within rain (-1) 2_000_000 0
let[@def] good_et (et : int iarray) = Join_spec.within et (-1) 1_000_000_000 0

(* Places by year, row and column, all inside, each with another land than the one before it: they are in the order of
   [Land_tree.before]. *)
type spot = { year : int; r : int; c : int }
let[@def] land_of (s : scene) (p : spot) = land_at s p.year p.r p.c
let[@def] rec kinds (s : scene) (m : int) (l : spot list) =
  match l with
  | [] -> true
  | p :: rest -> 0 <= p.year && p.year < m && inside s p.r p.c
    && (match rest with [] -> true | q :: _ -> Land_tree.before (land_of s p) (land_of s q)) && kinds s m rest
let[@def] rec longer (l : spot list) (n : int) = match l with [] -> false | _ :: rest -> n <= 0 || longer rest (n - 1)

type no_dry =
  | Weather       (* fewer than 8 years of maps, an array of the weather for other years, or a number out of its range *)
  | Zone of int   (* more than 10,000 km2 in this year *)

type no_water =
  | Days               (* the days are more than those of the rain or of the maps, or too many *)
  | Rain               (* a day is out of range *)
  | Evaporation        (* a fortnight is out of range *)
  | No_soil of int * int  (* the pixel in this row and column has no known soil *)
  | No_slope of int * int
  | Land of int        (* more than 200 km2 with data in this year *)
  | Kinds of spot list    (* more than 1,000,000 combinations of class, soil and gradient *)

let[@def] lacks_dry (i : input) (cm2 : (int -> int) @ total) (l : no_dry) =
  let m = years_of i.covers in
  match l with
  | Weather -> Season_spec.good_weather i.climate.weather m = false
  | Zone j -> 0 <= j && j < m && 100_000_000_000_000 < zone_of (scene_of i) cm2 j

let[@def] lacks_water (i : input) (cm2 : (int -> int) @ total) (l : no_water) =
  let s = scene_of i in let m = years_of i.covers in
  match l with
  | Days -> days_fit (Iarray.length i.climate.rain) (Iarray.length i.climate.et) m = false
  | Rain -> good_rain i.climate.rain = false
  | Evaporation -> good_et i.climate.et = false
  | No_soil (r, c) -> inside s r c && soil_known s r c = false
  | No_slope (r, c) -> inside s r c && slope_known s r c = false
  | Land j -> 0 <= j && j < m && 2_000_000_000_000 < total Land_spec.Land s cm2 j
  | Kinds l -> longer l 1_000_000 && kinds s m l

(* {1 The answer} *)

type dry = {
  years : Crops_spec.good list;          (* the areas of each crop year *)
  crops : Crops_spec.figures list;
  drought : Season_join.drought list;    (* with the season that each is worked out from *)
  compared : Pixel_spec.compared list;   (* for each season the land that its area sown was compared on, and all land *)
}

type water = {
  no_data : int list;   (* the land of each year that is left out *)
  daily_rain : int iarray;
  runoff : int iarray;  (* of each day *)
  periods : Balance_spec.period list;
}

(* The rows and columns that the pixels of the outline are in. *)
type extent = { row : int; col : int; height : int; width : int }

(* Crops with drought can be missing, and so can runoff with balance, both forms of it together. Then there is a reason. *)
type figures = { extent : extent; dry : dry option; no_dry : no_dry option; on : water option; off : water option;
  no_water : no_water option }

type answer = Refused of refusal | Figures of figures

let[@def] dry_right (i : input) (cm2 : (int -> int) @ total) (d : dry) =
  let s = scene_of i in let m = years_of i.covers in let x = i.climate.weather in
  Season_spec.good_weather x m && are_years d.years s cm2 0 m
  && Crops_spec.all_right 0 (Crops_spec.largest 0 d.years) d.years d.crops && are_droughts d.drought x s cm2 0 m
  && are_compared d.compared s cm2 0 m

let[@def] water_right (i : input) (cm2 : (int -> int) @ total) (wet : bool) (w : water) =
  let s = scene_of i in let f = Iarray.length i.climate.et in let rain = i.climate.rain in
  Iarray.length w.daily_rain = 14 * f && Iarray.length w.runoff = 14 * f && Join_spec.holds_rain w.daily_rain rain 0 (14 * f)
  && holds_days w.runoff s cm2 wet rain 0 (14 * f) && are_gaps w.no_data s cm2 0 (years_of i.covers)

let[@def] same_period (a : Balance_spec.period) (b : Balance_spec.period) =
  a.first = b.first && a.days = b.days && a.rain = b.rain && a.runoff = b.runoff && a.et = b.et && a.known = b.known
  && a.change = b.change && a.storage_known = b.storage_known && a.storage = b.storage

let[@def] rec same_periods (l : Balance_spec.period list) (k : Balance_spec.period list) =
  match l with
  | [] -> (match k with [] -> true | _ :: _ -> false)
  | a :: l -> (match k with [] -> false | b :: k -> same_period a b && same_periods l k)

let[@def] balanced (i : input) (w : water) =
  same_periods w.periods (Join_spec.fortnights w.daily_rain w.runoff i.climate.et (Iarray.length i.climate.et))

let[@def] extent_right (i : input) (e : extent) =
  let s = scene_of i in
  0 <= e.height && e.height <= 40_000 && 0 <= e.width && e.width <= 40_000
  && -999_999_999_999 < e.row && e.row + e.height <= 999_999_999_999 && e.row <= 999_999_999_999
  && -999_999_999_999 < e.col && e.col + e.width <= 999_999_999_999 && e.col <= 999_999_999_999
  && Outline_answer.all_framed s.grid e.row e.col e.height e.width (Outline_answer.corners s.region)
  && Outline_answer.smallest s.grid s.region { row = e.row; col = e.col; height = e.height; width = e.width; rows = [] }

(* What runoff and balance need holds. *)
let[@def] water_input (i : input) (cm2 : (int -> int) @ total) (e : extent) =
  let s = scene_of i in let m = years_of i.covers in
  known_lines s e.row e.height e.col e.width && land_fits s cm2 m && good_rain i.climate.rain && good_et i.climate.et
  && days_fit (Iarray.length i.climate.rain) (Iarray.length i.climate.et) m

(* Each of the [n] rows from row [row] on has an area. *)
let[@def] rec all_areas (g : ground) (row : int) (n : int) =
  if 0 < n then is_area ((ground_at g) (row + (n - 1))) && all_areas g row (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The figures, with the areas [cm2]. *)
let[@def] figures_right (i : input) (cm2 : (int -> int) @ total) (f : figures) =
  good i && extent_right i f.extent
  && (match f.dry, f.no_dry with Some d, None -> dry_right i cm2 d | None, Some l -> lacks_dry i cm2 l | _ -> false)
  && (match f.on, f.off, f.no_water with
      | Some a, Some b, None -> water_input i cm2 f.extent && water_right i cm2 true a && balanced i a
        && water_right i cm2 false b && balanced i b
      | None, None, Some l -> lacks_water i cm2 l
      | _ -> false)

(* The whole contract. *)
let[@def] right (i : input) (a : answer) =
  match a with
  | Refused f -> refusal_right i f
  | Figures f -> figures_right i (ground_at i.ground) f && all_areas i.ground f.extent.row f.extent.height
