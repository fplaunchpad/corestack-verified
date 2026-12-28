open Stages
open Parts
open Shared_whole
open Exact
open Source_spec
type o_scene = {
  grid : Outline_spec.grid;
  region : Outline_spec.region;
  covers : cover list;
  soil : layer;
  slope : layer;
  bins : bins;
  ground : ground;
}

let[@def] o_scene_of (i : input) : o_scene =
  { grid = grid_of (i.ground : ground).frame; region = region_of i.outline; covers = i.covers; soil = layer_of i.soil;
    slope = layer_of i.slope; bins = i.bins; ground = i.ground }

let[@def] o_code (s : o_scene) (j : int) (r : int) (c : int) =
  match cover_of s.covers j with
  | Some t -> Zone.meaning (Outline_spec.belongs s.grid s.region r c) (Outline_map.value_at t.raster r c)
  | None -> 15

let[@def] o_land_at (s : o_scene) (j : int) (r : int) (c : int) : Land_spec.land_ =
  { kind = Land_spec.kind_of (o_code s j r c); soil = under s.soil s.grid r c; gradient =
    gradient s.bins (under s.slope s.grid r c) }

let[@def] o_ground_at (g : ground) (r : int) = Join_spec.cell g.cm2 (r - g.first)

let[@def] rec o_line (m : Land_spec.measure) (s : o_scene) (j : int) (r : int) (col : int) (n : int) =
  if 0 < n then
    o_line m s j r col (n - 1)
    + (if Land_spec.counts (o_code s j r (col + (n - 1)))
       then Arith.times (Land_spec.weight m (o_land_at s j r (col + (n - 1)))) (o_ground_at s.ground r) else 0)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec o_lines (m : Land_spec.measure) (s : o_scene) (j : int) (row : int) (n : int) (col : int) (width : int) =
  if 0 < n then o_lines m s j row (n - 1) col width + o_line m s j (row + (n - 1)) col width else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] o_total (m : Land_spec.measure) (s : o_scene) (j : int) =
  o_lines m s j (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000

let[@def] o_class_ (s : o_scene) (j : int) (g : int) = o_total (Land_spec.Class g) s j

let[@def] o_is_year (y : Crops_spec.year) (s : o_scene) (j : int) =
  y.kharif = o_class_ s j 8 && y.other = o_class_ s j 9 && y.double = o_class_ s j 10 && y.triple = o_class_ s j 11
  && y.gap = o_class_ s j 0 && y.zone = o_total Land_spec.Land s j + o_class_ s j 0

let[@def] rec o_are_years (ys : Crops_spec.good list) (s : o_scene) (j : int) (m : int) =
  match ys with
  | [] -> m <= j
  | y :: rest -> j < m && o_is_year y s j && o_are_years rest s (j + 1) m

let[@def] o_kharif (s : o_scene) (j : int) =
  if o_class_ s j 0 = 0 && 0 < o_total Land_spec.Land s j then o_class_ s j 8 + o_class_ s j 10 + o_class_ s j 11 else -1

let[@def] rec o_kharif_sum (s : o_scene) (n : int) =
  if 0 < n then Balance_spec.plus (o_kharif_sum s (n - 1)) (o_kharif s (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] o_is_season (z : Drought_spec.season) (x : Season_spec.weather) (s : o_scene) (j : int) =
  z.onset = Season_spec.onset_of (Join_spec.cell x.onset j)
  && Iarray.length z.rain = 25 && Iarray.length z.normal = 25 && Iarray.length z.spi = 22
  && Iarray.length z.vci = 22 && Iarray.length z.mai = 22
  && Season_spec.weeks z.rain x.rain j 25 && Season_spec.weeks z.normal x.normal j 25
  && Season_spec.indices z.spi x j 22 && Season_spec.windows z.vci x.vci j 22 && Season_spec.windows z.mai x.mai j 22
  && z.sown = (if o_kharif s j < 0 then -1 else 8 * o_kharif s j) && z.usual = o_kharif_sum s 8

let[@def] o_is_drought (d : Season_join.drought) (x : Season_spec.weather) (s : o_scene) (j : int) =
  d.ok && o_is_season d.season x s j && Pixel_kernel.same d.labels (Season_spec.labels d.season)
  && Pixel_kernel.same d.windows (Season_spec.classes d.season) && d.dry_spell = Season_spec.spell d.season

let[@def] rec o_are_droughts (ds : Season_join.drought list) (x : Season_spec.weather) (s : o_scene) (j : int) (m : int) =
  match ds with
  | [] -> m <= j
  | d :: rest -> j < m && o_is_drought d x s j && o_are_droughts rest x s (j + 1) m

let[@def] o_day_in (s : o_scene) (wet : bool) (rain : int iarray) (j : int) (q : int) (d : int) =
  if Spec.at rain d < 0 || Spec.gaps rain d > 0 then -1
  else if o_total Land_spec.Land s j <= 0 then -1
  else
    Arith.over
      (o_total (Land_spec.Volume (wet, q, Join_spec.column (Spec.wetness (Spec.five rain d)), Spec.at rain d)) s j)
      (o_total Land_spec.Land s j)

let[@def] o_day (s : o_scene) (wet : bool) (rain : int iarray) (d : int) =
  let j = Join_spec.year_of d 0 in o_day_in s wet rain j (Join_spec.season_of d j) d

let[@def] rec o_holds_days (q : int iarray) (s : o_scene) (wet : bool) (rain : int iarray) (k : int) (m : int) =
  if 0 <= k && k < m then Join_spec.cell q k = o_day s wet rain (k + 5) && o_holds_days q s wet rain (k + 1) m else true
[@@decreases let k : int = k in let m : int = m in if 0 <= k && k < m then m - k else 0]

let[@def] rec o_are_gaps (l : int list) (s : o_scene) (j : int) (m : int) =
  match l with [] -> m <= j | a :: rest -> j < m && a = o_class_ s j 0 && o_are_gaps rest s (j + 1) m

let[@def] o_is_area (a : int) = 1 <= a && a <= 2_000_000_000

let[@def] o_refusal_right (i : input) (f : refusal) =
  let s = o_scene_of i in
  match f with
  | Not c -> holds c i = false
  | No_window a -> Outline_answer.right s.grid s.region a && (match a with Outline _ -> false | _ -> true)
  | No_area (w, r) -> Outline_answer.window_right s.grid s.region w && Outline_answer.smallest s.grid s.region w
    && w.row <= r && r < w.row + w.height && o_is_area (o_ground_at s.ground r) = false

let[@def] o_zone_of (s : o_scene) (j : int) = o_total Land_spec.Land s j + o_class_ s j 0

let[@def] o_inside (s : o_scene) (r : int) (c : int) = Outline_spec.belongs s.grid s.region r c
let[@def] o_soil_known (s : o_scene) (r : int) (c : int) = 0 <= Join_spec.group (under s.soil s.grid r c)
let[@def] o_slope_known (s : o_scene) (r : int) (c : int) = 0 <= Join_spec.slope (gradient s.bins (under s.slope s.grid r c))

let[@def] rec o_known_line (s : o_scene) (r : int) (col : int) (n : int) =
  if 0 < n then
    let c : int = col + (n - 1) in
    (o_inside s r c = false || (o_soil_known s r c && o_slope_known s r c)) && o_known_line s r col (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec o_known_lines (s : o_scene) (row : int) (n : int) (col : int) (width : int) =
  if 0 < n then o_known_line s (row + (n - 1)) col width && o_known_lines s row (n - 1) col width else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec o_land_fits (s : o_scene) (m : int) =
  if 0 < m then o_total Land_spec.Land s (m - 1) <= 2_000_000_000_000 && o_land_fits s (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

let[@def] o_land_of (s : o_scene) (p : spot) = o_land_at s p.year p.r p.c
let[@def] rec o_kinds (s : o_scene) (m : int) (l : spot list) =
  match l with
  | [] -> true
  | p :: rest -> 0 <= p.year && p.year < m && o_inside s p.r p.c
    && (match rest with [] -> true | q :: _ -> Land_tree.before (o_land_of s p) (o_land_of s q)) && o_kinds s m rest
let[@def] o_lacks_dry (i : input) (l : no_dry) =
  let m = years_of i.covers in
  match l with
  | Weather -> Season_spec.good_weather i.climate.weather m = false
  | Zone j -> 0 <= j && j < m && 100_000_000_000_000 < o_zone_of (o_scene_of i) j

let[@def] o_lacks_water (i : input) (l : no_water) =
  let s = o_scene_of i in let m = years_of i.covers in
  match l with
  | Days -> days_fit (Iarray.length i.climate.rain) (Iarray.length i.climate.et) m = false
  | Rain -> good_rain i.climate.rain = false
  | Evaporation -> good_et i.climate.et = false
  | No_soil (r, c) -> o_inside s r c && o_soil_known s r c = false
  | No_slope (r, c) -> o_inside s r c && o_slope_known s r c = false
  | Land j -> 0 <= j && j < m && 2_000_000_000_000 < o_total Land_spec.Land s j
  | Kinds l -> longer l 1_000_000 && o_kinds s m l

let[@def] o_dry_right (i : input) (d : dry) =
  let s = o_scene_of i in let m = years_of i.covers in let x = i.climate.weather in
  Season_spec.good_weather x m && o_are_years d.years s 0 m
  && Crops_spec.all_right 0 (Crops_spec.largest 0 d.years) d.years d.crops && o_are_droughts d.drought x s 0 m

let[@def] o_water_right (i : input) (wet : bool) (w : water) =
  let s = o_scene_of i in let f = Iarray.length i.climate.et in let rain = i.climate.rain in
  Iarray.length w.daily_rain = 14 * f && Iarray.length w.runoff = 14 * f && Join_spec.holds_rain w.daily_rain rain 0 (14 * f)
  && o_holds_days w.runoff s wet rain 0 (14 * f) && o_are_gaps w.no_data s 0 (years_of i.covers)

let[@def] o_extent_right (i : input) (e : extent) =
  let s = o_scene_of i in
  0 <= e.height && e.height <= 40_000 && 0 <= e.width && e.width <= 40_000
  && -999_999_999_999 < e.row && e.row + e.height <= 999_999_999_999 && e.row <= 999_999_999_999
  && -999_999_999_999 < e.col && e.col + e.width <= 999_999_999_999 && e.col <= 999_999_999_999
  && Outline_answer.all_framed s.grid e.row e.col e.height e.width (Outline_answer.corners s.region)
  && Outline_answer.smallest s.grid s.region { row = e.row; col = e.col; height = e.height; width = e.width; rows = [] }

let[@def] o_water_input (i : input) (e : extent) =
  let s = o_scene_of i in let m = years_of i.covers in
  o_known_lines s e.row e.height e.col e.width && o_land_fits s m && good_rain i.climate.rain && good_et i.climate.et
  && days_fit (Iarray.length i.climate.rain) (Iarray.length i.climate.et) m

let[@def] rec o_all_areas (g : ground) (row : int) (n : int) =
  if 0 < n then o_is_area (o_ground_at g (row + (n - 1))) && o_all_areas g row (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] o_right (i : input) (a : answer) =
  match a with
  | Refused f -> o_refusal_right i f
  | Figures f -> good i && o_extent_right i f.extent && o_all_areas i.ground f.extent.row f.extent.height
    && (match f.dry, f.no_dry with Some d, None -> o_dry_right i d | None, Some l -> o_lacks_dry i l | _ -> false)
    && (match f.on, f.off, f.no_water with
        | Some a, Some b, None -> o_water_input i f.extent && o_water_right i true a && balanced i a && o_water_right i false b
          && balanced i b
        | None, None, Some l -> o_lacks_water i l
        | _ -> false)
