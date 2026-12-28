open Stages
open Parts
open Shared_whole
open Grounded_spec
module S = Source_spec
module O = Old_spec
let[@def] o_scene_of (i : input) : O.o_scene = O.o_scene_of (bare i)
let[@def] o_pixel (m : Land_spec.measure) (s : O.o_scene) (j : int) (r : int) (c : int) =
  if Land_spec.counts (O.o_code s j r c) then
    Arith.times (Land_spec.weight m (O.o_land_at s j r c)) (Earth.cm2 (s.ground : S.ground).frame r)
  else 0

let[@def] rec o_line (m : Land_spec.measure) (s : O.o_scene) (j : int) (r : int) (col : int) (n : int) =
  if 0 < n then o_line m s j r col (n - 1) + o_pixel m s j r (col + (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec o_lines (m : Land_spec.measure) (s : O.o_scene) (j : int) (row : int) (n : int) (col : int) (width : int) =
  if 0 < n then o_lines m s j row (n - 1) col width + o_line m s j (row + (n - 1)) col width else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] o_total (m : Land_spec.measure) (s : O.o_scene) (j : int) =
  o_lines m s j (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000

let[@def] o_class_ (s : O.o_scene) (j : int) (g : int) = o_total (Land_spec.Class g) s j

let[@def] o_is_year (y : Crops_spec.year) (s : O.o_scene) (j : int) =
  y.kharif = o_class_ s j 8 && y.other = o_class_ s j 9 && y.double = o_class_ s j 10 && y.triple = o_class_ s j 11
  && y.gap = o_class_ s j 0 && y.zone = o_total Land_spec.Land s j + o_class_ s j 0

let[@def] rec o_are_years (ys : Crops_spec.good list) (s : O.o_scene) (j : int) (m : int) =
  match ys with
  | [] -> m <= j
  | y :: rest -> j < m && o_is_year y s j && o_are_years rest s (j + 1) m

let[@def] o_kharif (s : O.o_scene) (j : int) =
  if o_class_ s j 0 = 0 && 0 < o_total Land_spec.Land s j then o_class_ s j 8 + o_class_ s j 10 + o_class_ s j 11 else -1

let[@def] rec o_kharif_sum (s : O.o_scene) (n : int) =
  if 0 < n then Balance_spec.plus (o_kharif_sum s (n - 1)) (o_kharif s (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] o_is_season (z : Drought_spec.season) (x : Season_spec.weather) (s : O.o_scene) (j : int) =
  z.onset = Season_spec.onset_of (Join_spec.cell x.onset j)
  && Iarray.length z.rain = 25 && Iarray.length z.normal = 25 && Iarray.length z.spi = 22
  && Iarray.length z.vci = 22 && Iarray.length z.mai = 22
  && Season_spec.weeks z.rain x.rain j 25 && Season_spec.weeks z.normal x.normal j 25
  && Season_spec.indices z.spi x j 22 && Season_spec.windows z.vci x.vci j 22 && Season_spec.windows z.mai x.mai j 22
  && z.sown = (if o_kharif s j < 0 then -1 else 8 * o_kharif s j) && z.usual = o_kharif_sum s 8

let[@def] o_is_drought (d : Season_join.drought) (x : Season_spec.weather) (s : O.o_scene) (j : int) =
  d.ok && o_is_season d.season x s j && Pixel_kernel.same d.labels (Season_spec.labels d.season)
  && Pixel_kernel.same d.windows (Season_spec.classes d.season) && d.dry_spell = Season_spec.spell d.season

let[@def] rec o_are_droughts (ds : Season_join.drought list) (x : Season_spec.weather) (s : O.o_scene) (j : int) (m : int) =
  match ds with
  | [] -> m <= j
  | d :: rest -> j < m && o_is_drought d x s j && o_are_droughts rest x s (j + 1) m

let[@def] o_day_in (s : O.o_scene) (wet : bool) (rain : int iarray) (j : int) (q : int) (d : int) =
  if Spec.at rain d < 0 || Spec.gaps rain d > 0 then -1
  else if o_total Land_spec.Land s j <= 0 then -1
  else
    Arith.over
      (o_total (Land_spec.Volume (wet, q, Join_spec.column (Spec.wetness (Spec.five rain d)), Spec.at rain d)) s j)
      (o_total Land_spec.Land s j)

let[@def] o_day (s : O.o_scene) (wet : bool) (rain : int iarray) (d : int) =
  let j = Join_spec.year_of d 0 in o_day_in s wet rain j (Join_spec.season_of d j) d

let[@def] rec o_holds_days (q : int iarray) (s : O.o_scene) (wet : bool) (rain : int iarray) (k : int) (m : int) =
  if 0 <= k && k < m then Join_spec.cell q k = o_day s wet rain (k + 5) && o_holds_days q s wet rain (k + 1) m else true
[@@decreases let k : int = k in let m : int = m in if 0 <= k && k < m then m - k else 0]

let[@def] rec o_are_gaps (l : int list) (s : O.o_scene) (j : int) (m : int) =
  match l with [] -> m <= j | a :: rest -> j < m && a = o_class_ s j 0 && o_are_gaps rest s (j + 1) m

let[@def] o_zone_of (s : O.o_scene) (j : int) = o_total Land_spec.Land s j + o_class_ s j 0
let[@def] rec o_land_fits (s : O.o_scene) (m : int) =
  if 0 < m then o_total Land_spec.Land s (m - 1) <= 2_000_000_000_000 && o_land_fits s (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

let[@def] o_water_input (i : input) (e : S.extent) =
  let s = o_scene_of i in let m = S.years_of i.covers in
  O.o_known_lines s e.row e.height e.col e.width && o_land_fits s m && S.good_rain i.climate.rain && S.good_et i.climate.et
  && S.days_fit (Iarray.length i.climate.rain) (Iarray.length i.climate.et) m

let[@def] o_lacks_dry (i : input) (l : S.no_dry) =
  match l with
  | Weather -> O.o_lacks_dry (bare i) l
  | Zone j -> 0 <= j && j < S.years_of i.covers && 100_000_000_000_000 < o_zone_of (o_scene_of i) j
let[@def] o_lacks_water (i : input) (l : S.no_water) =
  match l with
  | Land j -> 0 <= j && j < S.years_of i.covers && 2_000_000_000_000 < o_total Land_spec.Land (o_scene_of i) j
  | Days | Rain | Evaporation | No_soil _ | No_slope _ | Kinds _ -> O.o_lacks_water (bare i) l

let[@def] o_dry_right (i : input) (d : S.dry) =
  let s = o_scene_of i in let m = S.years_of i.covers in let x = i.climate.weather in
  Season_spec.good_weather x m && o_are_years d.years s 0 m
  && Crops_spec.all_right 0 (Crops_spec.largest 0 d.years) d.years d.crops && o_are_droughts d.drought x s 0 m

let[@def] o_water_right (i : input) (wet : bool) (w : S.water) =
  let s = o_scene_of i in let f = Iarray.length i.climate.et in let rain = i.climate.rain in
  Iarray.length w.daily_rain = 14 * f && Iarray.length w.runoff = 14 * f && Join_spec.holds_rain w.daily_rain rain 0 (14 * f)
  && o_holds_days w.runoff s wet rain 0 (14 * f) && o_are_gaps w.no_data s 0 (S.years_of i.covers)

let[@def] o_right (i : input) (a : answer) =
  match a with
  | Refused f -> refusal_right i f
  | Figures f -> S.good (bare i) && O.o_extent_right (bare i) f.extent
    && all_have (frame_of i.covers) f.extent.row f.extent.height
    && (match f.dry, f.no_dry with Some d, None -> o_dry_right i d | None, Some l -> o_lacks_dry i l | _ -> false)
    && (match f.on, f.off, f.no_water with
        | Some a, Some b, None -> o_water_input i f.extent && o_water_right i true a && S.balanced (bare i) a
          && o_water_right i false b && S.balanced (bare i) b
        | None, None, Some l -> o_lacks_water i l
        | _ -> false)
