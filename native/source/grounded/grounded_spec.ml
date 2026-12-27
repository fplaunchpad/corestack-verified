(* From the numbers of the files to crops, drought, runoff and water balance of one watershed, without ground
   areas in the input. Specification.

   The definitions of [Source_spec] for pixels, seasons and refusals are used as they are. Those that sum over
   pixels are written again: a pixel weighs [Earth.cm2] of its row, which is worked out from the frame of the maps. *)
open Stages
open Parts
open Shared_whole
module S = Source_spec

(* {1 What is given}  As in [Source_spec], without the ground areas. *)

type input = {
  name : string;
  outline : S.outline;
  covers : S.cover list;
  soil : sheet;
  slope : sheet;
  bins : S.bins;
  climate : S.climate;
}

(* The grid of the maps. When there is no map the input is refused, so then it can be any grid. *)
let[@def] frame_of (l : S.cover list) : frame =
  match l with
  | t :: _ -> t.frame
  | [] -> { left = Fraction (0, 1); top = Fraction (0, 1); wide = Fraction (1, 1); high = Fraction (1, 1) }

let[@def] with_ground (i : input) (g : S.ground) : S.input =
  { name = i.name; outline = i.outline; covers = i.covers; soil = i.soil; slope = i.slope; bins = i.bins; ground = g;
    climate = i.climate }

let no_area : int iarray = [: :]

(* The input for the definitions of [Source_spec] that use no area. It has none. *)
let[@def] bare (i : input) : S.input = with_ground i { frame = frame_of i.covers; first = 0; cm2 = no_area }
let[@def] scene (i : input) : S.scene = S.scene_of (bare i)

(* {1 Sums over all pixels} *)

(* What a pixel counts: its weight under [m] times its area, and 0 when it is outside or has no data for [m]. *)
let[@def] pixel (m : Land_spec.measure) (s : S.scene) (j : int) (r : int) (c : int) =
  if Land_spec.counts (S.code s j r c) then
    Arith.times (Land_spec.weight m (S.land_at s j r c)) (Earth.cm2 (s.ground : S.ground).frame r)
  else 0

let[@def] rec line (m : Land_spec.measure) (s : S.scene) (j : int) (r : int) (col : int) (n : int) =
  if 0 < n then line m s j r col (n - 1) + pixel m s j r (col + (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec lines (m : Land_spec.measure) (s : S.scene) (j : int) (row : int) (n : int) (col : int) (width : int) =
  if 0 < n then lines m s j row (n - 1) col width + line m s j (row + (n - 1)) col width else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] total (m : Land_spec.measure) (s : S.scene) (j : int) =
  lines m s j (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000

let[@def] class_ (s : S.scene) (j : int) (g : int) = total (Land_spec.Class g) s j

(* {1 Crops} *)

let[@def] is_year (y : Crops_spec.year) (s : S.scene) (j : int) =
  y.kharif = class_ s j 8 && y.other = class_ s j 9 && y.double = class_ s j 10 && y.triple = class_ s j 11
  && y.gap = class_ s j 0 && y.zone = total Land_spec.Land s j + class_ s j 0

let[@def] rec are_years (ys : Crops_spec.good list) (s : S.scene) (j : int) (m : int) =
  match ys with
  | [] -> m <= j
  | y :: rest -> j < m && is_year y s j && are_years rest s (j + 1) m

(* {1 Drought} *)

let[@def] kharif (s : S.scene) (j : int) =
  if class_ s j 0 = 0 && 0 < total Land_spec.Land s j then class_ s j 8 + class_ s j 10 + class_ s j 11 else -1

let[@def] rec kharif_sum (s : S.scene) (n : int) =
  if 0 < n then Balance_spec.plus (kharif_sum s (n - 1)) (kharif s (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] is_season (z : Drought_spec.season) (x : Season_spec.weather) (s : S.scene) (j : int) =
  z.onset = Season_spec.onset_of (Join_spec.cell x.onset j)
  && Iarray.length z.rain = 25 && Iarray.length z.normal = 25 && Iarray.length z.spi = 22
  && Iarray.length z.vci = 22 && Iarray.length z.mai = 22
  && Season_spec.weeks z.rain x.rain j 25 && Season_spec.weeks z.normal x.normal j 25
  && Season_spec.indices z.spi x j 22 && Season_spec.windows z.vci x.vci j 22 && Season_spec.windows z.mai x.mai j 22
  && z.sown = (if kharif s j < 0 then -1 else 8 * kharif s j) && z.usual = kharif_sum s 8

let[@def] is_drought (d : Season_join.drought) (x : Season_spec.weather) (s : S.scene) (j : int) =
  d.ok && is_season d.season x s j && Pixel_kernel.same d.labels (Season_spec.labels d.season)
  && Pixel_kernel.same d.windows (Season_spec.classes d.season) && d.dry_spell = Season_spec.spell d.season

let[@def] rec are_droughts (ds : Season_join.drought list) (x : Season_spec.weather) (s : S.scene) (j : int) (m : int) =
  match ds with
  | [] -> m <= j
  | d :: rest -> j < m && is_drought d x s j && are_droughts rest x s (j + 1) m

(* {1 Runoff} *)

let[@def] day_in (s : S.scene) (wet : bool) (rain : int iarray) (j : int) (q : int) (d : int) =
  if Spec.at rain d < 0 || Spec.gaps rain d > 0 then -1
  else if total Land_spec.Land s j <= 0 then -1
  else
    Arith.over
      (total (Land_spec.Volume (wet, q, Join_spec.column (Spec.wetness (Spec.five rain d)), Spec.at rain d)) s j)
      (total Land_spec.Land s j)

let[@def] day (s : S.scene) (wet : bool) (rain : int iarray) (d : int) =
  let j = Join_spec.year_of d 0 in day_in s wet rain j (Join_spec.season_of d j) d

let[@def] rec holds_days (q : int iarray) (s : S.scene) (wet : bool) (rain : int iarray) (k : int) (m : int) =
  if 0 <= k && k < m then Join_spec.cell q k = day s wet rain (k + 5) && holds_days q s wet rain (k + 1) m else true
[@@decreases let k : int = k in let m : int = m in if 0 <= k && k < m then m - k else 0]

let[@def] rec are_gaps (l : int list) (s : S.scene) (j : int) (m : int) =
  match l with [] -> m <= j | a :: rest -> j < m && a = class_ s j 0 && are_gaps rest s (j + 1) m

(* {1 What the figures need} *)

let[@def] zone_of (s : S.scene) (j : int) = total Land_spec.Land s j + class_ s j 0
let[@def] rec land_fits (s : S.scene) (m : int) =
  if 0 < m then total Land_spec.Land s (m - 1) <= 2_000_000_000_000 && land_fits s (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

let[@def] water_input (i : input) (e : S.extent) =
  let s = scene i in let m = S.years_of i.covers in
  S.known_lines s e.row e.height e.col e.width && land_fits s m && S.good_rain i.climate.rain && S.good_et i.climate.et
  && S.days_fit (Iarray.length i.climate.rain) (Iarray.length i.climate.et) m

(* The other reasons are those of [Source_spec] and use no area. *)
let[@def] lacks_dry (i : input) (l : S.no_dry) =
  match l with
  | Weather -> S.lacks_dry (bare i) l
  | Zone j -> 0 <= j && j < S.years_of i.covers && 100_000_000_000_000 < zone_of (scene i) j
let[@def] lacks_water (i : input) (l : S.no_water) =
  match l with
  | Land j -> 0 <= j && j < S.years_of i.covers && 2_000_000_000_000 < total Land_spec.Land (scene i) j
  | Days | Rain | Evaporation | No_soil _ | No_slope _ | Kinds _ -> S.lacks_water (bare i) l

(* {1 The answer} *)

type refusal =
  | Not of S.condition                              (* of [Source_spec] *)
  | No_window of Outline_answer.answer
  | No_area of Outline_answer.window * Earth.lack   (* a row of the outline has pixels without an area, and why *)

type answer = Refused of refusal | Figures of S.figures

let[@def] refusal_right (i : input) (f : refusal) =
  let s = scene i in
  match f with
  | Not c -> S.holds c (bare i) = false
  | No_window a -> Outline_answer.right s.grid s.region a && (match a with Outline _ -> false | _ -> true)
  | No_area (w, l) -> S.good (bare i) && Outline_answer.window_right s.grid s.region w
    && Outline_answer.smallest s.grid s.region w
    && Earth.lacks (frame_of i.covers) w.row w.height l

let[@def] dry_right (i : input) (d : S.dry) =
  let s = scene i in let m = S.years_of i.covers in let x = i.climate.weather in
  Season_spec.good_weather x m && are_years d.years s 0 m
  && Crops_spec.all_right 0 (Crops_spec.largest 0 d.years) d.years d.crops && are_droughts d.drought x s 0 m

let[@def] water_right (i : input) (wet : bool) (w : S.water) =
  let s = scene i in let f = Iarray.length i.climate.et in let rain = i.climate.rain in
  Iarray.length w.daily_rain = 14 * f && Iarray.length w.runoff = 14 * f && Join_spec.holds_rain w.daily_rain rain 0 (14 * f)
  && holds_days w.runoff s wet rain 0 (14 * f) && are_gaps w.no_data s 0 (S.years_of i.covers)

(* Each of the [n] rows from row [row] on has an area. *)
let[@def] rec all_have (f : frame) (row : int) (n : int) = if 0 < n then Earth.has f (row + (n - 1))
    && all_have f row (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The whole contract. *)
let[@def] right (i : input) (a : answer) =
  match a with
  | Refused f -> refusal_right i f
  | Figures f -> S.good (bare i) && S.extent_right (bare i) f.extent
    && all_have (frame_of i.covers) f.extent.row f.extent.height
    && (match f.dry, f.no_dry with Some d, None -> dry_right i d | None, Some l -> lacks_dry i l | _ -> false)
    && (match f.on, f.off, f.no_water with
        | Some a, Some b, None -> water_input i f.extent && water_right i true a && S.balanced (bare i) a
          && water_right i false b && S.balanced (bare i) b
        | None, None, Some l -> lacks_water i l
        | _ -> false)
