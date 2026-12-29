(* What the contract says of one figure, with any areas for the rows: for the figures of [Source_kernel.run] by [answer_is],
   and for those of native/source/grounded. These follow from the contract alone, so they are lost when a part of it is. *)
open Stages
open Parts
open Shared_whole
open Source_spec

(* The figures of an answer are right with the areas of the input. *)
let (answer_is @ total) (i : input) (f : {f : figures | right i (Figures f)}) :
    {u : unit | let cm2 = ground_at i.ground in figures_right i cm2 f} = right_def i (Figures f)

let[@def] rec year_at (l : Crops_spec.good list) (j : int) : Crops_spec.good option =
  match l with [] -> None | y :: rest -> if j = 0 then Some y else year_at rest (j - 1)

let rec (year_in @ total) (l : Crops_spec.good list) (s : scene) (cm2 : (int -> int) @ total)
    (from : {n : int | 0 <= n && n <= 1_000})
    (m : {m : int | m <= 1_000 && are_years l s cm2 from m}) (j : {j : int | from <= j && j < m}) :
    {u : unit | match year_at l (j - from) with Some y -> is_year y s cm2 j | None -> false} =
  are_years_def l s cm2 from m; year_at_def l (j - from);
  match l with [] -> () | _ :: rest -> if j = from then () else year_in rest s cm2 (from + 1) m j

let rec (day_in @ total) (q : int iarray) (s : scene) (cm2 : (int -> int) @ total) (wet : bool) (rain : int iarray)
    (from : {n : int | 0 <= n})
    (m : {m : int | m <= 1_000_000 && holds_days q s cm2 wet rain from m}) (k : {k : int | from <= k && k < m}) :
    {u : unit | Join_spec.cell q k = day s cm2 wet rain (k + 5)} =
  holds_days_def q s cm2 wet rain from m; if k = from then () else day_in q s cm2 wet rain (from + 1) m k
[@@decreases let n : int = from in k - n]

let rec (area_in @ total) (g : ground) (row : int) (n : {n : int | all_areas g row n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | is_area ((ground_at g) (row + i))} =
  all_areas_def g row n; if i = n - 1 then () else area_in g row (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The areas of year [j]: each is the sum over all pixels of the plane whose centre is in the
   outline and whose own byte in the map of 2017 + j has the class. *)
let (year_figure @ total) (i : input) (cm2 : (int -> int) @ total) (f : figures) (d : dry)
    (j : {j : int | 0 <= j && j < years_of i.covers
  && figures_right i cm2 f && f.dry === Some d}) :
    {u : unit | match year_at d.years j with None -> false | Some y ->
      let s = scene_of i in let y : Crops_spec.year = y in is_year y s cm2 j
         && y.kharif = class_ s cm2 j 8 && y.other = class_ s cm2 j 9
      && y.double = class_ s cm2 j 10 && y.triple = class_ s cm2 j 11 && y.gap = class_ s cm2 j 0 && y.zone = zone_of s cm2 j} =
  (match year_at d.years j with None -> () | Some y -> is_year_def y (scene_of i) cm2 j; zone_of_def (scene_of i) cm2 j);
  figures_right_def i cm2 f; dry_right_def i cm2 d; Season_spec.good_weather_def i.climate.weather (years_of i.covers);
  year_in d.years (scene_of i) cm2 0 (years_of i.covers) j

(* {1 Runoff} *)

let rec (rain_in @ total) (r : int iarray) (rain : int iarray) (from : {n : int | 0 <= n})
    (m : {m : int | m <= 1_000_000 && Join_spec.holds_rain r rain from m}) (k : {k : int | from <= k && k < m}) :
    {u : unit | Join_spec.cell r k = Spec.at rain (k + 5)} =
  Join_spec.holds_rain_def r rain from m; if k = from then () else rain_in r rain (from + 1) m k
[@@decreases let n : int = from in k - n]

type day = {k : int | 0 <= k && k < 39_200}

(* Rain and runoff of day [k] from 1 July 2017 are of the same day. With [wet] rain on water runs off. *)
let (day_figure @ total) (i : input) (cm2 : (int -> int) @ total) (f : figures) (wet : bool) (w : water)
    (k : {k : day | k < 14 * Iarray.length i.climate.et && figures_right i cm2 f
      && (if wet then f.on === Some w else f.off === Some w)}) :
    {u : unit | Join_spec.cell w.runoff k = day (scene_of i) cm2 wet i.climate.rain (k + 5)
      && Join_spec.cell w.daily_rain k = Spec.at i.climate.rain (k + 5)} =
  figures_right_def i cm2 f; water_right_def i cm2 wet w; water_input_def i cm2 f.extent;
  days_fit_def (Iarray.length i.climate.rain) (Iarray.length i.climate.et) (years_of i.covers);
  day_in w.runoff (scene_of i) cm2 wet i.climate.rain 0 (14 * Iarray.length i.climate.et) k;
  rain_in w.daily_rain i.climate.rain 0 (14 * Iarray.length i.climate.et) k

let rec (known_in @ total) (s : scene) (r : int) (col : Source_laws.place) (n : {n : int | n <= 40_000
  && known_line s r col n}) (c : {c : int | 0 <= c && c < n}) :
    {u : unit | inside s r (col + c) = false || (soil_known s r (col + c) && slope_known s r (col + c))} =
  known_line_def s r col n; if c = n - 1 then () else known_in s r col (n - 1) c
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (known_rows_in @ total) (s : scene) (row : Source_laws.place) (n : {n : int | n <= 40_000}) (col : Source_laws.place)
    (width : {w : int | w <= 40_000 && known_lines s row n col w}) (i : {i : int | 0 <= i && i < n}) (c : {c : int | 0 <= c
      && c < width}) :
    {u : unit | inside s (row + i) (col + c) = false || (soil_known s (row + i) (col + c) && slope_known s (row + i) (col + c))} =
  known_lines_def s row n col width; if i = n - 1
    then known_in s (row + i) col width c else known_rows_in s row (n - 1) col width i c
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (land_in_year @ total) (s : scene) (cm2 : (int -> int) @ total) (m : {m : int | land_fits s cm2 m})
    (j : {j : int | 0 <= j && j < m}) :
    {u : unit | total Land_spec.Land s cm2 j <= 2_000_000_000_000} =
  land_fits_def s cm2 m; if j = m - 1 then () else land_in_year s cm2 (m - 1) j
[@@decreases let m : int = m in if 0 < m then m else 0]

(* Runoff is given only when each pixel inside, anywhere on the plane, has a known soil and slope, no year has more than
   200 km2 with data, and no day has rain above 2 m. *)
let (runoff_needs @ total) (i : input) (cm2 : (int -> int) @ total) (f : {f : figures | figures_right i cm2 f
  && (match f.no_water with None -> true | Some _ -> false)})
    (r : int) (c : int) (j : {j : int | 0 <= j && j < years_of i.covers}) (d : {d : int | 0 <= d
      && d < Iarray.length i.climate.rain}) :
    {u : unit | let s = scene_of i in (inside s r c = false || (soil_known s r c && slope_known s r c))
      && total Land_spec.Land s cm2 j <= 2_000_000_000_000 && Join_spec.cell i.climate.rain d <= 2_000_000
      && -1 <= Join_spec.cell i.climate.rain d && 14 * Iarray.length i.climate.et + 5 <= Iarray.length i.climate.rain
      && 14 * Iarray.length i.climate.et + 5 <= Join_spec.july (years_of i.covers) && Iarray.length i.climate.et <= 2_800} =
  let s = scene_of i in let e = f.extent in
  figures_right_def i cm2 f; water_input_def i cm2 e; land_in_year s cm2 (years_of i.covers) j; good_rain_def i.climate.rain;
  days_fit_def (Iarray.length i.climate.rain) (Iarray.length i.climate.et) (years_of i.covers);
  Source_meaning.within_at i.climate.rain (-1) 2_000_000 0 d; extent_right_def i e; inside_def s r c;
  if r < e.row || e.row + e.height <= r || c < e.col || e.col + e.width <= c then Source_laws.all_counted i e r c
  else known_rows_in s e.row e.height e.col e.width (r - e.row) (c - e.col)

(* {1 The balance}  Fortnight [p] has days 14 p to 14 p + 13 from 1 July 2017. *)

let[@def] rec period_at (l : Balance_spec.period list) (p : int) : Balance_spec.period option =
  match l with [] -> None | a :: rest -> if p = 0 then Some a else period_at rest (p - 1)

(* What is stored after the first [n] fortnights: the sum of their changes. *)
let[@def] rec stored (l : Balance_spec.period list) (n : int) =
  match l with [] -> 0 | a :: rest -> if 0 < n then a.change + stored rest (n - 1) else 0
let[@def] rec all_known (l : Balance_spec.period list) (n : int) =
  match l with [] -> true | a :: rest -> if 0 < n then a.known && all_known rest (n - 1) else true

(* The periods from fortnight [from] on, after a storage of [w]. *)
let[@def] periods_from (r : int iarray) (q : int iarray) (et : int iarray) (f : int) (from : int) (ok : bool) (w : int) :
    Balance_spec.period list =
  if 0 <= f && f <= 2_800 && 0 <= from && from <= 2_800 then
    let n : Balance_spec.days = 14 * f in let a : Balance_spec.days = 14 * from in Balance_spec.periods r q et n 14 a from ok w
  else []

let rec (periods_at @ total) (r : int iarray) (q : int iarray) (et : int iarray) (f : {f : int | 0 <= f && f <= 2_800})
    (from : {k : int | 0 <= k && k <= f}) (ok : bool) (w : int) (p : {p : int | from <= p && p < f}) :
    {u : unit | let l = periods_from r q et f from ok w in
      match period_at l (p - from) with
      | None -> false
      | Some x -> x.first = 14 * p && x.days = 14 && x.rain = Balance_spec.total r (14 * p) 14
        && x.runoff = Balance_spec.total q (14 * p) 14
        && x.et = Balance_spec.at_period et p && x.known = (0 <= x.rain && 0 <= x.runoff && 0 <= x.et)
        && x.change = (if x.known then x.rain - x.runoff - x.et else 0)
        && x.storage_known = (ok && all_known l (p - from + 1))
        && x.storage = (if x.storage_known then w + stored l (p - from + 1) else 0)} =
  let a : Balance_spec.days = 14 * from in let n : Balance_spec.days = 14 * f in
  let l = periods_from r q et f from ok w in periods_from_def r q et f from ok w;
  Balance_spec.periods_def r q et n 14 a from ok w; period_at_def l (p - from); stored_def l (p - from + 1);
    all_known_def l (p - from + 1);
  Balance_spec.period_def r q et n 14 a from ok w; Balance_spec.length_from_def n 14 a;
  Balance_spec.no_gap_def (Balance_spec.total r a 14) (Balance_spec.total q a 14) (Balance_spec.at_period et from);
  let x = Balance_spec.period r q et n 14 a from ok w in
  periods_from_def r q et f (from + 1) x.storage_known x.storage;
  match l with
  | [] -> ()
  | _ :: rest ->
    if p = from then begin stored_def rest 0; all_known_def rest 0 end
    else periods_at r q et f (from + 1) x.storage_known x.storage p
[@@decreases let k : int = from in p - k]

let rec (same_at @ total) (l : Balance_spec.period list) (k : {k : Balance_spec.period list | same_periods l k}) (p : int) :
    {u : unit | stored l p = stored k p && all_known l p = all_known k p
      && (match period_at l p, period_at k p with Some a, Some b -> same_period a b | None, None -> true | _ -> false)} =
  same_periods_def l k; period_at_def l p; period_at_def k p; stored_def l p; stored_def k p; all_known_def l p; all_known_def k p;
  match l with
  | [] -> ()
  | a :: l -> (match k with [] -> () | b :: k -> same_period_def a b; same_at l k (p - 1))

(* The rain of [n] days from day [d] after 26 June 2017 on, missing when a day is. *)
let[@def] rec rain_of (rain : int iarray) (d : int) (n : int) =
  if 0 < n then Balance_spec.plus (rain_of rain d (n - 1)) (Spec.at rain (d + (n - 1))) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (rain_total @ total) (i : input) (cm2 : (int -> int) @ total) (f : figures) (wet : bool) (w : water)
    (a : {a : day | a <= 14 * Iarray.length i.climate.et && figures_right i cm2 f
      && (if wet then f.on === Some w else f.off === Some w)})
    (n : {n : int | 0 <= n && a + n <= 14 * Iarray.length i.climate.et && n <= 14 && a + n <= 39_200}) :
    {u : unit | Balance_spec.total w.daily_rain a n = rain_of i.climate.rain (a + 5) n} =
  Balance_spec.total_def w.daily_rain a n; rain_of_def i.climate.rain (a + 5) n;
  if n = 0 then () else begin
    let k = a + (n - 1) in
    rain_total i cm2 f wet w a (n - 1); day_figure i cm2 f wet w k;
    Balance_spec.at_def w.daily_rain k; Join_spec.cell_def w.daily_rain k; Spec.at_def i.climate.rain (k + 5);
    Spec.read_def i.climate.rain 0 2_000_000 (-1) (k + 5)
  end
[@@decreases let n : int = n in n]

(* The rain is that of the input, the runoff the sum of the days that are given, and the storage the sum of all changes up to
   the fortnight. *)
let (fortnight_figure @ total) (i : input) (cm2 : (int -> int) @ total) (f : figures) (wet : bool) (w : water)
    (p : {p : int | 0 <= p && p < Iarray.length i.climate.et && p < 2_800 && figures_right i cm2 f
      && (if wet then f.on === Some w else f.off === Some w)}) :
    {u : unit | match period_at w.periods p with
      | None -> false
      | Some x -> x.first = 14 * p && x.days = 14 && x.rain = rain_of i.climate.rain (14 * p + 5) 14
        && x.runoff = Balance_spec.total w.runoff (14 * p) 14 && x.et = Join_spec.cell i.climate.et p && -1 <= x.et
        && x.known = (0 <= x.rain && 0 <= x.runoff && 0 <= x.et) && x.change = (if x.known then x.rain - x.runoff - x.et else 0)
        && x.storage_known = all_known w.periods (p + 1) && x.storage = (if x.storage_known
            then stored w.periods (p + 1) else 0)} =
  let et = i.climate.et in let n = Iarray.length et in
  figures_right_def i cm2 f; water_input_def i cm2 f.extent; days_fit_def (Iarray.length i.climate.rain) n (years_of i.covers);
  balanced_def i w; Join_spec.fortnights_def w.daily_rain w.runoff et n;
  let l = Join_spec.fortnights w.daily_rain w.runoff et n in
  good_et_def et; Source_meaning.within_at et (-1) 1_000_000_000 0 p; Balance_spec.at_period_def et p; Join_spec.cell_def et p;
  periods_from_def w.daily_rain w.runoff et n 0 true 0; periods_at w.daily_rain w.runoff et n 0 true 0 p; same_at w.periods l p;
    same_at w.periods l (p + 1); rain_total i cm2 f wet w (14 * p) 14;
  match period_at w.periods p, period_at l p with Some a, Some b -> same_period_def a b | _ -> ()

(* {1 Drought} *)

let[@def] rec drought_at (l : Season_join.drought list) (j : int) : Season_join.drought option =
  match l with [] -> None | d :: rest -> if j = 0 then Some d else drought_at rest (j - 1)
let rec (drought_in @ total) (l : Season_join.drought list) (x : Season_spec.weather) (s : scene) (cm2 : (int -> int) @ total)
    (from : {n : int | 0 <= n
  && n <= 1_000})
    (m : {m : int | m <= 1_000 && are_droughts l x s cm2 from m}) (j : {j : int | from <= j && j < m}) :
    {u : unit | match drought_at l (j - from) with Some d -> is_drought d x s cm2 j | None -> false} =
  are_droughts_def l x s cm2 from m; drought_at_def l (j - from);
  match l with [] -> () | _ :: rest -> if j = from then () else drought_in rest x s cm2 (from + 1) m j

let rec (week_in @ total) (z : int iarray) (all : int iarray) (j : {j : int | 0 <= j && j < 80}) (n : {n : int | n <= 25
  && Season_spec.weeks z all j n})
    (w : {w : int | 0 <= w && w < n}) : {u : unit | Join_spec.cell z w = Join_spec.cell all (52 * j + 18 + w)} =
  Season_spec.weeks_def z all j n; if w = n - 1 then () else week_in z all j (n - 1) w
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (window_in @ total) (z : int iarray) (all : int iarray) (j : {j : int | 0 <= j && j < 80}) (n : {n : int | n <= 22
  && Season_spec.windows z all j n})
    (w : {w : int | 0 <= w && w < n}) : {u : unit | Join_spec.cell z w = Join_spec.cell all (22 * j + w)} =
  Season_spec.windows_def z all j n; if w = n - 1 then () else window_in z all j (n - 1) w
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (index_in @ total) (z : int iarray) (x : Season_spec.weather) (j : {j : int | 0 <= j && j < 80})
    (n : {n : int | n <= 22 && Season_spec.indices z x j n}) (w : {w : int | 0 <= w && w < n}) :
    {u : unit | Join_spec.cell z w = (if Join_spec.cell x.spi_known (22 * j + w) = 1
      then Season_spec.milli (Join_spec.cell x.spi (22 * j + w))
      else -1_000_000)} =
  Season_spec.indices_def z x j n; if w = n - 1 then () else index_in z x j (n - 1) w
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Each number that the drought of year [j] is worked out from, by its place in the weather of the input. Week [w] of a
   season is standard week 19 + w, which has place 18 + w among the 52 of its year. The areas are those
   of the common land of season [j], sown in July to October. *)
let (season_figure @ total) (i : input) (cm2 : (int -> int) @ total) (f : figures) (d : dry)
    (j : {j : int | 0 <= j && j < years_of i.covers
      && figures_right i cm2 f && f.dry === Some d}) (w : {w : int | 0 <= w && w < 25}) :
    {u : unit | let x = i.climate.weather in let s = scene_of i in
      match drought_at d.drought j with
      | None -> false
      | Some d ->
        let z : Drought_spec.season = d.season in
        d.ok && z.onset = Season_spec.onset_of (Join_spec.cell x.onset j)
        && Join_spec.cell z.rain w = Join_spec.cell x.rain (52 * j + 18 + w)
          && Join_spec.cell z.normal w = Join_spec.cell x.normal (52 * j + 18 + w)
        && (22 <= w || (Join_spec.cell z.vci w = Join_spec.cell x.vci (22 * j + w)
          && Join_spec.cell z.mai w = Join_spec.cell x.mai (22 * j + w)
          && Join_spec.cell z.spi w = (if Join_spec.cell x.spi_known (22 * j + w) = 1
            then Season_spec.milli (Join_spec.cell x.spi (22 * j + w))
             else -1_000_000)))
        && z.sown = sown_area s cm2 j && z.usual = usual_area s cm2 j && 8 <= years_of i.covers} =
  let x = i.climate.weather in let s = scene_of i in let m = years_of i.covers in
  figures_right_def i cm2 f; dry_right_def i cm2 d; Season_spec.good_weather_def x m; drought_in d.drought x s cm2 0 m j;
  match drought_at d.drought j with
  | None -> ()
  | Some d ->
    let z : Drought_spec.season = d.season in
    is_drought_def d x s cm2 j; is_season_def z x s cm2 j; week_in z.rain x.rain j 25 w; week_in z.normal x.normal j 25 w;
    if w < 22 then begin window_in z.vci x.vci j 22 w; window_in z.mai x.mai j 22 w; index_in z.spi x j 22 w end else ()

let[@def] rec compared_at (l : Pixel_spec.compared list) (j : int) : Pixel_spec.compared option =
  match l with [] -> None | a :: rest -> if j = 0 then Some a else compared_at rest (j - 1)
let rec (compared_in @ total) (l : Pixel_spec.compared list) (s : scene) (cm2 : (int -> int) @ total) (from : {n : int | 0 <= n && n <= 1_000})
    (m : {m : int | m <= 1_000 && are_compared l s cm2 from m}) (j : {j : int | from <= j && j < m}) :
    {u : unit | match compared_at l (j - from) with Some a -> is_compared a s cm2 j | None -> false} =
  are_compared_def l s cm2 from m; compared_at_def l (j - from);
  match l with [] -> () | _ :: rest -> if j = from then () else compared_in rest s cm2 (from + 1) m j

(* Each season has the area of its common land, all land of its year, and the areas of both sides of the comparison: 8 times the
   sum over the places compared with a crop in kharif in year [j], and the sum of the same over the eight years. Both are missing
   exactly when nothing is compared. *)
let (compared_figure @ total) (i : input) (cm2 : (int -> int) @ total) (f : figures) (d : dry)
    (j : {j : int | 0 <= j && j < years_of i.covers && figures_right i cm2 f && f.dry === Some d}) :
    {u : unit | let s = scene_of i in match drought_at d.drought j, compared_at d.compared j with
      | Some x, Some a ->
        let z : Drought_spec.season = x.season in
        let sown k = (let at = Sown_meaning.sown_places s j k in Shared_sums.sum times at cm2) in
        (let at = Sown_meaning.all_places s j in a.common = Shared_sums.sum times at cm2)
        && a.land_ = zone_of s cm2 j && 0 <= a.common && a.common <= a.land_ && 0 <= sown j && sown j <= a.common
        && z.sown = (if a.common = 0 then -1 else 8 * sown j)
        && z.usual = (if a.common = 0 then -1 else sown 0 + sown 1 + sown 2 + sown 3 + sown 4 + sown 5 + sown 6 + sown 7)
      | _ -> false} =
  let x = i.climate.weather in let s = scene_of i in let m = years_of i.covers in
  figures_right_def i cm2 f; dry_right_def i cm2 d; Season_spec.good_weather_def x m; drought_in d.drought x s cm2 0 m j;
  compared_in d.compared s cm2 0 m j; Sown_meaning.common_area s cm2 j; Sown_meaning.eight_years s cm2 j;
  Sown_meaning.sown_of s cm2 j j; Sown_meaning.sown_of s cm2 j 0; Sown_meaning.sown_of s cm2 j 1; Sown_meaning.sown_of s cm2 j 2;
  Sown_meaning.sown_of s cm2 j 3; Sown_meaning.sown_of s cm2 j 4; Sown_meaning.sown_of s cm2 j 5; Sown_meaning.sown_of s cm2 j 6;
  Sown_meaning.sown_of s cm2 j 7; sown_area_def s cm2 j; usual_area_def s cm2 j;
  match drought_at d.drought j, compared_at d.compared j with
  | Some d, Some a -> is_drought_def d x s cm2 j; is_season_def d.season x s cm2 j; is_compared_def a s cm2 j
  | _ -> ()

(* {1 The whole answer} *)

(* Figures are given only for one watershed, one grid and the years from 2017, and with an area for
   the row of every pixel inside. *)
let (belongs_together @ total) (i : input) (f : {f : figures | right i (Figures f)}) (r : int) (c : int) :
    {u : unit | same_name i.name i.climate.name && years_from i.covers 2017 && all_whole i.covers
      && (match i.covers with [] -> false | t :: _ -> one_frame i.covers i.ground.frame t.raster.across t.raster.down)
      && (Outline_spec.belongs (scene_of i).grid (scene_of i).region r c = false || is_area ((ground_at i.ground) r))} =
  let cm2 = ground_at i.ground in right_def i (Figures f); figures_right_def i cm2 f;
  good_def i; holds_def Names i; holds_def Years i; holds_def Frames i; holds_def Bytes i;
  let e = f.extent in extent_right_def i e;
  if r < e.row || e.row + e.height <= r || c < e.col || e.col + e.width <= c then Source_laws.all_counted i e r c
  else area_in i.ground e.row e.height (r - e.row)

(* The extent is the smallest one: without its first or last row or column it leaves out a corner. *)
let (extent_is @ total) (i : input) (cm2 : (int -> int) @ total) (f : {f : figures | figures_right i cm2 f}) :
    {u : unit | let e = f.extent in let s = scene_of i in let ps = Outline_answer.corners s.region in
      let framed row col height width = Outline_answer.all_framed s.grid row col height width ps in
      framed e.row e.col e.height e.width
      && (match ps with
          | [] -> e.height = 0 && e.width = 0
          | _ :: _ -> framed (e.row + 1) e.col (e.height - 1) e.width = false && framed e.row e.col (e.height - 1) e.width = false
            && framed e.row (e.col + 1) e.height (e.width - 1) = false && framed e.row e.col e.height (e.width - 1) = false)} =
  let e = f.extent in let s = scene_of i in
  figures_right_def i cm2 f; extent_right_def i e;
  Outline_answer.smallest_def s.grid s.region { row = e.row; col = e.col; height = e.height; width = e.width; rows = [] }

(* Each part is given or has a reason that is true. *)
let (given_or_not @ total) (i : input) (cm2 : (int -> int) @ total) (f : {f : figures | figures_right i cm2 f}) :
    {u : unit | (match f.dry, f.no_dry with
      | None, Some Weather -> Season_spec.good_weather i.climate.weather (years_of i.covers) = false
      | None, Some (Zone j) -> 0 <= j && j < years_of i.covers && 100_000_000_000_000 < zone_of (scene_of i) cm2 j
      | Some _, None -> true
      | _ -> false)
      && (match f.on, f.off, f.no_water with Some _, Some _, None -> true | None, None, Some l -> lacks_water i cm2 l
          | _ -> false)} =
  figures_right_def i cm2 f; match f.no_dry with Some l -> lacks_dry_def i cm2 l | None -> ()

let[@def] rec spot_at (l : spot list) (n : int) : spot option =
  match l with [] -> None | p :: rest -> if n = 0 then Some p else spot_at rest (n - 1)

let (order @ total) (a : Land_spec.land_) (b : Land_spec.land_) (c : Land_spec.land_) :
    {u : unit | (Land_tree.before a b && Land_tree.before b c) = false || Land_tree.before a c} =
  Land_tree.before_def a b; Land_tree.before_def b c; Land_tree.before_def a c

(* The reason that there are too many kinds of land has more than 1,000,000 places, all inside and no two with the same land. *)
let rec (first_before @ total) (s : scene) (m : int) (p : spot) (l : {l : spot list | kinds s m (p :: l)}) (n : {n : int
  | 0 <= n}) :
    {u : unit | match spot_at l n with None -> true | Some q -> Land_tree.before (land_of s p) (land_of s q)
      && inside s q.r q.c && 0 <= q.year && q.year < m} =
  kinds_def s m (p :: l); spot_at_def l n;
  match l with
  | [] -> ()
  | q :: rest ->
    kinds_def s m l;
    if n = 0 then () else begin
      first_before s m q rest (n - 1);
      match spot_at rest (n - 1) with None -> () | Some x -> order (land_of s p) (land_of s q) (land_of s x)
    end
let rec (other_land @ total) (s : scene) (m : int) (l : {l : spot list | kinds s m l}) (a : {a : int | 0 <= a}) (b : {b : int
  | a < b}) :
    {u : unit | match spot_at l a, spot_at l b with
      | Some p, Some q -> let x = land_of s p in let y = land_of s q in x.kind <> y.kind || x.soil <> y.soil
        || x.gradient <> y.gradient
      | _ -> true} =
  spot_at_def l a; spot_at_def l b; kinds_def s m l;
  match l with
  | [] -> ()
  | p :: rest ->
    if a = 0 then begin first_before s m p rest (b - 1);
      match spot_at rest (b - 1) with None -> () | Some q -> Land_tree.before_def (land_of s p) (land_of s q) end
    else other_land s m rest (a - 1) (b - 1)
let rec (longer_is @ total) (l : spot list) (n : {n : int | 0 <= n && longer l n}) (a : {a : int | 0 <= a && a <= n}) :
    {u : unit | match spot_at l a with Some _ -> true | None -> false} =
  longer_def l n; spot_at_def l a;
  match l with [] -> () | _ :: rest -> if a = 0 then () else longer_is rest (n - 1) (a - 1)
