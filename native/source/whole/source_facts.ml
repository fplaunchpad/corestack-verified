(* What the contract of [Source_kernel.run] says of one figure. These follow from [right] alone, so
   they are lost when a part of the contract is. *)
open Stages
open Parts
open Shared_whole
open Source_spec

let[@def] rec year_at (l : Crops_spec.good list) (j : int) : Crops_spec.good option =
  match l with [] -> None | y :: rest -> if j = 0 then Some y else year_at rest (j - 1)

let rec (year_in @ total) (l : Crops_spec.good list) (s : scene) (from : {n : int | 0 <= n && n <= 1_000})
    (m : {m : int | m <= 1_000 && are_years l s from m}) (j : {j : int | from <= j && j < m}) :
    {u : unit | match year_at l (j - from) with Some y -> is_year y s j | None -> false} =
  are_years_def l s from m; year_at_def l (j - from);
  match l with [] -> () | _ :: rest -> if j = from then () else year_in rest s (from + 1) m j

let rec (day_in @ total) (q : int iarray) (s : scene) (wet : bool) (rain : int iarray) (from : {n : int | 0 <= n})
    (m : {m : int | m <= 1_000_000 && holds_days q s wet rain from m}) (k : {k : int | from <= k && k < m}) :
    {u : unit | Join_spec.cell q k = day s wet rain (k + 5)} =
  holds_days_def q s wet rain from m; if k = from then () else day_in q s wet rain (from + 1) m k
[@@decreases let n : int = from in k - n]

let rec (area_in @ total) (g : ground) (row : int) (n : {n : int | all_areas g row n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | is_area (ground_at g (row + i))} =
  all_areas_def g row n; if i = n - 1 then () else area_in g row (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The areas of year [j]: each is the sum over all pixels of the plane whose centre is in the
   outline and whose own byte in the map of 2017 + j has the class. *)
let (year_figure @ total) (i : input) (f : figures) (d : dry) (j : {j : int | 0 <= j && j < years_of i.covers
  && right i (Figures f) && f.dry === Some d}) :
    {u : unit | match year_at d.years j with Some y -> is_year y (scene_of i) j | None -> false} =
  right_def i (Figures f); dry_right_def i d; Season_spec.good_weather_def i.climate.weather (years_of i.covers);
  year_in d.years (scene_of i) 0 (years_of i.covers) j

(* The runoff of day [k] from 1 July 2017. *)
let (day_figure @ total) (i : input) (f : figures) (w : water)
    (k : {k : int | 0 <= k && k < 14 * Iarray.length i.climate.et && Iarray.length i.climate.et <= 2_800 && right i (Figures f)
      && f.on === Some w}) :
    {u : unit | Join_spec.cell w.runoff k = day (scene_of i) true i.climate.rain (k + 5)} =
  right_def i (Figures f); water_right_def i true w;
    day_in w.runoff (scene_of i) true i.climate.rain 0 (14 * Iarray.length i.climate.et) k

(* Figures are given only for one watershed, one grid and the years from 2017, and with an area for
   the row of every pixel inside. *)
let (belongs_together @ total) (i : input) (f : {f : figures | right i (Figures f)}) (r : int) (c : int) :
    {u : unit | same_name i.name i.climate.name && years_from i.covers 2017 && all_whole i.covers
      && (match i.covers with [] -> false | t :: _ -> one_frame i.covers i.ground.frame t.raster.across t.raster.down)
      && (Outline_spec.belongs (scene_of i).grid (scene_of i).region r c = false || is_area (ground_at i.ground r))} =
  right_def i (Figures f); good_def i; holds_def Names i; holds_def Years i; holds_def Frames i; holds_def Bytes i;
  let e = f.extent in extent_right_def i e;
  if r < e.row || e.row + e.height <= r || c < e.col || e.col + e.width <= c then Source_laws.all_counted i e r c
  else area_in i.ground e.row e.height (r - e.row)
