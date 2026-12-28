(* The cropping intensity (section 12), said on the codes of all maps. *)
open Bigint
open Area_spec
open Figures_spec
open Laws
open Order
open Weigh
open Maps

(* {1 In other words} *)

let[@def] land_cover (code : t) : bool = 0Z < code && code < 14Z
(* 8 and 9 give one season, 10 gives two and 11 three. *)
let[@def] crops_in (code : t) : t = if code < 8Z || 11Z < code then 0Z else if code < 10Z then 1Z else code - 8Z
(* The number of maps with a crop in the pixel. *)
let[@def] rec crop_years (maps : raster list) (p : pixel) : t =
  match maps with [] -> 0Z | m :: later -> (if 0Z < crops_in (value_of m p) then 1Z else 0Z) + crop_years later p

let[@def] rec covered (m : raster) (l : pixel list) : fraction =
  match l with [] -> { n = 0Z; d = 1Z } | p :: later -> if land_cover (value_of m p) then plus p.inside_it (covered m later) else covered m later
let[@def] used (gap : gap) (m : raster) (p : pixel) : bool = match gap with Zero -> true | Known -> land_cover (value_of m p)
let[@def] rec cropped (gap : gap) (m : raster) (maps : raster list) (l : pixel list) : fraction =
  match l with
  | [] -> { n = 0Z; d = 1Z }
  | p :: later -> if used gap m p && 0Z < crop_years maps p then plus p.inside_it (cropped gap m maps later) else cropped gap m maps later
let[@def] rec season_sum (m : raster) (l : pixel list) : fraction =
  match l with [] -> { n = 0Z; d = 1Z } | p :: later -> plus (times_of (crops_in (value_of m p)) p.inside_it) (season_sum m later)

(* The maps have the size of the grid [g] and lie on it. *)
let[@def] rec fit (g : grid) (maps : raster list) : bool =
  match maps with [] -> true | m :: later -> has_pixels m && m.of_grid.rows = g.rows && m.of_grid.columns = g.columns && fit g later
let[@def] rec one_of (m : raster) (maps : raster list) (p : pixel) : bool = match maps with [] -> false | x :: later -> value_of x p = value_of m p || one_of m later p

let rec (years_right @ total) (g : grid) (maps : {l : raster list | fit g l}) (p : {p : pixel | 0Z <= p.row && p.row < g.rows && 0Z <= p.column && p.column < g.columns}) :
    {u : unit | 0Z <= crop_years maps p && (if ever_crop maps p then 0Z < crop_years maps p else crop_years maps p = 0Z)} =
  fit_def g maps; crop_years_def maps p; ever_crop_def maps p;
  match maps with
  | [] -> ()
  | m :: later -> years_right g later p; value_right m p; is_crop_def (value_at m p); crops_in_def (value_of m p)

(* A map of the list with a crop in the pixel. *)
let rec (counts_one @ total) (m : raster) (maps : raster list) (g : {g : grid | fit g maps}) (p : {p : pixel | one_of m maps p && 0Z < crops_in (value_of m p)
    && 0Z <= p.row && p.row < g.rows && 0Z <= p.column && p.column < g.columns}) : {u : unit | 0Z < crop_years maps p} =
  one_of_def m maps p; crop_years_def maps p; fit_def g maps; match maps with [] -> () | x :: later -> years_right g later p; if value_of x p = value_of m p then () else counts_one m later g p

let[@def] rec all_one_of (m : raster) (maps : raster list) (l : pixel list) : bool = match l with [] -> true | p :: later -> one_of m maps p && all_one_of m maps later

let (three @ total) (y : area) (e : area) (s : {s : area | below s (times_of 3Z e)}) (v : {v : t | 0Z <= v && v <= 3Z}) : {u : unit | below (plus (times_of v y) s) (times_of 3Z (plus y e))} =
  times_area v y; times_area 3Z y; times_area 3Z e; times_more v 3Z y; add_below (times_of v y) (times_of 3Z y) s (times_of 3Z e); times_plus 3Z y e;
  plus_area y e; plus_area (times_of v y) s; plus_area (times_of 3Z y) (times_of 3Z e); times_area 3Z (plus y e);
  below_through (plus (times_of v y) s) (plus (times_of 3Z y) (times_of 3Z e)) (times_of 3Z (plus y e))

let rec (year_sums @ total) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (m : {m : raster | has_pixels m && m.of_grid.rows = g.rows && m.of_grid.columns = g.columns})
    (l : {l : pixel list | on_grid g l && each_pixel l && all_one_of m maps l}) :
    {u : unit | let k = covered m l in let e = cropped gap m maps l in let s = season_sum m l in let t = total_pixels l in
      let k' = known_area m l in let e' = crop_area gap m maps l in let s' = season_area m l in
      k.n = k'.n && k.d = k'.d && e.n = e'.n && e.d = e'.d && s.n = s'.n && s.d = s'.d
      && 0Z <= k.n && 0Z < k.d && 0Z <= e.n && 0Z < e.d && 0Z <= s.n && 0Z < s.d && 0Z <= t.n && 0Z < t.d
      && below k t && below e t && below s (times_of 3Z e)} =
  on_grid_def g l; each_pixel_def l; all_one_of_def m maps l; covered_def m l; cropped_def gap m maps l; season_sum_def m l; total_pixels_def l; zero_def ();
  known_area_def m l; crop_area_def gap m maps l; season_area_def m l;
  match l with
  | [] -> nothing 3Z; let z = zero () in below_def z z
  | p :: later ->
    year_sums gap g maps m later; value_right m p; years_right g maps p; let v = value_of m p in let y = p.inside_it in
    is_known_def v; land_cover_def v; seasons_def v; crops_in_def v; used_def gap m p; times_of_def (crops_in v) y;
    let k = covered m later in let e = cropped gap m maps later in let s = season_sum m later in let t = total_pixels later in
    plus_area y t; plus_area y k; plus_area y e; times_area (crops_in v) y; plus_area (times_of (crops_in v) y) s; below_def y y;
    plus_def y k; plus_def y (known_area m later); plus_def y e; plus_def y (crop_area gap m maps later);
    plus_def (times_of (crops_in v) y) s; plus_def (times_of (crops_in v) y) (season_area m later);
    (if land_cover v then add_below y y k t else skip_below y k t);
    if used gap m p && 0Z < crop_years maps p then begin add_below y y e t; three y e s (crops_in v) end
    else begin
      skip_below y e t;
      if 0Z < crops_in v then counts_one m maps g p else ()
    end

(* {1 A year} *)

let[@def] year_says (enough : fraction) (gap : gap) (maps : raster list) (whole : fraction) (l : pixel list) (m : raster) (y : year) : bool =
  let known = covered m l in
  is_share y.known_is known whole && 0Z <= y.known_is && y.known_is <= 1_000_000Z
  && (match y.crop with
      | None -> known.n = 0Z || not (at_least enough known whole)
      | Some c ->
        let crop = cropped gap m maps l in
        0Z < known.n && at_least enough known whole && is_share c.crop_share crop whole && 0Z <= c.crop_share && c.crop_share <= 1_000_000Z
        && 0Z <= c.intensity && c.intensity <= 30_000Z
        && (if crop.n = 0Z then c.intensity = 0Z else is_mean c.intensity 10_000Z (season_sum m l) crop))

let (year_right @ total) (enough : fraction) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (whole : whole)
    (l : {l : pixel list | on_grid g l && sound_pixels whole l}) (m : {m : raster | has_pixels m && m.of_grid.rows = g.rows && m.of_grid.columns = g.columns && all_one_of m maps l}) :
    {u : unit | year_says enough gap maps whole l m (year_of enough gap maps whole l m)} =
  sound_below whole l; year_sums gap g maps m l;
  let k = covered m l in let e = cropped gap m maps l in let s = season_sum m l in let k' = known_area m l in let e' = crop_area gap m maps l in let s' = season_area m l in
  below_through k (total_pixels l) whole; below_def k whole; below_through e (total_pixels l) whole; below_def e whole;
  year_of_def enough gap maps whole l m; year_says_def enough gap maps whole l m (year_of enough gap maps whole l m);
  share_says k' whole; is_share_def (share k' whole) k' whole; is_share_def (share k' whole) k whole; share_range (share k' whole) k whole;
  reach_is enough k' whole; at_least_def enough k' whole; at_least_def enough k whole;
  share_says e' whole; is_share_def (share e' whole) e' whole; is_share_def (share e' whole) e whole; share_range (share e' whole) e whole;
  if e'.n = 0Z then () else begin
    let q = nearest (ratio 10_000Z s' e') in
    Weigh.mean_says 10_000Z s' e'; is_mean_def q 10_000Z s' e'; is_mean_def q 10_000Z s e;
    times_of_def 0Z e; below_def (times_of 0Z e) s; sign s.n e.d; mean_between q 10_000Z s e 0Z 3Z
  end

(* One year for each map, in the order of the maps. *)
let[@def] rec each_year (enough : fraction) (gap : gap) (maps : raster list) (whole : fraction) (l : pixel list) (years : raster list) (out : year list) : bool =
  match years, out with
  | [], [] -> true
  | m :: years, y :: out -> year_says enough gap maps whole l m y && each_year enough gap maps whole l years out
  | _ -> false
let[@def] years_say (enough : fraction) (gap : gap) (maps : raster list) (whole : fraction) (l : pixel list) (f : figures) : bool =
  match f with Years_are out -> each_year enough gap maps whole l maps out | _ -> false

(* The maps [part] are among [maps]. *)
let[@def] rec from_maps (part : raster list) (maps : raster list) (l : pixel list) : bool = match part with [] -> true | m :: later -> all_one_of m maps l && from_maps later maps l
let rec (one_self @ total) (m : raster) (maps : raster list) (l : pixel list) : {u : unit | all_one_of m (m :: maps) l} =
  all_one_of_def m (m :: maps) l; match l with [] -> () | p :: later -> one_of_def m (m :: maps) p; one_self m maps later
let rec (one_more @ total) (x : raster) (m : raster) (maps : raster list) (l : {l : pixel list | all_one_of m maps l}) : {u : unit | all_one_of m (x :: maps) l} =
  all_one_of_def m maps l; all_one_of_def m (x :: maps) l; match l with [] -> () | p :: later -> one_of_def m (x :: maps) p; one_more x m maps later
let rec (from_more @ total) (x : raster) (part : raster list) (maps : raster list) (l : {l : pixel list | from_maps part maps l}) : {u : unit | from_maps part (x :: maps) l} =
  from_maps_def part maps l; from_maps_def part (x :: maps) l; match part with [] -> () | m :: later -> one_more x m maps l; from_more x later maps l
let rec (from_self @ total) (maps : raster list) (l : pixel list) : {u : unit | from_maps maps maps l} =
  from_maps_def maps maps l; match maps with [] -> () | m :: later -> one_self m later l; from_self later l; from_more m later later l

let rec (years_right_from @ total) (enough : fraction) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (whole : whole)
    (l : {l : pixel list | on_grid g l && sound_pixels whole l}) (part : {p : raster list | fit g p && from_maps p maps l}) :
    {u : unit | each_year enough gap maps whole l part (years_of enough gap maps whole l part)} =
  fit_def g part; from_maps_def part maps l; years_of_def enough gap maps whole l part; each_year_def enough gap maps whole l part (years_of enough gap maps whole l part);
  match part with [] -> () | m :: later -> year_right enough gap g maps whole l m; years_right_from enough gap g maps whole l later

let (years_right_all @ total) (enough : fraction) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (whole : whole) (l : {l : pixel list | on_grid g l && sound_pixels whole l}) :
    {u : unit | years_say enough gap maps whole l (Years_are (years_of enough gap maps whole l maps))} =
  years_say_def enough gap maps whole l (Years_are (years_of enough gap maps whole l maps)); from_self maps l; years_right_from enough gap g maps whole l maps
