(* The figures once more, by counting and by simple cases: ties, limits, `enough`, one value everywhere, places in the list.
   Nothing here calls what [figures_spec.ml] or the other laws use to decide them. *)
open Bigint
open Area_spec
open Figures_spec
open Laws
open Order
open Weigh
open Maps
open Crops
open Answers

(* {1 Counting keys} *)

let[@def] same_size (a : fraction) (b : fraction) : bool = not (a.n * b.d < b.n * a.d) && not (b.n * a.d < a.n * b.d)
let[@def] rec with_size (a : fraction) (l : met list) : t = match l with [] -> 0Z | m :: later -> (if same_size m.amount a then 1Z else 0Z) + with_size a later
(* A tie is there when two keys or more have the area [a], and not when one has it. *)
let[@def] tie_counts (l : met list) (a : fraction) (tie : bool) : bool = if tie then 2Z <= with_size a l else with_size a l = 1Z

let rec (with_size_not @ total) (a : fraction) (l : met list) : {u : unit | 0Z <= with_size a l} = with_size_def a l; match l with [] -> () | _ :: later -> with_size_not a later
let rec (others_counted @ total) (k : t) (a : fraction) (l : {l : met list | lacks k l}) : {u : unit | if another k a l then 1Z <= with_size a l else with_size a l = 0Z} =
  lacks_def k l; another_def k a l; with_size_def a l; with_size_not a l;
  match l with [] -> () | m :: later -> others_counted k a later; with_size_not a later; equal_area_def m.amount a; same_size_def m.amount a
let rec (counted_with @ total) (k : t) (a : fraction) (l : {l : met list | differ l && has k a l}) : {u : unit | if another k a l then 2Z <= with_size a l else with_size a l = 1Z} =
  differ_def l; has_def k a l; another_def k a l; with_size_def a l;
  match l with
  | [] -> ()
  | m :: later ->
    same_size_def m.amount a; equal_area_def m.amount a;
    if m.of_key = k then begin others_counted k a later; (if has k a later then lacks_has k a later else ()) end else counted_with k a later
let (tie_right @ total) (k : t) (a : fraction) (tie : bool) (l : {l : met list | differ l && top_says l k a tie}) : {u : unit | tie_counts l a tie} =
  top_says_def l k a tie; tie_counts_def l a tie; counted_with k a l

let rec (has_sized @ total) (k : t) (a : fraction) (l : {l : met list | sized l && has k a l}) : {u : unit | 0Z < a.n && 0Z < a.d} =
  sized_def l; has_def k a l; match l with [] -> () | m :: later -> if m.of_key = k && m.amount.n = a.n && m.amount.d = a.d then () else has_sized k a later
let rec (key_above @ total) (k : t) (a : fraction) (cover : fraction) (last : t) (l : {l : met list | each_sound cover last l && has k a l}) : {u : unit | last < k} =
  each_sound_def cover last l; has_def k a l; match l with [] -> () | m :: later -> if m.of_key = k then () else key_above k a cover m.of_key later

(* {1 Enough}  The share [a] / [w] beside the limit: below it, at it or above it. *)

type beside = Below | At | Above
let[@def] beside (limit : fraction) (a : fraction) (w : fraction) : beside =
  let share = limit.d * (a.n * w.d) in let least = limit.n * (w.n * a.d) in if share < least then Below else if least < share then Above else At
(* A figure is given when something is known and its share is at the limit or above it. *)
let[@def] given_when (limit : fraction) (known : fraction) (w : fraction) (is_given : bool) : bool =
  if known.n = 0Z then not is_given else match beside limit known w with Below -> not is_given | At -> is_given | Above -> is_given
let (beside_is @ total) (limit : fraction) (a : fraction) (w : fraction) : {u : unit | if at_least limit a w then not (beside limit a w === Below) else beside limit a w === Below} =
  at_least_def limit a w; beside_def limit a w;
  let _ : {u : unit | limit.n * (a.d * w.n) = limit.n * (w.n * a.d) && a.n * w.d * limit.d = limit.d * (a.n * w.d)} = () in ()

let[@def] rec reaching (limit : fraction) (w : fraction) (l : met list) : t =
  match l with [] -> 0Z | m :: later -> (match beside limit m.amount w with Below -> 0Z | At -> 1Z | Above -> 1Z) + reaching limit w later
let rec (reaching_not @ total) (limit : fraction) (w : fraction) (l : met list) : {u : unit | 0Z <= reaching limit w l} =
  reaching_def limit w l; match l with [] -> () | _ :: later -> reaching_not limit w later
let rec (reaching_has @ total) (limit : fraction) (w : fraction) (l : met list) (m : {m : met | has m.of_key m.amount l && at_least limit m.amount w}) : {u : unit | 1Z <= reaching limit w l} =
  reaching_def limit w l; has_def m.of_key m.amount l;
  match l with
  | [] -> ()
  | x :: later ->
    reaching_not limit w later; beside_is limit x.amount w;
    if x.of_key = m.of_key && x.amount.n = m.amount.n && x.amount.d = m.amount.d then begin at_least_def limit x.amount w; at_least_def limit m.amount w end else reaching_has limit w later m

(* {1 Places in the list of polygons} *)

(* The number of the polygon at place [k], from 1. *)
let[@def] rec nth (k : t) (layer : polygon list) : t = match layer with [] -> -1Z | p :: later -> if k = 1Z then p.key else nth (k - 1Z) later
let rec (nth_is @ total) (k : {k : t | 1Z <= k}) (layer : polygon list) : {u : unit | nth k layer = number_at k layer} =
  nth_def k layer; number_at_def k layer; match layer with [] -> () | _ :: later -> if k = 1Z then () else nth_is (k - 1Z) later

(* For a stage every polygon counts, and its key is its place. *)
let[@def] rec every_place (k : t) (layer : polygon list) : polygon list = match layer with [] -> [] | p :: later -> { key = k; parts = p.parts } :: every_place (k + 1Z) later
(* For a yield those with a yield count, and also 0 is one. *)
let[@def] rec yield_places (k : t) (layer : polygon list) : polygon list =
  match layer with [] -> [] | p :: later -> { key = (if p.key = -1Z then 0Z else k); parts = p.parts } :: yield_places (k + 1Z) later
(* For the largest single polygon those with a rock count. *)
let[@def] rec rock_places (k : t) (layer : polygon list) : polygon list =
  match layer with [] -> [] | p :: later -> { key = (if p.key = 0Z then 0Z else k); parts = p.parts } :: rock_places (k + 1Z) later

let rec (every_place_is @ total) (k : t) (high : t) (layer : {l : polygon list | numbers_in 0Z high l}) : {u : unit | by_position 0Z k layer === every_place k layer} =
  by_position_def 0Z k layer; every_place_def k layer; numbers_in_def 0Z high layer; match layer with [] -> () | _ :: later -> every_place_is (k + 1Z) high later
let rec (yield_places_is @ total) (k : t) (high : t) (layer : {l : polygon list | numbers_in (-1Z) high l}) : {u : unit | by_position 0Z k layer === yield_places k layer} =
  by_position_def 0Z k layer; yield_places_def k layer; numbers_in_def (-1Z) high layer; match layer with [] -> () | _ :: later -> yield_places_is (k + 1Z) high later
let rec (rock_places_is @ total) (k : t) (high : t) (layer : {l : polygon list | numbers_in 0Z high l}) : {u : unit | by_position 1Z k layer === rock_places k layer} =
  by_position_def 1Z k layer; rock_places_def k layer; numbers_in_def 0Z high layer; match layer with [] -> () | _ :: later -> rock_places_is (k + 1Z) high later

(* {1 Limits} *)

(* The smallest and the greatest number of the polygons, and [none] without a polygon. *)
let[@def] rec smallest (none : t) (l : polygon list) : t = match l with [] -> none | p :: later -> let r = smallest none later in if p.key < r then p.key else r
let[@def] rec greatest (none : t) (l : polygon list) : t = match l with [] -> none | p :: later -> let r = greatest none later in if r < p.key then p.key else r
let rec (extremes @ total) (low : t) (high : {h : t | low <= h}) (l : polygon list) :
    {u : unit | if numbers_in low high l then low <= smallest low l && greatest high l <= high else smallest low l < low || high < greatest high l} =
  numbers_in_def low high l; smallest_def low l; greatest_def high l; match l with [] -> () | _ :: later -> extremes low high later

let[@def] fraction_fits (f : fraction) : bool = f.d <> 0Z && 0Z <= f.n && not (f.d < f.n)
(* Every number of the request and of the polygons within its range. *)
let[@def] numbers_fit (r : request) (l : polygon list) : bool =
  let keys = 0Z <= smallest 0Z l && greatest 1_000_000_000Z l <= 1_000_000_000Z in
  match r with
  | Shares -> keys
  | Villages -> keys
  | Largest enough -> fraction_fits enough && keys
  | Listed least -> fraction_fits least && keys
  | Yield known -> fraction_fits known && -1Z <= smallest (-1Z) l && greatest 10_000Z l <= 10_000Z
  | Rocks (alluvium, _) -> 0Z < alluvium && alluvium < 1_000_000_001Z && keys
  | Stage enough -> fraction_fits enough && keys
  | Mean (enough, _) -> fraction_fits enough && keys
  | Intensity (enough, _, _) -> fraction_fits enough && keys
let (numbers_fit_is @ total) (r : request) (l : polygon list) : {u : unit | if numbers_right r l && is_limit (limit r) then numbers_fit r l else not (numbers_fit r l)} =
  numbers_right_def r l; limit_def r; is_limit_def (limit r); zero_def (); numbers_fit_def r l; fraction_fits_def (limit r); extremes 0Z 1_000_000_000Z l; extremes (-1Z) 10_000Z l

(* {1 Villages} *)

let[@def] rec half_metres (l : met list) : t = match l with [] -> 0Z | m :: later -> (if 5_000Z * m.amount.d <= m.amount.n then 1Z else 0Z) + half_metres later
let[@def] rec how_many_villages (l : village list) : t = match l with [] -> 0Z | _ :: later -> 1Z + how_many_villages later
let rec (villages_counted @ total) (w : fraction) (l : met list) : {u : unit | not (all_within w l) || how_many_villages (villages_of w l) = half_metres l} =
  all_within_def w l; villages_of_def w l; half_metres_def l; how_many_villages_def (villages_of w l);
  match l with
  | [] -> ()
  | m :: later ->
    villages_counted w later;
    if 0Z < m.amount.d && 0Z < m.amount.n then begin
      metres_def m.amount; let f = { n = m.amount.n; d = 10_000Z * m.amount.d } in nearest_says f; rounds_to_def (nearest f) f.n f.d;
      if 1Z <= nearest f then grow 1Z (2Z * nearest f - 1Z) f.d else if nearest f < 0Z then grow (2Z * nearest f + 1Z) (-1Z) f.d else ()
    end else ()

(* {1 One yield, one value, one code everywhere} *)

let[@def] rec only_yield (y : t) (l : polygon list) : bool = match l with [] -> true | p :: later -> (p.key = y || p.key = -1Z) && only_yield y later
let rec (only_yield_ends @ total) (y : {y : t | 0Z <= y && y <= 10_000Z}) (l : {l : polygon list | only_yield y l}) :
    {u : unit | (lowest l = y && highest l = y) || (lowest l = 10_000Z && highest l = 0Z)} =
  only_yield_def y l; lowest_def l; highest_def l; match l with [] -> () | _ :: later -> only_yield_ends y later
(* The first yield of the list. *)
let[@def] rec a_yield (l : polygon list) : t = match l with [] -> 0Z | p :: later -> if p.key = -1Z then a_yield later else p.key
let rec (a_yield_in @ total) (l : {l : polygon list | numbers_in (-1Z) 10_000Z l}) : {u : unit | 0Z <= a_yield l && a_yield l <= 10_000Z} =
  a_yield_def l; numbers_in_def (-1Z) 10_000Z l; match l with [] -> () | _ :: later -> a_yield_in later

(* Where all polygons with a yield have the same one, it is the yield over the known part, also where they overlap. *)
let[@def] yield_plain (known : fraction) (layer : polygon list) (m : measure) (f : figures) : bool =
  match f with
  | Yield_is r ->
    given_when known m.cover m.whole (match r.over_known with None -> false | Some _ -> true)
    && (match r.over_known with None -> true | Some q -> not (only_yield (a_yield layer) layer) || q = 100Z * a_yield layer)
  | _ -> false
let (yield_plain_right @ total) (known : fraction) (layer : {l : polygon list | numbers_in (-1Z) 10_000Z l}) (m : measure) (f : {f : figures | yield_says known layer m f && 0Z <= m.cover.n}) :
    {u : unit | yield_plain known layer m f} =
  yield_says_def known layer m f; yield_plain_def known layer m f; a_yield_in layer;
  given_when_def known m.cover m.whole (match f with Yield_is r -> (match r.over_known with None -> false | Some _ -> true) | _ -> false); beside_is known m.cover m.whole;
  if only_yield (a_yield layer) layer then only_yield_ends (a_yield layer) layer else ()

let[@def] rec all_are (v : t) (l : t list) : bool = match l with [] -> true | x :: later -> x = v && all_are v later
let[@def] rec length (l : t list) : t = match l with [] -> 0Z | _ :: later -> 1Z + length later
let[@def] a_value (l : t list) : t = match l with [] -> -1Z | v :: _ -> v
let rec (all_are_ends @ total) (v : {v : t | 0Z <= v}) (l : {l : t list | all_are v l}) : {u : unit | match l with [] -> true | _ -> most_value l = v && least_value v l = v} =
  all_are_def v l; most_value_def l; least_value_def v l; most_value_def []; least_value_def v [];
  match l with [] -> () | _ :: later -> all_are_ends v later; (match later with [] -> () | _ -> ())

(* A raster with one value everywhere has this mean, in its own unit. *)
let[@def] mean_plain (enough : fraction) (m : raster) (whole : fraction) (l : pixel list) (f : figures) : bool =
  match f with
  | Mean_is r ->
    let v = a_value (flat m.values) in
    given_when enough (with_value m l) whole (match r.mean with None -> false | Some _ -> true)
    && (match r.mean with None -> true | Some q -> not (all_are v (flat m.values)) || v < 0Z || (20_000Z * v - m.per <= 2Z * q * m.per && 2Z * q * m.per <= 20_000Z * v + m.per))
  | _ -> false
let (mean_plain_right @ total) (enough : fraction) (m : {m : raster | has_pixels m}) (whole : fraction) (l : {l : pixel list | on_grid m.of_grid l && each_pixel l})
    (f : {f : figures | Maps.mean_says enough m whole l f}) : {u : unit | mean_plain enough m whole l f} =
  Maps.mean_says_def enough m whole l f; mean_plain_def enough m whole l f; mean_sums m 0Z l; beside_is enough (with_value m l) whole;
  given_when_def enough (with_value m l) whole (match f with Mean_is r -> (match r.mean with None -> false | Some _ -> true) | _ -> false);
  let v = a_value (flat m.values) in a_value_def (flat m.values); if 0Z <= v && all_are v (flat m.values) then all_are_ends v (flat m.values) else ()

(* {2 Codes} *)

let[@def] one_to_13 (c : t) : bool =
  c = 1Z || c = 2Z || c = 3Z || c = 4Z || c = 5Z || c = 6Z || c = 7Z || c = 8Z || c = 9Z || c = 10Z || c = 11Z || c = 12Z || c = 13Z
let[@def] harvests (c : t) : t = if c = 8Z then 1Z else if c = 9Z then 1Z else if c = 10Z then 2Z else if c = 11Z then 3Z else 0Z

let rec (at_all @ total) (v : t) (l : {l : t list | all_are v l}) (i : {i : t | 0Z <= i && i < length l}) : {u : unit | at i l = v} =
  all_are_def v l; at_def i l; length_def l; match l with [] -> () | _ :: later -> if i = 0Z then () else at_all v later (i - 1Z)
let rec (row_long @ total) (columns : t) (row : {r : t list | width_is columns r}) (rest : t list) : {u : unit | length (row_then row rest) = columns + length rest && 0Z <= columns} =
  width_is_def columns row; row_then_def row rest; length_def (row_then row rest); match row with [] -> () | _ :: later -> row_long (columns - 1Z) later rest
let rec (flat_long @ total) (rows : t) (columns : t) (l : {l : t list list | size_is rows columns l}) : {u : unit | length (flat l) = rows * columns} =
  size_is_def rows columns l; flat_def l; length_def (flat l); match l with [] -> () | r :: later -> row_long columns r (flat later); flat_long (rows - 1Z) columns later
let (pixel_all @ total) (m : {m : raster | has_pixels m}) (v : {v : t | all_are v (flat m.values)}) (p : {p : pixel | 0Z <= p.row && p.row < m.of_grid.rows && 0Z <= p.column && p.column < m.of_grid.columns}) :
    {u : unit | value_of m p = v} =
  has_pixels_def m; value_of_def m p; let c = m.of_grid.columns in flat_long m.of_grid.rows c m.values; sign p.row c; grow (p.row + 1Z) m.of_grid.rows c;
  let _ : {u : unit | (p.row + 1Z) * c = p.row * c + c} = () in at_all v (flat m.values) (p.row * c + p.column)

(* The area of the pixels with one of the thirteen codes. *)
let[@def] rec coded (m : raster) (l : pixel list) : fraction = match l with [] -> { n = 0Z; d = 1Z } | p :: later -> if one_to_13 (value_of m p) then plus p.inside_it (coded m later) else coded m later
let rec (coded_is @ total) (m : raster) (l : pixel list) : {u : unit | coded m l === covered m l} =
  coded_def m l; covered_def m l; match l with [] -> () | p :: later -> coded_is m later; one_to_13_def (value_of m p); land_cover_def (value_of m p)

(* With the code [v] everywhere the seasons are [harvests v] times the cropped area. *)
let rec (seasons_even @ total) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (m : {m : raster | has_pixels m && m.of_grid.rows = g.rows && m.of_grid.columns = g.columns})
    (v : {v : t | all_are v (flat m.values)}) (l : {l : pixel list | on_grid g l && each_pixel l && all_one_of m maps l}) :
    {u : unit | let e = cropped gap m maps l in let s = season_sum m l in let k = covered m l in
      0Z <= e.n && 0Z < e.d && 0Z <= s.n && 0Z < s.d && below (times_of (harvests v) e) s && below s (times_of (harvests v) e) && (harvests v = 0Z || (e.n = k.n && e.d = k.d))} =
  on_grid_def g l; each_pixel_def l; all_one_of_def m maps l; covered_def m l; cropped_def gap m maps l; season_sum_def m l; harvests_def v; let h = harvests v in
  match l with
  | [] -> nothing h
  | p :: later ->
    seasons_even gap g maps m v later; pixel_all m v p; years_right g maps p; let y = p.inside_it in
    crops_in_def v; used_def gap m p; land_cover_def v; times_of_def h y;
    let e = cropped gap m maps later in let s = season_sum m later in
    plus_area y e; times_area h y; plus_area (times_of h y) s; plus_def y e; plus_def y (covered m later);
    if h = 0Z then begin
      plus_def (times_of h y) s; times_of_def h e; let r = cropped gap m maps l in times_of_def h r; below_def (times_of h e) s; below_def s (times_of h e);
      below_def (times_of h r) (season_sum m l); below_def (season_sum m l) (times_of h r)
    end else begin counts_one m maps g p; times_between h h h y s e end

let[@def] year_plain (enough : fraction) (whole : fraction) (l : pixel list) (m : raster) (y : year) : bool =
  let v = a_value (flat m.values) in
  given_when enough (coded m l) whole (match y.crop with None -> false | Some _ -> true)
  && (match y.crop with None -> true | Some c -> not (all_are v (flat m.values)) || c.intensity = 10_000Z * harvests v)
let[@def] rec years_plain (enough : fraction) (whole : fraction) (l : pixel list) (maps : raster list) (out : year list) : bool =
  match maps, out with [], [] -> true | m :: maps, y :: out -> year_plain enough whole l m y && years_plain enough whole l maps out | _ -> false

let (year_plain_right @ total) (enough : fraction) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (whole : whole) (l : {l : pixel list | on_grid g l && each_pixel l})
    (m : {m : raster | has_pixels m && m.of_grid.rows = g.rows && m.of_grid.columns = g.columns && all_one_of m maps l}) (y : {y : year | year_says enough gap maps whole l m y}) :
    {u : unit | year_plain enough whole l m y} =
  let v = a_value (flat m.values) in let k = covered m l in
  year_says_def enough gap maps whole l m y; year_plain_def enough whole l m y; coded_is m l; year_sums gap g maps m l; beside_is enough k whole; harvests_def v;
  given_when_def enough k whole (match y.crop with None -> false | Some _ -> true);
  match y.crop with
  | None -> ()
  | Some c ->
    if all_are v (flat m.values) then begin
      seasons_even gap g maps m v l; let e = cropped gap m maps l in
      if e.n = 0Z then () else mean_between c.intensity 10_000Z (season_sum m l) e (harvests v) (harvests v)
    end else ()
let rec (years_plain_right @ total) (enough : fraction) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (whole : whole) (l : {l : pixel list | on_grid g l && each_pixel l})
    (part : {p : raster list | fit g p && from_maps p maps l}) (out : {o : year list | each_year enough gap maps whole l part o}) : {u : unit | years_plain enough whole l part out} =
  fit_def g part; from_maps_def part maps l; each_year_def enough gap maps whole l part out; years_plain_def enough whole l part out;
  match part, out with m :: later, y :: rest -> year_plain_right enough gap g maps whole l m y; years_plain_right enough gap g maps whole l later rest | _ -> ()

(* {1 The largest, lists, rocks and stages} *)

let[@def] largest_plain (enough : fraction) (m : measure) (f : figures) : bool =
  match f with
  | Largest_is (Some x) -> let a = find x.most_is.key_is m.each in tie_counts m.each a x.most_tie && given_when enough a m.whole x.is_enough
  | _ -> true
let (largest_plain_right @ total) (s : surface) (enough : fraction) (m : {m : measure | sound m && 0Z < m.whole.n}) (f : {f : figures | largest_says s enough m f}) : {u : unit | largest_plain enough m f} =
  largest_says_def s enough m f; largest_plain_def enough m f; sound_parts m; sound_keys m.cover 0Z m.each 0Z;
  match f with
  | Largest_is (Some x) ->
    let k = x.most_is.key_is in let a = find k m.each in top_says_def m.each k a x.most_tie; tie_right k a x.most_tie m.each; beside_is enough a m.whole;
    given_when_def enough a m.whole x.is_enough; has_sized k a m.each
  | _ -> ()

(* As many lines as keys whose share is at the limit or above it. *)
let[@def] rec how_many_lines (l : line list) : t = match l with [] -> 0Z | _ :: later -> 1Z + how_many_lines later
let rec (none_after @ total) (least : part_of_one) (w : whole) (x : {x : sized | not (at_least least x.amount w)}) (l : {l : met list | sized l && falling l && leads x l}) : {u : unit | reaching least w l = 0Z} =
  sized_def l; falling_def l; leads_def x l; reaching_def least w l;
  match l with
  | [] -> ()
  | m :: later -> beats_def x.amount x.of_key m.amount m.of_key; beside_is least m.amount w; (if at_least least m.amount w then reach_up least w m x else ()); none_after least w m later
let rec (put_reaching @ total) (least : fraction) (w : fraction) (m : met) (l : met list) : {u : unit | reaching least w (put m l) = reaching least w (m :: l)} =
  put_def m l; reaching_def least w l; reaching_def least w (put m l); reaching_def least w (m :: l); match l with [] -> () | x :: later -> put_reaching least w m later; reaching_def least w (m :: later)
let rec (ranked_reaching @ total) (least : fraction) (w : fraction) (l : met list) : {u : unit | reaching least w (ranked l) = reaching least w l} =
  ranked_def l; reaching_def least w l; match l with [] -> () | m :: later -> ranked_reaching least w later; put_reaching least w m (ranked later); reaching_def least w (m :: ranked later)
let rec (down_counted @ total) (s : surface) (least : part_of_one) (w : whole) (r : {r : met list | sized r && falling r}) : {u : unit | how_many_lines (lines_of s w (down_to least w r)) = reaching least w r} =
  sized_def r; falling_def r; down_to_def least w r; lines_of_def s w (down_to least w r); how_many_lines_def (lines_of s w (down_to least w r)); reaching_def least w r;
  match r with
  | [] -> ()
  | m :: later -> reach_is least m.amount w; beside_is least m.amount w; if reaches least m.amount w then down_counted s least w later else none_after least w m later

let[@def] list_plain (least : fraction) (m : measure) (f : figures) : bool = match f with List_is l -> how_many_lines l = reaching least m.whole m.each | _ -> false
let (list_plain_right @ total) (s : surface) (least : part_of_one) (m : {m : measure | sound m && 0Z < m.whole.n}) : {u : unit | list_plain least m (list_of s least m)} =
  list_of_def s least m; list_plain_def least m (list_of s least m); sound_parts m; sound_keys m.cover 0Z m.each 0Z; ranked_keeps m.each 0Z { n = 0Z; d = 1Z };
  ranked_reaching least m.whole m.each; down_counted s least m.whole (ranked m.each)

let[@def] rec larger (a : fraction) (l : met list) : t = match l with [] -> 0Z | m :: later -> (if a.n * m.amount.d < m.amount.n * a.d then 1Z else 0Z) + larger a later
let rec (none_larger @ total) (k : t) (a : fraction) (l : {l : met list | sized l && differ l && has k a l && best k a l}) (part : {p : met list | best k a p && inside_of p l}) : {u : unit | larger a part = 0Z} =
  best_def k a part; larger_def a part; inside_of_def part l;
  match part with
  | [] -> ()
  | m :: later -> none_larger k a l later; beats_def a k m.amount m.of_key; if m.of_key = k then begin find_has k a l; find_has k m.amount l end else ()

(* One of [part] has the number [key] at its place, no polygon is larger, and the tie is counted. *)
let[@def] rec rock_on_top (layer : polygon list) (all : met list) (key : t) (tie : bool) (part : met list) : bool =
  match part with [] -> false | m :: later -> (nth m.of_key layer = key && larger m.amount all = 0Z && tie_counts all m.amount tie) || rock_on_top layer all key tie later
let rec (rock_on_top_is @ total) (layer : polygon list) (all : {l : met list | sized l && differ l}) (key : t) (tie : bool) (cover : fraction) (last : {l : t | 0Z <= l})
    (part : {p : met list | each_sound cover last p && inside_of p all && top_number layer all key tie p}) : {u : unit | rock_on_top layer all key tie part} =
  top_number_def layer all key tie part; rock_on_top_def layer all key tie part; each_sound_def cover last part; inside_of_def part all;
  match part with
  | [] -> ()
  | m :: later ->
    if top_says all m.of_key m.amount tie && number_at m.of_key layer = key then begin
      nth_is m.of_key layer; tie_right m.of_key m.amount tie all; top_says_def all m.of_key m.amount tie; inside_self all; none_larger m.of_key m.amount all all
    end else rock_on_top_is layer all key tie cover m.of_key later

let[@def] rocks_plain (by : by) (layer : polygon list) (m : measure) (single : measure) (f : figures) : bool =
  match f with
  | Rocks_are r ->
    (match r.dominant with
     | None -> true
     | Some x -> let k = x.rock.key_is in (match by with Rock -> tie_counts m.each (find k m.each) x.rock_tie | Polygon -> rock_on_top layer single.each k x.rock_tie single.each))
  | _ -> false
let (rocks_plain_right @ total) (s : surface) (alluvium : t) (by : by) (layer : polygon list) (m : {m : measure | sound m && 0Z < m.whole.n}) (single : {m : measure | sound m && 0Z < m.whole.n})
    (f : {f : figures | rocks_say s alluvium by layer m single f}) : {u : unit | rocks_plain by layer m single f} =
  rocks_say_def s alluvium by layer m single f; rocks_plain_def by layer m single f; sound_parts m; sound_keys m.cover 0Z m.each 0Z; sound_parts single; sound_keys single.cover 0Z single.each 0Z;
  match f with
  | Rocks_are r ->
    (match r.dominant with
     | None -> ()
     | Some x ->
       let k = x.rock.key_is in
       (match by with Rock -> tie_right k (find k m.each) x.rock_tie m.each | Polygon -> inside_self single.each; rock_on_top_is layer single.each k x.rock_tie single.cover 0Z single.each))
  | _ -> ()

let rec (none_reaching @ total) (enough : fraction) (w : fraction) (l : {l : met list | none_reaches enough w l}) : {u : unit | reaching enough w l = 0Z} =
  none_reaches_def enough w l; reaching_def enough w l; match l with [] -> () | m :: later -> beside_is enough m.amount w; none_reaching enough w later

(* A stage is given when a polygon reaches the limit, whatever its class is, and the class is that of the polygon. *)
let[@def] stage_plain (enough : fraction) (layer : polygon list) (m : measure) (f : figures) : bool =
  match f with
  | Stage_is None -> reaching enough m.whole m.each = 0Z
  | Stage_is (Some x) ->
    let k = x.stage_line.key_is in 1Z <= reaching enough m.whole m.each && tie_counts m.each (find k m.each) x.stage_tie && x.stage_class = nth k layer
  | _ -> false
let (stage_plain_right @ total) (s : surface) (enough : fraction) (layer : polygon list) (m : {m : measure | sound m && 0Z < m.whole.n}) (f : {f : figures | stage_says s enough layer m f}) :
    {u : unit | stage_plain enough layer m f} =
  stage_says_def s enough layer m f; stage_plain_def enough layer m f; sound_parts m; sound_keys m.cover 0Z m.each 0Z;
  match f with
  | Stage_is None -> none_reaching enough m.whole m.each
  | Stage_is (Some x) ->
    let k = x.stage_line.key_is in let a = find k m.each in tie_right k a x.stage_tie m.each; top_says_def m.each k a x.stage_tie;
    reaching_has enough m.whole m.each { of_key = k; amount = a }; key_above k a m.cover 0Z m.each; nth_is k layer
  | _ -> ()

let[@def] villages_plain (m : measure) (f : figures) : bool = match f with Villages_are r -> how_many_villages r.villages = half_metres m.each | _ -> false
