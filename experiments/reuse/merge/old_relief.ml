(* The same for relief_source.ml. *)
open Values
open Shared_terrain
open Relief_source
module T = Terrain_source
module L = Landforms_spec

(* {1 Areas and figures}  As in [Terrain_source], with these codes. *)

let[@def] o_form_area (s : source) (r : Landforms.rule) (x : scale) (g : int) =
  everywhere (form_at s r x) (Old_terrain.o_weigh s.number s.own_ground) g
let[@def] o_side_area (s : source) (r : Landforms.rule) (x : scale) (side : Terrain_spec.side) (tie : Terrain_spec.tie) (g : int) =
  everywhere (side_at s r x side tie) (Old_terrain.o_weigh s.number s.ground) g

let[@def] rec o_kind_total (s : source) (r : Landforms.rule) (x : scale) (k : int) (g : int) =
  if 0 < g then
    o_kind_total s r x k (g - 1) + (if Terrain_spec.terrain (g - 1) = k then o_form_area s r x (g - 1) else 0)
  else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

let[@def] o_terrain_right (h : how) (s : source) (x : scale) (f : Terrain_labels.figures) =
  let kind (k : int) : int = o_kind_total s h.forms x k 15 in
  Iarray.length f.parts = 5 && item f.parts 0 = kind 0 && item f.parts 1 = kind 1 && item f.parts 2 = kind 2
  && item f.parts 3 = kind 3 && item f.parts 4 = kind 4
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4
  && f.total = Old_terrain.o_form_area (plain s) 15 && Terrain_labels.figured false h.centres.of_terrain true true true f

let[@def] o_side_right (h : how) (s : source) (x : scale) (side : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) =
  let area (g : int) : int = o_side_area s h.forms x side h.labels.tie g in
  Iarray.length f.parts = 7 && item f.parts 0 = area 1 && item f.parts 1 = area 2 && item f.parts 2 = area 3
  && item f.parts 3 = area 4 && item f.parts 4 = area 5 && item f.parts 5 = area 6 && item f.parts 6 = area 7
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4 + item f.parts 5
    + item f.parts 6 + area 8 + area 11 + (if h.labels.own then 0 else area 9)
    + (if h.labels.empty then area 12 + (if h.labels.own then 0 else area 13) else 0)
  && f.total = Old_terrain.o_cover_area (plain s) 15
  && Terrain_labels.figured (match side with Plains -> false | Slopes -> true) centres (h.labels.least < Old_terrain.o_size (plain s))
       (Terrain_labels.asked h.labels (Old_terrain.o_size (plain s)) label list) sure f

let[@def] o_right (h : how) (s : source) (a : answer) =
  match a with
  | Figures { labels = f; scale = x; counts = n } ->
    accepted h s && T.grounded (plain s) && Old_terrain.o_small (plain s) && Old_terrain.o_seen (plain s) && all_above s && all_sized s
      && scale_right s h.forms x && counts_right s h.forms x n
    && o_terrain_right h s x f.terrain
    && o_side_right h s x Plains h.centres.of_plains h.centres.with_plains f.terrain.label f.terrain.safe f.plains
    && o_side_right h s x Slopes h.centres.of_slopes h.centres.with_slopes f.terrain.label f.terrain.safe f.slopes
  | Refused (Cover r) -> not (of_a_map r) && Old_terrain.o_right h.labels h.centres (plain s) (T.Refused r)
  | Refused Elevation -> not (good_corner s.elevation.corner)
  | Refused (Uneven i) -> let g = s.elevation.cells in 0 <= i && i < Iarray.length g && L.width g i <> L.width g 0
  | Refused Slope_grid -> not (slope_grid s)
  | Refused Slope_bytes -> not (slope_bytes s)
  | Refused (Before w) -> smallest s w && (w.row < 0 || w.col < 0)
  | Refused (Nowhere q) -> (nowhere s) q
  | Refused (Wide (v, w)) -> smallest s v && Outline_answer.right (grid s) (region s) (Outline w) && too_wide s h.forms v w
  | Refused (Unsized p) -> (zone_unsized s) p
