(* The same for grounded_relief.ml. *)
open Values
open Shared_terrain
open Plane
open Grounded_relief
module T = Terrain_source
module R = Relief_source
module G = Grounded_terrain

(* {1 Areas and figures}  As in [Grounded_terrain], with the codes of [Relief_source]. *)

let[@def] o_form_sum (s : R.source) (r : Landforms.rule) (x : R.scale) (g : int) =
  everywhere (R.form_at s r x) (Old_grounded_terrain.o_count_in s.number s.pixels) g
let[@def] o_side_sum (s : R.source) (r : Landforms.rule) (x : R.scale) (side : Terrain_spec.side) (tie : Terrain_spec.tie)
    (g : int) = everywhere (R.side_at s r x side tie) (Old_grounded_terrain.o_count_in s.number s.a.corner) g

let[@def] rec o_kind_sum (s : R.source) (r : Landforms.rule) (x : R.scale) (k : int) (g : int) =
  if 0 < g then o_kind_sum s r x k (g - 1) + (if Terrain_spec.terrain (g - 1) = k then o_form_sum s r x (g - 1) else 0) else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

let[@def] o_terrain_is (h : R.how) (s : R.source) (x : R.scale) (f : Terrain_labels.figures) =
  let kind (k : int) : int = o_kind_sum s h.forms x k 15 in
  Iarray.length f.parts = 5 && item f.parts 0 = kind 0 && item f.parts 1 = kind 1 && item f.parts 2 = kind 2
  && item f.parts 3 = kind 3 && item f.parts 4 = kind 4
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4
  && f.total = Old_grounded_terrain.o_form_sum (R.plain s) 15 && Terrain_labels.figured false h.centres.of_terrain true true true f

let[@def] o_side_is (h : R.how) (s : R.source) (x : R.scale) (side : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) =
  let area (g : int) : int = o_side_sum s h.forms x side h.labels.tie g in
  Iarray.length f.parts = 7 && item f.parts 0 = area 1 && item f.parts 1 = area 2 && item f.parts 2 = area 3
  && item f.parts 3 = area 4 && item f.parts 4 = area 5 && item f.parts 5 = area 6 && item f.parts 6 = area 7
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4 + item f.parts 5
    + item f.parts 6 + area 8 + area 11 + (if h.labels.own then 0 else area 9)
    + (if h.labels.empty then area 12 + (if h.labels.own then 0 else area 13) else 0)
  && f.total = Old_grounded_terrain.o_cover_sum (R.plain s) 15
  && Terrain_labels.figured (match side with Plains -> false | Slopes -> true) centres (h.labels.least < Old_grounded_terrain.o_extent (R.plain s))
       (Terrain_labels.asked h.labels (Old_grounded_terrain.o_extent (R.plain s)) label list) sure f

let[@def] o_refusal_right (h : R.how) (s : R.source) (r : refusal) =
  match r with
  | Not (Cover _) -> false
  | Not r -> Old_relief.o_right h s (R.Refused r)
  | Cover (Not r) -> not (R.of_a_map r) && Old_grounded_terrain.o_refusal_right h.labels h.centres (R.plain s) (Not r)
  | Cover r -> Old_grounded_terrain.o_refusal_right h.labels h.centres (R.plain s) r

let[@def] o_is_answer (h : R.how) (i : input) (a : answer) =
  let s = bare i in
  match a with
  | Refused r -> o_refusal_right h s r
  | Figures { labels = f; scale = x; counts = n } ->
    R.accepted h s && G.all_grounded (R.plain s) && Old_grounded_terrain.o_few (R.plain s) && Old_grounded_terrain.o_met (R.plain s) && R.all_above s && R.all_sized s
    && R.scale_right s h.forms x && R.counts_right s h.forms x n
    && o_terrain_is h s x f.terrain
    && o_side_is h s x Plains h.centres.of_plains h.centres.with_plains f.terrain.label f.terrain.safe f.plains
    && o_side_is h s x Slopes h.centres.of_slopes h.centres.with_slopes f.terrain.label f.terrain.safe f.slopes

