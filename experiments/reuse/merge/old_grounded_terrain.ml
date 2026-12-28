(* The contract of grounded_terrain.ml with figures of its own, word for word. *)
open Outline_spec
open Values
open Shared_terrain
open Plane
open Grounded_terrain
module T = Terrain_source

(* {1 Areas}  Over all pixels of the plane. With 15 for [g]: all pixels of the watershed. *)

(* What a pixel of row [r] counts. *)
let[@def] o_count_in (number : bool) (c : corner) (r : int) = if number then 1 else (area_in c) r

let[@def] o_form_sum (s : T.source) (g : int) = everywhere (T.form_at s) (o_count_in s.number (T.own_corner s)) g
let[@def] o_cover_sum (s : T.source) (g : int) = everywhere (T.relief_at s) (o_count_in s.number s.a.corner) g
let[@def] o_side_sum (s : T.source) (side : Terrain_spec.side) (tie : Terrain_spec.tie) (g : int) =
  everywhere (T.side_at s side tie) (o_count_in s.number s.a.corner) g

(* The ground area of the watershed on the grid of the land cover, and on that of the landforms. *)
let[@def] o_extent (s : T.source) = everywhere (T.relief_at s) (area_in s.a.corner) 15
let[@def] o_own_extent (s : T.source) = everywhere (T.form_at s) (area_in (T.own_corner s)) 15

let[@def] rec o_kind_sum (s : T.source) (k : int) (g : int) =
  if 0 < g then o_kind_sum s k (g - 1) + (if Terrain_spec.terrain (g - 1) = k then o_form_sum s (g - 1) else 0) else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

(* {1 The figures} *)

let[@def] o_terrain_is (c : Terrain_spec.centres) (s : T.source) (f : Terrain_labels.figures) =
  Iarray.length f.parts = 5 && item f.parts 0 = o_kind_sum s 0 15 && item f.parts 1 = o_kind_sum s 1 15
  && item f.parts 2 = o_kind_sum s 2 15 && item f.parts 3 = o_kind_sum s 3 15 && item f.parts 4 = o_kind_sum s 4 15
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4
  && f.total = o_form_sum s 15 && Terrain_labels.figured false c.of_terrain true true true f

let[@def] o_side_is (rule : Terrain_spec.rule) (s : T.source) (side : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) =
  let area (g : int) : int = o_side_sum s side rule.tie g in
  Iarray.length f.parts = 7 && item f.parts 0 = area 1 && item f.parts 1 = area 2 && item f.parts 2 = area 3
  && item f.parts 3 = area 4 && item f.parts 4 = area 5 && item f.parts 5 = area 6 && item f.parts 6 = area 7
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4 + item f.parts 5
    + item f.parts 6 + area 8 + area 11 + (if rule.own then 0 else area 9)
    + (if rule.empty then area 12 + (if rule.own then 0 else area 13) else 0)
  && f.total = o_cover_sum s 15
  && Terrain_labels.figured (match side with Plains -> false | Slopes -> true) centres (rule.least < o_extent s)
       (Terrain_labels.asked rule (o_extent s) label list) sure f

(* {1 Answers} *)

let[@def] o_few (s : T.source) =
  o_extent s <= Terrain_labels.most_ground () && o_own_extent s <= Terrain_labels.most_ground ()
  && o_form_sum s 15 <= Terrain_labels.most_ground () && o_cover_sum s 15 <= Terrain_labels.most_ground ()
let[@def] o_met (s : T.source) = o_extent s <= 0 || 0 < o_own_extent s

let[@def] o_refusal_right (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : T.source) (r : refusal) =
  match r with
  | Not r -> not (of_areas r) && Old_terrain.o_right rule c s (T.Refused r)
  | Large -> not (o_few s)
  | Unseen -> not (o_met s)
  | No_area (w, l) -> T.numbers s && lacks_area s.a.corner (T.region s) w l
  | No_own_area (w, l) -> T.numbers s && lacks_area (T.own_corner s) (T.region s) w l

let[@def] o_is_answer (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (i : input) (a : answer) =
  let s = bare i in
  match a with
  | Refused r -> o_refusal_right rule c s r
  | Figures x -> T.accepted c s && all_grounded s && T.reached s && o_few s && o_met s && o_terrain_is c s x.terrain
    && o_side_is rule s Plains c.of_plains c.with_plains x.terrain.label x.terrain.safe x.plains
    && o_side_is rule s Slopes c.of_slopes c.with_slopes x.terrain.label x.terrain.safe x.slopes

