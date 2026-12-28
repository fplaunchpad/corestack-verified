(* The figures of terrain_source.ml before the area became an argument, word for word. *)
open Outline_spec
open Values
open Shared_terrain
open Terrain_source

(* {1 Areas}  Over all pixels of the plane. With 15 for [g]: all pixels of the watershed. *)

(* What a pixel of row [r] counts. *)
let[@def] o_weigh (number : bool) (g : ground) (r : int) = if number then 1 else (ground_at g) r

let[@def] o_form_area (s : source) (g : int) = everywhere (form_at s) (o_weigh s.number s.own_ground) g
let[@def] o_cover_area (s : source) (g : int) = everywhere (relief_at s) (o_weigh s.number s.ground) g
let[@def] o_side_area (s : source) (side : Terrain_spec.side) (tie : Terrain_spec.tie) (g : int) =
  everywhere (side_at s side tie) (o_weigh s.number s.ground) g

(* The ground area of the watershed, which decides whether its land cover gets a label, and the same on the landforms' grid.
   Both are areas also when shares are of numbers of pixels. *)
let[@def] o_size (s : source) = everywhere (relief_at s) (ground_at s.ground) 15
let[@def] o_own_size (s : source) = everywhere (form_at s) (ground_at s.own_ground) 15

(* The area of the landforms below [g] that are of kind [k]. *)
let[@def] rec o_kind_total (s : source) (k : int) (g : int) =
  if 0 < g then o_kind_total s k (g - 1) + (if Terrain_spec.terrain (g - 1) = k then o_form_area s (g - 1) else 0) else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

(* {1 The figures} *)

let[@def] o_terrain_right (c : Terrain_spec.centres) (s : source) (f : Terrain_labels.figures) =
  Iarray.length f.parts = 5 && item f.parts 0 = o_kind_total s 0 15 && item f.parts 1 = o_kind_total s 1 15
    && item f.parts 2 = o_kind_total s 2 15
  && item f.parts 3 = o_kind_total s 3 15 && item f.parts 4 = o_kind_total s 4 15
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4
  && f.total = o_form_area s 15 && Terrain_labels.figured false c.of_terrain true true true f

(* The divisor is that of [Terrain_spec.side_parts]. [label] and [sure] are those of the terrain. *)
let[@def] o_side_right (rule : Terrain_spec.rule) (s : source) (side : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray)
    (label : int) (sure : bool) (f : Terrain_labels.figures) =
  Iarray.length f.parts = 7
  && item f.parts 0 = o_side_area s side rule.tie 1 && item f.parts 1 = o_side_area s side rule.tie 2
    && item f.parts 2 = o_side_area s side rule.tie 3
  && item f.parts 3 = o_side_area s side rule.tie 4 && item f.parts 4 = o_side_area s side rule.tie 5
    && item f.parts 5 = o_side_area s side rule.tie 6
  && item f.parts 6 = o_side_area s side rule.tie 7
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4 + item f.parts 5 + item
    f.parts 6
    + o_side_area s side rule.tie 8 + o_side_area s side rule.tie 11 + (if rule.own then 0 else o_side_area s side rule.tie 9)
    + (if rule.empty then o_side_area s side rule.tie 12 + (if rule.own then 0 else o_side_area s side rule.tie 13) else 0)
  && f.total = o_cover_area s 15
  && Terrain_labels.figured (match side with Plains -> false | Slopes -> true) centres (rule.least < o_size s)
       (Terrain_labels.asked rule (o_size s) label list) sure f

let[@def] o_small (s : source) =
  o_size s <= Terrain_labels.most_ground () && o_own_size s <= Terrain_labels.most_ground ()
  && o_form_area s 15 <= Terrain_labels.most_ground () && o_cover_area s 15 <= Terrain_labels.most_ground ()

let[@def] o_seen (s : source) = o_size s <= 0 || 0 < o_own_size s

let[@def] o_right (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source) (a : answer) =
  match a with
  | Figures x -> accepted c s && grounded s && reached s && o_small s && o_seen s && o_terrain_right c s x.terrain
    && o_side_right rule s Plains c.of_plains c.with_plains x.terrain.label x.terrain.safe x.plains
    && o_side_right rule s Slopes c.of_slopes c.with_slopes x.terrain.label x.terrain.safe x.slopes
  | Refused Numbers -> not (numbers s)
  | Refused Years -> not (in_order s)
  | Refused Grids -> not (one_grid s)
  | Refused Bytes -> not (whole_files s)
  | Refused Centres -> not (Terrain_spec.good_centres c)
  | Refused Large -> not (o_small s)
  | Refused (Outline o) -> shows (grid s) (region s) o
  | Refused (Own_outline o) -> shows (own_grid s) (region s) o
  | Refused (Ground w) -> bare (grid s) (region s) s.ground w
  | Refused (Own_ground w) -> bare (own_grid s) (region s) s.own_ground w
  | Refused (Unreached q) -> (unreached s) q
  | Refused (Own_unreached p) -> (own_unreached s) p
  | Refused Unseen -> not (o_seen s)

