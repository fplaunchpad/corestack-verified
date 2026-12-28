(* Terrain and land cover labels of a watershed, from the numbers and bytes of the files to the figures. *)
open Outline_spec
open Values
open Shared_terrain

(* {1 What goes in} *)

(* The landforms, each 1 to 11. They are a raster as in its file, or a map from [native/landforms], whose first pixel is in
   row [top] and
   column [left] of the grid with this [corner]. *)
type map = { corner : corner; top : int; left : int; codes : Zone.rows }
type landforms = Raster of file | Map of map

(* The outline of a watershed, a raster of land cover for each of three years, the latest last, the landforms on their own grid,
   and the ground area of a pixel for each row of both grids. With [number], shares are of numbers of pixels and not of areas. *)
type source = {
  outline : outline; a : file; b : file; c : file; landforms : landforms; ground : ground; own_ground : ground; number : bool }

let[@def] own_corner (s : source) = match s.landforms with Raster f -> f.corner | Map m -> m.corner

let[@def] grid (s : source) = grid_of s.a.corner
let[@def] own_grid (s : source) = grid_of (own_corner s)
let[@def] region (s : source) = region_of s.outline

(* {1 The landform of a pixel} *)

(* The number in a pixel of the landforms' own grid. A map has nothing in any place that it does not reach. *)
let[@def] landform (s : source) (p : place) =
  match s.landforms with
  | Raster f -> value_of f p
  | Map m ->
    if m.top <= p.r && p.r <= m.top + 40_000 && m.left <= p.c && p.c <= m.left + 40_000 then Terrain_zone.at m.codes (p.r -
      m.top) (p.c - m.left) else 14

(* One direction of a grid as [native/regrid] has it, with 10^9 pixels. Rows go south, so that places grow with them. *)
let[@def] columns (g : grid) : Grid_spec.axis =
  let h : number = g.half_width in { origin = g.west; step = Bigint.mul 2Z h; size = 1_000_000_000 }
let[@def] lines (g : grid) : Grid_spec.axis =
  let h : number = g.half_height in { origin = Bigint.neg g.north; step = Bigint.mul 2Z h; size = 1_000_000_000 }

let (columns_of @ total) (g : grid) : {a : Place.sized | a === columns g} =
  ghost_ (columns_def g; Grid_spec.good_def (columns g)); let h : number = g.half_width in { origin = g.west;
    step = Bigint.mul 2Z h; size = 1_000_000_000 }
let (lines_of @ total) (g : grid) : {a : Place.sized | a === lines g} =
  ghost_ (lines_def g; Grid_spec.good_def (lines g)); let h : number = g.half_height in { origin = Bigint.neg g.north;
    step = Bigint.mul 2Z h; size = 1_000_000_000 }

(* The column and the row of the grid [f] that hold the centres of column [c] and row [r] of [g], or -1 for one before the first.
   A centre on a line belongs to the pixel that begins there. *)
let[@def] column_under (f : grid) (g : grid) (c : int) : int = Place.under_of First (columns_of f) (columns_of g) c
let[@def] row_under (f : grid) (g : grid) (r : int) : int = Place.under_of First (lines_of f) (lines_of g) r

(* The same for the two grids of a source, and one more so that none is below 0. [Terrain_join] keeps these in lists. *)
let[@def] column_next : source -> (int -> int) @ total = fun s c -> column_under (own_grid s) (grid s) c + 1
let[@def] row_next : source -> (int -> int) @ total = fun s r -> row_under (own_grid s) (grid s) r + 1

(* The landform under the centre of a pixel of the land cover. *)
let[@def] landform_under (s : source) (p : place) =
  let r = row_under (own_grid s) (grid s) p.r in let c = column_under (own_grid s) (grid s) p.c in
  if 0 <= r && 0 <= c then landform s { r; c } else 14

(* A map has no pixel in this place, or says there that it is of another area. A raster has a value or none, and is never
   without a map. *)
let[@def] unmapped (s : source) (p : place) =
  match s.landforms with
  | Raster _ -> false
  | Map m -> not (m.top <= p.r && p.r <= m.top + 40_000 && m.left <= p.c && p.c <= m.left + 40_000
      && Terrain_zone.at m.codes (p.r - m.top) (p.c - m.left) <> 15)

(* {1 The codes of the pixels} *)

(* On the landforms' own grid. *)
let[@def] form_at (s : source) (p : place) = Zone.meaning (belongs (own_grid s) (region s) p.r p.c) (landform s p)

(* On the grid of the land cover: the landform, and the code of one side. *)
let[@def] relief_at (s : source) (p : place) = Zone.meaning (belongs (grid s) (region s) p.r p.c) (landform_under s p)

let[@def] side_at (s : source) (side : Terrain_spec.side) (tie : Terrain_spec.tie) (p : place) =
  Terrain_spec.code side tie (belongs (grid s) (region s) p.r p.c) (relief_at s p)
    (code_of (grid s) (region s) s.a p) (code_of (grid s) (region s) s.b p) (code_of (grid s) (region s) s.c p)

(* {1 Areas}  Over all pixels of the plane. With 15 for [g]: all pixels of the watershed. [ground] is the area of a pixel of each
   row of the grid of the land cover, and [own] the same for the landforms' grid. *)

(* Of the landforms, of the pixels of the land cover, and of the codes of one side. *)
let[@def] form_area (s : source) (own : (int -> int) @ total) (g : int) = amount s.number (form_at s) own g
let[@def] cover_area (s : source) (ground : (int -> int) @ total) (g : int) = amount s.number (relief_at s) ground g
let[@def] side_area (s : source) (ground : (int -> int) @ total) (side : Terrain_spec.side) (tie : Terrain_spec.tie) (g : int) =
  amount s.number (side_at s side tie) ground g

(* The ground area of the watershed, which decides whether its land cover gets a label, and the same on the landforms' grid.
   Both are areas also when shares are of numbers of pixels. *)
let[@def] size (s : source) (ground : (int -> int) @ total) = everywhere (relief_at s) ground 15
let[@def] own_size (s : source) (own : (int -> int) @ total) = everywhere (form_at s) own 15

(* The area of the landforms below [g] that are of kind [k]. [forms] is the landform of each pixel. *)
let[@def] rec kind_total (number : bool) (forms : (place -> int) @ total) (own : (int -> int) @ total) (k : int) (g : int) =
  if 0 < g then
    kind_total number forms own k (g - 1) + (if Terrain_spec.terrain (g - 1) = k then amount number forms own (g - 1) else 0)
  else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

(* {1 The figures}  For any map of landforms and of codes: ../relief has other ones. *)

let[@def] terrain_right (c : Terrain_spec.centres) (number : bool) (forms : (place -> int) @ total)
    (own : (int -> int) @ total) (total : int) (f : Terrain_labels.figures) =
  let kind (k : int) : int = kind_total number forms own k 15 in
  Iarray.length f.parts = 5 && item f.parts 0 = kind 0 && item f.parts 1 = kind 1 && item f.parts 2 = kind 2
  && item f.parts 3 = kind 3 && item f.parts 4 = kind 4
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4
  && f.total = total && Terrain_labels.figured false c.of_terrain true true true f

(* The divisor is that of [Terrain_spec.side_parts]. [size] is the ground area, and [label] and [sure] are those of the
   terrain. *)
let[@def] side_right (rule : Terrain_spec.rule) (number : bool) (codes : (place -> int) @ total) (ground : (int -> int) @ total)
    (total : int) (size : int) (side : Terrain_spec.side) (centres : Terrain_spec.points) (list : int iarray) (label : int)
    (sure : bool) (f : Terrain_labels.figures) =
  let area (g : int) : int = amount number codes ground g in
  Iarray.length f.parts = 7 && item f.parts 0 = area 1 && item f.parts 1 = area 2 && item f.parts 2 = area 3
  && item f.parts 3 = area 4 && item f.parts 4 = area 5 && item f.parts 5 = area 6 && item f.parts 6 = area 7
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4 + item f.parts 5
    + item f.parts 6 + area 8 + area 11 + (if rule.own then 0 else area 9)
    + (if rule.empty then area 12 + (if rule.own then 0 else area 13) else 0)
  && f.total = total
  && Terrain_labels.figured (match side with Plains -> false | Slopes -> true) centres (rule.least < size)
       (Terrain_labels.asked rule size label list) sure f

(* {1 What is accepted} *)

let[@def] numbers (s : source) = good_corner s.a.corner && good_corner (own_corner s) && all_taken s.outline
let[@def] in_order (s : source) = good_year s.a.year && good_year s.c.year && s.a.year < s.b.year && s.b.year < s.c.year
let[@def] one_grid (s : source) = same_grid s.a s.b && same_grid s.a s.c
let[@def] whole_files (s : source) =
  Outline_map.whole (raster_of s.a) && Outline_map.whole (raster_of s.b) && Outline_map.whole (raster_of s.c)
  && (match s.landforms with Raster f -> Outline_map.whole (raster_of f) | Map m -> 0 <= m.top && m.top <= 1_000_000_000_000
    && 0 <= m.left && m.left <= 1_000_000_000_000)

(* {1 Answers}  The pipeline takes a watershed of up to 40,000 square kilometres. *)

type refusal =
  | Numbers                                     (* a number is no multiple of the unit, or a pixel has no size *)
  | Years
  | Grids                                       (* of the three years *)
  | Bytes                                       (* a raster has another size than its data, or a map begins before its grid *)
  | Centres
  | Large
  | Outline of Outline_answer.answer            (* too large or too far, with corners that show it *)
  | Ground of Outline_answer.window             (* the smallest window, with a row that has no area *)
  | Own_outline of Outline_answer.answer        (* the same on the landforms' grid *)
  | Own_ground of Outline_answer.window
  | Unreached of place                          (* a map lacks the pixel under this one of the land cover, which is in
    the outline *)
  | Own_unreached of place                      (* or this pixel of its own grid, which is in the outline *)
  | Unseen                                      (* the outline has pixels of the land cover, and none of the landforms *)

type figures = { terrain : Terrain_labels.figures; plains : Terrain_labels.figures; slopes : Terrain_labels.figures }

type answer = Figures of figures | Refused of refusal

let[@def] accepted (c : Terrain_spec.centres) (s : source) =
  numbers s && in_order s && one_grid s && whole_files s && Terrain_spec.good_centres c

let[@def] small (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total) =
  size s ground <= Terrain_labels.most_ground () && own_size s own <= Terrain_labels.most_ground ()
  && form_area s own 15 <= Terrain_labels.most_ground () && cover_area s ground 15 <= Terrain_labels.most_ground ()

let[@def] seen (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total) =
  size s ground <= 0 || 0 < own_size s own

(* A map of landforms says something of each pixel that is asked for: those under a pixel of the land cover in the outline, and
   those with their own centre in it. 13 and 14 say that there is no landform. *)
let[@def] unreached : source -> (place -> bool) @ total = fun s q ->
  match s.landforms with
  | Raster _ -> false
  | Map _ ->
    let r = (row_next s) q.r in let c = (column_next s) q.c in
    (r < 1 || c < 1 || unmapped s { r = r - 1; c = c - 1 }) && belongs (grid s) (region s) q.r q.c
let[@def] own_unreached : source -> (place -> bool) @ total = fun s p ->
  unmapped s p && belongs (own_grid s) (region s) p.r p.c
let[@def] reached (s : source) = let at = unreached s in let own = own_unreached s in not (some at) && not (some own)

(* Each pixel of the watershed has a ground area, on both grids. *)
let[@def] grounded (s : source) = all_have_ground (relief_at s) s.ground && all_have_ground (form_at s) s.own_ground

let[@def] shows (g : grid) (o : region) (a : Outline_answer.answer) =
  match a with Outline _ -> false | _ -> Outline_answer.right g o a
let[@def] bare (g : grid) (o : region) (e : ground) (w : Outline_answer.window) =
  Outline_answer.right g o (Outline w) && not (has_ground e w.row w.height)

let[@def] figures_right (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source) (ground : (int -> int) @ total)
    (own : (int -> int) @ total) (x : figures) =
  let side (d : Terrain_spec.side) (centres : Terrain_spec.points) (list : int iarray) (f : Terrain_labels.figures) : bool =
    side_right rule s.number (side_at s d rule.tie) ground (cover_area s ground 15) (size s ground) d centres list
      x.terrain.label x.terrain.safe f in
  reached s && small s ground own && seen s ground own
  && terrain_right c s.number (form_at s) own (form_area s own 15) x.terrain
  && side Plains c.of_plains c.with_plains x.plains && side Slopes c.of_slopes c.with_slopes x.slopes

(* The ground areas are those of the lists. *)
let[@def] right (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source) (a : answer) =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in
  match a with
  | Figures x -> accepted c s && grounded s && figures_right rule c s ground own x
  | Refused Numbers -> not (numbers s)
  | Refused Years -> not (in_order s)
  | Refused Grids -> not (one_grid s)
  | Refused Bytes -> not (whole_files s)
  | Refused Centres -> not (Terrain_spec.good_centres c)
  | Refused Large -> not (small s ground own)
  | Refused (Outline o) -> shows (grid s) (region s) o
  | Refused (Own_outline o) -> shows (own_grid s) (region s) o
  | Refused (Ground w) -> bare (grid s) (region s) s.ground w
  | Refused (Own_ground w) -> bare (own_grid s) (region s) s.own_ground w
  | Refused (Unreached q) -> (unreached s) q
  | Refused (Own_unreached p) -> (own_unreached s) p
  | Refused Unseen -> not (seen s ground own)

(* {1 What it says} *)

module Beside = struct
  open Bigint
  (* The pixel in row [r] and column [c] of [f] has the point: its western and northern edges belong to it. *)
  let[@def] holds (f : grid) (r : int) (c : int) (x : number) (y : number) =
    centre_x f c - f.half_width <= x && x < centre_x f c + f.half_width && centre_y f r - f.half_height < y
      && y <= centre_y f r + f.half_height
end

module Twice_as_far = struct
  open Bigint
  (* Pixel [n] of a line from [o] with pixels of half size [h], in the doubled places of [Grid_spec]. *)
  let (line @ total) (a : Grid_spec.axis) (h : {h : number | a.step = 2Z * h}) (n : {n : int | Stdlib.( <= ) (-1) n
    && Stdlib.( <= ) n 1_000_000_000}) :
      {u : unit | Grid_spec.Twice.start a n = 2Z * (a.origin + (2Z * of_int n + 1Z) * h - h)
        && Grid_spec.Twice.start a (Stdlib.( + ) n 1) = 2Z * (a.origin + (2Z * of_int n + 1Z) * h + h)} =
    Grid_spec.Twice.start_def a n; Grid_spec.Twice.start_def a (Stdlib.( + ) n 1)
  let (middle @ total) (a : Grid_spec.axis) (h : {h : number | a.step = 2Z * h}) (n : int) :
      {u : unit | Grid_spec.Twice.centre a n = 2Z * (a.origin + (2Z * of_int n + 1Z) * h)} = Grid_spec.Twice.centre_def a n
end

(* The two rows and columns that [native/regrid] finds are of the pixel that has the centre, in the terms of the outline. *)
let (under_is @ total) (f : grid) (g : grid) (r : int) (c : int) :
    {u : unit | let i = row_under f g r in let j = column_under f g c in
      (not (0 <= i && 0 <= j) || Beside.holds f i j (centre_x g c) (centre_y g r))} =
  let i = Place.under_of First (lines_of f) (lines_of g) r in let j = Place.under_of First (columns_of f) (columns_of g) c in
  row_under_def f g r; column_under_def f g c; columns_def f; columns_def g; lines_def f; lines_def g;
  Grid_spec.under_def First (columns f) (columns g) c j; Grid_spec.under_def First (lines f) (lines g) r i;
  Grid_spec.inside_def First (columns f) j (Grid_spec.Twice.centre (columns g) c);
    Grid_spec.inside_def First (lines f) i (Grid_spec.Twice.centre (lines g) r);
  Grid_spec.reached_def First (columns f) j (Grid_spec.Twice.centre (columns g) c); Grid_spec.reached_def First (columns f)
    (j + 1) (Grid_spec.Twice.centre (columns g) c);
  Grid_spec.reached_def First (lines f) i (Grid_spec.Twice.centre (lines g) r); Grid_spec.reached_def First (lines f) (i + 1)
    (Grid_spec.Twice.centre (lines g) r);
  Twice_as_far.middle (columns g) g.half_width c; Twice_as_far.middle (lines g) g.half_height r;
  Twice_as_far.line (columns f) f.half_width j; Twice_as_far.line (lines f) f.half_height i;
  centre_x_def g c; centre_y_def g r; centre_x_def f j; centre_y_def f i; Beside.holds_def f i j (centre_x g c) (centre_y g r)

(* It is found whenever there is one, up to 10^9 rows and columns from the corner. *)
let (under_found @ total) (f : grid) (g : grid) (r : int) (c : int) (i : {i : int | 0 <= i && i < 1_000_000_000})
    (j : {j : int | 0 <= j && j < 1_000_000_000 && Beside.holds f i j (centre_x g c) (centre_y g r)}) :
    {u : unit | row_under f g r = i && column_under f g c = j} =
  let i' = Place.under_of First (lines_of f) (lines_of g) r in let j' = Place.under_of First (columns_of f) (columns_of g) c in
  let p = Grid_spec.Twice.centre (columns g) c in let q = Grid_spec.Twice.centre (lines g) r in
  row_under_def f g r; column_under_def f g c; columns_def f; columns_def g; lines_def f; lines_def g;
  Beside.holds_def f i j (centre_x g c) (centre_y g r); centre_x_def g c; centre_y_def g r; centre_x_def f j; centre_y_def f i;
  Twice_as_far.middle (columns g) g.half_width c; Twice_as_far.middle (lines g) g.half_height r;
  Twice_as_far.line (columns f) f.half_width j; Twice_as_far.line (lines f) f.half_height i;
  Grid_spec.inside_def First (columns f) j p; Grid_spec.reached_def First (columns f) j p;
    Grid_spec.reached_def First (columns f) (j + 1) p;
  Grid_spec.inside_def First (lines f) i q; Grid_spec.reached_def First (lines f) i q; Grid_spec.reached_def First (lines f)
    (i + 1) q;
  Grid_spec.under_def First (columns f) (columns g) c j'; Grid_spec.under_def First (lines f) (lines g) r i';
  Grid_laws.not_both First (columns_of f) p j; Grid_laws.not_both First (lines_of f) q i;
  if j' <> -1 then Grid_laws.unique First (columns_of f) p j j' else ();
    if i' <> -1 then Grid_laws.unique First (lines_of f) q i i' else ()

(* Accepted input with an outline that fits in some window of both grids is refused only when a row of a smallest window has no
   area, the watershed is too large or has no pixel of the landforms, or a map does not reach a pixel. The two last lines never
   come for a raster: see [raster_reached]. *)
let (answered @ total) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : {s : source | accepted c s})
    (a : {a : answer | right rule c s a})
    (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w})
    (v : {v : Outline_answer.window | Outline_answer.window_right (own_grid s) (region s) v}) :
    {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in
      match a with Figures _ -> true | Refused (Ground _) -> true | Refused (Own_ground _) -> true
      | Refused Large -> small s ground own = false | Refused Unseen -> seen s ground own = false
      | Refused (Unreached _) -> true | Refused (Own_unreached _) -> true | _ -> false} =
  accepted_def c s; right_def rule c s a;
  match a with
  | Refused (Outline o) -> shows_def (grid s) (region s) o; Outline_window.one_answer (grid s) (region s) w o
  | Refused (Own_outline o) -> shows_def (own_grid s) (region s) o; Outline_window.one_answer (own_grid s) (region s) v o
  | _ -> ()

let (raster_reached @ total) (s : source) (f : {f : file | s.landforms === Raster f}) (p : place) :
    {u : unit | (unreached s) p = false && (own_unreached s) p = false} =
  unreached_def s p; own_unreached_def s p; unmapped_def s p
