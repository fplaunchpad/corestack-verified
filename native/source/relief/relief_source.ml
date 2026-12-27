(* Terrain and land cover labels of a watershed, from the heights of the land to the figures. *)
open Values
open Shared_terrain
open Relief_spec
module L = Landforms_spec
module T = Terrain_source

(* {1 What goes in} *)

(* Heights in whole centimetres, row by row from the north. The first is in the corner of the grid. *)
type elevation = { corner : corner; cells : L.grid }

(* [Levels]: a byte for each pixel of the landforms' grid, 0 to 4 as in [Landforms_spec.level], and any other for no slope.
   [Heights]: from the heights on their own grid, with the width and the height of a pixel in millimetres for each row of the
   grid of the heights. *)
type sides = { east : ground; south : ground }
type slopes = Levels of file | Heights of sides

(* The landforms are made on the grid with the corner [pixels]. The rest is as in [Terrain_source]: the outline, land cover of
   three years, the ground areas on the grid of the land cover, and [own_ground] on that of the landforms. *)
type source = {
  outline : outline; a : file; b : file; c : file; elevation : elevation; pixels : corner; slopes : slopes; ground : ground;
  own_ground : ground; number : bool }

(* What the caller chooses for the landforms and for the labels. *)
type how = { forms : Landforms.rule; labels : Terrain_spec.rule; centres : Terrain_spec.centres }

(* What [Terrain_source] says of the outline, the land cover and the ground areas is said of this source, which has no
   landforms. *)
let[@def] with_map (s : source) (top : int) (left : int) (codes : Zone.rows) : T.source =
  { outline = s.outline; a = s.a; b = s.b; c = s.c; landforms = T.Map { corner = s.pixels; top; left; codes };
    ground = s.ground; own_ground = s.own_ground; number = s.number }
let[@def] plain (s : source) : T.source = with_map s 0 0 Terrain_labels.none

let[@def] grid (s : source) = grid_of s.a.corner
let[@def] own_grid (s : source) = grid_of s.pixels
let[@def] heights_grid (s : source) = grid_of s.elevation.corner
let[@def] region (s : source) = region_of s.outline

(* {1 The landform of a pixel}  Places [p] are of the landforms' own grid. *)

(* The row and column of the landforms' grid under a pixel of the land cover, one more, and 0 for none. *)
let[@def] own_row : source -> (int -> int) @ total = fun s r -> T.row_under (own_grid s) (grid s) r + 1
let[@def] own_column : source -> (int -> int) @ total = fun s c -> T.column_under (own_grid s) (grid s) c + 1

(* The pixel [q] of the land cover has its centre in the outline and in the pixel [p] of the landforms. *)
let[@def] above : source -> place -> (place -> bool) @ total = fun s p q ->
  Outline_spec.belongs (grid s) (region s) q.r q.c && 1 <= (own_row s) q.r && 1 <= (own_column s) q.c
  && (own_row s) q.r - 1 = p.r && (own_column s) q.c - 1 = p.c

(* The pixels that get a landform, and that mean, deviation, limit and rings are taken over: those with their centre in the
   outline, and those that have the centre of a pixel of the land cover that is in the outline. *)
let[@def] in_zone (s : source) (p : place) =
  let over = above s p in Outline_spec.belongs (own_grid s) (region s) p.r p.c || some over

(* The row and column of the heights that have the centre of the pixel, one more so that none is below 0. *)
let[@def] row_next : source -> (int -> int) @ total = fun s r -> T.row_under (heights_grid s) (own_grid s) r + 1
let[@def] column_next : source -> (int -> int) @ total = fun s c -> T.column_under (heights_grid s) (own_grid s) c + 1

(* The height under the centre of the pixel, also outside the watershed. *)
let[@def] height_at (s : source) (p : place) : int =
  let r : int = (row_next s) p.r in let c : int = (column_next s) p.c in
  if 1 <= r && 1 <= c then L.at s.elevation.cells (r - 1) (c - 1) else L.none ()

(* The heights of these pixels alone. *)
let[@def] zone_height : source -> (place -> int) @ total = fun s p ->
  let h : int = height_at s p in if in_zone s p && L.is_height h then h else L.none ()

(* What the rings see: with [clip] these pixels alone. *)
let[@def] seen_at (s : source) (clip : bool) (p : place) : int = if clip then (zone_height s) p else height_at s p

(* Only these pixels have a position. *)
let[@def] position (s : source) (clip : bool) (k : L.ring) (p : place) : int =
  if in_zone s p then position_at (seen_at s clip) k p else L.none ()

(* The number of the raster of heights in its row [q.r] and column [q.c], and none beyond it. *)
let[@def] cell_at : source -> (place -> int) @ total = fun s q -> L.at s.elevation.cells q.r q.c

(* A slope from heights is that of the pixel of the heights that has the centre, from the four next to it there. *)
let[@def] slope_at (s : source) (p : place) : int =
  match s.slopes with
  | Levels f -> let v : int = value_of f p in if 0 <= v && v <= 4 then v else L.none ()
  | Heights z ->
    let r : int = (row_next s) p.r in let c : int = (column_next s) p.c in let at = cell_at s in
    if 1 <= r && 1 <= c then slope_level at z.east z.south { r = r - 1; c = c - 1 } else L.none ()

(* The limit with the powers of ten that show it, and number, sum and squares of the heights and of the two positions of the
   zone. They are figures that are reported. *)
type scale = { limit : L.limit; relief : L.sums; small : L.sums; large : L.sums }

let[@def] scale_right (s : source) (r : Landforms.rule) (x : scale) =
  sums_at (zone_height s) x.relief && sums_at (position s r.clip r.small) x.small && sums_at (position s r.clip r.large) x.large
  && Landforms.limit_right r.limit x.relief x.limit x.limit.k

(* 1 to 11. 13: the slope decides and is too near to a limit to tell. 14: no position, or the slope decides and there is none.
   15: not in the zone. *)
let[@def] landform_at : source -> Landforms.rule -> scale -> (place -> int) @ total = fun s r x p ->
  if in_zone s p then
    let t : int = position s r.clip r.small p in let u : int = position s r.clip r.large p in
    if t = L.none () || u = L.none () then 14
    else L.landform (L.place_of x.small x.limit.k t) (L.place_of x.large x.limit.k u) (slope_at s p)
  else 15

(* {1 How much of the zone has a landform}  Numbers of pixels: all of them, those with one of the landforms 1 to 11, with 13,
   and with 14. Limits, positions and labels are of what is there, so these belong beside them. *)

type counts = { zone : int; formed : int; untold : int; without : int }

let[@def] one : int -> int = fun _ -> 1
let[@def] pixel_count (s : source) (r : Landforms.rule) (x : scale) (g : int) = everywhere (landform_at s r x) one g

let[@def] counts_right (s : source) (r : Landforms.rule) (x : scale) (n : counts) =
  let of_ (g : int) : int = pixel_count s r x g in
  n.zone = of_ 15 && n.untold = of_ 13 && n.without = of_ 14
  && n.formed = of_ 1 + of_ 2 + of_ 3 + of_ 4 + of_ 5 + of_ 6 + of_ 7 + of_ 8 + of_ 9 + of_ 10 + of_ 11

(* {1 The codes of the pixels} *)

let[@def] form_at (s : source) (r : Landforms.rule) (x : scale) (p : place) =
  Zone.meaning (Outline_spec.belongs (own_grid s) (region s) p.r p.c) ((landform_at s r x) p)

(* Under the centre of a pixel of the land cover. One in the outline has its landform here, for the pixel below it is in the
   zone: see [landform_below] in [Relief_meaning]. *)
let[@def] landform_under (s : source) (r : Landforms.rule) (x : scale) (p : place) : int =
  let i : int = T.row_under (own_grid s) (grid s) p.r in let j : int = T.column_under (own_grid s) (grid s) p.c in
  if 0 <= i && 0 <= j then (landform_at s r x) { r = i; c = j } else 14

let[@def] relief_at (s : source) (r : Landforms.rule) (x : scale) (p : place) =
  Zone.meaning (Outline_spec.belongs (grid s) (region s) p.r p.c) (landform_under s r x p)

let[@def] side_at (s : source) (r : Landforms.rule) (x : scale) (side : Terrain_spec.side) (tie : Terrain_spec.tie) (p : place) =
  Terrain_spec.code side tie (Outline_spec.belongs (grid s) (region s) p.r p.c) (relief_at s r x p)
    (code_of (grid s) (region s) s.a p) (code_of (grid s) (region s) s.b p) (code_of (grid s) (region s) s.c p)

(* {1 Areas and figures}  As in [Terrain_source], with these codes. *)

let[@def] form_area (s : source) (r : Landforms.rule) (x : scale) (g : int) =
  everywhere (form_at s r x) (T.weigh s.number s.own_ground) g
let[@def] side_area (s : source) (r : Landforms.rule) (x : scale) (side : Terrain_spec.side) (tie : Terrain_spec.tie) (g : int) =
  everywhere (side_at s r x side tie) (T.weigh s.number s.ground) g

let[@def] rec kind_total (s : source) (r : Landforms.rule) (x : scale) (k : int) (g : int) =
  if 0 < g then
    kind_total s r x k (g - 1) + (if Terrain_spec.terrain (g - 1) = k then form_area s r x (g - 1) else 0)
  else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

let[@def] terrain_right (h : how) (s : source) (x : scale) (f : Terrain_labels.figures) =
  let kind (k : int) : int = kind_total s h.forms x k 15 in
  Iarray.length f.parts = 5 && item f.parts 0 = kind 0 && item f.parts 1 = kind 1 && item f.parts 2 = kind 2
  && item f.parts 3 = kind 3 && item f.parts 4 = kind 4
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4
  && f.total = T.form_area (plain s) 15 && Terrain_labels.figured false h.centres.of_terrain true true true f

let[@def] side_right (h : how) (s : source) (x : scale) (side : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) =
  let area (g : int) : int = side_area s h.forms x side h.labels.tie g in
  Iarray.length f.parts = 7 && item f.parts 0 = area 1 && item f.parts 1 = area 2 && item f.parts 2 = area 3
  && item f.parts 3 = area 4 && item f.parts 4 = area 5 && item f.parts 5 = area 6 && item f.parts 6 = area 7
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4 + item f.parts 5
    + item f.parts 6 + area 8 + area 11 + (if h.labels.own then 0 else area 9)
    + (if h.labels.empty then area 12 + (if h.labels.own then 0 else area 13) else 0)
  && f.total = T.cover_area (plain s) 15
  && Terrain_labels.figured (match side with Plains -> false | Slopes -> true) centres (h.labels.least < T.size (plain s))
       (Terrain_labels.asked h.labels (T.size (plain s)) label list) sure f

(* {1 What is accepted} *)

let[@def] same_corner (a : corner) (b : corner) =
  same_number a.x b.x && same_number a.y b.y && same_number a.dx b.dx && same_number a.dy b.dy

let[@def] slope_grid (s : source) = match s.slopes with Levels f -> same_corner f.corner s.pixels | Heights _ -> true
let[@def] slope_bytes (s : source) = match s.slopes with Levels f -> Outline_map.whole (raster_of f) | Heights _ -> true

(* The first [n] rows of the heights are as long as the first one. *)
let[@def] rec even (g : L.grid) (n : int) = if 0 < n then L.width g (n - 1) = L.width g 0 && even g (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] all_even (s : source) = even s.elevation.cells (Iarray.length s.elevation.cells)

let[@def] accepted (h : how) (s : source) =
  T.accepted h.centres (plain s) && good_corner s.elevation.corner && all_even s && slope_grid s && slope_bytes s

(* The slopes of row [r] need the size of a pixel in the row of the heights below it, and there is none. *)
let[@def] unsized (s : source) (r : int) =
  match s.slopes with
  | Levels _ -> false
  | Heights z -> let i : int = (row_next s) r in 1 <= i && i <= Iarray.length s.elevation.cells
    && not (0 < (ground_at z.east) (i - 1) && 0 < (ground_at z.south) (i - 1))
let[@def] zone_unsized : source -> (place -> bool) @ total = fun s p -> unsized s p.r && in_zone s p
let[@def] all_sized (s : source) = let at = zone_unsized s in not (some at)

(* A pixel of the land cover in the outline has a centre before the first pixel of the landforms' grid, or 10^9 after it. *)
let[@def] nowhere : source -> (place -> bool) @ total = fun s q ->
  ((own_row s) q.r < 1 || (own_column s) q.c < 1) && Outline_spec.belongs (grid s) (region s) q.r q.c
let[@def] all_above (s : source) = let at = nowhere s in not (some at)

(* How far beyond the window the rings look. *)
let[@def] margin (r : Landforms.rule) = if r.clip then 0 else if r.small.outer < r.large.outer then r.large.outer else
    r.small.outer

(* The smallest rows and columns with the window [v] on the landforms' grid and all that is below the window [w] of the land
   cover. *)
type span = { row : int; col : int; height : int; width : int }
let[@def] span (s : source) (v : Outline_answer.window) (w : Outline_answer.window) : span =
  let at_row = own_row s in let at_column = own_column s in
  let row : int = lowest at_row w.row w.height v.row in let col : int = lowest at_column w.col w.width v.col in
  { row; col; height = highest at_row w.row w.height (v.row + v.height - 1) - row + 1;
    width = highest at_column w.col w.width (v.col + v.width - 1) - col + 1 }

(* {1 Answers} *)

type refusal =
  | Cover of T.refusal                          (* for a reason of [Terrain_source] *)
  | Elevation                                   (* a number of its corner is not taken, or a pixel has no size *)
  | Uneven of int                               (* this row of the heights is not as long as the first one *)
  | Slope_grid                                  (* the slopes are on another grid than the landforms *)
  | Slope_bytes
  | Before of Outline_answer.window             (* the smallest window begins before the first pixel of the landforms' grid *)
  | Nowhere of place                            (* a pixel of the land cover in the outline that is above no pixel *)
  | Wide of Outline_answer.window * Outline_answer.window  (* the smallest of both grids: [span] and the margin pass 40,000 *)
  | Unsized of place                            (* a pixel of the zone without a size *)

(* In each of the three figures of [labels], [safe] says one thing alone: the label would be the same if shares were not
   rounded. It is so when nothing has a landform, too. How much of the zone has one is in [counts]. *)
type figures = { labels : T.figures; scale : scale; counts : counts }
type answer = Figures of figures | Refused of refusal

let[@def] smallest (s : source) (w : Outline_answer.window) = Outline_answer.right (own_grid s) (region s) (Outline w)

let[@def] too_wide (s : source) (r : Landforms.rule) (v : Outline_answer.window) (w : Outline_answer.window) =
  let u : span = span s v w in 40_000 < u.height + 2 * margin r || 40_000 < u.width + 2 * margin r

(* The reasons that [Terrain_source] has for a map of landforms. None is given here: the map is made to reach all pixels. *)
let[@def] of_a_map (r : T.refusal) = match r with T.Unreached _ -> true | T.Own_unreached _ -> true | _ -> false

let[@def] right (h : how) (s : source) (a : answer) =
  match a with
  | Figures { labels = f; scale = x; counts = n } ->
    accepted h s && T.grounded (plain s) && T.small (plain s) && T.seen (plain s) && all_above s && all_sized s
      && scale_right s h.forms x && counts_right s h.forms x n
    && terrain_right h s x f.terrain
    && side_right h s x Plains h.centres.of_plains h.centres.with_plains f.terrain.label f.terrain.safe f.plains
    && side_right h s x Slopes h.centres.of_slopes h.centres.with_slopes f.terrain.label f.terrain.safe f.slopes
  | Refused (Cover r) -> not (of_a_map r) && T.right h.labels h.centres (plain s) (T.Refused r)
  | Refused Elevation -> not (good_corner s.elevation.corner)
  | Refused (Uneven i) -> let g = s.elevation.cells in 0 <= i && i < Iarray.length g && L.width g i <> L.width g 0
  | Refused Slope_grid -> not (slope_grid s)
  | Refused Slope_bytes -> not (slope_bytes s)
  | Refused (Before w) -> smallest s w && (w.row < 0 || w.col < 0)
  | Refused (Nowhere q) -> (nowhere s) q
  | Refused (Wide (v, w)) -> smallest s v && Outline_answer.right (grid s) (region s) (Outline w) && too_wide s h.forms v w
  | Refused (Unsized p) -> (zone_unsized s) p
