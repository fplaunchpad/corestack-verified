(* What the contract says of the figures, of single pixels and of refusals, in other words than its own. It is compiled before
   the program, so that a mistake that definition and program share is seen here. *)
open Shared_terrain
open Relief_laws
open Relief_source
module L = Landforms_spec
module T = Terrain_source

(* A pixel of the land cover in the outline has the landform of the pixel that has its centre, and that one is in the zone. So
   it has none only where the rule gives none. With 14 a position is missing, or the slope decides and is missing: a height is
   missing or no other height is on a ring, a slope is not given, or one of the four heights for it is missing. With 13 the
   slope decides and is too near to 5, 6 or 20 degrees to tell on which side it is. *)
let (landform_below @ total) (s : {s : source | all_above s}) (r : Landforms.rule) (x : scale)
    (q : {q : place | Outline_spec.belongs (grid s) (region s) q.r q.c && -1_000_000_000_000 <= q.r && q.r < 1_000_000_000_000
      && -1_000_000_000_000 <= q.c && q.c < 1_000_000_000_000}) :
    {u : unit | let i = T.row_under (own_grid s) (grid s) q.r in let j = T.column_under (own_grid s) (grid s) q.c in
      let p = { r = i; c = j } in
      0 <= i && 0 <= j && in_zone s p && landform_under s r x q = (landform_at s r x) p
      && T.Beside.holds (own_grid s) i j (Outline_spec.centre_x (grid s) q.c) (Outline_spec.centre_y (grid s) q.r)
      && ((landform_at s r x) p <> 14 || position s r.clip r.small p = L.none () || position s r.clip r.large p = L.none ()
        || slope_at s p < 0)
      && ((landform_at s r x) p <> 13 || 4 <= slope_at s p) && (landform_at s r x) p <> 12 && (landform_at s r x) p <> 15} =
  let at = nowhere s in all_above_def s; nowhere_def s q; own_row_def s q.r; own_column_def s q.c;
  (if at q then there_is at q else ());
  let i = T.row_under (own_grid s) (grid s) q.r in let j = T.column_under (own_grid s) (grid s) q.c in
  let p = { r = i; c = j } in let over = above s p in
  above_def s p q; there_is over q; in_zone_def s p; landform_under_def s r x q; landform_at_def s r x p;
  T.under_is (own_grid s) (grid s) q.r q.c;
  let t = position s r.clip r.small p in let u = position s r.clip r.large p in let v = slope_at s p in
  let a = L.place_of x.small x.limit.k t in let b = L.place_of x.large x.limit.k u in
  L.landform_def a b v; L.by_slope_def v 5 6 8 1 3; L.by_slope_def v 7 8 8 2 3

(* {1 The definitions of the contract in other words} *)

(* What is accepted: [Terrain_meaning.accepted_is] says it of outline and land cover. The heights are on the grid of their
   file, the
   landforms on [pixels], and slopes that are given are on that too, with a byte for each pixel. *)
let (accepted_is @ total) (h : how) (s : {s : source | accepted h s}) :
    {u : unit | T.accepted h.centres (plain s) && Shared_meaning.grid_says s.elevation.corner (heights_grid s)
      && Shared_meaning.grid_says s.pixels (own_grid s) && Shared_meaning.grid_says s.a.corner (grid s)
      && Shared_meaning.region_says s.outline (region s)
      && (match s.slopes with
        | Levels f -> units f.corner.x = units s.pixels.x && units f.corner.y = units s.pixels.y
          && units f.corner.dx = units s.pixels.dx
            && units f.corner.dy = units s.pixels.dy && Outline_map.whole (raster_of f)
        | Heights _ -> true)} =
  accepted_def h s; Shared_meaning.grid_is s.elevation.corner; heights_grid_def s; own_grid_def s; grid_def s; region_def s;
  T.accepted_def h.centres (plain s); T.numbers_def (plain s); T.own_corner_def (plain s); plain_def s;
  with_map_def s 0 0 Terrain_labels.none; Shared_meaning.grid_is s.pixels; Shared_meaning.grid_is s.a.corner;
  Shared_meaning.region_is s.outline; slope_grid_def s; slope_bytes_def s;
  match s.slopes with
  | Levels f ->
    same_corner_def f.corner s.pixels;
    let same (p : binary) (q : {q : binary | same_number p q}) : {u : unit | units p = units q} =
      same_number_def p q; same_units_def p q; units_def p; units_def q in
    same f.corner.x s.pixels.x; same f.corner.y s.pixels.y; same f.corner.dx s.pixels.dx; same f.corner.dy s.pixels.dy
  | Heights _ -> ()

(* Input is accepted when all of this is so, and only then. For outline and land cover see [Terrain_meaning.accepted_when]. *)
let (accepted_when @ total) (h : how) (s : source) :
    {u : unit | accepted h s = (T.accepted h.centres (plain s) && good_corner s.elevation.corner
      && even s.elevation.cells (Iarray.length s.elevation.cells)
      && (match s.slopes with
        | Levels f -> let a = f.corner in let b = s.pixels in
          same_number a.x b.x && same_number a.y b.y && same_number a.dx b.dx && same_number a.dy b.dy
          && Outline_map.whole (raster_of f)
        | Heights _ -> true))} =
  accepted_def h s; slope_grid_def s; slope_bytes_def s; all_even_def s;
  match s.slopes with Levels f -> same_corner_def f.corner s.pixels | Heights _ -> ()

(* Each row of the heights is as long as the first one. *)
let rec (as_long @ total) (g : L.grid) (n : {n : int | 0 <= n && even g n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | L.width g i = L.width g 0} =
  even_def g n; if i = n - 1 then () else as_long g (n - 1) i
[@@decreases let n : int = n in n]

(* The zone has each pixel with its centre in the outline. Any other pixel [p] of it is below a pixel [q] of the land cover
   that is
   in the outline, and has its centre. *)
let (centre_in_zone @ total) (s : source) (p : {p : place | Outline_spec.belongs (own_grid s) (region s) p.r p.c}) :
    {u : unit | in_zone s p} = in_zone_def s p
let (above_is @ total) (s : source) (p : place) (q : {q : place | let over = above s p in over q}) :
    {u : unit | Outline_spec.belongs (grid s) (region s) q.r q.c
      && T.Beside.holds (own_grid s) p.r p.c (Outline_spec.centre_x (grid s) q.c) (Outline_spec.centre_y (grid s) q.r)} =
  above_def s p q; own_row_def s q.r; own_column_def s q.c; T.under_is (own_grid s) (grid s) q.r q.c

(* It has no other pixels than these two kinds. *)
let (zone_is @ total) (s : source) (p : place) :
    {u : unit | let over = above s p in in_zone s p = (Outline_spec.belongs (own_grid s) (region s) p.r p.c || some over)} =
  in_zone_def s p

(* {1 Heights} *)

(* The height is the number of the raster in the pixel that has the centre, as it is, also below the sea. *)
let (height_found @ total) (s : source) (p : place) (i : {i : int | 0 <= i && i < 1_000_000_000})
    (j : {j : int | 0 <= j && j < 1_000_000_000 && T.Beside.holds (Shared_terrain.grid_of s.elevation.corner) i j
      (Outline_spec.centre_x (own_grid s) p.c) (Outline_spec.centre_y (own_grid s) p.r)}) :
    {u : unit | height_at s p = L.at s.elevation.cells i j && (row_next s) p.r = i + 1 && (column_next s) p.c = j + 1} =
  heights_grid_def s; height_at_def s p; row_next_def s p.r; column_next_def s p.c;
  T.under_found (heights_grid s) (own_grid s) p.r p.c i j

(* What the rings see: the heights of the zone alone with [clip], and all heights without. *)
let (seen_is @ total) (s : source) (p : place) :
    {u : unit | (seen_at s true) p = (if in_zone s p && L.is_height (height_at s p) then height_at s p else L.none ())
      && (seen_at s false) p = height_at s p} =
  seen_at_def s true p; seen_at_def s false p; zone_height_def s p

(* {1 Slopes}  One that is given is the byte of the pixel. *)
let (level_is @ total) (s : source) (f : {f : file | s.slopes === Levels f}) (p : place) :
    {u : unit | if value_of f p <= 4 && 0 <= value_of f p then slope_at s p = value_of f p else slope_at s p = L.none ()} =
  slope_at_def s p

(* One from the heights is that of row [i] and column [j] of the raster of heights, which have the centre of the pixel. It is by
   the numbers of this raster to the east, west, south and north, and the width and height of a pixel in its row [i]. *)
let (slope_is @ total) (s : source) (z : {z : sides | s.slopes === Heights z}) (p : place)
    (i : {i : int | 0 <= i && i < 1_000_000_000})
    (j : {j : int | 0 <= j && j < 1_000_000_000 && T.Beside.holds (Shared_terrain.grid_of s.elevation.corner) i j
      (Outline_spec.centre_x (own_grid s) p.c) (Outline_spec.centre_y (own_grid s) p.r)})
    (e : {h : int | h = L.at s.elevation.cells i (j + 1)}) (w : {h : int | h = L.at s.elevation.cells i (j - 1)})
    (d : {h : int | h = L.at s.elevation.cells (i + 1) j}) (u : {h : int | h = L.at s.elevation.cells (i - 1) j}) :
    {t : unit | let x = (ground_at z.east) i in let y = (ground_at z.south) i in
      slope_at s p = (if L.is_height e && L.is_height w && L.is_height d && L.is_height u
        then L.level (L.Exact.rise (e - w) (d - u) x y) (L.Exact.ground x y) else L.none ())} =
  height_found s p i j; let at = cell_at s in slope_at_def s p; Relief_spec.slope_level_def at z.east z.south { r = i; c = j };
  cell_at_def s { r = i; c = j + 1 }; cell_at_def s { r = i; c = j - 1 }; cell_at_def s { r = i + 1; c = j };
  cell_at_def s { r = i - 1; c = j }

(* Where figures are given, the pixels that slopes come from have a width and a height. *)
let (sized @ total) (s : {s : source | all_sized s}) (z : {z : sides | s.slopes === Heights z})
    (p : {p : place | Shared_meaning.in_plane p && in_zone s p})
    (i : {i : int | i = (row_next s) p.r - 1 && 0 <= i && i < Iarray.length s.elevation.cells}) :
    {u : unit | 0 < (ground_at z.east) i && 0 < (ground_at z.south) i} =
  let at = zone_unsized s in all_sized_def s; Shared_meaning.in_plane_def p; zone_unsized_def s p; unsized_def s p.r;
  if at p then there_is at p else ()

(* {1 Landforms}  By the small ring first and the large one second, each on the scale of its own sums. *)
let (landform_is @ total) (s : source) (r : Landforms.rule) (x : scale) (p : place)
    (t : {t : int | t = position s r.clip r.small p}) (u : {u : int | u = position s r.clip r.large p}) :
    {v : unit | (landform_at s r x) p = (if not (in_zone s p) then 15 else if t = L.none () || u = L.none () then 14
      else L.landform (L.place_of x.small x.limit.k t) (L.place_of x.large x.limit.k u) (slope_at s p))} =
  landform_at_def s r x p

(* {1 Pixels without a landform} *)

(* A pixel of the watershed without a position has no landform. It counts in the whole area of the watershed and in no kind of
   terrain, so in no divisor of a share either. *)
let (without_position @ total) (s : source) (r : Landforms.rule) (x : scale)
    (p : {p : place | Outline_spec.belongs (own_grid s) (region s) p.r p.c})
    (none : {u : unit | position s r.clip r.small p = L.none () || position s r.clip r.large p = L.none ()}) :
    {u : unit | (form_at s r x) p = 14 && Terrain_spec.terrain 13 = -1 && Terrain_spec.terrain 14 = -1} =
  in_zone_def s p; landform_at_def s r x p; form_at_def s r x p; Zone.meaning_def true ((landform_at s r x) p);
    Handover.no_kind ()

(* A pixel of the land cover above such a pixel is on neither side. *)
let (on_no_side @ total) (s : source) (r : Landforms.rule) (x : scale) (side : Terrain_spec.side) (tie : Terrain_spec.tie)
    (p : {p : place | (relief_at s r x) p = 13 || (relief_at s r x) p = 14}) :
    {u : unit | (side_at s r x side tie) p = 14} =
  side_at_def s r x side tie p; relief_at_def s r x p;
  let i = Outline_spec.belongs (grid s) (region s) p.r p.c in
  Zone.meaning_def i (landform_under s r x p);
  Terrain_spec.code_def side tie i ((relief_at s r x) p) (code_of (grid s) (region s) s.a p) (code_of (grid s) (region s) s.b p)
    (code_of (grid s) (region s) s.c p); Handover.no_kind ()

(* The row and column of the heights are those of the pixel that has the centre. *)
let (height_is_under @ total) (s : source) (p : {p : place | L.is_height (height_at s p)}) :
    {u : unit | let i = (row_next s) p.r - 1 in let j = (column_next s) p.c - 1 in
      T.Beside.holds (Shared_terrain.grid_of s.elevation.corner) i j (Outline_spec.centre_x (own_grid s) p.c)
        (Outline_spec.centre_y (own_grid s) p.r)
      && height_at s p = L.at s.elevation.cells i j} =
  heights_grid_def s; height_at_def s p; row_next_def s p.r; column_next_def s p.c; T.under_is (heights_grid s)
    (own_grid s) p.r p.c

(* {1 The figures}  Which choice of the caller decides what, and which pixels and areas count in each. *)

(* The small ring is the one that is called small, [clip] is that of the caller, and so is a limit that is given. *)
let (scale_is @ total) (h : how) (s : source) (f : {f : figures | right h s (Figures f)}) :
    {u : unit | let x = f.scale in let r = h.forms in
      Relief_spec.sums_at (zone_height s) x.relief && Relief_spec.sums_at (position s r.clip r.small) x.small
      && Relief_spec.sums_at (position s r.clip r.large) x.large
      && (match r.limit with Landforms.Fixed k -> x.limit.k = k | Landforms.Relief -> L.is_limit x.relief x.limit)} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in
  right_def h s (Figures f); figures_right_def h s ground own f; let x = f.scale in scale_right_def s h.forms x;
  Landforms.limit_right_def h.forms.limit x.relief x.limit x.limit.k

(* The parts of the terrain are areas of its kinds, and [total] is the area of all pixels of the watershed, with a landform or
   without. *)
let (terrain_is @ total) (h : how) (s : source) (f : {f : figures | right h s (Figures f)}) :
    {u : unit | let t = f.labels.terrain in let own = ground_at s.own_ground in let forms = form_at s h.forms f.scale in
      let kind (k : int) : int = T.kind_total s.number forms own k 15 in
      Values.item t.parts 0 = kind 0 && Values.item t.parts 1 = kind 1 && Values.item t.parts 2 = kind 2
      && Values.item t.parts 3 = kind 3 && Values.item t.parts 4 = kind 4
      && t.whole = kind 0 + kind 1 + kind 2 + kind 3 + kind 4 && t.total = T.form_area (plain s) own 15
      && Terrain_labels.figured false h.centres.of_terrain true true true t} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in let forms = form_at s h.forms f.scale in
  right_def h s (Figures f); figures_right_def h s ground own f;
  T.terrain_right_def h.centres s.number forms own (T.form_area (plain s) own 15) f.labels.terrain

(* The parts of a side are areas with the tie of the caller, and its whole has the divisor of the caller. The centres and the list
   that is asked are those for this side, and the least area is that of the caller. *)
let[@def] side_is (h : how) (s : source) (x : scale) (d : Terrain_spec.side) (centres : Terrain_spec.points) (list : int iarray)
    (label : int) (sure : bool) (p : Terrain_labels.figures) =
  let r = h.labels in let ground = ground_at s.ground in let size = T.size (plain s) ground in
  let codes = side_at s h.forms x d r.tie in let a (g : int) : int = amount s.number codes ground g in
  Values.item p.parts 0 = a 1 && Values.item p.parts 1 = a 2 && Values.item p.parts 2 = a 3 && Values.item p.parts 3 = a 4
  && Values.item p.parts 4 = a 5 && Values.item p.parts 5 = a 6 && Values.item p.parts 6 = a 7
  && p.whole = a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 + a 11 + (if r.own then 0 else a 9)
    + (if r.empty then a 12 + (if r.own then 0 else a 13) else 0)
  && p.total = T.cover_area (plain s) ground 15
  && Terrain_labels.figured (match d with Terrain_spec.Plains -> false | Terrain_spec.Slopes -> true) centres (r.least < size)
       (Terrain_labels.asked r size label list) sure p

let (figures_are @ total) (h : how) (s : source) (f : {f : figures | right h s (Figures f)}) :
    {u : unit | let t = f.labels.terrain in let c = h.centres in
      side_is h s f.scale Terrain_spec.Plains c.of_plains c.with_plains t.label t.safe f.labels.plains
      && side_is h s f.scale Terrain_spec.Slopes c.of_slopes c.with_slopes t.label t.safe f.labels.slopes} =
  let x = f.scale in let t = f.labels.terrain in let c = h.centres in let r = h.labels in let p = plain s in
  let ground = ground_at s.ground in let own = ground_at s.own_ground in
  right_def h s (Figures f); figures_right_def h s ground own f;
  let says (d : Terrain_spec.side) (centres : Terrain_spec.points) (list : int iarray)
      (y : {y : Terrain_labels.figures | let codes = side_at s h.forms x d r.tie in T.side_right r s.number codes ground
        (T.cover_area p ground 15)
            (T.size p ground) d centres list t.label t.safe y}) : {u : unit | side_is h s x d centres list t.label t.safe y} =
    let codes = side_at s h.forms x d r.tie in side_is_def h s x d centres list t.label t.safe y;
    T.side_right_def r s.number codes ground (T.cover_area p ground 15) (T.size p ground) d centres list t.label t.safe y in
  says Terrain_spec.Plains c.of_plains c.with_plains f.labels.plains;
  says Terrain_spec.Slopes c.of_slopes c.with_slopes f.labels.slopes

(* A watershed of the least area or less has no label of land cover. *)
let (least_is @ total) (h : how) (s : source) (f : {f : figures | right h s (Figures f)
      && (let ground = ground_at s.ground in T.size (plain s) ground <= h.labels.least)}) :
    {u : unit | f.labels.plains.label = -1 && f.labels.slopes.label = -1} =
  let x = f.scale in let t = f.labels.terrain in let c = h.centres in let r = h.labels in
  let ground = ground_at s.ground in let size = T.size (plain s) ground in
  figures_are h s f;
  let one (side : Terrain_spec.side) (centres : Terrain_spec.points) (list : int iarray)
      (g : {g : Terrain_labels.figures | side_is h s x side centres list t.label t.safe g}) : {u : unit | g.label = -1} =
    side_is_def h s x side centres list t.label t.safe g; Terrain_labels.asked_def r size t.label list;
    Terrain_labels.figured_def (match side with Plains -> false | Slopes -> true) centres (r.least < size)
      (Terrain_labels.asked r size t.label list) t.safe g in
  one Terrain_spec.Plains c.of_plains c.with_plains f.labels.plains;
  one Terrain_spec.Slopes c.of_slopes c.with_slopes f.labels.slopes

(* The counts are of pixels of the zone, each 1: a pixel has code 15 only outside. *)
let (counts_are @ total) (h : how) (s : source) (f : {f : figures | right h s (Figures f)}) (row : int) :
    {u : unit | let at = landform_at s h.forms f.scale in let n = f.counts in
      n.zone = everywhere at one 15 && n.untold = everywhere at one 13 && n.without = everywhere at one 14
      && n.formed = everywhere at one 1 + everywhere at one 2 + everywhere at one 3 + everywhere at one 4 + everywhere at one 5
        + everywhere at one 6 + everywhere at one 7 + everywhere at one 8 + everywhere at one 9 + everywhere at one 10
        + everywhere at one 11
      && one row = 1} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in
  right_def h s (Figures f); figures_right_def h s ground own f;
  let r = h.forms in let x = f.scale in counts_right_def s r x f.counts; one_def row;
  pixel_count_def s r x 1; pixel_count_def s r x 2; pixel_count_def s r x 3; pixel_count_def s r x 4; pixel_count_def s r x 5;
  pixel_count_def s r x 6; pixel_count_def s r x 7; pixel_count_def s r x 8; pixel_count_def s r x 9; pixel_count_def s r x 10;
  pixel_count_def s r x 11; pixel_count_def s r x 13; pixel_count_def s r x 14; pixel_count_def s r x 15

(* {1 The codes and areas are those of [Terrain_source]}  For any map that shows these landforms, in the pixels that are inside.
   So the laws of [Terrain_meaning] on years, landforms and ground areas are about these codes too. [Relief_join] uses this. *)

type shows = { of_ : source; rule : Landforms.rule; scale : scale; top : int; left : int; codes : Zone.rows }

let[@def] mapped (m : shows) : T.source = with_map m.of_ m.top m.left m.codes

let (same_codes @ total) (m : shows)
    (same : ((inside : bool) -> (p : place) -> {u : unit | Zone.meaning inside (T.landform (mapped m) p)
      = Zone.meaning inside ((landform_at m.of_ m.rule m.scale) p)}) @ total)
    (side : Terrain_spec.side) (tie : Terrain_spec.tie) (p : place) :
    {u : unit | let s = m.of_ in let r = m.rule in let x = m.scale in
      (T.form_at (mapped m)) p = (form_at s r x) p && (T.relief_at (mapped m)) p = (relief_at s r x) p
      && (T.side_at (mapped m) side tie) p = (side_at s r x side tie) p} =
  let s = m.of_ in let r = m.rule in let x = m.scale in let s' = mapped m in
  mapped_def m; with_map_def s m.top m.left m.codes; T.own_corner_def s'; T.own_grid_def s'; T.grid_def s'; T.region_def s';
  own_grid_def s; grid_def s; region_def s;
  let g = grid s in let f = own_grid s in let inside = Outline_spec.belongs g (region s) p.r p.c in
  T.form_at_def s' p; form_at_def s r x p; same (Outline_spec.belongs f (region s) p.r p.c) p;
  T.relief_at_def s' p; relief_at_def s r x p; T.landform_under_def s' p; landform_under_def s r x p;
  let i = T.row_under f g p.r in let j = T.column_under f g p.c in
  (if 0 <= i && 0 <= j then same inside { r = i; c = j } else ());
  T.side_at_def s' side tie p; side_at_def s r x side tie p

(* So each code has the same area in both. *)
let (same_areas @ total) (m : shows)
    (same : ((inside : bool) -> (p : place) -> {u : unit | Zone.meaning inside (T.landform (mapped m) p)
      = Zone.meaning inside ((landform_at m.of_ m.rule m.scale) p)}) @ total)
    (ground : (int -> int) @ total) (own : (int -> int) @ total) (side : Terrain_spec.side) (tie : Terrain_spec.tie) (g : int) :
    {u : unit | let s = m.of_ in let form = form_at s m.rule m.scale in let codes = side_at s m.rule m.scale side tie in
      T.form_area (mapped m) own g = amount s.number form own g
      && T.side_area (mapped m) ground side tie g = amount s.number codes ground g} =
  let s = m.of_ in let s' = mapped m in mapped_def m; with_map_def s m.top m.left m.codes;
  let a = T.form_at s' in let b = form_at s m.rule m.scale in
  let x = T.side_at s' side tie in let y = side_at s m.rule m.scale side tie in
  let (forms @ total) (p : place) : {u : unit | meant g (a p) = meant g (b p)} = same_codes m same side tie p in
  let (sides @ total) (p : place) : {u : unit | meant g (x p) = meant g (y p)} = same_codes m same side tie p in
  T.form_area_def s' own g; T.side_area_def s' ground side tie g; amount_same s.number a b own g forms;
  amount_same s.number x y ground g sides

(* Said for this contract itself: a pixel counts 1, or the ground area of its row on its own grid. *)
let (areas_are @ total) (s : source) (r : Landforms.rule) (x : scale) (d : Terrain_spec.side) (t : Terrain_spec.tie) (g : int)
    (row : int) :
    {u : unit | let form = form_at s r x in let codes = side_at s r x d t in
      let own = ground_at s.own_ground in let ground = ground_at s.ground in
      amount s.number form own g = (if s.number then everywhere form one g else everywhere form own g)
      && amount s.number codes ground g = (if s.number then everywhere codes one g else everywhere codes ground g)
      && one row = 1} =
  let form = form_at s r x in let codes = side_at s r x d t in
  let own = ground_at s.own_ground in let ground = ground_at s.ground in
  amount_def s.number form own g; amount_def s.number codes ground g; one_def row

(* The earliest year comes first. *)
let (years_are @ total) (h : how) (s : {s : source | accepted h s}) (r : Landforms.rule) (x : scale) (d : Terrain_spec.side)
    (t : Terrain_spec.tie) (p : {p : place | Outline_spec.belongs (grid s) (region s) p.r p.c}) :
    {u : unit | s.a.year < s.b.year && s.b.year < s.c.year
      && (side_at s r x d t) p = Terrain_spec.code d t true (Zone.meaning true (landform_under s r x p))
        (Zone.meaning true (value_of s.a p)) (Zone.meaning true (value_of s.b p)) (Zone.meaning true (value_of s.c p))} =
  accepted_def h s; plain_def s; with_map_def s 0 0 Terrain_labels.none; T.accepted_def h.centres (plain s);
  T.in_order_def (plain s); side_at_def s r x d t p; relief_at_def s r x p;
  let g = grid s in let o = region s in code_of_def g o s.a p; code_of_def g o s.b p; code_of_def g o s.c p

(* Rows and columns below are 0 for none, and up to 10^9. *)
let (line_of @ total) (s : source) (c : int) :
    {u : unit | 0 <= (own_row s) c && (own_row s) c <= 1_000_000_000 && 0 <= (own_column s) c
      && (own_column s) c <= 1_000_000_000} =
  let f = own_grid s in let g = grid s in
  own_row_def s c; own_column_def s c; T.row_under_def f g c; T.column_under_def f g c; T.lines_def f; T.columns_def f;
  let i = Place.under_of First (T.lines_of f) (T.lines_of g) c in let j = Place.under_of First (T.columns_of f)
    (T.columns_of g) c in
  Grid_spec.under_def First (T.lines f) (T.lines g) c i; Grid_spec.under_def First (T.columns f) (T.columns g) c j

(* {1 Refusals}  Each reason in the numbers of the input. For those of outline and land cover see [Terrain_meaning.refused_is]. *)
let (refused_is @ total) (h : how) (s : source) (x : {x : refusal | right h s (Refused x)}) :
    {u : unit | match x with
      | Cover r -> T.right h.labels h.centres (plain s) (T.Refused r)
        && (match r with T.Unreached _ -> false | T.Own_unreached _ -> false | _ -> true)
      | Elevation -> not (good_corner s.elevation.corner)
      | Uneven i -> 0 <= i && i < Iarray.length s.elevation.cells
        && L.width s.elevation.cells i <> L.width s.elevation.cells 0
      | Slope_grid -> (match s.slopes with
        | Levels f -> let a = f.corner in let b = s.pixels in
          not (same_number a.x b.x && same_number a.y b.y && same_number a.dx b.dx && same_number a.dy b.dy)
        | Heights _ -> false)
      | Slope_bytes -> (match s.slopes with Levels f -> not (Outline_map.whole (raster_of f)) | Heights _ -> false)
      | Before w -> Outline_answer.right (own_grid s) (region s) (Outline w) && (w.row < 0 || w.col < 0)
      | Nowhere q -> Outline_spec.belongs (grid s) (region s) q.r q.c
        && (T.row_under (own_grid s) (grid s) q.r < 0 || T.column_under (own_grid s) (grid s) q.c < 0)
      | Wide (v, w) -> Outline_answer.right (own_grid s) (region s) (Outline v)
        && Outline_answer.right (grid s) (region s) (Outline w)
        && (let r = h.forms in let u = span s v w in
          let m : int = if r.clip then 0 else if r.small.outer < r.large.outer then r.large.outer else r.small.outer in
          40_000 < u.height + 2 * m || 40_000 < u.width + 2 * m)
      | Unsized p -> in_zone s p && (match s.slopes with
        | Levels _ -> false
        | Heights z -> let i = (row_next s) p.r - 1 in 0 <= i && i < Iarray.length s.elevation.cells
          && ((ground_at z.east) i <= 0 || (ground_at z.south) i <= 0))} =
  right_def h s (Refused x);
  match x with
  | Cover r -> of_a_map_def r
  | Slope_grid -> slope_grid_def s; (match s.slopes with Levels f -> same_corner_def f.corner s.pixels | Heights _ -> ())
  | Slope_bytes -> slope_bytes_def s
  | Before w -> smallest_def s w
  | Nowhere q -> nowhere_def s q; own_row_def s q.r; own_column_def s q.c;
    line_of s q.r; line_of s q.c
  | Wide (v, w) -> smallest_def s v; too_wide_def s h.forms v w; margin_def h.forms
  | Unsized p -> zone_unsized_def s p; unsized_def s p.r
  | _ -> ()

(* Accepted input whose outline fits in a window of both grids gets figures, or one of these reasons. What makes each of them
   true is in [refused_is], here and in [Terrain_meaning]. So these are enough for figures: each row of the smallest windows has
   a ground area, both windows and all that is below the land cover lie on the landforms' grid and fit with the margin, pixels
   that slopes come from have a size, and the watershed is not too large and has a pixel of the landforms by its centre. *)
let (answered @ total) (h : how) (s : {s : source | accepted h s}) (a : {a : answer | right h s a})
    (w : {w : Outline_answer.window | Outline_answer.window_right (T.grid (plain s)) (T.region (plain s)) w})
    (v : {v : Outline_answer.window | Outline_answer.window_right (T.own_grid (plain s)) (T.region (plain s)) v}) :
    {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in match a with
      | Figures _ -> true
      | Refused (Cover (Ground w)) -> not (has_ground s.ground w.row w.height)
      | Refused (Cover (Own_ground v)) -> not (has_ground s.own_ground v.row v.height)
      | Refused (Cover Large) -> T.small (plain s) ground own = false
      | Refused (Cover Unseen) -> T.seen (plain s) ground own = false
      | Refused (Before v) -> v.row < 0 || v.col < 0 | Refused (Nowhere q) -> (nowhere s) q
      | Refused (Wide (v, w)) -> too_wide s h.forms v w | Refused (Unsized p) -> (zone_unsized s) p
      | _ -> false} =
  accepted_def h s; right_def h s a; slope_grid_def s; slope_bytes_def s;
  match a with
  | Refused (Cover r) -> of_a_map_def r; T.answered h.labels h.centres (plain s) (T.Refused r) w v;
    T.right_def h.labels h.centres (plain s) (T.Refused r); plain_def s; with_map_def s 0 0 Terrain_labels.none;
    (match r with
      | Ground w -> T.bare_def (T.grid (plain s)) (T.region (plain s)) s.ground w
      | Own_ground v -> T.bare_def (T.own_grid (plain s)) (T.region (plain s)) s.own_ground v | _ -> ())
  | Refused (Uneven i) -> all_even_def s; as_long s.elevation.cells (Iarray.length s.elevation.cells) i
  | _ -> ()
