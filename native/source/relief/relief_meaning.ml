(* What the contract says of single pixels, and which input is answered. *)
open Shared_terrain
open Relief_source
module L = Landforms_spec
module T = Terrain_source

(* A pixel of the land cover in the outline has the landform of the pixel that has its centre, and that one is in the zone. So
   it has none, 13 or 14, only where the rule gives none: a height is missing, a ring is empty, or a slope that decides is
   missing or cannot be told. *)
let (landform_below @ total) (s : {s : source | all_above s}) (r : Landforms.rule) (x : scale)
    (q : {q : place | Outline_spec.belongs (grid s) (region s) q.r q.c && -1_000_000_000_000 <= q.r && q.r < 1_000_000_000_000
      && -1_000_000_000_000 <= q.c && q.c < 1_000_000_000_000}) :
    {u : unit | let i = T.row_under (own_grid s) (grid s) q.r in let j = T.column_under (own_grid s) (grid s) q.c in
      let p = { r = i; c = j } in
      0 <= i && 0 <= j && in_zone s p && landform_under s r x q = (landform_at s r x) p
      && T.Beside.holds (own_grid s) i j (Outline_spec.centre_x (grid s) q.c) (Outline_spec.centre_y (grid s) q.r)
      && ((landform_at s r x) p <> 14 || position s r.clip r.small p = L.none () || position s r.clip r.large p = L.none ()
        || slope_at s p < 0)} =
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

(* The zone has each pixel with its centre in the outline. Any other pixel [p] of it is below a pixel [q] of the land cover
   that is
   in the outline, and has its centre. *)
let (centre_in_zone @ total) (s : source) (p : {p : place | Outline_spec.belongs (own_grid s) (region s) p.r p.c}) :
    {u : unit | in_zone s p} = in_zone_def s p
let (above_is @ total) (s : source) (p : place) (q : {q : place | let over = above s p in over q}) :
    {u : unit | Outline_spec.belongs (grid s) (region s) q.r q.c
      && T.Beside.holds (own_grid s) p.r p.c (Outline_spec.centre_x (grid s) q.c) (Outline_spec.centre_y (grid s) q.r)} =
  above_def s p q; own_row_def s q.r; own_column_def s q.c; T.under_is (own_grid s) (grid s) q.r q.c

(* A slope that is given is the byte of the pixel. One from the heights takes those to the east, west, south and north, and the
   width and height of a pixel of this row. *)
let (level_is @ total) (s : source) (f : {f : file | s.slopes === Levels f}) (p : place) :
    {u : unit | if value_of f p <= 4 && 0 <= value_of f p then slope_at s p = value_of f p else slope_at s p = L.none ()} =
  slope_at_def s p
let (slope_is @ total) (s : source) (z : {z : sides | s.slopes === Heights z}) (p : place)
    (e : {h : int | L.is_height h && h = height_at s { r = p.r; c = p.c + 1 }})
    (w : {h : int | L.is_height h && h = height_at s { r = p.r; c = p.c - 1 }})
    (d : {h : int | L.is_height h && h = height_at s { r = p.r + 1; c = p.c }})
    (u : {h : int | L.is_height h && h = height_at s { r = p.r - 1; c = p.c }}) :
    {t : unit | let x = (ground_at z.east) p.r in let y = (ground_at z.south) p.r in
      slope_at s p = L.level (L.Exact.rise (e - w) (d - u) x y) (L.Exact.ground x y)} =
  let at = height_at s in slope_at_def s p; Relief_spec.slope_level_def at z.east z.south p
let (sized @ total) (s : {s : source | all_sized s}) (z : {z : sides | s.slopes === Heights z})
    (p : {p : place | Shared_meaning.in_plane p && in_zone s p}) :
    {u : unit | 0 < (ground_at z.east) p.r && 0 < (ground_at z.south) p.r} =
  let at = zone_unsized s in all_sized_def s; Shared_meaning.in_plane_def p; zone_unsized_def s p; unsized_def s p.r;
  if at p then there_is at p else ()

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

(* Accepted input whose outline fits in a window of both grids is refused only for these reasons: a row of a smallest window
   has no area, a pixel of the zone has no size, the watershed has pixels of the land cover and none of the landforms, it is
     too large or too wide with the margin, or a part of it lies
   before the grid of the landforms. *)
let (answered @ total) (h : how) (s : {s : source | accepted h s}) (a : {a : answer | right h s a})
    (w : {w : Outline_answer.window | Outline_answer.window_right (T.grid (plain s)) (T.region (plain s)) w})
    (v : {v : Outline_answer.window | Outline_answer.window_right (T.own_grid (plain s)) (T.region (plain s)) v}) :
    {u : unit | match a with
      | Figures _ -> true
      | Refused (Cover (Ground _)) -> true | Refused (Cover (Own_ground _)) -> true
      | Refused (Cover Large) -> T.small (plain s) = false | Refused (Cover Unseen) -> T.seen (plain s) = false
      | Refused (Before _) -> true | Refused (Nowhere _) -> true | Refused (Wide _) -> true | Refused (Unsized _) -> true
      | _ -> false} =
  accepted_def h s; right_def h s a;
  match a with
  | Refused (Cover r) -> of_a_map_def r; T.answered h.labels h.centres (plain s) (T.Refused r) w v
  | _ -> ()
