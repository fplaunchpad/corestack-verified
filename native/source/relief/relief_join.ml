(* The program: from heights to the labels, by [native/landforms] and [native/source/terrain]. *)
open Outline_spec
open Values
open Shared_sums
open Shared_terrain
open Relief_spec
open Relief_laws
open Relief_source
open Relief_meaning
module L = Landforms_spec
module T = Terrain_source

(* {1 The three maps that [native/landforms] takes} *)

type what = Height | Zone_ | Slope

let[@def] number_of (what : what) (s : source) (p : place) : int =
  match what with Height -> height_at s p | Zone_ -> if in_zone s p then 1 else 0 | Slope -> if in_zone s p then slope_at s p
    else L.none ()

module Cells_ = struct
  type key = { s : source; what : what; r : int; left : int }
  type elem = L.cell
  let[@def] test (k : key) (j : int) (v : L.cell) = let v : int = v in v = number_of k.what k.s { r = k.r; c = k.left + j }
end
module Cells = Filled.Filled (Cells_)

module Lines_ = struct
  type key = { of_ : source; part : what; top : int; west : int; wide : int }
  type elem = L.line
  let[@def] test (k : key) (i : int) (l : L.line) =
    Iarray.length l = k.wide && Cells.all { s = k.of_; what = k.part; r = k.top + i; left = k.west } 0 l k.wide
end
module Lines = Filled.Filled (Lines_)

(* The first row and column of a map, and its size. *)
type box = { top : int; left : int; high : {n : int | 0 <= n && n <= 40_000}; wide : {n : int | 0 <= n && n <= 40_000} }

let[@def] filled (what : what) (s : source) (b : box) (g : L.grid) =
  Iarray.length g = b.high && Lines.all { of_ = s; part = what; top = b.top; west = b.left; wide = b.wide } 0 g b.high

let map (what : what) (s : source) (b : box) (value : (p : place) -> {v : L.cell | v = number_of what s p}) :
    {g : L.grid | filled what s b g} =
  let lines : Lines_.key = { of_ = s; part = what; top = b.top; west = b.left; wide = b.wide } in
  let line (i : {i : int | 0 <= i && i < b.high}) : {l : L.line | Lines_.test lines i l} =
    let r = b.top + i in let cells : Cells_.key = { s; what; r; left = b.left } in
    let one (j : {j : int | 0 <= j && j < b.wide}) : {v : L.cell | Cells_.test cells j v} =
      let v = value { r; c = b.left + j } in ghost_ (Cells_.test_def cells j v); v in
    let l : L.line = Cells.fill cells b.wide one 0 b.wide in
    ghost_ (Lines_.test_def lines i l); l in
  let g : L.grid = Lines.fill lines b.high line 0 b.high in
  ghost_ (filled_def what s b g); g

let (row_width @ total) (what : what) (s : source) (b : box) (g : {g : L.grid | filled what s b g}) (i : {i : int | 0 <= i
    && i < b.high}) :
    {u : unit | L.width g i = b.wide} =
  let lines : Lines_.key = { of_ = s; part = what; top = b.top; west = b.left; wide = b.wide } in
  filled_def what s b g; Lines.at lines 0 g b.high i; Lines.good_def lines 0 g i;
    Lines_.test_def lines i (Iarray.Refined.get g i);
  L.width_def g i

let (number_there @ total) (what : what) (s : source) (b : box) (g : {g : L.grid | filled what s b g})
    (i : {i : int | 0 <= i && i < b.high}) (j : {j : int | 0 <= j && j < b.wide}) :
    {u : unit | L.at g i j = number_of what s { r = b.top + i; c = b.left + j }} =
  let lines : Lines_.key = { of_ = s; part = what; top = b.top; west = b.left; wide = b.wide } in
  filled_def what s b g; Lines.at lines 0 g b.high i; Lines.good_def lines 0 g i; let l = Iarray.Refined.get g i in
  Lines_.test_def lines i l; let cells : Cells_.key = { s; what; r = b.top + i; left = b.left } in
  Cells.at cells 0 l b.wide j; Cells.good_def cells 0 l j; Cells_.test_def cells j (Iarray.Refined.get l j);
  L.at_def g i j; L.cell_of_def l j

let (nothing_there @ total) (what : what) (s : source) (b : box) (g : {g : L.grid | filled what s b g}) (i : int)
    (j : {j : int | i < 0 || b.high <= i || j < 0 || b.wide <= j}) : {u : unit | L.at g i j = L.none ()} =
  filled_def what s b g; L.width_def g i;
  if 0 <= i && i < b.high then row_width what s b g i else (); Ring.beyond g i j

(* {1 What an answer of [native/landforms] says of the places} *)

type seen = { v : Outline_answer.window; w : Outline_answer.window; u : span; b : box; m : Landforms.maps; o : Landforms.outcome }

let[@def] scale_of (o : Landforms.outcome) : scale =
  { limit = o.shown; relief = o.relief; small = o.small_sums; large = o.large_sums }

(* The windows of the outline on both grids, the rows and columns of the zone, and these with a margin that has the rings. *)
let[@def] made (r : Landforms.rule) (s : source) (d : seen) =
  let v : Outline_answer.window = d.v in let w : Outline_answer.window = d.w in let u : span = d.u in let b : box = d.b in
  Outline_answer.window_right (own_grid s) (region s) v && Outline_answer.window_right (grid s) (region s) w
  && 0 <= v.row && 0 <= v.col 
  && (let k : span = span s v w in u.row = k.row && u.col = k.col && u.height = k.height && u.width = k.width)
  && b.top = u.row - margin r && b.left = u.col - margin r && b.high = u.height + 2 * margin r && b.wide = u.width + 2 * margin r
  && filled Height s b d.m.heights && filled Zone_ s b d.m.zone && filled Slope s b d.m.slopes
  && Landforms.right r d.m d.o && d.o.status = 0

let (margin_is @ total) (r : Landforms.rule) :
    {u : unit | 0 <= margin r && margin r <= 100 && (r.clip || (r.small.outer <= margin r && r.large.outer <= margin r))
      && (not r.clip || margin r = 0)} =
  margin_def r; let _ : {n : int | n = r.small.outer && 0 <= n && n <= 100} = r.small.outer in
  let _ : {n : int | n = r.large.outer && 0 <= n && n <= 100} = r.large.outer in ()

(* {2 The rows and columns of the zone} *)

type start = {v : Outline_answer.window | 0 <= v.row && v.row <= 999_999_999_999 && 0 <= v.col && v.col <= 999_999_999_999
  && 0 <= v.height && v.height <= 40_000 && 0 <= v.width && v.width <= 40_000
  && v.row + v.height <= 999_999_999_999 && v.col + v.width <= 999_999_999_999}
type few_lines = {w : Outline_answer.window | 0 <= w.height && w.height <= 40_000 && 0 <= w.width && w.width <= 40_000}

(* Row [i] and column [j] of the window of the land cover are above rows and columns of the span. *)
let (span_has @ total) (s : source) (v : start) (w : few_lines) (i : {i : int | i < w.height}) (j : {j : int | j < w.width}) :
    {u : unit | let u = span s v w in
      0 <= u.row && u.row <= v.row && v.row + v.height <= u.row + u.height && u.row + u.height <= 1_000_000_000_000
      && 0 <= u.col && u.col <= v.col && v.col + v.width <= u.col + u.width && u.col + u.width <= 1_000_000_000_000
      && 0 <= u.height && u.height <= 1_000_000_000_000 && 0 <= u.width && u.width <= 1_000_000_000_000
      && (let r = (own_row s) (w.row + i) in i < 0 || r < 1 || (u.row <= r - 1 && r - 1 < u.row + u.height))
      && (let c = (own_column s) (w.col + j) in j < 0 || c < 1 || (u.col <= c - 1 && c - 1 < u.col + u.width))} =
  let at_row = own_row s in let at_column = own_column s in span_def s v w;
  let (row @ total) (i : int) : {u : unit | 0 <= at_row i && at_row i <= 1_000_000_000} = line_of s i in
  let (column @ total) (i : int) : {u : unit | 0 <= at_column i && at_column i <= 1_000_000_000} = line_of s i in
  lowest_is at_row w.row w.height v.row i; highest_is at_row w.row w.height (v.row + v.height - 1) row i;
  lowest_is at_column w.col w.width v.col j; highest_is at_column w.col w.width (v.col + v.width - 1) column j

(* A pixel of the land cover that is in the outline is in its window. *)
let (cover_in @ total) (s : source) (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w})
    (q : {q : place | Outline_spec.belongs (grid s) (region s) q.r q.c}) :
    {u : unit | w.row <= q.r && q.r < w.row + w.height && w.col <= q.c && q.c < w.col + w.width
      && -1_000_000_000_000 <= q.r && q.r < 1_000_000_000_000 && -1_000_000_000_000 <= q.c && q.c < 1_000_000_000_000} =
  Outline_answer.window_right_def (grid s) (region s) w; out_def w.row w.height w.col w.width q.r q.c;
  if out w.row w.height w.col w.width q.r q.c then beyond (grid s) (region s) w q.r q.c else ()

let (span_is @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d}) :
    {u : unit | 0 <= d.u.row && d.u.row <= 999_999_999_999 && 0 <= d.u.col && d.u.col <= 999_999_999_999
      && d.u.height <= 40_000 && d.u.width <= 40_000 && d.u.row + d.u.height <= 1_000_000_000_000
      && d.u.col + d.u.width <= 1_000_000_000_000 && 0 <= d.u.height && 0 <= d.u.width} =
  made_def r s d; let v = d.v in let w = d.w in
  Outline_answer.window_right_def (own_grid s) (region s) v; Outline_answer.window_right_def (grid s) (region s) w;
  span_has s v w (-1) (-1); margin_is r; let b = d.b in
  let _ : {n : int | n = b.high && n <= 40_000} = b.high in let _ : {n : int | n = b.wide && n <= 40_000} = b.wide in ()

(* A pixel of the zone is in the span. *)
let (zone_in @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d}) (p : {p : place | in_zone s p}) :
    {u : unit | d.u.row <= p.r && p.r < d.u.row + d.u.height && d.u.col <= p.c && p.c < d.u.col + d.u.width} =
  made_def r s d; in_zone_def s p; let v = d.v in let w = d.w in let u = d.u in
  Outline_answer.window_right_def (own_grid s) (region s) v; Outline_answer.window_right_def (grid s) (region s) w;
  span_has s v w (-1) (-1); out_def v.row v.height v.col v.width p.r p.c;
  if Outline_spec.belongs (own_grid s) (region s) p.r p.c then
    (if out v.row v.height v.col v.width p.r p.c then beyond (own_grid s) (region s) v p.r p.c else ())
  else if u.row <= p.r && p.r < u.row + u.height && u.col <= p.c && p.c < u.col + u.width then ()
  else begin
    let over = above s p in
    let (none @ total) (q : place) : {u : unit | over q = false} =
      above_def s p q;
      if over q then begin cover_in s w q; span_has s v w (q.r - w.row) (q.c - w.col) end else () in
    there_is_none over none
  end

let (zone_there @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d}) (i : int) (j : int) :
    {u : unit | (L.at d.m.zone i j = 1) = (0 <= i && i < d.b.high && 0 <= j && j < d.b.wide && in_zone s { r = d.b.top + i;
      c = d.b.left + j })} =
  made_def r s d; let b = d.b in
  if 0 <= i && i < b.high && 0 <= j && j < b.wide then begin
    number_there Zone_ s b d.m.zone i j; number_of_def Zone_ s { r = b.top + i; c = b.left + j }
  end else nothing_there Zone_ s b d.m.zone i j

(* The heights that the rings see. *)
let (clipped_there @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d})
    (i : {i : int | 0 <= i && i < d.b.high}) (j : {j : int | 0 <= j && j < d.b.wide}) :
    {u : unit | L.at d.o.clipped i j = (zone_height s) { r = d.b.top + i; c = d.b.left + j }} =
  made_def r s d; let b = d.b in let p = { r = b.top + i; c = b.left + j } in
  Landforms_laws.clipped_at r d.m d.o i j; zone_there r s d i j; number_there Height s b d.m.heights i j;
  number_of_def Height s p; zone_height_def s p

let (seen_there @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d})
    (k : {k : L.ring | k.outer <= margin r || r.clip})
    (i : int) (j : {j : int | L.at d.m.zone i j = 1}) (dy : {n : int | -k.outer <= n && n <= k.outer})
    (dx : {n : int | -k.outer <= n && n <= k.outer}) :
    {u : unit | L.at (Landforms_laws.seen_by r d.m d.o) (i + dy) (j + dx)
      = (seen_at s r.clip) { r = d.b.top + i + dy; c = d.b.left + j + dx }} =
  made_def r s d; let b = d.b in let p = { r = b.top + i + dy; c = b.left + j + dx } in 
  margin_is r; zone_there r s d i j; zone_in r s d { r = b.top + i; c = b.left + j };
    span_is r s d;
  Landforms_laws.seen_by_def r d.m d.o; seen_at_def s r.clip p; zone_height_def s p; number_of_def Height s p;
  let y = i + dy in let x = j + dx in
  if 0 <= y && y < b.high && 0 <= x && x < b.wide then begin
    clipped_there r s d y x; number_there Height s b d.m.heights y x
  end else begin
    Landforms_laws.clipped_at r d.m d.o y x; zone_there r s d y x;
    if in_zone s p then zone_in r s d p else ()
  end

let (position_there @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d})
    (i : {i : int | 0 <= i && i < d.b.high}) (j : {j : int | 0 <= j && j < d.b.wide}) :
    {u : unit | let p = { r = d.b.top + i; c = d.b.left + j } in
      L.at d.o.small_position i j = position s r.clip r.small p && L.at d.o.large_position i j = position s r.clip r.large p} =
  made_def r s d; let b = d.b in let p = { r = b.top + i; c = b.left + j } in
  span_is r s d; margin_is r;
  Landforms_laws.positions_at r d.m d.o i j; zone_there r s d i j; position_def s r.clip r.small p;
    position_def s r.clip r.large p;
  if in_zone s p then begin
    let g : L.grid = Landforms_laws.seen_by r d.m d.o in let at = seen_at s r.clip in
    let (one @ total) (k : {k : L.ring | k.outer <= margin r || r.clip}) (t : {t : int | L.is_position g k i j t}) :
        {u : unit | t = position_at at k p} =
      let (each @ total) (dy : {n : int | -k.outer <= n && n <= k.outer}) (dx : {n : int | -k.outer <= n && n <= k.outer}) :
          {u : unit | L.at g (i + dy) (j + dx) = at { r = p.r + dy; c = p.c + dx }} = seen_there r s d k i j dy dx in
      each 0 0; position_same g at k i j p t () each in
    one r.small (L.at d.o.small_position i j); one r.large (L.at d.o.large_position i j)
  end else ()

(* {1 The scale} *)

let (scale_there @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d}) :
    {u : unit | scale_right s r (scale_of d.o)} =
  made_def r s d; let b = d.b in  let o = d.o in let m = d.m in
  span_is r s d; margin_is r; Landforms_laws.numbers r m o; scale_of_def o;
  scale_right_def s r (scale_of o); filled_def Height s b m.heights; Landforms.right_def r m o; Landforms.answered_def r m o;
  Landforms.limit_right_def r.limit o.relief o.shown o.shown.k; Landforms.limit_right_def r.limit o.relief o.shown o.limit_used;
  let seen : L.grid = if r.clip then o.clipped else m.heights in
  let (inner @ total) (y : int) (c : {c : int | out b.top b.high b.left b.wide y c}) : {u : unit | in_zone s { r = y;
      c } = false} =
    out_def b.top b.high b.left b.wide y c; if in_zone s { r = y; c } then zone_in r s d { r = y; c } else () in
  let (height @ total) (i : {i : int | 0 <= i && i < b.high}) :
    {u : unit | L.width m.heights i = b.wide} = row_width Height s b m.heights i in
  let zone = zone_height s in
  let clip = L.Clipped { heights = m.heights; zone = m.zone } in
  let (w0 @ total) (i : {i : int | 0 <= i && i < b.high}) : {u : unit | L.width o.clipped i = b.wide} =
    height i; Reach.shape_of clip m.heights o.clipped i in
  let (e0 @ total) (i : {i : int | 0 <= i && i < b.high}) (j : {j : int | 0 <= j && j < b.wide}) :
      {u : unit | L.at o.clipped i j = zone { r = b.top + i; c = b.left + j }} = clipped_there r s d i j in
  let (n0 @ total) (y : int) (c : {c : int | out b.top b.high b.left b.wide y c}) : {u : unit | zone { r = y; c } = L.none ()} =
    inner y c; zone_height_def s { r = y; c } in
  Reach.shape_of clip m.heights o.clipped 0;
  sums_are o.clipped zone b.top b.left b.high b.wide o.relief w0 e0 n0;
  let small = position s r.clip r.small in let near = Landforms.positions seen m.zone r.small in
  Landforms.positions_def seen m.zone r.small; Reach.shape_of near m.heights o.small_position 0;
  let (w1 @ total) (i : {i : int | 0 <= i && i < b.high}) : {u : unit | L.width o.small_position i = b.wide} =
    height i; Reach.shape_of near m.heights o.small_position i in
  let (e1 @ total) (i : {i : int | 0 <= i && i < b.high}) (j : {j : int | 0 <= j && j < b.wide}) :
      {u : unit | L.at o.small_position i j = small { r = b.top + i; c = b.left + j }} = position_there r s d i j in
  let (n1 @ total) (y : int) (c : {c : int | out b.top b.high b.left b.wide y c}) : {u : unit | small { r = y; c } = L.none ()} =
    inner y c; position_def s r.clip r.small { r = y; c } in
  sums_are o.small_position small b.top b.left b.high b.wide o.small_sums w1 e1 n1;
  let large = position s r.clip r.large in let wide = Landforms.positions seen m.zone r.large in
  Landforms.positions_def seen m.zone r.large; Reach.shape_of wide m.heights o.large_position 0;
  let (w2 @ total) (i : {i : int | 0 <= i && i < b.high}) : {u : unit | L.width o.large_position i = b.wide} =
    height i; Reach.shape_of wide m.heights o.large_position i in
  let (e2 @ total) (i : {i : int | 0 <= i && i < b.high}) (j : {j : int | 0 <= j && j < b.wide}) :
      {u : unit | L.at o.large_position i j = large { r = b.top + i; c = b.left + j }} = position_there r s d i j in
  let (n2 @ total) (y : int) (c : {c : int | out b.top b.high b.left b.wide y c}) : {u : unit | large { r = y; c } = L.none ()} =
    inner y c; position_def s r.clip r.large { r = y; c } in
  sums_are o.large_position large b.top b.left b.high b.wide o.large_sums w2 e2 n2

(* {1 The landforms} *)

let (class_there @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d})
    (i : {i : int | 0 <= i && i < d.b.high}) (j : {j : int | 0 <= j && j < d.b.wide}) :
    {u : unit | L.at d.o.classes i j = (landform_at s r (scale_of d.o)) { r = d.b.top + i; c = d.b.left + j }
      && 1 <= L.at d.o.classes i j && L.at d.o.classes i j <= 15} =
  made_def r s d; let b = d.b in let m = d.m in let o = d.o in let p = { r = b.top + i; c = b.left + j } in
  row_width Height s b m.heights i; Landforms_laws.classes_at r m o i j; Landforms_laws.class_range r m o i j;
  Landforms_laws.numbers r m o; position_there r s d i j; zone_there r s d i j; number_there Slope s b m.slopes i j;
  number_of_def Slope s p; scale_of_def o; landform_at_def s r (scale_of o) p;
  L.class_at_def m.zone o.small_position o.large_position m.slopes o.limit_used o.small_sums o.large_sums i j

(* The landform of a place, read from the map, and 15 beyond the window. *)
let (landform_of @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d}) (p : place) :
    {v : Zone.code | v = (landform_at s r (scale_of d.o)) p} = 
  let u = d.u in
  if u.row <= p.r && p.r < u.row + u.height && u.col <= p.c && p.c < u.col + u.width then begin
    let i = p.r - d.b.top in let j = p.c - d.b.left in
    ghost_ (made_def r s d; span_is r s d; margin_is r; class_there r s d i j);
    Ring.value d.o.classes i j
  end else begin
    ghost_ (landform_at_def s r (scale_of d.o) p; if in_zone s p then zone_in r s d p else ());
    15
  end

(* {1 The same source with the map of landforms} *)

(* The number of [Terrain_source] in each place is the landform, or stands for none where there is none. *)
let[@def] shows_forms (s : source) (r : Landforms.rule) (d : seen) (codes : Zone.rows) =
  let u : span = d.u in
  Iarray.length codes = u.height && rows_are codes (landform_at s r (scale_of d.o)) u.row u.col u.width u.height

let (same_landform @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d})
    (codes : {z : Zone.rows | shows_forms s r d z}) (inside : bool) (p : place) :
    {u : unit | Zone.meaning inside (T.landform (with_map s d.u.row d.u.col codes) p)
      = Zone.meaning inside ((landform_at s r (scale_of d.o)) p)} =
  let u = d.u in let s' = with_map s u.row u.col codes in let at = landform_at s r (scale_of d.o) in
  with_map_def s u.row u.col codes; T.landform_def s' p; shows_forms_def s r d codes; span_is r s d;
  Zone.meaning_def inside (T.landform s' p); Zone.meaning_def inside (at p);
  if u.row <= p.r && p.r < u.row + u.height && u.col <= p.c && p.c < u.col + u.width then
    Terrain_join.filled_place codes at u.row u.col u.width u.height (p.r - u.row) (p.c - u.col)
  else begin
    landform_at_def s r (scale_of d.o) p; (if in_zone s p then zone_in r s d p else ());
    if u.row <= p.r && p.r <= u.row + 40_000 && u.col <= p.c && p.c <= u.col + 40_000 then begin
      let i = p.r - u.row in
      if i < u.height then Terrain_join.filled_at codes at u.row u.col u.width u.height i else Terrain_zone.width_def codes i;
      Terrain_zone.beyond codes i (p.c - u.col)
    end else ()
  end

let[@def] shown_by (r : Landforms.rule) (s : source) (d : seen) (codes : Zone.rows) : shows =
  let u : span = d.u in { of_ = s; rule = r; scale = scale_of d.o; top = u.row; left = u.col; codes }

let (same_places @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d})
    (codes : {z : Zone.rows | shows_forms s r d z}) (inside : bool) (p : place) :
    {u : unit | let m = shown_by r s d codes in Zone.meaning inside (T.landform (mapped m) p)
      = Zone.meaning inside ((landform_at m.of_ m.rule m.scale) p)} =
  let m = shown_by r s d codes in shown_by_def r s d codes; mapped_def m; same_landform r s d codes inside p

(* The map has a landform, or says that there is none, for each pixel of the zone. So it is never refused for a pixel that it
   lacks. *)
let (reaches @ total) (r : Landforms.rule) (s : source) (d : {d : seen | made r s d})
    (codes : {z : Zone.rows | shows_forms s r d z}) (p : {p : place | in_zone s p}) :
    {u : unit | T.unmapped (with_map s d.u.row d.u.col codes) p = false} =
  let u = d.u in let s' = with_map s u.row u.col codes in let at = landform_at s r (scale_of d.o) in
  with_map_def s u.row u.col codes; T.unmapped_def s' p; shows_forms_def s r d codes; span_is r s d; zone_in r s d p;
  Terrain_join.filled_place codes at u.row u.col u.width u.height (p.r - u.row) (p.c - u.col);
    landform_at_def s r (scale_of d.o) p;
  let x = scale_of d.o in let a = L.place_of x.small x.limit.k (position s r.clip r.small p) in
  let b = L.place_of x.large x.limit.k (position s r.clip r.large p) in let v = slope_at s p in
  L.landform_def a b v; L.by_slope_def v 5 6 8 1 3; L.by_slope_def v 7 8 8 2 3

let (never_lacks @ total) (r : Landforms.rule) (s : {s : source | all_above s}) (d : {d : seen | made r s d})
    (codes : {z : Zone.rows | shows_forms s r d z}) (q : place) :
    {u : unit | let s' = with_map s d.u.row d.u.col codes in (T.unreached s') q = false && (T.own_unreached s') q = false} =
  let s' = with_map s d.u.row d.u.col codes in with_map_def s d.u.row d.u.col codes; T.own_corner_def s'; T.own_grid_def s';
  T.grid_def s'; T.region_def s'; own_grid_def s; grid_def s; region_def s; T.unreached_def s' q; T.own_unreached_def s' q;
  T.row_next_def s' q.r; T.column_next_def s' q.c; own_row_def s q.r; own_column_def s q.c;
  (if belongs (own_grid s) (region s) q.r q.c then begin in_zone_def s q; reaches r s d codes q end else ());
  if belongs (grid s) (region s) q.r q.c then begin
    let at = nowhere s in let w = d.w in
    made_def r s d; cover_in s w q; Outline_answer.window_right_def (grid s) (region s) w; all_above_def s; nowhere_def s q;
    (if at q then there_is at q else ());
    let p = { r = (own_row s) q.r - 1; c = (own_column s) q.c - 1 } in let over = above s p in
    above_def s p q; there_is over q; in_zone_def s p; reaches r s d codes p
  end else ()

(* {2 What does not ask for the landform} *)

let (same_outline @ total) (s : source) (top : {n : int | 0 <= n && n <= 1_000_000_000_000})
    (left : {n : int | 0 <= n
      && n <= 1_000_000_000_000}) (codes : Zone.rows) (ground : (int -> int) @ total) (own : (int -> int) @ total) :
    {u : unit | let a = with_map s top left codes in let b = plain s in
      T.numbers a = T.numbers b && T.in_order a = T.in_order b && T.one_grid a = T.one_grid b && T.whole_files a = T.whole_files b
      && T.grid a === T.grid b && T.own_grid a === T.own_grid b && T.region a === T.region b
      && T.form_area a own 15 = T.form_area b own 15 && T.cover_area a ground 15 = T.cover_area b ground 15
      && T.size a ground = T.size b ground && T.small a ground own = T.small b ground own
      && T.seen a ground own = T.seen b ground own} =
  let a = with_map s top left codes in let b = plain s in
  with_map_def s top left codes; plain_def s; with_map_def s 0 0 Terrain_labels.none; T.own_corner_def a; T.own_corner_def b;
  T.numbers_def a; T.numbers_def b; T.in_order_def a; T.in_order_def b; T.one_grid_def a; T.one_grid_def b;
  T.whole_files_def a; T.whole_files_def b; T.grid_def a; T.grid_def b; T.own_grid_def a; T.own_grid_def b; T.region_def a;
  T.region_def b; T.form_area_def a own 15; T.form_area_def b own 15; T.cover_area_def a ground 15;
  T.cover_area_def b ground 15; T.size_def a ground; T.size_def b ground; T.own_size_def a own; T.own_size_def b own;
  T.seen_def a ground own; T.seen_def b ground own; T.small_def a ground own; T.small_def b ground own;
  let fa = T.form_at a in let fb = T.form_at b in let ra = T.relief_at a in let rb = T.relief_at b in
  let (form @ total) (p : place) : {u : unit | meant 15 (fa p) = meant 15 (fb p)} =
    let i = belongs (T.own_grid a) (T.region a) p.r p.c in
    T.form_at_def a p; T.form_at_def b p; Zone.meaning_def i (T.landform a p); Zone.meaning_def i (T.landform b p);
      meant_def 15 (fa p); meant_def 15 (fb p) in
  let (relief @ total) (p : place) : {u : unit | meant 15 (ra p) = meant 15 (rb p)} =
    let i = belongs (T.grid a) (T.region a) p.r p.c in
    T.relief_at_def a p; T.relief_at_def b p; Zone.meaning_def i (T.landform_under a p);
      Zone.meaning_def i (T.landform_under b p);
    meant_def 15 (ra p); meant_def 15 (rb p) in
  amount_same s.number fa fb own 15 form; amount_same s.number ra rb ground 15 relief; area_same fa fb own 15 form;
  area_same ra rb ground 15 relief

(* {1 The figures}  Those of [Terrain_source] for the map are those of this contract. *)

let (figures_same @ total) (h : how) (s : {s : source | all_above s && all_sized s}) (d : {d : seen | made h.forms s d})
    (codes : {z : Zone.rows | shows_forms s h.forms d z}) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (f : {f : T.figures | T.figures_right h.labels h.centres (with_map s d.u.row d.u.col codes) ground own f})
    (n : {n : counts | scale_right s h.forms (scale_of d.o) && counts_right s h.forms (scale_of d.o) n}) :
    {u : unit | figures_right h s ground own { labels = f; scale = scale_of d.o; counts = n }} =
  let r = h.forms in let x = scale_of d.o in let s' = with_map s d.u.row d.u.col codes in let t = plain s in
  let y : figures = { labels = f; scale = x; counts = n } in
  let m = shown_by r s d codes in shown_by_def r s d codes; mapped_def m; with_map_def s d.u.row d.u.col codes;
  let (same @ total) (inside : bool) (p : place) : {u : unit | Zone.meaning inside (T.landform (mapped m) p)
      = Zone.meaning inside ((landform_at m.of_ m.rule m.scale) p)} = same_places r s d codes inside p in
  span_is r s d; same_outline s d.u.row d.u.col codes ground own;
  T.figures_right_def h.labels h.centres s' ground own f; figures_right_def h s ground own y;
  let tie = h.labels.tie in let a = T.form_at s' in let b = form_at s r x in
  let (forms @ total) (p : place) : {u : unit | a p = b p} = same_codes m same Terrain_spec.Plains tie p in
  let total = T.form_area t own 15 in
  T.terrain_right_def h.centres s.number a own total f.terrain; T.terrain_right_def h.centres s.number b own total f.terrain;
  kind_same s.number a b own 0 15 forms; kind_same s.number a b own 1 15 forms; kind_same s.number a b own 2 15 forms;
  kind_same s.number a b own 3 15 forms; kind_same s.number a b own 4 15 forms;
  let side (e : Terrain_spec.side) (centres : Terrain_spec.points) (list : int iarray) (z : Terrain_labels.figures) :
      {u : unit | let i = T.side_at s' e tie in let j = side_at s r x e tie in
        T.side_right h.labels s.number i ground (T.cover_area t ground 15) (T.size t ground) e centres list f.terrain.label
          f.terrain.safe z
        = T.side_right h.labels s.number j ground (T.cover_area t ground 15) (T.size t ground) e centres list f.terrain.label
          f.terrain.safe z} =
    let i = T.side_at s' e tie in let j = side_at s r x e tie in
    let area (g : int) : {u : unit | amount s.number i ground g = amount s.number j ground g} =
      same_areas m same ground own e tie g; T.side_area_def s' ground e tie g in
    area 1; area 2; area 3; area 4; area 5; area 6; area 7; area 8; area 9; area 11; area 12; area 13;
    T.side_right_def h.labels s.number i ground (T.cover_area t ground 15) (T.size t ground) e centres list f.terrain.label
      f.terrain.safe z;
    T.side_right_def h.labels s.number j ground (T.cover_area t ground 15) (T.size t ground) e centres list f.terrain.label
      f.terrain.safe z in
  side Plains h.centres.of_plains h.centres.with_plains f.plains;
  side Slopes h.centres.of_slopes h.centres.with_slopes f.slopes

(* {1 Lines that are above a line} *)

(* The first of [n] lines from [from] on with the number [t], and one more than the last one. They count from [from]. *)
let[@def] rec first (at : (int -> int) @ total) (from : int) (n : int) (t : int) : int =
  if 0 < n then
    let k : int = first at from (n - 1) t in if k < n - 1 then k else if at (from + (n - 1)) = t then n - 1 else n
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec past (at : (int -> int) @ total) (from : int) (n : int) (t : int) : int =
  if 0 < n then if at (from + (n - 1)) = t then n else past at from (n - 1) t else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (first_of @ total) (at : (int -> int) @ total) (value : ((i : int) -> {v : int | v = at i}) @ total) (from : int)
    (n : {n : int | 0 <= n && n <= 40_000}) (t : int) : {k : int | k = first at from n t && 0 <= k && k <= n} =
  ghost_ (first_def at from n t);
  if n = 0 then 0 else begin
    let k = first_of at value from (n - 1) t in if k < n - 1 then k else if value (from + (n - 1)) = t then n - 1 else n
  end
[@@decreases let n : int = n in n]
let rec (past_of @ total) (at : (int -> int) @ total) (value : ((i : int) -> {v : int | v = at i}) @ total) (from : int)
    (n : {n : int | 0 <= n && n <= 40_000}) (t : int) : {k : int | k = past at from n t && 0 <= k && k <= n} =
  ghost_ (past_def at from n t);
  if n = 0 then 0 else if value (from + (n - 1)) = t then n else past_of at value from (n - 1) t
[@@decreases let n : int = n in n]

let rec (between @ total) (at : (int -> int) @ total) (from : int) (n : {n : int | 0 <= n && n <= 40_000}) (t : int)
    (i : {i : int | i < n}) :
    {u : unit | 0 <= first at from n t && first at from n t <= n && 0 <= past at from n t && past at from n t <= n
      && (i < 0 || at (from + i) <> t || (first at from n t <= i && i < past at from n t))} =
  first_def at from n t; past_def at from n t;
  if n = 0 then () else if i = n - 1 then between at from (n - 1) t (-1) else between at from (n - 1) t i
[@@decreases let n : int = n in n]

(* {1 Filling the maps} *)

let (column_of @ total) (s : source) (e : {e : grid | e === heights_grid s}) (g : {g : grid | g === own_grid s}) (c : int) :
    {v : Zone.pixel_area | v = (column_next s) c} =
  ghost_ (column_next_def s c; T.column_under_def e g c; T.columns_def e;
    Grid_spec.under_def First (T.columns e) (T.columns g) c (T.column_under e g c));
  Place.under_of First (T.columns_of e) (T.columns_of g) c + 1
let (row_of @ total) (s : source) (e : {e : grid | e === heights_grid s}) (g : {g : grid | g === own_grid s}) (r : int) :
    {v : Zone.pixel_area | v = (row_next s) r} =
  ghost_ (row_next_def s r; T.row_under_def e g r; T.lines_def e;
    Grid_spec.under_def First (T.lines e) (T.lines g) r (T.row_under e g r));
  Place.under_of First (T.lines_of e) (T.lines_of g) r + 1

let (own_column_of @ total) (s : source) (f : {f : grid | f === own_grid s}) (g : {g : grid | g === grid s}) (c : int) :
    {v : Zone.pixel_area | v = (own_column s) c} =
  ghost_ (line_of s c; own_column_def s c; T.column_under_def f g c); Place.under_of First (T.columns_of f) (T.columns_of g) c + 1
let (own_row_of @ total) (s : source) (f : {f : grid | f === own_grid s}) (g : {g : grid | g === grid s}) (r : int) :
    {v : Zone.pixel_area | v = (own_row s) r} =
  ghost_ (line_of s r; own_row_def s r; T.row_under_def f g r); Place.under_of First (T.lines_of f) (T.lines_of g) r + 1

(* From [cell], the raster of heights, and its row and column below [p], each one more. *)
let (slope_of @ total) (s : source) (cell : ((q : place) -> {v : L.cell | v = (cell_at s) q}) @ total) (p : place)
    (i : {i : int | i = (row_next s) p.r}) (j : {j : int | j = (column_next s) p.c}) : {v : L.cell | v = slope_at s p} =
  ghost_ (slope_at_def s p);
  match s.slopes with
  | Levels f ->
    ghost_ (value_of_def f p; raster_of_def f);
    let v = Outline_map.value_at (raster_of f) p.r p.c in if 0 <= v && v <= 4 then v else L.none ()
  | Heights z ->
    if i < 1 || j < 1 then L.none () else
    let q = { r = i - 1; c = j - 1 } in
    ghost_ (let at = cell_at s in slope_level_def at z.east z.south q);
    let e = cell { r = q.r; c = q.c + 1 } in let w = cell { r = q.r; c = q.c - 1 } in
    let d = cell { r = q.r + 1; c = q.c } in let u = cell { r = q.r - 1; c = q.c } in
    if L.is_height e && L.is_height w && L.is_height d && L.is_height u then begin
      let x = (ground_at z.east) q.r in let y = (ground_at z.south) q.r in
      let n = L.Exact.rise (e - w) (d - u) x y in let g = L.Exact.ground x y in
      ghost_ (L.level_def n g); L.level n g
    end else L.none ()

(* The number of the line of the land cover that is the first one above line [i], and one more than that of the last one. *)
let[@def] first_row : source -> Outline_answer.window -> (int -> int) @ total = fun s w i ->
  let at = own_row s in first at w.row w.height (i + 1)
let[@def] past_row : source -> Outline_answer.window -> (int -> int) @ total = fun s w i ->
  let at = own_row s in past at w.row w.height (i + 1)
let[@def] first_column : source -> Outline_answer.window -> (int -> int) @ total = fun s w i ->
  let at = own_column s in first at w.col w.width (i + 1)
let[@def] past_column : source -> Outline_answer.window -> (int -> int) @ total = fun s w i ->
  let at = own_column s in past at w.col w.width (i + 1)

type cover = {w : Outline_answer.window | 0 <= w.height && w.height <= 40_000 && 0 <= w.width && w.width <= 40_000}

(* Pixels of the land cover above [p] are looked for in this rectangle, and there are no others. *)
let (above_there @ total) (s : source) (p : place) (w : {w : cover | Outline_answer.window_right (grid s) (region s) w})
    (none : {u : unit | let r = (first_row s w) p.r in let c = (first_column s w) p.c in let over = above s p in
      let m = (past_row s w) p.r - r in let n = (past_column s w) p.c - c in
      in_rows over (w.row + r) (if m < 0 then 0 else m) (w.col + c) (if n < 0 then 0 else n) = false}) :
    {u : unit | let over = above s p in some over = false} =
  let over = above s p in let at_row = own_row s in let at_column = own_column s in
  let r = (first_row s w) p.r in let c = (first_column s w) p.c in
  let m = (past_row s w) p.r - r in let n = (past_column s w) p.c - c in
  first_row_def s w p.r; past_row_def s w p.r; first_column_def s w p.c; past_column_def s w p.c;
  between at_row w.row w.height (p.r + 1) (-1); between at_column w.col w.width (p.c + 1) (-1);
  let m : {k : int | k = (if m < 0 then 0 else m) && 0 <= k && k <= 40_000} = if m < 0 then 0 else m in
  let n : {k : int | k = (if n < 0 then 0 else n) && 0 <= k && k <= 40_000} = if n < 0 then 0 else n in
  let (no @ total) (q : place) : {u : unit | over q = false} =
    above_def s p q;
    if over q then begin
      cover_in s w q; between at_row w.row w.height (p.r + 1) (q.r - w.row); between at_column w.col w.width (p.c + 1)
        (q.c - w.col);
      rows_have over (w.row + r) m (w.col + c) n (q.r - w.row - r) (q.c - w.col - c)
    end else () in
  there_is_none over no

let prepare (r : Landforms.rule) (s : {s : source | Outline_map.whole (raster_of s.a)}) (v : {v : Outline_answer.window
      | Outline_answer.window_right (own_grid s) (region s) v && 0 <= v.row && 0 <= v.col})
    (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w && not (too_wide s r v w)})
    (land_ : {z : Zone.rows | let g = grid s in let o = region s in map_of g o s.a w z}) : {d : seen | made r s d && d.v === v
      && d.w === w} =
  ghost_ (margin_is r; Outline_answer.window_right_def (own_grid s) (region s) v; Outline_answer.window_right_def (grid s)
    (region s) w;
    too_wide_def s r v w; span_has s v w (-1) (-1));
  let e = heights_grid s in let g = own_grid s in let l = grid s in let o = region s in let k = margin r in
  let u = span s v w in
  let b : box = { top = u.row - k; left = u.col - k; high = u.height + 2 * k; wide = u.width + 2 * k } in
  let at_column = column_next s in let at_row = row_next s in
  let (next_column @ total) (i : int) : {x : Zone.pixel_area | x = at_column i} = column_of s e g i in
  let (next_row @ total) (i : int) : {x : Zone.pixel_area | x = at_row i} = row_of s e g i in
  let columns = cells at_column next_column b.left b.wide in let lines = cells at_row next_row b.top b.high in
  let (height @ total) (p : place) : {x : L.cell | x = height_at s p} =
    ghost_ (height_at_def s p);
    let i = Terrain_join.listed at_row next_row b.top lines p.r in
    let j = Terrain_join.listed at_column next_column b.left columns p.c in
    if 1 <= i && 1 <= j then Ring.value s.elevation.cells (i - 1) (j - 1) else L.none () in
  let (cell @ total) (q : place) : {x : L.cell | x = (cell_at s) q} =
    ghost_ (cell_at_def s q); Ring.value s.elevation.cells q.r q.c in
  let (slope @ total) (p : place) : {x : L.cell | x = slope_at s p} =
    slope_of s cell p (Terrain_join.listed at_row next_row b.top lines p.r)
      (Terrain_join.listed at_column next_column b.left columns p.c) in
  (* The rows and columns of the landforms under those of the land cover, and the other way round. *)
  let to_row = own_row s in let to_column = own_column s in
  let (own_row_ @ total) (i : int) : {x : Zone.pixel_area | x = to_row i} = own_row_of s g l i in
  let (own_column_ @ total) (i : int) : {x : Zone.pixel_area | x = to_column i} = own_column_of s g l i in
  let own_rows = cells to_row own_row_ w.row w.height in let own_columns = cells to_column own_column_ w.col w.width in
  let (row_ @ total) (i : int) : {x : int | x = to_row i} = Terrain_join.listed to_row own_row_ w.row own_rows i in
  let (column_ @ total) (i : int) : {x : int | x = to_column i} = Terrain_join.listed to_column own_column_ w.col own_columns i in
  let r0 = first_row s w in let r1 = past_row s w in let c0 = first_column s w in let c1 = past_column s w in
  let (r0_ @ total) (i : int) : {x : Zone.pixel_area | x = r0 i} = ghost_ (first_row_def s w i);
    first_of to_row row_ w.row w.height (i + 1) in
  let (r1_ @ total) (i : int) : {x : Zone.pixel_area | x = r1 i} = ghost_ (past_row_def s w i);
    past_of to_row row_ w.row w.height (i + 1) in
  let (c0_ @ total) (i : int) : {x : Zone.pixel_area | x = c0 i} =
    ghost_ (first_column_def s w i); first_of to_column column_ w.col w.width (i + 1) in
  let (c1_ @ total) (i : int) : {x : Zone.pixel_area | x = c1 i} =
    ghost_ (past_column_def s w i); past_of to_column column_ w.col w.width (i + 1) in
  let r0s = cells r0 r0_ u.row u.height in let r1s = cells r1 r1_ u.row u.height in
  let c0s = cells c0 c0_ u.col u.width in let c1s = cells c1 c1_ u.col u.width in
  (* Only the outline is read from this map, for which any raster serves. *)
  let shown = Shared_terrain.map g o s.a v in
  let (inside @ total) (p : place) : {x : bool | x = in_zone s p} =
    let k = look g o s.a v shown p in
    ghost_ (in_zone_def s p; code_of_def g o s.a p; Zone.meaning_def (belongs g o p.r p.c) (value_of s.a p));
    if k <> 15 then true else begin
      let over = above s p in
      let (value @ total) (q : place) : {b : bool | b = over q} =
        ghost_ (above_def s p q; code_of_def l o s.a q; Zone.meaning_def (belongs l o q.r q.c) (value_of s.a q));
        let i = row_ q.r in let j = column_ q.c in 1 <= i && 1 <= j && i - 1 = p.r && j - 1 = p.c
          && look l o s.a w land_ q <> 15 in
      let i = Terrain_join.listed r0 r0_ u.row r0s p.r in let j = Terrain_join.listed c0 c0_ u.col c0s p.c in
      let m = Terrain_join.listed r1 r1_ u.row r1s p.r - i in let n = Terrain_join.listed c1 c1_ u.col c1s p.c - j in
      ghost_ (first_row_def s w p.r; past_row_def s w p.r; first_column_def s w p.c; past_column_def s w p.c;
        between to_row w.row w.height (p.r + 1) (-1); between to_column w.col w.width (p.c + 1) (-1));
      match find over value (w.row + i) (if m < 0 then 0 else m) (w.col + j) (if n < 0 then 0 else n) with
      | Some q -> ghost_ (above_def s p q; cover_in s w q; there_is over q); true
      | None -> ghost_ (above_there s p w ()); false
    end in
  let h_ = Height in let z_ = Zone_ in let s_ = Slope in
  let a (p : place) : {x : L.cell | x = number_of h_ s p} = ghost_ (number_of_def Height s p); height p in
  let z (p : place) : {x : L.cell | x = number_of z_ s p} = ghost_ (number_of_def Zone_ s p); if inside p then 1 else 0 in
  let t (p : place) : {x : L.cell | x = number_of s_ s p} =
    ghost_ (number_of_def Slope s p); if inside p then slope p else L.none () in
  let heights = map h_ s b a in let zone = map z_ s b z in let slopes = map s_ s b t in
  let m : Landforms.maps = { heights; zone; slopes } in
  let o = Landforms.landforms r m in
  ghost_ (
    filled_def Height s b heights; filled_def Zone_ s b zone; filled_def Slope s b slopes;
    let (row @ total) (y : {y : int | 0 <= y && y < Iarray.length m.heights}) :
        {u : unit | L.width m.zone y = L.width m.heights y && L.width m.slopes y = L.width m.heights y} =
      row_width Height s b heights y; row_width Zone_ s b zone y; row_width Slope s b slopes y in
    Landforms_laws.enough_maps r m row o);
  let d = { v; w; u; b; m; o } in ghost_ (made_def r s d); d

(* {1 How many pixels have a landform} *)

let counts_of (r : Landforms.rule) (s : source) (d : {d : seen | made r s d}) (codes : {z : Zone.rows | shows_forms s r d z}) :
    {n : counts | counts_right s r (scale_of d.o) n} =
  let u = d.u in let x = scale_of d.o in
  ghost_ (span_is r s d; shows_forms_def s r d codes);
  let (value @ total) (i : int) : {v : Zone.pixel_area | v = one i} = ghost_ (one_def i); 1 in
  let ones = cells one value u.row u.height in
  let t = Terrain_labels.measure codes ones in let a = t.areas in
  ghost_ (
    let at = landform_at s r x in
    let (outside @ total) (y : int) (c : {c : int | out u.row u.height u.col u.width y c}) : {u : unit | at { r = y; c } = 15} =
      out_def u.row u.height u.col u.width y c; landform_at_def s r x { r = y; c };
      if in_zone s { r = y; c } then zone_in r s d { r = y; c } else () in
    let (sum @ total) (g : {g : int | g <> 15}) : {v : unit | Zone.area codes ones g u.height = pixel_count s r x g
        && Laws.below codes ones 15 u.height = pixel_count s r x 15} =
      pixel_count_def s r x g; pixel_count_def s r x 15;
      plane at one codes ones g u.row u.col u.width u.height outside in
    sum 1; sum 2; sum 3; sum 4; sum 5; sum 6; sum 7; sum 8; sum 9; sum 10; sum 11; sum 13; sum 14;
    Terrain_labels.tells_def codes ones a);
  let of_ (g : {g : int | 0 <= g && g < 15}) : {v : int | v = item a g} = Values.get a g in
  let n = { zone = t.all; untold = of_ 13; without = of_ 14;
    formed = of_ 1 + of_ 2 + of_ 3 + of_ 4 + of_ 5 + of_ 6 + of_ 7 + of_ 8 + of_ 9 + of_ 10 + of_ 11 } in
  ghost_ (counts_right_def s r x n); n

(* {1 Pixels that are refused} *)

(* 1 for a row without the size that its slopes need. *)
let[@def] lacking : source -> (int -> int) @ total = fun s r -> if unsized s r then 1 else 0

(* A row of the heights that is not as long as the first one. *)
let rec (find_uneven @ total) (g : L.grid) (n : {n : int | 0 <= n && n <= Iarray.length g}) :
    {a : int option | match a with None -> even g n | Some i -> 0 <= i && i < Iarray.length g && L.width g i <> L.width g 0} =
  ghost_ (even_def g n);
  if n = 0 then None else if L.width g (n - 1) <> L.width g 0 then Some (n - 1) else find_uneven g (n - 1)
[@@decreases let n : int = n in n]

(* A pixel of the zone without a size. *)
let find_unsized (r : Landforms.rule) (s : source) (d : {d : seen | made r s d}) :
    {a : place option | match a with None -> all_sized s | Some p -> (zone_unsized s) p} =
  let at = zone_unsized s in let u = d.u in
  ghost_ (made_def r s d; span_is r s d; margin_is r);
  let of_row = lacking s in
  let (lacks_ @ total) (i : int) : {x : Zone.pixel_area | x = of_row i} =
    ghost_ (lacking_def s i); if unsized s i then 1 else 0 in
  let rows_ = cells of_row lacks_ u.row u.height in
  let (value @ total) (p : place) : {b : bool | b = at p} =
    ghost_ (zone_unsized_def s p; zone_there r s d (p.r - d.b.top) (p.c - d.b.left); if in_zone s p then zone_in r s d p else ());
    ghost_ (lacking_def s p.r);
    Terrain_join.listed of_row lacks_ u.row rows_ p.r = 1 && Ring.value d.m.zone (p.r - d.b.top) (p.c - d.b.left) = 1 in
  let a = find at value u.row u.height u.col u.width in
  ghost_ (match a with
    | Some _ -> ()
    | None ->
      let (no @ total) (p : place) : {u : unit | at p = false} =
        zone_unsized_def s p;
        if at p then begin zone_in r s d p; rows_have at u.row u.height u.col u.width (p.r - u.row) (p.c - u.col) end else () in
      all_sized_def s; there_is_none at no);
  a

(* A pixel of the land cover that is above none of the landforms. *)
let find_nowhere (s : source) (w : {w : cover | Outline_answer.window_right (grid s) (region s) w})
    (land_ : {z : Zone.rows | let g = grid s in let o = region s in map_of g o s.a w z}) :
    {a : place option | match a with None -> all_above s | Some p -> (nowhere s) p} =
  let at = nowhere s in let g = own_grid s in let l = grid s in let o = region s in
  let to_row = own_row s in let to_column = own_column s in
  let (own_row_ @ total) (i : int) : {x : Zone.pixel_area | x = to_row i} = own_row_of s g l i in
  let (own_column_ @ total) (i : int) : {x : Zone.pixel_area | x = to_column i} = own_column_of s g l i in
  let own_rows = cells to_row own_row_ w.row w.height in let own_columns = cells to_column own_column_ w.col w.width in
  let (value @ total) (q : place) : {b : bool | b = at q} =
    ghost_ (nowhere_def s q; code_of_def l o s.a q; Zone.meaning_def (belongs l o q.r q.c) (value_of s.a q));
    (Terrain_join.listed to_row own_row_ w.row own_rows q.r < 1 || Terrain_join.listed to_column own_column_ w.col own_columns
      q.c < 1)
    && look l o s.a w land_ q <> 15 in
  let a = find at value w.row w.height w.col w.width in
  ghost_ (match a with
    | Some _ -> ()
    | None ->
      let (no @ total) (q : place) : {u : unit | at q = false} =
        nowhere_def s q;
        if at q then begin cover_in s w q; rows_have at w.row w.height w.col w.width (q.r - w.row) (q.c - w.col) end else () in
      all_above_def s; there_is_none at no);
  a

(* {1 All of it} *)

(* A reason that no ground area is asked for: that is so for those of the land cover here. *)
let[@def] early (r : refusal) =
  match r with Cover (Ground _ | Own_ground _ | Large | Unseen | Unreached _ | Own_unreached _) -> false | _ -> true

(* What is wrong with the input, before the outline is placed. *)
let checked (h : how) (s : source) :
    {a : refusal option | match a with None -> accepted h s | Some r -> right h s (Refused r) && early r} =
  let t = plain s in
  ghost_ (right_def h s (Refused Elevation); right_def h s (Refused Slope_grid); right_def h s (Refused Slope_bytes);
    early_def Elevation; early_def Slope_grid; early_def Slope_bytes; all_even_def s; accepted_def h s);
  if not (good_corner s.elevation.corner) then Some Elevation
  else match find_uneven s.elevation.cells (Iarray.length s.elevation.cells) with
  | Some i -> ghost_ (right_def h s (Refused (Uneven i)); early_def (Uneven i)); Some (Uneven i)
  | None ->
    if not (slope_grid s) then Some Slope_grid
    else if not (slope_bytes s) then Some Slope_bytes
    else match Terrain_join.checked h.labels h.centres t with
    | Some x -> ghost_ (of_a_map_def x; early_def (Cover x); right_def h s (Refused (Cover x))); Some (Cover x)
    | None -> None

type stage = Stop of refusal | Map of seen * Zone.rows

let (grids_of @ total) (s : source) :
    {u : unit | let t = plain s in T.grid t === grid s && T.own_grid t === own_grid s && T.region t === region s
      && T.own_corner t === s.pixels && t.a === s.a && t.ground === s.ground && t.own_ground === s.own_ground} =
  let t = plain s in
  plain_def s; with_map_def s 0 0 Terrain_labels.none; T.own_corner_def t; T.grid_def t; T.own_grid_def t; T.region_def t;
  grid_def s; own_grid_def s; region_def s

(* The map of landforms for the smallest windows on both grids, or why there is none. *)
let landforms (h : how) (s : {s : source | accepted h s})
    (v : {v : Outline_answer.window | Outline_answer.right (own_grid s) (region s) (Outline v)})
    (w : {w : Outline_answer.window | Outline_answer.right (grid s) (region s) (Outline w)}) :
    {a : stage | match a with
      | Stop r -> right h s (Refused r) && early r
      | Map (d, codes) -> all_above s && all_sized s && made h.forms s d && shows_forms s h.forms d codes && d.v === v
        && d.w === w} =
  let stop (x : {x : refusal | right h s (Refused x) && early x}) :
      {a : stage | match a with Stop r -> right h s (Refused r) && early r | Map _ -> false} = Stop x in
  let l = grid s in let o = region s in
  ghost_ (let t = plain s in let g = own_grid s in
    grids_of s; accepted_def h s; T.accepted_def h.centres t; T.whole_files_def t;
    Outline_answer.right_def g o (Outline v); Outline_answer.window_right_def g o v; smallest_def s v;
    Outline_answer.right_def l o (Outline w); Outline_answer.window_right_def l o w;
    right_def h s (Refused (Before v)); early_def (Before v); right_def h s (Refused (Wide (v, w))); early_def (Wide (v, w)));
  if v.row < 0 || v.col < 0 then stop (Before v)
  else begin
    let land_ = Shared_terrain.map l o s.a w in
    match find_nowhere s w land_ with
    | Some q -> ghost_ (right_def h s (Refused (Nowhere q)); early_def (Nowhere q)); stop (Nowhere q)
    | None ->
      if too_wide s h.forms v w then stop (Wide (v, w))
      else begin
        let d = prepare h.forms s v w land_ in
        match find_unsized h.forms s d with
        | Some p -> ghost_ (right_def h s (Refused (Unsized p)); early_def (Unsized p)); stop (Unsized p)
        | None ->
          ghost_ (made_def h.forms s d; span_is h.forms s d; margin_is h.forms);
          let u = d.u in let x = scale_of d.o in let at = landform_at s h.forms x in
          let (value @ total) (p : place) : {y : Zone.code | y = at p} = landform_of h.forms s d p in
          let codes : {z : Zone.rows | Iarray.length z = u.height && rows_are z at u.row u.col u.width u.height} =
            rows at value u.row u.col u.width u.height in
          ghost_ (shows_forms_def s h.forms d codes); Map (d, codes)
      end
  end

(* The figures by this map, with any area for each row, or the two reasons that are left. *)
type counted = Told of figures | Large | Unseen

let[@def] outcome (h : how) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total) (a : counted) =
  match a with
  | Told x -> figures_right h s ground own x
  | Large -> not (T.small (plain s) ground own)
  | Unseen -> not (T.seen (plain s) ground own)

let figures (h : how) (s : {s : source | accepted h s && all_above s
    && all_sized s}) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (d : {d : seen | made h.forms s d}) (codes : {z : Zone.rows | shows_forms s h.forms d z})
    (area : {a : Zone.areas | Iarray.length a = d.w.height && cells_are a ground d.w.row d.w.height})
    (own_area : {a : Zone.areas | Iarray.length a = d.v.height && cells_are a own d.v.row d.v.height}) :
    {a : counted | outcome h s ground own a} =
  let u = d.u in
  ghost_ (span_is h.forms s d; made_def h.forms s d);
  let s' = with_map s u.row u.col codes in
  ghost_ (same_outline s u.row u.col codes ground own; accepted_def h s; T.accepted_def h.centres (plain s);
    T.accepted_def h.centres s'; with_map_def s u.row u.col codes; T.own_corner_def s'; T.grid_def s'; T.own_grid_def s';
    T.region_def s'; grid_def s; own_grid_def s; region_def s);
  let a = Terrain_join.figures h.labels h.centres s' ground own d.w d.v area own_area in
  ghost_ (Terrain_join.outcome_def h.labels h.centres s' ground own a);
  match a with
  | Figures f ->
    let n = counts_of h.forms s d codes in let y = { labels = f; scale = scale_of d.o; counts = n } in
    ghost_ (scale_there h.forms s d; figures_same h s d codes ground own f n; outcome_def h s ground own (Told y)); Told y
  | Refused Unseen -> ghost_ (outcome_def h s ground own Unseen); Unseen
  | Refused r ->
    ghost_ (outcome_def h s ground own Large;
      match r with
      | T.Unreached q -> never_lacks h.forms s d codes q | T.Own_unreached q -> never_lacks h.forms s d codes q | _ -> ());
    Large

let labels (h : how) (s : source) : {a : answer | right h s a} =
  match checked h s with
  | Some r -> Refused r
  | None ->
    let g = own_grid s in let l = grid s in let o = region s in let t = plain s in
    let cover (x : {x : T.refusal | T.right h.labels h.centres t (T.Refused x) && not (of_a_map x)}) :
        {a : answer | right h s a} = ghost_ (right_def h s (Refused (Cover x))); Refused (Cover x) in
    let own = Outline_kernel.outline g o in let found = Outline_kernel.outline l o in
    ghost_ (grids_of s; T.right_def h.labels h.centres t (T.Refused (Own_outline own)); of_a_map_def (Own_outline own);
      T.right_def h.labels h.centres t (T.Refused (Outline found)); of_a_map_def (Outline found); T.shows_def g o own;
      T.shows_def l o found);
    match own, found with
    | Outline v, Outline w ->
      (match landforms h s v w with
       | Stop r -> Refused r
       | Map (d, codes) ->
         match Terrain_join.without_ground h.labels h.centres t w v with
         | Some x -> ghost_ (of_a_map_def x); cover x
         | None ->
           let at = ground_at s.ground in let own_at = ground_at s.own_ground in
           ghost_ (Outline_answer.right_def g o own; Outline_answer.window_right_def g o v; Outline_answer.right_def l o found;
             Outline_answer.window_right_def l o w);
           let a = figures h s at own_at d codes (part_of_ground s.ground w.row w.height)
             (part_of_ground s.own_ground v.row v.height) in
           ghost_ (outcome_def h s at own_at a; of_a_map_def T.Large; of_a_map_def T.Unseen;
             T.right_def h.labels h.centres t (T.Refused T.Large); T.right_def h.labels h.centres t (T.Refused T.Unseen));
           match a with
           | Told y -> ghost_ (right_def h s (Figures y)); Figures y
           | Large -> cover T.Large
           | Unseen -> cover T.Unseen)
    | Outline _, _ -> cover (Outline found)
    | _ -> cover (Own_outline own)
