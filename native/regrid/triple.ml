(* Areas after the map has moved, when three by three target pixels make one source pixel. *)
open Zone
open Grid_spec
open Grid_laws
open Regrid

(* {1 Rows} *)

type third = {a : int | 0 <= a && a <= 2}
type few = {n : int | 0 <= n && n <= 13_333}

(* Three rows [u], [v] and [w] of the target against one row [s] of the source. A target pixel has
   the area [p], [q] or [x] by its row, a source pixel [y]. When nine target pixels have together the
   area of a source pixel but for [d], the areas of a code differ by at most what it would have with
   pixels of the area [d]. *)
let rec (three_rows @ total) (u : row) (v : row) (w : row) (s : row) (p : pixel_area) (q : pixel_area) (x : pixel_area)
    (y : pixel_area) (d : {d : pixel_area | y - 3 * (p + q + x) <= d && 3 * (p + q + x) - y <= d}) (g : int) (n : few)
    (same : ((c : {c : int | 0 <= c && c < n}) -> (b : third) ->
      {t : unit | (pixel u (3 * c + b) = g) = (pixel s c = g) && (pixel v (3 * c + b) = g) = (pixel s c = g)
        && (pixel w (3 * c + b) = g) = (pixel s c = g)}) @ total) :
    {t : unit | part s y g n - (part u p g (3 * n) + part v q g (3 * n) + part w x g (3 * n)) <= part s d g n
      && part u p g (3 * n) + part v q g (3 * n) + part w x g (3 * n) - part s y g n <= part s d g n} =
  part_def s y g n; part_def s d g n; part_def u p g (3 * n); part_def v q g (3 * n); part_def w x g (3 * n);
  if n = 0 then () else begin
    let m : {m : few | m = n - 1} = n - 1 in
    let (fewer @ total) (c : {c : int | 0 <= c && c < m}) (b : third) :
        {t : unit | (pixel u (3 * c + b) = g) = (pixel s c = g) && (pixel v (3 * c + b) = g) = (pixel s c = g)
          && (pixel w (3 * c + b) = g) = (pixel s c = g)} = same c b in
    three_rows u v w s p q x y d g m fewer;
    same m 0; same m 1; same m 2;
    part_def u p g (3 * n - 1); part_def v q g (3 * n - 1); part_def w x g (3 * n - 1);
    part_def u p g (3 * n - 2); part_def v q g (3 * n - 2); part_def w x g (3 * n - 2);
    part_range s y g m; part_range s d g m;
    part_range u p g (3 * m); part_range v q g (3 * m); part_range w x g (3 * m)
  end
[@@decreases let n : int = n in n]

(* {1 Maps} *)

(* The area of a source pixel of row [r] is that of its nine target pixels, but for [d]. *)
let[@def] split (fine : areas) (coarse : areas) (d : areas) (r : int) =
  let nine : int = 3 * (area_at fine (3 * r) + area_at fine (3 * r + 1) + area_at fine (3 * r + 2)) in
  area_at coarse r - nine <= area_at d r && nine - area_at coarse r <= area_at d r

let rec (three_maps @ total) (t : rows) (s : rows) (fine : areas) (coarse : areas) (d : areas) (g : int) (w : few)
    (h : {h : few | h <= Iarray.length s && 3 * h <= Iarray.length t})
    (wide : ((r : {r : int | 0 <= r && r < h}) -> {u : unit | width s r = w && width t (3 * r) = 3 * w
      && width t (3 * r + 1) = 3 * w && width t (3 * r + 2) = 3 * w && split fine coarse d r}) @ total)
    (same : ((r : {r : int | 0 <= r && r < h}) -> (a : third) -> (c : {c : int | 0 <= c && c < w}) -> (b : third) ->
      {u : unit | (at t (3 * r + a) (3 * c + b) = g) = (at s r c = g)}) @ total) :
    {u : unit | area s coarse g h - area t fine g (3 * h) <= area s d g h
      && area t fine g (3 * h) - area s coarse g h <= area s d g h} =
  area_def s coarse g h; area_def s d g h; area_def t fine g (3 * h);
  if h = 0 then () else begin
    let r : {r : few | r = h - 1} = h - 1 in
    let (wide' @ total) (k : {k : int | 0 <= k && k < r}) : {u : unit | width s k = w && width t (3 * k) = 3 * w
      && width t (3 * k + 1) = 3 * w && width t (3 * k + 2) = 3 * w && split fine coarse d k} = wide k in
    let (same' @ total) (k : {k : int | 0 <= k && k < r}) (a : third) (c : {c : int | 0 <= c && c < w}) (b : third) :
      {u : unit | (at t (3 * k + a) (3 * c + b) = g) = (at s k c = g)} = same k a c b in
    three_maps t s fine coarse d g w r wide' same';
    area_def t fine g (3 * h - 1); area_def t fine g (3 * h - 2);
    area_range s coarse g r; area_range s d g r; area_range t fine g (3 * r);
    wide r; split_def fine coarse d r;
    in_row_def s coarse g r; in_row_def s d g r;
    in_row_def t fine g (3 * r); in_row_def t fine g (3 * r + 1); in_row_def t fine g (3 * r + 2);
    width_def s r; width_def t (3 * r); width_def t (3 * r + 1); width_def t (3 * r + 2);
    area_at_range coarse r; area_at_range d r;
    area_at_range fine (3 * r); area_at_range fine (3 * r + 1); area_at_range fine (3 * r + 2);
    let u : row = Iarray.Refined.get t (3 * r) in let v : row = Iarray.Refined.get t (3 * r + 1) in
    let x : row = Iarray.Refined.get t (3 * r + 2) in let y : row = Iarray.Refined.get s r in
    let (pixels @ total) (c : {c : int | 0 <= c && c < w}) (b : third) :
        {t : unit | (pixel u (3 * c + b) = g) = (pixel y c = g) && (pixel v (3 * c + b) = g) = (pixel y c = g)
          && (pixel x (3 * c + b) = g) = (pixel y c = g)} =
      same r 0 c b; same r 1 c b; same r 2 c b; at_def s r c;
      at_def t (3 * r) (3 * c + b); at_def t (3 * r + 1) (3 * c + b); at_def t (3 * r + 2) (3 * c + b) in
    three_rows u v x y (area_at fine (3 * r)) (area_at fine (3 * r + 1)) (area_at fine (3 * r + 2)) (area_at coarse r)
      (area_at d r) g w pixels;
    in_row_range s coarse g r; in_row_range s d g r; in_row_range t fine g (3 * r);
    in_row_range t fine g (3 * r + 1); in_row_range t fine g (3 * r + 2)
  end
[@@decreases let h : int = h in h]

(* {1 The map of [Regrid]} *)

(* No value is lost. Where [k] target pixels to a source pixel fit, but for a drift of less than half a
   target pixel, each of the parts of source pixel ([y], [x]) has its code. *)
let (kept @ total) (e : edge) (m : input) (o : {o : answer | right e m o})
    (k : int) (top : {f : int | Nested.near m.source.rows m.target.rows k f})
    (left : {f : int | Nested.near m.source.cols m.target.cols k f})
    (y : {y : int | 0 <= y && y < m.source.rows.size}) (x : {x : int | 0 <= x && x < m.source.cols.size})
    (r : {r : int | 0 <= r && r < m.target.rows.size}) (i : {i : int | 0 <= i && i < m.target.cols.size})
    (a : {a : int | Nested.part k top r y a}) (b : {b : int | Nested.part k left i x b}) :
    {u : unit | at o.map r i = carried (at m.outline r i) (at m.from y x)} =
  right_def e m o; accepted_def m; fits_def m.from m.source; fits_def m.outline m.target;
  let _ : {n : int | n = Iarray.length m.from && n <= 40_000} = Iarray.length m.from in
  even_at m.from m.source.cols.size m.source.rows.size y; width_def m.from y;
  let _ : {n : int | n = width m.from y && n <= 40_000} = Iarray.length (Iarray.Refined.get m.from y) in
  parts_of e m.source.rows m.target.rows k top r y a; parts_of e m.source.cols m.target.cols k left i x b;
  under_def e m.source.rows m.target.rows r y; under_def e m.source.cols m.target.cols i x;
  arrives e m o r i y x

(* Three target rows and columns to a source row and column, for the whole source and no more. *)
let[@def] by_three (m : input) =
  Nested.near m.source.rows m.target.rows 3 0 && Nested.near m.source.cols m.target.cols 3 0
  && 0 <= m.source.rows.size && m.source.rows.size <= 13_333 && m.target.rows.size = 3 * m.source.rows.size
  && 0 <= m.source.cols.size && m.source.cols.size <= 13_333 && m.target.cols.size = 3 * m.source.cols.size

(* So it is for every pair of grids that fit exactly. *)
let (by_three_when @ total) (m : {m : input | good m.target.rows && good m.target.cols
      && Multiple.multiple m.source.rows m.target.rows 3 0 && Multiple.multiple m.source.cols m.target.cols 3 0
      && 0 <= m.source.rows.size && m.source.rows.size <= 13_333 && m.target.rows.size = 3 * m.source.rows.size
      && 0 <= m.source.cols.size && m.source.cols.size <= 13_333 && m.target.cols.size = 3 * m.source.cols.size}) :
    {u : unit | by_three m} =
  by_three_def m; good_def m.target.rows; good_def m.target.cols;
  Multiple.exact m.source.rows m.target.rows 3 0; Multiple.exact m.source.cols m.target.cols 3 0

let (ninth @ total) (e : edge) (m : {m : input | by_three m}) (o : {o : answer | right e m o})
    (y : {y : int | 0 <= y && y < m.source.rows.size}) (a : third) (x : {x : int | 0 <= x && x < m.source.cols.size}) (b : third) :
    {u : unit | at o.map (3 * y + a) (3 * x + b) = carried (at m.outline (3 * y + a) (3 * x + b)) (at m.from y x)} =
  by_three_def m; Nested.part_def 3 0 (3 * y + a) y a; Nested.part_def 3 0 (3 * x + b) x b;
  kept e m o 3 0 0 y x (3 * y + a) (3 * x + b) a b

type inner = {g : int | 1 <= g && g <= 13}

(* The areas of a class before and after. All pixels of the target are inside. [d] says for each source
   row how far the area of a pixel may be from that of its nine parts. *)
let (areas_near @ total) (e : edge) (m : {m : input | by_three m}) (o : {o : answer | right e m o})
    (all : ((r : {r : int | 0 <= r && r < m.target.rows.size}) -> (i : {i : int | 0 <= i && i < m.target.cols.size}) ->
      {u : unit | at m.outline r i <> 15}) @ total)
    (fine : areas) (coarse : areas) (d : areas)
    (nine : ((r : {r : int | 0 <= r && r < m.source.rows.size}) -> {u : unit | split fine coarse d r}) @ total) (g : inner) :
    {u : unit | area m.from coarse g (Iarray.length m.from) - area o.map fine g (Iarray.length o.map)
        <= area m.from d g (Iarray.length m.from)
      && area o.map fine g (Iarray.length o.map) - area m.from coarse g (Iarray.length m.from)
        <= area m.from d g (Iarray.length m.from)} =
  let h = m.source.rows.size in let w = m.source.cols.size in
  by_three_def m; right_def e m o; accepted_def m; made_def e m o.row_of o.col_of o.map;
  fits_def m.from m.source; fits_def o.map m.target;
  let (wide @ total) (r : {r : int | 0 <= r && r < h}) : {u : unit | width m.from r = w && width o.map (3 * r) = 3 * w
      && width o.map (3 * r + 1) = 3 * w && width o.map (3 * r + 2) = 3 * w && split fine coarse d r} =
    even_at m.from w h r; even_at o.map (3 * w) (3 * h) (3 * r); even_at o.map (3 * w) (3 * h) (3 * r + 1);
    even_at o.map (3 * w) (3 * h) (3 * r + 2); nine r in
  let (same @ total) (r : {r : int | 0 <= r && r < h}) (a : third) (c : {c : int | 0 <= c && c < w}) (b : third) :
      {u : unit | (at o.map (3 * r + a) (3 * c + b) = g) = (at m.from r c = g)} =
    ninth e m o r a c b; all (3 * r + a) (3 * c + b);
    carried_def (at m.outline (3 * r + a) (3 * c + b)) (at m.from r c); meaning_def true (at m.from r c) in
  three_maps o.map m.from fine coarse d g w h wide same

let rec (part_free @ total) (v : row) (g : int) (n : {n : int | 0 <= n}) : {u : unit | part v 0 g n = 0} =
  part_def v 0 g n;
  if n = 0 then () else part_free v g (n - 1)
[@@decreases let n : int = n in n]

let rec (free @ total) (z : rows) (d : areas) (g : int) (n : {n : int | 0 <= n})
    (none : ((r : {r : int | 0 <= r && r < n}) -> {u : unit | area_at d r = 0}) @ total) : {u : unit | area z d g n = 0} =
  area_def z d g n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (r : {r : int | 0 <= r && r < k}) : {u : unit | area_at d r = 0} = none r in
    free z d g k fewer; none k; in_row_def z d g k;
    if k < Iarray.length z then begin
      let v : row = Iarray.Refined.get z k in
      let _ : {l : int | l = Iarray.length v && 0 <= l} = Iarray.length v in part_free v g (Iarray.length v)
    end else ()
  end
[@@decreases let n : int = n in n]

(* When each source pixel has just the area of its nine parts, every class keeps its area. With pixels
   of one area [p], and [9 * p] for the source, that is so. *)
let (areas_kept @ total) (e : edge) (m : {m : input | by_three m}) (o : {o : answer | right e m o})
    (all : ((r : {r : int | 0 <= r && r < m.target.rows.size}) -> (i : {i : int | 0 <= i && i < m.target.cols.size}) ->
      {u : unit | at m.outline r i <> 15}) @ total)
    (fine : areas) (coarse : areas)
    (nine : ((r : {r : int | 0 <= r && r < m.source.rows.size}) -> {u : unit |
      area_at coarse r = 3 * (area_at fine (3 * r) + area_at fine (3 * r + 1) + area_at fine (3 * r + 2))}) @ total) (g : inner) :
    {u : unit | area m.from coarse g (Iarray.length m.from) = area o.map fine g (Iarray.length o.map)} =
  let d : areas = [: :] in
  let (none @ total) (r : int) : {u : unit | area_at d r = 0} = area_at_def d r in
  let (exact @ total) (r : {r : int | 0 <= r && r < m.source.rows.size}) : {u : unit | split fine coarse d r} =
    none r; nine r; split_def fine coarse d r in
  areas_near e m o all fine coarse d exact g;
  let n : {n : int | n = Iarray.length m.from && 0 <= n} = Iarray.length m.from in
  let (empty @ total) (r : {r : int | 0 <= r && r < n}) : {u : unit | area_at d r = 0} = none r in
  free m.from d g n empty;
  area_range m.from coarse g n; area_range o.map fine g (Iarray.length o.map)

(* {1 There and back} *)

(* With three by three, the cut before source pixel [j] is before target pixel [3 * j]. *)
let (cut_three @ total) (e : edge) (s : {s : grid_axis | s.size <= 13_333}) (t : {t : grid_axis | Nested.near s t 3 0 && t.size = 3 * s.size})
    (j : {j : int | 0 <= j && j <= s.size}) (k : {k : int | cut e t s j k}) : {u : unit | k = 3 * j} =
  cut_def e t s j k;
  if 3 * j < k then begin
    let p = Twice.centre t (3 * j) in
    Nested.part_def 3 0 (3 * j) j 0; parts_of e s t 3 0 (3 * j) j 0; under_def e s t (3 * j) j; inside_def e s j p;
    ordered t (3 * j) (k - 1); reached_def e s j p; reached_def e s j (Twice.centre t (k - 1))
  end else if k < 3 * j then begin
    let i = 3 * j - 1 in let p = Twice.centre t i in
    Nested.part_def 3 0 i (j - 1) 2; parts_of e s t 3 0 i (j - 1) 2; under_def e s t i (j - 1); inside_def e s (j - 1) p;
    ordered t k i; reached_def e s j p; reached_def e s j (Twice.centre t k)
  end else ()

(* The most frequent code of the moved map, on the source's own grid, is the source again, for each class
   that is on the list. *)
let (back @ total) (e : edge) (m : {m : input | by_three m}) (o : {o : answer | right e m o})
    (all : ((r : {r : int | 0 <= r && r < m.target.rows.size}) -> (i : {i : int | 0 <= i && i < m.target.cols.size}) ->
      {u : unit | at m.outline r i <> 15}) @ total)
    (order : int iarray) (n : {n : input | n.from === o.map && n.source === m.target && n.target === m.source})
    (q : {q : Most.answer | Most.most_right e n order q})
    (r : {r : int | 0 <= r && r < m.source.rows.size})
    (i : {i : int | 0 <= i && i < m.source.cols.size && 1 <= at m.from r i && at m.from r i <= 13 && at n.outline r i <> 15})
    (k : {k : int | 0 <= k && k < Iarray.length order && Values.item order k = at m.from r i}) :
    {u : unit | at q.map r i = at m.from r i} =
  let g : {g : int | g = at m.from r i} = at m.from r i in
  by_three_def m; right_def e m o; accepted_def m; fits_def m.from m.source; fits_def m.outline m.target;
  Most.every_place e n order q r i; Most.due_def n order q.row_cuts q.col_cuts r i;
  cut_three e m.source.rows m.target.rows r (Values.item q.row_cuts r);
  cut_three e m.source.rows m.target.rows (r + 1) (Values.item q.row_cuts (r + 1));
  cut_three e m.source.cols m.target.cols i (Values.item q.col_cuts i);
  cut_three e m.source.cols m.target.cols (i + 1) (Values.item q.col_cuts (i + 1));
  let a = 3 * r in let c = 3 * i in
  let (code @ total) (y : third) (x : third) : {u : unit | at o.map (a + y) (c + x) = g} =
    ninth e m o r y i x; all (a + y) (c + x);
    carried_def (at m.outline (a + y) (c + x)) g; meaning_def true g in
  code 0 0; Most.counts o.map a (a + 3) c (c + 3) a c;
  Most.wins o.map order a (a + 3) c (c + 3) k;
  let w : {w : int | w = Most.winner o.map order a (a + 3) c (c + 3)} = Most.winner o.map order a (a + 3) c (c + 3) in
  let s = Most.somewhere o.map (Values.item order w) a (a + 3) c (c + 3) in
  code (s.row - a) (s.col - c);
  Most.common_def o.map order a (a + 3) c (c + 3);
  carried_def (at n.outline r i) g; meaning_def true g
