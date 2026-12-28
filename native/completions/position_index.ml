(* Entry 121, standardised-tpi: how far the topographic position of a pixel lies above the mean of its watershed, in
   hundredths of a standard deviation, plus a half, at two scales.

   The positions, their number, sum and sum of squares are those of [Landforms.from_elevation]. An index is in thousandths,
   rounded down. *)
open Landforms_spec
open Ring
open Measure
open Landforms

(* {1 Definition}

   With n positions t, their sum and v = n * (sum of squares) - sum^2, the mean is sum / n and the standard deviation, over
   all n, is the root of v, divided by n. So the index is 100 * (n t - sum) / (root of v) + 1/2. *)
module Root = struct
  open Bigint
  (* c * (root of v) <= x, for v above 0. *)
  let[@def] at_most (c : Bigint.t) (v : Bigint.t) (x : Bigint.t) =
    if c <= 0Z then 0Z <= x || x * x <= c * c * v else 0Z <= x && c * c * v <= x * x

  (* [k] is x / (root of v), rounded down. *)
  let[@def] is_floor (v : Bigint.t) (x : Bigint.t) (k : int) = at_most (of_int k) v x && not (at_most (of_int k + 1Z) v x)

  (* A hundred thousand times the distance of [t] from the mean, times [n]. *)
  let[@def] far (n : Bigint.t) (sum : Bigint.t) (t : int) = 100_000Z * (n * of_int t - sum)
end

(* The index [q] of the position [t]. None without a position, and none when all positions are equal. *)
let[@def] is_index (s : sums) (t : int) (q : int) =
  if t = none () || Bigint.compare (spread s) 0Z <= 0 then q = none ()
  else -4_000_000_000 <= q && q <= 4_000_001_000 && Root.is_floor (spread s) (Root.far s.n s.sum t) (q - 500)

module Cells_ = struct
  type key = { p : grid; s : sums; r : int }
  type elem = cell
  let[@def] test (k : key) (i : int) (q : cell) = let q : int = q in is_index k.s (at k.p k.r i) q
end
module Cells = Filled.Filled (Cells_)
module Lines_ = struct
  type key = { p : grid; s : sums }
  type elem = line
  let[@def] test (k : key) (r : int) (l : line) =
    Iarray.length l = width k.p r && Cells.all { p = k.p; s = k.s; r } 0 l (width k.p r)
end
module Lines = Filled.Filled (Lines_)

(* [x] has the shape of the map [p] of positions, and the index at every place. *)
let[@def] are_indexes (p : grid) (s : sums) (x : grid) =
  Iarray.length x = Iarray.length p && Lines.all { p; s } 0 x (Iarray.length p)

(* {1 No index is far from 0}  Of n values, none is farther from the mean than n - 1 times the variance allows. *)

module Far = struct
  open Bigint
  (* One value [t] is taken out of [n] with the sums [s] and [q]. *)
  let (left @ total) (n : Bigint.t) (s : Bigint.t) (q : Bigint.t) (t : Bigint.t) :
      {u : unit | n * ((n - 1Z) * (q - t * t) - (s - t) * (s - t)) + (n * t - s) * (n * t - s) = (n - 1Z) * (n * q - s * s)} = ()
  let (sign @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
  let (within @ total) (n : {n : Bigint.t | 1Z <= n && n <= 1_600_000_000Z}) (s : Bigint.t)
      (q : {q : Bigint.t | 0Z < Exact.spread n s q}) (t : {t : Bigint.t | 0Z <= Exact.spread (n - 1Z) (s - t) (q - t * t)}) :
      {u : unit | (n * t - s) * (n * t - s) <= 1_600_000_000Z * Exact.spread n s q} =
    Exact.spread_def n s q; Exact.spread_def (n - 1Z) (s - t) (q - t * t);
    left n s q t; sign n (Exact.spread (n - 1Z) (s - t) (q - t * t));
    let v = n * q - s * s in
    sign (1_600_000_001Z - n) v;
    let _ : {u : unit | (1_600_000_001Z - n) * v = 1_600_000_000Z * v - (n - 1Z) * v} = () in ()
  let (ends @ total) (x : Bigint.t) (v : {v : Bigint.t | 0Z < v && x * x <= 16_000_000_000_000_000_000Z * v}) :
      {u : unit | Root.at_most (0Z - 4_000_000_000Z) v x && not (Root.at_most 4_000_000_001Z v x)} =
    Root.at_most_def (0Z - 4_000_000_000Z) v x; Root.at_most_def 4_000_000_001Z v x
  let (scaled @ total) (a : Bigint.t) (v : {v : Bigint.t | a * a <= 1_600_000_000Z * v}) :
      {u : unit | (100_000Z * a) * (100_000Z * a) <= 16_000_000_000_000_000_000Z * v} =
    let _ : {u : unit | (100_000Z * a) * (100_000Z * a) = 10_000_000_000Z * (a * a)} = () in ()
end

(* The sums without one pixel are still the sums of some values. *)
let rec (row_without @ total) (g : grid) (r : int) (m : {m : int | 0 <= m}) (i : {i : int | 0 <= i && i < m && at g r i <> none ()})
    (n : Bigint.t) (s : Bigint.t) (q : {q : Bigint.t | sound n s q}) :
    {u : unit | (let t = Bigint.of_int (at g r i) in
      sound (Bigint.sub (Bigint.add n (row_powers 0 g r m)) 1Z) (Bigint.sub (Bigint.add s (row_powers 1 g r m)) t)
        (Bigint.sub (Bigint.add q (row_powers 2 g r m)) (Bigint.mul t t)))} =
  row_powers_def 0 g r m; row_powers_def 1 g r m; row_powers_def 2 g r m;
  let v = at g r (m - 1) in
  power_def 0 v; power_def 1 v; power_def 2 v; Exact.square_def (Bigint.of_int v);
  let t = Bigint.of_int (at g r i) in
  if i = m - 1 then row_sound g r (m - 1) n s q
  else begin
    row_without g r (m - 1) i n s q;
    if v = none () then () else begin
      let n' = Bigint.sub (Bigint.add n (row_powers 0 g r (m - 1))) 1Z in
      let s' = Bigint.sub (Bigint.add s (row_powers 1 g r (m - 1))) t in
      let q' = Bigint.sub (Bigint.add q (row_powers 2 g r (m - 1))) (Bigint.mul t t) in
      sound_def n' s' q'; Spread.more n' s' q' (Bigint.of_int v);
      let b = Bigint.of_int v in
      sound_def (Bigint.add n' 1Z) (Bigint.add s' b) (Bigint.add q' (Bigint.mul b b))
    end
  end
[@@decreases let m : int = m in m]

let rec (all_without @ total) (g : grid) (m : {m : int | 0 <= m}) (r : {r : int | 0 <= r && r < m})
    (i : {i : int | 0 <= i && i < width g r && at g r i <> none ()}) :
    {u : unit | (let t = Bigint.of_int (at g r i) in
      sound (Bigint.sub (powers 0 g m) 1Z) (Bigint.sub (powers 1 g m) t) (Bigint.sub (powers 2 g m) (Bigint.mul t t)))} =
  powers_def 0 g m; powers_def 1 g m; powers_def 2 g m; width_range g (m - 1);
  let k = m - 1 in
  if r = k then begin
    all_sound g k; row_without g k (width g k) i (powers 0 g k) (powers 1 g k) (powers 2 g k)
  end else begin
    let t = Bigint.of_int (at g r i) in
    all_without g k r i;
    row_sound g k (width g k) (Bigint.sub (powers 0 g k) 1Z) (Bigint.sub (powers 1 g k) t) (Bigint.sub (powers 2 g k) (Bigint.mul t t))
  end
[@@decreases let m : int = m in m]

let rec (row_number @ total) (g : grid) (r : int) (n : {n : int | 0 <= n && n <= 40_000}) :
    {u : unit | Bigint.( <= ) (row_powers 0 g r n) (Bigint.of_int n)} =
  row_powers_def 0 g r n; power_def 0 (at g r (n - 1)); if n = 0 then () else row_number g r (n - 1)
[@@decreases let n : int = n in n]
let rec (number_small @ total) (g : grid) (m : {m : int | 0 <= m && m <= 40_000}) :
    {u : unit | Bigint.( <= ) (powers 0 g m) (Bigint.of_int (m * 40_000))} =
  powers_def 0 g m; if m = 0 then () else begin width_range g (m - 1); row_number g (m - 1) (width g (m - 1)); number_small g (m - 1) end
[@@decreases let m : int = m in m]

(* {1 The index of a pixel} *)

type found = {k : int | -4_000_000_000 <= k && k <= 4_000_000_000}

let rec (find @ total) (v : Bigint.t) (x : Bigint.t) (low : {l : found | Root.at_most (Bigint.of_int l) v x})
    (high : {h : int | low < h && h <= 4_000_000_001 && not (Root.at_most (Bigint.of_int h) v x)}) : {k : found | Root.is_floor v x k} =
  if high = low + 1 then begin ghost_ (Root.is_floor_def v x low); low end
  else begin
    let m = low + Int.Refined.div (high - low) 2 in
    if Root.at_most (Bigint.of_int m) v x then find v x m high else find v x low m
  end
[@@decreases let low : int = low in let high : int = high in high - low]

let (index_of @ total) (p : grid) (s : {s : sums | sums_of p s}) (r : int) (i : int) : {q : cell | is_index s (at p r i) q} =
  ghost_ (is_index_def s (at p r i) (none ()));
  let t = value p r i in
  if t = none () then none ()
  else begin
    let v = spread s in
    if Bigint.compare v 0Z <= 0 then none ()
    else begin
      let x = Root.far s.n s.sum t in
      ghost_ (
        width_range p r; width_def p r; at_def p r i; (if 0 <= i && i < width p r then () else beyond p r i);
        let m : {m : int | m = Iarray.length p && 0 <= m && m <= 40_000} = Iarray.length p in
        sums_of_def p s; spread_def s; number_small p m; all_sound p m; all_without p m r i; Root.far_def s.n s.sum t;
        let b = Bigint.of_int t in
        sound_def s.n s.sum s.squares;
        sound_def (Bigint.sub s.n 1Z) (Bigint.sub s.sum b) (Bigint.sub s.squares (Bigint.mul b b));
        Far.within s.n s.sum s.squares b;
        let a = Bigint.sub (Bigint.mul s.n b) s.sum in
        Far.scaled a v; Far.ends x v);
      let q = find v x (-4_000_000_000) 4_000_000_001 + 500 in
      ghost_ (is_index_def s t q);
      q
    end
  end

(* {1 The two maps} *)

(* Not total: filling can run out of memory. *)
let indexes (p : grid) (s : {s : sums | sums_of p s}) : {x : grid | are_indexes p s x} =
  let m : {m : int | m = Iarray.length p && 0 <= m && m <= 40_000} = Iarray.length p in
  let lines : Lines_.key = { p; s } in
  let line (r : {r : int | 0 <= r && r < m}) : {l : line | Lines_.test lines r l} =
    let n : {n : int | n = width p r && 0 <= n && n <= 40_000} = width_of p r in
    let cells : Cells_.key = { p; s; r } in
    let one (i : {i : int | 0 <= i && i < n}) : {q : cell | Cells_.test cells i q} =
      let q : cell = index_of p s r i in ghost_ (Cells_.test_def cells i q); q in
    let l : line = Cells.fill cells n one 0 n in
    ghost_ (Lines_.test_def lines r l);
    l in
  let x : grid = Lines.fill lines m line 0 m in
  ghost_ (are_indexes_def p s x);
  x

type result = { answer : Landforms.answer; small : grid; large : grid }

(* The landforms as [Landforms.from_elevation] gives them, and the indexes of its two maps of positions. When the maps are
   refused there, there is no index. *)
let[@def] is_result (r : rule) (m : land_maps) (o : result) =
  from_right r m o.answer
  && (if surveyed m then
        are_indexes o.answer.found.small_position o.answer.found.small_sums o.small
        && are_indexes o.answer.found.large_position o.answer.found.large_sums o.large
      else Iarray.length o.small = 0 && Iarray.length o.large = 0)

let position_index (r : rule) (m : land_maps) : {o : result | is_result r m o} =
  let answer = Landforms.from_elevation r m in
  let f = answer.found in
  if check_surveyed m then begin
    ghost_ (from_right_def r m answer; answered_def r (with_slopes m answer.slope_map) f);
    let small = indexes f.small_position f.small_sums in
    let large = indexes f.large_position f.large_sums in
    let o = { answer; small; large } in
    ghost_ (is_result_def r m o);
    o
  end else begin
    let o = { answer; small = Landforms.empty; large = Landforms.empty } in
    ghost_ (is_result_def r m o);
    o
  end

(* {1 A second time, at every place} *)

(* The index at a place, and none outside the map. *)
let (index_at @ total) (p : grid) (s : sums) (x : {x : grid | are_indexes p s x}) (r : int) (i : int) :
    {u : unit | is_index s (at p r i) (at x r i)} =
  are_indexes_def p s x; width_def p r; width_def x r;
  let n : {n : int | n = Iarray.length p && 0 <= n} = Iarray.length p in
  if 0 <= r && r < n then begin
    let l : line = Iarray.Refined.get x r in
    let lines : Lines_.key = { p; s } in let cells : Cells_.key = { p; s; r } in
    Lines.at lines 0 x n r; Lines.good_def lines 0 x r; Lines_.test_def lines r l; width_range p r; at_def x r i; cell_of_def l i;
    if 0 <= i && i < width p r then begin
      Cells.at cells 0 l (width p r) i; Cells.good_def cells 0 l i; Cells_.test_def cells i (Iarray.Refined.get l i)
    end else begin beyond p r i; beyond x r i; is_index_def s (at p r i) (none ()) end
  end else begin beyond p r i; beyond x r i; is_index_def s (at p r i) (none ()) end

(* The heights that the rings see: with [clip], those of the zone alone. *)
let[@def] seen_in (r : rule) (m : land_maps) (o : result) : grid = if r.clip then o.answer.found.clipped else m.ground

(* The positions, their sums and the indexes at the large scale or at the small one. *)
let[@def] positions_at (large : bool) (o : result) : grid = if large then o.answer.found.large_position else o.answer.found.small_position
let[@def] sums_at (large : bool) (o : result) : sums = if large then o.answer.found.large_sums else o.answer.found.small_sums
let[@def] indexes_at (large : bool) (o : result) : grid = if large then o.large else o.small
let[@def] ring_at (large : bool) (r : rule) : ring = if large then r.large else r.small

(* {2 What an answer says of a pixel}  The height [h] and the mean of its ring give the position, and the position its
   index. Outside the zone, without a height, or without a height on the ring there is no index. *)
let (pixel_index @ total) (r : rule) (m : land_maps) (o : {o : result | is_result r m o && surveyed m}) (large : bool) (y : int) (x : int) :
    {u : unit | sums_of (positions_at large o) (sums_at large o)
      && is_index (sums_at large o) (at (positions_at large o) y x) (at (indexes_at large o) y x)
      && (if 0 <= x && x < width m.ground y && inside (at m.area y x)
          then is_position (seen_in r m o) (ring_at large r) y x (at (positions_at large o) y x)
          else at (positions_at large o) y x = none () && at (indexes_at large o) y x = none ())} =
  let f = o.answer.found in let w = with_slopes m o.answer.slope_map in
  is_result_def r m o; from_right_def r m o.answer; answered_def r w f; seen_in_def r m o; with_slopes_def m o.answer.slope_map;
  positions_at_def large o; sums_at_def large o; indexes_at_def large o; ring_at_def large r;
  let seen = seen_in r m o in let ring = ring_at large r in let s = sums_at large o in
  let p = positions_at large o in let q = indexes_at large o in
  index_at p s q y x;
  let k = positions seen m.area ring in
  positions_def seen m.area ring; place k m.ground p y x; is_index_def s (at p y x) (at q y x);
  if 0 <= x && x < width m.ground y then begin wanted_def k y x (at p y x); at_def m.ground y x; width_def m.ground y end else ()

(* {2 The index in ordinary products}  Take any two fractions [low / u] and [high / u] with the root of v between them, such
   as decimals of it. Then the index lies where they say. *)
module Bracket = struct
  open Bigint
  let (sign @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
  let (root_less @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | 0Z <= b && a * a <= b * b}) : {u : unit | a <= b} =
    if b < a then begin let _ : {u : unit | a * a - b * b = (a - b) * (a + b)} = () in
      let _ : {u : unit | 0Z < (a - b) * (a + b)} = () in () end else ()
  let (times @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | a <= b}) (c : {c : Bigint.t | 0Z <= c}) : {u : unit | c * a <= c * b} =
    sign c (b - a); let _ : {u : unit | c * (b - a) = c * b - c * a} = () in ()
  let (squares @ total) (a : Bigint.t) (b : Bigint.t) : {u : unit | (a * b) * (a * b) = (a * a) * (b * b)} = ()
  let (root_square @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | a <= b}) : {u : unit | a * a <= b * b} =
    let _ : {u : unit | b * b - a * a = (b - a) * (b + a)} = () in sign (b - a) (b + a)
  (* c * root <= x, with c from 0 and p / u not above the root. *)
  let (up @ total) (c : {c : Bigint.t | 0Z <= c}) (v : {v : Bigint.t | 0Z < v}) (x : {x : Bigint.t | 0Z <= x && c * c * v <= x * x})
      (u : {u : Bigint.t | 0Z < u}) (p : {p : Bigint.t | 0Z <= p && p * p <= u * u * v}) : {w : unit | c * p <= x * u} =
    squares c p; squares x u; sign c c; sign p p; sign u u; sign (u * u) v;
    times (p * p) (u * u * v) (c * c); sign c p; sign x u; sign (c * c) v; times (c * c * v) (x * x) (u * u);
    let _ : {w : unit | (c * c) * (u * u * v) = (u * u) * (c * c * v)} = () in
    root_less (c * p) (x * u)
  (* x <= c * root, with c and x from 0 and the root not above p / u. *)
  let (down @ total) (c : {c : Bigint.t | 0Z <= c}) (v : {v : Bigint.t | 0Z < v}) (x : {x : Bigint.t | 0Z <= x && x * x <= c * c * v})
      (u : {u : Bigint.t | 0Z < u}) (p : {p : Bigint.t | 0Z <= p && u * u * v <= p * p}) : {w : unit | x * u <= c * p} =
    squares c p; squares x u; sign c c; sign p p; sign u u; sign (u * u) v; sign x x;
    times (u * u * v) (p * p) (c * c); sign c p; sign x u; times (x * x) (c * c * v) (u * u);
    let _ : {w : unit | (c * c) * (u * u * v) = (u * u) * (c * c * v)} = () in
    root_less (x * u) (c * p)
end

type above = {b : Bigint.t | 0 < Bigint.compare b 0Z}

(* [low / u] and [high / u] have the root of [v] between them. *)
let[@def] about_root (v : Bigint.t) (u : Bigint.t) (low : Bigint.t) (high : Bigint.t) =
  0 <= Bigint.compare low 0Z && 0 <= Bigint.compare high 0Z
  && Bigint.compare (Bigint.mul low low) (Bigint.mul (Bigint.mul u u) v) <= 0 && Bigint.compare (Bigint.mul (Bigint.mul u u) v) (Bigint.mul high high) <= 0

(* The index [q] in thousandths, less the half, times the deviation, against the distance from the mean: at most that, and
   more than that with one thousandth more. *)
module Said = struct
  open Bigint
  let[@def] near (n : Bigint.t) (sum : Bigint.t) (t : int) (u : Bigint.t) (low : Bigint.t) (high : Bigint.t) (q : int) =
    let far : Bigint.t = (n * of_int t - sum) * 100_000Z * u in
    let k : Bigint.t = of_int q - 500Z in
    (if 0Z <= k then k * low <= far else k * high <= far)
    && (if 0Z < k + 1Z then far <= (k + 1Z) * high else far <= (k + 1Z) * low)
  let (floor_says @ total) (v : {v : Bigint.t | 0Z < v}) (x : Bigint.t) (k : {k : int | Root.is_floor v x k}) (u : {u : Bigint.t | 0Z < u})
      (low : {b : Bigint.t | 0Z <= b && b * b <= u * u * v}) (high : {b : Bigint.t | 0Z <= b && u * u * v <= b * b}) :
      {w : unit | (if 0Z <= of_int k then of_int k * low <= x * u else of_int k * high <= x * u)
        && (if 0Z < of_int k + 1Z then x * u <= (of_int k + 1Z) * high else x * u <= (of_int k + 1Z) * low)} =
    let c = of_int k in
    let d = c + 1Z in
    Root.is_floor_def v x k; Root.at_most_def c v x; Root.at_most_def d v x;
    let m = 0Z - x in
    let _ : {w : unit | m * m = x * x && m * u = 0Z - x * u} = () in
    let _ : {w : unit | (0Z - c) * (0Z - c) = c * c && (0Z - d) * (0Z - d) = d * d && (0Z - c) * high = 0Z - c * high && (0Z - d) * low = 0Z - d * low} = () in
    (if 0Z < c then Bracket.up c v x u low
     else if 0Z <= x then begin Bracket.sign x u; Bracket.sign (0Z - c) high end
     else Bracket.down (0Z - c) v m u high);
    (if 0Z < d then begin
       if 0Z <= x then Bracket.down d v x u high else begin Bracket.sign m u; Bracket.sign d high end end
     else Bracket.up (0Z - d) v m u low)
end

let (index_says @ total) (s : sums) (t : {t : int | t <> none () && 0 < Bigint.compare (spread s) 0Z}) (q : {q : int | is_index s t q})
    (u : above) (low : Bigint.t) (high : {h : Bigint.t | about_root (spread s) u low h}) : {w : unit | Said.near s.n s.sum t u low high q} =
  is_index_def s t q; about_root_def (spread s) u low high; Root.far_def s.n s.sum t; Said.near_def s.n s.sum t u low high q;
  Said.floor_says (spread s) (Root.far s.n s.sum t) (q - 500) u low high;
  let _ : {w : unit | Bigint.mul (Root.far s.n s.sum t) u = Bigint.mul (Bigint.mul (Bigint.sub (Bigint.mul s.n (Bigint.of_int t)) s.sum) 100_000Z) u} = () in ()

(* No index without a position, and none when no position differs from another. In all other cases there is one. *)
let (none_says @ total) (s : sums) (t : int) (q : {q : int | is_index s t q}) :
    {w : unit | (q = none ()) = (t = none () || Bigint.compare (Bigint.mul s.n s.squares) (Bigint.mul s.sum s.sum) <= 0)} =
  is_index_def s t q; spread_def s; Exact.spread_def s.n s.sum s.squares

(* {2 Above and below the mean, order, and the classes of the landforms} *)

module Order = struct
  open Bigint
  (* What is at most [x] is at most anything larger. *)
  let (wider @ total) (c : Bigint.t) (v : {v : Bigint.t | 0Z < v}) (x : {x : Bigint.t | Root.at_most c v x}) (y : {y : Bigint.t | x <= y}) :
      {u : unit | Root.at_most c v y} =
    Root.at_most_def c v x; Root.at_most_def c v y;
    if 0Z <= y then (if 0Z <= x then Bracket.root_square x y else ()) else Bracket.root_square (0Z - y) (0Z - x)
  (* And so is anything smaller. *)
  let (smaller @ total) (c : Bigint.t) (v : {v : Bigint.t | 0Z < v}) (x : {x : Bigint.t | Root.at_most c v x}) (b : {b : Bigint.t | b <= c}) :
      {u : unit | Root.at_most b v x} =
    Root.at_most_def c v x; Root.at_most_def b v x;
    if 0Z < b then begin Bracket.root_square b c; Bracket.sign (c * c - b * b) v; let _ : {u : unit | (c * c - b * b) * v = c * c * v - b * b * v} = () in () end
    else if 0Z <= x then ()
    else begin
      Bracket.root_square (0Z - c) (0Z - b); Bracket.sign (b * b - c * c) v;
      let _ : {u : unit | (b * b - c * c) * v = b * b * v - c * c * v && (0Z - c) * (0Z - c) = c * c && (0Z - b) * (0Z - b) = b * b} = () in () end
end

(* A larger position never has a smaller index. So one position has one index. *)
let (in_order @ total) (s : {s : sums | 0 < Bigint.compare (spread s) 0Z}) (t : {t : int | t <> none ()}) (u : {u : int | u <> none () && t <= u})
    (q : {q : int | is_index s t q}) (r : {r : int | is_index s u r}) : {w : unit | Bigint.compare s.n 0Z < 0 || q <= r} =
  if Bigint.compare s.n 0Z < 0 || q <= r then () else begin
    let v = spread s in let x = Root.far s.n s.sum t in let y = Root.far s.n s.sum u in
    is_index_def s t q; is_index_def s u r; Root.far_def s.n s.sum t; Root.far_def s.n s.sum u;
    Root.is_floor_def v x (q - 500); Root.is_floor_def v y (r - 500);
    let a = Bigint.of_int t in let b = Bigint.of_int u in
    Bracket.sign s.n (Bigint.sub b a);
    let _ : {w : unit | Bigint.mul s.n (Bigint.sub b a) = Bigint.sub (Bigint.mul s.n b) (Bigint.mul s.n a)} = () in
    Order.wider (Bigint.of_int (q - 500)) v x y; Order.smaller (Bigint.of_int (q - 500)) v y (Bigint.of_int (r - 500 + 1))
  end

(* A position at the mean or above it has at least a half, and one below the mean less. *)
let (half @ total) (s : {s : sums | 0 < Bigint.compare (spread s) 0Z}) (t : {t : int | t <> none ()}) (q : {q : int | is_index s t q}) :
    {w : unit | (500 <= q) = (Bigint.compare s.sum (Bigint.mul s.n (Bigint.of_int t)) <= 0)} =
  let v = spread s in let x = Root.far s.n s.sum t in
  is_index_def s t q; Root.far_def s.n s.sum t; Root.is_floor_def v x (q - 500);
  Root.at_most_def 0Z v x; Root.at_most_def (Bigint.of_int (q - 500)) v x; Root.at_most_def (Bigint.of_int (q - 500 + 1)) v x;
  if 500 <= q then Order.smaller (Bigint.of_int (q - 500)) v x 0Z
  else if Bigint.compare x 0Z < 0 then () else Order.smaller 0Z v x (Bigint.of_int (q - 500 + 1))

module Classes = struct
  open Bigint
  (* A thousand times the distance is at least [k - 5] deviations when a hundred thousand times it is at least [100 k - 500]. *)
  let (high @ total) (a : Bigint.t) (k : {k : Bigint.t | 5Z < k}) (v : {v : Bigint.t | 0Z < v}) :
      {u : unit | Stdlib.( = ) (Root.at_most (100Z * k - 500Z) v (100_000Z * a)) (not (Exact.below_root (1000Z * a) (k - 5Z) v))} =
    let c = k - 5Z in let b = 1000Z * a in
    Root.at_most_def (100Z * k - 500Z) v (100_000Z * a); Exact.below_root_def b c v;
    let _ : {u : unit | (100Z * k - 500Z) * (100Z * k - 500Z) * v = 10_000Z * (c * c * v)} = () in
    let _ : {u : unit | (100_000Z * a) * (100_000Z * a) = 10_000Z * (b * b)} = () in ()
  (* It is at most [- (k + 5)] deviations when the other is at most [- 100 k - 500], and more otherwise. *)
  let (low @ total) (a : Bigint.t) (k : {k : Bigint.t | 0Z < k}) (v : {v : Bigint.t | 0Z < v}) :
      {u : unit | Stdlib.( = ) (Root.at_most (0Z - 100Z * k - 500Z) v (100_000Z * a)) (0Z <= a || (1000Z * a) * (1000Z * a) <= (k + 5Z) * (k + 5Z) * v)
        && Stdlib.( = ) (Exact.below_root (0Z - 1000Z * a) (k + 5Z) v) (0Z <= a || (1000Z * a) * (1000Z * a) < (k + 5Z) * (k + 5Z) * v)
        && (not (Root.at_most (0Z - 100Z * k - 499Z) v (100_000Z * a)) || Exact.below_root (0Z - 1000Z * a) (k + 5Z) v)} =
    let c = k + 5Z in let b = 1000Z * a in
    Root.at_most_def (0Z - 100Z * k - 500Z) v (100_000Z * a); Exact.below_root_def (0Z - b) c v;
    let _ : {u : unit | (0Z - 100Z * k - 500Z) * (0Z - 100Z * k - 500Z) * v = 10_000Z * (c * c * v)} = () in
    let _ : {u : unit | (100_000Z * a) * (100_000Z * a) = 10_000Z * (b * b) && (0Z - b) * (0Z - b) = b * b} = () in
    Bracket.sign c c; Bracket.sign (c * c) v;
    Root.at_most_def (0Z - 100Z * k - 499Z) v (100_000Z * a);
    let _ : {u : unit | (0Z - 100Z * k - 499Z) * (0Z - 100Z * k - 499Z) * v = (100Z * k + 499Z) * (100Z * k + 499Z) * v} = () in
    let _ : {u : unit | 10_000Z * (c * c * v) = (100Z * k + 499Z) * (100Z * k + 499Z) * v + (200Z * k + 999Z) * v} = () in
    let _ : {u : unit | 0Z < (200Z * k + 999Z) * v} = () in ()
end

(* The landforms put a pixel high when its index is at least the limit, and low when it is at most minus the limit. The
   limit [k] of [place_of] is in tenths of the index. Rounded down, an index just below the lower limit cannot be told from
   one just above it in the last thousandth alone. *)
let (classes_agree @ total) (s : {s : sums | 0 < Bigint.compare (spread s) 0Z}) (t : {t : int | t <> none ()})
    (k : {k : int | 300 <= k && k <= 3000}) (q : {q : int | is_index s t q}) :
    {w : unit | (place_of s k t === High) = (100 * k <= q) && (not (place_of s k t === Low) || q <= -100 * k) && (not (q < -100 * k) || place_of s k t === Low)} =
  let v = spread s in let x = Root.far s.n s.sum t in let e = Bigint.of_int k in
  let a = Bigint.sub (Bigint.mul s.n (Bigint.of_int t)) s.sum in
  is_index_def s t q; Root.far_def s.n s.sum t; Root.is_floor_def v x (q - 500); place_of_def s k t;
  Exact.distance_def s.n s.sum t; Exact.minus_def (Exact.distance s.n s.sum t); Exact.shifted_def k 5; Exact.shifted_def k (-5);
  Classes.high a e v; Classes.low a e v;
  (if 100 * k <= q then Order.smaller (Bigint.of_int (q - 500)) v x (Bigint.of_int (100 * k - 500))
   else if Root.at_most (Bigint.of_int (100 * k - 500)) v x then Order.smaller (Bigint.of_int (100 * k - 500)) v x (Bigint.of_int (q - 499)) else ());
  Root.at_most_def (Bigint.of_int (-100 * k - 500)) v x;
  (if q < -100 * k then begin
     if Root.at_most (Bigint.of_int (-100 * k - 500)) v x then Order.smaller (Bigint.of_int (-100 * k - 500)) v x (Bigint.of_int (q - 499)) else () end
   else ());
  if -100 * k < q then Order.smaller (Bigint.of_int (q - 500)) v x (Bigint.of_int (-100 * k - 499)) else ();
  Root.at_most_def (Bigint.of_int (-100 * k - 499)) v x
