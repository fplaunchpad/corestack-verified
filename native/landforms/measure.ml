(* The position of a pixel, the sums of a map, the limit, and the places on the scale: laws and code. *)
open Landforms_spec
open Ring

(* {1 Position} *)

(* What the code needs beside the map of heights. *)
type tools = { cells : table; heights : table; small : halves; large : halves }

let[@def] ready (g : grid) (k : ring) (t : tools) =
  is_table Cells g t.cells && is_table Heights g t.heights
  && halved k.inner k.outer t.small && halved k.outer k.outer t.large

let tools_for (g : grid) (k : good_ring) (cells : {t : table | is_table Cells g t}) (heights : {t : table | is_table Heights g t}) :
    {t : tools | ready g k t} =
  let t = { cells; heights; small = halves k.inner k.outer; large = halves k.outer k.outer } in
  ghost_ (ready_def g k t);
  t

module Mean = struct
  open Bigint
  let (from_quotient @ total) (h : int) (cells : int) (sum : int)
      (n : {n : int | of_int n = -10_000Z * of_int sum})
      (q : {q : int | Rounding.Exact.nearest n cells q}) (t : {t : int | of_int t = 10_000Z * of_int h + of_int q}) :
      {u : unit | Exact.is_above_mean h cells sum t} =
    Rounding.Exact.nearest_def n cells q; Exact.is_above_mean_def h cells sum t

  let (one @ total) (h : int) (cells : {c : int | of_int c > 0Z}) (sum : int)
      (t : {t : int | Exact.is_above_mean h cells sum t}) (v : {t : int | Exact.is_above_mean h cells sum t}) :
      {u : unit | of_int t = of_int v} =
    Exact.is_above_mean_def h cells sum t; Exact.is_above_mean_def h cells sum v;
    if of_int t < of_int v then () else if of_int v < of_int t then () else ()
end

(* A pixel has one position. *)
let (one_position @ total) (g : grid) (k : ring) (r : int) (i : int) (t : {t : int | is_position g k r i t})
    (v : {t : int | is_position g k r i t}) : {u : unit | t = v} =
  is_position_def g k r i t; is_position_def g k r i v;
  if is_height (at g r i) && 0 < ring_sum Cells g k r i then
    Mean.one (at g r i) (ring_sum Cells g k r i) (ring_sum Heights g k r i) t v
  else ()

let (position_of @ total) (g : grid) (k : good_ring) (t : {t : tools | ready g k t}) (r : spot) (i : spot) :
    {v : int | is_position g k r i v} =
  ghost_ (ready_def g k t; ring_sum_def Cells g k r i; ring_sum_def Heights g k r i; rows_mean g k r i k.outer);
  let h = value g r i in
  if is_height h then begin
    let cells = sum_of Cells g k t.cells t.small t.large r i in
    if 0 < cells then begin
      let sum = sum_of Heights g k t.heights t.small t.large r i in
      let n = -10_000 * sum in
      let q = Rounding.divide Rounding.Nearest n cells in
      ghost_ (Rounding.rounds_def Rounding.Nearest n cells q;
              Rounding.Exact.between_def (-10_000_000_000) 1_000_000_000 n cells;
              Rounding.stays Rounding.Nearest (-10_000_000_000) 1_000_000_000 n cells q);
      let v = 10_000 * h + q in
      ghost_ (Mean.from_quotient h cells sum n q v;
              is_position_def g k r i v);
      v
    end else begin ghost_ (is_position_def g k r i (none ())); none () end
  end else begin ghost_ (is_position_def g k r i (none ())); none () end

(* {1 Sums} *)

let rec (row_scan @ total) (g : grid) (r : int) (i : {i : int | 0 <= i && i <= width g r})
    (n : {n : Bigint.t | n === row_powers 0 g r i}) (s : {n : Bigint.t | n === row_powers 1 g r i})
    (q : {n : Bigint.t | n === row_powers 2 g r i}) :
    {o : sums | o.n === row_powers 0 g r (width g r) && o.sum === row_powers 1 g r (width g r)
      && o.squares === row_powers 2 g r (width g r)} =
  if i = width_of g r then { n; sum = s; squares = q }
  else begin
    let v = value g r i in
    ghost_ (row_powers_def 0 g r (i + 1); row_powers_def 1 g r (i + 1); row_powers_def 2 g r (i + 1);
            width_range g r; power_def 0 v; power_def 1 v; power_def 2 v; Exact.square_def (Bigint.of_int v));
    if v = none () then row_scan g r (i + 1) n s q
    else begin
      let b = Bigint.of_int v in
      row_scan g r (i + 1) (Bigint.add n 1Z) (Bigint.add s b) (Bigint.add q (Bigint.mul b b))
    end
  end
[@@decreases let i : int = i in width g r - i]

let rec (scan @ total) (g : grid) (m : {m : int | 0 <= m && m <= Iarray.length g})
    (n : {n : Bigint.t | n === powers 0 g m}) (s : {n : Bigint.t | n === powers 1 g m})
    (q : {n : Bigint.t | n === powers 2 g m}) : {o : sums | sums_of g o} =
  if m = Iarray.length g then begin
    let o = { n; sum = s; squares = q } in
    ghost_ (sums_of_def g o);
    o
  end else begin
    ghost_ (row_powers_def 0 g m 0; row_powers_def 1 g m 0; row_powers_def 2 g m 0; width_range g m;
            powers_def 0 g (m + 1); powers_def 1 g (m + 1); powers_def 2 g (m + 1));
    let o = row_scan g m 0 0Z 0Z 0Z in
    scan g (m + 1) (Bigint.add n o.n) (Bigint.add s o.sum) (Bigint.add q o.squares)
  end
[@@decreases let m : int = m in Iarray.length g - m]

let (sums_for @ total) (g : grid) : {o : sums | sums_of g o} =
  ghost_ (powers_def 0 g 0; powers_def 1 g 0; powers_def 2 g 0);
  scan g 0 0Z 0Z 0Z

(* {1 The spread is not negative}  So the root in the rule exists. *)

module Spread = struct
  open Bigint
  let (square_from_0 @ total) (a : Bigint.t) : {u : unit | 0Z <= a * a} = ()
  let (positive @ total) (n : {n : Bigint.t | n > 0Z}) (x : {x : Bigint.t | 0Z <= n * x}) : {u : unit | 0Z <= x} = ()
  let (as_square @ total) (n : Bigint.t) (s : Bigint.t) (q : Bigint.t) (v : Bigint.t) :
      {u : unit | n * (n * (v * v) - 2Z * (s * v) + q) = (n * v - s) * (n * v - s) + (n * q - s * s)} = ()
  let (opened @ total) (n : Bigint.t) (s : Bigint.t) (q : Bigint.t) (v : Bigint.t) :
      {u : unit | (n + 1Z) * (q + v * v) - (s + v) * (s + v) = (n * q - s * s) + (n * (v * v) - 2Z * (s * v) + q)} = ()
  let (more @ total) (n : {n : Bigint.t | 0Z <= n}) (s : Bigint.t)
      (q : {q : Bigint.t | 0Z <= Exact.spread n s q && 0Z <= q && (n > 0Z || (s = 0Z && q = 0Z))}) (v : Bigint.t) :
      {u : unit | 0Z <= Exact.spread (n + 1Z) (s + v) (q + v * v) && 0Z <= q + v * v} =
    Exact.spread_def n s q; Exact.spread_def (n + 1Z) (s + v) (q + v * v);
    square_from_0 v; square_from_0 (n * v - s); as_square n s q v; opened n s q v;
    if n = 0Z then () else positive n (n * (v * v) - 2Z * (s * v) + q)
end

let[@def] sound (n : Bigint.t) (s : Bigint.t) (q : Bigint.t) =
  0 <= Bigint.compare n 0Z && 0 <= Bigint.compare q 0Z && 0 <= Bigint.compare (Exact.spread n s q) 0Z
  && (Bigint.compare n 0Z > 0 || (Bigint.equal s 0Z && Bigint.equal q 0Z))

let rec (row_sound @ total) (g : grid) (r : int) (m : {m : int | 0 <= m})
    (n : Bigint.t) (s : Bigint.t) (q : {q : Bigint.t | sound n s q}) :
    {u : unit | sound (Bigint.add n (row_powers 0 g r m)) (Bigint.add s (row_powers 1 g r m)) (Bigint.add q (row_powers 2 g r m))} =
  row_powers_def 0 g r m; row_powers_def 1 g r m; row_powers_def 2 g r m;
  if m = 0 then () else begin
    row_sound g r (m - 1) n s q;
    let v = at g r (m - 1) in
    if v = none () then () else begin
      let n' = Bigint.add n (row_powers 0 g r (m - 1)) in
      let s' = Bigint.add s (row_powers 1 g r (m - 1)) in
      let q' = Bigint.add q (row_powers 2 g r (m - 1)) in
      power_def 0 v; power_def 1 v; power_def 2 v; Exact.square_def (Bigint.of_int v);
      sound_def n' s' q'; Spread.more n' s' q' (Bigint.of_int v);
      sound_def (Bigint.add n (row_powers 0 g r m)) (Bigint.add s (row_powers 1 g r m)) (Bigint.add q (row_powers 2 g r m))
    end
  end
[@@decreases let m : int = m in m]

let rec (all_sound @ total) (g : grid) (m : {m : int | 0 <= m}) :
    {u : unit | sound (powers 0 g m) (powers 1 g m) (powers 2 g m)} =
  powers_def 0 g m; powers_def 1 g m; powers_def 2 g m;
  if m = 0 then begin Exact.spread_def 0Z 0Z 0Z; sound_def 0Z 0Z 0Z end
  else begin
    all_sound g (m - 1); width_range g (m - 1);
    row_sound g (m - 1) (width g (m - 1)) (powers 0 g (m - 1)) (powers 1 g (m - 1)) (powers 2 g (m - 1))
  end
[@@decreases let m : int = m in m]

let (spread_from_0 @ total) (g : grid) (s : {s : sums | sums_of g s}) :
    {u : unit | 0 <= Bigint.compare s.n 0Z && 0 <= Bigint.compare (spread s) 0Z} =
  let n : {n : int | n = Iarray.length g && 0 <= n} = Iarray.length g in
  sums_of_def g s; spread_def s; all_sound g n; sound_def (powers 0 g n) (powers 1 g n) (powers 2 g n)

(* {1 Places on the scale} *)

let[@def] is_low (s : sums) (k : int) (t : int) =
  Bigint.compare (spread s) 0Z > 0
  && not (Exact.below_root (Exact.minus (Exact.distance s.n s.sum t)) (Exact.shifted k 5) (spread s))
let[@def] is_high (s : sums) (k : int) (t : int) =
  Bigint.compare (spread s) 0Z > 0
  && not (Exact.below_root (Exact.distance s.n s.sum t) (Exact.shifted k (-5)) (spread s))

let (by_sides @ total) (s : sums) (k : int) (t : int) :
    {u : unit | place_of s k t === (if is_low s k t then Low else if is_high s k t then High else Middle)} =
  place_of_def s k t; is_low_def s k t; is_high_def s k t

module Order = struct
  open Bigint
  let (farther @ total) (n : {n : Bigint.t | 0Z <= n}) (sum : Bigint.t) (t : int) (v : {v : int | of_int t <= of_int v}) :
      {u : unit | Exact.distance n sum t <= Exact.distance n sum v} =
    Exact.distance_def n sum t; Exact.distance_def n sum v
  (* What is not below the root stays so when it grows. *)
  let (grows @ total) (a : Bigint.t) (b : {b : Bigint.t | a <= b}) (c : Bigint.t)
      (v : {v : Bigint.t | not (Exact.below_root a c v)}) : {u : unit | not (Exact.below_root b c v)} =
    Exact.below_root_def a c v; Exact.below_root_def b c v; Squares.grow a b
end

type counted = {s : sums | 0 <= Bigint.compare s.n 0Z}

(* A pixel that lies lower than a low one is low, and one that lies higher than a high one high. *)
let (low_below @ total) (s : counted) (k : int) (v : {v : int | is_low s k v}) (t : {t : int | t <= v}) :
    {u : unit | is_low s k t} =
  is_low_def s k t; is_low_def s k v; Order.farther s.n s.sum t v;
  Exact.minus_def (Exact.distance s.n s.sum t); Exact.minus_def (Exact.distance s.n s.sum v);
  Order.grows (Exact.minus (Exact.distance s.n s.sum v)) (Exact.minus (Exact.distance s.n s.sum t)) (Exact.shifted k 5) (spread s)
let (high_above @ total) (s : counted) (k : int) (v : {v : int | is_high s k v}) (t : {t : int | v <= t}) :
    {u : unit | is_high s k t} =
  is_high_def s k t; is_high_def s k v; Order.farther s.n s.sum v t;
  Order.grows (Exact.distance s.n s.sum v) (Exact.distance s.n s.sum t) (Exact.shifted k (-5)) (spread s)

(* The last low and the first high position. They are looked for once, so that a pixel needs two
   comparisons of small numbers. *)
type cuts = { low : int; high : int }

type position = {t : int | -20_000_000_000 <= t && t <= 20_000_000_000}

let[@def] is_cuts (s : sums) (k : int) (c : cuts) =
  -20_000_000_001 <= c.low && c.low <= 20_000_000_000 && -20_000_000_000 <= c.high && c.high <= 20_000_000_001
  && (c.low = -20_000_000_001 || is_low s k c.low) && (c.low = 20_000_000_000 || not (is_low s k (c.low + 1)))
  && (c.high = 20_000_000_001 || is_high s k c.high) && (c.high = -20_000_000_000 || not (is_high s k (c.high - 1)))

let (cut_places @ total) (s : counted) (k : int) (c : {c : cuts | is_cuts s k c}) (t : position) :
    {u : unit | place_of s k t === (if t <= c.low then Low else if c.high <= t then High else Middle)} =
  is_cuts_def s k c; by_sides s k t;
  if t <= c.low then low_below s k c.low t
  else begin
    if is_low s k t then low_below s k t (c.low + 1) else ();
    if c.high <= t then high_above s k c.high t
    else if is_high s k t then high_above s k t (c.high - 1) else ()
  end

let rec (find_low @ total) (s : sums) (k : int)
    (a : {a : int | -20_000_000_001 <= a && a <= 20_000_000_000 && (a = -20_000_000_001 || is_low s k a)})
    (b : {b : int | a < b && b <= 20_000_000_001 && (b = 20_000_000_001 || not (is_low s k b))}) :
    {c : int | -20_000_000_001 <= c && c <= 20_000_000_000 && (c = -20_000_000_001 || is_low s k c)
      && (c = 20_000_000_000 || not (is_low s k (c + 1)))} =
  if b = a + 1 then a
  else begin
    let m = a + Int.Refined.div (b - a) 2 in
    if is_low s k m then find_low s k m b else find_low s k a m
  end
[@@decreases let a : int = a in let b : int = b in b - a]

let rec (find_high @ total) (s : sums) (k : int)
    (a : {a : int | -20_000_000_001 <= a && a <= 20_000_000_000 && (a = -20_000_000_001 || not (is_high s k a))})
    (b : {b : int | a < b && b <= 20_000_000_001 && (b = 20_000_000_001 || is_high s k b)}) :
    {c : int | -20_000_000_000 <= c && c <= 20_000_000_001 && (c = 20_000_000_001 || is_high s k c)
      && (c = -20_000_000_000 || not (is_high s k (c - 1)))} =
  if b = a + 1 then b
  else begin
    let m = a + Int.Refined.div (b - a) 2 in
    if is_high s k m then find_high s k a m else find_high s k m b
  end
[@@decreases let a : int = a in let b : int = b in b - a]

let (cuts_for @ total) (s : sums) (k : int) : {c : cuts | is_cuts s k c} =
  let c = { low = find_low s k (-20_000_000_001) 20_000_000_001; high = find_high s k (-20_000_000_001) 20_000_000_001 } in
  ghost_ (is_cuts_def s k c);
  c
