(* The code that counts what a pixel sees. In each row what is seen is a stretch to both sides, and the difference of two sums says how
   many there are in it. So a pixel costs a step for each row that it sees, and not for each place. *)
open Walk_spec
open Window_spec
open Borrow_iarray

(* {1 How far one sees in each row} *)

type good_lens = {e : lens | 0 < e.w && 0 < e.h && 0 < e.far}

module Nearer = struct
  open Bigint
  let (squares @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x <= y}) : {u : unit | Distance.square x <= Distance.square y} = Distance.square_def x; Distance.square_def y
  let (grows @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x <= y}) (w : {w : t | 0Z < w}) : {u : unit | 0Z <= x * w && x * w <= y * w} =
    let _ : {u : unit | 0Z <= (y - x) * w} = () in ()
  let (scaled @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x <= y}) (w : {w : int | Stdlib.( < ) 0 w}) : {u : unit | 0Z <= x * of_int w && x * of_int w <= y * of_int w} =
    grows x y (of_int w)
  let (edges @ total) (l : int) (j : {j : int | Distance.steps l <= Distance.steps j}) (w : {w : int | Stdlib.( < ) 0 w}) : {u : unit | 0Z <= Distance.edge l w && Distance.edge l w <= Distance.edge j w} =
    Distance.edge_def l w; Distance.edge_def j w; Distance.steps_def l; Distance.steps_def j;
    if Stdlib.( = ) j 0 then () else if Stdlib.( = ) l 0 then scaled 0Z (2Z * Distance.steps j - 1Z) w else scaled (2Z * Distance.steps l - 1Z) (2Z * Distance.steps j - 1Z) w
end

(* What is nearer in both directions is seen too. *)
let (nearer @ total) (e : good_lens) (i : int) (j : {j : int | Distance.seen e i j})
    (k : {k : int | Bigint.( <= ) (Distance.steps k) (Distance.steps i)}) (l : {l : int | Bigint.( <= ) (Distance.steps l) (Distance.steps j)}) :
    {u : unit | Distance.seen e k l} =
  Distance.seen_def e i j; Distance.seen_def e k l;
  match e.shape with
  | Round ->
    Distance.steps_def k; Distance.steps_def l; Nearer.scaled (Distance.steps k) (Distance.steps i) e.h; Nearer.scaled (Distance.steps l) (Distance.steps j) e.w;
    Nearer.squares (Bigint.( * ) (Distance.steps k) (Bigint.of_int e.h)) (Bigint.( * ) (Distance.steps i) (Bigint.of_int e.h));
    Nearer.squares (Bigint.( * ) (Distance.steps l) (Bigint.of_int e.w)) (Bigint.( * ) (Distance.steps j) (Bigint.of_int e.w))
  | Near ->
    Nearer.edges k i e.h; Nearer.edges l j e.w; Nearer.squares (Distance.edge k e.h) (Distance.edge i e.h); Nearer.squares (Distance.edge l e.w) (Distance.edge j e.w)

(* The last column of row [i] that is seen, from [j] on, and -1 when none is. *)
let[@def] rec widest (e : lens) (i : int) (j : int) = if 0 <= j && j < 1000 && Distance.seen e i (j + 1) then widest e i (j + 1) else j
[@@decreases let j : int = j in if 0 <= j && j < 1000 then 1000 - j else 0]
let[@def] extent (e : lens) (i : int) = if Distance.seen e i 0 then widest e i 0 else -1
let[@def] rec tallest (e : lens) (i : int) = if 0 <= i && i < 1000 && Distance.seen e (i + 1) 0 then tallest e (i + 1) else i
[@@decreases let i : int = i in if 0 <= i && i < 1000 then 1000 - i else 0]
let[@def] top (e : lens) = if Distance.seen e 0 0 then tallest e 0 else -1

let rec (widest_is @ total) (e : lens) (i : int) (j : {j : int | 0 <= j && j <= 1000 && Distance.seen e i j}) :
    {u : unit | let l = widest e i j in j <= l && l <= 1000 && Distance.seen e i l && (l = 1000 || not (Distance.seen e i (l + 1)))} =
  widest_def e i j; if j < 1000 && Distance.seen e i (j + 1) then widest_is e i (j + 1) else ()
[@@decreases let j : int = j in 1000 - j]
let rec (tallest_is @ total) (e : lens) (i : {i : int | 0 <= i && i <= 1000 && Distance.seen e i 0}) :
    {u : unit | let l = tallest e i in i <= l && l <= 1000 && Distance.seen e l 0 && (l = 1000 || not (Distance.seen e (l + 1) 0))} =
  tallest_def e i; if i < 1000 && Distance.seen e (i + 1) 0 then tallest_is e (i + 1) else ()
[@@decreases let i : int = i in 1000 - i]

type near = {i : int | -1000 <= i && i <= 1000}
let (extent_is @ total) (e : good_lens) (i : near) (j : near) : {u : unit | let l = extent e i in -1 <= l && l <= 1000 && Distance.seen e i j = (-l <= j && j <= l)} =
  extent_def e i; Distance.steps_def i; Distance.steps_def j; Distance.steps_def 0;
  let there = Distance.seen e i j in
  if Distance.seen e i 0 then begin
    widest_is e i 0; let l = widest e i 0 in Distance.steps_def l; Distance.steps_def (l + 1);
    if -l <= j && j <= l then nearer e i l i j else if there then nearer e i j i (l + 1) else () end
  else if there then nearer e i j i 0 else ()
(* A pixel sees itself. *)
let (itself @ total) (e : good_lens) : {u : unit | Distance.seen e 0 0} =
  Distance.seen_def e 0 0; Distance.steps_def 0; Distance.edge_def 0 e.w; Distance.edge_def 0 e.h; Distance.square_def 0Z;
  Distance.square_def (Bigint.of_int e.far); Distance.square_def (Bigint.( * ) 2Z (Bigint.of_int e.far));
  Nearer.grows 0Z (Bigint.of_int e.far) (Bigint.of_int e.far)
let (top_is @ total) (e : good_lens) (i : near) (j : near) : {u : unit | let l = top e in 0 <= l && l <= 1000 && (not (Distance.seen e i j) || (-l <= i && i <= l))} =
  top_def e; Distance.steps_def i; Distance.steps_def j; Distance.steps_def 0; itself e;
  let there = Distance.seen e i j in
  if Distance.seen e 0 0 then begin
    tallest_is e 0; let l = tallest e 0 in Distance.steps_def (l + 1);
    if there && not (-l <= i && i <= l) then nearer e i j (l + 1) 0 else () end
  else if there then nearer e i j 0 0 else ()

(* A row has something exactly up to [top]. *)
let (reaches_top @ total) (e : good_lens) (i : near) : {u : unit | (0 <= extent e i) = (-(top e) <= i && i <= top e)} =
  extent_is e i 0; top_is e i 0; top_def e; let t = top e in
  if -t <= i && i <= t then begin tallest_is e 0; Distance.steps_def i; Distance.steps_def t; Distance.steps_def 0; nearer e t 0 i 0 end else ()

(* How far one sees in the row [i] and the rows after it, up to the last one. *)
let[@def] rec extents (e : lens) (i : int) (last : int) : int list = if -1000 <= i && i <= last && last <= 1000 then extent e i :: extents e (i + 1) last else []
[@@decreases let i : int = i in let last : int = last in if -1000 <= i && i <= last && last <= 1000 then last - i + 1 else 0]
(* First how many rows one sees to each side. *)
let[@def] view (e : lens) = let l = top e in l :: extents e (-l) l

(* {1 Sums from a place to the end of the map} *)

(* The two numbers that are counted, 1 and 2, in one sum. *)
let[@def] weight (v : int) = if v = 1 then 1_073_741_824 else if v = 2 then 1 else 0
let[@def] rec rest (t : int iarray) (i : int) : int = if 0 <= i && i < Iarray.length t then weight (at t i) + rest t (i + 1) else 0
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length t then Iarray.length t - i else 0]
let[@def] is_rest (t : int iarray) (i : int) (v : int) = v = rest t i
let[@def] summed (t : int iarray) (s : int iarray) = Iarray.length s = Iarray.length t + 1 && Fill.every (is_rest t) s 0 (Iarray.length t + 1)

type map = {t : int iarray | Iarray.length t <= 1_000_000_000}

let rec (rest_small @ total) (t : map) (i : {i : int | 0 <= i && i <= Iarray.length t}) : {u : unit | 0 <= rest t i && rest t i <= 1_073_741_824 * (Iarray.length t - i)} =
  rest_def t i; weight_def (at t i); if i < Iarray.length t then rest_small t (i + 1) else ()
[@@decreases let i : int = i in Iarray.length t - i]

module Grid = struct
  open Bigint
  let[@def] fits (g : field) = of_int g.rows * of_int g.cols = of_int (Iarray.length g.t)
  let (inside @ total) (r : {r : t | 0Z <= r}) (h : {h : t | r < h}) (d : {d : t | 0Z < d}) : {u : unit | 0Z <= r * d && r * d + d <= h * d} =
    let _ : {u : unit | 0Z <= (h - 1Z - r) * d} = () in ()
  let (small @ total) (r : {r : t | -1_000_001_000Z <= r && r <= 1_000_001_000Z}) (d : {d : t | 0Z < d && d <= 1_000_000_000Z}) : {u : unit | -1_100_000_000_000_000_000Z <= r * d && r * d <= 1_100_000_000_000_000_000Z} =
    let p = ghost_ (1_000_001_000Z - r) in let q = ghost_ (r + 1_000_001_000Z) in let _ : {u : unit | 0Z <= p * d && 0Z <= q * d} = () in
    let _ : {u : unit | p * d = 1_000_001_000Z * d - r * d && q * d = r * d + 1_000_001_000Z * d} = () in ()
  let (row_low @ total) (r : t) (d : {d : t | 0Z < d}) (c : {c : t | 0Z <= c && c < d}) (h : {h : t | d * r + c < h * d}) : {u : unit | r < h} =
    if h <= r then begin let _ : {u : unit | 0Z <= (r - h) * d} = () in () end else ()
  let (next @ total) (r : t) (d : t) (c : t) : {u : unit | (r + 1Z) * d + c = r * d + c + d} = ()
end
type size = {n : int | 0 < n && n <= 1_000_000_000}
type grid = {g : field | 0 < g.cols && g.cols <= 1_000_000_000 && 0 < g.rows && g.rows <= 1_000_000_000 && Grid.fits g && Iarray.length g.t <= 1_000_000_000}

(* Places as numbers: one more column is one more, and one more row is [d] more. *)
let (spot_steps @ total) (d : size) (r : {r : int | -1_000_001_000 <= r && r <= 1_000_001_000}) (c : {c : int | -1_000_001_000 <= c && c <= 1_000_001_000}) :
    {u : unit | spot d r c = spot d r 0 + c && Bigint.of_int (spot d r c) = Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) (Bigint.of_int d)) (Bigint.of_int c)
      && -1_200_000_000_000_000_000 <= spot d r c && spot d r c <= 1_200_000_000_000_000_000} =
  Grid.small (Bigint.of_int r) (Bigint.of_int d); spot_def d r c; spot_def d r 0;
  let p = Bigint.( * ) (Bigint.of_int r) (Bigint.of_int d) in whole_def (Bigint.( + ) p (Bigint.of_int c)); whole_def (Bigint.( + ) p 0Z)
let (spot_below @ total) (d : size) (r : {r : int | -1_000_001_000 <= r && r <= 1_000_000_999}) : {u : unit | spot d (r + 1) 0 = spot d r 0 + d} =
  spot_steps d r 0; spot_steps d (r + 1) 0; Grid.next (Bigint.of_int r) (Bigint.of_int d) 0Z
let (spot_in @ total) (g : grid) (r : {r : int | 0 <= r && r < g.rows}) (c : {c : int | 0 <= c && c <= g.cols}) :
    {u : unit | 0 <= spot g.cols r c && spot g.cols r c <= Iarray.length g.t && (c = g.cols || spot g.cols r c < Iarray.length g.t) && spot g.cols r c = spot g.cols r 0 + c} =
  spot_steps g.cols r c; Grid.fits_def g; Grid.inside (Bigint.of_int r) (Bigint.of_int g.rows) (Bigint.of_int g.cols)

let (item @ total) (g : grid) (s : {s : int iarray | summed g.t s}) (i : {i : int | 0 <= i && i <= Iarray.length g.t}) : {v : int | v = rest g.t i} =
  ghost_ (summed_def g.t s; Fill.every_at (is_rest g.t) s i 0 (Iarray.length g.t + 1); is_rest_def g.t i (Iarray.Refined.get s i));
  Iarray.Refined.get s i

(* {1 One row}  The [m] places from column [a] on, which may lie beyond the sides. *)

let[@def] rec run (g : field) (r : int) (a : int) (m : int) : int = if 0 < m then run g r a (m - 1) + weight (state g r (a + m - 1)) else 0
[@@decreases let m : int = m in if 0 < m then m else 0]
(* The last of [m] places is in column [x]. Or there are as many as before. *)
let (run_last @ total) (g : field) (r : int) (a : int) (m : int) (k : {k : int | k = m || (k = m - 1 && 0 < m)}) (x : {x : int | k = m || x = a + m - 1}) :
    {u : unit | run g r a m = run g r a k + (if k = m then 0 else weight (state g r x))} = run_def g r a m
let[@def] clip (d : int) (x : int) = if x < 0 then 0 else if d < x then d else x

(* [m] times the weight of [v]. *)
let[@def] times (v : int) (m : int) = if v = 1 then 1_073_741_824 * m else if v = 2 then m else 0

type column = {c : int | -1000 <= c && c <= 1_000_001_000}
type few = {m : int | 0 <= m && m <= 2001}

let rec (run_inside @ total) (g : grid) (r : {r : int | 0 <= r && r < g.rows}) (a : column) (m : few) :
    {u : unit | let lo = clip g.cols a in let hi = clip g.cols (a + m) in
      run g r a m = rest g.t (spot g.cols r lo) - rest g.t (spot g.cols r hi) + times g.out (m - (hi - lo)) && lo <= hi && hi - lo <= m} =
  run_def g r a m; clip_def g.cols a; clip_def g.cols (a + m); weight_def g.out;
  times_def g.out (m - (clip g.cols (a + m) - clip g.cols a));
  if m = 0 then () else begin
    let x = a + m - 1 in
    times_def g.out (m - 1 - (clip g.cols x - clip g.cols a));
    run_inside g r a (m - 1); clip_def g.cols x; state_def g r x;
    if 0 <= x && x < g.cols then begin spot_in g r x; spot_in g r (x + 1); rest_def g.t (spot g.cols r x) end else () end
[@@decreases let m : int = m in m]
let rec (run_outside @ total) (g : grid) (r : {r : int | r < 0 || g.rows <= r}) (a : int) (m : few) : {u : unit | run g r a m = times g.out m} =
  run_def g r a m; weight_def g.out; times_def g.out m; times_def g.out (m - 1); if m = 0 then () else begin run_outside g r a (m - 1); state_def g r (a + m - 1) end
[@@decreases let m : int = m in m]

let[@inline] (many @ total) (v : int) (m : int) : {n : int | n = times v m} = ghost_ (times_def v m); if v = 1 then 1_073_741_824 * m else if v = 2 then m else 0

(* From [l] places to the west of column [c] to [l] places to the east of it. The row begins at place [first]. *)
let[@inline] (stretch @ total) (g : grid) (s : {s : int iarray | summed g.t s}) (r : int) (first : {f : int | f = spot g.cols r 0}) (c : {c : int | 0 <= c && c < g.cols}) (l : {l : int | 0 <= l && l <= 1000}) :
    {v : int | v = run g r (c - l) (2 * l + 1)} =
  let m = 2 * l + 1 in
  if 0 <= r && r < g.rows then begin
    let lo = if c - l < 0 then 0 else c - l in let hi = if g.cols < c + l + 1 then g.cols else c + l + 1 in
    ghost_ (run_inside g r (c - l) m; clip_def g.cols (c - l); clip_def g.cols (c - l + m); spot_in g r lo; spot_in g r hi);
    let inside = item g s (first + lo) - item g s (first + hi) in
    ghost_ (times_def g.out 0);
    if hi - lo = m then inside else inside + many g.out (m - (hi - lo)) end
  else begin ghost_ (run_outside g r (c - l) m); many g.out m end

(* {1 All rows} *)

(* How many of the first [n] columns from -1,000 on are seen in a row where one sees [l] far. *)
let[@def] seen_of (l : int) (n : int) = if l < 0 then 0 else clip (2 * l + 1) (n - 1000 + l)

let (one_is @ total) (g : field) (e : good_lens) (r : int) (c : int) (i : near) (j : near) :
    {u : unit | let l = extent e i in let there = -l <= j && j <= l in let w = weight (state g (r + i) (c + j)) in
      let a = one g e r c (Is 1) i j in let b = one g e r c (Is 2) i j in
      one g e r c All i j = (if there then 1 else 0) && 0 <= a && a <= 1 && 0 <= b && b <= 1 && a + b <= (if there then 1 else 0) && 1_073_741_824 * a + b = (if there then w else 0)} =
  extent_is e i j; one_def g e r c All i j; one_def g e r c (Is 1) i j; one_def g e r c (Is 2) i j;
  let v = state g (r + i) (c + j) in mark_def All v; mark_def (Is 1) v; mark_def (Is 2) v; weight_def v

let (seen_of_is @ total) (l : {l : int | -1 <= l && l <= 1000}) (n : {n : int | 0 < n && n <= 2001}) :
    {u : unit | let j = n - 1001 in let m = seen_of l n in let k = seen_of l (n - 1) in
      0 <= k && m = (if -l <= j && j <= l then k + 1 else k) && m <= n && (l < 0 || m <= 2 * l + 1) && (not (-l <= j && j <= l) || m = j + l + 1) && (0 <= l || m = 0)} =
  seen_of_def l n; seen_of_def l (n - 1); clip_def (2 * l + 1) (n - 1000 + l); clip_def (2 * l + 1) (n - 1001 + l)

(* One more place: [a] and [b] are the two numbers, [r] their sum with weights, and [k] the places so far. *)
let (more @ total) (a : int) (b : int) (r : int) (k : {k : int | 0 <= k && k <= 5_000_000 && 0 <= a && a <= k && 0 <= b && b <= k && a + b <= k && 1_073_741_824 * a + b = r}) (x : int) (y : int) (w : int)
    (t : {t : int | 0 <= t && t <= 5_000_000 && 0 <= x && x <= t && 0 <= y && y <= t && x + y <= t && 1_073_741_824 * x + y = w}) :
    {u : unit | 0 <= a + x && a + x <= k + t && 0 <= b + y && b + y <= k + t && a + x + (b + y) <= k + t && 1_073_741_824 * (a + x) + (b + y) = r + w} = ()

let rec (across_is @ total) (g : field) (e : good_lens) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (i : near) (n : few) :
    {u : unit | let l = extent e i in let m = seen_of l n in let a = across g e r c (Is 1) i n in let b = across g e r c (Is 2) i n in
      0 <= m && m <= n && across g e r c All i n = m && 0 <= a && a <= m && 0 <= b && b <= m && a + b <= m && 1_073_741_824 * a + b = run g (r + i) (c - l) m} =
  let l = extent e i in let m = seen_of l n in
  across_def g e r c All i n; across_def g e r c (Is 1) i n; across_def g e r c (Is 2) i n; extent_is e i 0;
  if n = 0 then begin run_def g (r + i) (c - l) m; seen_of_def l 0; clip_def (2 * l + 1) (l - 1000) end else begin
    let j = n - 1001 in let k = seen_of l (n - 1) in let there = -l <= j && j <= l in let t = if there then 1 else 0 in
    across_is g e r c i (n - 1); one_is g e r c i j; seen_of_is l n;
    let a = across g e r c (Is 1) i (n - 1) in let b = across g e r c (Is 2) i (n - 1) in let x = one g e r c (Is 1) i j in let y = one g e r c (Is 2) i j in
    let w = if there then weight (state g (r + i) (c + j)) else 0 in let s = run g (r + i) (c - l) k in
    let _ : {u : unit | run g (r + i) (c - l) m = s + w} = run_last g (r + i) (c - l) m k (c + j) in
    more a b s k x y w t end
[@@decreases let n : int = n in n]

(* {2 The rows one after another}  [a] and [b] are the numbers of 1 and 2, and [m] that of all places. *)

let[@def] both (g : field) (e : lens) (r : int) (c : int) (n : int) = 1_073_741_824 * down g e r c (Is 1) n + down g e r c (Is 2) n

let (row_is @ total) (g : field) (e : good_lens) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (i : near) :
    {u : unit | let l = extent e i in let m = 2 * l + 1 in let k = if l < 0 then 0 else m in let a = across g e r c (Is 1) i 2001 in let b = across g e r c (Is 2) i 2001 in
      across g e r c All i 2001 = k && 0 <= a && a <= k && 0 <= b && b <= k && a + b <= k && 1_073_741_824 * a + b = (if l < 0 then 0 else run g (r + i) (c - l) m)} =
  let l = extent e i in across_is g e r c i 2001; extent_is e i 0; seen_of_def l 2001; clip_def (2 * l + 1) (1001 + l); run_def g (r + i) (c - l) 0

let rec (down_small @ total) (g : field) (e : good_lens) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (n : few) :
    {u : unit | let m = down g e r c All n in let a = down g e r c (Is 1) n in let b = down g e r c (Is 2) n in
      0 <= m && m <= 2001 * n && 0 <= a && a <= m && 0 <= b && b <= m && a + b <= m && both g e r c n = 1_073_741_824 * a + b} =
  down_def g e r c All n; down_def g e r c (Is 1) n; down_def g e r c (Is 2) n; both_def g e r c n;
  if n = 0 then () else begin
    let i = n - 1001 in down_small g e r c (n - 1); row_is g e r c i; extent_is e i 0; both_def g e r c (n - 1);
    let a = across g e r c (Is 1) i 2001 in let b = across g e r c (Is 2) i 2001 in
    more (down g e r c (Is 1) (n - 1)) (down g e r c (Is 2) (n - 1)) (both g e r c (n - 1)) (down g e r c All (n - 1)) a b (1_073_741_824 * a + b) (across g e r c All i 2001) end
[@@decreases let n : int = n in n]

(* Rows further away than [top] have nothing. *)
let (step @ total) (g : field) (e : good_lens) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (i : near) :
    {u : unit | let l = extent e i in let k = if l < 0 then 0 else 2 * l + 1 in both g e r c (i + 1001) = both g e r c (i + 1000) + (if l < 0 then 0 else run g (r + i) (c - l) k)
      && down g e r c All (i + 1001) = down g e r c All (i + 1000) + k && -1 <= l && l <= 1000 && (0 <= l) = (-(top e) <= i && i <= top e) && -1 <= top e && top e <= 1000} =
  down_small g e r c (i + 1000); down_small g e r c (i + 1001); down_def g e r c All (i + 1001); down_def g e r c (Is 1) (i + 1001); down_def g e r c (Is 2) (i + 1001);
  row_is g e r c i; extent_is e i 0; top_is e i 0; top_is e 0 0; top_def e; reaches_top e i
let rec (none_before @ total) (g : field) (e : good_lens) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (n : {n : int | 0 <= n && n <= 1000 - top e && n <= 2001}) :
    {u : unit | both g e r c n = 0 && down g e r c All n = 0} =
  both_def g e r c n; down_def g e r c All n; down_def g e r c (Is 1) n; down_def g e r c (Is 2) n; top_is e 0 0;
  if n = 0 then () else begin step g e r c (n - 1001); none_before g e r c (n - 1) end
[@@decreases let n : int = n in n]
let rec (none_after @ total) (g : field) (e : good_lens) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (n : {n : int | 0 <= n && 1001 + top e <= n && n <= 2001}) :
    {u : unit | both g e r c n = both g e r c (1001 + top e) && down g e r c All n = down g e r c All (1001 + top e)} =
  top_is e 0 0; if n = 1001 + top e then () else begin step g e r c (n - 1001); none_after g e r c (n - 1) end
[@@decreases let n : int = n in n]

(* {1 The code for one pixel} *)

(* Rows as far to the north as to the south see as far. *)
let (mirror @ total) (e : good_lens) (i : near) : {u : unit | extent e (-i) = extent e i} =
  let l = extent e i in let k = extent e (-i) in Distance.steps_def i; Distance.steps_def (-i); extent_is e i 0; extent_is e (-i) 0;
  (if 0 <= l then begin extent_is e i l; nearer e i l (-i) l; extent_is e (-i) l end else ());
  (if 0 <= k then begin extent_is e (-i) k; nearer e (-i) k i k; extent_is e i k end else ())

(* The last column that is seen in row [i], looked for from a column [j] on that is seen. *)
let rec (last_from @ total) (e : good_lens) (i : near) (j : {j : int | 0 <= j && j <= 1000 && Distance.seen e i j}) : {l : int | l = extent e i && j <= l && l <= 1000 && Distance.seen e i l} =
  ghost_ (extent_is e i j); if j < 1000 && Distance.seen e i (j + 1) then last_from e i (j + 1) else begin ghost_ (if j < 1000 then extent_is e i (j + 1) else ()); j end
[@@decreases let j : int = j in 1000 - j]

(* From the row that is furthest to the north on, each row sees at least as far as the one before, up to the row of the pixel. So all rows
   together take a few thousand steps. The rows to the south are those to the north in the other order: [back] has those after row [-i]. *)
let rec (north @ total) (e : good_lens) (i : {i : int | -1000 <= i && -(top e) <= i && i <= 0 && top e <= 1000}) (j : {j : int | 0 <= j && j <= 1000 && Distance.seen e i j}) (back : {l : int list | l === extents e (1 - i) (top e)}) :
    {l : int list | l === extents e i (top e)} =
  let l = last_from e i j in
  ghost_ (top_is e 0 0; mirror e i; extents_def e i (top e); extents_def e (-i) (top e));
  if i = 0 then l :: back
  else begin
    ghost_ (Distance.steps_def i; Distance.steps_def (i + 1); Distance.steps_def l; nearer e i l (i + 1) l);
    let rest = north e (i + 1) l (l :: back) in l :: rest end
[@@decreases let i : int = i in if i < 0 then - i else 0]
let (view_of @ total) (e : good_lens) : {l : int list | l === view e} =
  ghost_ (view_def e; top_is e 0 0); let t = top e in
  ghost_ (extents_def e (t + 1) t; itself e; reaches_top e (-t); extent_is e (-t) 0; Distance.steps_def 0);
  t :: north e (-t) 0 []

let rec (look @ total) (g : grid) (s : {s : int iarray | summed g.t s}) (e : good_lens @ ghost) (r : {r : int | 0 <= r && r < g.rows}) (c : {c : int | 0 <= c && c < g.cols})
    (i : {i : int | -1000 <= i && i <= top e + 1 && top e <= 1000}) (first : {f : int | f = spot g.cols (r + i) 0}) (l : {l : int list | l === extents e i (top e)})
    (sum : {v : int | v = both g e r c (i + 1000)}) : {v : int | v = both g e r c 2001} =
  ghost_ (extents_def e i (top e));
  match l with
  | [] -> ghost_ (none_after g e r c 2001); sum
  | far :: more ->
    ghost_ (step g e r c i; spot_below g.cols (r + i));
    look g s e r c (i + 1) (first + g.cols) more (sum + (if far < 0 then 0 else stretch g s (r + i) first c far))

let rec (places @ total) (l : int list) (g : field @ ghost) (e : good_lens @ ghost) (r : {r : int | 0 <= r && r <= 1_000_000_000} @ ghost) (c : {c : int | 0 <= c && c <= 1_000_000_000} @ ghost)
    (i : {i : int | -1000 <= i && i <= top e + 1 && top e <= 1000 && l === extents e i (top e)} @ ghost) (sum : {v : int | v = down g e r c All (i + 1000)}) : {v : int | v = down g e r c All 2001} =
  ghost_ (extents_def e i (top e));
  match l with
  | [] -> ghost_ (none_after g e r c 2001); sum
  | far :: more -> ghost_ (step g e r c i); places more g e r c (ghost_ (i + 1)) (sum + (if far < 0 then 0 else 2 * far + 1))

(* What the pixel in row [r] and column [c] sees. *)
let[@def] seen_ones (v : int) = Int.Refined.div v 1_073_741_824
let[@def] seen_twos (v : int) = Int.Refined.rem v 1_073_741_824
let (counts @ total) (g : grid) (s : {s : int iarray | summed g.t s}) (e : good_lens @ ghost) (l : {l : int list | l === view e})
    (r : {r : int | 0 <= r && r < g.rows}) (c : {c : int | 0 <= c && c < g.cols}) :
    {v : int | seen_ones v = count g e r c (Is 1) && seen_twos v = count g e r c (Is 2)} =
  ghost_ (view_def e; top_is e 0 0; none_before g e r c (1000 - top e); down_small g e r c 2001; count_def g e r c (Is 1); count_def g e r c (Is 2));
  let v = (match l with [] -> 0 | rows :: l -> look g s e r c (-rows) (spot g.cols (r - rows) 0) l 0) in
  ghost_ (seen_ones_def v; seen_twos_def v); v
let (all_places @ total) (g : field @ ghost) (e : good_lens @ ghost) (l : {l : int list | l === view e}) (r : {r : int | 0 <= r && r <= 1_000_000_000} @ ghost) (c : {c : int | 0 <= c && c <= 1_000_000_000} @ ghost) :
    {v : int | v = count g e r c All} =
  ghost_ (view_def e; top_is e 0 0; none_before g e r c (1000 - top e); count_def g e r c All);
  match l with [] -> 0 | _ :: l -> places l g e r c (ghost_ (-(top e))) 0

(* {1 Making the sums} *)

let (sums @ total) (t : map) (room : {a : int iarray | Iarray.length a = Iarray.length t + 1}) : {s : int iarray | summed t s} =
  let n = Iarray.length t + 1 in
  let rec (go @ total) (i : {i : int | 0 <= i && i < n}) (after : {v : int | v = rest t i})
      (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n && Fill.every (is_rest t) (Owned_array.contents a) (i + 1) n} @ unique) :
      {b : int Owned_array.t | Iarray.length (Owned_array.contents b) = n && Fill.every (is_rest t) (Owned_array.contents b) 0 n} @ unique =
    ghost_ (is_rest_def t i after);
    let a = Fill.put (is_rest t) n i a after in
    if i = 0 then a else begin
      let v = at t (i - 1) in
      ghost_ (rest_def t (i - 1); weight_def v);
      go (i - 1) ((if v = 1 then 1_073_741_824 else if v = 2 then 1 else 0) + after) a end
    [@@decreases let i : int = i in i] in
  ghost_ (rest_def t (n - 1); Fill.every_def (is_rest t) room n n);
  let s = Owned_array.into_iarray (go (n - 1) 0 (Owned_array.of_iarray room)) in
  ghost_ (summed_def t s); s
