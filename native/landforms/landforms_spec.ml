(* Landforms from elevation. Definition, in the words of [rule.md].

   Heights are whole centimetres, topographic positions whole micrometres, and the ground
   widths of a pixel whole millimetres. All products are those of numbers without a bound. *)

(* {1 Maps} *)

let[@def transparent] none (_ : unit) = -1_000_000_000_000

type cell = {x : int | x = -1_000_000_000_000 || (-20_000_000_000 <= x && x <= 20_000_000_000)}

type line = {l : cell iarray | Iarray.length l <= 40_000}

type grid = {g : line iarray | Iarray.length g <= 40_000}

(* The number of pixels in row [r]. *)
let[@def] width (g : grid) (r : int) =
  if 0 <= r && r < Iarray.length g then
    let j : {i : int | 0 <= i && i < Iarray.length g} = r in
    let l : line = Iarray.Refined.get g j in
    Iarray.length l
  else 0

let[@def] cell_of (l : line) (i : int) =
  if 0 <= i && i < Iarray.length l then
    let j : {i : int | 0 <= i && i < Iarray.length l} = i in
    let v : int = Iarray.Refined.get l j in
    v
  else -1_000_000_000_000

(* The number at row [r] and column [i], and [none] where the map has no such place. *)
let[@def] at (g : grid) (r : int) (i : int) =
  if 0 <= r && r < Iarray.length g then
    let j : {i : int | 0 <= i && i < Iarray.length g} = r in
    let l : line = Iarray.Refined.get g j in
    cell_of l i
  else -1_000_000_000_000

(* From 1 km below the sea to 10 km above it. Any other number is a missing height. *)
let[@def transparent] is_height (x : int) = -100_000 <= x && x <= 1_000_000

(* {1 Arithmetic without a bound} *)

module Exact = struct
  open Bigint

  let[@def] square (x : Bigint.t) = x * x

  (* The place [dy] rows down and [dx] columns on is at most [radius] pixels away. *)
  let[@def] within (radius : int) (dy : int) (dx : int) =
    of_int dx * of_int dx + of_int dy * of_int dy <= of_int radius * of_int radius

  (* [t] is the height [h] less the mean [sum / cells], from centimetres to the nearest
     micrometre, a half going up. *)
  let[@def] is_above_mean (h : int) (cells : int) (sum : int) (t : int) =
    2Z * of_int t * of_int cells <= 20_000Z * (of_int cells * of_int h - of_int sum) + of_int cells
    && 20_000Z * (of_int cells * of_int h - of_int sum) < 2Z * of_int t * of_int cells + of_int cells

  (* [n] squared times the variance of [n] values. *)
  let[@def] spread (n : Bigint.t) (sum : Bigint.t) (squares : Bigint.t) = n * squares - sum * sum

  (* [low <= x < high], for the powers below. *)
  let[@def] between (low : Bigint.t) (x : Bigint.t) (high : Bigint.t) = low <= x && x < high

  (* One and the standard deviation in metres of [n] heights in centimetres is at most [g]
     millionths. *)
  let[@def] deviates_at_most (n : Bigint.t) (spread : Bigint.t) (g : int) =
    1_000_000Z <= of_int g
    && 1_000_000_000_000Z * spread <= square (100Z * n * (of_int g - 1_000_000Z))

  (* [a < c * sqrt v], for [c] and [v] from 0. *)
  let[@def] below_root (a : Bigint.t) (c : Bigint.t) (v : Bigint.t) = a < 0Z || a * a < c * c * v

  (* A thousand times the distance of [t] from the mean, times [n]. *)
  let[@def] distance (n : Bigint.t) (sum : Bigint.t) (t : int) = 1000Z * (n * of_int t - sum)

  let[@def] minus (a : Bigint.t) = 0Z - a

  let[@def] shifted (k : int) (by : int) = of_int k + of_int by

  (* The slope whose squared tangent is [n / d] is surely less, or surely more, than the angle
     whose squared tangent lies between [p] and [p + 1], in units of 10^-12. *)
  let[@def] less (p : Bigint.t) (n : Bigint.t) (d : Bigint.t) = 1_000_000_000_000Z * n <= p * d
  let[@def] more (p : Bigint.t) (n : Bigint.t) (d : Bigint.t) = (p + 1Z) * d <= 1_000_000_000_000Z * n

  (* The squared tangent of the slope as [rise / ground], from the differences in centimetres of the
     neighbours to the east and west, [dx], and to the south and north, [dy]. They are two pixels
     apart, and a pixel is [east] by [south] millimetres. *)
  let[@def] ground (east : int) (south : int) = square (of_int east * of_int south)
  let[@def] rise (dx : int) (dy : int) (east : int) (south : int) =
    25Z * (square (of_int dx * of_int south) + square (of_int dy * of_int east))
end

(* {1 Rings} *)

(* The places farther than [inner] and at most [outer] pixels away, centre to centre. *)
type ring = { inner : {n : int | 0 <= n && n <= 100}; outer : {n : int | 0 <= n && n <= 100} }

let[@def] on_ring (k : ring) (dy : int) (dx : int) = Exact.within k.outer dy dx && not (Exact.within k.inner dy dx)

(* What is added up over the places that have a height: 1 for each, or the height. *)
type count = Cells | Heights

let[@def] term (q : count) (g : grid) (r : int) (i : int) =
  let h : int = at g r i in
  if is_height h then (match q with Cells -> 1 | Heights -> h) else 0

(* Over the columns from [-outer] to [n], in the row [dy] below row [r]. *)
let[@def] rec ring_row (q : count) (g : grid) (k : ring) (r : int) (i : int) (dy : int) (n : int) =
  if -k.outer <= n then
    ring_row q g k r i dy (n - 1) + (if on_ring k dy n then term q g (r + dy) (i + n) else 0)
  else 0
[@@decreases let n : int = n in if -k.outer <= n then Bigint.add (Bigint.add (Bigint.of_int n) (Bigint.of_int k.outer)) 1Z else 0Z]

(* Over the rows from [-outer] to [m]. *)
let[@def] rec ring_rows (q : count) (g : grid) (k : ring) (r : int) (i : int) (m : int) =
  if -k.outer <= m then ring_rows q g k r i (m - 1) + ring_row q g k r i m k.outer else 0
[@@decreases let m : int = m in if -k.outer <= m then Bigint.add (Bigint.add (Bigint.of_int m) (Bigint.of_int k.outer)) 1Z else 0Z]

let[@def] ring_sum (q : count) (g : grid) (k : ring) (r : int) (i : int) = ring_rows q g k r i k.outer

(* The topographic position of a pixel. None without a height, or without any on the ring. *)
let[@def] is_position (g : grid) (k : ring) (r : int) (i : int) (t : int) =
  if is_height (at g r i) && 0 < ring_sum Cells g k r i then
    -20_000_000_000 <= t && t <= 20_000_000_000
    && Exact.is_above_mean (at g r i) (ring_sum Cells g k r i) (ring_sum Heights g k r i) t
  else t = none ()

(* {1 Mean and deviation} *)

let[@def] power (e : int) (v : int) =
  if e = 0 then 1Z else if e = 1 then Bigint.of_int v else Exact.square (Bigint.of_int v)

(* The number of values of a map, their sum and the sum of their squares, for [e] = 0, 1, 2. *)
let[@def] rec row_powers (e : int) (g : grid) (r : int) (n : int) =
  if 0 < n then
    Bigint.add (row_powers e g r (n - 1)) (if at g r (n - 1) = none () then 0Z else power e (at g r (n - 1)))
  else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec powers (e : int) (g : grid) (m : int) =
  if 0 < m then Bigint.add (powers e g (m - 1)) (row_powers e g (m - 1) (width g (m - 1))) else 0Z
[@@decreases let m : int = m in if 0 < m then m else 0]

type sums = { n : Bigint.t; sum : Bigint.t; squares : Bigint.t }

let[@def] sums_of (g : grid) (s : sums) =
  Bigint.equal s.n (powers 0 g (Iarray.length g)) && Bigint.equal s.sum (powers 1 g (Iarray.length g))
  && Bigint.equal s.squares (powers 2 g (Iarray.length g))

let[@def] spread (s : sums) = Exact.spread s.n s.sum s.squares

(* {1 The limit} *)

let[@def] rec raised (b : Bigint.t) (n : int) = if 0 < n then Bigint.mul (raised b (n - 1)) b else 1Z
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [g] is a million times the [e / 1000]th power of ten, rounded down. *)
let[@def] is_tenth_power (e : int) (g : int) =
  0 <= g && Exact.between (raised (Bigint.of_int g) 1000) (raised 10Z (6000 + e)) (raised (Bigint.add (Bigint.of_int g) 1Z) 1000)

let[@def] deviates_at_most (s : sums) (g : int) = Exact.deviates_at_most s.n (spread s) g

(* The limit [k] in thousandths of a deviation, with the powers of ten that show it. [step] is
   the one of [3000 - k], and [before] that of the step before. *)
type limit = { k : {k : int | 300 <= k && k <= 3000}; step : int; before : int }

let[@def] is_limit (heights : sums) (l : limit) =
  is_tenth_power (3000 - l.k) l.step
  && (l.k = 300 || deviates_at_most heights l.step)
  && (l.k = 3000 || (is_tenth_power (2999 - l.k) l.before && not (deviates_at_most heights l.before)))

(* {1 Places on the scale} *)

type place = Low | Middle | High

(* Where the position [t] lies among those with the sums [s]. A thousand times its distance from
   the mean, in deviations, is [1000 (n t - sum) / sqrt spread]. It is compared with [-(k + 5)]
   and [k - 5]: the index has a half added. *)
let[@def] place_of (s : sums) (k : int) (t : int) =
  let v : Bigint.t = spread s in
  let a : Bigint.t = Exact.distance s.n s.sum t in
  if Bigint.compare v 0Z <= 0 then Middle
  else if not (Exact.below_root (Exact.minus a) (Exact.shifted k 5) v) then Low
  else if not (Exact.below_root a (Exact.shifted k (-5)) v) then High
  else Middle

(* {1 Slope} *)

(* 10^12 times the squared tangents of 5, 6 and 20 degrees, rounded down. *)
type angle = Five | Six | Twenty

let[@def] squared_tangent (a : angle) =
  match a with Five -> 7_654_266_245Z | Six -> 11_046_900_270Z | Twenty -> 132_474_331_431Z

(* 0: below 5 degrees. 1: from 5 to 6. 2: from 6 to 20. 3: from 20. 4: too near to one of these
   angles to tell. *)
let[@def] level (n : Bigint.t) (d : Bigint.t) =
  if Exact.less (squared_tangent Five) n d then 0
  else if Exact.more (squared_tangent Five) n d && Exact.less (squared_tangent Six) n d then 1
  else if Exact.more (squared_tangent Six) n d && Exact.less (squared_tangent Twenty) n d then 2
  else if Exact.more (squared_tangent Twenty) n d then 3
  else 4

let[@def] length_at (a : int iarray) (r : int) =
  if 0 <= r && r < Iarray.length a then
    let j : {i : int | 0 <= i && i < Iarray.length a} = r in
    let v : int = Iarray.Refined.get a j in
    v
  else 0

let[@def] slope_level (heights : grid) (east : int iarray) (south : int iarray) (r : int) (i : int) =
  if is_height (at heights r (i + 1)) && is_height (at heights r (i - 1))
     && is_height (at heights (r + 1) i) && is_height (at heights (r - 1) i)
  then
    level
      (Exact.rise (at heights r (i + 1) - at heights r (i - 1)) (at heights (r + 1) i - at heights (r - 1) i)
         (length_at east r) (length_at south r))
      (Exact.ground (length_at east r) (length_at south r))
  else none ()

(* {1 Classes} *)

(* The landform, 1 to 11. 13: the slope decides and cannot be told. 14: it decides and is missing. *)
let[@def] by_slope (slope : int) (gentle : int) (middle : int) (steep : int) (cut : int) (cut' : int) =
  if slope < 0 then 14 else if 4 <= slope then 13
  else if slope < cut then gentle else if slope < cut' then middle else steep

let[@def] landform (small : place) (large : place) (slope : int) =
  match small, large with
  | Low, Low -> 1
  | Low, Middle -> 2
  | Low, High -> 3
  | Middle, Low -> 4
  | Middle, Middle -> by_slope slope 5 6 8 1 3
  | Middle, High -> by_slope slope 7 8 8 2 3
  | High, Low -> 9
  | High, Middle -> 10
  | High, High -> 11

(* {1 What each map holds} *)

let[@def transparent] inside (z : int) = z = 1

type clipping = { heights : grid; zone : grid }
(* The rings see [from]. Only the pixels inside the zone [area] have a position. *)
type measuring = { from : grid; area : grid; ring : ring }
type sloping = { relief : grid; east : int iarray; south : int iarray }
type classing = { within : grid; small : grid; large : grid; slopes : grid; limit : int; s : sums; l : sums }

type wish =
  | Clipped of clipping
  | Position of measuring
  | Slope of sloping
  | Landform of classing

let[@def] class_at (zone : grid) (small : grid) (large : grid) (slopes : grid) (k : int) (s : sums) (l : sums)
    (r : int) (i : int) =
  if not (inside (at zone r i)) then 15
  else if at small r i = none () || at large r i = none () then 14
  else landform (place_of s k (at small r i)) (place_of l k (at large r i)) (at slopes r i)

let[@def] wanted (w : wish) (r : int) (i : int) (v : int) =
  match w with
  | Clipped c ->
    v = (if inside (at c.zone r i) && is_height (at c.heights r i) then at c.heights r i else none ())
  | Position p -> if inside (at p.area r i) then is_position p.from p.ring r i v else v = none ()
  | Slope p -> v = slope_level p.relief p.east p.south r i
  | Landform p -> v = class_at p.within p.small p.large p.slopes p.limit p.s p.l r i

let[@def] rec row_holds (w : wish) (g : grid) (r : int) (n : int) =
  if 0 < n then wanted w r (n - 1) (at g r (n - 1)) && row_holds w g r (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec rows_hold (w : wish) (like : grid) (g : grid) (m : int) =
  if 0 < m then
    width g (m - 1) = width like (m - 1) && row_holds w g (m - 1) (width like (m - 1)) && rows_hold w like g (m - 1)
  else true
[@@decreases let m : int = m in if 0 < m then m else 0]

(* [g] has the shape of [like], and the wanted number at every place. *)
let[@def] holds (w : wish) (like : grid) (g : grid) =
  Iarray.length g = Iarray.length like && rows_hold w like g (Iarray.length like)
