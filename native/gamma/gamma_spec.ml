(* Bounds of the gamma distribution of the SPI, with a certificate that anyone can check. Definition.

   [valid] says that whole numbers satisfy some inequalities. That bounds of the distribution follow from them is
   proved in lean/Answer.lean, which has the same definitions in the same order. *)
open Values

(* Bounds, low and high, of the numbers of a recursion, from the first to the one where it starts. *)
type chain = Stop of Bigint.t * Bigint.t | Step of Bigint.t * Bigint.t * chain [@@inductive]
type span = { low : Bigint.t; high : Bigint.t }

(* The bounds are worked out for [window]. The logarithm is that of n / m: the product over the wet years of the mean
   over the rain. [halvings] powers of 2 are taken out. Of what is left [ratio] bounds (n - m) / (n + m), [square] its square, and [odd] the series of the
   logarithm. [log] bounds the logarithm, [shape] the shape, and [rate] the shape times [window] over the mean.
   [below] and [above] bound the numbers S and u of lean/Gamma.lean. *)
type certificate = { window : Bigint.t; halvings : int; ratio : span; square : span; odd : chain; log : span; shape : span; rate : span;
  below : chain; above : chain }

(* {1 The past years}  Of the first [n], those with rain: how many, their sum, and two products. *)

let[@def] rec count (p : int iarray) (n : int) =
  if 0 < n then Bigint.add (count p (n - 1)) (if 0 < item p (n - 1) then 1Z else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec total (p : int iarray) (n : int) =
  if 0 < n then Bigint.add (total p (n - 1)) (if 0 < item p (n - 1) then Bigint.of_int (item p (n - 1)) else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec tops (p : int iarray) (s : Bigint.t) (n : int) =
  if 0 < n then Bigint.mul (tops p s (n - 1)) (if 0 < item p (n - 1) then s else 1Z) else 1Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec bottoms (p : int iarray) (w : Bigint.t) (n : int) =
  if 0 < n then Bigint.mul (bottoms p w (n - 1)) (if 0 < item p (n - 1) then Bigint.mul w (Bigint.of_int (item p (n - 1))) else 1Z) else 1Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec doubled (m : Bigint.t) (k : int) = if 0 < k then Bigint.mul 2Z (doubled m (k - 1)) else m
[@@decreases let k : int = k in if 0 < k then k else 0]

(* {1 The certificate} *)

module Whole = struct
  open Bigint

  (* Fractions are given as whole numbers over this one. *)
  let[@def] one () = 100_000_000_000_000_000_000Z

  let[@def] least (c : chain) = match c with Stop (a, _) -> a | Step (a, _, _) -> a
  let[@def] most (c : chain) = match c with Stop (_, b) -> b | Step (_, b, _) -> b

  (* h i = 1 / i + q h (i + 2), which ends between 0 and 1 / (1 - q). *)
  let[@def] rec odd_ok (q : span) (i : Bigint.t) (c : chain) =
    match c with
    | Stop (a, b) -> a <= 0Z && one () * one () <= b * (one () - q.high)
    | Step (a, b, next) ->
      a * i * one () <= one () * one () + i * q.low * least next && one () * one () + i * q.high * most next <= b * i * one ()
      && odd_ok q (i + 2Z) next

  let[@def] log_ok (n : Bigint.t) (m' : Bigint.t) (c : certificate) =
    let m : Bigint.t = doubled m' c.halvings in
    let k : Bigint.t = of_int c.halvings in
    0Z <= k && m <= n && 0Z <= c.ratio.low && c.ratio.low * (n + m) <= one () * (n - m) && one () * (n - m) <= c.ratio.high * (n + m)
    && 0Z <= c.square.low && c.square.low * one () <= c.ratio.low * c.ratio.low && c.ratio.high * c.ratio.high <= c.square.high * one ()
    && c.square.high < one () && odd_ok c.square 1Z c.odd
    && 10_000_000_000Z * one () * c.log.low <= k * 6_931_471_803Z * one () * one () + 2Z * 10_000_000_000Z * c.ratio.low * least c.odd
    && k * 6_931_471_808Z * one () * one () + 2Z * 10_000_000_000Z * c.ratio.high * most c.odd <= 10_000_000_000Z * one () * c.log.high

  (* [w] times the shape equation 12 g a^2 = 6 a + 1, where [l] bounds w g. *)
  let[@def] shape_ok (w : Bigint.t) (l : span) (a : span) =
    0Z < a.low && 0Z < a.high && 12Z * l.high * a.low * a.low <= w * (6Z * a.low + one ()) * one () * one ()
    && w * (6Z * a.high + one ()) * one () * one () <= 12Z * l.low * a.high * a.high

  let[@def] rate_ok (w : Bigint.t) (s : Bigint.t) (x : Bigint.t) (a : span) (y : span) =
    0Z <= y.low && y.low * s <= a.low * x * w && a.high * x * w <= y.high * s

  (* (a + i) S i = 1 + y S (i + 1), which ends between 0 and 1 / (a + i - y). *)
  let[@def] rec below_ok (a : span) (y : span) (i : Bigint.t) (c : chain) =
    match c with
    | Stop (l, h) -> l <= 0Z && y.high < a.low + i * one () && one () * one () <= h * (a.low + i * one () - y.high)
    | Step (l, h, next) ->
      l * (a.high + i * one ()) <= one () * one () + y.low * least next && one () * one () + y.high * most next <= h * (a.low + i * one ())
      && below_ok a y (i + 1Z) next

  (* d i = y + (i + 1 - a) u i, where [c] bounds u i. *)
  let[@def] low_end (a : span) (y : span) (i : Bigint.t) (c : chain) =
    let k : Bigint.t = (i + 1Z) * one () - a.high in
    y.low * one () + k * (if 0Z <= k then least c else most c)
  let[@def] high_end (a : span) (y : span) (i : Bigint.t) (c : chain) =
    let k : Bigint.t = (i + 1Z) * one () - a.low in
    y.high * one () + k * (if 0Z <= k then most c else least c)

  (* u i = d (i + 1) / (d (i + 1) + i + 1), which ends between 0 and 1. *)
  let[@def] rec above_ok (a : span) (y : span) (i : Bigint.t) (c : chain) =
    match c with
    | Stop (l, h) -> l <= 0Z && one () <= h
    | Step (l, h, next) ->
      let f : Bigint.t = low_end a y (i + 1Z) next in
      let g : Bigint.t = high_end a y (i + 1Z) next in
      (l <= 0Z || (0Z < f && l * (f + (i + 1Z) * one () * one ()) <= one () * f)) && one () * g <= h * (g + (i + 1Z) * one () * one ())
      && above_ok a y (i + 1Z) next

  (* G = S d / (1 + S d), with S = S 0 and d = d 0, in billionths. *)
  let[@def] end_ok (c : certificate) (low : Bigint.t) (high : Bigint.t) =
    let f : Bigint.t = low_end c.shape c.rate 0Z c.above in
    let g : Bigint.t = high_end c.shape c.rate 0Z c.above in
    let s : Bigint.t = least c.below in
    let t : Bigint.t = most c.below in
    (low <= 0Z || (0Z < f && 0Z <= s && low * (one () * one () * one () + s * f) <= 1_000_000_000Z * s * f))
    && 1_000_000_000Z * t * g <= high * (one () * one () * one () + t * g)

  (* G rises with the window, so that a larger window gives a bound from above, and a smaller one a bound from below. *)
  let[@def] window_ok (x : Bigint.t) (v : Bigint.t) (low : Bigint.t) (high : Bigint.t) =
    v = x || (x < v && low <= 0Z) || (v < x && 1_000_000_000Z <= high)

  let[@def] valid (p : int iarray) (n : int) (x : Bigint.t) (c : certificate) (low : Bigint.t) (high : Bigint.t) =
    let w : Bigint.t = count p n in
    let s : Bigint.t = total p n in
    0Z < w && 0Z < c.window && window_ok x c.window low high
    && log_ok (tops p s n) (bottoms p w n) c && shape_ok w c.log c.shape && rate_ok w s c.window c.shape c.rate
    && below_ok c.shape c.rate 0Z c.below && above_ok c.shape c.rate 0Z c.above && end_ok c low high
end

(* {1 The answer}  Bounds of G in billionths. Without a decision they are 0 and 1, which are always right. *)

type answer = { g_low : int; g_high : int; proof : certificate }

let[@def] bounded (p : int iarray) (x : int) (r : answer) =
  0 <= r.g_low && r.g_low <= r.g_high && r.g_high <= 1_000_000_000
  && ((r.g_low = 0 && r.g_high = 1_000_000_000)
    || Whole.valid p (Iarray.length p) (Bigint.of_int x) r.proof (Bigint.of_int r.g_low) (Bigint.of_int r.g_high))
