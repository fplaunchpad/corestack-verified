(* The figure of (tanh ((n / m)^2) + tanh ((p / q)^2)) / 2 with the scale a / b, in whole numbers. Definition. What it says of the real function is proved in ../lean,
   about these texts and those of native/image_values/tanh_spec.ml.

   With x = (n / m)^2 it is tanh x = (e - 1) / (e + 1) for e = exp (2 x). For x below 64 the bounds of native/image_values for n / (2 m) are those of exp (x / 2), and two
   more squarings give e. From 64 on e is above 10^50, and tanh x is below 1. The sum is rounded once, at its end. *)
open Bigint

let[@def] far_out (n : t) (m : t) : bool = 64Z * (m * m) <= n * n
let[@def] power50 (u : unit) : t = 100_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
let[@def] low_wide (n : t) (m : t) : t = Tanh_spec.low_power (Tanh_spec.low_exp n (2Z * m)) 2Z
let[@def] high_wide (n : t) (m : t) : t = Tanh_spec.high_power (Tanh_spec.high_exp n (2Z * m)) 2Z
(* tanh x is from [low_top] / [low_under] to [high_top] / [high_under]. *)
let[@def] low_top (n : t) (m : t) : t = if far_out n m then power50 () - 1Z else low_wide n m - Tanh_spec.unit60 ()
let[@def] low_under (n : t) (m : t) : t = if far_out n m then power50 () + 1Z else low_wide n m + Tanh_spec.unit60 ()
let[@def] high_top (n : t) (m : t) : t = if far_out n m then 1Z else high_wide n m - Tanh_spec.unit60 ()
let[@def] high_under (n : t) (m : t) : t = if far_out n m then 1Z else high_wide n m + Tanh_spec.unit60 ()

(* (t / d + u / e) / 2 a / b is [half_top] / [half_under]. *)
let[@def] half_top (t_ : t) (d : t) (u : t) (e : t) (a : t) : t = (t_ * e + u * d) * a
let[@def] half_under (d : t) (e : t) (b : t) : t = 2Z * (d * e * b)
(* The whole number nearest to v / w, a half up, and the largest that is nearest to a number below v / w. *)
let[@def] near (v : t) (w : t) : t = (2Z * v + w) / (2Z * w)
let[@def] near_below (v : t) (w : t) : t = (2Z * v + w - 1Z) / (2Z * w)

(* The figure is one from the first to the second, and it is decided when both are one. A tanh from 64 on is below its upper bound 1, and so is the half sum. *)
let[@def] low_pair (n : t) (m : t) (p : t) (q : t) (a : t) (b : t) : t = near (half_top (low_top n m) (low_under n m) (low_top p q) (low_under p q) a) (half_under (low_under n m) (low_under p q) b)
let[@def] high_pair (n : t) (m : t) (p : t) (q : t) (a : t) (b : t) : t =
  if not (far_out n m) && not (far_out p q) then near (half_top (high_top n m) (high_under n m) (high_top p q) (high_under p q) a) (half_under (high_under n m) (high_under p q) b)
  else near_below (half_top (high_top n m) (high_under n m) (high_top p q) (high_under p q) a) (half_under (high_under n m) (high_under p q) b)
