(* The figure of tanh ((n / m)^2) with the scale a / b, in whole numbers. Definition. What it says of the real function is proved in lean/, about these texts.

   With x = (n / m)^2 it is tanh x = (e - 1) / (e + 1) for e = exp (2 x). For x below 16 the 32nd part u of 2 x is below 1. Its exponential is a sum that is worked
   out from its last term on, and five squarings give e. Each step is done twice, once rounded down and once up, in units of 1 / 10^60. *)
open Bigint

let[@def] unit60 (u : unit) : t = 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z

(* 1 + u / j (1 + u / (j + 1) (1 + ...)), with [n] more terms. What is left behind the last is between 1 and 2. *)
let[@def] rec low_sum (u : t) (j : t) (n : t) : t = if n <= 0Z then unit60 () else unit60 () + u * low_sum u (j + 1Z) (n - 1Z) / (j * unit60 ())
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec high_sum (u : t) (j : t) (n : t) : t = if n <= 0Z then 2Z * unit60 () else unit60 () + u * high_sum u (j + 1Z) (n - 1Z) / (j * unit60 ()) + 1Z
[@@decreases if n <= 0Z then 0Z else n]
(* [n] squarings. *)
let[@def] rec low_power (h : t) (n : t) : t = if n <= 0Z then h else low_power (h * h / unit60 ()) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec high_power (h : t) (n : t) : t = if n <= 0Z then h else high_power (h * h / unit60 () + 1Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

(* The bounds of u and of e. *)
let[@def] part (n : t) (m : t) : t = n * n * unit60 () / (16Z * (m * m))
let[@def] low_exp (n : t) (m : t) : t = low_power (low_sum (part n m) 1Z 60Z) 5Z
let[@def] high_exp (n : t) (m : t) : t = high_power (high_sum (part n m + 1Z) 1Z 60Z) 5Z

(* The whole number nearest to (h - 1) / (h + 1) a / b, a half up. *)
let[@def] figure_from (h : t) (a : t) (b : t) : t = (2Z * (a * (h - unit60 ())) + b * (h + unit60 ())) / (2Z * (b * (h + unit60 ())))
(* From x = 16 on tanh x is so close below 1 that the figure is the largest k with k - 1/2 below a / b. *)
let[@def] far (n : t) (m : t) : bool = 16Z * (m * m) <= n * n
let[@def] far_figure (a : t) (b : t) : t = (2Z * a + b - 1Z) / (2Z * b)

(* The figure is one from the first to the second, and it is decided when both are one. *)
let[@def] low_figure (n : t) (m : t) (a : t) (b : t) : t = if far n m then far_figure a b else figure_from (low_exp n m) a b
let[@def] high_figure (n : t) (m : t) (a : t) (b : t) : t = if far n m then far_figure a b else figure_from (high_exp n m) a b
