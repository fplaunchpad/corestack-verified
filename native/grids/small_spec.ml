(* Section 5, area of a pixel, section 11, curve number of dry soil, and section 12, slope as a gradient. Definition. *)
open Bigint
open Basic_spec

let[@def] flat_area (a : t) (b : t) (d : t) (e : t) : t = let v = a * e - b * d in if v < 0Z then 0Z - v else v
let[@def] pixel_answer (a : t) (b : t) (d : t) (e : t) : t = nearest (flat_area a b d e) 100_000_000_000_000Z

let[@def] dry_number (c : t) : t = nearest (7_500Z * c) (17_500Z - c)

(* {1 Section 12}  T is [over_] / [under], with [under] above 0. *)

type tangent = { over_ : t; under : t }
let[@def] rec divisor (a : t) (b : t) : t = if 0Z < b then divisor b (a mod b) else a
[@@decreases if 0Z < b then b else 0Z]
(* The denominator in lowest terms, for T from 0 up. *)
let[@def] lowest_under (x : tangent) : t = x.under / divisor x.over_ x.under
let[@def] slope_right (x : tangent) : bool = 0Z <= x.over_ && x.over_ <= 242_000_000Z * x.under && lowest_under x <= 16_000_000_000_000_000_000_000_000Z
(* (2 d - 1)^2 <= 4 10^12 T. *)
let[@def] is_reached (x : tangent) (d : t) : bool = (2Z * d - 1Z) * (2Z * d - 1Z) * x.under <= 4_000_000_000_000Z * x.over_
(* The largest d below [high] that is reached, where [low] is reached or 0, and [high] is not. *)
let[@def] rec gradient_between (x : tangent) (low : t) (high : t) : t =
  if high - low <= 1Z then low else let middle = (low + high) / 2Z in if is_reached x middle then gradient_between x middle high else gradient_between x low middle
[@@decreases if high - low <= 1Z then 0Z else high - low]
let[@def] gradient (x : tangent) : t = gradient_between x 0Z 16_000_000_000Z
