(* The numbers of the rule that are not fractions, worked out in whole numbers without a bound. Definition.

   lean/translate.py writes this file in Lean, and lean/Real.lean proves what it has to do with the logarithm, the
   exponential, the cosine, the square root and pi. Division rounds down. An area is in square centimetres, a latitude
   in billionths of a degree. *)
open Bigint

(* {1 Constants} *)

(* Logarithms, exponentials, cosines and roots are kept in units of 1 / 10^36. *)
let[@def] one (u : unit) = 1_000_000_000_000_000_000_000_000_000_000_000_000Z

(* Pi times 10^20, less than 1 too small. *)
let[@def] pi20 (u : unit) = 314_159_265_358_979_323_846Z
let[@def] ten20 (u : unit) = 100_000_000_000_000_000_000Z

(* The logarithm of 2. *)
let[@def] ln2 (u : unit) = 693_147_180_559_945_309_417_232_121_458_176_568Z

(* WGS 84: the equatorial radius in millimetres. The flattening is 10^9 / 298257223563, and the squared eccentricity
   f (2 - f) is [e_above] / [e_below]. *)
let[@def] axis (u : unit) = 6_378_137_000Z
let[@def] flat (u : unit) = 298_257_223_563Z
let[@def] e_above (u : unit) = 1_000_000_000Z * (2Z * flat () - 1_000_000_000Z)
let[@def] e_below (u : unit) = flat () * flat ()

(* {1 The nearest whole number}  [n] / [d] is known up to [s] / [d] on either side. *)

let[@def] nearest (n : t) (d : t) = (2Z * n + d) / (2Z * d)

(* All that lies within [s] / [d] of [n] / [d] has the same nearest whole number. *)
let[@def] clear (n : t) (d : t) (s : t) =
  (2Z * n - 2Z * s + d) / (2Z * d) = (2Z * n + d) / (2Z * d) && (2Z * n + 2Z * s + d) / (2Z * d) = (2Z * n + d) / (2Z * d)

(* {1 The logarithm of A + 0.05} *)

(* 16 (A + 0.05) as a fraction [above] / [below] times a power of 2 that is left out, so that the fraction is from 0.7
   to 1.4. [step] takes out the power [p] of 2 when what is left is at least 0.7. *)
let[@def] above (a : t) = 16Z * (a + 5_000_000Z)
let[@def] below (n : t) (p : t) (d : t) = if 7Z * p * d <= 10Z * n then p * d else d
let[@def] power (n : t) (p : t) (d : t) (k : t) = if 7Z * p * d <= 10Z * n then k else 0Z

(* One term of 1 + x/3 + x^2/5 + ..., and what comes after it. *)
let[@def] odd (k : t) (x : t) (y : t) = one () / k + x * y / one ()

(* The logarithm of (1 + z) / (1 - z): 2 z (1 + z^2 / 3 + z^4 / 5 + ... + z^32 / 33). *)
let[@def] series (z : t) =
  let x = z * z / one () in
  let y33 = odd 33Z x 0Z in
  let y31 = odd 31Z x y33 in
  let y29 = odd 29Z x y31 in
  let y27 = odd 27Z x y29 in
  let y25 = odd 25Z x y27 in
  let y23 = odd 23Z x y25 in
  let y21 = odd 21Z x y23 in
  let y19 = odd 19Z x y21 in
  let y17 = odd 17Z x y19 in
  let y15 = odd 15Z x y17 in
  let y13 = odd 13Z x y15 in
  let y11 = odd 11Z x y13 in
  let y9 = odd 9Z x y11 in
  let y7 = odd 7Z x y9 in
  let y5 = odd 5Z x y7 in
  let y3 = odd 3Z x y5 in
  let y1 = odd 1Z x y3 in
  2Z * z * y1 / one ()

let[@def] log (a : t) =
  let n = above a in
  let d0 = 100_000_000Z in
  let d1 = below n 65_536Z d0 in
  let d2 = below n 256Z d1 in
  let d3 = below n 16Z d2 in
  let d4 = below n 4Z d3 in
  let d5 = below n 2Z d4 in
  let k = power n 65_536Z d0 16Z + power n 256Z d1 8Z + power n 16Z d2 4Z + power n 4Z d3 2Z + power n 2Z d4 1Z in
  (k - 4Z) * ln2 () + series ((n - d5) * one () / (n + d5))

(* {1 The weight s} *)

(* One factor of 1 + x (1 + x/2 (1 + x/3 (1 + ...))). *)
let[@def] grow (k : t) (x : t) (y : t) = one () + x * y / (k * one ())
let[@def] square (x : t) = x * x / one ()

(* The exponential of x, which is from -1/2 to 1/12, up to the power 26. *)
let[@def] exponential (x : t) =
  let y26 = grow 26Z x (one ()) in
  let y25 = grow 25Z x y26 in
  let y24 = grow 24Z x y25 in
  let y23 = grow 23Z x y24 in
  let y22 = grow 22Z x y23 in
  let y21 = grow 21Z x y22 in
  let y20 = grow 20Z x y21 in
  let y19 = grow 19Z x y20 in
  let y18 = grow 18Z x y19 in
  let y17 = grow 17Z x y18 in
  let y16 = grow 16Z x y17 in
  let y15 = grow 15Z x y16 in
  let y14 = grow 14Z x y15 in
  let y13 = grow 13Z x y14 in
  let y12 = grow 12Z x y13 in
  let y11 = grow 11Z x y12 in
  let y10 = grow 10Z x y11 in
  let y9 = grow 9Z x y10 in
  let y8 = grow 8Z x y9 in
  let y7 = grow 7Z x y8 in
  let y6 = grow 6Z x y7 in
  let y5 = grow 5Z x y6 in
  let y4 = grow 4Z x y5 in
  let y3 = grow 3Z x y4 in
  let y2 = grow 2Z x y3 in
  grow 1Z x y2

(* e^(-50 (A - 0.2)) = e^((20,000,000 - a) / 2,000,000), the 128th power of the exponential of a 128th of that. From
   148,000,000 cm2 on it is below e^(-64), and 0 is taken. *)
let[@def] decay (a : t) =
  if a < 148_000_000Z then
    square (square (square (square (square (square (square (exponential ((20_000_000Z - a) * one () / 256_000_000Z))))))))
  else 0Z
let[@def] weight (a : t) = one () * one () / (one () + decay a)

(* {1 The radius}  Millimetres, as whole numbers over [unit_of]. *)

let[@def] unit_of (u : unit) = one () * one ()

(* 1000 (1 - s) small, and 1000 s large. *)
let[@def] first (a : t) = 10Z * (one () - weight a) * (12_684Z * log a + 38_357Z * one ())
let[@def] second (a : t) = 10Z * weight a * (14_000Z * log a + 50_000Z * one ())

(* The bounds lie 10^-12 mm on either side. *)
let[@def] slack (u : unit) = 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z

let[@def] radius_none (a : t) = nearest (first a + second a) (unit_of ())
let[@def] sure_none (a : t) = clear (first a + second a) (unit_of ()) (slack ())

(* [whole_metres] is m. *)
let[@def] whole_metres (a : t) = nearest (second a) (1000Z * unit_of ())
let[@def] radius_second (a : t) = nearest (first a + 1000Z * whole_metres a * unit_of ()) (unit_of ())
let[@def] sure_second (a : t) =
  clear (second a) (1000Z * unit_of ()) (slack ()) && clear (first a + 1000Z * whole_metres a * unit_of ()) (unit_of ()) (slack ())

let[@def] radius_whole (a : t) = 1000Z * nearest (first a + second a) (1000Z * unit_of ())
let[@def] sure_whole (a : t) = clear (first a + second a) (1000Z * unit_of ()) (slack ())

(* {1 The scales at a latitude} *)

(* The latitude [y] as an angle, and one factor of the cosine 1 - x^2 / (1 * 2) (1 - x^2 / (3 * 4) (1 - ...)). *)
let[@def] angle (y : t) = y * pi20 () * one () / (180_000_000_000Z * ten20 ())
let[@def] bracket (k : t) (x : t) (y : t) = one () - x * y / (k * one ())

(* The cosine up to the power 26. *)
let[@def] cosine (v : t) =
  let x = v * v / one () in
  let y13 = bracket 650Z x (one ()) in
  let y12 = bracket 552Z x y13 in
  let y11 = bracket 462Z x y12 in
  let y10 = bracket 380Z x y11 in
  let y9 = bracket 306Z x y10 in
  let y8 = bracket 240Z x y9 in
  let y7 = bracket 182Z x y8 in
  let y6 = bracket 132Z x y7 in
  let y5 = bracket 90Z x y6 in
  let y4 = bracket 56Z x y5 in
  let y3 = bracket 30Z x y4 in
  let y2 = bracket 12Z x y3 in
  bracket 2Z x y2

(* w = 1 - e^2 (1 - cos^2), and [r] is its root. *)
let[@def] shrink (y : t) =
  let c = cosine (angle y) in
  one () - e_above () * (one () - c * c / one ()) / e_below ()
let[@def] is_root (y : t) (r : t) = 0Z <= r && r * r <= shrink y * one () && shrink y * one () < (r + 1Z) * (r + 1Z)

(* Millimetres in a degree to the east, [east_above] / [east_below], and to the north. *)
let[@def] east_above (y : t) = pi20 () * axis () * cosine (angle y)
let[@def] east_below (r : t) = 180Z * ten20 () * r
let[@def] north_above (u : unit) = pi20 () * axis () * (e_below () - e_above ()) * one () * one ()
let[@def] north_below (y : t) (r : t) = 180Z * ten20 () * e_below () * shrink y * r

(* The bounds lie 10^-9 mm on either side. *)
let[@def] scale_east (y : t) (r : t) = nearest (1_000_000_000Z * east_above y) (1_000_000_000Z * east_below r)
let[@def] sure_east (y : t) (r : t) = clear (1_000_000_000Z * east_above y) (1_000_000_000Z * east_below r) (east_below r)
let[@def] scale_north (y : t) (r : t) = nearest (1_000_000_000Z * north_above ()) (1_000_000_000Z * north_below y r)
let[@def] sure_north (y : t) (r : t) = clear (1_000_000_000Z * north_above ()) (1_000_000_000Z * north_below y r) (north_below y r)

(* {1 The zone}  Of a radius of [r] millimetres. *)

(* The area in hundredths of a hectare is pi r^2 / 10^8. *)
let[@def] zone_area (r : t) = nearest (pi20 () * r * r) (100_000_000Z * ten20 ())
let[@def] sure_area (r : t) = clear (pi20 () * r * r) (100_000_000Z * ten20 ()) (r * r)

(* The body of [a] square centimetres is larger than the zone: pi r^2 / 100 < a. *)
let[@def] is_beyond (r : t) (a : t) = (pi20 () + 1Z) * r * r <= 100Z * ten20 () * a
let[@def] sure_beyond (r : t) (a : t) = (pi20 () + 1Z) * r * r <= 100Z * ten20 () * a || 100Z * ten20 () * a <= pi20 () * r * r
