(* The numbers of section 8 of the rule that belong to the sphere, worked out in whole numbers without a bound. Definition.

   lean/translate.py of ../ground writes this file in Lean, and lean/Sphere.lean here proves what it says of real distances. Division rounds down. *)
open Bigint

(* {1 Angles, cosines and sines}  All are in units of 1 / 10^36. *)

let[@def] one (u : unit) = 1_000_000_000_000_000_000_000_000_000_000_000_000Z
(* Pi times 10^40, less than 1 too small. *)
let[@def] pi40 (u : unit) = 31_415_926_535_897_932_384_626_433_832_795_028_841_971Z
let[@def] ten40 (u : unit) = 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* The angle of [v] units of a position. There are 180 * 10^15 of them in a half turn. *)
let[@def] angle (v : t) = v * pi40 () * one () / (180_000_000_000_000_000Z * ten40 ())

(* The series up to the power 46 and 47: 1 - v^2 / (1 * 2) (1 - v^2 / (3 * 4) (1 - ...)), and v (1 - v^2 / (2 * 3) (1 - v^2 / (4 * 5) (1 - ...))).
   [cosine_end] and [sine_end] are the innermost twelve brackets. *)
let[@def] bracket (k : t) (x : t) (y : t) = one () - x * y / (k * one ())
let[@def] cosine_end (x : t) =
  let y23 = bracket 2070Z x (one ()) in
  let y22 = bracket 1892Z x y23 in
  let y21 = bracket 1722Z x y22 in
  let y20 = bracket 1560Z x y21 in
  let y19 = bracket 1406Z x y20 in
  let y18 = bracket 1260Z x y19 in
  let y17 = bracket 1122Z x y18 in
  let y16 = bracket 992Z x y17 in
  let y15 = bracket 870Z x y16 in
  let y14 = bracket 756Z x y15 in
  let y13 = bracket 650Z x y14 in
  bracket 552Z x y13
let[@def] cosine (v : t) =
  let x = v * v / one () in
  let y12 = cosine_end x in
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
let[@def] sine_end (x : t) =
  let y23 = bracket 2162Z x (one ()) in
  let y22 = bracket 1980Z x y23 in
  let y21 = bracket 1806Z x y22 in
  let y20 = bracket 1640Z x y21 in
  let y19 = bracket 1482Z x y20 in
  let y18 = bracket 1332Z x y19 in
  let y17 = bracket 1190Z x y18 in
  let y16 = bracket 1056Z x y17 in
  let y15 = bracket 930Z x y16 in
  let y14 = bracket 812Z x y15 in
  let y13 = bracket 702Z x y14 in
  bracket 600Z x y13
let[@def] sine (v : t) =
  let x = v * v / one () in
  let y12 = sine_end x in
  let y11 = bracket 506Z x y12 in
  let y10 = bracket 420Z x y11 in
  let y9 = bracket 342Z x y10 in
  let y8 = bracket 272Z x y9 in
  let y7 = bracket 210Z x y8 in
  let y6 = bracket 156Z x y7 in
  let y5 = bracket 110Z x y6 in
  let y4 = bracket 72Z x y5 in
  let y3 = bracket 42Z x y4 in
  let y2 = bracket 20Z x y3 in
  let y1 = bracket 6Z x y2 in
  v * y1 / one ()

(* {1 A position on the sphere}  With the radius 1: towards the longitudes 0 and 90 degrees on the equator, and towards the pole. *)

let[@def] across (x : t) (y : t) = cosine (angle y) * cosine (angle x) / one ()
let[@def] along (x : t) (y : t) = cosine (angle y) * sine (angle x) / one ()
let[@def] up (y : t) = sine (angle y)
(* The square of the straight line between two such points, in units of 1 / 10^72. It is 4 h for the h of the rule. *)
let[@def] gap (a : t) (b : t) (c : t) (d : t) (e : t) (f : t) = (a - d) * (a - d) + (b - e) * (b - e) + (c - f) * (c - f)

(* {1 Half a metre more}  The square of the straight line for the distance of [m] and a half metres, in units of 1 / 10^36. With the radius
   6,371,008.8 m its angle is (2 m + 1) / (2 * 6371008.8), or 5 (2 m + 1) / 63710088. *)

let[@def] turn (m : t) = 5Z * (2Z * m + 1Z) * one () / 63_710_088Z
let[@def] step (m : t) = 2Z * (one () - cosine (turn m))
(* All errors together are less than this, in units of 1 / 10^72. *)
let[@def] doubt (u : unit) = 100_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* The distance is more than [m] and a half metres, and it is less. *)
let[@def] beyond (g : t) (m : t) = step m * one () + doubt () <= g
let[@def] short (g : t) (m : t) = g + doubt () <= step m * one ()
(* No two places on the sphere are farther apart, in whole metres. *)
let[@def] last_metre (u : unit) = 20_015_114Z
