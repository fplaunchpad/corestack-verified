(* The numbers of the rule that belong to real numbers or to the plane, worked out in whole numbers without a bound. Definition.

   lean/translate.py writes this file in Lean. lean/Scales.lean proves what the scales have to do with pi, the cosine and the
   square root, and lean/Plane.lean what the distances have to do with the points of the plane. Division rounds down. *)
open Bigint

(* {1 Constants} *)

(* Angles, cosines and roots are kept in units of 1 / 10^36. *)
let[@def] one (u : unit) = 1_000_000_000_000_000_000_000_000_000_000_000_000Z

(* Pi times 10^20, less than 1 too small. *)
let[@def] pi20 (u : unit) = 314_159_265_358_979_323_846Z
let[@def] ten20 (u : unit) = 100_000_000_000_000_000_000Z

(* WGS 84: the equatorial radius in millimetres. The flattening is 10^9 / 298257223563, and the squared eccentricity
   f (2 - f) is [e_above] / [e_below]. *)
let[@def] axis (u : unit) = 6_378_137_000Z
let[@def] flat (u : unit) = 298_257_223_563Z
let[@def] e_above (u : unit) = 1_000_000_000Z * (2Z * flat () - 1_000_000_000Z)
let[@def] e_below (u : unit) = flat () * flat ()

(* {1 The nearest whole number}  [n] / [d] is known up to [s] / [d] on either side. *)

let[@def] nearest (n : t) (d : t) = (2Z * n + d) / (2Z * d)

(* The lower and the upper bound have the same nearest whole number as what lies between them. *)
let[@def] clear (n : t) (d : t) (s : t) = nearest (n - s) d = nearest n d && nearest (n + s) d = nearest n d

(* {1 The scales at a latitude}  The latitude is [y] / [d] degrees. *)

let[@def] angle (d : t) (y : t) = y * pi20 () * one () / (180Z * d * ten20 ())

(* One factor of the cosine 1 - x^2 / (1 * 2) (1 - x^2 / (3 * 4) (1 - ...)), and the cosine up to the power 26. *)
let[@def] bracket (k : t) (x : t) (y : t) = one () - x * y / (k * one ())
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

(* w = 1 - e^2 (1 - c^2) for the cosine [c], and [r] is its root. *)
let[@def] shrink (c : t) = one () - e_above () * (one () - c * c / one ()) / e_below ()
let[@def] is_root (n : t) (r : t) = 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z)

(* Millimetres in a degree to the east, for the cosine [c] and the root [r], and to the north, for w = [w]. *)
let[@def] east_above (c : t) = pi20 () * axis () * c
let[@def] east_below (r : t) = 180Z * ten20 () * r
let[@def] north_above (u : unit) = pi20 () * axis () * (e_below () - e_above ()) * one () * one ()
let[@def] north_below (w : t) (r : t) = 180Z * ten20 () * e_below () * w * r

(* The bounds lie 10^-9 mm on either side. *)
let[@def] billion (u : unit) = 1_000_000_000Z
let[@def] scale_east (c : t) (r : t) = nearest (billion () * east_above c) (billion () * east_below r)
let[@def] sure_east (c : t) (r : t) = clear (billion () * east_above c) (billion () * east_below r) (east_below r)
let[@def] scale_north (w : t) (r : t) = nearest (billion () * north_above ()) (billion () * north_below w r)
let[@def] sure_north (w : t) (r : t) = clear (billion () * north_above ()) (billion () * north_below w r) (north_below w r)

(* {1 A point and a side}  The point is [px], [py] and the side goes from [ax], [ay] to [bx], [by_]. *)

let[@def] square (x : t) (y : t) = x * x + y * y
let[@def] along (px : t) (py : t) (ax : t) (ay : t) (bx : t) (by_ : t) = (px - ax) * (bx - ax) + (py - ay) * (by_ - ay)
(* Above 0 when the point is on the left of the way from the first end to the second, and 0 on the line through both. *)
let[@def] turn (px : t) (py : t) (ax : t) (ay : t) (bx : t) (by_ : t) = (bx - ax) * (py - ay) - (by_ - ay) * (px - ax)

(* The square of the distance is [off_above] / [off_below]: to the first end, to the second, or to the line between. *)
let[@def] off_above (px : t) (py : t) (ax : t) (ay : t) (bx : t) (by_ : t) =
  let v = along px py ax ay bx by_ in
  if v <= 0Z then square (px - ax) (py - ay)
  else (if square (bx - ax) (by_ - ay) <= v then square (px - bx) (py - by_)
    else turn px py ax ay bx by_ * turn px py ax ay bx by_)
let[@def] off_below (px : t) (py : t) (ax : t) (ay : t) (bx : t) (by_ : t) =
  let v = along px py ax ay bx by_ in
  if v <= 0Z then 1Z
  else (if square (bx - ax) (by_ - ay) <= v then 1Z else square (bx - ax) (by_ - ay))

(* The point lies on the side, its ends included. *)
let[@def] between (a : t) (v : t) (b : t) = (a <= v && v <= b) || (b <= v && v <= a)
let[@def] on_side (px : t) (py : t) (ax : t) (ay : t) (bx : t) (by_ : t) = turn px py ax ay bx by_ = 0Z && between ax px bx && between ay py by_

(* A ray from the point to the east meets the side: exactly one end is strictly north of it, and it passes strictly east of the point. *)
let[@def] ray_meets (px : t) (py : t) (ax : t) (ay : t) (bx : t) (by_ : t) =
  (py < by_ && ay <= py && 0Z < turn px py ax ay bx by_) || (py < ay && by_ <= py && turn px py ax ay bx by_ < 0Z)

(* {1 Two sides}  From a to b and from c to d. They cross when the ends of each lie on both sides of the other. *)

let[@def] opposite (s : t) (r : t) = (s < 0Z && 0Z < r) || (r < 0Z && 0Z < s)
let[@def] crossing (ax : t) (ay : t) (bx : t) (by_ : t) (cx : t) (cy : t) (dx : t) (dy : t) =
  opposite (turn ax ay cx cy dx dy) (turn bx by_ cx cy dx dy) && opposite (turn cx cy ax ay bx by_) (turn dx dy ax ay bx by_)
(* They touch when they cross, or an end of one lies on the other. *)
let[@def] touch (ax : t) (ay : t) (bx : t) (by_ : t) (cx : t) (cy : t) (dx : t) (dy : t) =
  crossing ax ay bx by_ cx cy dx dy || on_side ax ay cx cy dx dy || on_side bx by_ cx cy dx dy || on_side cx cy ax ay bx by_ || on_side dx dy ax ay bx by_

(* {1 A distance}  [n] / [d] is the square of a distance, and [d] is above 0. *)

let[@def] closer (n : t) (d : t) (m : t) (c : t) = n * c < m * d
(* At most [limit] metres, when the distance is in millimetres over [u]. *)
let[@def] within (limit : t) (u : t) (n : t) (d : t) = n <= 1000Z * limit * u * (1000Z * limit * u) * d

(* The nearest whole number to the root of [n] / [d] is [r]. *)

let[@def] is_nearest_root (n : t) (d : t) (r : t) =
  0Z <= r && 4Z * n < (2Z * r + 1Z) * (2Z * r + 1Z) * d && (r = 0Z || (2Z * r - 1Z) * (2Z * r - 1Z) * d <= 4Z * n)
