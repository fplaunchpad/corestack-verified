(* The area of a pixel in whole square centimetres, worked out in whole numbers without a bound.
   Definition. lean/translate.py writes these definitions in Lean, and lean/Ground.lean proves that
   [area] is the area on the ellipsoid, rounded.

   Latitudes and widths are whole numbers of a unit of which a degree has [d]. Division rounds down. *)
open Bigint

(* {1 Constants} *)

(* Angles, sines and areas of zones are kept in units of 1 / 2^80. *)
let[@def] scale (u : unit) = 1_208_925_819_614_629_174_706_176Z

(* Pi times 10^20, less than 1 too small. *)
let[@def] pi20 (u : unit) = 314_159_265_358_979_323_846Z
let[@def] ten20 (u : unit) = 100_000_000_000_000_000_000Z

(* WGS 84: the equatorial radius in centimetres. *)
let[@def] radius (u : unit) = 637_813_700Z

(* The flattening is 10^9 / 298257223563, and the squared eccentricity 2 f - f^2 is
   [e_above] / [e_below]. *)
let[@def] flat (u : unit) = 298_257_223_563Z
let[@def] e_above (u : unit) = 2_000_000_000Z * flat () - 1_000_000_000_000_000_000Z
let[@def] e_below (u : unit) = flat () * flat ()

(* {1 An edge of a row} *)

(* The latitude [v] as an angle. *)
let[@def] angle (d : t) (v : t) = v * pi20 () * scale () / (180Z * ten20 () * d)

(* The sine of the angle [x], by its series up to the power 27:
   x (1 - x^2 / (2 * 3) * (1 - x^2 / (4 * 5) * (1 - ... (1 - x^2 / (26 * 27))))). *)
let[@def] bracket (c : t) (xx : t) (y : t) = scale () - xx * y / (c * scale ())
let[@def] sine (x : t) =
  let xx = x * x / scale () in
  let y13 = bracket 702Z xx (scale ()) in
  let y12 = bracket 600Z xx y13 in
  let y11 = bracket 506Z xx y12 in
  let y10 = bracket 420Z xx y11 in
  let y9 = bracket 342Z xx y10 in
  let y8 = bracket 272Z xx y9 in
  let y7 = bracket 210Z xx y8 in
  let y6 = bracket 156Z xx y7 in
  let y5 = bracket 110Z xx y6 in
  let y4 = bracket 72Z xx y5 in
  let y3 = bracket 42Z xx y4 in
  let y2 = bracket 20Z xx y3 in
  let y1 = bracket 6Z xx y2 in
  x * y1 / scale ()

(* The area from the equator to the sine [s], for a width of 1 and a half axis of 1 to the poles. It is the
   sum of (k + 1) / (2 k + 1) * e^(2 k) * s^(2 k + 1) for k from 0 to 10. *)
let[@def] term (k : t) (u : t) (y : t) = (k + 1Z) * scale () / (2Z * k + 1Z) + u * y / scale ()
let[@def] zone (s : t) =
  let u = e_above () * s * s / (e_below () * scale ()) in
  let y10 = term 10Z u 0Z in
  let y9 = term 9Z u y10 in
  let y8 = term 8Z u y9 in
  let y7 = term 7Z u y8 in
  let y6 = term 6Z u y7 in
  let y5 = term 5Z u y6 in
  let y4 = term 4Z u y5 in
  let y3 = term 3Z u y4 in
  let y2 = term 2Z u y3 in
  let y1 = term 1Z u y2 in
  let y0 = term 0Z u y1 in
  s * y0 / scale ()

(* {1 A pixel}  It goes from the latitude [s] to the latitude [n] and is [w] wide. *)

(* The area is [above] / [below] square centimetres, and with the errors of all steps
   at most [slack] / [below], or w / d * 0.0002, more or less. *)
let[@def] above (d : t) (n : t) (s : t) (w : t) =
  w * pi20 () * radius () * radius () * (e_below () - e_above ()) * (zone (sine (angle d n)) - zone (sine (angle d s)))
let[@def] below (d : t) = 180Z * ten20 () * d * e_below () * scale ()
let[@def] slack (w : t) = 3_600_000_000_000_000_000Z * e_below () * scale () * w

(* The nearest whole number of square centimetres. *)
let[@def] area (d : t) (n : t) (s : t) (w : t) = (2Z * above d n s w + below d) / (2Z * below d)

(* No other whole number can be nearer: the errors do not reach the middle between two. *)
let[@def] sure (d : t) (n : t) (s : t) (w : t) =
  let r = (2Z * above d n s w + below d) mod (2Z * below d) in
  2Z * slack w <= r && r + 2Z * slack w <= 2Z * below d

(* A pixel between the poles, at most a degree wide. *)
let[@def] fits (d : t) (n : t) (s : t) (w : t) =
  0Z < d && - (90Z * d) <= s && s <= n && n <= 90Z * d && 0Z < w && w <= d
