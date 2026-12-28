(* Bounds for the lengths of the projection and for the tangents of half steps, in whole numbers without a bound.
   Definition. lean/Bounds.lean proves what is said here of the real numbers.

   angle, sine, zone, scale and ten20 are those of ../ground/ground_spec.ml. *)
open Bigint
open Ground_spec

(* {1 The projection}  Positions are in units of 1 / 10^15 of a degree, and lengths in parts of a mm. *)

let[@def] degree (u : unit) = 1_000_000_000_000_000Z

(* The width of a degree of longitude, a k pi / 180, in units of 1 / 10^10 mm. It is less than 1 above this. *)
let[@def] ten10 (u : unit) = 10_000_000_000Z
let[@def] wide_unit (u : unit) = 964_862_802_508_965_122Z
(* What a (1 - e^2) / k is, in units of 1 / 10^20 mm. It is less than 1 above this. *)
let[@def] north_unit (u : unit) = 730_941_101_711_052_250_054_019_562_244Z

(* From the west side to the west side of column [n], when a pixel is [dx] wide. In parts of a mm of which there are [across_parts]. *)
let[@def] across_parts (u : unit) = degree () * ten10 ()
let[@def] across_low (dx : t) (n : t) = n * dx * wide_unit ()
let[@def] across_high (dx : t) (n : t) = n * dx * (wide_unit () + 1Z)

(* The place of the latitude [v] on the new map, in units of a (1 - e^2) / k / 2^80. *)
let[@def] place (v : t) = zone (sine (angle (degree ()) v))

(* From the north side [y0] to the north side of row [n], when a pixel is [dy] high. In parts of a mm of which there are [down_parts]. *)
let[@def] down_parts (u : unit) = ten20 () * scale ()
let[@def] down_error (u : unit) = 13_000Z * (north_unit () + 1Z) + 3Z * scale ()
let[@def] down_low (y0 : t) (dy : t) (n : t) = north_unit () * (place y0 - place (y0 - n * dy)) - down_error ()
let[@def] down_high (y0 : t) (dy : t) (n : t) = north_unit () * (place y0 - place (y0 - n * dy)) + down_error ()

(* {1 The slope}  The angle [s] and a half, in thousandths of a degree. Its sine and its cosine are in units of 1 / 2^80. *)

let[@def] wave_error (u : unit) = 6_100Z
let[@def] rise (s : t) = sine (angle 2000Z (2Z * s + 1Z))
let[@def] run (s : t) = sine (angle 2000Z (179_999Z - 2Z * s))
(* Bounds of the two squares. *)
let[@def] rise_low (s : t) = (rise s - wave_error ()) * (rise s - wave_error ())
let[@def] rise_high (s : t) = (rise s + wave_error ()) * (rise s + wave_error ())
let[@def] run_low (s : t) = (run s - wave_error ()) * (run s - wave_error ())
let[@def] run_high (s : t) = (run s + wave_error ()) * (run s + wave_error ())

(* The root of n / d is at least the tangent, for certain. *)
let[@def] reaches (s : t) (n : t) (d : t) = d * rise_high s <= n * run_low s
(* It is below the tangent, for certain. *)
let[@def] misses (s : t) (n : t) (d : t) = n * run_high s < d * rise_low s
