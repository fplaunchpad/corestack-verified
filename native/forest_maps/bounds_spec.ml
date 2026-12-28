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

(* {1 The new grid}  What section 3 of the rule asks for with degrees, on these bounds. A new pixel is 25,000 mm wide and high, and its middle is
   half of that further. [last] is the number of source rows or columns, [k] a new one, and [v] is the source one that it takes, or -1 for none.
   The laws of maps_laws.ml end in these words, and lean/Bounds.lean begins with them. *)

let[@def] middle (k : t) = 25_000Z * k + 12_500Z

(* The source is on the map: between 60 degrees north and south, and not wider than the world. *)
let[@def] rows_lie (y0 : t) (dy : t) (last : t) = 0Z < dy && 1Z <= last && y0 <= 60_000_000_000_000_000Z && -60_000_000_000_000_000Z <= y0 - last * dy
let[@def] columns_lie (dx : t) (last : t) = 0Z < dx && 1Z <= last && last * dx <= 360_000_000_000_000_000Z

(* None when the middle may lie at or beyond the last side. Else it lies before that for certain, not before the near side of [v] for certain, and
   maybe before the far side of [v]. *)
let[@def] row_is (y0 : t) (dy : t) (last : t) (k : t) (v : t) =
  (v = -1Z && down_low y0 dy last <= middle k * down_parts ())
  || (0Z <= v && v < last && middle k * down_parts () < down_low y0 dy last
      && down_high y0 dy v <= middle k * down_parts () && middle k * down_parts () < down_high y0 dy (v + 1Z))
let[@def] column_is (dx : t) (last : t) (k : t) (v : t) =
  (v = -1Z && across_low dx last <= middle k * across_parts ())
  || (0Z <= v && v < last && middle k * across_parts () < across_low dx last
      && across_high dx v <= middle k * across_parts () && middle k * across_parts () < across_high dx (v + 1Z))
(* The bounds leave no other number. *)
let[@def] row_sure (y0 : t) (dy : t) (last : t) (k : t) (v : t) =
  (v = -1Z && down_high y0 dy last <= middle k * down_parts ()) || (0Z <= v && middle k * down_parts () < down_low y0 dy (v + 1Z))
let[@def] column_sure (dx : t) (last : t) (k : t) (v : t) =
  (v = -1Z && across_high dx last <= middle k * across_parts ()) || (0Z <= v && middle k * across_parts () < across_low dx (v + 1Z))

(* [n] new rows or columns are as many as the lower bound needs, and at least one. It is sure when they are enough for the upper one. *)
let[@def] rows_are (y0 : t) (dy : t) (last : t) (n : t) =
  1Z <= n && down_low y0 dy last <= n * (25_000Z * down_parts ()) && (n = 1Z || (n - 1Z) * (25_000Z * down_parts ()) < down_low y0 dy last)
let[@def] columns_are (dx : t) (last : t) (n : t) =
  1Z <= n && across_low dx last <= n * (25_000Z * across_parts ()) && (n = 1Z || (n - 1Z) * (25_000Z * across_parts ()) < across_low dx last)
let[@def] rows_sure (y0 : t) (dy : t) (last : t) (n : t) = down_high y0 dy last <= n * (25_000Z * down_parts ())
let[@def] columns_sure (dx : t) (last : t) (n : t) = across_high dx last <= n * (25_000Z * across_parts ())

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

(* The root is that of a sum of two squares of slopes that heights and sizes in their ranges can have. *)
let[@def] slope_fits (n : t) (d : t) = 0Z <= n && 0Z < d && n <= 300_000_000Z * d
(* [s] is the slope in thousandths of a degree: for certain at least [s] - 1/2, and not for certain [s] + 1/2 or more. No slope is as steep as the
   last number and a half. *)
let[@def] slope_is (s : t) (n : t) (d : t) =
  0Z <= s && s <= 89_999Z && (s = 0Z || reaches (s - 1Z) n d) && (s = 89_999Z || not (reaches s n d))
(* It is below [s] + 1/2 for certain. *)
let[@def] slope_sure (s : t) (n : t) (d : t) = misses s n d
