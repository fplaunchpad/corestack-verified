(* Bounds for the direction in which a pixel faces, in whole numbers without a bound. Definition. lean/Bounds.lean proves what is said here of
   the angle itself.

   angle and sine are those of ../ground/ground_spec.ml: the first is the angle of v / 2000 degrees, and both have the unit 1 / 2^80. *)
open Bigint
open Ground_spec

(* {1 A quarter turn}  A direction in it has the way [n] across and the way [d] along the side where the quarter begins, 0 <= n and 0 < d. The
   angle from this side is counted in thousandths of a degree. *)

(* The sine and the cosine of the angle [s] and a half, and how far each can be off. *)
let[@def] rise (s : t) = sine (angle 2000Z (2Z * s + 1Z))
let[@def] run (s : t) = sine (angle 2000Z (179_999Z - 2Z * s))
let[@def] wave_error (u : unit) = 6_100Z

(* The direction lies at the angle [s] and a half or beyond it, for certain. *)
let[@def] reaches (s : t) (n : t) (d : t) = d * (rise s + wave_error ()) <= n * (run s - wave_error ())
(* It lies before it, for certain. *)
let[@def] misses (s : t) (n : t) (d : t) = n * (run s + wave_error ()) < d * (rise s - wave_error ())

(* [s] is the angle: for certain at least [s] - 1/2, and not for certain [s] + 1/2 or more. *)
let[@def] quarter_is (s : t) (n : t) (d : t) = 0Z <= s && s <= 90_000Z && (s = 0Z || reaches (s - 1Z) n d) && (s = 90_000Z || not (reaches s n d))
(* It is below [s] + 1/2 for certain. The quarter ends at 90,000. *)
let[@def] quarter_sure (s : t) (n : t) (d : t) = s = 90_000Z || misses s n d

(* {1 The four quarters}  The direction goes [x] to the east and [y] to the north, not both 0, and [a] is the angle from north, clockwise. The
   quarters begin in the north, the east, the south and the west. A full turn is given as 0. *)

let[@def] from_north (a : t) (x : t) (y : t) = 0Z <= x && 0Z < y && quarter_is a x y
let[@def] from_east (a : t) (x : t) (y : t) = 0Z < x && y <= 0Z && quarter_is (a - 90_000Z) (0Z - y) x
let[@def] from_south (a : t) (x : t) (y : t) = x <= 0Z && y < 0Z && quarter_is (a - 180_000Z) (0Z - x) (0Z - y)
let[@def] from_west (a : t) (x : t) (y : t) = x < 0Z && 0Z <= y && a < 360_000Z && quarter_is (a - 270_000Z) y (0Z - x)
let[@def] full_turn (a : t) (x : t) (y : t) = x < 0Z && 0Z <= y && a = 0Z && quarter_is 90_000Z y (0Z - x)
let[@def] aspect_is (a : t) (x : t) (y : t) = from_north a x y || (from_east a x y || (from_south a x y || (from_west a x y || full_turn a x y)))

let[@def] north_sure (a : t) (x : t) (y : t) = 0Z <= x && 0Z < y && quarter_sure a x y
let[@def] east_sure (a : t) (x : t) (y : t) = 0Z < x && y <= 0Z && quarter_sure (a - 90_000Z) (0Z - y) x
let[@def] south_sure (a : t) (x : t) (y : t) = x <= 0Z && y < 0Z && quarter_sure (a - 180_000Z) (0Z - x) (0Z - y)
let[@def] west_sure (a : t) (x : t) (y : t) = x < 0Z && 0Z <= y && (a = 0Z || quarter_sure (a - 270_000Z) y (0Z - x))
let[@def] aspect_sure (a : t) (x : t) (y : t) = north_sure a x y || (east_sure a x y || (south_sure a x y || west_sure a x y))
