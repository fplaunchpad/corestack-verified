(* A slope against a limit, in whole numbers. Definition, and what it says of the real slope is proved in lean, about this text.

   With the latitude f, the cells s m high and s cos f m wide, x = east - west and y = north - south, the slope is at least the limit when
   (x / (s cos f))^2 + (y / s)^2 is at least top / under. With c = (cos f)^2 that is c K <= x^2 for K = top / under s^2 - y^2. The latitude is [n] / [m] degrees, so
   c = (1 + cos 2f) / 2, and bounds of it are worked out in units of 1 / 10^60. *)
open Bigint

let[@def] unit_60 (u : unit) : t = 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* Pi is between this and the next number, in units of 1 / 10^50. *)
let[@def] pi_50 (u : unit) : t = 314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_510Z
(* 90 degrees, times 10^50. *)
let[@def] right_angle (u : unit) : t = 9_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* (2f)^2. *)
let[@def] turn_squared (n : t) (m : t) : t = n * n * (pi_50 () * pi_50 ()) * unit_60 () / (m * m * (right_angle () * right_angle ()))
(* 1 - w / ((2 j + 1) (2 j + 2)) (1 - w / ((2 j + 3) (2 j + 4)) (1 - ...)), with [n] more terms. From j = 0 on it is the cosine whose square of the angle is [w]. *)
let[@def] rec cosine_sum (w : t) (j : t) (n : t) : t = if n <= 0Z then unit_60 () else unit_60 () - w * cosine_sum w (j + 1Z) (n - 1Z) / ((2Z * j + 1Z) * (2Z * j + 2Z) * unit_60 ())
[@@decreases if n <= 0Z then 0Z else n]

(* c is from [low_part] / [whole] to [high_part] / [whole]. The two are 1 / 10^40 apart. *)
let[@def] margin (u : unit) : t = 100_000_000_000_000_000_000Z
let[@def] whole (u : unit) : t = 2Z * unit_60 ()
let[@def] low_part (n : t) (m : t) : t = unit_60 () + cosine_sum (turn_squared n m) 0Z 30Z - margin ()
let[@def] high_part (n : t) (m : t) : t = unit_60 () + cosine_sum (turn_squared n m) 0Z 30Z + margin ()

(* K and x^2, both times [under] (1,000 [per])^2. *)
let[@def] room (y : t) (per : t) (degree : t) (top : t) (under : t) : t = top * (2Z * degree * (2Z * degree)) - y * y * (under * (1_000Z * per * (1_000Z * per)))
let[@def] across (x : t) (per : t) (under : t) : t = x * x * (under * (1_000Z * per * (1_000Z * per)))
(* The slope is at least the limit when c is [part] / [all]. *)
let[@def] reaches (part : t) (all : t) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) : bool = part * room y per degree top under <= across x per under * all
(* 1 when it is so for both bounds of c, 0 when it is for none, and 2 when they differ, so that nothing is decided. *)
let[@def] decided (n : t) (m : t) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) : t =
  if reaches (low_part n m) (whole ()) x y per degree top under then (if reaches (high_part n m) (whole ()) x y per degree top under then 1Z else 2Z)
  else if reaches (high_part n m) (whole ()) x y per degree top under then 2Z
  else 0Z
