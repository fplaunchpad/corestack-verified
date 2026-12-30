(* A slope against a limit, in whole numbers. Definition, and what it says of the real slope is proved in lean, about this text.

   With the latitude f, the cells s m high and s cos f m wide, x = east - west and y = north - south, the slope is at least the limit when
   (x / (s cos f))^2 + (y / s)^2 is at least top / under. With c = (cos f)^2 that is c K <= x^2 for K = top / under s^2 - y^2. For the latitudes 0, 30, 45 and 60 degrees,
   north or south, c is a fraction. For any other it is (1 + cos 2f) / 2, and bounds of it are worked out in units of 1 / 10^60. *)
open Bigint

let[@def] unit_60 (u : unit) : t = 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* Pi is between this and the next number, in units of 1 / 10^50. *)
let[@def] pi_50 (u : unit) : t = 314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_510Z
(* 90 degrees in billionths of a degree, times 10^50. *)
let[@def] right_angle (u : unit) : t = 9_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* (2f)^2 for a latitude in billionths of a degree. *)
let[@def] turn_squared (latitude : t) : t = latitude * latitude * (pi_50 () * pi_50 ()) * unit_60 () / (right_angle () * right_angle ())
(* 1 - w / ((2 j + 1) (2 j + 2)) (1 - w / ((2 j + 3) (2 j + 4)) (1 - ...)), with [n] more terms. From j = 0 on it is the cosine whose square of the angle is [w]. *)
let[@def] rec cosine_sum (w : t) (j : t) (n : t) : t = if n <= 0Z then unit_60 () else unit_60 () - w * cosine_sum w (j + 1Z) (n - 1Z) / ((2Z * j + 1Z) * (2Z * j + 2Z) * unit_60 ())
[@@decreases if n <= 0Z then 0Z else n]

(* Four times c for the latitudes with a fraction, and 0 for any other. *)
let[@def] fourths (latitude : t) : t =
  if latitude = 0Z then 4Z
  else if latitude * latitude = 900_000_000_000_000_000_000Z then 3Z
  else if latitude * latitude = 2_025_000_000_000_000_000_000Z then 2Z
  else if latitude * latitude = 3_600_000_000_000_000_000_000Z then 1Z
  else 0Z
(* c is from [low_part] / [whole] to [high_part] / [whole]. The two are 2 / 10^40 of a unit apart, or the same for a fraction. *)
let[@def] margin (u : unit) : t = 100_000_000_000_000_000_000Z
let[@def] whole (latitude : t) : t = if fourths latitude = 0Z then 2Z * unit_60 () else 4Z
let[@def] low_part (latitude : t) : t = if fourths latitude = 0Z then unit_60 () + cosine_sum (turn_squared latitude) 0Z 30Z - margin () else fourths latitude
let[@def] high_part (latitude : t) : t = if fourths latitude = 0Z then unit_60 () + cosine_sum (turn_squared latitude) 0Z 30Z + margin () else fourths latitude

(* K and x^2, both times [under] (1,000 [per])^2. *)
let[@def] room (y : t) (per : t) (degree : t) (top : t) (under : t) : t = top * (2Z * degree * (2Z * degree)) - y * y * (under * (1_000Z * per * (1_000Z * per)))
let[@def] across (x : t) (per : t) (under : t) : t = x * x * (under * (1_000Z * per * (1_000Z * per)))
(* The slope is at least the limit when c is [part] / [all]. *)
let[@def] reaches (part : t) (all : t) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) : bool = part * room y per degree top under <= across x per under * all
(* 1 when it is so for both bounds of c, 0 when it is for none, and 2 when they differ, so that nothing is decided. *)
let[@def] decided (latitude : t) (x : t) (y : t) (per : t) (degree : t) (top : t) (under : t) : t =
  if reaches (low_part latitude) (whole latitude) x y per degree top under then (if reaches (high_part latitude) (whole latitude) x y per degree top under then 1Z else 2Z)
  else if reaches (high_part latitude) (whole latitude) x y per degree top under then 2Z
  else 0Z
