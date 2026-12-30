(* Section 3 of rule_11.md for the grid `modis`: the row and the column of a place, counted between centres, and bounds of the column in whole numbers. Definition, and used by
   both statements. What it says of the real place is proved in lean, about this text.

   The longitude is x / under and the latitude y / under, in degrees. The column is C = 240 (180 + longitude cos latitude) - 1/2 and the row L = 240 (90 - latitude) - 1/2.
   L is a fraction. C is one when x or y is 0 and when the latitude is 60 degrees north or south. Else bounds of the cosine are worked out in units of 1 / 10^60. *)
open Bigint

type site = { x : t; y : t; under : t }

(* {1 The cosine} *)

let[@def] unit_60 (u : unit) : t = 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* Pi is between this and the next number, in units of 1 / 10^50. *)
let[@def] pi_50 (u : unit) : t = 314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_510Z
(* 180 degrees, times 10^50. *)
let[@def] half_turn (u : unit) : t = 18_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* The square of the latitude as an angle. *)
let[@def] angle_squared (y : t) (under : t) : t = y * y * (pi_50 () * pi_50 ()) * unit_60 () / (half_turn () * half_turn () * (under * under))
(* 1 - w / ((2 j + 1) (2 j + 2)) (1 - w / ((2 j + 3) (2 j + 4)) (1 - ...)), with [n] more terms. From j = 0 on it is the cosine whose square of the angle is [w]. *)
let[@def] rec cosine_sum (w : t) (j : t) (n : t) : t = if n <= 0Z then unit_60 () else unit_60 () - w * cosine_sum w (j + 1Z) (n - 1Z) / ((2Z * j + 1Z) * (2Z * j + 2Z) * unit_60 ())
[@@decreases if n <= 0Z then 0Z else n]
(* How far each bound is from the sum: 1 / 10^40. *)
let[@def] margin (u : unit) : t = 100_000_000_000_000_000_000Z
let[@def] is_sixty (y : t) (under : t) : bool = y = 60Z * under || y = 0Z - 60Z * under
(* The cosine is from [cosine_low] to [cosine_high]. For 0 and 60 degrees both are the cosine itself. *)
let[@def] cosine_low (y : t) (under : t) : t =
  if y = 0Z then unit_60 () else if is_sixty y under then unit_60 () / 2Z else cosine_sum (angle_squared y under) 0Z 30Z - margin ()
let[@def] cosine_high (y : t) (under : t) : t =
  if y = 0Z then unit_60 () else if is_sixty y under then unit_60 () / 2Z else cosine_sum (angle_squared y under) 0Z 30Z + margin ()

(* {1 The column}  C is from [column_low] / [column_whole] to [column_high] / [column_whole]. *)

let[@def] column_whole (p : site) : t = 2Z * p.under * unit_60 ()
let[@def] column_with (p : site) (cosine : t) : t = 480Z * (180Z * p.under * unit_60 () + p.x * cosine) - p.under * unit_60 ()
let[@def] column_low (p : site) : t = column_with p (if 0Z <= p.x then cosine_low p.y p.under else cosine_high p.y p.under)
let[@def] column_high (p : site) : t = column_with p (if 0Z <= p.x then cosine_high p.y p.under else cosine_low p.y p.under)
(* The left one of the two columns of cells, when it is decided. *)
let[@def] left_column (p : site) : t = column_low p / column_whole p
(* The bounds are apart, and a whole number lies between them or on one of them. *)
let[@def] is_open (p : site) : bool = column_low p < column_high p && (left_column p * column_whole p = column_low p || (left_column p + 1Z) * column_whole p <= column_high p)
(* The rest of C, for each bound, times [column_whole]. *)
let[@def] right_low (p : site) : t = column_low p - left_column p * column_whole p
let[@def] right_high (p : site) : t = column_high p - left_column p * column_whole p

(* {1 The row}  L is [row_part] / [row_whole]. *)

let[@def] row_whole (p : site) : t = 2Z * p.under
let[@def] row_part (p : site) : t = 480Z * (90Z * p.under - p.y) - p.under
let[@def] upper_row (p : site) : t = row_part p / row_whole p
let[@def] down_part (p : site) : t = row_part p - upper_row p * row_whole p

(* {1 The pixel between four cells} *)

(* The pixel is [right] / [whole] of the way from the left centres to the right ones, and [down] / [tall] of the way from the upper ones to the lower ones. *)
type way = { right : t; whole : t; down : t; tall : t }
let[@def] way_with (p : site) (right : t) : way = { right; whole = column_whole p; down = down_part p; tall = row_whole p }
(* It for the lower bound of the column, and for the upper one. *)
let[@def] low_way (p : site) : way = way_with p (right_low p)
let[@def] high_way (p : site) : way = way_with p (right_high p)
