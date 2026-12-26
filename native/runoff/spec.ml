(* Daily runoff by the curve number method. Specification.

   Rain, retention and runoff are in micrometres (1 mm = 1000). A day holds its
   rain, or -1 when that is missing. [times] and [over] are the product and the
   quotient, defined in [Arith]. *)
open Arith

type rain = int iarray

(* What the ground can hold. With 10 m it holds all rain that a day can have. *)
type retention = {s : int | 0 <= s && s <= 10_000_000}

type retentions = int iarray

(* The areas of the land units, all in one unit of area. *)
type parts = int iarray

(* {1 Input}  An array holds numbers from [low] to [high] in its first [n] places. *)

let[@def] rec between (l : int iarray) (low : int) (high : int) (n : int) =
  if 0 < n && n <= Iarray.length l then
    let j : {i : int | 0 <= i && i < Iarray.length l} = n - 1 in
    let v : int = Iarray.Refined.get l j in
    low <= v && v <= high && between l low high (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The number in place [i], and [other] for a number out of range or a place outside
   the array. The programs refuse an array with a number out of range. *)
let[@def] read (l : int iarray) (low : int) (high : int) (other : int) (i : int) =
  if 0 <= i && i < Iarray.length l then
    let j : {i : int | 0 <= i && i < Iarray.length l} = i in
    let v : int = Iarray.Refined.get l j in
    if low <= v && v <= high then v else other
  else other

(* {1 The rain before a day} *)

(* The rain of day [d]. A day outside the series is missing. *)
let[@def] at (rain : rain) (d : int) = read rain 0 2_000_000 (-1) d

let[@def] amount (r : int) = if r < 0 then 0 else r

let[@def] gap (r : int) = if r < 0 then 1 else 0

(* The rain of the five days before day [d], without the missing days. *)
let[@def] five (rain : rain) (d : int) =
  amount (at rain (d - 5)) + amount (at rain (d - 4)) + amount (at rain (d - 3))
  + amount (at rain (d - 2)) + amount (at rain (d - 1))

(* How many of these five days are missing. *)
let[@def] gaps (rain : rain) (d : int) =
  gap (at rain (d - 5)) + gap (at rain (d - 4)) + gap (at rain (d - 3))
  + gap (at rain (d - 2)) + gap (at rain (d - 1))

type wetness = Dry | Average | Wet

(* Up to 35 mm in five days is dry, up to 52.5 mm average. *)
let[@def] wetness (p5 : int) =
  if p5 <= 35_000 then Dry else if p5 <= 52_500 then Average else Wet

(* {1 Runoff} *)

(* Runoff of rain [p] on ground that holds [s]: (p - s/5)^2 / (p + 4s/5), and 0
   while the rain is at most s/5. Rounded down to a whole micrometre. *)
let[@def] scs (p : int) (s : int) =
  if 5 * p <= s then 0
  else over (times (5 * p - s) (5 * p - s)) (5 * (5 * p + 4 * s))

let[@def] retained (dry : int) (average : int) (wet : int) (w : wetness) =
  match w with Dry -> dry | Average -> average | Wet -> wet

(* Runoff of a land unit on day [d]. Missing when the rain of the day or of any of
   the five days before it is missing. *)
let[@def] unit_day (rain : rain) (dry : int) (average : int) (wet : int) (d : int) =
  if at rain d < 0 || gaps rain d > 0 then -1
  else scs (at rain d) (retained dry average wet (wetness (five rain d)))

(* {1 Watershed} *)

let[@def] held (s : retentions) (i : int) = read s 0 10_000_000 10_000_000 i

let[@def] part_at (a : parts) (i : int) = read a 0 2_000_000_000_000 0 i

(* The area of the first [n] units. *)
let[@def] rec area (a : parts) (n : int) =
  if 0 < n then area a (n - 1) + part_at a (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The runoff of the first [n] units under rain [p], each times its area. *)
let[@def] rec volume (s : retentions) (a : parts) (p : int) (n : int) =
  if 0 < n then volume s a p (n - 1) + times (scs p (held s (n - 1))) (part_at a (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The mean runoff of the units, weighted by area and rounded down. Missing when
   the units have no area. *)
let[@def] depth (s : retentions) (a : parts) (p : int) =
  if area a (Iarray.length a) <= 0 then -1
  else over (volume s a p (Iarray.length a)) (area a (Iarray.length a))

let[@def] depth_when (dry : retentions) (average : retentions) (wet : retentions)
    (a : parts) (p : int) (w : wetness) =
  match w with
  | Dry -> depth dry a p
  | Average -> depth average a p
  | Wet -> depth wet a p

(* Runoff of the watershed on day [d]. *)
let[@def] watershed_day (rain : rain) (dry : retentions) (average : retentions)
    (wet : retentions) (a : parts) (d : int) =
  if at rain d < 0 || gaps rain d > 0 then -1
  else depth_when dry average wet a (at rain d) (wetness (five rain d))

(* {1 Series} *)

(* The runoff of a unit on every day from [d] on. *)
let[@def] rec unit_days (rain : rain) (dry : int) (average : int) (wet : int) (d : int) =
  if 0 <= d && d < Iarray.length rain then
    unit_day rain dry average wet d :: unit_days rain dry average wet (d + 1)
  else []
[@@decreases let d : int = d in if 0 <= d && d < Iarray.length rain then Iarray.length rain - d else 0]

(* The runoff of the watershed on every day from [d] on. *)
let[@def] rec watershed_days (rain : rain) (dry : retentions) (average : retentions)
    (wet : retentions) (a : parts) (d : int) =
  if 0 <= d && d < Iarray.length rain then
    watershed_day rain dry average wet a d
    :: watershed_days rain dry average wet a (d + 1)
  else []
[@@decreases let d : int = d in if 0 <= d && d < Iarray.length rain then Iarray.length rain - d else 0]

(* {1 The table of retentions}

   Land covers: 0 trees, 1 grass, 2 shrub, 3 bare, 4 crops, 5 built, 6 flooded, 7 water.
   Soils: 0 to 3 for the groups A to D. Slope: rise over run times 10,000. *)

let[@def] known (cover : int) (soil : int) (slope : int) =
  0 <= cover && cover <= 7 && 0 <= soil && soil <= 3 && 0 <= slope

(* Bins of slope are 50 wide. The last has all slopes from 5,000. *)
let[@def] bin (slope : int) = if slope >= 5_000 then 100 else Int.Refined.div slope 50

(* The first of the three numbers for a cover, a soil and a bin. *)
let[@def] place (cover : int) (soil : int) (bin : int) = 3 * (101 * (4 * cover + soil) + bin)

(* Column 0 is for dry ground, 1 for average, 2 for wet. -1 when the table has no such
   number. Water and flooded land are not in the table. *)
let[@def] entry (table : int iarray) (water_runs_off : bool) (cover : int) (soil : int)
    (slope : int) (column : int) =
  if cover >= 6 then (if water_runs_off then 0 else 10_000_000)
  else read table 0 10_000_000 (-1) (place cover soil (bin slope) + column)
