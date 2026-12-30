(* Section 3 of rule_9.md: a series with class maps in which the date of an image says which map is its own. Definition.

   The numbers of the file: 5, A, length; then those of question 3 of native/image_areas from its 3 on, but without the map numbers at its end; then the year of
   each class map; then the day of each image. The answer is that of question 3 for a row in which the map numbers are worked out from the days. *)
open File_spec
open Pixel_spec
open Asked_spec
open Made_spec

(* {1 The numbers of the file} *)

let[@def] body (b : file) : file = Cut (b, 3, count b - 3)
(* How many numbers of the body question 3 has before its map numbers, and how many images there are. *)
let[@def] front (b : file) : int = 4 + names_start (body b)
let[@def] dates (b : file) : int = images (inner (body b))
let[@def] year_of (b : file) (c : int) : int = number b (3 + front b + c)
let[@def] day_of (b : file) (t : int) : int = number b (3 + front b + maps (body b) + t)

(* {1 From a day to a map} *)

(* The first day of the window of day [d]: windows begin [length] days apart from [a] on, and the last day of one is the first of the next, but belongs to the
   earlier one. *)
let[@def] begun (a : Bigint.t) (length : Bigint.t) (d : Bigint.t) : Bigint.t =
  if Bigint.( <= ) length 0Z || Bigint.( <= ) d a then a else Bigint.add a (Bigint.mul length (Bigint.div (Bigint.sub (Bigint.sub d a) 1Z) length))
let[@def] is_of_year (y : Bigint.t) (d : Bigint.t) : bool = Bigint.( <= ) (Window_spec.year_start y) d && Bigint.( < ) d (Window_spec.year_start (Bigint.add y 1Z))
(* The number of the first map from [c] on whose year has the day [d], counted from 1, and 0 when there is none. *)
let[@def] rec map_with (b : file) (d : Bigint.t) (c : int) : int =
  if 0 <= c && c < maps (body b) then (if is_of_year (big (year_of b c)) d then c + 1 else map_with b d (c + 1)) else 0
[@@decreases let c : int = c in let n : int = maps (body b) in if 0 <= c && c < n then n - c else 0]
let[@def] map_for (b : file) (t : int) : int = map_with b (begun (big (number b 1)) (big (number b 2)) (big (day_of b t))) 0

(* {1 What the dates have to be} *)

let[@def] rec has_year (b : file) (y : int) (c : int) : bool = if 0 < c then year_of b (c - 1) = y || has_year b y (c - 1) else false
[@@decreases let c : int = c in if 0 < c then c else 0]
(* The years of the first [c] maps are in the range, and all different. *)
let[@def] rec years_fine (b : file) (c : int) : bool =
  if 0 < c then fits (year_of b (c - 1)) 1_970 2_199 false && not (has_year b (year_of b (c - 1)) (c - 1)) && years_fine b (c - 1) else true
[@@decreases let c : int = c in if 0 < c then c else 0]
let[@def] dates_fine (b : file) : bool = fits (number b 1) 0 84_005 false && fits (number b 2) 1 366 false && years_fine b (maps (body b)) && all_fit b (3 + front b + maps (body b)) (dates b) (number b 1) 84_005 false

(* {1 The row for question 3}  An image without a map has the number 1 here, and the question is then refused. *)

let[@def] name_of (b : file) (fine : bool) (t : int) : int = if fine then (let c = map_for b t in if c = 0 then 1 else c) else 1
let[@def] rec names (b : file) (fine : bool) (t : int) : int list = if 0 <= t && t < dates b then name_of b fine t :: names b fine (t + 1) else []
[@@decreases let t : int = t in let n : int = dates b in if 0 <= t && t < n then n - t else 0]
let[@def] row (b : file) : file = Joined (Cut (b, 3, front b), Given (names b (dates_fine b) 0))

(* {1 Refusals and the answer}  2 and 11 to 19 are the reasons of question 3, 20 is Date, and 18 is Map: a day whose year has no class map. *)

let[@def] rec all_mapped (b : file) (t : int) : bool = if 0 < t then map_for b (t - 1) <> 0 && all_mapped b (t - 1) else true
[@@decreases let t : int = t in if 0 < t then t else 0]
let[@def] dated_refusal (b : file) : int =
  let q = body b in
  if not (13 <= count q && number q 0 = 3 && number q 4 = 1 && number b 0 = 5) then 1
  else if not (Series_laws.sized q) then series_refusal q
  else if extent b <> 8 * (3 + front b + maps q + dates b) then 2
  else begin let why = series_refusal (row b) in if why <> 0 then why else if not (dates_fine b) then 20 else if not (all_mapped b (dates b)) then 18 else 0 end
(* The year of the map of each image, and then the answer of question 3. *)
let[@def] rec years_from (b : file) (t : int) (rest : field list) : field list =
  if 0 <= t && t < dates b then Number (big (year_of b (map_for b t - 1))) :: years_from b (t + 1) rest else rest
[@@decreases let t : int = t in let n : int = dates b in if 0 <= t && t < n then n - t else 0]
let[@def] dated_fields (b : file) : field list = let why = dated_refusal b in if why <> 0 then [ Number (Bigint.of_int why) ] else Number 0Z :: years_from b 0 (series_fields (row b))
let[@def] output (b : Number_spec.bytes) : int list = Answer_spec.lines (dated_fields (Stored b))
