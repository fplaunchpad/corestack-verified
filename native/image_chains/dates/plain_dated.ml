(* Section 3 of rule_9.md a second time. The years and the days are counted from the end of the file, windows and years are gone through one by one, and what the
   series has to be is said by the second statement of native/image_areas about the row that is put together here. *)
open File_spec
open Plain

(* {1 The numbers of the file}  1 is A, 2 is the length. What is left behind them is question 3 with two lists at its end: the years of the maps, and the days. *)

let[@def] left_over (b : file) : file = Cut (b, 3, count b - 3)
let[@def] kinds_ (b : file) : int = Plain_made.kinds (left_over b)
let[@def] shots (b : file) : int = Plain_groups.dates (Plain_made.core (left_over b))
let[@def] first_shot (b : file) : int = count b - shots b
let[@def] first_year (b : file) : int = first_shot b - kinds_ b

(* {1 The year of a day} *)

let[@def] is_long (y : Bigint.t) : bool = if Bigint.equal (Bigint.modulo y 100Z) 0Z then Bigint.equal (Bigint.modulo y 400Z) 0Z else Bigint.equal (Bigint.modulo y 4Z) 0Z
(* The year of day [d], when [first] is the first day of [y] and is not behind [d]. *)
let[@def] rec year_with (y : Bigint.t) (first : Bigint.t) (d : Bigint.t) : Bigint.t =
  let next = Bigint.add first (if is_long y then 366Z else 365Z) in if Bigint.( < ) d next || Bigint.( <= ) 2_199Z y then y else year_with (Bigint.add y 1Z) next d
[@@decreases if Bigint.( <= ) 2_199Z y then 0Z else Bigint.sub 2_199Z y]
(* The first day of the first window from [at] on whose last day is not before [d]. *)
let[@def] rec window_with (at : Bigint.t) (length : Bigint.t) (d : Bigint.t) : Bigint.t =
  if Bigint.( <= ) d (Bigint.add at length) || Bigint.( <= ) length 0Z then at else window_with (Bigint.add at length) length d
[@@decreases if Bigint.( <= ) d at then 0Z else Bigint.sub d at]
let[@def] crop_year (b : file) (t : int) : Bigint.t = year_with 1_970Z 0Z (window_with (whole b 1) (whole b 2) (whole b (first_shot b + t)))
(* Which map from [c] on is the first of year [y], and the number of maps when none is. *)
let[@def] rec first_of_year (b : file) (y : Bigint.t) (c : int) : int =
  if 0 <= c && c < kinds_ b then (if Bigint.equal (whole b (first_year b + c)) y then c else first_of_year b y (c + 1)) else kinds_ b
[@@decreases let c : int = c in let n : int = kinds_ b in if 0 <= c && c < n then n - c else 0]
let[@def] no_map (b : file) (t : int) : bool = first_of_year b (crop_year b t) 0 = kinds_ b

(* {1 What is wrong} *)

(* Among the first [n] maps one has a year outside the range, or the year of a map before it. *)
let[@def] rec wrong_year (b : file) (n : int) : bool =
  0 < n && (outside 1_970Z (whole b (first_year b + n - 1)) 2_199Z || first_of_year b (whole b (first_year b + n - 1)) 0 <> n - 1 || wrong_year b (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] wrong_date (b : file) : bool =
  outside 0Z (whole b 1) 84_005Z || outside 1Z (whole b 2) 366Z || wrong_year b (kinds_ b) || some_outside b (first_shot b) (shots b) (whole b 1) 84_005Z
let[@def] rec some_unmapped (b : file) (n : int) : bool = 0 < n && (no_map b (n - 1) || some_unmapped b (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The question about the series}  Each image names the map of its year. Where a date is wrong or a year has no map, any number that is a map would do, as the
   question is refused behind the reasons of the series, and it is 1. *)

let[@def] rec map_numbers (b : file) (wrong : bool) (t : int) : int list =
  if 0 <= t && t < shots b then (if wrong || no_map b t then 1 else first_of_year b (crop_year b t) 0 + 1) :: map_numbers b wrong (t + 1) else []
[@@decreases let t : int = t in let n : int = shots b in if 0 <= t && t < n then n - t else 0]
let[@def] asked (b : file) : file = Joined (Cut (b, 3, first_year b - 3), Given (map_numbers b (wrong_date b) 0))

let[@def] why (b : file) : Bigint.t =
  let r = left_over b in let q = Plain_made.core r in
  if count r < 13 || not (Bigint.equal (whole b 0) 5Z && Bigint.equal (whole r 0) 3Z && Bigint.equal (whole r 4) 1Z) then 1Z
  else if Plain_groups.wrong_count q || outside 1Z (whole r 1) 1_000Z || Bigint.( < ) 1_000_000_000Z (Bigint.mul (whole r 1) (whole q 1)) then 11Z
  else if count q < 9 + Plain_groups.sorts q then 2Z
  else if Plain_groups.wrong_list q (Plain_groups.sorts q) then 11Z
  else if not (Bigint.equal (Bigint.of_int (extent b)) (Bigint.mul 8Z (Bigint.add (Bigint.add 3Z (Plain_made.series_needs r)) (whole r 1)))) then 2Z
  else begin
    let series = Plain_made.series_reason (asked b) in
    if not (Bigint.equal series 0Z) then series else if wrong_date b then 20Z else if some_unmapped b (shots b) then 18Z else 0Z end

(* {1 The answer} *)

(* What is left of [a] behind the years of the images from [t] on, and [None] when one of them is wrong. *)
let[@def] rec years_told (b : file) (t : int) (a : Pixel_spec.field list) : Pixel_spec.field list option =
  if 0 <= t && t < shots b then (match a with f :: rest -> if is_number f (crop_year b t) then years_told b (t + 1) rest else None | [] -> None) else Some a
[@@decreases let t : int = t in let n : int = shots b in if 0 <= t && t < n then n - t else 0]
let[@def] answer_says (b : file) (a : Pixel_spec.field list) : bool =
  match a with
  | [] -> false
  | f :: rest -> is_number f (why b) && (if Bigint.equal (why b) 0Z then (match years_told b 0 rest with None -> false | Some series -> Plain_made.series_says (asked b) series) else (match rest with [] -> true | _ -> false))
let[@def] right (b : Number_spec.bytes) (a : Pixel_spec.field list) (o : int list) : bool = Text_plain.shows a o && answer_says (Stored b) a
