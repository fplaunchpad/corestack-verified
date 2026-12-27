(* The onset of the monsoon in a watershed, from daily rain. Definition, after rule.md.

   Years count from 0 for 1981. Days count from 0 for 7 May, the first day of standard week 19, to 116 for 31 August,
   in every year. Rows and columns are those of the rain grid, from 50 degrees north and 180 degrees west. *)
open Values
open Indices_spec

type input = {
  row : int; col : int;           (* the first row and column of the rain cells that a pixel can have *)
  down : int; across : int;       (* how many rows and columns of them *)
  rain : images;                  (* an image a day, in micrometres. It has 10 cells more on each side *)
  stations : images;              (* the same days at the 12 stations of Kerala *)
  rain_days : int iarray;         (* for each image of [rain] the day named for it: 1,000 times the year and the day of the year *)
  station_days : int iarray;      (* the same for [stations] *)
  last : int;                     (* the last year of both *)
  first_season : int;             (* the seasons are those from this year to the last *)
  cells : int iarray;             (* for each pixel of the watershed the place of its rain cell, row by row *)
}

(* {1 Rain} *)

let[@def] image (y : int) (d : int) = 117 * y + d

(* The rain of a cell of the grid in image [k]. *)
let[@def] cell_rain (i : input) (k : int) (r : int) (c : int) =
  read i.rain k ((i.across + 20) * (r - (i.row - 10)) + (c - (i.col - 10)))

(* The rain of the first [n] cells from 10 cells west of [c] on, and that of the first [n] such rows from 10 rows north of [r]
   on. With 21 this is the box around the cell. *)
let[@def] rec rain_across (i : input) (k : int) (r : int) (c : int) (n : int) =
  if 0 < n then rain_across i k r c (n - 1) + cell_rain i k r (c - 10 + (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec rain_down (i : input) (k : int) (r : int) (c : int) (n : int) =
  if 0 < n then rain_down i k r c (n - 1) + rain_across i k (r - 10 + (n - 1)) c 21 else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The stations with 15 mm or more. *)
let[@def] rec wet_stations (i : input) (k : int) (n : int) =
  if 0 < n then wet_stations i k (n - 1) + (if 15_000 <= read i.stations k (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

type where = Kerala | Cell of int * int

(* A day is wet in Kerala with 6 stations, and in a cell when the mean over its 441 cells is 0.5 mm or more. *)
let[@def] is_wet (i : input) (w : where) (y : int) (d : int) =
  match w with
  | Kerala -> 6 <= wet_stations i (image y d) 12
  | Cell (r, c) -> 220_500 <= rain_down i (image y d) r c 21

(* {1 The second of the first two days in a row} *)

let[@def] pair (i : input) (w : where) (y : int) (d : int) = 1 <= d && is_wet i w y (d - 1) && is_wet i w y d

(* The first day from [d] on that is the second of two wet days in a row, 117 when there is none by 31 August. *)
let[@def] rec first (i : input) (w : where) (y : int) (d : int) =
  if 0 <= d && d <= 116 then if pair i w y d then d else first i w y (d + 1) else 117
[@@decreases let d : int = d in if 0 <= d && d <= 116 then 117 - d else 0]

(* The Kerala date. Day 15 is 22 May. *)
let[@def] kerala (i : input) (y : int) = first i Kerala y 15

(* {1 The onset of a cell} *)

(* a / b rounded up, and 0 when it is negative. *)
let[@def] up (a : int) (b : int) = if a <= 0 || b <= 0 then 0 else Int.Refined.div (a + b - 1) b

(* The latitude of the centre of a row, in fortieths of a degree, and the days that the monsoon needs from 10 degrees
   north to there, at half a degree a day. *)
let[@def] latitude (r : int) = 2_000 - (2 * r + 1)
let[@def] travel (r : int) = up (latitude r - 400) 20

(* The onset, and whether it is only the earliest day, because no rain came. *)
type found = { at : int; dry : bool }

let[@def] from (i : input) (y : int) (r : int) (c : int) (earliest : int) : found =
  if 116 < earliest then { at = 116; dry = true }
  else
    let f : int = first i (Cell (r, c)) y earliest in
    if f <= 116 then { at = f; dry = false } else { at = earliest; dry = true }

(* The days from the Kerala date to the onset, without the usual lag. *)
let[@def] lag (i : input) (r : int) (c : int) (y : int) = (from i y r c (kerala i y + travel r)).at - kerala i y

(* Of the first [n] years, those with a lag of at most [v]. *)
let[@def] rec lags_to (i : input) (r : int) (c : int) (v : int) (n : int) =
  if 0 < n then lags_to i r c v (n - 1) + (if lag i r c (n - 1) <= v then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The lag in place [k] when the lags of the first [n] years are put in order: the lowest that [k] of them do not
   exceed. No lag is over 116. *)
let[@def] rec ranked (i : input) (r : int) (c : int) (n : int) (k : int) (v : int) =
  if 0 <= v && v < 116 then if k <= lags_to i r c v n then v else ranked i r c n k (v + 1) else v
[@@decreases let v : int = v in if 0 <= v && v < 116 then 116 - v else 0]

(* Twice the median: the sum of the two in the middle, which are one for an odd number. *)
let[@def] halved (n : int) = Int.Refined.div n 2
let[@def] twice_usual (i : input) (r : int) (c : int) (n : int) =
  ranked i r c n (halved (n + 1)) 0 + ranked i r c n (halved (n + 2)) 0

(* The onset in year [y]: from the Kerala date and the travel, or the usual lag less 5 days, on. *)
let[@def] onset (i : input) (r : int) (c : int) (y : int) : found =
  from i y r c (kerala i y + larger (travel r) (up (twice_usual i r c y - 10) 2))

(* {1 The onset of the watershed} *)

(* The row and column of place [v] when each row has [across] cells. *)
let[@def] row_in (across : int) (v : int) = if 0 < across then Int.Refined.div v across else 0
let[@def] col_in (across : int) (v : int) = if 0 < across then Int.Refined.rem v across else 0
let[@def] pixel_row (i : input) (p : int) = i.row + row_in i.across (item i.cells p)
let[@def] pixel_col (i : input) (p : int) = i.col + col_in i.across (item i.cells p)
let[@def] of_pixel (i : input) (y : int) (p : int) = onset i (pixel_row i p) (pixel_col i p) y

(* Of the first [n] pixels: those with onset by day [v], those on that day, those of them without rain, and all without. *)
type tally = { by : int; on : int; on_dry : int; dry_all : int }
let[@def] rec tally (i : input) (y : int) (v : int) (n : int) : tally =
  if 0 < n then
    let t : tally = tally i y v (n - 1) in
    let f : found = of_pixel i y (n - 1) in
    { by = t.by + (if f.at <= v then 1 else 0); on = t.on + (if f.at = v then 1 else 0);
      on_dry = t.on_dry + (if f.at = v && f.dry then 1 else 0); dry_all = t.dry_all + (if f.dry then 1 else 0) }
  else { by = 0; on = 0; on_dry = 0; dry_all = 0 }
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first day by which half of the pixels have their onset. *)
let[@def] rec half (i : input) (y : int) (v : int) =
  if 0 <= v && v < 116 then if Iarray.length i.cells <= 2 * (tally i y v (Iarray.length i.cells)).by then v else half i y (v +
      1) else v
[@@decreases let v : int = v in if 0 <= v && v < 116 then 116 - v else 0]

(* Whether the day of the watershed is one of rain, or only the earliest day of the pixels that have it, or both. It speaks of the
   pixels with their onset on that day. Pixels without rain that have an earlier day count towards the half too, so that they can
   bring the day forward also when the mark is [Rain]. *)
type mark = Rain | Rain_and_fallback | Fallback

(* [kerala_day] and [day] are days of the year from 1. [on] pixels have their onset on [day], [on_dry] of them without
   rain, and [dry] pixels in all have no rain. *)
type season = { year : int; kerala_day : int; day : int; week : int; mark : mark; on : int; on_dry : int; dry : int }

let[@def] day_of_year (year : int) (d : int) = 127 + leap_day year + d
let[@def] week_of (d : int) = 19 + Int.Refined.div d 7
let[@def] mark_of (on : int) (on_dry : int) = if on_dry = 0 then Rain else if on_dry = on then Fallback else Rain_and_fallback

let[@def] season (i : input) (y : int) : season =
  let v : int = half i y 0 in
  let t : tally = tally i y v (Iarray.length i.cells) in
  { year = 1981 + y; kerala_day = day_of_year (1981 + y) (kerala i y); day = day_of_year (1981 + y) v; week = week_of v;
    mark = mark_of t.on t.on_dry; on = t.on; on_dry = t.on_dry; dry = t.dry_all }

(* {1 What is refused} *)

type condition =
  | Years      (* at least one season, after 1981, and none after 2100 *)
  | Place      (* the rain cells have a size, and lie on the earth with 10 cells on each side. Its last row is 2,799 *)
  | Images     (* a rain image and the stations for each day of each year from 1981 on *)
  | Dates      (* both records name the right day for each image *)
  | Values     (* each of them with a number from 0 to 2 m for every cell and station: none is missing *)
  | Pixels     (* 1 to 100,000 pixels, each with one of the rain cells *)
  | Kerala_date(* each year has one *)

let[@def] year_count (i : input) = i.last - 1980
let[@def] width (i : input) = i.across + 20
let[@def] height (i : input) = i.down + 20

(* The length of image [k], -1 when there is no such image, and whether all its numbers from [n] down are rain. *)
let[@def] length_of (x : images) (k : int) =
  if 0 <= k && k < Iarray.length x then let j : {j : int | 0 <= j && j < Iarray.length x} = k in Iarray.length
      (Iarray.Refined.get x j)
  else -1
let[@def] rec all_rain (x : images) (k : int) (n : int) =
  if 0 < n then 0 <= read x k (n - 1) && read x k (n - 1) <= 2_000_000 && all_rain x k (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first [n] images have [size] numbers, or are full of rain. *)
let[@def] rec all_long (x : images) (size : int) (n : int) =
  if 0 < n then length_of x (n - 1) = size && all_long x size (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec full (x : images) (size : int) (n : int) =
  if 0 < n then all_rain x (n - 1) size && full x size (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first [n] numbers are places in [down] rows of [across] cells. *)
let[@def] rec all_cells (a : int iarray) (across : int) (down : int) (n : int) =
  if 0 < n then 0 <= item a (n - 1) && row_in across (item a (n - 1)) < down && all_cells a across down (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first [n] numbers are the days of the images. *)
let[@def] name_of (k : int) = let y : int = 1981 + Int.Refined.div k 117 in 1_000 * y + day_of_year y (Int.Refined.rem k 117)
let[@def] rec dated (a : int iarray) (n : int) =
  if 0 < n then n <= Iarray.length a && item a (n - 1) = name_of (n - 1) && dated a (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec kerala_dates (i : input) (n : int) = if 0 < n then kerala i (n - 1) <= 116 && kerala_dates i (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] satisfies (i : input) (c : condition) =
  match c with
  | Years -> 1981 < i.first_season && i.first_season <= i.last && i.last <= 2100
  | Place -> 10 <= i.row && 1 <= i.down && i.down <= 1_000 && i.row <= 2_790 - i.down && 10 <= i.col && 1 <= i.across && i.across
      <= 1_000
    && i.col <= 7_190 - i.across
  | Images -> Iarray.length i.rain = 117 * year_count i && Iarray.length i.stations = 117 * year_count i
    && all_long i.rain (width i * height i) (Iarray.length i.rain) && all_long i.stations 12 (Iarray.length i.stations)
  | Dates -> dated i.rain_days (117 * year_count i) && dated i.station_days (117 * year_count i)
  | Values -> full i.rain (width i * height i) (Iarray.length i.rain) && full i.stations 12 (Iarray.length i.stations)
  | Pixels -> 1 <= Iarray.length i.cells && Iarray.length i.cells <= 100_000
    && all_cells i.cells i.across i.down (Iarray.length i.cells)
  | Kerala_date -> kerala_dates i (year_count i)

let[@def] good (i : input) =
  satisfies i Years && satisfies i Place && satisfies i Images && satisfies i Dates && satisfies i Values && satisfies i Pixels
      && satisfies i
      Kerala_date

(* {1 The answer} *)

let[@def] same (a : season) (b : season) =
  a.year = b.year && a.kerala_day = b.kerala_day && a.day = b.day && a.week = b.week && a.on = b.on && a.on_dry = b.on_dry
  && a.dry = b.dry
  && (match a.mark, b.mark with Rain, Rain | Rain_and_fallback, Rain_and_fallback | Fallback, Fallback -> true | _ -> false)

(* The list has the seasons from year [y] to the last, one for each year, and no more. *)
let[@def] rec seasons (i : input) (y : int) (l : season list) =
  match l with [] -> y = year_count i | s :: rest -> y < year_count i && same s (season i y) && seasons i (y + 1) rest

type answer = Refused of condition | Onsets of season list

(* A refusal names a condition that does not hold. *)
let[@def] right (i : input) (a : answer) =
  match a with
  | Refused c -> not (satisfies i c)
  | Onsets l -> good i && seasons i (i.first_season - 1981) l
