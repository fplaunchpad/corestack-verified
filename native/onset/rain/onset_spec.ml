(* The day on which the monsoon sets in, for each cell of a part of the rain grid: section 3 of the rule. Definition.

   Years count from 0 for 1981, days from 0 for 7 May to 116 for 31 August, rows and columns from 0 for the first of the part. *)
open Numbers
open Sums
open Common_spec

(* The first 16 numbers of the file: 3, and then these. Behind them stand [lines] lines of the table with 3 numbers each, [regions] regions,
   [marks] marks for India, the rain at the stations, and the rain of the cells. *)
type job = {
  years : int; season : int; row : int; col : int; down : int; across : int;
  regions : int; marks : int; lines : int;
  rain_years : int; rain_days : int; rain_cells : int;            (* lists of days, days in each, numbers in each of them *)
  station_years : int; station_days : int; stations : int }
let[@def] job_of (b : bytes) : job =
  { years = num b 1; season = num b 2; row = num b 3; col = num b 4; down = num b 5; across = num b 6; regions = num b 7; marks = num b 8; lines = num b 9;
    rain_years = num b 10; rain_days = num b 11; rain_cells = num b 12; station_years = num b 13; station_days = num b 14; stations = num b 15 }

let[@def] cells (j : job) = j.down * j.across
let[@def] regions_at (j : job) = 16 + 3 * j.lines
let[@def] marks_at (j : job) = regions_at j + j.regions
let[@def] stations_at (j : job) = marks_at j + j.marks
(* With 117 days of 12 stations for each year. *)
let[@def] rain_at (j : job) = stations_at j + 1_404 * j.years

module Size = struct
  open Bigint
  let[@def] wanted (j : job) =
    16Z + 3Z * of_int j.lines + of_int j.regions + of_int j.marks + of_int j.station_years * of_int j.station_days * of_int j.stations
    + of_int j.rain_years * of_int j.rain_days * of_int j.rain_cells
end
(* The numbers of the file are as many as its first 16 say. *)
let[@def] fits (b : bytes) (j : job) =
  16 <= count b && Int.Refined.rem (Iarray.length b) 8 = 0
  && 0 <= j.lines && 0 <= j.regions && 0 <= j.marks && 0 <= j.rain_years && 0 <= j.rain_days && 0 <= j.rain_cells && 0 <= j.station_years && 0 <= j.station_days && 0 <= j.stations
  && Bigint.equal (Bigint.of_int (count b)) (Size.wanted j)

(* {1 The Kerala day} *)

(* One day at the stations, whose first number is number [at] of the file. *)
type day = { file : bytes; at : int }
let[@def] is_heavy : day @ total immutable -> (int -> int) @ total = fun k i -> if 15_000 <= num k.file (k.at + i) then 1 else 0

type year = { b : bytes; j : job; y : int }
let[@def] wet_in_kerala : year @ total immutable -> (int -> bool) @ total = fun k d ->
  6 <= sum (is_heavy { file = k.b; at = stations_at k.j + 1_404 * k.y + 12 * d }) 0 12

(* The first day from [d] on that is wet and whose day before is wet, and 117 when there is none by day 116. *)
let[@def] rec first : (int -> bool) @ total -> int -> int = fun wet d ->
  if 1 <= d && d <= 116 then if wet (d - 1) && wet d then d else first wet (d + 1) else 117
[@@decreases let d : int = d in if 1 <= d && d <= 116 then 117 - d else 0]

let[@def] kerala (b : bytes) (j : job) (y : int) = first (wet_in_kerala { b; j; y }) 15

(* {1 The settings of a region} *)

type setting = { limit : int; speed : int; margin : int }   (* a [limit] of -1 is none *)
let[@def] setting (b : bytes) (g : int) : setting = { limit = num b (13 + 3 * g); speed = num b (14 + 3 * g); margin = num b (15 + 3 * g) }

(* {1 A wet day for a cell} *)

(* One row of the part: where its marks for India begin, and its rain of one day. *)
type strip = { in_file : bytes; marks_from : int; rain_from : int }
let[@def] is_heard : strip @ total immutable -> (int -> int) @ total = fun k c -> if num k.in_file (k.marks_from + c) = 1 then 1 else 0
(* Missing rain counts as 0. *)
let[@def] rain_heard : strip @ total immutable -> (int -> int) @ total = fun k c ->
  if num k.in_file (k.marks_from + c) = 1 then (let v = num k.in_file (k.rain_from + c) in if v = -1 then 0 else v) else 0

let[@def] strip (b : bytes) (j : job) (t : int) (r : int) : strip =
  { in_file = b; marks_from = marks_at j + r * j.across; rain_from = rain_at j + t * cells j + r * j.across }

(* The box around column [c]: 10 cells to each side, cut at the sides of the part. *)
type box = { of_file : bytes; of_job : job; image : int; from : int; upto : int }
let[@def] low_side (v : int) = larger 0 (v - 10)
let[@def] high_side (v : int) (n : int) = smaller n (v + 11)
let[@def] row_count : box @ total immutable -> (int -> int) @ total = fun k r -> sum (is_heard (strip k.of_file k.of_job k.image r)) k.from k.upto
let[@def] row_rain : box @ total immutable -> (int -> int) @ total = fun k r -> sum (rain_heard (strip k.of_file k.of_job k.image r)) k.from k.upto

(* A cell of the part in one year. *)
type spot = { f : bytes; q : job; year : int; r : int; c : int; least : int }
let[@def] box_of (k : spot) (d : int) : box = { of_file = k.f; of_job = k.q; image = 117 * k.year + d; from = low_side k.c; upto = high_side k.c k.q.across }
let[@def] counted (k : spot) (d : int) = sum (row_count (box_of k d)) (low_side k.r) (high_side k.r k.q.down)
let[@def] fallen (k : spot) (d : int) = sum (row_rain (box_of k d)) (low_side k.r) (high_side k.r k.q.down)
let[@def] is_wet : spot @ total immutable -> (int -> bool) @ total = fun k d -> let m = counted k d in 0 < m && k.least * m <= fallen k d

(* {1 The search}  Mark 1 is rain, 2 no test, 3 no rain. *)

type found = { day : int; mark : int }
let[@def] search (k : spot) (e : int) : found =
  if k.least = -1 then { day = smaller e 116; mark = 2 }
  else if 116 < e then { day = 116; mark = 3 }
  else let f = first (is_wet k) e in if f <= 116 then { day = f; mark = 1 } else { day = e; mark = 3 }

(* {1 The onset} *)

(* The whole days of the way north, rounded up. [row] is a row of the rain grid. *)
let[@def] way (row : int) (speed : int) = up (1_599 - 2 * row) (10 * speed)

(* The lags of the years from [y] up to and without [n]. *)
let[@def] rec lags (k : spot) (way : int) (y : int) (n : int) : int list =
  if 0 <= y && y < n then
    (let kd = kerala k.f k.q y in (search { k with year = y } (kd + way)).day - kd) :: lags k way (y + 1) n
  else []
[@@decreases let y : int = y in let n : int = n in if 0 <= y && y < n then n - y else 0]

let[@def] rec at_most (l : int list) (v : int) = match l with [] -> 0 | x :: later -> (if x <= v then 1 else 0) + at_most later v
(* The number at place [k] when the list is put in order, from 0 to 116: the first that [k] of them do not exceed. *)
let[@def] rec ranked (l : int list) (k : int) (v : int) = if 0 <= v && v < 116 then if k <= at_most l v then v else ranked l k (v + 1) else v
[@@decreases let v : int = v in if 0 <= v && v < 116 then 116 - v else 0]

(* Twice the median of [n] numbers, and 0 for none. *)
let[@def] twice_usual (l : int list) (n : int) = if n <= 0 then 0 else ranked l (Int.Refined.div (n + 1) 2) 0 + ranked l (Int.Refined.div (n + 2) 2) 0

type onset = { e : int; found : found }
let[@def] onset (b : bytes) (j : job) (s : setting) (n : int) (r : int) (c : int) : onset =
  let k = { f = b; q = j; year = n; r; c; least = s.limit } in
  let w = way (j.row + r) s.speed in
  let e = kerala b j n + larger w (up (twice_usual (lags k w 0 n) n - 2 * s.margin) 2) in
  { e; found = search k e }

(* {1 What is refused}  The first of these reasons that holds. *)

let[@def] cells_right (b : bytes) (j : job) = j.regions = cells j && j.marks = cells j
(* No cell from place [p] on is in India and has no region. *)
let[@def] rec marks_fit (b : bytes) (j : job) (p : int) (n : int) =
  if 0 <= p && p < n then
    let g = num b (regions_at j + p) in let m = num b (marks_at j + p) in
    0 <= g && g <= 7 && flag m && (m = 0 || g <> 0) && marks_fit b j (p + 1) n
  else true
[@@decreases let p : int = p in let n : int = n in if 0 <= p && p < n then n - p else 0]

let[@def] setting_right (s : setting) = (s.limit = -1 || (1 <= s.limit && s.limit <= 1_000_000)) && 1 <= s.speed && s.speed <= 40 && 0 <= s.margin && s.margin <= 60
let[@def] rec table_right (b : bytes) (g : int) = if 1 <= g && g <= 7 then setting_right (setting b g) && table_right b (g + 1) else true
[@@decreases let g : int = g in if 1 <= g && g <= 7 then 8 - g else 0]

let[@def] rec dates_right (b : bytes) (j : job) (y : int) (n : int) = if 0 <= y && y < n then kerala b j y <= 116 && dates_right b j (y + 1) n else true
[@@decreases let y : int = y in let n : int = n in if 0 <= y && y < n then n - y else 0]

let[@def] refused (b : bytes) (j : job) : int option =
  if not (fits b j) then Some 0
  else if not (1 <= j.years && j.years <= 120 && 1_981 <= j.season && j.season <= 1_980 + j.years) then Some 1
  else if not (on_grid j.row j.col j.down j.across) then Some 2
  else if not (cells_right b j && marks_fit b j 0 (cells j)) then Some 3
  else if not (j.lines = 7 && table_right b 1) then Some 4
  else if not (j.rain_years = j.years && j.rain_days = 117 && j.rain_cells = cells j && j.station_years = j.years && j.station_days = 117 && j.stations = 12) then Some 5
  else if not (all_in b (-1) 2_000_000 (stations_at j) (count b)) then Some 6
  else if not (dates_right b j 0 j.years) then Some 7
  else None

(* {1 The answer} *)

let[@def] week (d : int) = 19 + Int.Refined.div d 7
let[@def] big (l : int list) : line = match l with [a; b; c; d] -> Numbers [Bigint.of_int a; Bigint.of_int b; Bigint.of_int c; Bigint.of_int d] | [a; b] -> Numbers [Bigint.of_int a; Bigint.of_int b] | [a] -> Numbers [Bigint.of_int a] | _ -> Nothing

let[@def] cell_line (b : bytes) (j : job) (n : int) (r : int) (c : int) : line =
  let g = num b (regions_at j + (r * j.across + c)) in
  if g = 0 then Nothing else let o = onset b j (setting b g) n r c in big [o.e; o.found.day; week o.found.day; o.found.mark]

(* The cells from row [r] and column [c] on, each row from the west. *)
let[@def] rec row_lines (b : bytes) (j : job) (n : int) (r : int) (c : int) (rest : line list) : line list =
  if 0 <= c && c < j.across then cell_line b j n r c :: row_lines b j n r (c + 1) rest else rest
[@@decreases let c : int = c in let w : int = j.across in if 0 <= c && c < w then w - c else 0]
let[@def] rec all_lines (b : bytes) (j : job) (n : int) (r : int) : line list =
  if 0 <= r && r < j.down then row_lines b j n r 0 (all_lines b j n (r + 1)) else []
[@@decreases let r : int = r in let h : int = j.down in if 0 <= r && r < h then h - r else 0]

(* The Kerala day of the season, and a line for each cell. *)
let[@def] answer (b : bytes) : line list =
  let j = job_of b in
  match refused b j with
  | Some why -> [Refused why]
  | None -> let n = j.season - 1_981 in big [kerala b j n] :: all_lines b j n 0
