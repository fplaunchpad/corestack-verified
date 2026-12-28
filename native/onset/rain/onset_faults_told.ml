(* What is refused of a file for the onset a second time. A fault names one thing that is wrong. An accepted file has none, a refused one has one of the kind
   that is said, and none of a kind that comes before it. *)
open Numbers
open Common_spec
open Onset_spec
open Common_told

type fault =
  | Rest                (* fewer than 16 numbers, or bytes behind the last one *)
  | Below of int        (* number 7 to 15 says how many things there are, and is below 0 *)
  | Size                (* the file does not have as many numbers as these say *)
  | Year_number         (* number 1 is not from 1 to 120 *)
  | Season              (* number 2 is not one of these years, which begin with 1981 *)
  | Part                (* the part of the grid has no cell, more than 1,000 rows or columns, or is not all on the grid *)
  | Region_number | Mark_number        (* number 7 or 8 is not that of the cells *)
  | Region of int | Mark of int        (* the region of this cell is not from 0 to 7, or its mark is not 0 or 1 *)
  | Alone of int        (* this cell is in India and has no region *)
  | Lines               (* number 9 is not 7 *)
  | Limit of int | Speed of int | Margin of int    (* of this region *)
  | Shape of int        (* number 10 to 15 is another one than the years, 117 days, the cells, the years, 117 days and 12 stations *)
  | Rain of int         (* this number of the file is a rain below -1 or above 2,000,000 *)
  | No_day of int       (* this year has no Kerala day *)

(* What number [k] of the file has to be, for 10 to 15. *)
let[@def] shape (b : bytes) (k : int) = if k = 10 || k = 13 then num b 1 else if k = 11 || k = 14 then 117 else if k = 12 then num b 7 else 12
(* The place of the first region, mark and rain. *)
let[@def] at_regions (b : bytes) = 16 + 3 * num b 9
let[@def] at_marks (b : bytes) = at_regions b + num b 7
let[@def] at_rain (b : bytes) = at_marks b + num b 8
let[@def] is_part (b : bytes) = let down = num b 5 in let across = num b 6 in
  1 <= down && down <= 1_000 && 1 <= across && across <= 1_000 && 0 <= num b 3 && num b 3 <= 4_000 - down && 0 <= num b 4 && num b 4 <= 7_200 - across
module Size = struct
  open Bigint
  let[@def] all (b : bytes) = 16Z + 3Z * of_int (num b 9) + of_int (num b 7) + of_int (num b 8) + of_int (num b 13) * of_int (num b 14) * of_int (num b 15) + of_int (num b 10) * of_int (num b 11) * of_int (num b 12)
end
let[@def] wrong (b : bytes) (f : fault) =
  match f with
  | Rest -> count b < 16 || Iarray.length b <> 8 * count b
  | Below k -> 7 <= k && k <= 15 && num b k < 0
  | Size -> Bigint.of_int (count b) <> Size.all b
  | Year_number -> num b 1 < 1 || 120 < num b 1
  | Season -> num b 2 <= 1_980 || num b 1 < num b 2 - 1_980
  | Part -> not (is_part b)
  | Region_number -> is_part b && num b 7 <> num b 5 * num b 6
  | Mark_number -> is_part b && num b 8 <> num b 5 * num b 6
  | Region p -> is_part b && 0 <= p && p < num b 5 * num b 6 && (num b (at_regions b + p) < 0 || 7 < num b (at_regions b + p))
  | Mark p -> is_part b && 0 <= p && p < num b 5 * num b 6 && num b (at_marks b + p) <> 0 && num b (at_marks b + p) <> 1
  | Alone p -> is_part b && 0 <= p && p < num b 5 * num b 6 && num b (at_marks b + p) = 1 && num b (at_regions b + p) = 0
  | Lines -> num b 9 <> 7
  | Limit g -> 1 <= g && g <= 7 && num b (13 + 3 * g) <> -1 && (num b (13 + 3 * g) < 1 || 1_000_000 < num b (13 + 3 * g))
  | Speed g -> 1 <= g && g <= 7 && (num b (14 + 3 * g) < 1 || 40 < num b (14 + 3 * g))
  | Margin g -> 1 <= g && g <= 7 && (num b (15 + 3 * g) < 0 || 60 < num b (15 + 3 * g))
  | Shape k -> 10 <= k && k <= 15 && num b k <> shape b k
  | Rain k -> 0 <= at_rain b && at_rain b <= k && k < count b && (num b k < -1 || 2_000_000 < num b k)
  | No_day y -> 0 <= y && y < num b 1 && num b 1 <= 120 && none (Onset_told.Says.pair_in_kerala { of_ = b; no = y }) 15 117
let[@def] reason (f : fault) = match f with
  | Rest -> 0 | Below _ -> 0 | Size -> 0 | Year_number -> 1 | Season -> 1 | Part -> 2 | Region_number -> 3 | Mark_number -> 3 | Region _ -> 3 | Mark _ -> 3 | Alone _ -> 3
  | Lines -> 4 | Limit _ -> 4 | Speed _ -> 4 | Margin _ -> 4 | Shape _ -> 5 | Rain _ -> 6 | No_day _ -> 7

(* {1 Cells and regions} *)

let rec (cell_at @ total) (b : bytes) (j : job) (p : {p : int | 0 <= p}) (n : {n : int | marks_fit b j p n}) (k : {k : int | p <= k && k < n}) :
    {u : unit | let g = num b (regions_at j + k) in let m = num b (marks_at j + k) in 0 <= g && g <= 7 && (m = 0 || m = 1) && (m = 0 || g <> 0)} =
  marks_fit_def b j p n; flag_def (num b (marks_at j + p)); if k = p then () else cell_at b j (p + 1) n k
[@@decreases let p : int = p in let k : int = k in k - p]
let rec (cell_out @ total) (b : bytes) (j : job) (p : {p : int | 0 <= p}) (n : {n : int | not (marks_fit b j p n)}) :
    {k : int | let g = num b (regions_at j + k) in let m = num b (marks_at j + k) in p <= k && k < n && not (0 <= g && g <= 7 && (m = 0 || m = 1) && (m = 0 || g <> 0))} =
  marks_fit_def b j p n; let g = num b (regions_at j + p) in let m = num b (marks_at j + p) in flag_def m;
  if p < n && 0 <= g && g <= 7 && (m = 0 || m = 1) && (m = 0 || g <> 0) then cell_out b j (p + 1) n else p
[@@decreases let p : int = p in let n : int = n in if p < n then n - p else 0]
let rec (region_out @ total) (b : bytes) (g : {g : int | 1 <= g && not (table_right b g)}) : {k : int | g <= k && k <= 7 && not (setting_right (setting b k))} =
  table_right_def b g; if g <= 7 && setting_right (setting b g) then region_out b (g + 1) else g
[@@decreases let g : int = g in if g <= 7 then 8 - g else 0]
let rec (year_out @ total) (b : bytes) (j : job) (y : {y : int | 0 <= y}) (n : {n : int | not (dates_right b j y n)}) : {z : int | y <= z && z < n && 116 < kerala b j z} =
  dates_right_def b j y n; if y < n && kerala b j y <= 116 then year_out b j (y + 1) n else y
[@@decreases let y : int = y in let n : int = n in if y < n then n - y else 0]

(* {1 The Kerala day of a file whose lists are right} *)

let (kerala_none @ total) (b : {b : bytes | Onset_told.stations_right b}) (y : Onset_told.year_no) :
    {u : unit | let k = kerala b (job_of b) y in let p = Onset_told.Says.pair_in_kerala { of_ = b; no = y } in 15 <= k && k <= 117 && (k = 117) = none p 15 117} =
  Onset_told.stations_right_def b; let j = job_of b in kerala_def b j y; let k = { b; j; y } in let p = Onset_told.Says.pair_in_kerala { of_ = b; no = y } in let w = wet_in_kerala k in
  Onset_told.first_is w p 15 (fun d -> Onset_told.kerala_pair b y d); let f = first w 15 in is_first_def p 15 f; if f < 117 then (if none p 15 117 then none_at p 15 117 f else ()) else ()

(* {1 The laws} *)

let (names @ total) (b : bytes) : {u : unit | let j = job_of b in
      at_regions b = regions_at j && at_marks b = marks_at j && at_rain b = stations_at j && Size.all b = Onset_spec.Size.wanted j && is_part b = on_grid j.row j.col j.down j.across && cells j = num b 5 * num b 6
      && (not (is_part b) || (1 <= cells j && cells j <= 1_000_000))} =
  let j = job_of b in job_of_def b; at_regions_def b; at_marks_def b; at_rain_def b; regions_at_def j; marks_at_def j; stations_at_def j; Size.all_def b; Onset_spec.Size.wanted_def j; is_part_def b; on_grid_def j.row j.col j.down j.across; cells_def j;
  if is_part b then Place.inside 0 0 j.down j.across else ()

(* No fault of an accepted file, and none before the reason [why] of a refused one. *)
let (none_before @ total) (b : bytes) (f : fault) : {u : unit | match refused b (job_of b) with None -> not (wrong b f) | Some why -> not (wrong b f) || why <= reason f} =
  let j = job_of b in names b; job_of_def b; refused_def b j; fits_def b j; wrong_def b f; reason_def f; count_def b; cells_right_def b j;
  match f with
  | Region p | Mark p | Alone p -> if is_part b && 0 <= p && p < cells j && marks_fit b j 0 (cells j) then cell_at b j 0 (cells j) p else ()
  | Limit g | Speed g | Margin g -> if 1 <= g && g <= 7 && table_right b 1 then begin Onset_code.setting_in b 1 g; setting_right_def (setting b g); setting_def b g end else ()
  | Shape k -> shape_def b k
  | Rain k -> if 0 <= stations_at j && stations_at j <= k && k < count b && all_in b (-1) 2_000_000 (stations_at j) (count b) then Common.in_range b (-1) 2_000_000 (stations_at j) (count b) k else ()
  | No_day y ->
    if 0 <= y && y < j.years && j.years <= 120 && is_part b && cells_right b j && j.lines = 7 && dates_right b j 0 j.years then begin
      Onset_told.Says.area_def b; regions_at_def j; marks_at_def j; stations_at_def j; Onset_told.stations_right_def b; kerala_none b y; Onset_code.date_in b j 0 j.years y end else ()
  | _ -> ()

let (one_said @ total) (b : bytes) (why : {w : int | refused b (job_of b) === Some w}) : {f : fault | wrong b f && reason f = why} =
  let j = job_of b in names b; job_of_def b; refused_def b j; fits_def b j; count_def b; cells_right_def b j;
  let say (f : {f : fault | wrong b f && reason f = why}) : {f : fault | wrong b f && reason f = why} = f in
  let ask (f : fault) : {t : bool | t = (wrong b f && reason f = why)} = wrong b f && reason f = why in
  if why = 0 then begin
    wrong_def b Rest; wrong_def b Size; reason_def Rest; reason_def Size;
    let below (k : int) : {u : unit | wrong b (Below k) = (7 <= k && k <= 15 && num b k < 0) && reason (Below k) = 0} = wrong_def b (Below k); reason_def (Below k) in
    below 7; below 8; below 9; below 10; below 11; below 12; below 13; below 14; below 15;
    if ask Rest then say Rest else if ask (Below 7) then say (Below 7) else if ask (Below 8) then say (Below 8) else if ask (Below 9) then say (Below 9) else if ask (Below 10) then say (Below 10) else if ask (Below 11) then say (Below 11)
    else if ask (Below 12) then say (Below 12) else if ask (Below 13) then say (Below 13) else if ask (Below 14) then say (Below 14) else if ask (Below 15) then say (Below 15) else say Size end
  else if why = 1 then begin wrong_def b Year_number; reason_def Year_number; wrong_def b Season; reason_def Season; if ask Year_number then say Year_number else say Season end
  else if why = 2 then begin wrong_def b Part; reason_def Part; say Part end
  else if why = 3 then begin
    wrong_def b Region_number; reason_def Region_number; wrong_def b Mark_number; reason_def Mark_number;
    if ask Region_number then say Region_number else if ask Mark_number then say Mark_number
    else begin
      let p = cell_out b j 0 (cells j) in wrong_def b (Region p); reason_def (Region p); wrong_def b (Mark p); reason_def (Mark p); wrong_def b (Alone p); reason_def (Alone p);
      if ask (Region p) then say (Region p) else if ask (Mark p) then say (Mark p) else say (Alone p) end end
  else if why = 4 then begin
    wrong_def b Lines; reason_def Lines;
    if ask Lines then say Lines else begin
      let g = region_out b 1 in setting_right_def (setting b g); setting_def b g; wrong_def b (Limit g); reason_def (Limit g); wrong_def b (Speed g); reason_def (Speed g); wrong_def b (Margin g); reason_def (Margin g);
      if ask (Limit g) then say (Limit g) else if ask (Speed g) then say (Speed g) else say (Margin g) end end
  else if why = 5 then begin
    let is (k : int) : {u : unit | wrong b (Shape k) = (10 <= k && k <= 15 && num b k <> (if k = 10 || k = 13 then num b 1 else if k = 11 || k = 14 then 117 else if k = 12 then num b 7 else 12)) && reason (Shape k) = 5} = wrong_def b (Shape k); reason_def (Shape k); shape_def b k in
    is 10; is 11; is 12; is 13; is 14; is 15;
    if ask (Shape 10) then say (Shape 10) else if ask (Shape 11) then say (Shape 11) else if ask (Shape 12) then say (Shape 12) else if ask (Shape 13) then say (Shape 13) else if ask (Shape 14) then say (Shape 14) else say (Shape 15) end
  else if why = 6 then begin regions_at_def j; marks_at_def j; stations_at_def j; let k = outside b (-1) 2_000_000 (stations_at j) (count b) in wrong_def b (Rain k); reason_def (Rain k); say (Rain k) end
  else begin
    let y = year_out b j 0 j.years in Onset_told.Says.area_def b; regions_at_def j; marks_at_def j; stations_at_def j; Onset_told.stations_right_def b; kerala_none b y; wrong_def b (No_day y); reason_def (No_day y); say (No_day y) end
