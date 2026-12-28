(* Hydrological years, from 1 July to 30 June, and the months in them, as days counted from 1 July of
   the year [y]. Months are counted from 0 for July of [y]. *)

type year = {y : int | 1 <= y && y <= 9_999}

(* {1 Definition} *)

let[@def] leap (y : int) = Int.Refined.rem y 4 = 0 && (Int.Refined.rem y 100 <> 0 || Int.Refined.rem y 400 = 0)

(* The month of the calendar, 1 for January, of month [m], and its year. *)
let[@def] month_of (m : int) = Int.Refined.rem (m + 6) 12 + 1
let[@def] year_of (y : int) (m : int) = y + Int.Refined.div (m + 6) 12

let[@def] month_days (y : int) (month : int) =
  if month = 2 then (if leap y then 29 else 28) else if month = 4 || month = 6 || month = 9 || month = 11 then 30 else 31

(* The first day of month [m]. *)
let[@def] rec month_start (y : int) (m : int) = if 0 < m then month_start y (m - 1) + month_days (year_of y (m - 1)) (month_of (m - 1)) else 0
[@@decreases let m : int = m in if 0 < m then m else 0]

(* The first day of hydrological year [i], from 0 on. It has the February of the next year. *)
let[@def] rec year_start (y : int) (i : int) = if 0 < i then year_start y (i - 1) + (if leap (y + i) then 366 else 365) else 0
[@@decreases let i : int = i in if 0 < i then i else 0]

(* {1 The same in other words} *)

(* Leap years from year 1 to year [z], and days from 1 January of year 1 to 1 July of [y]. *)
let[@def] leaps (z : int) = Int.Refined.div z 4 - Int.Refined.div z 100 + Int.Refined.div z 400
let[@def] july (y : int) =
  365 * (y - 1) + leaps (y - 1) + (if leap y then 182 else 181)

(* What the count of leap years up to a year gains with that year. *)
let[@def transparent] by_4 (z : int) = Int.Refined.div z 4
let[@def transparent] by_100 (z : int) = Int.Refined.div z 100
let[@def transparent] by_400 (z : int) = Int.Refined.div z 400
let[@def transparent] of_4 (z : int) = Int.Refined.rem z 4 = 0
let[@def transparent] of_100 (z : int) = Int.Refined.rem z 100 = 0
let[@def transparent] of_400 (z : int) = Int.Refined.rem z 400 = 0
type z = {z : int | 1 <= z && z <= 20_000}
let (four @ total) (z : z) : {u : unit | by_4 z = by_4 (z - 1) + (if of_4 z then 1 else 0)} = ()
let (hundred @ total) (z : z) : {u : unit | by_100 z = by_100 (z - 1) + (if of_100 z then 1 else 0) && (not (of_100 z) || of_4 z)} = ()
let (four_hundred @ total) (z : z) : {u : unit | by_400 z = by_400 (z - 1) + (if of_400 z then 1 else 0) && (not (of_400 z) || of_100 z)} = ()
let (more_leaps @ total) (z : z) : {u : unit | leaps z = leaps (z - 1) + (if leap z then 1 else 0)} =
  four z; hundred z; four_hundred z; leaps_def z; leaps_def (z - 1); leap_def z

let (next_july @ total) (y : {y : int | 2 <= y && y <= 20_000}) : {u : unit | july y = july (y - 1) + (if leap y then 366 else 365)} =
  july_def y; july_def (y - 1); more_leaps (y - 1)

let rec (year_says @ total) (y : year) (i : {i : int | 0 <= i && i <= 40}) :
    {u : unit | year_start y i = july (y + i) - july y && 365 * i <= year_start y i && year_start y i <= 366 * i} =
  year_start_def y i;
  if i = 0 then () else begin year_says y (i - 1); next_july (y + i) end
[@@decreases let i : int = i in i]

(* Year [i] begins with month 12 i, and the months have these days from July on. *)
let rec (months_say @ total) (y : year) (i : {i : int | 0 <= i && i <= 40}) :
    {u : unit | month_start y (12 * i) = year_start y i
      && (let s = year_start y i in let m = 12 * i in let f = if leap (y + i + 1) then 1 else 0 in
        month_start y (m + 1) = s + 31 && month_start y (m + 2) = s + 62 && month_start y (m + 3) = s + 92 && month_start y (m + 4) = s + 123
        && month_start y (m + 5) = s + 153 && month_start y (m + 6) = s + 184 && month_start y (m + 7) = s + 215 && month_start y (m + 8) = s + 243 + f
        && month_start y (m + 9) = s + 274 + f && month_start y (m + 10) = s + 304 + f && month_start y (m + 11) = s + 335 + f && month_start y (m + 12) = s + 365 + f)} =
  let a = 12 * i in
  let (go @ total) (j : {j : int | 0 <= j && j < 12}) :
      {u : unit | month_start y (a + j + 1) = month_start y (a + j) + month_days (if j < 6 then y + i else y + i + 1) (if j < 6 then j + 7 else j - 5)} =
    month_start_def y (a + j + 1); month_of_def (a + j); year_of_def y (a + j) in
  let (days @ total) (z : int) : {u : unit | month_days z 1 = 31 && month_days z 2 = (if leap z then 29 else 28) && month_days z 3 = 31 && month_days z 4 = 30 && month_days z 5 = 31
      && month_days z 6 = 30 && month_days z 7 = 31 && month_days z 8 = 31 && month_days z 9 = 30 && month_days z 10 = 31 && month_days z 11 = 30 && month_days z 12 = 31} =
    month_days_def z 1; month_days_def z 2; month_days_def z 3; month_days_def z 4; month_days_def z 5; month_days_def z 6; month_days_def z 7; month_days_def z 8;
    month_days_def z 9; month_days_def z 10; month_days_def z 11; month_days_def z 12 in
  days (y + i); days (y + i + 1); go 0; go 1; go 2; go 3; go 4; go 5; go 6; go 7; go 8; go 9; go 10; go 11;
  if i = 0 then begin month_start_def y 0; year_start_def y 0 end else begin months_say y (i - 1); year_start_def y i end
[@@decreases let i : int = i in i]

(* A number of days is that of at most one number of years, which is this one. *)
let[@def] years_in (days : int) = Int.Refined.div days 365

let (years_say @ total) (y : year) (days : int) (i : {i : int | 0 <= i && i <= 40 && year_start y i = days}) : {u : unit | years_in days = i} =
  year_says y i; years_in_def days

let rec (month_range @ total) (y : int) (m : {m : int | 0 <= m && m <= 1_000}) : {u : unit | 0 <= month_start y m && month_start y m <= 31 * m} =
  month_start_def y m;
  if m = 0 then () else begin month_days_def (year_of y (m - 1)) (month_of (m - 1)); month_range y (m - 1) end
[@@decreases let m : int = m in m]

let rec (month_rises @ total) (y : int) (a : {a : int | 0 <= a}) (b : {b : int | a <= b && b <= 1_000}) :
    {u : unit | month_start y a + 28 * (b - a) <= month_start y b && month_start y b <= month_start y a + 31 * (b - a)} =
  month_range y a; month_range y b;
  if a = b then () else begin month_range y (b - 1); month_start_def y b; month_days_def (year_of y (b - 1)) (month_of (b - 1)); month_rises y a (b - 1) end
[@@decreases let b : int = b in let a : int = a in b - a]

(* The leap years among all years that an input can touch: 1900 to 2100 and 40 years more. *)
let (leaps_told @ total) (y : {y : int | 1900 <= y && y <= 2140}) : {u : unit | leap y = (of_4 y && y <> 1900 && y <> 2100)} = leap_def y

(* From 1 July 2017, year 2 is 2019-20 with a 29 February. 1900 is no leap year and 2000 is one. *)
let (known @ total) () : {u : unit | year_start 2017 1 = 365 && year_start 2017 2 = 730 && year_start 2017 3 = 1096 && july 1970 = 719_162 + 181 && leap 2000 && not (leap 1900)} =
  year_start_def 2017 0; year_start_def 2017 1; year_start_def 2017 2; year_start_def 2017 3; leap_def 2018; leap_def 2019; leap_def 2020; july_def 1970; leaps_def 1969; leap_def 1970; leap_def 2000; leap_def 1900
