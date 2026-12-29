(* The calendar of plain.ml, which goes on from one day to the next, and the day numbers of the definition say the same. *)
open Bigint
open Cell_spec
open Words_spec
open Rule_spec
open Plain
open Plain_answers

let (leap_is @ total) (y : t) : {u : unit | is_leap y === is_long_year y} = is_leap_def y; is_long_year_def y; let _ : {u : unit | y mod 400Z = 0Z || y mod 100Z <> 0Z || y mod 4Z = 0Z} = () in ()
let (day_is @ total) (x : day) : {u : unit | is_day x === is_date x.year x.month x.date} = is_day_def x; is_date_def x.year x.month x.date; month_days_def x.year x.month; leap_is x.year

(* The number of a day. *)
let[@def] num (x : day) : t = day_number x.year x.month x.date
let[@def] leap (y : t) : t = if is_leap y then 1Z else 0Z
let (months_are @ total) (y : t) :
    {u : unit | let b (m : t) = days_before y m in let e = leap y in
      b 1Z = 0Z && b 2Z = 31Z && b 3Z = 59Z + e && b 4Z = 90Z + e && b 5Z = 120Z + e && b 6Z = 151Z + e && b 7Z = 181Z + e && b 8Z = 212Z + e && b 9Z = 243Z + e && b 10Z = 273Z + e && b 11Z = 304Z + e && b 12Z = 334Z + e} =
  leap_def y; days_before_def y 1Z; days_before_def y 2Z; days_before_def y 3Z; days_before_def y 4Z; days_before_def y 5Z; days_before_def y 6Z; days_before_def y 7Z; days_before_def y 8Z; days_before_def y 9Z; days_before_def y 10Z; days_before_def y 11Z; days_before_def y 12Z;
  month_days_def y 1Z; month_days_def y 2Z; month_days_def y 3Z; month_days_def y 4Z; month_days_def y 5Z; month_days_def y 6Z; month_days_def y 7Z; month_days_def y 8Z; month_days_def y 9Z; month_days_def y 10Z; month_days_def y 11Z
let (year_longer @ total) (y : t) : {u : unit | year_end y = year_end (y - 1Z) + 365Z + leap y} =
  year_end_def y; year_end_def (y - 1Z); leap_def y; is_leap_def y;
  let _ : {u : unit | y / 4Z - (y - 1Z) / 4Z = (if y mod 4Z = 0Z then 1Z else 0Z)} = () in
  let _ : {u : unit | y / 100Z - (y - 1Z) / 100Z = (if y mod 100Z = 0Z then 1Z else 0Z)} = () in
  let _ : {u : unit | y / 400Z - (y - 1Z) / 400Z = (if y mod 400Z = 0Z then 1Z else 0Z)} = () in
  let _ : {u : unit | (y mod 400Z <> 0Z || y mod 100Z = 0Z) && (y mod 100Z <> 0Z || y mod 4Z = 0Z)} = () in ()
let rec (years_rise @ total) (a : t) (b : {b : t | a <= b}) : {u : unit | year_end a + 365Z * (b - a) <= year_end b} =
  if a = b then () else begin years_rise a (b - 1Z); year_longer b; leap_def b end
[@@decreases b - a]
(* The day lies in its year, and its number is that of the first of its month and the days behind it. *)
let (within @ total) (x : {x : day | is_day x}) :
    {u : unit | num x = year_end (x.year - 1Z) + days_before x.year x.month + x.date && year_end (x.year - 1Z) < num x && num x <= year_end x.year && x.date <= month_days x.year x.month && 1Z <= x.month && x.month <= 12Z && 1Z <= x.date} =
  num_def x; day_number_def x.year x.month x.date; day_is x; is_date_def x.year x.month x.date; months_are x.year; year_longer x.year; month_days_def x.year x.month; leap_def x.year;
  let m = x.month in if m = 1Z || m = 2Z || m = 3Z || m = 4Z || m = 5Z || m = 6Z then () else ()

let (next_is @ total) (x : {x : day | is_day x}) : {u : unit | is_day (next_day x) && num (next_day x) = num x + 1Z} =
  let y = next_day x in within x; day_is x; is_date_def x.year x.month x.date; next_day_def x; is_last_def x; leap_is x.year; month_days_def x.year x.month; day_is y; is_date_def y.year y.month y.date; month_days_def y.year y.month;
  num_def y; day_number_def y.year y.month y.date; months_are x.year; months_are y.year; year_longer x.year; leap_def x.year;
  let m = x.month in if m = 1Z || m = 2Z || m = 3Z || m = 4Z || m = 5Z || m = 6Z then () else ()
let rec (later_is @ total) (x : {x : day | is_day x}) (n : {n : t | 0Z <= n}) : {u : unit | is_day (days_later x n) && num (days_later x n) = num x + n} =
  days_later_def x n; if n = 0Z then () else begin next_is x; later_is (next_day x) (n - 1Z) end
[@@decreases n]

(* The order of two days of one year. *)
let (months_rise @ total) (y : t) (m : {m : t | 1Z <= m}) (n : {n : t | m < n && n <= 12Z}) : {u : unit | days_before y m + month_days y m <= days_before y n} =
  months_are y; month_days_def y m; leap_def y; if m = 1Z || m = 2Z || m = 3Z || m = 4Z || m = 5Z || m = 6Z then () else ()
let (sooner @ total) (x : {x : day | is_day x}) (y : {y : day | is_day y && is_earlier x y}) : {u : unit | num x < num y} =
  is_earlier_def x y; within x; within y; if x.year < y.year then years_rise x.year (y.year - 1Z) else if x.month < y.month then months_rise x.year x.month y.month else ()
let (earlier_is @ total) (x : {x : day | is_day x}) (y : {y : day | is_day y}) : {u : unit | is_earlier x y === (num x < num y)} =
  is_earlier_def x y; is_earlier_def y x; num_def x; num_def y; if is_earlier x y then sooner x y else if is_earlier y x then sooner y x else ()

(* {1 The seasons} *)

let (first_is @ total) (y : t) (m : {m : t | 1Z <= m && m <= 12Z}) : {u : unit | let x = { year = y; month = m; date = 1Z } in is_day x && num x = day_number y m 1Z} =
  let x = { year = y; month = m; date = 1Z } in is_day_def x; num_def x
let (season_is @ total) (y : t) (s : {s : t | s = 0Z || s = 1Z || s = 2Z}) (x : {x : day | is_day x}) : {u : unit | let z = season y s in in_season y s x === (z.first <= num x && num x < z.behind)} =
  season_def y s; in_season_def y s x; let a = { year = y; month = 7Z; date = 1Z } in let b = { year = y; month = 11Z; date = 1Z } in let c = { year = y + 1Z; month = 3Z; date = 1Z } in let d = { year = y + 1Z; month = 7Z; date = 1Z } in
  first_is y 7Z; first_is y 11Z; first_is (y + 1Z) 3Z; first_is (y + 1Z) 7Z; within x;
  earlier_is x a; earlier_is x b; earlier_is x c; earlier_is x d; is_earlier_def x a; is_earlier_def x b; is_earlier_def x c; is_earlier_def x d
let (season_long @ total) (y : t) (s : {s : t | s = 0Z || s = 1Z || s = 2Z}) : {u : unit | let z = season y s in z.behind - z.first = season_days y s && 0Z < season_days y s} =
  season_def y s; season_days_def y s; let day (y : t) (m : t) : {u : unit | day_number y m 1Z = year_end (y - 1Z) + days_before y m + 1Z} = day_number_def y m 1Z in
  day y 7Z; day y 11Z; day (y + 1Z) 3Z; day (y + 1Z) 7Z; months_are y; months_are (y + 1Z); year_longer y; year_longer (y + 1Z); leap_def y; leap_def (y + 1Z); leap_is (y + 1Z); leap_is y

(* Of [n] days in a row as many are in the season as the two spans have in common. *)
let rec (days_are @ total) (y : t) (s : {s : t | s = 0Z || s = 1Z || s = 2Z}) (x : {x : day | is_day x}) (n : {n : t | 0Z <= n}) :
    {u : unit | days_in y s x n = common { first = num x; behind = num x + n } (season y s)} =
  let z = season y s in days_in_def y s x n; let a = { first = num x; behind = num x + n } in common_def a z; season_long y s;
  larger_def 0Z (smaller a.behind z.behind - larger a.first z.first); smaller_def a.behind z.behind; larger_def a.first z.first;
  if n = 0Z then () else begin
    next_is x; season_is y s x; let b = { first = num x + 1Z; behind = num x + n } in days_are y s (next_day x) (n - 1Z);
    common_def b z; larger_def 0Z (smaller b.behind z.behind - larger b.first z.first); smaller_def b.behind z.behind; larger_def b.first z.first end
[@@decreases n]
