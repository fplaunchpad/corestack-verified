(* Laws of the window, in other words. The definition is total and runs as it is, so it is the code too. *)
open Bigint
open Window_spec

(* A number that grows from day to day: the days of a calendar in which every month has 31. *)
let[@def] order (d : day) = 372Z * d.year + 31Z * (d.month - 1Z) + (d.day - 1Z)
let[@def] july (y : t) = { year = y; month = 7Z; day = 1Z }
let[@def] june (y : t) = { year = y + 1Z; month = 6Z; day = 30Z }

(* The days of the window, once they are known. *)
let[@def] days_right (first : end_) (last : end_) (a : day) (b : day) : bool @ ghost =
  ghost_ (first_day first === Some a && last_day last === Some b && is_date a && is_date b && order a <= order b)
let (ordered @ total) (a : {d : day | is_date d}) (b : {d : day | is_date d}) : {u : unit | Stdlib.( = ) (earlier a b) (order a < order b)} =
  ghost_ (is_date_def a; is_date_def b; days_def a.year a.month; days_def b.year b.month; earlier_def a b; order_def a; order_def b)

(* [Accept]: a year is in the answer exactly when some day of the window is in it. *)
let (accepted @ total) (first : end_) (last : end_) (a : day) (b : {b : day | days_right first last a b}) (y : t) :
    {u : unit | match window first last Accept with Years (from, upto) -> Stdlib.( = ) (from <= y && y <= upto) (order a <= order (june y) && order (july y) <= order b) && from <= upto | Refused _ -> false} =
  ghost_ (days_right_def first last a b; window_def first last Accept; ordered b a; years_def a b Accept; year_of_def a; year_of_def b; is_date_def a; is_date_def b; days_def a.year a.month; days_def b.year b.month;
    order_def a; order_def b; july_def y; june_def y; order_def (july y); order_def (june y))
(* [Whole]: exactly when all of its days are. If there is no such year the window is refused. *)
let (whole @ total) (first : end_) (last : end_) (a : day) (b : {b : day | days_right first last a b}) (y : t) :
    {u : unit | let full = order a <= order (july y) && order (june y) <= order b in
      match window first last Whole with Years (from, upto) -> Stdlib.( = ) (from <= y && y <= upto) full && from <= upto | Refused why -> why === No_full_year && not full} =
  ghost_ (days_right_def first last a b; window_def first last Whole; ordered b a; years_def a b Whole; year_of_def a; year_of_def b; begins_def a; ends_def b; is_date_def a; is_date_def b; days_def a.year a.month; days_def b.year b.month;
    order_def a; order_def b; july_def y; june_def y; order_def (july y); order_def (june y))
(* [Refuse]: accepted exactly when it goes from a 1 July to a 30 June, and then it is the same for all three. *)
let (refuse @ total) (first : end_) (last : end_) (a : day) (b : {b : day | days_right first last a b}) :
    {u : unit | match window first last Refuse with
      | Years (from, upto) -> a === july from && b === june upto && window first last Accept === Years (from, upto) && window first last Whole === Years (from, upto)
      | Refused why -> why === Not_full_years && not ((a.month = 7Z && a.day = 1Z) && (b.month = 6Z && b.day = 30Z))} =
  ghost_ (days_right_def first last a b; window_def first last Refuse; window_def first last Accept; window_def first last Whole; ordered b a; years_def a b Refuse; years_def a b Accept; years_def a b Whole;
    year_of_def a; year_of_def b; begins_def a; ends_def b; order_def a; order_def b; july_def (year_of a); june_def (year_of b))

(* The other refusals: an end that is not given, a day that the calendar does not have, and a first day after the last. *)
let (refused @ total) (first : end_) (last : end_) (partly : partly) :
    {u : unit | match window first last partly with
      | Refused Missing_end -> (first.date === No_date && first.in_year === No_year) || (last.date === No_date && last.in_year === No_year)
      | Refused Not_a_date -> (match first_day first, last_day last with Some a, Some b -> not (is_date a && is_date b) | _ -> false)
      | Refused First_after_last -> (match first_day first, last_day last with Some a, Some b -> is_date a && is_date b && order b < order a | _ -> false)
      | Refused No_full_year -> partly === Whole | Refused Not_full_years -> partly === Refuse
      | Years _ -> (match first_day first, last_day last with Some a, Some b -> days_right first last a b | _ -> false)} =
  ghost_ (window_def first last partly; first_day_def first; last_day_def last;
    match first_day first, last_day last with
    | Some a, Some b -> days_right_def first last a b; years_def a b partly; if is_date a && is_date b then ordered b a else ()
    | _ -> ())

(* A date counts, whatever year stands beside it. *)
let (date_counts @ total) (d : day) (y : start) (z : start) (other : end_) (partly : partly) :
    {u : unit | window { date = Date d; in_year = y } other partly === window { date = Date d; in_year = z } other partly
      && window other { date = Date d; in_year = y } partly === window other { date = Date d; in_year = z } partly} =
  ghost_ (let a = { date = Date d; in_year = y } in let b = { date = Date d; in_year = z } in
    window_def a other partly; window_def b other partly; window_def other a partly; window_def other b partly; first_day_def a; first_day_def b; last_day_def a; last_day_def b)

(* A year has a 29 February exactly when it can be divided by 4, but of the full centuries only every fourth. *)
let (centuries @ total) (k : t) : {u : unit | Stdlib.( = ) (leap (100Z * k)) (modulo k 4Z = 0Z) && not (leap (4Z * k + 1Z)) && not (leap (4Z * k + 2Z)) && not (leap (4Z * k + 3Z))} =
  ghost_ (leap_def (100Z * k); leap_def (4Z * k + 1Z); leap_def (4Z * k + 2Z); leap_def (4Z * k + 3Z))

(* The same for every year at once, by counting: of the years from 1 to [y], [y] / 4 are every fourth, and so on. A year has a
   29 February exactly when this count goes up with it. *)
let[@def] leaps (y : t) = y / 4Z - y / 100Z + y / 400Z
let (leap_counted @ total) (y : {y : t | 1Z <= y}) : {u : unit | Stdlib.( = ) (leap y) (leaps y = leaps (y - 1Z) + 1Z) && (leap y || leaps y = leaps (y - 1Z))} =
  ghost_ (leap_def y; leaps_def y; leaps_def (y - 1Z);
    let step (d : {d : t | d = 4Z || d = 100Z || d = 400Z}) : {u : unit | y / d = (y - 1Z) / d + (if modulo y d = 0Z then 1Z else 0Z)} =
      (let p = y / d in let q = (y - 1Z) / d in let a = modulo y d in let b = modulo (y - 1Z) d in let _ : {u : unit | y = p * d + a && y - 1Z = q * d + b && 0Z <= a && a < d && 0Z <= b && b < d} = () in ()) in
    step 4Z; step 100Z; step 400Z)

(* {1 The calendar in other words}  Up to July the odd months have 31 days, and from August on the even ones. *)
let (calendar @ total) (d : day) :
    {u : unit | Stdlib.( = ) (is_date d)
      (0Z < d.year && d.year < 10_000Z && 0Z < d.month && d.month < 13Z && 0Z < d.day
       && (if d.month = 2Z then d.day < 29Z || (d.day = 29Z && leap d.year)
           else if modulo (if d.month < 8Z then d.month else d.month + 1Z) 2Z = 1Z then d.day < 32Z else d.day < 31Z))} =
  ghost_ (is_date_def d; days_def d.year d.month)
let (cycle @ total) (y : t) : {u : unit | Stdlib.( = ) (leap y) (leap (y + 400Z)) && not (leap 2100Z) && leap 2000Z && leap 2020Z && not (leap 2019Z)} =
  ghost_ (leap_def y; leap_def (y + 400Z); leap_def 2100Z; leap_def 2000Z; leap_def 2020Z; leap_def 2019Z)

(* A year in place of the first date is its 1 July, and in place of the last date the 30 June of the year after. *)
let (year_is_date @ total) (y : t) (other : end_) (partly : partly) :
    {u : unit | window { date = No_date; in_year = Year y } other partly === window { date = Date (july y); in_year = No_year } other partly
      && window other { date = No_date; in_year = Year y } partly === window other { date = Date (june y); in_year = No_year } partly} =
  ghost_ (let a = { date = No_date; in_year = Year y } in let b = { date = Date (july y); in_year = No_year } in let c = { date = Date (june y); in_year = No_year } in
    window_def a other partly; window_def b other partly; window_def other a partly; window_def other c partly; first_day_def a; first_day_def b; last_day_def a; last_day_def c; july_def y; june_def y)
(* From the year [y] to the year [z], without a date: all of these years, for each of the three. *)
let (years_alone @ total) (y : {y : t | 1Z <= y}) (z : {z : t | y <= z && z <= 9998Z}) (partly : partly) :
    {u : unit | window { date = No_date; in_year = Year y } { date = No_date; in_year = Year z } partly === Years (y, z)} =
  ghost_ (let a = { date = No_date; in_year = Year y } in let b = { date = No_date; in_year = Year z } in
    window_def a b partly; first_day_def a; last_day_def b; let d = { year = y; month = 7Z; day = 1Z } in let e = { year = z + 1Z; month = 6Z; day = 30Z } in
    is_date_def d; is_date_def e; days_def y 7Z; days_def (z + 1Z) 6Z; earlier_def e d; years_def d e partly; year_of_def d; year_of_def e; begins_def d; ends_def e)
