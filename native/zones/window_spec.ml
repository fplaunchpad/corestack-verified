(* The years of a window, section 8 of the rule. Definition. A year is named by the calendar year in which it begins, on 1 July. *)
open Bigint

type day = { year : t; month : t; day : t }

let[@def] leap (y : t) = modulo y 4Z = 0Z && (not (modulo y 100Z = 0Z) || modulo y 400Z = 0Z)
let[@def] days (y : t) (m : t) =
  if m = 2Z then (if leap y then 29Z else 28Z) else if m = 4Z || m = 6Z || m = 9Z || m = 11Z then 30Z else 31Z
let[@def] is_date (d : day) = 1Z <= d.year && d.year <= 9999Z && 1Z <= d.month && d.month <= 12Z && 1Z <= d.day && d.day <= days d.year d.month
let[@def] earlier (a : day) (b : day) = a.year < b.year || (a.year = b.year && (a.month < b.month || (a.month = b.month && a.day < b.day)))

(* An end of the window: a date, or a year, or both, and then the date counts. *)
type date = No_date | Date of day
type start = No_year | Year of t
type end_ = { date : date; in_year : start }
let[@def] first_day (e : end_) = match e.date, e.in_year with
  | Date d, _ -> Some d | No_date, Year y -> Some { year = y; month = 7Z; day = 1Z } | No_date, No_year -> None
let[@def] last_day (e : end_) = match e.date, e.in_year with
  | Date d, _ -> Some d | No_date, Year y -> Some { year = y + 1Z; month = 6Z; day = 30Z } | No_date, No_year -> None

let[@def] year_of (d : day) = if 7Z <= d.month then d.year else d.year - 1Z
let[@def] begins (d : day) = d.month = 7Z && d.day = 1Z
let[@def] ends (d : day) = d.month = 6Z && d.day = 30Z

type partly = Accept | Whole | Refuse
type wrong = Missing_end | Not_a_date | First_after_last | No_full_year | Not_full_years
type answer = Refused of wrong | Years of t * t

let[@def] years (a : day) (b : day) (partly : partly) =
  match partly with
  | Accept -> Years (year_of a, year_of b)
  | Whole ->
    let from = if begins a then year_of a else year_of a + 1Z in let upto = if ends b then year_of b else year_of b - 1Z in
    if upto < from then Refused No_full_year else Years (from, upto)
  | Refuse -> if begins a && ends b then Years (year_of a, year_of b) else Refused Not_full_years

let[@def] window (first : end_) (last : end_) (partly : partly) =
  match first_day first, last_day last with
  | Some a, Some b ->
    if not (is_date a) || not (is_date b) then Refused Not_a_date else if earlier b a then Refused First_after_last else years a b partly
  | _ -> Refused Missing_end
