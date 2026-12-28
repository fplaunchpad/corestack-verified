(* The contract: what is a right answer to an input. Definition only. *)
open Values
open Exact
open Borrow_iarray
open Rule

(* {1 The figures} *)

(* [rain] has a row for each cell with all days, [net] one for each first year and [periods] one for each period. *)
type figures = { rain : rows; days : day iarray; years : year iarray; net : rows; periods : rows }

let[@def] is_rain_mean : input @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun i d w v -> v = rain_mean i d w
let[@def] is_runoff_mean : input @ immutable total -> (column @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun i row w v -> v = runoff_mean i row w

(* A number for each watershed, each with the fact [ok]. *)
let[@def] for_sheds (i : input) (ok : (int -> int -> bool) @ total stateless) (a : column) = Iarray.length a = i.sheds && Fill.every ok a 0 i.sheds

(* [gives d r] says that [r] is what the reader gave for day [d]: a row, or nothing. The caller chooses it. *)
type reader = (int -> column option -> bool @ ghost)

let[@def] is_day (gives : reader @ total stateless) (i : input) (d : int) (v : day) : bool @ ghost = ghost_ (
  gives d (Some v.row) && Accept.row_accepted i v.row && for_sheds i ((is_rain_mean i) d) v.rain && for_sheds i ((is_runoff_mean i) v.row) v.runoff)

let[@def] rec are_days (gives : reader @ total stateless) (i : input) (days : day iarray) (n : int) : bool @ ghost = ghost_ (
  n <= 0 || (are_days gives i days (n - 1) && (match Vox_iarray.at days (n - 1) with Some v -> is_day gives i (n - 1) v | None -> false)))
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] is_p : input @ immutable total -> (day iarray @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun i days y w v -> v = p_of i days y w
let[@def] is_q : input @ immutable total -> (day iarray @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun i days y w v -> v = q_of i days y w
let[@def] is_e : input @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun i y w v -> v = e_of i y w
let[@def] is_change : year @ immutable total -> (int -> int -> bool) @ total stateless = fun r w v -> v = balance (item r.p w) (item r.q w) (item r.e w)
let[@def] is_depth : input @ immutable total -> (year @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun i r w v -> v = well_depth i w (item r.change w)

(* A year whose rain or runoff is above the limit is no figure. *)
let[@def] is_allowed : int -> int -> bool = fun _ v -> not (above v)

let[@def] is_year : input @ immutable total -> (day iarray @ immutable total -> (int -> year -> bool) @ total stateless) @ total stateless = fun i days y r ->
  for_sheds i (((is_p i) days) y) r.p && for_sheds i (((is_q i) days) y) r.q && for_sheds i ((is_e i) y) r.e && for_sheds i (is_change r) r.change && for_sheds i ((is_depth i) r) r.depth
let[@def] year_allowed : input @ immutable total -> (int -> year -> bool) @ total stateless = fun i _ r -> Fill.every is_allowed r.p 0 i.sheds && Fill.every is_allowed r.q 0 i.sheds

let[@def] is_net : input @ immutable total -> (year iarray @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun i years y w v -> v = net i years y w
let[@def] is_net_row : input @ immutable total -> (year iarray @ immutable total -> (int -> column -> bool) @ total stateless) @ total stateless = fun i years y r -> for_sheds i (((is_net i) years) y) r

let[@def] is_period_row : input @ immutable total -> (int -> column -> bool) @ total stateless = fun i k r ->
  for_sheds i ((Evaporation.is_et i) { Evaporation.from = item i.first k; until = item i.last k }) r

let[@def] are_figures (gives : reader @ total stateless) (i : input) (f : figures) : bool @ ghost = ghost_ (
  Iarray.length f.rain = i.cells && Fill.every ((Rain.is_series (hourly i)) i.days) f.rain 0 i.cells
  && Iarray.length f.days = i.days && are_days gives i f.days i.days
  && Iarray.length f.years = years i && Fill.every ((is_year i) f.days) f.years 0 (years i) && Fill.every (year_allowed i) f.years 0 (years i)
  && Iarray.length f.net = nets i && Fill.every ((is_net_row i) f.years) f.net 0 (nets i)
  && Iarray.length f.periods = Iarray.length i.first && Fill.every (is_period_row i) f.periods 0 (Iarray.length i.first))

(* {1 The refusals} *)

(* The runoff of day [on] has a number that is outside its range. *)
type bad_row = { on : int; read : column @@ ghost }

(* In year [y] the watershed [w] has more rain, or more runoff, than the limit. [of_days] are the days that say so. *)
type too_much = { y : int; w : int; rain : bool; of_days : day iarray @@ ghost }

(* The reader gave nothing for day [at], or a row that has not one number for each pixel. *)
type cut = { at : int; given : column option @@ ghost }

(* [Cut_off] is no answer of the rule: the file is not as long as it has to be. *)
type answer = Refused | Bad_row of bad_row | Too_much of too_much | Cut_off of cut | Figures of figures

let[@def] is_answer (gives : reader @ total stateless) (i : input) (a : answer) : bool @ ghost = ghost_ (
  match a with
  | Refused -> not (Accept.accepted i)
  | Bad_row b -> Accept.accepted i && 0 <= b.on && b.on < i.days && gives b.on (Some b.read) && Iarray.length b.read = pixels i && not (Accept.row_accepted i b.read)
  | Too_much t ->
    Accept.accepted i && Iarray.length t.of_days = i.days && are_days gives i t.of_days i.days && 0 <= t.y && t.y < years i && 0 <= t.w && t.w < i.sheds
    && above (if t.rain then p_of i t.of_days t.y t.w else q_of i t.of_days t.y t.w)
  | Cut_off c -> Accept.accepted i && 0 <= c.at && c.at < i.days && gives c.at c.given && (match c.given with None -> true | Some r -> Iarray.length r <> pixels i)
  | Figures f -> Accept.accepted i && are_figures gives i f)
