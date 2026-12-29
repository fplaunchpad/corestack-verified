(* Section 2b of rule_7.md a second time: what is right for a question. Each cell is looked at by its number, from the last one on, and its score is looked for among
   the whole numbers. Of the definition only the types of asked_spec.ml are used. [a] are the values of an answer: 0, the mean, the reason, and two weights. *)
open Bigint
open Word_spec
open Plain
open Asked_spec
open Plain_rain

(* {1 One cell} *)

let[@def] rec rain_at (i : t) (l : t option list) : t option = match l with [] -> None | v :: r -> if i <= 0Z then v else rain_at (i - 1Z) r
let[@def] rec only_cell (i : t) (l : day_rain list) : day_rain list = match l with [] -> [] | d :: r -> { day = d.day; rain = [ rain_at i d.rain ] } :: only_cell i r
(* The question of section 2 for the cell [i] of these days. *)
let[@def] cell_asked (q : cells_asked) (days : day_rain list) (i : t) : rain_asked =
  { least_years = q.each.least_years; one_less = q.each.one_less; level_zero = q.each.level_zero; rain_scale = { a = q.fine; b = 1Z }; season = q.each.season; past = q.each.past; cells = [ 1Z ]; days = only_cell i days }
(* The largest whole number from [low] to [low] + [n] that the score reaches, or [low]. *)
let[@def] rec highest (s : scale) (v : t) (d : t) (y : t) (low : t) (n : t) : t = if n <= 0Z then low else if reaches s v d y (low + n) then low + n else highest s v d y low (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* No score is further from 0 than this. *)
let[@def] furthest (s : scale) (v : t) (d : t) : t = s.a * (d * d) * v + 1Z
let[@def] mark_in (r : rain_asked) : t option =
  if reason r <> 0Z then None
  else if is_level r then Some 0Z
  else
    let n = Plain_range.amount_of r.past in let all = year_sum r r.past in let v = divisor r in let d = n * rain_in_all r r.season - all in let m = furthest r.rain_scale v d in
    Some (highest r.rain_scale v d (spread_sum r r.past n all) (0Z - m) (2Z * m))

(* {1 The mean} *)

let[@def] rec marks_from (q : cells_asked) (days : day_rain list) (cells : t list) (i : t) : t =
  match cells with [] -> 0Z | w :: c -> marks_from q days c (i + 1Z) + (match mark_in (cell_asked q days i) with Some v -> v * w | None -> 0Z)
let[@def] rec marked_from (q : cells_asked) (days : day_rain list) (cells : t list) (i : t) : t =
  match cells with [] -> 0Z | w :: c -> marked_from q days c (i + 1Z) + (match mark_in (cell_asked q days i) with Some _ -> w | None -> 0Z)
let[@def] rec levels_from (q : cells_asked) (days : day_rain list) (cells : t list) (i : t) : t = match cells with [] -> 0Z | w :: c -> levels_from q days c (i + 1Z) + (if is_level (cell_asked q days i) then w else 0Z)
let[@def] rec lacks_from (q : cells_asked) (days : day_rain list) (cells : t list) (i : t) : bool =
  match cells with [] -> false | _ :: c -> lacks_from q days c (i + 1Z) || (match mark_in (cell_asked q days i) with Some _ -> false | None -> true)
let[@def] says_cells (q : cells_asked) (a : t option list) : bool =
  let days = q.each.days in let cells = q.each.cells in let known = marked_from q days cells 0Z in let s = q.each.rain_scale in
  match a with
  | [ _; m; Some why; Some k; Some l ] ->
    k = known && l = levels_from q days cells 0Z
    && (if known = 0Z then why = 1Z && (match m with Some _ -> false | None -> true) else if q.all_needed && lacks_from q days cells 0Z then why = 2Z && (match m with Some _ -> false | None -> true)
        else why = 0Z && (match m with Some m -> is_nearest (marks_from q days cells 0Z * s.a) (known * q.fine * s.b) m | None -> false))
  | _ -> false
