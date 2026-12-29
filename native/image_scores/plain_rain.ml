(* Section 2 of rule_7.md with [deviation] a second time: what is right for a question. A window is looked at one day after the other, and each day is looked for in
   the list. The score is said without a root, as the rule does. Of the definition only the types of asked_spec.ml are used. [a] are the values of an answer:
   0, the score, the reason, and two numbers of years. *)
open Bigint
open Word_spec
open Asked_spec
open Plain_range

(* {1 Totals} *)

(* The rain of the day [k], or nothing when the list has no such day. *)
let[@def] rec rain_on (k : t) (l : day_rain list) : t option list option = match l with [] -> None | d :: r -> if d.day = k then Some d.rain else rain_on k r
let[@def] rec some_unknown (cells : t list) (rain : t option list) : bool = match cells, rain with _ :: c, v :: r -> some_unknown c r || (match v with None -> true | Some _ -> false) | _ -> false
let[@def] rec weighed (cells : t list) (rain : t option list) : t = match cells, rain with w :: c, v :: r -> weighed c r + (match v with Some v -> v * w | None -> 0Z) | _ -> 0Z
let[@def] is_lost (k : t) (cells : t list) (l : day_rain list) : bool = match rain_on k l with None -> true | Some rain -> some_unknown cells rain
let[@def] fallen (k : t) (cells : t list) (l : day_rain list) : t = match rain_on k l with None -> 0Z | Some rain -> weighed cells rain
(* Of the days from [first_] up to and without [stop]: one of them is lost, and what fell on them. *)
let[@def] rec some_lost (first_ : t) (stop : t) (cells : t list) (l : day_rain list) : bool = first_ < stop && (is_lost first_ cells l || some_lost (first_ + 1Z) stop cells l)
[@@decreases if first_ < stop then stop - first_ else 0Z]
let[@def] rec all_fallen (first_ : t) (stop : t) (cells : t list) (l : day_rain list) : t = if stop <= first_ then 0Z else fallen first_ cells l + all_fallen (first_ + 1Z) stop cells l
[@@decreases if first_ < stop then stop - first_ else 0Z]
let[@def] is_unknown (r : rain_asked) (w : window) : bool = some_lost w.from w.behind r.cells r.days
let[@def] rain_in_all (r : rain_asked) (w : window) : t = all_fallen w.from w.behind r.cells r.days

(* {1 The past years} *)

let[@def] rec unknown_past (r : rain_asked) (l : window list) : bool = match l with [] -> false | w :: rest -> unknown_past r rest || is_unknown r w
let[@def] rec known_years (r : rain_asked) (l : window list) : t = match l with [] -> 0Z | w :: rest -> known_years r rest + (if is_unknown r w then 0Z else 1Z)
let[@def] rec wet_years (r : rain_asked) (l : window list) : t = match l with [] -> 0Z | w :: rest -> wet_years r rest + (if not (is_unknown r w) && 1Z <= rain_in_all r w then 1Z else 0Z)
let[@def] rec year_sum (r : rain_asked) (l : window list) : t = match l with [] -> 0Z | w :: rest -> year_sum r rest + rain_in_all r w
let[@def] rec all_have (r : rain_asked) (l : window list) (p : t) : bool = match l with [] -> true | w :: rest -> rain_in_all r w = p && all_have r rest p
let[@def] all_equal (r : rain_asked) (l : window list) : bool = match l with [] -> true | w :: rest -> all_have r rest (rain_in_all r w)
(* With n years of the sum P, the sum of (n p - P)^2, which is n^2 times that of (p - m)^2. *)
let[@def] rec spread_sum (r : rain_asked) (l : window list) (n : t) (all : t) : t = match l with [] -> 0Z | w :: rest -> spread_sum r rest n all + (n * rain_in_all r w - all) * (n * rain_in_all r w - all)

(* {1 The score}  D is d / n and V is y / (n^2 v), with v = n or n - 1. The score is at least e = (2 k - 1) b / (2 a) when, for e above 0, D >= 0 and D^2 >= e^2 V, and for e below 0,
   D >= 0 or D^2 <= e^2 V. e is never 0. *)
let[@def] reaches (s : scale) (v : t) (d : t) (y : t) (k : t) : bool =
  let e = (2Z * k - 1Z) * s.b in
  if 0Z < e then 0Z <= d && e * e * y <= 4Z * (s.a * s.a) * (d * d) * v else 0Z <= d || 4Z * (s.a * s.a) * (d * d) * v <= e * e * y
(* [k] is the largest whole number that it reaches. *)
let[@def] is_score (s : scale) (v : t) (d : t) (y : t) (k : t) : bool = reaches s v d y k && not (reaches s v d y (k + 1Z))
let[@def] divisor (r : rain_asked) : t = if r.one_less then amount_of r.past - 1Z else amount_of r.past
let[@def] is_score_of (r : rain_asked) (k : t) : bool =
  let n = amount_of r.past in let all = year_sum r r.past in is_score r.rain_scale (divisor r) (n * rain_in_all r r.season - all) (spread_sum r r.past n all) k

(* {1 What is right}  [reason_level] is the reason before [flat] is asked for. *)

let[@def] reason_level (r : rain_asked) : t =
  if is_unknown r r.season then 1Z else if unknown_past r r.past then 2Z else if amount_of r.past < r.least_years then 3Z else if all_equal r r.past then 4Z else 0Z
let[@def] is_level (r : rain_asked) : bool = reason_level r = 4Z
let[@def] reason (r : rain_asked) : t = if is_level r && r.level_zero then 0Z else reason_level r
let[@def] says_rain (r : rain_asked) (a : t option list) : bool =
  match a with
  | [ _; k; Some why; Some known; Some wet_ ] -> why = reason r && known = known_years r r.past && wet_ = wet_years r r.past && (match k with Some k -> why = 0Z && (if is_level r then k = 0Z else is_score_of r k) | None -> why <> 0Z)
  | _ -> false
