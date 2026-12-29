(* Section 2 of rule_7.md with the method [deviation]: the totals of the windows, and how far the season is from the mean of the past ones. Definition, and also
   the code. *)
open Bigint
open Word_spec
open Asked_spec

(* {1 Totals}  What the weighted rains of one day come to, or None when a cell has none. *)

let[@def] rec day_total (sum : t) (cells : t list) (rain : t option list) : t option =
  match cells, rain with w :: c, v :: r -> (match v with Some v -> day_total (sum + w * v) c r | None -> None) | _ -> Some sum
(* The days of the list are looked at one after the other. [found] of them were in the window so far. They are all different, so each day of the window is there
   when as many are found as it has. *)
let[@def] rec total_from (w : window) (cells : t list) (l : day_rain list) (found : t) (sum : t) : t option =
  match l with
  | [] -> if found = w.behind - w.from then Some sum else None
  | d :: r ->
    if w.from <= d.day && d.day < w.behind then (match day_total 0Z cells d.rain with Some v -> total_from w cells r (found + 1Z) (sum + v) | None -> None) else total_from w cells r found sum
let[@def] total_of (r : rain_asked) (w : window) : t option = total_from w r.cells r.days 0Z 0Z
let[@def] rec totals_of (r : rain_asked) (l : window list) : t option list = match l with [] -> [] | w :: rest -> total_of r w :: totals_of r rest

(* {1 The totals that are there} *)

let[@def] rec there (l : t option list) : t list = match l with [] -> [] | v :: r -> (match v with Some v -> v :: there r | None -> there r)
let[@def] rec wet (l : t list) : t = match l with [] -> 0Z | v :: r -> (if 0Z < v then 1Z else 0Z) + wet r
let[@def] rec sum (l : t list) : t = match l with [] -> 0Z | v :: r -> v + sum r
let[@def] rec squares (l : t list) : t = match l with [] -> 0Z | v :: r -> v * v + squares r

(* {1 The score}  With n totals of the sum P, the season is [ahead] / n above their mean, and the sum of (p - m)^2 is [apart] / n^2. *)

let[@def] ahead (x : t) (l : t list) : t = many l * x - sum l
let[@def] apart (l : t list) : t = many l * (many l * squares l - sum l * sum l)
(* The largest whole number whose square is at most [s], and the smallest whose square is at least [s]. *)
let[@def] root_down (s : t) : t = Value_spec.root_between (s + 1Z) (-1Z) (s + 2Z) - 1Z
let[@def] root_up (s : t) : t = Value_spec.root_between s (-1Z) (s + 1Z)
(* z a / b + 1/2, rounded down. With d = [ahead], y = [apart] and [years] for n or n - 1, z^2 is years d^2 / y, so z a / b is the root of 4 a^2 d^2 years y over 2 b y. *)
let[@def] score (s : scale) (years : t) (d : t) (y : t) : t =
  let under = 4Z * (s.a * s.a) * (d * d) * years * y in ((if 0Z <= d then root_down under else 0Z - root_up under) + s.b * y) / (2Z * (s.b * y))

(* {1 The answer}  The score or M, the reason, the number of past totals that are there, and of those above 0. A place is [level] when all totals are there, are as
   many as asked for, and those of the past are equal. *)

type told = { mark : t option; why : t; there_ : t; wet_ : t; level : bool }
let[@def] rain_reason (r : rain_asked) (x : t option) (l : t list) : t = match x with None -> 1Z | Some _ -> if many l <> many r.past then 2Z else if many l < r.least_years then 3Z else if apart l = 0Z then 4Z else 0Z
let[@def] mark_from (r : rain_asked) (x : t) (l : t list) : t = score r.rain_scale (if r.one_less then many l - 1Z else many l) (ahead x l) (apart l)
let[@def] told_of (r : rain_asked) : told =
  let x = total_of r r.season in let l = there (totals_of r r.past) in let y = rain_reason r x l in let level = y = 4Z in
  let mark = if y = 0Z then (match x with Some x -> Some (mark_from r x l) | None -> None) else if level && r.level_zero then Some 0Z else None in
  { mark; why = (if level && r.level_zero then 0Z else y); there_ = many l; wet_ = wet l; level }
let[@def] rain_figures (r : rain_asked) : t option list = let a = told_of r in [ a.mark; Some a.why; Some a.there_; Some a.wet_ ]
