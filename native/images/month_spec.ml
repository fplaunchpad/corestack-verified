(* Section 5 of rule_1.md: a month from images that cover several days. Definition.

   A question is [5 way p q by what least a b n] and [n] images, each its first day, its value and its span in days. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec

(* [way] is 0 for a window from day [p] to day [q], and 1 for month [q] of year [p]. *)
let[@def] month_ways (way : t) (p : t) (q : t) : ways = if way = 0Z then One { from = p; behind = q } else Months (p, q, 1Z)
let[@def] window_in (x : ways) : window = match windows_of x with w :: _ -> w | [] -> { from = 0Z; behind = 0Z }

type sum = { first_ : t; value_ : t option; span : t }
let[@def] rec are_sums (l : word list) : bool = match l with [] -> true | Word (Some _) :: Word _ :: Word (Some _) :: rest -> are_sums rest | _ -> false
let[@def] rec sums_of (l : word list) : sum list = match l with Word (Some first_) :: Word value_ :: Word (Some span) :: rest -> { first_; value_; span } :: sums_of rest | _ -> []

(* {1 The days that count}  [by] is 0 for start and 1 for days. An image belongs to the window when it has days that count. *)

let[@def] smaller (v : t) (w : t) : t = if v < w then v else w
let[@def] larger (v : t) (w : t) : t = if v < w then w else v
let[@def] shared_days (w : window) (x : sum) : t = larger 0Z (smaller (x.first_ + x.span) w.behind - larger x.first_ w.from)
let[@def] days_counted (by : t) (w : window) (x : sum) : t = if by = 1Z then shared_days w x else if w.from <= x.first_ && x.first_ < w.behind then x.span else 0Z

(* Over all images: how many belong, how many of these have a value, their days, and the sum of v c / s in parts of 840, which each span from 1 to 8 divides. *)
type found = { belong : t; number_ : t; days : t; parts : t }
let[@def] rec found_in (by : t) (w : window) (l : sum list) : found =
  match l with
  | [] -> { belong = 0Z; number_ = 0Z; days = 0Z; parts = 0Z }
  | x :: rest ->
    let f = found_in by w rest in let c = days_counted by w x in
    if c = 0Z then f
    else
      match x.value_ with
      | None -> { belong = f.belong + 1Z; number_ = f.number_; days = f.days; parts = f.parts }
      | Some v -> { belong = f.belong + 1Z; number_ = f.number_ + 1Z; days = f.days + c; parts = f.parts + v * c * (840Z / x.span) }

(* {1 The answer}  [what] is 0 for total and 1 for mean. The figure, its reason, n and C. *)

let[@def] month_figure (by : t) (what : t) (f : found) : exact = { over_ = f.parts; under = (if what = 0Z then 840Z else if by = 1Z then 840Z * f.days else 840Z * (8Z * f.number_)) }
let[@def] month_reason (by : t) (least : t) (f : found) : t = if f.belong = 0Z then 1Z else if f.number_ = 0Z then 2Z else if by = 1Z && f.days < least then 3Z else 0Z

type month_asked = { ways : ways; by : t; what_ : t; least : t; a_ : t; b_ : t }
let[@def] rec sums_many (l : sum list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + sums_many rest
(* Each day and span is in its range, and no image begins before the one in front of it has ended. *)
let[@def] rec sums_fine (l : sum list) : bool =
  match l with [] -> true | x :: rest -> is_day x.first_ && from_to 1Z x.span 8Z && (match rest with [] -> true | y :: _ -> x.first_ + x.span <= y.first_) && sums_fine rest
let[@def] rec sums_within (l : sum list) : bool = match l with [] -> true | x :: rest -> (match x.value_ with Some v -> from_to (-1_000_000Z) v 1_000_000Z | None -> true) && sums_within rest
(* Reasons: 11 Window, 13 Size, 19 Image, 15 Value, 20 Least, 17 Scale. *)
let[@def] month_refusal (q : month_asked) (l : sum list) : t =
  if bad_ways q.ways then 11Z
  else if not (sums_many l <= 1_000Z) then 13Z
  else if not (sums_fine l) then 19Z
  else if not (sums_within l) then 15Z
  else if not (from_to 1Z q.least 366Z) then 20Z
  else if not (is_factor q.a_ && is_factor q.b_) then 17Z
  else 0Z
let[@def] month_answer (q : month_asked) (l : sum list) : t option list =
  let f = found_in q.by (window_in q.ways) l in let why = month_reason q.by q.least f in
  [ (if why = 0Z then Some (scaled q.a_ q.b_ (month_figure q.by q.what_ f)) else None); Some why; Some f.number_; Some f.days ]
let[@def] month_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some way) :: Word (Some p) :: Word (Some q) :: Word (Some by) :: Word (Some what_) :: Word (Some least) :: Word (Some a_) :: Word (Some b_) :: Word (Some n) :: rest ->
    let sums = sums_of rest in
    if not (is_choice way && is_choice by && is_choice what_ && are_sums rest && sums_many sums = n) then refuse 2Z
    else let asked = { ways = month_ways way p q; by; what_; least; a_; b_ } in let why = month_refusal asked sums in if why <> 0Z then refuse why else Some 0Z :: month_answer asked sums
  | _ -> refuse 2Z
