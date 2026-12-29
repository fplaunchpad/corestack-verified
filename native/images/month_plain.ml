(* Section 5 of rule_1.md a second time: a month from images that cover several days.

   Places: 1 way, 2 and 3 its numbers, 4 by, 5 what, 6 least, 7 a, 8 b, 9 how many images, and from place 10 on the first day, the value and the span of each. *)
open Bigint
open Word_spec
open Plain
open Common_plain

let[@def] window_first (l : word list) : t = if number_at l 1Z = 0Z then number_at l 2Z else month_first (12Z * number_at l 2Z + number_at l 3Z - 1Z)
let[@def] window_behind (l : word list) : t = if number_at l 1Z = 0Z then number_at l 3Z else (let k = 12Z * number_at l 2Z + number_at l 3Z - 1Z in month_first k + month_long k)

(* {1 Days one by one} *)

(* How many of the [n] days from [day] on are in the window. *)
let[@def] rec days_among (first : t) (behind : t) (day : t) (n : t) : t = if n <= 0Z then 0Z else flag (first <= day && day < behind) + days_among first behind (day + 1Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
(* The days of an image that count. *)
type frame = { by_days : bool; start : t; stop : t }
let[@def] weight (x : frame) (day : t) (span : t) : t = if x.by_days then days_among x.start x.stop day span else span * flag (x.start <= day && day < x.stop)

(* {1 Over all images} *)

let[@def] rec belonging (x : frame) (w : word list) : t =
  match w with Word (Some day) :: Word _ :: Word (Some span) :: rest -> belonging x rest + flag (1Z <= weight x day span) | _ -> 0Z
let[@def] rec with_value (x : frame) (w : word list) : t =
  match w with Word (Some day) :: Word v :: Word (Some span) :: rest -> with_value x rest + (match v with Some _ -> flag (1Z <= weight x day span) | None -> 0Z) | _ -> 0Z
let[@def] rec weights (x : frame) (w : word list) : t =
  match w with Word (Some day) :: Word v :: Word (Some span) :: rest -> weights x rest + (match v with Some _ -> weight x day span | None -> 0Z) | _ -> 0Z
(* The sum of v c / s as a fraction: two are added over the product of what is below. *)
type fraction = { above_ : t; below_ : t }
let[@def] rec sum_of_shares (x : frame) (w : word list) : fraction =
  match w with
  | Word (Some day) :: Word v :: Word (Some span) :: rest ->
    let f = sum_of_shares x rest in
    (match v with Some v -> { above_ = f.above_ * span + v * weight x day span * f.below_; below_ = f.below_ * span } | None -> f)
  | _ -> { above_ = 0Z; below_ = 1Z }

(* {1 Which lines are a question, and the refusals} *)

let[@def] rec are_threes (w : word list) : bool =
  match w with [] -> true | day :: rest -> (match day, rest with Word (Some _), Word _ :: Word (Some _) :: more -> are_threes more | _ -> false)
let[@def] is_switch (l : word list) (i : t) : bool = number_at l i = 0Z || number_at l i = 1Z
let[@def] month_question (l : word list) : bool = all_numbers l 1Z 9Z && is_switch l 1Z && is_switch l 4Z && is_switch l 5Z && amount l = 10Z + 3Z * number_at l 9Z && are_threes (words_from l 10Z)
let[@def] month_window_wrong (l : word list) : bool =
  let p = number_at l 2Z in let q = number_at l 3Z in
  if number_at l 1Z = 0Z then no_window p q else outside 1_970Z p 2_199Z || outside 1Z q 12Z || (p = 2_199Z && q = 12Z)
(* Some image has a day or a span outside its range, or the next one begins before its last day is over. *)
let[@def] rec some_misplaced (w : word list) : bool =
  match w with
  | Word (Some day) :: Word _ :: Word (Some span) :: rest ->
    outside 0Z day 84_005Z || outside 1Z span 8Z || (match rest with Word (Some next) :: _ -> next < day + span | _ -> false) || some_misplaced rest
  | _ -> false
let[@def] rec some_large (w : word list) : bool = match w with Word (Some _) :: Word v :: Word (Some _) :: rest -> (match v with Some v -> outside (-1_000_000Z) v 1_000_000Z | None -> false) || some_large rest | _ -> false
let[@def] month_checks (l : word list) : check list =
  let w = words_from l 10Z in
  [ { code = 11Z; holds_ = month_window_wrong l }; { code = 13Z; holds_ = 1_001Z <= number_at l 9Z }; { code = 19Z; holds_ = some_misplaced w }; { code = 15Z; holds_ = some_large w };
    { code = 20Z; holds_ = outside 1Z (number_at l 6Z) 366Z }; { code = 17Z; holds_ = Figure_plain.odd_scale l 7Z } ]

(* {1 The answer} *)

let[@def] month_say (l : word list) (a : t option list) : bool =
  let w = words_from l 10Z in let x = { by_days = number_at l 4Z = 1Z; start = window_first l; stop = window_behind l } in
  let n = with_value x w in let c = weights x w in let f = sum_of_shares x w in
  let reason = if belonging x w = 0Z then 1Z else if n = 0Z then 2Z else if x.by_days && c < number_at l 6Z then 3Z else 0Z in
  let over = if number_at l 5Z = 0Z then 1Z else if x.by_days then c else 8Z * n in
  match a with
  | [ _; v; why; number; days ] ->
    Figure_plain.is_value why reason && Figure_plain.is_value number n && Figure_plain.is_value days c
    && (match v with None -> reason <> 0Z | Some r -> reason = 0Z && is_nearest (f.above_ * number_at l 7Z) (f.below_ * (over * number_at l 8Z)) r)
  | _ -> false
let[@def] month_right (l : word list) (a : t option list) : bool = ends_right (month_question l) (month_checks l) (month_say l a) a
