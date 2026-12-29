(* Steps 1 to 4 of section 5 of rule_8.md: the sums, the reference, and the curve from the sorted list. Definition, and also the code. *)
open Bigint
open Asked_spec

(* {1 Sums}  Those of the first [k] of the values, or None when one of them is missing or there are fewer. *)

let[@def] rec sum_of (k : t) (l : t option list) (sum : t) : t option =
  if k <= 0Z then Some sum else match l with [] -> None | v :: r -> (match v with Some v -> sum_of (k - 1Z) r (sum + v) | None -> None)
(* The sum of each month of [l]. [past] are the months before, the last one first. *)
let[@def] rec sums_of (k : t) (past : t option list) (l : t option list) : t option list = match l with [] -> [] | v :: r -> let p = v :: past in sum_of k p 0Z :: sums_of k p r

(* {1 The reference}  Of the sums [l] from the month [i] on, those of the calendar month [c], 0 for January, in the years of the reference. *)

let[@def] is_chosen (q : question) (c : t) (i : t) : bool = i mod 12Z = c && (let year = q.first + i / 12Z in q.since <= year && year <= q.until)
let[@def] rec chosen (q : question) (c : t) (i : t) (l : t option list) : t list =
  match l with [] -> [] | v :: r -> (match v with Some v -> if is_chosen q c i then v :: chosen q c (i + 1Z) r else chosen q c (i + 1Z) r | None -> chosen q c (i + 1Z) r)

(* {1 The sorted list} *)

let[@def] rec put_in (x : t) (l : t list) : t list = match l with [] -> [ x ] | y :: r -> if x <= y then x :: l else y :: put_in x r
let[@def] rec sorted (l : t list) : t list = match l with [] -> [] | x :: r -> put_in x (sorted r)
(* The sums of x, of i x and of i (i - 1) x, where the first of the list has the place [i]. *)
let[@def] rec total (l : t list) : t = match l with [] -> 0Z | x :: r -> x + total r
let[@def] rec by_place (i : t) (l : t list) : t = match l with [] -> 0Z | x :: r -> i * x + by_place (i + 1Z) r
let[@def] rec by_places (i : t) (l : t list) : t = match l with [] -> 0Z | x :: r -> i * (i - 1Z) * x + by_places (i + 1Z) r

(* {1 The curve}  [many_] sums with the total [all]. With b0, b1 and b2 of the rule, [apart] is m (m - 1) (2 b1 - b0) and [bent] is m (m - 1) (m - 2) (6 b2 - 6 b1 + b0), so
   t is bent / ((m - 2) apart). [no] is the reason why there is no curve, or 0, and [sine] is worked out only for a curve. *)

type curve = { many_ : t; all : t; apart : t; bent : t; no : t; sine : t }
let[@def] apart_of (m : t) (l : t list) : t = 2Z * by_place 0Z l - (m - 1Z) * total l
let[@def] bent_of (m : t) (l : t list) : t = 6Z * by_places 0Z l - 6Z * (m - 2Z) * by_place 0Z l + (m - 1Z) * (m - 2Z) * total l
let[@def] reason_of (least : t) (m : t) (apart : t) (bent : t) : t =
  if m < least then 2Z else if apart = 0Z then 3Z else if Curve_spec.size_of bent = Curve_spec.under m apart then 4Z else 0Z
let[@def] curve_from (least : t) (l : t list) : curve =
  let m = many l in let s = sorted l in let apart = apart_of m s in let bent = bent_of m s in let no = reason_of least m apart bent in
  { many_ = m; all = total s; apart; bent; no; sine = (if no = 0Z then Curve_spec.sine_for m apart bent else 0Z) }
(* For the sums [l] of all months. *)
let[@def] curve_of (q : question) (c : t) (l : t option list) : curve = curve_from q.least (chosen q c 0Z l)
