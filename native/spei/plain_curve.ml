(* Steps 1 to 4 a second time: a sum by the places of its months, the reference year by year, and the three means over all pairs and all threes, in any order.
   Nothing of curve_of_spec.ml is used. *)
open Bigint
open Asked_spec
open Plain_range

(* {1 Sums}  Month 0 is the first of the balance. *)

(* What stands at place [i], None for a missing month and outside the list. *)
let[@def] rec at (l : t option list) (i : t) : t option = match l with [] -> None | v :: r -> if i = 0Z then v else at r (i - 1Z)
let[@def] known_at (l : t option list) (i : t) : bool = match at l i with Some _ -> true | None -> false
let[@def] value_at (l : t option list) (i : t) : t = match at l i with Some v -> v | None -> 0Z
(* The [k] months that end with month [i] are all there, *)
let[@def] rec all_there (l : t option list) (i : t) (k : t) : bool = k <= 0Z || (known_at l i && all_there l (i - 1Z) (k - 1Z))
[@@decreases if k <= 0Z then 0Z else k]
(* and add up to this. *)
let[@def] rec run (l : t option list) (i : t) (k : t) : t = if k <= 0Z then 0Z else value_at l i + run l (i - 1Z) (k - 1Z)
[@@decreases if k <= 0Z then 0Z else k]

(* {1 The reference}  The sums of [k] months that end with the calendar month [c] of the years from [y] to [until]. *)

let[@def] month_of (q : question) (c : t) (y : t) : t = 12Z * (y - q.first) + c
let[@def] rec by_years (q : question) (k : t) (c : t) (y : t) : t list =
  if q.until < y then [] else if all_there q.balance (month_of q c y) k then run q.balance (month_of q c y) k :: by_years q k c (y + 1Z) else by_years q k c (y + 1Z)
[@@decreases if q.until < y then 0Z else q.until + 1Z - y]
let[@def] reference (q : question) (k : t) (c : t) : t list = by_years q k c q.since

(* {1 Pairs and threes} *)

let[@def] larger (x : t) (y : t) : t = if x < y then y else x
let[@def] smaller (x : t) (y : t) : t = if x < y then x else y
let[@def] between (x : t) (y : t) : t = larger x y - smaller x y
let[@def] rec sum_all (l : t list) : t = match l with [] -> 0Z | x :: r -> x + sum_all r
(* The larger less the smaller, over all pairs. *)
let[@def] rec pairs_with (x : t) (l : t list) : t = match l with [] -> 0Z | y :: r -> between x y + pairs_with x r
let[@def] rec pairs (l : t list) : t = match l with [] -> 0Z | x :: r -> pairs_with x r + pairs r
(* The largest less twice the middle one plus the smallest, over all threes. *)
let[@def] bend (x : t) (y : t) (z : t) : t =
  let most = larger x (larger y z) in let least = smaller x (smaller y z) in let middle = x + y + z - most - least in most - 2Z * middle + least
let[@def] rec threes_with (x : t) (y : t) (l : t list) : t = match l with [] -> 0Z | z :: r -> bend x y z + threes_with x y r
let[@def] rec threes_from (x : t) (l : t list) : t = match l with [] -> 0Z | y :: r -> threes_with x y r + threes_from x r
let[@def] rec threes (l : t list) : t = match l with [] -> 0Z | x :: r -> threes_from x r + threes r
(* With m sums, L2 is pairs / (m (m - 1)) and L3 is 2 threes / (m (m - 1) (m - 2)): there are m (m - 1) / 2 pairs and m (m - 1) (m - 2) / 6 threes. *)

(* {1 The sorted list}  The sums of i x and of i (i - 1) x over a rising list, whose first has the place [i]. The rule gives L2 and L3 by them, too. *)

let[@def] rec rises (l : t list) : bool = match l with [] -> true | x :: r -> (match r with [] -> true | y :: _ -> x <= y) && rises r
let[@def] rec place_sum (i : t) (l : t list) : t = match l with [] -> 0Z | x :: r -> i * x + place_sum (i + 1Z) r
let[@def] rec places_sum (i : t) (l : t list) : t = match l with [] -> 0Z | x :: r -> i * (i - 1Z) * x + places_sum (i + 1Z) r

(* {1 No curve} *)

(* How often [x] stands in the list. *)
let[@def] rec like (x : t) (l : t list) : t = match l with [] -> 0Z | y :: r -> like x r + (if y = x then 1Z else 0Z)
let[@def] all_equal (l : t list) : bool = match l with [] -> true | x :: _ -> like x l = amount_of l
(* One of [l] stands [n] times in [all]. *)
let[@def] rec some_stands (l : t list) (all : t list) (n : t) : bool = match l with [] -> false | x :: r -> like x all = n || some_stands r all n
(* All but one are equal. This one is the largest or the smallest. *)
let[@def] all_but_one (l : t list) : bool = some_stands l l (amount_of l - 1Z)
