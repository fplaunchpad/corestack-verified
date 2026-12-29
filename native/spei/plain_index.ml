(* The reasons and the answer a second time. Nothing of index_spec.ml is used. What an index is, is in plain_month.ml, and lean/ proves it to be that of the rule. *)
open Bigint
open Asked_spec
open Plain
open Plain_range
open Plain_curve
open Plain_month

(* {1 One entry}  About the sum of [k] months that ends with month [i]. *)

(* The reason: the first that holds. *)
let[@def] reason (q : question) (k : t) (i : t) : t =
  let l = reference q k (i mod 12Z) in
  if not (all_there q.balance i k) then 1Z else if amount_of l < q.least then 2Z else if all_equal l then 3Z else if all_but_one l then 4Z
  else if is_undecided q.scale.a q.scale.b q.far l (run q.balance i k) then 5Z else 0Z
(* The four values from place [o] on are right for the sum of [k] months that ends with month [i]. *)
let[@def] is_entry (q : question) (a : t option list) (o : t) (k : t) (i : t) : bool =
  let why = reason q k i in
  gives a (o + 1Z) why && gives a (o + 3Z) (amount_of (reference q k (i mod 12Z)))
  && (if why = 0Z then not (is_none a o) && not (is_none a (o + 2Z)) && is_index q.scale.a q.scale.b q.far (reference q k (i mod 12Z)) (run q.balance i k) (value a o) (value a (o + 2Z)) else is_none a o && gives a (o + 2Z) 0Z)

(* {1 The three lists}  Behind the 0 come the 12 Y months from the first on, then March, June, September and December of these years, then June of the years from
   the second on. Entry [j] of a list is about the month [start + step j]. *)

let[@def] rec all_entries (q : question) (a : t option list) (o : t) (k : t) (start : t) (step : t) (n : t) : bool =
  n <= 0Z || (is_entry q a (o + 4Z * (n - 1Z)) k (start + step * (n - 1Z)) && all_entries q a o k start step (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] says (q : question) (a : t option list) : bool =
  let y = years q in
  size a = 1Z + 68Z * y && all_entries q a 1Z 1Z 0Z 1Z (12Z * y) && all_entries q a (1Z + 48Z * y) 3Z 2Z 3Z (4Z * y) && all_entries q a (1Z + 64Z * y) 12Z 17Z 12Z y
