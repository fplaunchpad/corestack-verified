(* Step 5 and the answer a second time. Nothing of index_spec.ml is used. What the numbers of Curve_spec and Table_spec mean is said and proved in Lean. *)
open Bigint
open Asked_spec
open Plain
open Plain_range
open Plain_curve

(* {1 Edges} *)

let[@def] rec entry_in (l : t list) (i : t) : t option = match l with [] -> None | x :: r -> if i <= 0Z then Some x else entry_in r (i - 1Z)
(* The edge below the index [k], for k above 0 and then for every k. When a is 100 b it is in the table, as far as this goes. *)
let[@def] edge_above (s : scale) (k : t) : t =
  match (if s.a = 100Z * s.b then entry_in (Table_spec.known_edges ()) (k - 1Z) else None) with
  | Some v -> v * 10_000_000_000_000_000Z
  | None -> Curve_spec.edge_by_sums ((2Z * k - 1Z) * s.b) (2Z * s.a)
let[@def] edge (s : scale) (k : t) : t = if 1Z <= k then edge_above s k else 0Z - edge_above s (1Z - k)
(* All edges from that of [j] to that of [k] are at most [e]. *)
let[@def] rec all_reached (s : scale) (e : t) (j : t) (k : t) : bool = k < j || (Curve_spec.is_reached (edge s k) e && all_reached s e j (k - 1Z))
[@@decreases if k < j then 0Z else k + 1Z - j]
let[@def] is_open (s : scale) (e : t) (k : t) : bool = not (Curve_spec.is_reached (edge s k) e) && not (Curve_spec.is_missed (edge s k) e)
(* The bounds do not decide at an edge from that of [j] to that of [stop], and all edges before it are reached. *)
let[@def] rec some_open (q : question) (e : t) (j : t) : bool = j <= q.far + 1Z && ((all_reached q.scale e (0Z - q.far) (j - 1Z) && is_open q.scale e j) || some_open q e (j + 1Z))
[@@decreases if q.far + 1Z < j then 0Z else q.far + 2Z - j]

(* {1 One entry} *)

(* The numbers of a month: m, the sum of the month, those of the reference together, and the pairs and threes. *)
type month = { m : t; s : t; together : t; two : t; three : t }
let[@def] month_at (q : question) (k : t) (i : t) : month =
  let l = reference q k (i mod 12Z) in { m = amount_of l; s = run q.balance i k; together = sum_all l; two = pairs l; three = 2Z * threes l }
(* What the program has for E. *)
let[@def] height (n : month) : t = Curve_spec.exponent n.m n.s n.together n.two n.three (Curve_spec.sine_for n.m n.two n.three)
let[@def] beyond (n : month) : bool = Curve_spec.r_top n.m n.s n.together n.two n.three <= 0Z
(* The reason: the first that holds. *)
let[@def] reason (q : question) (k : t) (i : t) : t =
  let l = reference q k (i mod 12Z) in
  if not (all_there q.balance i k) then 1Z else if amount_of l < q.least then 2Z else if all_equal l then 3Z else if all_but_one l then 4Z
  else if not (beyond (month_at q k i)) && some_open q (height (month_at q k i)) (0Z - q.far) then 5Z else 0Z
(* [z] is the index, and [cut] is 1 when it was cut. *)
let[@def] is_index (q : question) (n : month) (z : t) (cut : t) : bool =
  if beyond n then cut = 1Z && z = (if 0Z < n.three then 0Z - q.far else q.far)
  else if cut = 0Z then 0Z - q.far <= z && z <= q.far && all_reached q.scale (height n) (0Z - q.far) z && Curve_spec.is_missed (edge q.scale (z + 1Z)) (height n)
  else cut = 1Z && ((z = 0Z - q.far && Curve_spec.is_missed (edge q.scale (0Z - q.far)) (height n)) || (z = q.far && all_reached q.scale (height n) (0Z - q.far) (q.far + 1Z)))
(* The four values from place [o] on are right for the sum of [k] months that ends with month [i]. *)
let[@def] is_entry (q : question) (a : t option list) (o : t) (k : t) (i : t) : bool =
  let why = reason q k i in
  gives a (o + 1Z) why && gives a (o + 3Z) (amount_of (reference q k (i mod 12Z)))
  && (if why = 0Z then not (is_none a o) && not (is_none a (o + 2Z)) && is_index q (month_at q k i) (value a o) (value a (o + 2Z)) else is_none a o && gives a (o + 2Z) 0Z)

(* {1 The three lists}  Behind the 0 come the 12 Y months from the first on, then March, June, September and December of these years, then June of the years from
   the second on. Entry [j] of a list is about the month [start + step j]. *)

let[@def] rec all_entries (q : question) (a : t option list) (o : t) (k : t) (start : t) (step : t) (n : t) : bool =
  n <= 0Z || (is_entry q a (o + 4Z * (n - 1Z)) k (start + step * (n - 1Z)) && all_entries q a o k start step (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] says (q : question) (a : t option list) : bool =
  let y = years q in
  size a = 1Z + 68Z * y && all_entries q a 1Z 1Z 0Z 1Z (12Z * y) && all_entries q a (1Z + 48Z * y) 3Z 2Z 3Z (4Z * y) && all_entries q a (1Z + 64Z * y) 12Z 17Z 12Z y
