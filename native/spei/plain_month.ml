(* From the reference of a month and its sum [s] to the index: steps 3 to 5 a second time. The three means are over all pairs and all threes of the list [l], in any
   order. Nothing of index_spec.ml or curve_of_spec.ml is used.

   lean/translate.py writes this file in Lean, and lean/Asked.lean says of [is_index] that it is the index of the rule, with the means, the logarithm, the sine
   and the normal distribution over the real numbers. So nothing in this file has to be held against the rule by reading. *)
open Bigint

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
let[@def] rec count_of (l : t list) : t = match l with [] -> 0Z | _ :: r -> count_of r + 1Z

(* {1 Edges}  The scale is a / b. *)

let[@def] rec entry_in (l : t list) (i : t) : t option = match l with [] -> None | x :: r -> if i <= 0Z then Some x else entry_in r (i - 1Z)
(* The edge below the index [k], for k above 0 and then for every k. When a is 100 b it is in the table, as far as this goes. *)
let[@def] edge_above (a : t) (b : t) (k : t) : t =
  match (if a = 100Z * b then entry_in (Table_spec.known_edges ()) (k - 1Z) else None) with
  | Some v -> v * 10_000_000_000_000_000Z
  | None -> Curve_spec.edge_by_sums ((2Z * k - 1Z) * b) (2Z * a)
let[@def] edge (a : t) (b : t) (k : t) : t = if 1Z <= k then edge_above a b k else 0Z - edge_above a b (1Z - k)
(* All edges from that of [j] to that of [k] are at most [e]. *)
let[@def] rec all_reached (a : t) (b : t) (e : t) (j : t) (k : t) : bool = k < j || (Curve_spec.is_reached (edge a b k) e && all_reached a b e j (k - 1Z))
[@@decreases if k < j then 0Z else k + 1Z - j]
let[@def] is_open (a : t) (b : t) (e : t) (k : t) : bool = not (Curve_spec.is_reached (edge a b k) e) && not (Curve_spec.is_missed (edge a b k) e)
(* The bounds do not decide at an edge from that of [j] to that of far + 1, and all edges before it are reached. *)
let[@def] rec some_open (a : t) (b : t) (far : t) (e : t) (j : t) : bool = j <= far + 1Z && ((all_reached a b e (0Z - far) (j - 1Z) && is_open a b e j) || some_open a b far e (j + 1Z))
[@@decreases if far + 1Z < j then 0Z else far + 2Z - j]

(* {1 The index}  What the program has for E, and whether the sum is beyond the curve. *)

let[@def] height (l : t list) (s : t) : t = Curve_spec.exponent (count_of l) s (sum_all l) (pairs l) (2Z * threes l) (Curve_spec.sine_for (count_of l) (pairs l) (2Z * threes l))
let[@def] beyond (l : t list) (s : t) : bool = Curve_spec.r_top (count_of l) s (sum_all l) (pairs l) (2Z * threes l) <= 0Z
(* [z] is the index, and [cut] is 1 when it was cut: beyond the curve, within -far to far, below and above. *)
let[@def] is_beyond (far : t) (l : t list) (z : t) (cut : t) : bool = cut = 1Z && z = (if 0Z < threes l then 0Z - far else far)
let[@def] is_within (a : t) (b : t) (far : t) (e : t) (z : t) (cut : t) : bool =
  cut = 0Z && 0Z - far <= z && z <= far && all_reached a b e (0Z - far) z && Curve_spec.is_missed (edge a b (z + 1Z)) e
let[@def] is_below (a : t) (b : t) (far : t) (e : t) (z : t) (cut : t) : bool = cut = 1Z && z = 0Z - far && Curve_spec.is_missed (edge a b (0Z - far)) e
let[@def] is_above (a : t) (b : t) (far : t) (e : t) (z : t) (cut : t) : bool = cut = 1Z && z = far && all_reached a b e (0Z - far) (far + 1Z)
let[@def] is_index (a : t) (b : t) (far : t) (l : t list) (s : t) (z : t) (cut : t) : bool =
  if beyond l s then is_beyond far l z cut else is_within a b far (height l s) z cut || is_below a b far (height l s) z cut || is_above a b far (height l s) z cut
(* The bounds do not decide. *)
let[@def] is_undecided (a : t) (b : t) (far : t) (l : t list) (s : t) : bool = not (beyond l s) && some_open a b far (height l s) (0Z - far)

(* {1 The premises of the theorems}  for_lean of build.sh says that they hold for each month with an index and each one with reason 5. *)

let[@def] is_scale (a : t) (b : t) (far : t) : bool = 1Z <= a && 1Z <= b && 1Z <= far && far * b <= 8Z * a
(* Of m sums: the pairs and the threes, so t is above -1 and below 1, and how far the sum of the month is from the mean. *)
let[@def] is_spread (m : t) (l2 : t) (l3 : t) : bool =
  (3Z <= m && 0Z < l2 && l2 <= 1_000_000_000_000_000Z) && ((m - 2Z) * l2 <= 100_000_000_000_000_000Z && 0Z - (m - 2Z) * l2 < l3 && l3 < (m - 2Z) * l2)
let[@def] is_near (m : t) (s : t) (b0 : t) : bool = 0Z - 10_000_000_000_000_000Z <= (m * s - b0) * (m - 1Z) && (m * s - b0) * (m - 1Z) <= 10_000_000_000_000_000Z
let[@def] has_curve (l : t list) (s : t) : bool = is_spread (count_of l) (pairs l) (2Z * threes l) && is_near (count_of l) s (sum_all l)
