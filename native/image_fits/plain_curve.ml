(* Step 2 of section 4 of rule_6.md a second time: when a polynomial is the best one. It is not worked out here. curve_spec.ml gives coefficients and a lower number, and
   this says what has to be true of them: there are at most g + 1 coefficients, and what is left of the rings adds up to 0 with each of the weights 1, i, i^2, ... i^g.
   best_laws.ml proves that every other polynomial of such a degree then has a larger sum of squares, or the same values. *)
open Bigint

let[@def] rec power (i : t) (k : t) : t = if k <= 0Z then 1Z else power i (k - 1Z) * i
[@@decreases if k <= 0Z then 0Z else k]
(* The coefficients in [p] belong to i^k and the powers behind it. *)
let[@def] rec poly (p : t list) (i : t) (k : t) : t = match p with [] -> 0Z | c :: r -> poly r i (k + 1Z) + c * power i k
let[@def] rec no_more_than (p : t list) (m : t) : bool = match p with [] -> true | _ :: r -> 1Z <= m && no_more_than r (m - 1Z)
(* The sum of (under ring - p(i)) i^k over the rings, the first of which has the place [i]. *)
let[@def] rec left_over (rings : t list) (p : t list) (under : t) (k : t) (i : t) : t = match rings with [] -> 0Z | v :: r -> left_over r p under k (i + 1Z) + (under * v - poly p i 0Z) * power i k
let[@def] rec none_left (rings : t list) (p : t list) (under : t) (g : t) : bool = g < 0Z || (left_over rings p under g 0Z = 0Z && none_left rings p under (g - 1Z))
[@@decreases if g < 0Z then 0Z else g + 1Z]
let[@def] is_best (rings : t list) (g : t) (p : t list) (under : t) : bool = 0Z < under && no_more_than p (g + 1Z) && none_left rings p under g
