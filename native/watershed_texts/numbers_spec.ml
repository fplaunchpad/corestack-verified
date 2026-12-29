(* The numbers of sections 4 and 7 of the rule that are no fractions, worked out in whole numbers without a bound. Definition.

   native/zones/lean/translate.py writes this file in Lean, and lean/Results.lean proves what lean/Asked.lean says of it over the real numbers.
   Division rounds down. *)
open Bigint

(* {1 Section 4}  Pi lies between these two numbers over 10^50. *)
let[@def] pi_low (u : unit) = 314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_510Z
let[@def] pi_high (u : unit) = 314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_511Z
let[@def] pi_unit (u : unit) = 100_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* The largest whole number k from 1 on with (2 k - 1)^2 pi A at most 100 P^2, or 0 when there is none: k is sure to fit, with the larger number for pi,
   and k + 1 is sure not to, with the smaller one. *)
let[@def] is_round (p : t) (a : t) (k : t) =
  0Z <= k && (k = 0Z || (2Z * k - 1Z) * (2Z * k - 1Z) * a * pi_high () <= 100Z * p * p * pi_unit ()) && 100Z * p * p * pi_unit () < (2Z * k + 1Z) * (2Z * k + 1Z) * a * pi_low ()

(* {1 Section 7} *)

(* Logarithms are kept in units of 1 / 10^120. *)
let[@def] unit_of (u : unit) = 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z

(* One bracket of 1 + x (1/3 + x (1/5 + ...)), and ten of them. [k] is the odd number of the first. *)
let[@def] bracket (k : t) (x : t) (y : t) = unit_of () / k + x * y / unit_of ()
let[@def] ten (k : t) (x : t) (y : t) =
  let y9 = bracket (k + 18Z) x y in
  let y8 = bracket (k + 16Z) x y9 in
  let y7 = bracket (k + 14Z) x y8 in
  let y6 = bracket (k + 12Z) x y7 in
  let y5 = bracket (k + 10Z) x y6 in
  let y4 = bracket (k + 8Z) x y5 in
  let y3 = bracket (k + 6Z) x y4 in
  let y2 = bracket (k + 4Z) x y3 in
  let y1 = bracket (k + 2Z) x y2 in
  bracket k x y1
(* The logarithm of (1 + z) / (1 - z), for z from -1/5 to 1/5: 2 z (1 + z^2 / 3 + z^4 / 5 + ... + z^178 / 179). *)
let[@def] series (z : t) =
  let x = z * z / unit_of () in
  let y8 = ten 161Z x 0Z in
  let y7 = ten 141Z x y8 in
  let y6 = ten 121Z x y7 in
  let y5 = ten 101Z x y6 in
  let y4 = ten 81Z x y5 in
  let y3 = ten 61Z x y4 in
  let y2 = ten 41Z x y3 in
  let y1 = ten 21Z x y2 in
  let y0 = ten 1Z x y1 in
  2Z * z * y0 / unit_of ()
(* The logarithm of 2 is that of 3 / 2 and that of 4 / 3. *)
let[@def] log_two (u : unit) = series (unit_of () / 5Z) + series (unit_of () / 7Z)

(* The logarithm of c / u, for u from 1 to c. [u] is doubled until c / u is at most 4 / 3: [longer] is [d] or [p] times [d], and [turns] says how often
   it was doubled for that when [p] is 2^k. [l2] is [log_two]. *)
let[@def] longer (c : t) (p : t) (d : t) = if 2Z * p * d < 3Z * c then p * d else d
let[@def] turns (c : t) (p : t) (d : t) (k : t) = if 2Z * p * d < 3Z * c then k else 0Z
let[@def] log_of (l2 : t) (c : t) (u : t) =
  let d5 = longer c 4_294_967_296Z u in
  let d4 = longer c 65_536Z d5 in
  let d3 = longer c 256Z d4 in
  let d2 = longer c 16Z d3 in
  let d1 = longer c 4Z d2 in
  let d0 = longer c 2Z d1 in
  let k = turns c 4_294_967_296Z u 32Z + turns c 65_536Z d5 16Z + turns c 256Z d4 8Z + turns c 16Z d3 4Z + turns c 4Z d2 2Z + turns c 2Z d1 1Z in
  k * l2 + series ((c - d0) * unit_of () / (c + d0))

(* u ln ((u + v) / u) + v ln ((u + v) / v), where a term with a 0 in front is 0. *)
let[@def] term (l2 : t) (c : t) (u : t) = if u <= 0Z then 0Z else u * log_of l2 c u
let[@def] two_terms (l2 : t) (u : t) (v : t) = term l2 (u + v) u + term l2 (u + v) v

(* With s and t the sums of the a and of the b, and u = a t and v = b s, 2 s t D is 2 s t ln 2 less all these terms. The answer is 1 when D is above
   [limit] / 10^6, 0 when it is below, and 2 when the two are too near to each other to tell. *)
let[@def] verdict (a1 : t) (a2 : t) (a3 : t) (a4 : t) (a5 : t) (b1 : t) (b2 : t) (b3 : t) (b4 : t) (b5 : t) (limit : t) =
  let l2 = log_two () in
  let s = a1 + a2 + a3 + a4 + a5 in
  let q = b1 + b2 + b3 + b4 + b5 in
  let all = two_terms l2 (a1 * q) (b1 * s) + two_terms l2 (a2 * q) (b2 * s) + two_terms l2 (a3 * q) (b3 * s) + two_terms l2 (a4 * q) (b4 * s) + two_terms l2 (a5 * q) (b5 * s) in
  let weight = 2Z * s * q in
  let gap = 1_000_000Z * (weight * l2 - all) - limit * weight * unit_of () in
  let doubt = 1_000_000Z * weight * 10_000_000_000Z in
  if doubt <= gap then 1Z else (if gap + doubt <= 0Z then 0Z else 2Z)
