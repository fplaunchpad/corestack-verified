(* The bounds that decide the index, in whole numbers. Definition, and also the code. What it says of the real functions is proved in lean/, about this text.

   Each function gives one whole number near a real one, and lean/Asked.lean says how near. The unit is 1 / 10^36, and 1 / 10^60 inside the two sums of an edge. *)
open Bigint

let[@def] one36 (u : unit) : t = 1_000_000_000_000_000_000_000_000_000_000_000_000Z
let[@def] one60 (u : unit) : t = 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* ln 2 and the square of pi in the first unit, and the root of pi / 2 in the second, all rounded down. *)
let[@def] ln_two (u : unit) : t = 693_147_180_559_945_309_417_232_121_458_176_568Z
let[@def] pi_square (u : unit) : t = 9_869_604_401_089_358_618_834_490_999_876_151_135Z
let[@def] half_root (u : unit) : t = 1_253_314_137_315_500_251_207_882_642_405_522_626_503_493_370_304_969_158_314_961Z
let[@def] size_of (v : t) : t = if v < 0Z then 0Z - v else v

(* {1 The logarithm of p / q} *)

(* 1 / j + x (1 / (j + 2) + x (1 / (j + 4) + ...)), with [n] more terms. *)
let[@def] rec odd_parts (x : t) (j : t) (n : t) : t = if n <= 0Z then one36 () / j else one36 () / j + x * odd_parts x (j + 2Z) (n - 1Z) / one36 ()
[@@decreases if n <= 0Z then 0Z else n]
(* ln ((1 + w) / (1 - w)) is 2 (w + w^3 / 3 + w^5 / 5 + ...). *)
let[@def] ln_turned (w : t) : t = 2Z * (w * odd_parts (w * w / one36 ()) 1Z 36Z) / one36 ()
let[@def] ln_small (p : t) (q : t) : t = ln_turned ((p - q) * one36 () / (p + q))
(* [q] is doubled until p / q is below 2. *)
let[@def] rec ln_up (p : t) (q : t) (n : t) : t = if n <= 0Z then ln_small p q else if p < 2Z * q then ln_small p q else ln_two () + ln_up p (2Z * q) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] ln_of (p : t) (q : t) : t = if q <= p then ln_up p q 160Z else 0Z - ln_up q p 160Z

(* {1 The sine} *)

(* 1 - x / (2 3) (1 - x / (4 5) (1 - ...)), from the step [k] on. *)
let[@def] rec sine_parts (x : t) (k : t) (n : t) : t = if n <= 0Z then one36 () else one36 () - x * sine_parts x (k + 1Z) (n - 1Z) / (2Z * k * (2Z * k + 1Z) * one36 ())
[@@decreases if n <= 0Z then 0Z else n]
(* sin (pi v) / (pi v) for v = top / low, from 0 to 1/2. *)
let[@def] sine_of (top : t) (low : t) : t = sine_parts (pi_square () * (top * top) / (low * low)) 1Z 20Z

(* {1 E}  Of m sums the total is [b0]. [l2] is m (m - 1) L2, and [l3] is m (m - 1) (m - 2) L3. So t is l3 / under. *)

let[@def] under (m : t) (l2 : t) : t = (m - 2Z) * l2
(* The sine for |t|, or for 1 - |t| when |t| is above 1/2: sin (pi t) is the same for both. It is the same for all sums of one curve, and is worked out once. *)
let[@def] sine_for (m : t) (l2 : t) (l3 : t) : t = if 2Z * size_of l3 <= under m l2 then sine_of (size_of l3) (under m l2) else sine_of (under m l2 - size_of l3) (under m l2)
(* y is ahead / l2, and r is r_top / r_low. *)
let[@def] ahead (m : t) (s : t) (b0 : t) : t = (m * s - b0) * (m - 1Z)
let[@def] r_low (m : t) (l2 : t) : t = under m l2 * l2
let[@def] r_top (m : t) (s : t) (b0 : t) (l2 : t) (l3 : t) : t = r_low m l2 + l3 * ahead m s b0
(* What the sine for 1 - |t| has to be divided by: |t| / (1 - |t|). *)
let[@def] fold_top (m : t) (l2 : t) (l3 : t) : t = if 2Z * size_of l3 <= under m l2 then 1Z else size_of l3
let[@def] fold_low (m : t) (l2 : t) (l3 : t) : t = if 2Z * size_of l3 <= under m l2 then 1Z else under m l2 - size_of l3
(* E for r above 0. [sine] is [sine_for m l2 l3]. *)
let[@def] exponent (m : t) (s : t) (b0 : t) (l2 : t) (l3 : t) (sine : t) : t =
  if l3 = 0Z then ahead m s b0 * one36 () / l2
  else ln_of (r_top m s b0 l2 l3 * fold_top m l2 l3 * one36 ()) (r_low m l2 * fold_low m l2 l3 * sine) * under m l2 / l3

(* {1 The edges}  For e = top / low above 0. With x = e^2 / 2 and h the root of pi / 2, N(e) / (1 - N(e)) is (h A + e S) / (h A - e S), where A is e^x, the sum of
   x^i / i!, and S the sum of e^(2i) / (1 3 5 ... (2i + 1)). *)

let[@def] rec exp_parts (p : t) (q : t) (k : t) (n : t) : t = if n <= 0Z then one60 () else one60 () + p * exp_parts p q (k + 1Z) (n - 1Z) / (q * k)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec step_parts (p : t) (q : t) (k : t) (n : t) : t = if n <= 0Z then one60 () else one60 () + p * step_parts p q (k + 2Z) (n - 1Z) / (q * k)
[@@decreases if n <= 0Z then 0Z else n]
(* How many terms: for e up to 5, up to 8.5 and beyond. *)
let[@def] terms (top : t) (low : t) : t = if top <= 5Z * low then 90Z else if 2Z * top <= 17Z * low then 170Z else 320Z
let[@def] edge_from (top : t) (low : t) (a : t) (s : t) : t = ln_of (half_root () * (low * a) + one60 () * (top * s)) (half_root () * (low * a) - one60 () * (top * s))
let[@def] edge_by_sums (top : t) (low : t) : t =
  edge_from top low (exp_parts (top * top) (2Z * (low * low)) 1Z (terms top low)) (step_parts (top * top) (low * low) 3Z (terms top low))

(* {1 Both compared}  By 1 / 10^15 at least. *)

let[@def] margin (u : unit) : t = 1_000_000_000_000_000_000_000Z
let[@def] is_reached (edge : t) (e : t) : bool = edge + margin () <= e
let[@def] is_missed (edge : t) (e : t) : bool = e + margin () <= edge
