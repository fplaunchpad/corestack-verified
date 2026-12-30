(* The bounds that decide the score of the rain with a gamma distribution, in whole numbers: steps 1 to 5 of `gamma` in section 2 of rule_7.md. Definition, and also
   the code. lean/translate.py writes this file in Lean, and lean/Asked.lean says what it has to do with the real functions of the rule.

   [l] are the totals of the past windows, dry ones too, and [x] is the total of the window that is asked for. The logarithm, the two sums of the normal
   distribution and the root of pi / 2 are those of native/spei/curve_spec.ml. The unit is 1 / 10^36, and 1 / 10^60 inside the sums. *)
open Bigint

(* {1 The past totals}  Those above 0 are wet. *)

let[@def] rec past_count (l : t list) : t = match l with [] -> 0Z | _ :: r -> past_count r + 1Z
let[@def] rec wet_count (l : t list) : t = match l with [] -> 0Z | p :: r -> if 0Z < p then wet_count r + 1Z else wet_count r
let[@def] rec wet_total (l : t list) : t = match l with [] -> 0Z | p :: r -> if 0Z < p then p + wet_total r else wet_total r
(* The sum of ln (m / p) over the wet totals, where the mean m is total / count. This is count times g of the rule. *)
let[@def] rec wet_gap (total : t) (count : t) (l : t list) : t =
  match l with [] -> 0Z | p :: r -> if 0Z < p then Curve_spec.ln_of total (count * p) + wet_gap total count r else wet_gap total count r

(* {1 The shape}  It is the number with 12 g a^2 = 6 a + 1, and [is_under] holds up to it. *)

let[@def] is_under (gap : t) (count : t) (a : t) : bool =
  12Z * (gap * (a * a)) <= count * Curve_spec.one36 () * (6Z * (a * Curve_spec.one36 ()) + Curve_spec.one36 () * Curve_spec.one36 ())
(* The place between [low] and [high] up to which it holds, after [n] halvings. *)
let[@def] rec halved (gap : t) (count : t) (low : t) (high : t) (n : t) : t =
  if n <= 0Z then low else if is_under gap count ((low + high) / 2Z) then halved gap count ((low + high) / 2Z) high (n - 1Z) else halved gap count low ((low + high) / 2Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* A little below the shape, by less than one part in 10^24. *)
let[@def] shape_of (gap : t) (count : t) : t =
  let a = halved gap count 0Z (10_001Z * Curve_spec.one36 ()) 140Z in a - a / 10_000_000_000_000_000_000_000_000Z - 1Z
(* The shapes for which the bounds are proved to be narrow, from 1/25 to 10,001. *)
let[@def] has_shape (gap : t) (count : t) : bool = is_under gap count (Curve_spec.one36 () / 25Z) && not (is_under gap count (10_001Z * Curve_spec.one36 ()))

(* {1 The gamma distribution}  With r = p / q for the rain as a share of the mean, G(r) is e^(a (ln (r / w) + w - r)) T(r) / T(w) G(w), where T(r) is
   1 + r a / (a + 1) (1 + r a / (a + 2) (1 + ...)). At w = 7/5 + 66/a and beyond, G is 1 but for e^-33. *)

let[@def] ln_long (p : t) (q : t) : t = if q <= p then Curve_spec.ln_up p q 30_000Z else 0Z - Curve_spec.ln_up q p 30_000Z
let[@def] rec series (p : t) (q : t) (a : t) (j : t) (n : t) : t =
  if n <= 0Z then Curve_spec.one60 () else Curve_spec.one60 () + p * a * series p q a (j + 1Z) (n - 1Z) / (q * (a + Curve_spec.one36 () * j))
[@@decreases if n <= 0Z then 0Z else n]
(* From the place 2 r a on each term is at most half of the one before, and 60 more are taken. *)
let[@def] many_terms (p : t) (q : t) (a : t) : t = 2Z * (p * a) / (q * Curve_spec.one36 ()) + 62Z
let[@def] far_top (a : t) : t = 7Z * a + 330Z * Curve_spec.one36 ()
let[@def] far_low (a : t) : t = 5Z * a
let[@def] exponent_for (p : t) (q : t) (a : t) : t =
  a * (Curve_spec.ln_of (p * far_low a) (q * far_top a) + (far_top a * q - p * far_low a) * Curve_spec.one36 () / (far_low a * q)) / Curve_spec.one36 ()
(* ln G. *)
let[@def] ln_gamma (p : t) (q : t) (a : t) : t =
  if q * far_top a <= p * far_low a then 0Z
  else exponent_for p q a + ln_long (series p q a 1Z (many_terms p q a)) (series (far_top a) (far_low a) a 1Z (many_terms (far_top a) (far_low a) a))
(* The same for a question, 0 for a window without rain. It is worked out once. *)
let[@def] given (x : t) (l : t list) : t =
  if x <= 0Z then 0Z else ln_gamma (x * wet_count l) (wet_total l) (shape_of (wet_gap (wet_total l) (wet_count l) l) (wet_count l))

(* {1 The normal distribution}  N(top / low) is (A + B) / (2 A), for [top] below 0 too, up to 6 on both sides. *)

let[@def] half_a (top : t) (low : t) : t = Curve_spec.half_root () * (low * Curve_spec.exp_parts (top * top) (2Z * (low * low)) 1Z 90Z)
let[@def] half_b (top : t) (low : t) : t = Curve_spec.one60 () * (top * Curve_spec.step_parts (top * top) (low * low) 3Z 90Z)

(* {1 Both compared}  H is q + (1 - q) G, cut to 10^-6 and 1 - 10^-6, with q = (many - wet) / many. [lng] is [given]. The fraction u / v is at most H, or above it. *)

let[@def] slack (u : unit) : t = 10_000_000_000_000_000_000_000Z
let[@def] share_ln (many : t) (wet : t) (u : t) (v : t) : t = ln_long (u * many - (many - wet) * v) (v * wet)
let[@def] is_at_most (x : t) (many : t) (wet : t) (lng : t) (u : t) (v : t) : bool =
  1_000_000Z * u <= 999_999Z * v && (1_000_000Z * u <= v || u * many <= (many - wet) * v || (0Z < x && share_ln many wet u v + slack () <= lng))
let[@def] is_above (x : t) (many : t) (wet : t) (lng : t) (u : t) (v : t) : bool =
  999_999Z * v < 1_000_000Z * u || (v < 1_000_000Z * u && (many - wet) * v < u * many && (x <= 0Z || lng + slack () <= share_ln many wet u v))
(* With 10^-15 for the error of N. *)
let[@def] reached_by (x : t) (many : t) (wet : t) (lng : t) (a : t) (b : t) : bool =
  is_at_most x many wet lng ((a + b) * 1_000_000_000_000_000Z + 2Z * a) (2Z * a * 1_000_000_000_000_000Z)
let[@def] missed_by (x : t) (many : t) (wet : t) (lng : t) (a : t) (b : t) : bool =
  is_above x many wet lng ((a + b) * 1_000_000_000_000_000Z - 2Z * a) (2Z * a * 1_000_000_000_000_000Z)
(* N at the edge below the index [k] is at most H, or above it. The edge is (2 k - 1) b / (2 a). *)
let[@def] edge_top (b : t) (k : t) : t = (2Z * k - 1Z) * b
let[@def] reached_at (a : t) (b : t) (x : t) (many : t) (wet : t) (lng : t) (k : t) : bool =
  edge_top b k < 0Z - 12Z * a || (edge_top b k <= 12Z * a && reached_by x many wet lng (half_a (edge_top b k) (2Z * a)) (half_b (edge_top b k) (2Z * a)))
let[@def] missed_at (a : t) (b : t) (x : t) (many : t) (wet : t) (lng : t) (k : t) : bool =
  12Z * a < edge_top b k || (0Z - 12Z * a <= edge_top b k && missed_by x many wet lng (half_a (edge_top b k) (2Z * a)) (half_b (edge_top b k) (2Z * a)))

(* {1 The index} *)

let[@def] is_index (a : t) (b : t) (x : t) (l : t list) (k : t) : bool =
  reached_at a b x (past_count l) (wet_count l) (given x l) k && missed_at a b x (past_count l) (wet_count l) (given x l) (k + 1Z)
(* The bounds do not decide at the edge below [k]. *)
let[@def] is_open (a : t) (b : t) (x : t) (l : t list) (k : t) : bool =
  not (reached_at a b x (past_count l) (wet_count l) (given x l) k) && not (missed_at a b x (past_count l) (wet_count l) (given x l) k)
(* The shape is one for which nothing is proved. *)
let[@def] no_shape (x : t) (l : t list) : bool = 0Z < x && not (has_shape (wet_gap (wet_total l) (wet_count l) l) (wet_count l))

let[@def] rec some_open (a : t) (b : t) (x : t) (l : t list) (j : t) (stop : t) : bool = j <= stop && (is_open a b x l j || some_open a b x l (j + 1Z) stop)
[@@decreases if stop < j then 0Z else stop + 1Z - j]
(* [k] is the index when [why] is 0. With 5 there is none, as the shape is outside, or the bounds do not decide at an edge from -6 to 6. *)
let[@def] is_answer (a : t) (b : t) (x : t) (l : t list) (k : t) (why : t) : bool =
  if why = 0Z then not (no_shape x l) && is_index a b x l k else why = 5Z && (no_shape x l || some_open a b x l (0Z - 6Z * a) (6Z * a + 1Z))

(* {1 The premises of the theorems} *)

let[@def] is_scale (a : t) (b : t) : bool = 1Z <= a && 1Z <= b && a <= 1_000_000_000Z && b <= 1_000_000_000Z
let[@def] larger (x : t) (y : t) : t = if x < y then y else x
let[@def] smaller (x : t) (y : t) : t = if x < y then x else y
let[@def] rec most (l : t list) : t = match l with [] -> 0Z | p :: r -> larger p (most r)
let[@def] rec least (l : t list) : t = match l with [] -> 0Z | p :: r -> smaller p (least r)
(* [p] beside the smallest of the wet totals behind it, which is 0 when there is none. *)
let[@def] wet_smaller (p : t) (v : t) : t = if p <= 0Z then v else if v <= 0Z then p else smaller p v
let[@def] rec wet_least (l : t list) : t = match l with [] -> 0Z | p :: r -> wet_smaller p (wet_least r)
(* No total is below 0 or above 10^24, there are at most 200, and two wet ones differ. *)
let[@def] is_past (l : t list) : bool = 0Z <= least l && most l <= 1_000_000_000_000_000_000_000_000Z && past_count l <= 200Z && 0Z < wet_least l && wet_least l < most l
let[@def] is_question (a : t) (b : t) (x : t) (l : t list) : bool = is_scale a b && 0Z <= x && x <= 1_000_000_000_000_000_000_000_000Z && is_past l
