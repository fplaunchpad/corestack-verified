(* Step 2 of section 4 of rule_6.md: the polynomial of degree at most g that fits the rings best. Definition, and also the code.

   A polynomial is the list of its coefficients, the one without i first: [ 5; 0; 2 ] is 5 + 2 i^2. The places are 0 to n - 1.
   The polynomials 1, B1, B2, ... are made so that the sum of the products of two of them over all places is 0. Then what the rings have of one of them is a
   quotient of two sums, and the best polynomial is the sum of these parts. curve_laws.ml proves that it is the best. *)
open Bigint

(* {1 Polynomials} *)

let[@def] rec at (p : t list) (i : t) : t = match p with [] -> 0Z | c :: r -> c + i * at r i
let[@def] rec long (p : t list) : t = match p with [] -> 0Z | _ :: r -> 1Z + long r
let[@def] rec added (p : t list) (q : t list) : t list = match p with [] -> q | c :: r -> (match q with [] -> p | d :: s -> c + d :: added r s)
let[@def] rec times (v : t) (p : t list) : t list = match p with [] -> [] | c :: r -> v * c :: times v r
(* The sum of p(i) q(i) over the places from [i] up to and without [n]. *)
let[@def] rec products (p : t list) (q : t list) (i : t) (n : t) : t = if n <= i then 0Z else at p i * at q i + products p q (i + 1Z) n
[@@decreases if n <= i then 0Z else n - i]
(* The sum of ring p(i) over the rings, the first of which has the place [i]. *)
let[@def] rec along (rings : t list) (p : t list) (i : t) : t = match rings with [] -> 0Z | v :: r -> v * at p i + along r p (i + 1Z)

(* {1 Small coefficients}  A polynomial divided by a number that divides all coefficients. That there is no larger one is not needed and not proved. *)

let[@def] size_of (v : t) : t = if v < 0Z then 0Z - v else v
let[@def] rec divisor (a : t) (b : t) : t = if b <= 0Z then a else divisor b (a mod b)
[@@decreases if b <= 0Z then 0Z else b]
let[@def] rec divisor_of (p : t list) : t = match p with [] -> 0Z | c :: r -> divisor (divisor_of r) (size_of c)
let[@def] rec divides (v : t) (p : t list) : bool = match p with [] -> true | c :: r -> c mod v = 0Z && divides v r
let[@def] rec divided (v : t) (p : t list) : t list = match p with [] -> [] | c :: r -> c / v :: divided v r
let[@def] lighter (p : t list) : t list = let v = divisor_of p in if 1Z < v && divides v p then divided v p else p

(* {1 The best polynomial}  [now] is B k and [was] is B (k - 1), with the sums of their squares. [best] / [under] is the best polynomial of degree at most k. *)

type stage = { now : t list; now_size : t; was : t list; was_size : t; best : t list; under : t }
(* i B - (m / N) B - (k / N') B', times N N', with m and k the sums of the products of i B with B and with B'. *)
let[@def] following (s : stage) (n : t) : t list =
  let m = products (0Z :: s.now) s.now 0Z n in let k = products (0Z :: s.now) s.was 0Z n in
  added (times (s.now_size * s.was_size) (0Z :: s.now)) (added (times (0Z - m * s.was_size) s.now) (times (0Z - k * s.now_size) s.was))
let[@def] first_stage (rings : t list) (n : t) : stage = let one = [ 1Z ] in let size = products one one 0Z n in { now = one; now_size = size; was = []; was_size = 1Z; best = [ along rings one 0Z ]; under = size }
let[@def] rec stage (rings : t list) (n : t) (k : t) : stage =
  if k <= 0Z then first_stage rings n
  else
    let s = stage rings n (k - 1Z) in let b = lighter (following s n) in let size = products b b 0Z n in let w = along rings b 0Z in
    { now = b; now_size = size; was = s.now; was_size = s.now_size; best = added (times size s.best) (times (w * s.under) b); under = s.under * size }
[@@decreases if k <= 0Z then 0Z else k]
