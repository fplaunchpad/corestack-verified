(* The rounding of the rule, in whole numbers without a bound.

   [Rounding.nearest] of the library is the same rounding for numerators, divisors and quotients
   that are numbers of OCaml. Here products go up to 10^22, and a share up to 10^20. *)
open Bigint

(* {1 Definition} *)

(* [q] is R(a, b): the largest whole number that is at most a/b + 1/2. *)
let[@def] is_r (a : t) (b : t) (q : t) =
  of_int 2 * q * b <= of_int 2 * a + b && of_int 2 * a + b < of_int 2 * q * b + of_int 2 * b

(* {1 Laws} *)

type positive = {b : t | of_int 0 < b}

(* There is one. *)
let (unique @ total) (a : t) (b : positive) (q : {q : t | is_r a b q}) (p : {p : t | is_r a b p}) : {u : unit | p = q} =
  is_r_def a b q; is_r_def a b p;
  if p < q then () else if q < p then () else ()

(* It is what the library calls nearest, where that can be said. *)
let (as_nearest @ total) (a : int) (b : int) (q : int) :
    {u : unit | is_r (of_int a) (of_int b) (of_int q) === Rounding.rounds Rounding.Nearest a b q} =
  is_r_def (of_int a) (of_int b) (of_int q); Rounding.rounds_def Rounding.Nearest a b q; Rounding.Exact.nearest_def a b q

(* Between two whole numbers when the quotient is. *)
let (stays @ total) (low : t) (high : t) (a : t) (b : {b : positive | low * b <= a && a <= high * b})
    (q : {q : t | is_r a b q}) : {u : unit | low <= q && q <= high} =
  is_r_def a b q;
  if q < low then () else if high < q then () else ()

(* Equal quotients are rounded alike. *)
let (alike @ total) (a : t) (b : positive) (c : t) (d : {d : positive | a * d = c * b}) (q : {q : t | is_r a b q}) :
    {u : unit | is_r c d q} =
  is_r_def a b q; is_r_def c d q;
  let (times @ total) (x : t) (y : {y : t | x <= y}) (z : positive) : {u : unit | x * z <= y * z} = () in
  times (of_int 2 * q * b) (of_int 2 * a + b) d;
  if of_int 2 * c + d < of_int 2 * q * d then () else ();
  if of_int 2 * q * d + of_int 2 * d <= of_int 2 * c + d then
    times (of_int 2 * q * d + of_int 2 * d) (of_int 2 * c + d) b else ()

(* {1 Code} *)

let (r_of @ total) (a : t) (b : positive) : {q : t | is_r a b q} =
  let q = (of_int 2 * a + b) / (of_int 2 * b) in
  ghost_ (is_r_def a b q);
  q

(* The same as a number of OCaml, for a quotient within 4 x 10^18 of 0. *)
let (small_r @ total) (a : t) (b : {b : positive | of_int (-4_000_000_000_000_000_000) * b <= a && a <= of_int 4_000_000_000_000_000_000 * b}) :
    {q : int | is_r a b (of_int q)} =
  let q = r_of a b in
  ghost_ (stays (of_int (-4_000_000_000_000_000_000)) (of_int 4_000_000_000_000_000_000) a b q);
  match to_int_opt q with Some n -> n | None -> 0
