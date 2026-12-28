(* The figures said a second time, in another way and without the functions of [tools.ml] and
   [report_spec.ml]. [plain_whole.ml] and the files before it prove that both ways agree for every input.

   Every list is read by its values alone: a value is there when it is not -10^12. Sums run from the
   first place to the last, in numbers without a bound. *)
open Values

type quotient = Tools.quotient

let[@def] here : int iarray @ immutable total -> (int -> bool) @ total stateless = fun a i -> item a i <> -1_000_000_000_000
let[@def] single : (int -> int) @ total stateless = fun _ -> 1

(* The sum of [x] over the places from [i] up to and without [n] that pass [ok]. *)
let[@def] rec add (ok : (int -> bool) @ total stateless) (x : (int -> int) @ total stateless) (i : int) (n : int) =
  if i < n then Bigint.add (if ok i then Bigint.of_int (x i) else 0Z) (add ok x (i + 1) n) else 0Z
[@@decreases let i : int = i in let n : int = n in if i < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int i) else 0Z]

let[@def] number (ok : (int -> bool) @ total stateless) (i : int) (n : int) = add ok single i n

(* {1 Which places} *)

let[@def] both : int iarray @ immutable total -> (int iarray @ immutable total -> (int -> bool) @ total stateless) @ total stateless =
  fun a b i -> item a i <> -1_000_000_000_000 && item b i <> -1_000_000_000_000

(* The value at [i] is there and belongs to the year [y] of the rule. *)
let[@def] in_year : int iarray @ immutable total -> (int iarray @ immutable total -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun season a y i -> item season i = y && item a i <> -1_000_000_000_000

let[@def] higher : int iarray @ immutable total -> (int -> (int -> bool) @ total stateless) @ total stateless =
  fun a i j -> ((both a) a) i && ((both a) a) j && item a j > item a i
let[@def] lower : int iarray @ immutable total -> (int -> (int -> bool) @ total stateless) @ total stateless =
  fun a i j -> ((both a) a) i && ((both a) a) j && item a j < item a i
let[@def] equal_to : int iarray @ immutable total -> (int -> (int -> bool) @ total stateless) @ total stateless =
  fun a x j -> (here a) j && item a j = x

module Exactly = struct
  open Bigint

  (* [q] is [unit] x [a] / [b] rounded, a half up: q - 1/2 <= unit a / b < q + 1/2. *)
  let[@def] rounds (unit : t) (a : t) (b : t) (q : t) =
    (of_int 2 * q - of_int 1) * b <= of_int 2 * unit * a && of_int 2 * unit * a < (of_int 2 * q + of_int 1) * b

  (* What a value adds to V when [t] of the [c] values are equal to it. The [t] values of a group add
     t (2c^2 + 3c - 5) - t (2t^2 + 3t - 5) together. *)
  let[@def] excess (c : t) (t : t) = of_int 2 * (c * c - t * t) + of_int 3 * (c - t)

  (* 18 (s - 1)^2 / v > crit / 10^8, for s > 0 *)
  let[@def] beyond (s : t) (v : t) (crit : int) = of_int 1_800_000_000 * (s * s - of_int 2 * s + of_int 1) > of_int crit * v

  let[@def] judge (c : t) (s : t) (v : t) (crit : int) =
    if c < of_int 5 then -1_000_000_000_000
    else if s > of_int 0 && beyond s v crit then 1
    else if s < of_int 0 && beyond (~- s) v crit then -1
    else 0

  (* {1 Slope}  [rise / steps] is less than [w], or at most [w]. *)
  let[@def] less (rise : int) (steps : int) (w : quotient) = of_int rise * of_int w.steps < of_int w.rise * of_int steps
  let[@def] at_most (rise : int) (steps : int) (w : quotient) = of_int rise * of_int w.steps <= of_int w.rise * of_int steps

  (* Of [m] pairs less than half are below [x] and at least half are up to it. At most half are below [y]
     and more than half up to it. So [x] and [y] are the two in the middle, and equal for an odd [m]. *)
  let[@def] in_the_middle (m : t) (below_x : t) (up_to_x : t) (below_y : t) (up_to_y : t) =
    of_int 2 * below_x < m && m <= of_int 2 * up_to_x && of_int 2 * below_y <= m && m < of_int 2 * up_to_y

  (* [q] is 100 times half the sum of [x] and [y], rounded: q - 1/2 <= 50 (x + y) < q + 1/2. *)
  let[@def] hundred_halves (x : quotient) (y : quotient) (q : int) =
    let c = of_int x.steps in let d = of_int y.steps in
    let sum = of_int 100 * (of_int x.rise * d + of_int y.rise * c) in
    (of_int 2 * of_int q - of_int 1) * (c * d) <= sum && sum < (of_int 2 * of_int q + of_int 1) * (c * d)
end

(* {1 Trend} *)

(* Each value against the later ones: how many are higher less how many are lower. *)
let[@def] rec balance (a : int iarray) (i : int) (n : int) =
  if i < n then Bigint.add (Bigint.sub (number ((higher a) i) (i + 1) n) (number ((lower a) i) (i + 1) n)) (balance a (i + 1) n) else 0Z
[@@decreases let i : int = i in let n : int = n in if i < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int i) else 0Z]

(* 18 times the variance, value by value and not group by group. *)
let[@def] rec variance (a : int iarray) (i : int) (n : int) =
  if i < n then Bigint.add (if (here a) i then Exactly.excess (number (here a) 0 n) (number ((equal_to a) (item a i)) 0 n) else 0Z) (variance a (i + 1) n) else 0Z
[@@decreases let i : int = i in let n : int = n in if i < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int i) else 0Z]

let[@def] trend (a : int iarray) (n : int) (crit : int) = Exactly.judge (number (here a) 0 n) (balance a 0 n) (variance a 0 n) crit

(* {1 Slope} *)

let[@def] slower : int iarray @ immutable total -> (quotient -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun a w j i -> ((both a) a) i && ((both a) a) j && Exactly.less (item a j - item a i) (j - i) w
let[@def] not_faster : int iarray @ immutable total -> (quotient -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun a w j i -> ((both a) a) i && ((both a) a) j && Exactly.at_most (item a j - item a i) (j - i) w

(* The number of pairs i < j of the first [n] places that pass. *)
let[@def] rec pairs (ok : (int -> (int -> bool) @ total stateless) @ total stateless) (n : int) =
  if 0 < n then Bigint.add (pairs ok (n - 1)) (number (ok (n - 1)) 0 (n - 1)) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] half (c : Bigint.t) = Bigint.div (Bigint.mul c (Bigint.sub c 1Z)) 2Z

(* [x] and [y] are the middle ones of the c (c - 1) / 2 quotients, and [q] is the slope. *)
let[@def] is_slope (a : int iarray) (n : int) (x : quotient) (y : quotient) (q : int) =
  let c = number (here a) 0 n in
  if Bigint.( < ) c 2Z then q = -1_000_000_000_000
  else 0 < x.steps && 0 < y.steps
    && Exactly.in_the_middle (half c) (pairs ((slower a) x) n) (pairs ((not_faster a) x) n) (pairs ((slower a) y) n) (pairs ((not_faster a) y) n)
    && Exactly.hundred_halves x y q
