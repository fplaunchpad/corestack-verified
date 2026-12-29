(* Section 1 of rule_6.md: exact fractions, and the median of a list of them. Definition, and also the code. A fraction is two whole numbers, the lower one above 0. It is
   not brought to its smallest terms. *)
open Bigint

type frac = { top : t; low : t }
type scale = { a : t; b : t }

let[@def] whole (v : t) : frac = { top = v; low = 1Z }
let[@def] sum_of (x : frac) (y : frac) : frac = { top = x.top * y.low + y.top * x.low; low = x.low * y.low }
let[@def] product_of (x : frac) (y : frac) : frac = { top = x.top * y.top; low = x.low * y.low }
let[@def] mean_of (x : frac) (y : frac) : frac = { top = x.top * y.low + y.top * x.low; low = 2Z * (x.low * y.low) }
(* The answer: nearest(v a / b). *)
let[@def] rounded (v : frac) (s : scale) : t = Cell_spec.nearest (v.top * s.a) (v.low * s.b)

(* {1 Order}  Of two equal fractions the one with the smaller lower number stands first. So the list in order is one list, whatever order the fractions came in. *)

let[@def] before (x : frac) (y : frac) : bool = let u = x.top * y.low in let v = y.top * x.low in u < v || (u = v && x.low < y.low)
let[@def] rec put_in (v : frac) (l : frac list) : frac list = match l with [] -> [ v ] | w :: r -> if before w v then w :: put_in v r else v :: l
let[@def] rec in_order (l : frac list) : frac list = match l with [] -> [] | v :: r -> put_in v (in_order r)
let[@def] rec many (l : frac list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many r
(* Number [j] of a list, the first is 1. *)
let[@def] rec number (l : frac list) (j : t) : frac = match l with [] -> { top = 0Z; low = 1Z } | v :: r -> if j <= 1Z then v else number r (j - 1Z)

(* {1 The median}  [s] are [k] fractions in order: the one in the middle, or the mean of the two in the middle. *)

let[@def] middle_in (s : frac list) (k : t) : frac = let h = k / 2Z in if k mod 2Z = 1Z then number s (h + 1Z) else mean_of (number s h) (number s (h + 1Z))
let[@def] middle (l : frac list) : frac = middle_in (in_order l) (many l)
let[@def] highest_in (s : frac list) (k : t) : frac = number s k
