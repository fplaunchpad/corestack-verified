(* Section 1 of rule_6.md a second time: the median of a list of fractions, without putting it in order. Of the definition only the type of a fraction is used. *)
open Bigint
open Frac_spec

let[@def] same_value (v : frac) (w : frac) : bool = v.top * w.low = w.top * v.low
let[@def] smaller_value (v : frac) (w : frac) : bool = v.top * w.low < w.top * v.low
(* [v] comes in front of [w]. Of two equal ones it is the one with the smaller lower number: any order of equal ones would do, and with this one the median is always
   the same pair of numbers. *)
let[@def] in_front_of (v : frac) (w : frac) : bool = smaller_value v w || (same_value v w && v.low < w.low)
let[@def] rec size_of (l : frac list) : t = match l with [] -> 0Z | _ :: r -> size_of r + 1Z
let[@def] rec in_front (w : frac) (l : frac list) : t = match l with [] -> 0Z | v :: r -> in_front w r + Plain.flag (in_front_of v w)
let[@def] rec at_back (w : frac) (l : frac list) : t = match l with [] -> 0Z | v :: r -> at_back w r + Plain.flag (in_front_of w v)
(* [w] is number [j] of [l]: fewer than [j] come in front of it, and no more come behind it than behind number [j]. *)
let[@def] has_place (l : frac list) (j : t) (w : frac) : bool = in_front w l < j && at_back w l <= size_of l - j
(* The first in [l] of which this holds. *)
let[@def] rec at_place (all : frac list) (j : t) (l : frac list) : frac = match l with [] -> { top = 0Z; low = 1Z } | v :: r -> if has_place all j v then v else at_place all j r
(* Of 1, 2, 3, ... k the numbers (k + 1) / 2 and k / 2 + 1, both rounded down, are the one in the middle, or the two. *)
let[@def] centre (l : frac list) : frac =
  let k = size_of l in let i = (k + 1Z) / 2Z in let j = k / 2Z + 1Z in
  if i = j then at_place l i l else (let v = at_place l i l in let w = at_place l j l in { top = v.top * w.low + w.top * v.low; low = 2Z * (v.low * w.low) })
