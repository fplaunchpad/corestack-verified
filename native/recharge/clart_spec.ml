(* Section 6, the CLART class of pixels. Definition, from the bytes of a file to those that are given out.

   The file begins with four numbers of 8 bytes: the mark of the gap, 0 to leave it and 1 to fill it, the mark of the top, 0 for the own one and
   1 for a given one, the top, and the number of pixels. Then come 34 bytes for each pixel: whether it is in the region, its potential, and the
   numerator and the denominator of T in 16 bytes each. *)
open Text_spec
open Bytes_spec

let[@def] count (b : characters) : int = whole (word b 24)
let[@def] spot (i : int) : int = 32 + 34 * i
let[@def] in_area (b : characters) (i : int) : bool = octet b (spot i) = 1
(* 0 is a potential that is missing. *)
let[@def] potential (b : characters) (i : int) : int = octet b (spot i + 1)
let[@def] upper_part (b : characters) (i : int) : Bigint.t = wide b (spot i + 2)
(* 0 when T is missing. *)
let[@def] lower_part (b : characters) (i : int) : Bigint.t = wide b (spot i + 18)
let[@def] is_steep (b : characters) (i : int) : bool = Bigint.( < ) 0Z (lower_part b i)

(* {1 Refusals}  1: no such file. 61: too many pixels. 2: the pixels are not all there, or a mark of one of them is none. 62 and 63 are the top
   and a T. 0: none. *)

(* The greatest number that divides both. *)
let[@def] rec common (a : Bigint.t) (b : Bigint.t) : Bigint.t = if Bigint.( <= ) b 0Z then a else common b (Bigint.modulo a b)
[@@decreases if Bigint.( <= ) b 0Z then 0Z else b]
let[@def] finest (u : unit) : Bigint.t = 16_000_000_000_000_000_000_000_000Z
(* The denominator of n / d in lowest terms is at most 1.6 10^25. *)
let[@def] is_plain (n : Bigint.t) (d : Bigint.t) : bool =
  Bigint.( <= ) d (finest ()) || (let g = common d n in Bigint.( < ) 0Z g && Bigint.( <= ) (Bigint.div d g) (finest ()))
let[@def] is_slope (n : Bigint.t) (d : Bigint.t) : bool = Bigint.( <= ) n (Bigint.mul 242_000_000Z d) && is_plain n d
let[@def] marks_right (b : characters) (i : int) : bool = octet b (spot i) <= 1 && potential b i <= 3
let[@def] rec all_marks (b : characters) (i : int) : bool = i < 0 || count b <= i || (marks_right b i && all_marks b (i + 1))
[@@decreases let i : int = i in if 0 <= i && i < count b then count b - i else 0]
let[@def] rec all_slopes (b : characters) (i : int) : bool =
  i < 0 || count b <= i || ((not (is_steep b i) || is_slope (upper_part b i) (lower_part b i)) && all_slopes b (i + 1))
[@@decreases let i : int = i in if 0 <= i && i < count b then count b - i else 0]
let[@def] is_mark (v : Bigint.t) : bool = Bigint.equal v 0Z || Bigint.equal v 1Z
let[@def] is_own (b : characters) : bool = Bigint.equal (word b 8) 0Z
let[@def] refusal (b : characters) : int =
  if Iarray.length b < 32 || not (is_mark (word b 0)) || not (is_mark (word b 8)) || Bigint.( < ) (word b 24) 0Z then 1
  else if Bigint.( < ) 1_000_000_000Z (word b 24) then 61
  else if Iarray.length b <> spot (count b) || not (all_marks b 0) then 2
  else if not (is_own b) && (Bigint.( < ) (word b 16) 0Z || Bigint.( < ) 1_000_000Z (word b 16)) then 62
  else if not (all_slopes b 0) then 63
  else 0

(* {1 The steepest slope}  Tm as a fraction. *)

type height = { n : Bigint.t; d : Bigint.t }
let[@def] rec steepest (b : characters) (i : int) : height =
  if i <= 0 then { n = 0Z; d = 1Z }
  else begin
    let m = steepest b (i - 1) in
    if in_area b (i - 1) && is_steep b (i - 1) then begin
      let n = upper_part b (i - 1) in let d = lower_part b (i - 1) in
      if Bigint.( < ) (Bigint.mul m.n d) (Bigint.mul n m.d) then { n; d } else m end
    else m end
[@@decreases let i : int = i in if 0 <= i then i else 0]
let[@def] top_of (b : characters) : height = if is_own b then steepest b (count b) else { n = Bigint.mul (word b 16) (word b 16); d = 100_000_000Z }

(* {1 The class} *)

(* 255 is a class that is missing, and 0 is no class. [here] is T and [top] is Tm. *)
let[@def] class_of (fill : bool) (potential : int) (here : height) (top : height) : int =
  let t = Bigint.mul here.n top.d in let m = Bigint.mul top.n here.d in
  if Bigint.( < ) (Bigint.mul 9Z m) (Bigint.mul 100Z t) then 5
  else if Bigint.( < ) 0Z top.n && Bigint.( <= ) m (Bigint.mul 16Z t) then 4
  else if Bigint.( <= ) (Bigint.mul 25Z t) m then potential
  else if potential = 2 || fill then potential
  else 0
let[@def] class_at (b : characters) (top : height) (i : int) : int =
  if not (in_area b i) || potential b i = 0 || not (is_steep b i) then 255
  else class_of (Bigint.equal (word b 0) 1Z) (potential b i) { n = upper_part b i; d = lower_part b i } top
let[@def] rec classes (b : characters) (top : height) (i : int) : text = if 0 <= i && i < count b then class_at b top i :: classes b top (i + 1) else []
[@@decreases let i : int = i in if 0 <= i && i < count b then count b - i else 0]

type result = Refused of int | Given of height * text
let[@def] result (b : characters) : result = let why = refusal b in if why <> 0 then Refused why else let m = top_of b in Given (m, classes b m 0)
