(* Section 5, the recharge potential of pixels. Definition, from the bytes of a file to those that are given out.

   The file begins with four numbers of 8 bytes: the mark of the limits, 0 for own ones and 1 for given ones, [lo], [hi], and the number of
   pixels. Then come 11 bytes for each pixel: its density in 8 bytes, whether it is in the region, the lineament and the class of the rock. *)
open Text_spec
open Bytes_spec

let[@def] count (b : characters) : int = whole (word b 24)
let[@def] spot (i : int) : int = 32 + 11 * i
let[@def] density (b : characters) (i : int) : Bigint.t = word b (spot i)
let[@def] in_area (b : characters) (i : int) : bool = octet b (spot i + 8) = 1
(* 2 is a lineament that is missing, and 0 a rock that is. *)
let[@def] lineament (b : characters) (i : int) : int = octet b (spot i + 9)
let[@def] rock (b : characters) (i : int) : int = octet b (spot i + 10)

(* {1 Refusals}  1: no such file. 51: too many pixels. 2: the pixels are not all there, or a mark of one of them is none. 52, 53 and 54 are
   the bounds, the limits and a density. 0: none. *)

let[@def] far (v : Bigint.t) : bool = Bigint.( < ) v (-1_000_000_000_000_000Z) || Bigint.( < ) 1_000_000_000_000_000Z v
let[@def] marks_right (b : characters) (i : int) : bool = octet b (spot i + 8) <= 1 && lineament b i <= 2 && rock b i <= 3
let[@def] rec all_marks (b : characters) (i : int) : bool = i < 0 || count b <= i || (marks_right b i && all_marks b (i + 1))
[@@decreases let i : int = i in if 0 <= i && i < count b then count b - i else 0]
let[@def] rec all_near (b : characters) (i : int) : bool = i < 0 || count b <= i || ((is_missing (density b i) || not (far (density b i))) && all_near b (i + 1))
[@@decreases let i : int = i in if 0 <= i && i < count b then count b - i else 0]
let[@def] is_own (b : characters) : bool = Bigint.equal (word b 0) 0Z
let[@def] refusal (b : characters) : int =
  if Iarray.length b < 32 || not (is_own b || Bigint.equal (word b 0) 1Z) || Bigint.( < ) (word b 24) 0Z then 1
  else if Bigint.( < ) 1_000_000_000Z (word b 24) then 51
  else if Iarray.length b <> spot (count b) || not (all_marks b 0) then 2
  else if not (is_own b) && (far (word b 8) || far (word b 16)) then 52
  else if not (is_own b) && Bigint.( < ) (word b 16) (word b 8) then 53
  else if not (all_near b 0) then 54
  else 0

(* {1 The limits} *)

type limits = Without | Between of Bigint.t * Bigint.t
let[@def] wider (v : Bigint.t) (l : limits) : limits =
  match l with Without -> Between (v, v) | Between (lo, hi) -> Between ((if Bigint.( < ) v lo then v else lo), (if Bigint.( < ) hi v then v else hi))
let[@def] sets (b : characters) (i : int) : bool = in_area b i && not (is_missing (density b i))
(* Of the pixels in front of [i]. *)
let[@def] rec own_limits (b : characters) (i : int) : limits =
  if i <= 0 then Without else let l = own_limits b (i - 1) in if sets b (i - 1) then wider (density b (i - 1)) l else l
[@@decreases let i : int = i in if 0 <= i then i else 0]
let[@def] limits_of (b : characters) : limits = if is_own b then own_limits b (count b) else Between (word b 8, word b 16)

(* {1 The potential} *)

let[@def] score (lo : Bigint.t) (hi : Bigint.t) (d : Bigint.t) : int =
  let above = Bigint.mul 1_000Z (Bigint.sub d lo) in let range = Bigint.sub hi lo in
  if Bigint.( <= ) above (Bigint.mul 334Z range) then 1 else if Bigint.( <= ) above (Bigint.mul 667Z range) then 2 else 3
(* A score times a class. *)
let[@def] product (score : int) (rock : int) : int = if score = 1 then rock else if score = 2 then 2 * rock else 3 * rock
(* 0 is a potential that is missing. *)
let[@def] potential (b : characters) (l : limits) (i : int) : int =
  if not (in_area b i) || is_missing (density b i) || lineament b i = 2 || rock b i = 0 then 0
  else if lineament b i = 1 then 1
  else match l with
    | Without -> 0
    | Between (lo, hi) -> let p = product (score lo hi (density b i)) (rock b i) in if p <= 2 then 1 else if p <= 4 then 2 else 3
let[@def] rec potentials (b : characters) (l : limits) (i : int) : text = if 0 <= i && i < count b then potential b l i :: potentials b l (i + 1) else []
[@@decreases let i : int = i in if 0 <= i && i < count b then count b - i else 0]

type result = Refused of int | Given of limits * text
let[@def] result (b : characters) : result = let why = refusal b in if why <> 0 then Refused why else let l = limits_of b in Given (l, potentials b l 0)
