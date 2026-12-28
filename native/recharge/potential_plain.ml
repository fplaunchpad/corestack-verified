(* Section 5 a second time, about the bytes of the file and those that are given out. Nothing of the definition is used. Pixels are counted
   from 0. *)
open Bigint
open Bytes_plain

let[@def] pixels (b : file) : t = signed b 24Z
let[@def] density (b : file) (p : t) : t = signed b (32Z + 11Z * p)
let[@def] mark (b : file) (p : t) (k : t) : int = byte_at b (32Z + 11Z * p + 7Z + k)
(* Marks 1, 2 and 3 of a pixel. *)
let[@def] region (b : file) (p : t) : int = mark b p 1Z
let[@def] fracture (b : file) (p : t) : int = mark b p 2Z
let[@def] rock (b : file) (p : t) : int = mark b p 3Z

(* {1 Why a file is refused}  Each reason alone. *)

let[@def transparent] far (v : t) : bool = outside (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let[@def] rec some_mark (b : file) (p : t) : bool =
  p < pixels b && ((not (Stdlib.( = ) (region b p) 0 || Stdlib.( = ) (region b p) 1) || Stdlib.( < ) 2 (fracture b p) || Stdlib.( < ) 3 (rock b p)) || some_mark b (p + 1Z))
[@@decreases if p < pixels b then pixels b - p else 0Z]
let[@def] rec some_far (b : file) (p : t) : bool = p < pixels b && ((not (gone (density b p)) && far (density b p)) || some_far b (p + 1Z))
[@@decreases if p < pixels b then pixels b - p else 0Z]
let[@def] is_given (b : file) : bool = signed b 0Z = 1Z
let[@def] wrong (b : file) (why : t) : bool =
  if why = 1Z then length b <= 31Z || outside 0Z (signed b 0Z) 1Z || pixels b <= -1Z
  else if why = 51Z then 1_000_000_001Z <= pixels b
  else if why = 2Z then length b <> 32Z + 11Z * pixels b || some_mark b 0Z
  else if why = 52Z then is_given b && (far (signed b 8Z) || far (signed b 16Z))
  else if why = 53Z then is_given b && signed b 16Z - signed b 8Z <= -1Z
  else if why = 54Z then some_far b 0Z
  else false
(* The reasons in their order: what comes before each. *)
let[@def] before (why : t) : t = if why = 51Z then 1Z else if why = 2Z then 51Z else if why = 52Z then 2Z else if why = 53Z then 52Z else if why = 54Z then 53Z else 0Z
let[@def] none_to (b : file) (last : t) : bool =
  last = 0Z
  || (not (wrong b 1Z) && (last = 1Z || (not (wrong b 51Z) && (last = 51Z || (not (wrong b 2Z) && (last = 2Z || (not (wrong b 52Z) && (last = 52Z || (not (wrong b 53Z) && (last = 53Z || not (wrong b 54Z)))))))))))
let[@def] is_refused (b : file) (why : t) : bool = wrong b why && none_to b (before why)
let[@def] is_accepted (b : file) : bool = none_to b 54Z

(* {1 The limits}  [lo] and [hi] are given, or no density that counts lies outside them and each is one of these densities. *)

let[@def] counts (b : file) (p : t) : bool = Stdlib.( = ) (region b p) 1 && not (gone (density b p))
let[@def] rec all_in (b : file) (p : t) (lo : t) (hi : t) : bool = pixels b <= p || ((not (counts b p) || (lo <= density b p && density b p <= hi)) && all_in b (p + 1Z) lo hi)
[@@decreases if p < pixels b then pixels b - p else 0Z]
let[@def] rec some_is (b : file) (p : t) (v : t) : bool = p < pixels b && ((counts b p && density b p = v) || some_is b (p + 1Z) v)
[@@decreases if p < pixels b then pixels b - p else 0Z]
let[@def] rec none_counts (b : file) (p : t) : bool = pixels b <= p || (not (counts b p) && none_counts b (p + 1Z))
[@@decreases if p < pixels b then pixels b - p else 0Z]
type range = Without | Between of t * t
let[@def] limits_right (b : file) (r : range) : bool =
  match r with
  | Without -> not (is_given b) && none_counts b 0Z
  | Between (lo, hi) -> if is_given b then lo = signed b 8Z && hi = signed b 16Z else all_in b 0Z lo hi && some_is b 0Z lo && some_is b 0Z hi

(* {1 The potential} *)

(* At most 334 thousandths of the way from lo to hi; more, but at most 667 thousandths; more than that. *)
let[@def] has_score (lo : t) (hi : t) (d : t) (score : int) : bool =
  let behind (part : t) = 1_000Z * lo + part * (hi - lo) in
  match score with 1 -> 1_000Z * d <= behind 334Z | 2 -> behind 334Z < 1_000Z * d && 1_000Z * d <= behind 667Z | 3 -> behind 334Z < 1_000Z * d && behind 667Z < 1_000Z * d | _ -> false
(* From the score and the rock, as the rule lists the products: 1, 2; 3, 4; 6, 9. *)
let[@def] level (score : int) (rock : int) : int = match score, rock with (1 | 2), 1 | 1, 2 -> 1 | 3, 1 | 1, 3 | 2, 2 -> 2 | _ -> 3
(* What is given out for pixel [p]: 0 when its potential is missing. *)
let[@def] pixel_right (b : file) (r : range) (p : t) (v : int) : bool =
  if Stdlib.( <> ) (region b p) 1 || gone (density b p) || Stdlib.( = ) (fracture b p) 2 || Stdlib.( = ) (rock b p) 0 then Stdlib.( = ) v 0
  else if Stdlib.( = ) (fracture b p) 1 then Stdlib.( = ) v 1
  else match r with
    | Without -> false
    | Between (lo, hi) ->
      (has_score lo hi (density b p) 1 && Stdlib.( = ) v (level 1 (rock b p))) || (has_score lo hi (density b p) 2 && Stdlib.( = ) v (level 2 (rock b p))) || (has_score lo hi (density b p) 3 && Stdlib.( = ) v (level 3 (rock b p)))
(* One byte for each pixel from [p] on. *)
let[@def] rec all_right (b : file) (r : range) (p : t) (out : int list) : bool = match out with [] -> p = pixels b | v :: rest -> p < pixels b && pixel_right b r p v && all_right b r (p + 1Z) rest

type told = No of int | Yes of range * int list
let[@def] right (b : file) (r : told) : bool = match r with No why -> is_refused b (of_int why) | Yes (l, out) -> is_accepted b && limits_right b l && all_right b l 0Z out
