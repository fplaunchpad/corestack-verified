(* Section 6, T from heights. Definition, from the bytes of a file to those that are given out.

   The file begins with six numbers of 8 bytes: H, W, how many numbers [east] has, how many [south] has, and the rows and columns of the map.
   Then come [east] and [south] with 8 bytes for each number, and the heights with 4 bytes each, row after row from the north, and in a row
   from the west. *)
open Text_spec
open Bytes_spec

let[@def] rows (b : characters) : int = whole (word b 0)
let[@def] cols (b : characters) : int = whole (word b 8)
let[@def] east (b : characters) (r : int) : Bigint.t = word b (48 + 8 * r)
let[@def] south (b : characters) (r : int) : Bigint.t = word b (48 + 8 * rows b + 8 * r)
(* Height [p] of the map. *)
let[@def] height (b : characters) (p : int) : int = upper b (48 + 16 * rows b + 4 * p)
let[@def] gone (v : int) : bool = v = -1_000_000

(* {1 Refusals}  1: no such file. 81 to 85 are the size, the lists, the ground, the map and a height. 0: none. *)

(* The bytes that a file with these six numbers has. *)
let[@def] due (b : characters) : Bigint.t =
  Bigint.add (Bigint.add 48Z (Bigint.mul 8Z (Bigint.add (word b 16) (word b 24)))) (Bigint.mul 4Z (Bigint.mul (word b 32) (word b 40)))
let[@def] is_side (v : Bigint.t) : bool = Bigint.( <= ) 1Z v && Bigint.( <= ) v 40_000Z
let[@def] is_ground (v : Bigint.t) : bool = Bigint.( <= ) 1_000Z v && Bigint.( <= ) v 1_000_000Z
let[@def] is_height (v : int) : bool = gone v || (-100_000 <= v && v <= 1_000_000)
let[@def] rec all_ground (b : characters) (r : int) : bool = r < 0 || rows b <= r || (is_ground (east b r) && is_ground (south b r) && all_ground b (r + 1))
[@@decreases let r : int = r in if 0 <= r && r < rows b then rows b - r else 0]
let[@def] size (b : characters) : int = whole (Bigint.mul (word b 32) (word b 40))
let[@def] rec all_heights (b : characters) (p : int) : bool = p < 0 || size b <= p || (is_height (height b p) && all_heights b (p + 1))
[@@decreases let p : int = p in if 0 <= p && p < size b then size b - p else 0]
let[@def] is_count (v : Bigint.t) : bool = Bigint.( <= ) 0Z v
let[@def] refusal (b : characters) : int =
  if Iarray.length b < 48 || not (is_count (word b 16) && is_count (word b 24) && is_count (word b 32) && is_count (word b 40)) || not (Bigint.equal (Bigint.of_int (Iarray.length b)) (due b)) then 1
  else if not (is_side (word b 0) && is_side (word b 8)) then 81
  else if not (Bigint.equal (word b 16) (word b 0) && Bigint.equal (word b 24) (word b 0)) then 82
  else if not (all_ground b 0) then 83
  else if not (Bigint.equal (word b 32) (word b 0) && Bigint.equal (word b 40) (word b 8)) then 84
  else if not (all_heights b 0) then 85
  else 0

(* {1 T} *)

(* The height at row [r] and column [c], which is height [p], and the missing one beyond the map. *)
let[@def] there (b : characters) (r : int) (c : int) (p : int) : int = if 0 <= r && r < rows b && 0 <= c && c < cols b then height b p else -1_000_000
(* The difference between the two neighbours, or twice the one to the neighbour that is there. *)
type rise = Unknown | Rise of int
let[@def] rise (before : int) (own : int) (after : int) : rise =
  if gone own || (gone before && gone after) then Unknown
  else if gone before then Rise (2 * (after - own)) else if gone after then Rise (2 * (own - before)) else Rise (after - before)

(* T is ((5 a south)^2 + (5 b east)^2) / (east south)^2 for the rises a and b, and 0 / 0 when it is missing. *)
type tangent = { above : Bigint.t; below : Bigint.t }
let[@def] square (v : Bigint.t) : Bigint.t = Bigint.mul v v
let[@def] tangent (a : rise) (b : rise) (e : Bigint.t) (s : Bigint.t) : tangent =
  match a, b with
  | Rise a, Rise b ->
    { above = Bigint.add (square (Bigint.mul (Bigint.of_int (5 * a)) s)) (square (Bigint.mul (Bigint.of_int (5 * b)) e)); below = square (Bigint.mul e s) }
  | _ -> { above = 0Z; below = 0Z }
let[@def] tangent_at (b : characters) (r : int) (c : int) (p : int) : tangent =
  let w = cols b in let own = there b r c p in
  tangent (rise (there b r (c - 1) (p - 1)) own (there b r (c + 1) (p + 1))) (rise (there b (r - 1) c (p - w)) own (there b (r + 1) c (p + w))) (east b r) (south b r)

(* {1 What is given out}  For each pixel 32 bytes: the numerator and the denominator, each in 16 bytes. *)

let[@def] low_byte (v : Bigint.t) : int = match Bigint.to_int_opt (Bigint.modulo v 256Z) with Some d -> d | None -> 0
(* The [n] lowest bytes of [v], and then [onto]. *)
let[@def] rec lowest (n : int) (v : Bigint.t) (onto : text) : text = if 0 < n then low_byte v :: lowest (n - 1) (Bigint.div v 256Z) onto else onto
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] record (t : tangent) : text = lowest 16 t.above (lowest 16 t.below [])
let[@def] rec records (b : characters) (r : int) (c : int) (p : int) : text list =
  if 0 <= p && p < size b then record (tangent_at b r c p) :: (if c + 1 < cols b then records b r (c + 1) (p + 1) else records b (r + 1) 0 (p + 1)) else []
[@@decreases let p : int = p in if 0 <= p && p < size b then size b - p else 0]

type result = Refused of int | Given of text list
let[@def] result (b : characters) : result = let why = refusal b in if why <> 0 then Refused why else Given (records b 0 0 0)
