(* Section 2 of the rule a second time, about the numbers of the file and the bytes of the answer. The definition is not used here, but for the bounds
   of an angle, of which lean/Bounds.lean says what they mean. *)
open Number_spec
open Plain
module B = Bigint

(* {1 The map}  With its height and width, and the pixel in row [r] and column [c], counted from the end of the file. *)

let[@def] high (b : bytes) : B.t = whole b 1
let[@def] wide (b : bytes) : B.t = whole b 2
let[@def] level (b : bytes) (r : int) (c : int) : B.t = whole b (as_int (B.add (B.sub (B.of_int (count b)) (B.mul (B.sub (high b) (B.of_int r)) (wide b))) (B.of_int c)))
let[@def] stands (b : bytes) (r : int) (c : int) : bool =
  0 <= r && B.( < ) (B.of_int r) (high b) && 0 <= c && B.( < ) (B.of_int c) (wide b) && not (B.equal (level b r c) (no_value ()))

(* {1 Between two ends}  The ends of a row are the two neighbours of the pixel, or the pixel itself where a neighbour is not there. The same in the
   column. How far they are apart in pixels, how much lower the second is than the first, and how far apart they are in mm. *)

let[@def] west (b : bytes) (r : int) (c : int) : int = if stands b r (c - 1) then c - 1 else c
let[@def] east (b : bytes) (r : int) (c : int) : int = if stands b r (c + 1) then c + 1 else c
let[@def] north (b : bytes) (r : int) (c : int) : int = if stands b (r - 1) c then r - 1 else r
let[@def] south (b : bytes) (r : int) (c : int) : int = if stands b (r + 1) c then r + 1 else r
let[@def] fall_east (b : bytes) (r : int) (c : int) : B.t = B.sub (level b r (west b r c)) (level b r (east b r c))
let[@def] fall_north (b : bytes) (r : int) (c : int) : B.t = B.sub (level b (south b r c) c) (level b (north b r c) c)
let[@def] way_east (b : bytes) (r : int) (c : int) : B.t = B.mul (B.of_int (east b r c - west b r c)) (whole b (7 + r))
let[@def] way_north (b : bytes) (r : int) (c : int) : B.t = B.mul (B.of_int (south b r c - north b r c)) (whole b (7 + as_int (high b) + r))
let[@def] no_way (b : bytes) (r : int) (c : int) : bool = not (stands b r c) || east b r c = west b r c || south b r c = north b r c
let[@def] level_ground (b : bytes) (r : int) (c : int) : bool = B.equal (fall_east b r c) 0Z && B.equal (fall_north b r c) 0Z
(* The two falls for the same distance. *)
let[@def] to_east (b : bytes) (r : int) (c : int) : B.t = B.mul (fall_east b r c) (way_north b r c)
let[@def] to_north (b : bytes) (r : int) (c : int) : B.t = B.mul (fall_north b r c) (way_east b r c)

(* {1 The sector}  Sector [k] has its middle at [k] times 45 degrees, in the direction that goes [east_of k] to the east and [north_of k] to the north.
   A direction is in it when it lies less than 22.5 degrees to a side: with the tangent, off / go < root of 2 - 1. *)

let[@def] east_of (k : int) : B.t = if k = 0 || k = 4 then 0Z else if 1 <= k && k <= 3 then 1Z else -1Z
let[@def] north_of (k : int) : B.t = if k = 2 || k = 6 then 0Z else if 3 <= k && k <= 5 then -1Z else 1Z
let[@def] near_middle (go : B.t) (off : B.t) : bool = B.( < ) 0Z go && B.( < ) (B.mul (B.add go off) (B.add go off)) (B.mul 2Z (B.mul go go))
let[@def] in_sector (k : int) (x : B.t) (y : B.t) : bool =
  let go = B.add (B.mul (east_of k) x) (B.mul (north_of k) y) in let off = B.sub (B.mul (north_of k) x) (B.mul (east_of k) y) in
  0 <= k && k <= 7 && near_middle go (if B.( < ) off 0Z then B.neg off else off)

(* {1 The six bytes of a pixel} *)

let[@def] is_byte (v : int) : bool = 0 <= v && v <= 255
let[@def] four_bytes (a0 : int) (a1 : int) (a2 : int) (a3 : int) : B.t = B.add (B.of_int a0) (B.add (B.mul 256Z (B.of_int a1)) (B.add (B.mul 65_536Z (B.of_int a2)) (B.mul 16_777_216Z (B.of_int a3))))
let[@def] pixel_says (b : bytes) (r : int) (c : int) (k : int) (e : int) (a0 : int) (a1 : int) (a2 : int) (a3 : int) : bool =
  if no_way b r c then k = 9 && e = 2 && a0 = 255 && a1 = 255 && a2 = 255 && a3 = 255
  else if level_ground b r c then k = 8 && e = 2 && a0 = 255 && a1 = 255 && a2 = 255 && a3 = 255
  else begin
    let x = to_east b r c in let y = to_north b r c in let a = four_bytes a0 a1 a2 a3 in
    is_byte a0 && is_byte a1 && is_byte a2 && is_byte a3 && in_sector k x y && Bounds_spec.aspect_is a x y && e = (if Bounds_spec.aspect_sure a x y then 1 else 0) end
(* The bytes from the pixel in row [r] and column [c] on, row after row. *)
let[@def] rec rows_say (b : bytes) (r : int) (c : int) (o : int list) : bool =
  match o with
  | [] -> B.equal (B.of_int r) (high b) && c = 0
  | k :: e :: a0 :: a1 :: a2 :: a3 :: later ->
    0 <= r && B.( < ) (B.of_int r) (high b) && pixel_says b r c k e a0 a1 a2 a3 && (if B.equal (B.of_int (c + 1)) (wide b) then rows_say b (r + 1) 0 later else rows_say b r (c + 1) later)
  | _ -> false

(* {1 Why a file is refused} *)

(* Of the first [n] numbers from [at] on one is not from [low] to [high_], where a missing one may be allowed. *)
let[@def] rec some_beyond (b : bytes) (at : int) (low : B.t) (high_ : B.t) (gaps : bool) (n : int) : bool =
  0 < n && (let v = whole b (at + n - 1) in (not (within low v high_) && not (gaps && B.equal v (no_value ()))) || some_beyond b at low high_ gaps (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] area (b : bytes) : B.t = B.mul (high b) (wide b)
let[@def] map_reason (b : bytes) : B.t =
  let h = high b in let w = wide b in let lists = B.add 7Z (B.mul 2Z h) in
  if count b < 7 then 1Z
  else if not (within 1Z h 40_000Z && within 1Z w 40_000Z) then 20Z
  else if not (B.equal (whole b 3) h && B.equal (whole b 4) h) then 21Z
  else if B.( < ) (B.of_int (count b)) lists then 2Z
  else if some_beyond b 7 1_000Z 1_000_000Z false (2 * as_int h) then 22Z
  else if not (B.equal (whole b 5) h && B.equal (whole b 6) w) then 23Z
  else if not (B.equal (B.of_int (Iarray.length b)) (B.mul 8Z (B.add lists (area b)))) then 2Z
  else if some_beyond b (7 + 2 * as_int h) (-100_000Z) 1_000_000Z true (as_int (area b)) then 24Z
  else 0Z

(* {1 The answer}  A reason in a line, or a line with 0 and the bytes of the map. *)

let[@def] aspect_says (b : bytes) (o : int list) : bool =
  let why = map_reason b in
  if not (B.equal why 0Z) then Text_plain.shows [ Pixel_spec.Number why ] o
  else match o with zero :: feed :: later -> zero = 48 && feed = 10 && rows_say b 0 0 later | _ -> false
