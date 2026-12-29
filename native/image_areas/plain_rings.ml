(* Section 3 of the rule a second time: the number of a ring is how many circles a pixel is beyond, and its code comes from three marks. *)
open Number_spec
open Plain

(* {1 Which number is which}  1 to 10 are n, R, how many classes are wanted, px, py, h, kx, ky, inner and step. The wanted classes begin at 11. The others
   are counted from the end of the file: the heights are last, and before them stand the classes, y and x. *)

let[@def] many (b : bytes) : int = as_int (whole b 1)
let[@def] last_ring (b : bytes) : int = as_int (whole b 2)
let[@def] wishes (b : bytes) : int = as_int (whole b 3)
let[@def] height_at (b : bytes) (i : int) : Bigint.t = whole b (count b - many b + i)
let[@def] class_at (b : bytes) (i : int) : Bigint.t = whole b (count b - 2 * many b + i)
let[@def] y_at (b : bytes) (i : int) : Bigint.t = whole b (count b - 3 * many b + i)
let[@def] x_at (b : bytes) (i : int) : Bigint.t = whole b (count b - 4 * many b + i)

(* {1 Circles} *)

let[@def] east (b : bytes) (i : int) : Bigint.t = Bigint.mul (whole b 7) (Bigint.sub (x_at b i) (whole b 4))
let[@def] north (b : bytes) (i : int) : Bigint.t = Bigint.mul (whole b 8) (Bigint.sub (y_at b i) (whole b 5))
let[@def] radius (b : bytes) (j : int) : Bigint.t = Bigint.mul 1_000_000_000Z (Bigint.add (whole b 9) (Bigint.mul (whole b 10) (Bigint.of_int j)))
(* Pixel [i] is outside of circle [j], and not on it: north^2 is more than (r - east) (r + east). *)
let[@def] is_beyond (b : bytes) (i : int) (j : int) : bool =
  Bigint.( < ) (Bigint.mul (Bigint.sub (radius b j) (east b i)) (Bigint.add (radius b j) (east b i))) (Bigint.mul (north b i) (north b i))
(* How many of the first [n] circles, from circle 0 on, it is outside of. *)
let[@def] rec passed (b : bytes) (i : int) (n : int) : int = if 0 < n then passed b i (n - 1) + (if is_beyond b i (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] is_the_point (b : bytes) (i : int) : bool = Bigint.equal (x_at b i) (whole b 4) && Bigint.equal (y_at b i) (whole b 5)
(* 0 when it is in no ring: outside of none of the circles, or of all. *)
let[@def] ring_number (b : bytes) (i : int) : int =
  let k = passed b i (last_ring b + 1) in if last_ring b < k then 0 else if k = 0 && Bigint.equal (whole b 9) 0Z && is_the_point b i then 1 else k

(* {1 Marks}  0: surely not. 1: it cannot be said. 2: yes. The code is decided by the least of the three marks. *)

let[@def] rec is_wish (b : bytes) (c : Bigint.t) (e : int) : bool = 0 < e && (Bigint.equal (whole b (11 + e - 1)) c || is_wish b c (e - 1))
[@@decreases let e : int = e in if 0 < e then e else 0]
let[@def] class_mark (b : bytes) (i : int) : int = if is_gone (class_at b i) then 1 else if is_wish b (class_at b i) (wishes b) then 2 else 0
let[@def] height_mark (b : bytes) (i : int) : int = if is_gone (height_at b i) || is_gone (whole b 6) then 1 else if Bigint.( < ) (height_at b i) (whole b 6) then 2 else 0
let[@def] lesser (v : int) (w : int) : int = if w < v then w else v
let[@def] code_says (b : bytes) (i : int) (f : Pixel_spec.field) : bool =
  let k = ring_number b i in
  match lesser (if k = 0 then 0 else 2) (lesser (class_mark b i) (height_mark b i)) with 0 -> is_number f 0Z | 1 -> is_nothing f | _ -> is_number f (Bigint.of_int k)
let[@def] rec codes_say (b : bytes) (i : int) (a : Pixel_spec.field list) : bool =
  if 0 <= i && i < many b then (match a with [] -> false | f :: rest -> code_says b i f && codes_say b (i + 1) rest) else (match a with [] -> true | _ -> false)
[@@decreases let i : int = i in let n : int = many b in if 0 <= i && i < n then n - i else 0]

(* {1 Why a question is refused}  The first reason that holds, and 0 when there is none. *)

let[@def] rings_reason (b : bytes) : Bigint.t =
  let n = many b in let east_ = 180_000_000_000Z in let west_ = -180_000_000_000Z in let north_ = 60_000_000_000Z in let south_ = -60_000_000_000Z in
  if outside 0Z (whole b 1) 10_000_000Z || outside 1Z (whole b 2) 255Z || outside 1Z (whole b 3) 256Z then 21Z
  else if not (Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.mul 8Z (Bigint.add (Bigint.add 11Z (whole b 3)) (Bigint.mul 4Z (whole b 1))))) then 2Z
  else if outside west_ (whole b 4) east_ || outside south_ (whole b 5) north_ then 22Z
  else if outside 1Z (whole b 7) 112_000_000Z || outside 1Z (whole b 8) 112_000_000Z then 23Z
  else if outside 0Z (whole b 9) 10_000_000Z || outside 1Z (whole b 10) 10_000_000Z then 24Z
  else if some_outside b (count b - 4 * n) n west_ east_ || some_outside b (count b - 3 * n) n south_ north_ then 25Z
  else if some_strange b (count b - 2 * n) n 0Z 255Z || some_outside b 11 (wishes b) 0Z 255Z then 26Z
  else if (outside (-100_000Z) (whole b 6) 1_000_000Z && not (is_gone (whole b 6))) || some_strange b (count b - n) n (-100_000Z) 1_000_000Z then 27Z
  else 0Z
