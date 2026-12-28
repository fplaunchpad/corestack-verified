(* The input file: its numbers, and what is refused. Definition.

   A file begins with 17 numbers of 8 bytes: the rows H and the columns W, the arguments [period], [hectares] and [whole], and then the rows
   and the columns of each of the six maps. Then come the maps, with 4 bytes for each pixel. All numbers have a sign, and the lowest byte is
   the first one. *)
open Place
type bytes = Map_spec.bytes

(* {1 Numbers} *)

(* The number of the four bytes from [i] on, without a sign and with one. *)
let[@def] four_bytes (b : bytes) (i : int) = Map_spec.byte b i + 256 * Map_spec.byte b (i + 1) + 65_536 * Map_spec.byte b (i + 2) + 16_777_216 * Map_spec.byte b (i + 3)
let[@def] small (b : bytes) (i : int) = let v = four_bytes b i in if v < 2_147_483_648 then v else v - 4_294_967_296

(* The number of the eight bytes from [i] on. It can be longer than a number of the machine, so it is an exact one. *)
let[@def] long (b : bytes) (i : int) : Bigint.t =
  let v = Bigint.add (Bigint.of_int (four_bytes b i)) (Bigint.mul 4_294_967_296Z (Bigint.of_int (four_bytes b (i + 4)))) in
  if Bigint.( < ) v 9_223_372_036_854_775_808Z then v else Bigint.sub v 18_446_744_073_709_551_616Z

(* Number [k] of the first 17, from 0 on. *)
let[@def] head (b : bytes) (k : int) : Bigint.t = long b (8 * k)
let[@def] rows (b : bytes) = whole (head b 0)
let[@def] cols (b : bytes) = whole (head b 1)
let[@def] period (b : bytes) = whole (head b 2)
let[@def] hectares (b : bytes) = whole (head b 3)
let[@def] uncut (b : bytes) = whole (head b 4)  (* the argument [whole] *)

let[@def] places (b : bytes) : Bigint.t = Bigint.mul (head b 0) (head b 1)
let[@def] pixels (b : bytes) = whole (places b)

(* The maps are 0 [inside], 1 [first], 2 [start], 3 [early], 4 [late] and 5 [density]. This is the number of pixels before map [m], when each
   map has [n]. *)
let[@def] before (n : int) (m : int) = if m = 0 then 0 else if m = 1 then n else if m = 2 then 2 * n else if m = 3 then 3 * n else if m = 4 then 4 * n else 5 * n
(* The number of pixel [p] in map [m]. *)
let[@def] value (b : bytes) (m : int) (p : int) = small b (136 + 4 * (before (pixels b) m + p))

(* {1 What is refused} *)

type reason = Length | Rows | Columns | Pixels | Period | Hectares | Whole | Size of int | Value of int

let[@def] same_size (b : bytes) (m : int) = Bigint.equal (head b (5 + 2 * m)) (head b 0) && Bigint.equal (head b (6 + 2 * m)) (head b 1)
(* The first map from [m] on with another size, and 6 when there is none. *)
let[@def] rec wrong_size (b : bytes) (m : int) : int = if 0 <= m && m < 6 then (if same_size b m then wrong_size b (m + 1) else m) else 6
[@@decreases let m : int = m in if 0 <= m && m < 6 then 6 - m else 0]

(* The number [v] may stand in map [m]. *)
let[@def] allowed (m : int) (v : int) = if m = 0 then v = 0 || v = 1 else if m = 5 then -2 <= v && v <= 625_000_000 else -1 <= v && v <= 1
(* The first [n] pixels of map [m]. *)
let[@def] rec map_right (b : bytes) (m : int) (n : int) = if 0 < n then allowed m (value b m (n - 1)) && map_right b m (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec wrong_value (b : bytes) (m : int) : int = if 0 <= m && m < 6 then (if map_right b m (pixels b) then wrong_value b (m + 1) else m) else 6
[@@decreases let m : int = m in if 0 <= m && m < 6 then 6 - m else 0]

let[@def] from_to (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) = Bigint.( <= ) low v && Bigint.( <= ) v high

(* The first reason that holds, from the first line to the last. *)
let[@def] refused (b : bytes) : reason option =
  if Iarray.length b < 136 then Some Length
  else if Bigint.( < ) (head b 0) 1Z then Some Rows
  else if Bigint.( < ) (head b 1) 1Z then Some Columns
  else if Bigint.( < ) 16_777_216Z (places b) then Some Pixels
  else if not (from_to 1Z (head b 2) 2Z) then Some Period
  else if not (from_to 1Z (head b 3) 1_000_000Z) then Some Hectares
  else if not (from_to 0Z (head b 4) 1Z) then Some Whole
  else if wrong_size b 0 < 6 then Some (Size (wrong_size b 0))
  else if not (Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.add 136Z (Bigint.mul 24Z (places b)))) then Some Length
  else if wrong_value b 0 < 6 then Some (Value (wrong_value b 0))
  else None
