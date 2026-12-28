(* The bytes of an input file, and what is refused. Definition.

   A file has eight numbers of 8 bytes: the entry of the catalogue, the rows H, the columns D, and five arguments. For the entries
   207, 209 and 217 there follow three such numbers for each row: the width and the height of its pixels and their area. Then come the
   maps, with 4 bytes for each pixel. The lowest byte is the first one. *)
type bytes = Map_spec.bytes

(* The number of the four bytes from [i] on. It has a sign. *)
let[@def] small (b : bytes) (i : int) =
  let v = Map_spec.byte b i + 256 * Map_spec.byte b (i + 1) + 65_536 * Map_spec.byte b (i + 2) + 16_777_216 * Map_spec.byte b (i + 3) in
  if v < 2_147_483_648 then v else v - 4_294_967_296

(* The number of eight bytes, when it is from 0 to 2^56 - 1, and -1 for any other. Nothing above that is accepted anywhere. *)
let[@def] large (b : bytes) (i : int) =
  if Map_spec.byte b (i + 7) <> 0 then -1
  else Map_spec.byte b i + 256 * Map_spec.byte b (i + 1) + 65_536 * Map_spec.byte b (i + 2) + 16_777_216 * Map_spec.byte b (i + 3)
    + 4_294_967_296 * Map_spec.byte b (i + 4) + 1_099_511_627_776 * Map_spec.byte b (i + 5) + 281_474_976_710_656 * Map_spec.byte b (i + 6)

let[@def] entry (b : bytes) = large b 0
let[@def] rows (b : bytes) = large b 8
let[@def] cols (b : bytes) = large b 16
(* The arguments 1 to 5. *)
let[@def] arg (b : bytes) (k : int) = large b (16 + 8 * k)

let[@def] on_ground (e : int) = e = 207 || e = 209 || e = 217
let[@def] maps (e : int) =
  if e = 182 || e = 207 || e = 209 || e = 216 || e = 217 then 1 else if e = 212 || e = 218 then 2 else if e = 206 || e = 210 || e = 213 then 3 else 0

let[@def] width (b : bytes) (r : int) = large b (64 + 24 * r)
let[@def] height (b : bytes) (r : int) = large b (72 + 24 * r)
let[@def] area (b : bytes) (r : int) = large b (80 + 24 * r)

module Size = struct
  open Bigint
  let[@def] places (b : bytes) = of_int (rows b) * of_int (cols b)
  let[@def] rows_bytes (b : bytes) = if on_ground (entry b) then 24Z * of_int (rows b) else 0Z
  let[@def] wanted (b : bytes) = 64Z + rows_bytes b + 4Z * of_int (maps (entry b)) * places b
  let[@def] has_length (b : bytes) = of_int (Iarray.length b) = wanted b
  let[@def] grid_right (b : bytes) = Stdlib.( <= ) 1 (rows b) && Stdlib.( <= ) 1 (cols b) && places b <= 1_000_000_000Z
end
let[@def] pixels (b : bytes) = Window_spec.whole (Size.places b)

(* The number of pixel [p] in map [m], which is 0, 1 or 2. *)
let[@def] cell (b : bytes) (m : int) (p : int) =
  let first = if on_ground (entry b) then 64 + 24 * rows b else 64 in
  let before = if m = 0 then 0 else if m = 1 then pixels b else 2 * pixels b in
  small b (first + 4 * (before + p))

(* {1 What is accepted} *)

let[@def] yes_no (v : int) = v = 0 || v = 1
let[@def] arguments_right (b : bytes) =
  let e = entry b in let x = arg b 1 in let y = arg b 2 in let z = arg b 3 in let least = arg b 4 in let far = arg b 5 in
  if e = 207 || e = 217 then
    (x = 4 || x = 8) && yes_no y && yes_no z && 1 <= least && least <= 10_000_000_000_000_000 && (if e = 207 then 1 <= far && far <= 1_000_000 else far = 0)
  else if e = 209 then x = 0 && yes_no y && yes_no z && least = 0 && 1 <= far && far <= 1_000_000
  else least = 0 && far = 0
    && (if e = 206 then yes_no x && (y = 0 || (y = 1 && x = 1)) && z = 0
        else if e = 216 then yes_no x && (y = 0 || (y = 1 && x = 0)) && z = 0
        else if e = 210 then yes_no x && y = 0 && z = 0
        else if e = 212 || e = 213 then yes_no x && yes_no y && yes_no z
        else x = 0 && y = 0 && z = 0)

(* The first [n] rows. *)
let[@def] rec rows_right (b : bytes) (n : int) =
  if 0 < n then
    1_000 <= width b (n - 1) && width b (n - 1) <= 1_000_000 && 1_000 <= height b (n - 1) && height b (n - 1) <= 1_000_000
    && 1 <= area b (n - 1) && area b (n - 1) <= 100_000_000_000 && rows_right b (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] is_class (v : int) = v = -1_000_000 || (0 <= v && v <= 13)
let[@def] is_answer (v : int) = v = -1_000_000 || v = 0 || v = 1
let[@def] up_to (top : int) (v : int) = v = -1_000_000 || (0 <= v && v <= top)
(* [v] may stand in map [m] of entry [e]. [x] and [y] are the first two arguments. *)
let[@def] allowed (e : int) (x : int) (y : int) (m : int) (v : int) =
  if e = 206 || e = 209 then is_class v
  else if e = 216 then (if y = 1 then is_answer v else is_class v)
  else if e = 207 || e = 217 then is_answer v
  else if e = 210 || e = 218 then up_to 2 v
  else if e = 212 then (if m = 0 then up_to (if x = 1 then 3 else 2) v else is_answer v)
  else if e = 213 then (if m = 2 then v = -1_000_000 || (-2 <= v && v <= 5) else up_to 5 v)
  else true
(* The first [n] pixels of map [m]. *)
let[@def] rec map_right (b : bytes) (m : int) (n : int) =
  if 0 < n then allowed (entry b) (arg b 1) (arg b 2) m (cell b m (n - 1)) && map_right b m (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
(* The first [m] maps. *)
let[@def] rec maps_right (b : bytes) (m : int) = if 0 < m then map_right b (m - 1) (pixels b) && maps_right b (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

(* The first reason that holds, from the first line to the last. *)
type reason = Entry | Grid | Argument | Length | Row | Value
let[@def] refused (b : bytes) : reason option =
  if Iarray.length b < 64 then Some Length
  else if maps (entry b) = 0 then Some Entry
  else if not (Size.grid_right b) then Some Grid
  else if not (arguments_right b) then Some Argument
  else if not (Size.has_length b) then Some Length
  else if on_ground (entry b) && not (rows_right b (rows b)) then Some Row
  else if not (maps_right b (maps (entry b))) then Some Value
  else None
