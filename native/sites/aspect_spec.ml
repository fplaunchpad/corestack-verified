(* Which way a pixel faces: section 2 of the rule. Definition.

   [b] is the file: 7, the rows and columns of the map, how many numbers the lists `east` and `south` have, the rows and columns that the heights
   have, and then the two lists and the heights, row after row. *)
open Number_spec
open Pixel_spec

let[@def] rows (b : bytes) : int = number b 1
let[@def] cols (b : bytes) : int = number b 2
let[@def] east (b : bytes) (r : int) : int = number b (7 + r)
let[@def] south (b : bytes) (r : int) : int = number b (7 + rows b + r)
(* Height [p] of the file, and the height of a place on the map. Beyond the map it is missing. *)
let[@def] height (b : bytes) (p : int) : int = number b (7 + 2 * rows b + p)
(* The number of a pixel, with the map 40,000 wide and high at most. *)
let[@def] spot (w : int) (r : int) (c : int) : int = match Bigint.to_int_opt (Bigint.add (Bigint.mul (Bigint.of_int r) (Bigint.of_int w)) (Bigint.of_int c)) with Some p -> p | None -> 0
let[@def] there (b : bytes) (r : int) (c : int) : int = if 0 <= r && r < rows b && 0 <= c && c < cols b then height b (spot (cols b) r c) else missing

(* {1 Downhill}  The way down is [drop] / [over], and [over] is 0 when there is none to say. *)

type way_down = { drop : int; over : int }
(* From the neighbour [back] to the neighbour [front], when each pixel is [side] wide. *)
let[@def] downhill (back : int) (own : int) (front : int) (side : int) : way_down =
  if back <> missing && front <> missing then { drop = back - front; over = 2 * side }
  else if front <> missing then { drop = own - front; over = side }
  else if back <> missing then { drop = back - own; over = side }
  else { drop = 0; over = 0 }
let[@def] to_east (b : bytes) (r : int) (c : int) : way_down = downhill (there b r (c - 1)) (there b r c) (there b r (c + 1)) (east b r)
let[@def] to_north (b : bytes) (r : int) (c : int) : way_down = downhill (there b (r + 1) c) (there b r c) (there b (r - 1) c) (south b r)
(* The first of two ways down with one denominator for both. *)
let[@def] beside (v : way_down) (w : way_down) : Bigint.t = Bigint.mul (Bigint.of_int v.drop) (Bigint.of_int w.over)

(* {1 The sector}  Of the way [x] to the east and [y] to the north. *)

let[@def] size (v : Bigint.t) : Bigint.t = if Bigint.( < ) v 0Z then Bigint.neg v else v
let[@def] square (v : Bigint.t) : Bigint.t = Bigint.mul v v
let[@def] sector (x : Bigint.t) (y : Bigint.t) : int =
  let a = size x in let b = size y in
  if Bigint.( < ) a b && Bigint.( < ) (square (Bigint.add a b)) (Bigint.mul 2Z (square b)) then (if Bigint.( < ) 0Z y then 0 else 4)
  else if Bigint.( < ) b a && Bigint.( < ) (square (Bigint.add a b)) (Bigint.mul 2Z (square a)) then (if Bigint.( < ) 0Z x then 2 else 6)
  else if Bigint.( < ) 0Z x then (if Bigint.( < ) 0Z y then 1 else 3) else if Bigint.( < ) y 0Z then 5 else 7

(* {1 A pixel} *)

type facing = Unknown | Flat | Way of int * int * bool      (* the sector, the aspect, and whether that is sure *)
let[@def] faces_so (b : bytes) (r : int) (c : int) (f : facing) : bool =
  let v = to_east b r c in let w = to_north b r c in
  if there b r c = missing || v.over = 0 || w.over = 0 then (match f with Unknown -> true | _ -> false)
  else if v.drop = 0 && w.drop = 0 then (match f with Flat -> true | _ -> false)
  else match f with
    | Way (s, a, sure) -> let x = beside v w in let y = beside w v in s = sector x y && Bounds_spec.aspect_is (Bigint.of_int a) x y && sure = Bounds_spec.aspect_sure (Bigint.of_int a) x y
    | _ -> false

(* {1 Refusals} *)

let[@def] pixels (b : bytes) : int = spot (cols b) (rows b) 0
let[@def] rec sides_right (b : bytes) (at : int) (n : int) : bool = if 0 < n then 1_000 <= number b (at + n - 1) && number b (at + n - 1) <= 1_000_000 && sides_right b at (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] height_right (v : int) : bool = v = missing || (-100_000 <= v && v <= 1_000_000)
let[@def] rec heights_right (b : bytes) (n : int) : bool = if 0 < n then height_right (height b (n - 1)) && heights_right b (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] refusal (b : bytes) : int =
  if count b < 7 then 1
  else if rows b < 1 || 40_000 < rows b || cols b < 1 || 40_000 < cols b then 20
  else if number b 3 <> rows b || number b 4 <> rows b then 21
  else if count b < 7 + 2 * rows b then 2
  else if not (sides_right b 7 (2 * rows b)) then 22
  else if number b 5 <> rows b || number b 6 <> cols b then 23
  else if Iarray.length b <> 8 * (7 + 2 * rows b + pixels b) then 2
  else if not (heights_right b (pixels b)) then 24
  else 0

(* {1 What is written}  Six bytes for a pixel: the sector, or 8 for a flat and 9 for a missing one; 1 when the aspect is sure, 0 when it is not, and 2
   when there is none; and the aspect with four bytes, the lowest first, or four times 255. *)

let[@def] low_byte (v : int) (k : int) : int = Int.Refined.rem (if k = 0 then v else if k = 1 then Int.Refined.div v 256 else Int.Refined.div v 65_536) 256
let[@def] six (f : facing) (rest : int list) : int list =
  match f with
  | Unknown -> 9 :: 2 :: 255 :: 255 :: 255 :: 255 :: rest
  | Flat -> 8 :: 2 :: 255 :: 255 :: 255 :: 255 :: rest
  | Way (s, a, sure) -> s :: (if sure then 1 else 0) :: low_byte a 0 :: low_byte a 1 :: low_byte a 2 :: 0 :: rest
