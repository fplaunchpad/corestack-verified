(* Program C, the slope. Definition, section 8 of the rule.

   The file has six numbers of eight bytes: the rows and columns, the lengths of the lists of sizes to the east and to the south, and the rows
   and columns of the map. Then come the two lists with eight bytes for each size, and the heights with four bytes each, row after row. *)
open Bytes_spec

let[@def] number (b : bytes) (k : int) = large b (8 * k)
let[@def] rows (b : bytes) = number b 0
let[@def] cols (b : bytes) = number b 1
let[@def] easts (b : bytes) = number b 2
let[@def] souths (b : bytes) = number b 3
let[@def] map_rows (b : bytes) = number b 4
let[@def] map_cols (b : bytes) = number b 5
let[@def] east (b : bytes) (r : int) = number b (6 + r)
let[@def] south (b : bytes) (r : int) = number b (6 + rows b + r)
let[@def] whole (v : Bigint.t) = match Bigint.to_int_opt v with Some n -> n | None -> 0
(* The place of row [r] and column [c] when a row has [w]. The product is exact. *)
let[@def] spot (w : int) (r : int) (c : int) = whole (Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) (Bigint.of_int w)) (Bigint.of_int c))
let[@def] height (b : bytes) (p : int) = small b (48 + 16 * rows b + 4 * p)

let missing : {v : int | v = -1_000_000} = -1_000_000

(* {1 A pixel} *)

(* The height at row [r] and column [c]. Beyond the map it is missing. *)
let[@def] there (b : bytes) (r : int) (c : int) = if 0 <= r && r < rows b && 0 <= c && c < cols b then height b (spot (cols b) r c) else missing
(* 10 times a difference of heights over a length. A length of 0 stands for no gradient. *)
type gradient = { up : int; over : int }
let[@def] gradient (before : int) (own : int) (after : int) (size : int) : gradient =
  if before <> missing && after <> missing then { up = 10 * (after - before); over = 2 * size }
  else if after <> missing then { up = 10 * (after - own); over = size }
  else if before <> missing then { up = 10 * (own - before); over = size }
  else { up = 0; over = 0 }

(* The sum of two squares as one fraction. *)
type square = { above : Bigint.t; below : Bigint.t }
let[@def] sum (x : gradient) (y : gradient) : square =
  let a = Bigint.of_int x.up in let b = Bigint.of_int x.over in let c = Bigint.of_int y.up in let d = Bigint.of_int y.over in
  { above = Bigint.( + ) (Bigint.( * ) (Bigint.( * ) a a) (Bigint.( * ) d d)) (Bigint.( * ) (Bigint.( * ) c c) (Bigint.( * ) b b)); below = Bigint.( * ) (Bigint.( * ) b b) (Bigint.( * ) d d) }

(* The root of [q] is at least the tangent of [s] and a half, for certain, and below it, for certain. *)
let[@def] up_to (s : int) (q : square) = Bounds_spec.reaches (Bigint.of_int s) q.above q.below
let[@def] not_to (s : int) (q : square) = Bounds_spec.misses (Bigint.of_int s) q.above q.below

(* The slope in thousandths of a degree, and whether the bounds decide it. *)
type slope = { s : int; sure : bool }
let[@def] is_slope (q : square) (v : slope) =
  0 <= v.s && v.s <= 89_999 && (v.s = 0 || up_to (v.s - 1) q) && (v.s = 89_999 || not (up_to v.s q)) && v.sure = not_to v.s q
let[@def] is_result (b : bytes) (r : int) (c : int) (v : slope) =
  let own = there b r c in
  let x = gradient (there b r (c - 1)) own (there b r (c + 1)) (east b r) in let y = gradient (there b (r - 1) c) own (there b (r + 1) c) (south b r) in
  if own = missing || x.over = 0 || y.over = 0 then v.s = missing && v.sure else is_slope (sum x y) v

(* {1 What is refused, section 9} *)

(* The first [n] numbers of eight bytes from place [k] on are sizes. *)
let[@def] rec sizes_right (b : bytes) (k : int) (n : int) : bool = if 0 < n then 1_000 <= number b (k + n - 1) && number b (k + n - 1) <= 1_000_000 && sizes_right b k (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] height_right (v : int) = (-100_000 <= v && v <= 1_000_000) || v = missing
let[@def] rec heights_right (b : bytes) (n : int) : bool = if 0 < n then height_right (height b (n - 1)) && heights_right b (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
(* [Lists]: the file ends before the two lists do. *)
type reason = Short | Rows | Columns | Easts | Souths | Lists | East | South | Size | Length | Height
let[@def] pixels (b : bytes) = spot (cols b) (rows b) 0
let[@def] refused (b : bytes) : reason option =
  if Iarray.length b < 48 then Some Short
  else if rows b < 1 || 40_000 < rows b then Some Rows
  else if cols b < 1 || 40_000 < cols b then Some Columns
  else if easts b <> rows b then Some Easts
  else if souths b <> rows b then Some Souths
  else if Iarray.length b < 48 + 16 * rows b then Some Lists
  else if not (sizes_right b 6 (rows b)) then Some East
  else if not (sizes_right b (6 + rows b) (rows b)) then Some South
  else if map_rows b <> rows b || map_cols b <> cols b then Some Size
  else if Iarray.length b <> 48 + 16 * rows b + 4 * pixels b then Some Length
  else if not (heights_right b (pixels b)) then Some Height
  else None

(* {1 The answer and what is written} *)

type made = { h : int; w : int }
type answer = Refused of reason | Made of made
let[@def] right (b : bytes) (a : answer) : bool @ ghost = ghost_ (
  match refused b, a with
  | Some why, Refused said -> why === said
  | None, Made m -> m.h = rows b && m.w = cols b
  | _ -> false)
(* OUT has five bytes for each pixel, row after row: the slope with four and then 1 when it is sure, or 0. [l] are those of pixel [p]. *)
let[@def] slope_bytes (v : slope) : int list = four v.s (one (if v.sure then 1 else 0) [])
let[@def] is_part (b : bytes) (p : int) (v : slope) (l : int list) : bool @ ghost = ghost_ (is_result b (Walk_spec.row (cols b) p) (Walk_spec.col (cols b) p) v && l === slope_bytes v)

(* The page, as the codes of its characters. *)
let[@def] name (why : reason) : int list =
  match why with
  | Short -> [108; 101; 110; 103; 116; 104]  (* length *)
  | Rows -> [114; 111; 119; 115]  (* rows *)
  | Columns -> [99; 111; 108; 117; 109; 110; 115]  (* columns *)
  | Easts -> [101; 97; 115; 116; 115]  (* easts *)
  | Souths -> [115; 111; 117; 116; 104; 115]  (* souths *)
  | Lists -> [108; 101; 110; 103; 116; 104]  (* length *)
  | East -> [101; 97; 115; 116]  (* east *)
  | South -> [115; 111; 117; 116; 104]  (* south *)
  | Size -> [115; 105; 122; 101]  (* size *)
  | Length -> [108; 101; 110; 103; 116; 104]  (* length *)
  | Height -> [104; 101; 105; 103; 104; 116]  (* height *)
let[@def] page (a : answer) : int list =
  match a with
  | Refused why -> Words.append [114; 101; 102; 117; 115; 101; 100; 32] (Words.append (name why) [10])
  | Made m -> Words.append [109; 97; 100; 101; 32] (Digits.written (Bigint.of_int m.h) (32 :: Digits.written (Bigint.of_int m.w) [10]))  (* made ROWS COLUMNS *)
