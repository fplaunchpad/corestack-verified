(* T from heights a second time, about the bytes of the file and those that are given out. Nothing of the definition is used. Rows are counted
   from 0 in the north, columns from 0 in the west. *)
open Bigint
open Bytes_plain

let[@def] number (b : file) (n : t) : t = signed b (8Z * n)
(* H, W, how many numbers [east] and [south] have, and the rows and columns of the map. *)
let[@def] rows (b : file) : t = number b 0Z
let[@def] cols (b : file) : t = number b 1Z
let[@def] east (b : file) (r : t) : t = number b (6Z + r)
let[@def] south (b : file) (r : t) : t = number b (6Z + rows b + r)
let[@def] height (b : file) (r : t) (c : t) : t = short_signed b (48Z + 16Z * rows b + 4Z * (cols b * r + c))
let[@def transparent] none (v : t) : bool = v + 1_000_000Z = 0Z

(* {1 Why a file is refused}  Each reason alone. *)

let[@def] rec some_size (b : file) (r : t) : bool = r < rows b && (outside 1_000Z (east b r) 1_000_000Z || outside 1_000Z (south b r) 1_000_000Z || some_size b (r + 1Z))
[@@decreases if r < rows b then rows b - r else 0Z]
let[@def] is_odd (v : t) : bool = not (none v) && outside (-100_000Z) v 1_000_000Z
(* From pixel (r, c) on, along the row and then in the rows below it. [n] is how many are left. *)
let[@def] rec some_height (b : file) (r : t) (c : t) (n : t) : bool =
  1Z <= n && (is_odd (height b r c) || (if c + 1Z = cols b then some_height b (r + 1Z) 0Z (n - 1Z) else some_height b r (c + 1Z) (n - 1Z)))
[@@decreases if 1Z <= n then n else 0Z]
let[@def] wrong (b : file) (why : t) : bool =
  if why = 1Z then
    length b <= 47Z || number b 2Z <= -1Z || number b 3Z <= -1Z || number b 4Z <= -1Z || number b 5Z <= -1Z
    || length b <> 48Z + 8Z * number b 2Z + 8Z * number b 3Z + 4Z * (number b 5Z * number b 4Z)
  else if why = 81Z then outside 1Z (rows b) 40_000Z || outside 1Z (cols b) 40_000Z
  else if why = 82Z then number b 2Z <> rows b || number b 3Z <> rows b
  else if why = 83Z then some_size b 0Z
  else if why = 84Z then number b 4Z <> rows b || number b 5Z <> cols b
  else if why = 85Z then some_height b 0Z 0Z (cols b * rows b)
  else false
let[@def] is_refused (b : file) (why : t) : bool =
  wrong b why
  && (why = 1Z || (not (wrong b 1Z) && (why = 81Z || (not (wrong b 81Z) && (why = 82Z || (not (wrong b 82Z) && (why = 83Z || (not (wrong b 83Z) && (why = 84Z || not (wrong b 84Z))))))))))
let[@def] is_accepted (b : file) : bool = not (wrong b 1Z) && not (wrong b 81Z) && not (wrong b 82Z) && not (wrong b 83Z) && not (wrong b 84Z) && not (wrong b 85Z)

(* {1 T}  As the rule has it: a gradient is 10 times a difference over a length. *)

let[@def] has (b : file) (r : t) (c : t) : bool = 0Z <= r && r < rows b && 0Z <= c && c < cols b && not (none (height b r c))
type gradient = Unknown | Over of t * t
(* [first] is to the west or above, and [last] to the east or below. *)
let[@def] gradient (first : bool) (before : t) (own : t) (last : bool) (after : t) (length : t) : gradient =
  match first, last with
  | true, true -> Over (10Z * (after - before), 2Z * length)
  | false, true -> Over (10Z * (after - own), length)
  | true, false -> Over (10Z * (own - before), length)
  | false, false -> Unknown
let[@def] to_east (b : file) (r : t) (c : t) : gradient = gradient (has b r (c - 1Z)) (height b r (c - 1Z)) (height b r c) (has b r (c + 1Z)) (height b r (c + 1Z)) (east b r)
let[@def] to_south (b : file) (r : t) (c : t) : gradient = gradient (has b (r - 1Z) c) (height b (r - 1Z) c) (height b r c) (has b (r + 1Z) c) (height b (r + 1Z) c) (south b r)
(* n / d is the sum of the squares of the two gradients, and d is the square of [east] times [south]. 0 / 0 stands for a T that is missing. *)
let[@def] t_right (b : file) (r : t) (c : t) (n : t) (d : t) : bool =
  match has b r c, to_east b r c, to_south b r c with
  | true, Over (x, e), Over (y, s) -> d = east b r * south b r * (east b r * south b r) && n * (e * e * (s * s)) = (x * x * (s * s) + y * y * (e * e)) * d
  | _ -> n = 0Z && d = 0Z

(* {1 What is given out}  For each pixel 32 bytes, 16 for n and 16 for d, the lowest first. *)

(* What the first [n] bytes of a list are worth, and what is behind them. *)
let[@def] rec value (l : int list) (n : t) : t = if n <= 0Z then 0Z else match l with [] -> 0Z | v :: rest -> of_int v + 256Z * value rest (n - 1Z)
let[@def] rec behind (l : int list) (n : t) : int list = if n <= 0Z then l else match l with [] -> [] | _ :: rest -> behind rest (n - 1Z)
(* There are [n], each from 0 to 255. *)
let[@def] rec are_bytes (l : int list) (n : t) : bool = match l with [] -> n = 0Z | v :: rest -> 1Z <= n && Stdlib.( <= ) 0 v && Stdlib.( <= ) v 255 && are_bytes rest (n - 1Z)
let[@def] record_right (b : file) (r : t) (c : t) (l : int list) : bool = are_bytes l 32Z && t_right b r c (value l 16Z) (value (behind l 16Z) 16Z)
(* The records from pixel (r, c) on: along the row and then in the rows below it, up to the last one. *)
let[@def] rec all_right (b : file) (r : t) (c : t) (out : int list list) : bool =
  match out with
  | [] -> r = rows b && c = 0Z
  | l :: rest -> r < rows b && record_right b r c l && (if c + 1Z = cols b then all_right b (r + 1Z) 0Z rest else all_right b r (c + 1Z) rest)

type told = No of int | Yes of int list list
let[@def] right (b : file) (r : told) : bool = match r with No why -> is_refused b (of_int why) | Yes out -> is_accepted b && all_right b 0Z 0Z out
