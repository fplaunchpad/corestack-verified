(* The figures of an accepted file, by sections 3 to 6 of the rule. Definition. Areas are in square millimetres. *)
open Place
open Input_spec

let[@def] inside (b : bytes) (p : int) = value b 0 p
let[@def] first (b : bytes) (p : int) = value b 1 p
let[@def] start (b : bytes) (p : int) = value b 2 p
let[@def] early (b : bytes) (p : int) = value b 3 p
let[@def] late (b : bytes) (p : int) = value b 4 p
let[@def] density (b : bytes) (p : int) = value b 5 p
(* The loss that is judged. *)
let[@def] loss (b : bytes) (p : int) = if period b = 1 then early b p else late b p

(* {1 Section 3: the cells} *)

let[@def] square (v : int) : Bigint.t = Bigint.mul (Bigint.of_int v) (Bigint.of_int v)
(* The largest whole number from 0 to [s] whose square is at most [v]. *)
let[@def] rec root (v : Bigint.t) (s : int) : int = if 0 < s && Bigint.( < ) v (square s) then root v (s - 1) else s
[@@decreases let s : int = s in if 0 < s then s else 0]
(* The side of a cell in pixels of 25 m. With at most 1,000,000 ha the root is at most 100,000 m. *)
let[@def] side (b : bytes) = Int.Refined.div (root (Bigint.of_int (10_000 * hectares b)) 100_000) 25

(* Which cell a row belongs to, or a column. *)
let[@def] nearest (g : int) (i : int) = if 0 < g then (let d : {d : int | d <> 0} = 2 * g in Int.Refined.div (2 * i + 1 + g) d) else 0
(* The cells to which some pixel of the grid belongs: how many from north to south, from west to east, and in all. *)
let[@def] down (b : bytes) = nearest (side b) (rows b - 1) + 1
let[@def] across (b : bytes) = nearest (side b) (cols b - 1) + 1
let[@def] cells (b : bytes) = whole (Bigint.mul (Bigint.of_int (down b)) (Bigint.of_int (across b)))
(* The cells are numbered from 0 on by [a] and then [b]. The number of the cell of pixel [p]: *)
let[@def] cell_of (b : bytes) (p : int) = spot (across b) (nearest (side b) (row (cols b) p)) (nearest (side b) (col (cols b) p))

(* {1 Figures that are sums over pixels} *)

type figure =
  | Size of int | Counted of int | Lost of int | Expected of int  (* of a cell: its size, and for section 4 the pixels that count, those with a loss, and the density *)
  | Unjudged | Eligible | Seen | Predicted                       (* of the district, section 6: pixels, pixels, pixels with a loss, and the density *)

let[@def] both_known (b : bytes) (p : int) = (loss b p = 0 || loss b p = 1) && 0 <= density b p
let[@def] able (b : bytes) (p : int) = inside b p = 1 && start b p = 1
(* What pixel [p] adds to a figure. *)
let[@def] adds (b : bytes) (f : figure) (p : int) =
  match f with
  | Size c -> if inside b p = 1 && cell_of b p = c then 1 else 0
  | Counted c -> if inside b p = 1 && cell_of b p = c && both_known b p then 1 else 0
  | Lost c -> if inside b p = 1 && cell_of b p = c && both_known b p && loss b p = 1 then 1 else 0
  | Expected c -> if inside b p = 1 && cell_of b p = c && both_known b p then density b p else 0
  | Unjudged -> if able b p && not (both_known b p) then 1 else 0
  | Eligible -> if able b p && both_known b p then 1 else 0
  | Seen -> if able b p && both_known b p && loss b p = 1 then 1 else 0
  | Predicted -> if able b p && both_known b p then density b p else 0
(* Over the first [n] pixels. *)
let[@def] rec total (b : bytes) (f : figure) (n : int) : int = if 0 < n then total b f (n - 1) + adds b f (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] sum (b : bytes) (f : figure) = total b f (pixels b)

(* {1 Section 3: which cells are kept} *)

let[@def] size (b : bytes) (c : int) = sum b (Size c)
(* The largest size of the first [n] cells, and how many of them are found. *)
let[@def] rec largest (b : bytes) (n : int) : int = if 0 < n then (let l : int = largest b (n - 1) in if l < size b (n - 1) then size b (n - 1) else l) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec found (b : bytes) (n : int) : int = if 0 < n then found b (n - 1) + (if 1 <= size b (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] top (b : bytes) = largest b (cells b)

let[@def] kept (b : bytes) (c : int) =
  if uncut b = 0 then 999 * top b < 1000 * size b c else Bigint.equal (Bigint.of_int (size b c)) (square (side b))
(* How many of the first [n] cells are kept. The number of a kept cell counts itself and those before it. *)
let[@def] rec kept_in (b : bytes) (n : int) : int = if 0 < n then kept_in b (n - 1) + (if kept b (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] number (b : bytes) (c : int) = if kept b c then kept_in b (c + 1) else 0
(* The map of numbers. *)
let[@def] number_at (b : bytes) (p : int) = if inside b p = 1 then number b (cell_of b p) else 0

(* {1 Section 5: the map of both periods} *)

let[@def] code (first : int) (early : int) (late : int) =
  if late = 1 then 3 else if late = -1 then -1 else if early = 1 then 2 else if early = -1 then -1 else first
let[@def] code_at (b : bytes) (p : int) = code (first b p) (early b p) (late b p)

(* {1 Section 6: the district} *)

(* The area of [n] pixels. *)
let[@def] area (n : int) = 625_000_000 * n
module Quotient = struct
  open Bigint
  (* a / b rounded to the nearest whole number, a half up, for [b] above 0. *)
  let[@def] rounded (a : t) (b : t) : t = div (2Z * a + b) (2Z * b)
  (* The number that stands for a figure that does not exist. *)
  let[@def] none () : t = -1_000_000_000_000_000_000Z
  (* [part] of [all] in millionths. *)
  let[@def] millionths (part : int) (all : int) : t = if equal (of_int all) 0Z then none () else rounded (1_000_000Z * of_int part) (of_int all)
end
let[@def] difference (b : bytes) = sum b Predicted - area (sum b Seen)
let[@def] error (b : bytes) = Quotient.millionths (difference b) (area (sum b Seen))
let[@def] observed_share (b : bytes) = Quotient.millionths (area (sum b Seen)) (area (sum b Eligible))
let[@def] predicted_share (b : bytes) = Quotient.millionths (sum b Predicted) (area (sum b Eligible))
