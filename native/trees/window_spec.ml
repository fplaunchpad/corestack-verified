(* What a pixel sees around it: the ring of section 4 and the circle of section 5 of the rule. Definition. *)
open Walk_spec

(* A map with a number for each pixel, row after row from the north. A place beyond its four sides has the number [out]. *)
type field = { t : int iarray; rows : int; cols : int; out : int }

(* The place in the array of the pixel in row [r] and column [c], in a map with [d] columns. *)
let[@def] whole (v : Bigint.t) : int = match Bigint.to_int_opt v with Some v -> v | None -> -1
let[@def] spot (d : int) (r : int) (c : int) = whole (Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) (Bigint.of_int d)) (Bigint.of_int c))
let[@def] state (g : field) (r : int) (c : int) =
  if 0 <= r && r < g.rows && 0 <= c && c < g.cols then at g.t (spot g.cols r c) else g.out

(* [Round]: the centres are at most [far] apart. [Near]: less than [far] from the centre to the nearest point of the other pixel. *)
type shape = Round | Near

(* The pixels are [w] wide and [h] high. Lengths are in millimetres. *)
type lens = { shape : shape; far : int; w : int; h : int }

module Distance = struct
  open Bigint
  let[@def] square (x : t) = x * x
  let[@def] steps (j : int) = if Stdlib.( < ) j 0 then 0Z - of_int j else of_int j
  (* Twice the distance from the centre to the edge of the pixel that is [j] steps away, along one direction. *)
  let[@def] edge (j : int) (w : int) = if Stdlib.( = ) j 0 then 0Z else (2Z * steps j - 1Z) * of_int w
  (* The place that is [i] rows and [j] columns away is seen. *)
  let[@def] seen (e : lens) (i : int) (j : int) =
    match e.shape with
    | Round -> square (steps j * of_int e.w) + square (steps i * of_int e.h) <= square (of_int e.far)
    | Near -> square (edge j e.w) + square (edge i e.h) < square (2Z * of_int e.far)
end

(* How many of the places that are seen from row [r] and column [c] have the number [k], or how many there are in all. Nothing is
   seen that is more than 1,000 rows or columns away, as a pixel has at least 1,000 mm and [far] is at most 1,000,000 mm:
   [seen_near] in window_laws.ml. *)
type which = All | Is of int
let[@def] mark (which : which) (v : int) = match which with All -> 1 | Is k -> if v = k then 1 else 0
let[@def] one (g : field) (e : lens) (r : int) (c : int) (which : which) (i : int) (j : int) =
  if Distance.seen e i j then mark which (state g (r + i) (c + j)) else 0
(* The first [n] of the columns from -1,000 on, and of the rows. *)
let[@def] rec across (g : field) (e : lens) (r : int) (c : int) (which : which) (i : int) (n : int) : int =
  if 0 < n then across g e r c which i (n - 1) + one g e r c which i (n - 1001) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec down (g : field) (e : lens) (r : int) (c : int) (which : which) (n : int) : int =
  if 0 < n then down g e r c which (n - 1) + across g e r c which (n - 1001) 2001 else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] count (g : field) (e : lens) (r : int) (c : int) (which : which) = down g e r c which 2001
