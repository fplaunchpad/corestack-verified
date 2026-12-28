(* The smallest squared distance from a pixel to the marked ones. Definition.

   It has the names and the form of the part "Distances" of ../suitability/spec.ml, as the proofs there are used for it. *)

(* A map as a list of rows. A pixel is marked when it is 1. *)
type layer = int iarray iarray

(* The number in column [x] and row [y], and 0 beyond the map. *)
let[@def] cell (l : layer) (x : int) (y : int) =
  match Vox_iarray.at l y with None -> 0 | Some row -> (match Vox_iarray.at row x with None -> 0 | Some v -> v)
let[@def] yes (l : layer) (x : int) (y : int) = cell l x y = 1

(* More than any squared distance on a map of at most 16,777,216 rows and columns: for a map without a marked pixel. *)
let nowhere : {n : int | n = 1_125_899_906_842_624} = 1_125_899_906_842_624

let[@def] least (a : int) (b : int) = if b < a then b else a

(* The squared distance from [(x, y)] to [(i, j)], when that is marked. *)
let[@def] squared (l : layer) (x : int) (y : int) (i : int) (j : int) =
  if yes l i j then (x - i) * (x - i) + (y - j) * (y - j) else nowhere

(* The smallest over the first [j] pixels of column [i]. *)
let[@def] rec in_column (l : layer) (x : int) (y : int) (i : int) (j : int) =
  if 0 < j then least (in_column l x y i (j - 1)) (squared l x y i (j - 1)) else nowhere
[@@decreases let j : int = j in if 0 < j then j else 0]

(* The smallest over the first [i] columns of a map with [h] rows. *)
let[@def] rec smallest (l : layer) (x : int) (y : int) (h : int) (i : int) =
  if 0 < i then least (smallest l x y h (i - 1)) (in_column l x y (i - 1) h) else nowhere
[@@decreases let i : int = i in if 0 < i then i else 0]
