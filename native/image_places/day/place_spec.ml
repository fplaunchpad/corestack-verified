(* Sections 2 and 3 of rule_11.md for the grids `quarter` and `degree`: the place, its four cells, and the block. Definition, and also the code. *)
open Bigint
open Pet_asked
open Range_spec

(* {1 The place}  The longitude is x / under and the latitude y / under, in degrees. *)

type site = { x : t; y : t; under : t }
let[@def] place_of (s : spot) : site =
  match s with
  | Point (x, y, under) -> { x; y; under }
  | Grid (west, north, size, under, column, row) -> { x = 2Z * west + (2Z * column + 1Z) * size; y = 2Z * north - (2Z * row + 1Z) * size; under = 2Z * under }
let[@def] is_long (v : t) : bool = in_ 1Z v 1_000_000_000_000_000_000Z
let[@def] spot_in_range (s : spot) : bool =
  let p = place_of s in
  (match s with Point (_, _, under) -> is_long under | Grid (_, _, size, under, column, row) -> is_long size && is_long under && in_ 0Z column 10_000_000Z && in_ 0Z row 10_000_000Z)
  && in_ (0Z - 180Z * p.under) p.x (180Z * p.under) && in_ (0Z - 60Z * p.under) p.y (60Z * p.under)

(* {1 Between four cells}  A degree has [per] cells, 4 for `quarter` and 1 for `degree`. With C = per (180 + longitude) - 1/2 and L = per (90 - latitude) - 1/2, the left column is
   [left], the upper row is [upper], and the rests of C and L are [right] / [whole] and [down] / [whole]. *)

type spread = { left : t; upper : t; right : t; down : t; whole : t }
let[@def] spread_of (per : t) (p : site) : spread =
  let whole = 2Z * p.under in let c = 2Z * per * (180Z * p.under + p.x) - p.under in let l = 2Z * per * (90Z * p.under - p.y) - p.under in
  let left = c / whole in let upper = l / whole in { left; upper; right = c - left * whole; down = l - upper * whole; whole }

(* {1 The block}  Its cells are those of GLDAS, 1,440 columns and 600 rows. *)

let[@def] block_in_grid (b : block) : bool =
  in_ 1Z b.width 400Z && in_ 1Z b.height 400Z && 0Z <= b.first_column && b.first_column + b.width <= 1_440Z && 0Z <= b.first_row && b.first_row + b.height <= 600Z
let[@def] has_cell (b : block) (column : t) (row : t) : bool = b.first_column <= column && column < b.first_column + b.width && b.first_row <= row && row < b.first_row + b.height
let[@def] rec number_in (l : t option list) (i : t) : t option = match l with [] -> None | v :: r -> if i <= 0Z then v else number_in r (i - 1Z)
let[@def] stored_at (b : block) (l : t option list) (column : t) (row : t) : t option = if has_cell b column row then number_in l ((row - b.first_row) * b.width + (column - b.first_column)) else None
