(* Section 17 of the rule, what its entries share: the cells of the watersheds and of their years. Definition.

   A question is [17 entry W Y], the arguments of the entry, and the cells of the W watersheds, one watershed behind the other. A watershed has first the cells that
   it has once, and then for each of the Y years those of a year. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec

(* Of [l] cell number [at], counted from 0, and then each that is [step] cells behind the one before, [n] in all. *)
let[@def] rec every (step : t) (n : t) (l : cell list) : cell list = if n <= 0Z then [] else match l with [] -> [] | c :: _ -> c :: every step (n - 1Z) (cells_behind step l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] pick (at : t) (step : t) (n : t) (l : cell list) : cell list = every step n (cells_behind at l)

(* The same column of all [n] watersheds, of [size] cells each, is within its range. *)
let[@def] rec column_fits (low : t) (high : t) (at : t) (step : t) (years : t) (size : t) (n : t) (l : cell list) : bool =
  n <= 0Z || (are_cells low high (pick at step years l) && column_fits low high at step years size (n - 1Z) (cells_behind size l))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] is_amount (at : t) (step : t) (years : t) (size : t) (n : t) (l : cell list) : bool = column_fits (-100_000_000_000_000Z) 100_000_000_000_000Z at step years size n l
let[@def] is_area (at : t) (step : t) (years : t) (size : t) (n : t) (l : cell list) : bool = column_fits 0Z 100_000_000_000_000Z at step years size n l

(* What stands behind the arguments has the right length. *)
let[@def] is_grid (once : t) (yearly : t) (w : t) (y : t) (l : word list) : bool = 0Z <= w && 0Z <= y && words l = 2Z * (w * (once + y * yearly))
let[@def] has_years (w : t) (y : t) : bool = 1Z <= w && w <= 100_000Z && 1Z <= y && y <= 100Z
let[@def] has_no_years (w : t) (y : t) : bool = 1Z <= w && w <= 100_000Z && y = 0Z

(* A figure of a step as a cell of the next, exact and with a divisor of 1. *)
let[@def] as_cell (e : exact) : cell = over e.lack e.top
(* And a cell as a figure of a step. *)
let[@def] exactly (c : cell) : exact = { top = num c; under = 1Z; lack = c.why }
