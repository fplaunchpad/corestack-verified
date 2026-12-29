(* Section 17 a second time, what its entries share. Places: 1 the entry, 2 W, 3 Y, the arguments from 4 on, and the cells behind them, watershed by watershed. *)
open Bigint
open Word_spec
open Plain

(* {1 Form and ranges}  A watershed has [once] cells and then [yearly] cells for each year. *)

let[@def] watershed_size (l : word list) (once : t) (yearly : t) : t = 2Z * (once + number_at l 3Z * yearly)
let[@def] grid_question (l : word list) (first : t) (once : t) (yearly : t) : bool =
  first <= amount l && is_number l 2Z && is_number l 3Z && 0Z <= number_at l 2Z && 0Z <= number_at l 3Z && amount l = first + number_at l 2Z * watershed_size l once yearly
let[@def] yearly_size (l : word list) : bool = outside 1Z (number_at l 2Z) 100_000Z || outside 1Z (number_at l 3Z) 100Z
let[@def] once_size (l : word list) : bool = outside 1Z (number_at l 2Z) 100_000Z || number_at l 3Z <> 0Z
(* One of the [n] cells at place [p] and each [step] places on is outside its range. *)
let[@def] rec bad_column (l : word list) (p : t) (step : t) (n : t) (low : t) (high : t) : bool = 1Z <= n && (bad_cell l p low high || bad_column l (p + step) step (n - 1Z) low high)
[@@decreases if n <= 0Z then 0Z else n]
(* The same for [w] watersheds, of [size] places each. *)
let[@def] rec bad_in_watersheds (l : word list) (p : t) (step : t) (n : t) (size : t) (w : t) (low : t) (high : t) : bool =
  1Z <= w && (bad_column l p step n low high || bad_in_watersheds l (p + size) step n size (w - 1Z) low high)
[@@decreases if w <= 0Z then 0Z else w]
let[@def] bad_amounts (l : word list) (p : t) (step : t) (n : t) (size : t) : bool = bad_in_watersheds l p step n size (number_at l 2Z) (-100_000_000_000_000Z) 100_000_000_000_000Z
let[@def] bad_areas (l : word list) (p : t) (step : t) (n : t) (size : t) : bool = bad_in_watersheds l p step n size (number_at l 2Z) 0Z 100_000_000_000_000Z

(* {1 What an answer shows}  A number alone, or a figure: why it is missing, or 0 and a fraction, which is given as the nearest whole number. *)

type item = Number of t | Figure of t * t * t
let[@def] rec shows (a : t option list) (o : t) (items : item list) : bool =
  match items with
  | [] -> size a = o
  | Number v :: rest -> gives a o v && shows a (o + 1Z) rest
  | Figure (reason, top, under) :: rest -> is_quotient a o reason top under && shows a (o + 2Z) rest
