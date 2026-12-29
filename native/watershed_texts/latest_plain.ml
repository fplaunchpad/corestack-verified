(* Section 11 a second time: the latest year with figures. Places: 1 w, 2 filled, 3 years, 4 W, 5 F, 6 Y, 7 the number of sums, then from 8 on the cells, by
   column, year and watershed, and behind them the sums, each a number of columns and then these. *)
open Bigint
open Word_spec
open Plain

(* The first cell of column [f] in year [y]. Both are counted from 1. *)
let[@def] cells_at (l : word list) (f : t) (y : t) : t = 8Z + 2Z * (((f - 1Z) * number_at l 6Z + y - 1Z) * number_at l 4Z)
(* The place behind the last cell. *)
let[@def] sums_at (l : word list) : t = 8Z + 2Z * (number_at l 5Z * number_at l 6Z * number_at l 4Z)

(* {1 The sums of the question}  One that starts at place [p] has its columns from p + 1 on. *)

let[@def] sum_end (l : word list) (p : t) : t = p + 1Z + number_at l p
let[@def] rec sums_fit (l : word list) (p : t) (n : t) : bool =
  if n <= 0Z then p = amount l else is_number l p && 0Z <= number_at l p && sum_end l p <= amount l && sums_fit l (sum_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec again (l : word list) (column : t) (q : t) (stop : t) : bool = q < stop && (number_at l q = column || again l column (q + 1Z) stop)
[@@decreases if q < stop then stop - q else 0Z]
let[@def] rec bad_columns (l : word list) (q : t) (stop : t) : bool = q < stop && (bad_argument l q 1Z (number_at l 5Z) || again l (number_at l q) (q + 1Z) stop || bad_columns l (q + 1Z) stop)
[@@decreases if q < stop then stop - q else 0Z]
let[@def] rec some_bad_sum (l : word list) (p : t) (n : t) : bool = 1Z <= n && (bad_columns l (p + 1Z) (sum_end l p) || some_bad_sum l (sum_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec some_empty_sum (l : word list) (p : t) (n : t) : bool = 1Z <= n && (number_at l p = 0Z || some_empty_sum l (sum_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]

let[@def] latest_question (l : word list) : bool =
  8Z <= amount l && is_number l 4Z && is_number l 5Z && is_number l 6Z && is_number l 7Z && 0Z <= number_at l 4Z && 0Z <= number_at l 5Z && 0Z <= number_at l 6Z && 0Z <= number_at l 7Z
  && sums_at l <= amount l && sums_fit l (sums_at l) (number_at l 7Z)
let[@def] latest_argument (l : word list) : bool = bad_argument l 1Z 1Z (number_at l 4Z) || bad_argument l 2Z 0Z 1Z || bad_argument l 3Z 0Z 1Z || some_bad_sum l (sums_at l) (number_at l 7Z)
let[@def] latest_size (l : word list) : bool =
  100_001Z <= number_at l 4Z || outside 1Z (number_at l 5Z) 20Z || outside 1Z (number_at l 6Z) 100Z || 21Z <= number_at l 7Z || some_empty_sum l (sums_at l) (number_at l 7Z)
let[@def] latest_range (l : word list) : bool = some_bad l 8Z (sums_at l) (-100_000_000_000_000Z) 100_000_000_000_000Z

(* {1 The year of a column} *)

let[@def] fills (l : word list) (p : t) : bool = why l p = 0Z && (number_at l 2Z = 1Z || number_at l p <> 0Z)
let[@def] rec some_fills (l : word list) (p : t) (stop : t) : bool = p < stop && (fills l p || some_fills l (p + 2Z) stop)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] is_filled (l : word list) (f : t) (y : t) : bool = some_fills l (cells_at l f y) (cells_at l f y + 2Z * number_at l 4Z)
(* The columns from [f] on. *)
let[@def] rec all_filled (l : word list) (y : t) (f : t) : bool = number_at l 5Z < f || (is_filled l f y && all_filled l y (f + 1Z))
[@@decreases if number_at l 5Z < f then 0Z else number_at l 5Z - f + 1Z]
let[@def] can_be_year (l : word list) (f : t) (y : t) : bool = if number_at l 3Z = 0Z then is_filled l f y else all_filled l y 1Z
let[@def] rec none_from (l : word list) (f : t) (y : t) : bool = number_at l 6Z < y || (not (can_be_year l f y) && none_from l f (y + 1Z))
[@@decreases if number_at l 6Z < y then 0Z else number_at l 6Z - y + 1Z]
(* [y] is the last year that can be the year of the column, or 0 when none can. *)
let[@def] is_year_of (l : word list) (f : t) (y : t) : bool = 0Z <= y && y <= number_at l 6Z && (y = 0Z || can_be_year l f y) && none_from l f (y + 1Z)

let[@def] rec all_absent (l : word list) (p : t) (stop : t) : bool = stop <= p || (why l p = 1Z && all_absent l (p + 2Z) stop)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] own_cell (l : word list) (f : t) (y : t) : t = cells_at l f y + 2Z * (number_at l 1Z - 1Z)

(* {1 The answer}  Column [f] has its year at place 3 f - 2 and its figure at 3 f - 1, with the reason at 3 f. *)

let[@def] column_says (l : word list) (a : t option list) (f : t) : bool =
  let y = value a (3Z * f - 2Z) in
  not (is_none a (3Z * f - 2Z)) && is_year_of l f y
  && (if y = 0Z then is_figure a (3Z * f - 1Z) (if all_absent l (cells_at l f 1Z) (cells_at l (f + 1Z) 1Z) then 1Z else 5Z) 0Z
      else is_figure a (3Z * f - 1Z) (why l (own_cell l f y)) (number_at l (own_cell l f y)))
let[@def] rec columns_say (l : word list) (a : t option list) (f : t) : bool = number_at l 5Z < f || (column_says l a f && columns_say l a (f + 1Z))
[@@decreases if number_at l 5Z < f then 0Z else number_at l 5Z - f + 1Z]
(* The first reason among the figures of the columns that are named from place [q] on, and what these figures add up to. *)
let[@def] rec sum_reason (l : word list) (a : t option list) (q : t) (stop : t) : t = if stop <= q then 0Z else or_else (value a (3Z * number_at l q)) (sum_reason l a (q + 1Z) stop)
[@@decreases if q < stop then stop - q else 0Z]
let[@def] rec sum_total (l : word list) (a : t option list) (q : t) (stop : t) : t = if stop <= q then 0Z else sum_total l a (q + 1Z) stop + value a (3Z * number_at l q - 1Z)
[@@decreases if q < stop then stop - q else 0Z]
(* The sums from the one at place [p] on, which stand from place [o] on in the answer. *)
let[@def] rec sums_say (l : word list) (a : t option list) (p : t) (n : t) (o : t) : bool =
  n <= 0Z || (is_figure a o (sum_reason l a (p + 1Z) (sum_end l p)) (sum_total l a (p + 1Z) (sum_end l p)) && sums_say l a (sum_end l p) (n - 1Z) (o + 2Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] latest_says (l : word list) (a : t option list) : bool =
  size a = 1Z + 3Z * number_at l 5Z + 2Z * number_at l 7Z && columns_say l a 1Z && sums_say l a (sums_at l) (number_at l 7Z) (1Z + 3Z * number_at l 5Z)
