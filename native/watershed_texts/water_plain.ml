(* Section 10 a second time: the state of the groundwater, and how much is extracted. Places: 1 zero, 2 flat, 3 balance, 5 trend, 7 aquifer, 9 stage. *)
open Bigint
open Word_spec
open Plain

let[@def] water_question (l : word list) : bool = amount l = 11Z
let[@def] water_argument (l : word list) : bool = bad_argument l 1Z 0Z 1Z || bad_argument l 2Z 0Z 1Z
let[@def] water_range (l : word list) : bool = bad_cell l 3Z (-100_000_000_000_000Z) 100_000_000_000_000Z || bad_cell l 5Z (-1Z) 1Z || bad_cell l 7Z 0Z 1Z || bad_cell l 9Z 0Z 4Z

(* The states stand in a table of three rows and three columns, and are counted along the rows. *)
let[@def] row_of (l : word list) : t =
  if number_at l 3Z < 0Z then 3Z else if number_at l 3Z = 0Z && number_at l 1Z = 1Z then 2Z else 1Z
let[@def] column_of (l : word list) : t =
  if number_at l 5Z < 0Z then 3Z else if number_at l 5Z = 0Z then (if number_at l 2Z = 1Z then 2Z else 3Z) else 1Z
let[@def] is_state (l : word list) (v : t) : bool = v + 3Z = 3Z * row_of l + column_of l
let[@def] water_says (l : word list) (a : t option list) : bool =
  let is_hard = why l 7Z = 0Z && number_at l 7Z = 0Z in
  size a = 5Z && is_figure_that a 1Z (or_else (why l 3Z) (why l 5Z)) (is_state l (value a 1Z))
  && is_figure a 3Z (if is_hard then 0Z else or_else (why l 7Z) (or_else (why l 9Z) (no_answer_if (4Z <= number_at l 9Z)))) (if is_hard then 0Z else 1Z + number_at l 9Z)
