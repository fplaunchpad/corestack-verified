(* The rule a second time: what is right for a line. [l] are its words and [a] the values that are given out for it. Nothing of gaps_spec.ml and
   question_spec.ml is used, not their types either: what a number is, is said by its place in the line. Each gap looks at each cell of the raster. The sum
   of roots is that of root_plain.ml, which the code uses too, and lean/ says what it means. *)
open Bigint
open Word_spec
open Plain

(* {1 The line}  Place 0 is [low], 1 [reach], 2 [tie], 3 [a], 4 [b], 5 W and 6 H. The cell in column [x] and row [y] is at place 7 + y W + x. *)

let[@def] wide (l : word list) : t = number_at l 5Z
let[@def] high (l : word list) : t = number_at l 6Z
let[@def] place (l : word list) (x : t) (y : t) : t = 7Z + y * wide l + x
(* The number of words that are neither a number nor M. *)
let[@def] rec odd_words (l : word list) : t = match l with [] -> 0Z | w :: r -> odd_words r + (match w with Odd -> 1Z | Word _ -> 0Z)
let[@def] is_question (l : word list) : bool =
  odd_words l = 0Z && is_number l 0Z && is_number l 2Z && is_number l 3Z && is_number l 4Z && is_number l 5Z && is_number l 6Z
  && not (outside 0Z (number_at l 2Z) 2Z) && 0Z <= wide l && 0Z <= high l && amount l = 7Z + wide l * high l

(* {1 Refusals} *)

let[@def] bad_size (l : word list) : bool = outside 1Z (wide l) 4_000Z || outside 1Z (high l) 4_000Z
let[@def] bad_reach (l : word list) : bool = is_number l 1Z && outside 1Z (number_at l 1Z) 10_000Z
let[@def] too_far (v : t) : bool = outside (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
(* A number at one of the places from [i] up to and without [stop] is out of range. *)
let[@def] rec bad_value (l : word list) (i : t) (stop : t) : bool = i < stop && ((is_number l i && too_far (number_at l i)) || bad_value l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] bad_scale (l : word list) : bool = outside 1Z (number_at l 3Z) 1_000_000_000Z || outside 1Z (number_at l 4Z) 1_000_000_000Z

(* {1 Cells} *)

let[@def] is_valid (l : word list) (x : t) (y : t) : bool = is_number l (place l x y) && number_at l 0Z <= number_at l (place l x y)
let[@def] value_at (l : word list) (x : t) (y : t) : t = number_at l (place l x y)
type quarter = Upper_left | Lower_left | Upper_right | Lower_right
let[@def] in_quarter (q : quarter) (i : t) (j : t) (x : t) (y : t) : bool =
  match q with Upper_left -> x <= i && y <= j | Lower_left -> x <= i && j < y | Upper_right -> i < x && y <= j | Lower_right -> i < x && j < y
let[@def] distance (i : t) (j : t) (x : t) (y : t) : t = (x - i) * (x - i) + (y - j) * (y - j)
let[@def] steps (u : t) (v : t) : t = if u < v then v - u else u - v
(* All cells, those that are [d] columns away, or those that are [d] rows away. *)
type among = All | Columns_off of t | Rows_off of t
let[@def] is_among (m : among) (i : t) (j : t) (x : t) (y : t) : bool = match m with All -> true | Columns_off d -> steps i x = d | Rows_off d -> steps j y = d
(* The cell is valid, lies in the quarter [q] of the gap in column [i] and row [j], has the squared distance [n], and is among [m]. *)
let[@def] is_picked (l : word list) (i : t) (j : t) (q : quarter) (n : t) (m : among) (x : t) (y : t) : bool =
  is_valid l x y && in_quarter q i j x y && distance i j x y = n && is_among m i j x y
(* How many such cells there are, and what their values add up to: in column [x] from row 0 to [y], and in the columns from 0 to [x]. *)
let[@def] rec count_in (l : word list) (i : t) (j : t) (q : quarter) (n : t) (m : among) (x : t) (y : t) : t =
  if y < 0Z then 0Z else count_in l i j q n m x (y - 1Z) + (if is_picked l i j q n m x y then 1Z else 0Z)
[@@decreases if y < 0Z then 0Z else y + 1Z]
let[@def] rec sum_in (l : word list) (i : t) (j : t) (q : quarter) (n : t) (m : among) (x : t) (y : t) : t =
  if y < 0Z then 0Z else sum_in l i j q n m x (y - 1Z) + (if is_picked l i j q n m x y then value_at l x y else 0Z)
[@@decreases if y < 0Z then 0Z else y + 1Z]
let[@def] rec count_to (l : word list) (i : t) (j : t) (q : quarter) (n : t) (m : among) (x : t) : t = if x < 0Z then 0Z else count_to l i j q n m (x - 1Z) + count_in l i j q n m x (high l - 1Z)
[@@decreases if x < 0Z then 0Z else x + 1Z]
let[@def] rec sum_to (l : word list) (i : t) (j : t) (q : quarter) (n : t) (m : among) (x : t) : t = if x < 0Z then 0Z else sum_to l i j q n m (x - 1Z) + sum_in l i j q n m x (high l - 1Z)
[@@decreases if x < 0Z then 0Z else x + 1Z]
let[@def] count (l : word list) (i : t) (j : t) (q : quarter) (n : t) (m : among) : t = count_to l i j q n m (wide l - 1Z)
let[@def] total (l : word list) (i : t) (j : t) (q : quarter) (n : t) (m : among) : t = sum_to l i j q n m (wide l - 1Z)

(* {1 Quarters} *)

let[@def] reach (l : word list) : t = if is_number l 1Z then number_at l 1Z else if high l <= wide l then wide l else high l
(* The smallest number from [n] to [last] that is the squared distance of a valid cell of the quarter, and 0 when none is. *)
let[@def] rec nearest_from (l : word list) (i : t) (j : t) (q : quarter) (n : t) (last : t) : t = if last < n then 0Z else if 1Z <= count l i j q n All then n else nearest_from l i j q (n + 1Z) last
[@@decreases if last < n then 0Z else last - n + 1Z]
(* The smallest squared distance, which is at least 1. It is 0 for an empty quarter. *)
let[@def] nearest (l : word list) (i : t) (j : t) (q : quarter) : t = nearest_from l i j q 1Z (reach l * reach l)
(* Of the cells with this distance: how far away in columns, or in rows, the one is that has the fewest of them between it and the gap. *)
let[@def] rec fewest_columns (l : word list) (i : t) (j : t) (q : quarter) (n : t) (d : t) : t = if n < d then d else if 1Z <= count l i j q n (Columns_off d) then d else fewest_columns l i j q n (d + 1Z)
[@@decreases if n < d then 0Z else n - d + 1Z]
let[@def] rec fewest_rows (l : word list) (i : t) (j : t) (q : quarter) (n : t) (d : t) : t = if n < d then d else if 1Z <= count l i j q n (Rows_off d) then d else fewest_rows l i j q n (d + 1Z)
[@@decreases if n < d then 0Z else n - d + 1Z]
(* The cells that give the value of the quarter: all of them for [mean], and one for [column] and for [row]. *)
let[@def] chosen (l : word list) (i : t) (j : t) (q : quarter) (n : t) : among =
  if number_at l 2Z = 0Z then All else if number_at l 2Z = 1Z then Columns_off (fewest_columns l i j q n 0Z) else Rows_off (fewest_rows l i j q n 0Z)
(* The value is [top] / [many]. *)
let[@def] top (l : word list) (i : t) (j : t) (q : quarter) : t = let n = nearest l i j q in if n = 0Z then 0Z else total l i j q n (chosen l i j q n)
let[@def] many (l : word list) (i : t) (j : t) (q : quarter) : t = let n = nearest l i j q in if n = 0Z then 0Z else count l i j q n (chosen l i j q n)
let[@def] squared (l : word list) (i : t) (j : t) (q : quarter) : t = let n = nearest l i j q in if n = 0Z then 1Z else n

(* {1 One cell of the answer} *)

let[@def] no_quarter (l : word list) (i : t) (j : t) : bool = nearest l i j Upper_left = 0Z && nearest l i j Lower_left = 0Z && nearest l i j Upper_right = 0Z && nearest l i j Lower_right = 0Z
(* [k] is the largest whole number that the value of the gap times a / b, and one half more, reaches. *)
let[@def] is_filled (l : word list) (i : t) (j : t) (k : t) : bool =
  Root_plain.is_largest (number_at l 3Z) (number_at l 4Z) k (top l i j Upper_left) (many l i j Upper_left) (squared l i j Upper_left) (top l i j Lower_left) (many l i j Lower_left) (squared l i j Lower_left)
    (top l i j Upper_right) (many l i j Upper_right) (squared l i j Upper_right) (top l i j Lower_right) (many l i j Lower_right) (squared l i j Lower_right)
let[@def] is_just (x : t option) (v : t) : bool = match x with Some w -> w = v | None -> false
(* The value [v] and the mark [m] are right for column [i] and row [j]. *)
let[@def] cell_right (l : word list) (i : t) (j : t) (v : t option) (m : t option) : bool =
  if is_valid l i j then is_just m 0Z && (match v with Some k -> is_nearest (value_at l i j * number_at l 3Z) (number_at l 4Z) k | None -> false)
  else if no_quarter l i j then is_just m 2Z && (match v with Some _ -> false | None -> true)
  else is_just m 1Z && (match v with Some k -> is_filled l i j k | None -> false)

(* {1 All of the answer}  Place 0 has a 0, and the value of the cell in column [i] and row [j] is at place 1 + 2 (j W + i), with its mark behind it. *)

let[@def] spot (l : word list) (i : t) (j : t) : t = 1Z + 2Z * (j * wide l + i)
let[@def] rec row_right (l : word list) (a : t option list) (j : t) (i : t) : bool =
  wide l <= i || (cell_right l i j (out a (spot l i j)) (out a (spot l i j + 1Z)) && row_right l a j (i + 1Z))
[@@decreases if wide l <= i then 0Z else wide l - i]
let[@def] rec rows_right (l : word list) (a : t option list) (j : t) : bool = high l <= j || (row_right l a j 0Z && rows_right l a (j + 1Z))
[@@decreases if high l <= j then 0Z else high l - j]
let[@def] raster_right (l : word list) (a : t option list) : bool = gives a 0Z 0Z && size a = 1Z + 2Z * (wide l * high l) && rows_right l a 0Z
(* 2 alone when the line is no question, 11 to 15 alone for Size, Reach, Low, Value and Scale, the first that holds, and else the raster. *)
let[@def] right (l : word list) (a : t option list) : bool =
  if not (is_question l) then alone a 2Z
  else if bad_size l then alone a 11Z
  else if bad_reach l then alone a 12Z
  else if too_far (number_at l 0Z) then alone a 13Z
  else if bad_value l 7Z (amount l) then alone a 14Z
  else if bad_scale l then alone a 15Z
  else raster_right l a
