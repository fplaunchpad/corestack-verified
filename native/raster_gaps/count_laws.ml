(* What is found column by column, from the gap on, is what rule_plain.ml counts in the whole raster. *)
open Bigint
open Word_spec
open Gaps_spec
open Plain
open Rule_plain
open Pile_laws

let[@def] quarter_of (up : bool) (left : bool) : quarter = if left then (if up then Upper_left else Lower_left) else if up then Upper_right else Lower_right
let[@def] on_side (left : bool) (i : t) (x : t) : bool = if left then x <= i else i < x
let (picked_is @ total) (l : word list) (i : t) (j : t) (up : bool) (left : bool) (n : t) (m : among) (x : t) (y : t) :
    {u : unit | is_picked l i j (quarter_of up left) n m x y === (is_valid l x y && on_side left i x && (if up then y <= j else j < y) && distance i j x y = n && is_among m i j x y)} =
  let q = quarter_of up left in quarter_of_def up left; is_picked_def l i j q n m x y; in_quarter_def q i j x y; on_side_def left i x

(* {1 One column} *)

(* Rows that are not in the quarter or are further away than [n] count nothing. *)
let[@def] is_idle (up : bool) (left : bool) (i : t) (j : t) (n : t) (x : t) (y : t) : bool = not (on_side left i x) || (if up then j < y else y <= j) || n < distance i j x y
let (idle_cell @ total) (l : word list) (i : t) (j : t) (up : bool) (left : bool) (n : t) (m : among) (x : t) (y : {y : t | is_idle up left i j n x y}) : {u : unit | not (is_picked l i j (quarter_of up left) n m x y)} =
  picked_is l i j up left n m x y; is_idle_def up left i j n x y
let (rows_apart @ total) (i : t) (j : t) (x : t) (y : t) (z : {z : t | (z < y && y <= j) || (j <= y && y < z)}) : {u : unit | distance i j x y < distance i j x z} =
  distance_def i j x y; distance_def i j x z; let p = ghost_ (y - j) in let q = ghost_ (z - y) in
  let _ : {u : unit | 0Z <= p * q && 1Z <= q * q && (z - j) * (z - j) = p * p + 2Z * (p * q) + q * q && (y - j) * (y - j) = p * p} = () in ()
(* The rows from 0 to [y], above the row [z], and all of them less near to the gap. *)
let rec (above_idle @ total) (l : word list) (i : t) (j : t) (left : bool) (n : t) (m : among) (x : t) (z : {z : t | z <= j && n <= distance i j x z}) (y : {y : t | y < z}) :
    {u : unit | count_in l i j (quarter_of true left) n m x y = 0Z && sum_in l i j (quarter_of true left) n m x y = 0Z} =
  let q = quarter_of true left in count_in_def l i j q n m x y; sum_in_def l i j q n m x y;
  if y < 0Z then () else begin rows_apart i j x z y; is_idle_def true left i j n x y; idle_cell l i j true left n m x y; above_idle l i j left n m x z (y - 1Z) end
[@@decreases if y < 0Z then 0Z else y + 1Z]
let (one_cell @ total) (l : word list) (i : t) (j : t) (up : bool) (left : bool) (n : t) (m : among) (x : t) (y : {y : t | 0Z <= y}) :
    {u : unit | let q = quarter_of up left in count_in l i j q n m x y = count_in l i j q n m x (y - 1Z) + (if is_picked l i j q n m x y then 1Z else 0Z)
      && sum_in l i j q n m x y = sum_in l i j q n m x (y - 1Z) + (if is_picked l i j q n m x y then value_at l x y else 0Z)} =
  let q = quarter_of up left in count_in_def l i j q n m x y; sum_in_def l i j q n m x y
let[@def] is_that (n : t) (m : among) (i : t) (j : t) (x : t) (c : cell) : bool = distance i j x c.y = n && is_among m i j x c.y
let[@def] says_one (l : word list) (i : t) (j : t) (n : t) (m : among) (x : t) (c : cell option) (many_ : t) (sum_ : t) : bool =
  match c with
  | None -> many_ = 0Z && sum_ = 0Z
  | Some c -> is_valid l x c.y && c.v = value_at l x c.y && (distance i j x c.y < n || (many_ = (if is_that n m i j x c then 1Z else 0Z) && sum_ = (if is_that n m i j x c then c.v else 0Z)))
let rec (upper_column @ total) (l : word list) (i : t) (j : t) (left : bool) (n : t) (m : among) (x : {x : t | on_side left i x}) (y : {y : t | y <= j}) :
    {u : unit | let q = quarter_of true left in says_one l i j n m x (above l x y) (count_in l i j q n m x y) (sum_in l i j q n m x y)
      && (match above l x y with Some c -> 0Z <= c.y && c.y <= y | None -> true)} =
  let q = quarter_of true left in let c = above l x y in above_def l x y; says_one_def l i j n m x c (count_in l i j q n m x y) (sum_in l i j q n m x y);
  if y < 0Z then begin count_in_def l i j q n m x y; sum_in_def l i j q n m x y end
  else begin
    one_cell l i j true left n m x y; picked_is l i j true left n m x y;
    if is_valid l x y then begin
      is_that_def n m i j x { y; v = value_at l x y }; if n <= distance i j x y then above_idle l i j left n m x y (y - 1Z) else ()
    end else begin upper_column l i j left n m x (y - 1Z); says_one_def l i j n m x c (count_in l i j q n m x (y - 1Z)) (sum_in l i j q n m x (y - 1Z)) end
  end
[@@decreases if y < 0Z then 0Z else y + 1Z]
(* The rows behind [j] are not in an upper quarter, and those up to [j] not in a lower one. *)
let rec (upper_ends @ total) (l : word list) (i : t) (j : {j : t | -1Z <= j}) (left : bool) (n : t) (m : among) (x : t) (y : {y : t | j <= y}) :
    {u : unit | let q = quarter_of true left in count_in l i j q n m x y = count_in l i j q n m x j && sum_in l i j q n m x y = sum_in l i j q n m x j} =
  if y = j then () else begin one_cell l i j true left n m x y; picked_is l i j true left n m x y; upper_ends l i j left n m x (y - 1Z) end
[@@decreases y - j]
let rec (lower_begins @ total) (l : word list) (i : t) (j : t) (left : bool) (n : t) (m : among) (x : t) (y : {y : t | y <= j}) :
    {u : unit | let q = quarter_of false left in count_in l i j q n m x y = 0Z && sum_in l i j q n m x y = 0Z} =
  let q = quarter_of false left in count_in_def l i j q n m x y; sum_in_def l i j q n m x y; if y < 0Z then () else begin picked_is l i j false left n m x y; lower_begins l i j left n m x (y - 1Z) end
[@@decreases if y < 0Z then 0Z else y + 1Z]
let rec (below_idle @ total) (l : word list) (i : t) (j : {j : t | -1Z <= j}) (left : bool) (n : t) (m : among) (x : t) (z : {z : t | j < z && n <= distance i j x z}) (y : {y : t | z <= y}) :
    {u : unit | let q = quarter_of false left in count_in l i j q n m x y = count_in l i j q n m x z && sum_in l i j q n m x y = sum_in l i j q n m x z} =
  if y = z then () else begin rows_apart i j x z y; is_idle_def false left i j n x y; idle_cell l i j false left n m x y; one_cell l i j false left n m x y; below_idle l i j left n m x z (y - 1Z) end
[@@decreases y - z]
let rec (lower_column @ total) (l : word list) (i : t) (j : {j : t | -1Z <= j}) (left : bool) (n : t) (m : among) (x : {x : t | on_side left i x}) (y : {y : t | j <= y && y < high l && count_in l i j (quarter_of false left) n m x y = 0Z && sum_in l i j (quarter_of false left) n m x y = 0Z}) :
    {u : unit | let q = quarter_of false left in says_one l i j n m x (below l x y) (count_in l i j q n m x (high l - 1Z)) (sum_in l i j q n m x (high l - 1Z))
      && (match below l x y with Some c -> y < c.y && c.y < high l | None -> true)} =
  let q = quarter_of false left in let c = below l x y in let h = high l - 1Z in below_def l x y; says_one_def l i j n m x c (count_in l i j q n m x h) (sum_in l i j q n m x h);
  if y = h then () else begin
    let z = y + 1Z in one_cell l i j false left n m x z; picked_is l i j false left n m x z;
    if is_valid l x z then begin is_that_def n m i j x { y = z; v = value_at l x z }; if n <= distance i j x z then below_idle l i j left n m x z h else () end
    else lower_column l i j left n m x z
  end
[@@decreases high l - y]
(* What the nearest valid cell of a column says about all its rows. *)
let (column_told @ total) (l : word list) (i : t) (j : {j : t | 0Z <= j && j < high l}) (up : bool) (left : bool) (n : t) (m : among) (x : {x : t | on_side left i x}) :
    {u : unit | let q = quarter_of up left in says_one l i j n m x (seen_at l up x j) (count_in l i j q n m x (high l - 1Z)) (sum_in l i j q n m x (high l - 1Z))
      && (match seen_at l up x j with Some c -> 0Z <= c.y && c.y < high l && (if up then c.y <= j else j < c.y) | None -> true)} =
  seen_at_def l up x j;
  if up then begin upper_column l i j left n m x j; upper_ends l i j left n m x (high l - 1Z) end
  else begin lower_begins l i j left n m x j; lower_column l i j left n m x j end
let rec (column_off @ total) (l : word list) (i : t) (j : t) (up : bool) (left : bool) (n : t) (m : among) (x : {x : t | not (on_side left i x)}) (y : t) :
    {u : unit | let q = quarter_of up left in count_in l i j q n m x y = 0Z && sum_in l i j q n m x y = 0Z} =
  let q = quarter_of up left in count_in_def l i j q n m x y; sum_in_def l i j q n m x y; if y < 0Z then () else begin picked_is l i j up left n m x y; column_off l i j up left n m x (y - 1Z) end
[@@decreases if y < 0Z then 0Z else y + 1Z]

(* {1 The columns, from the gap on} *)

let[@def] rec count_out (l : word list) (i : t) (j : t) (up : bool) (left : bool) (n : t) (m : among) (x : t) : t =
  if 0Z <= x && x < wide l then count_in l i j (quarter_of up left) n m x (high l - 1Z) + count_out l i j up left n m (if left then x - 1Z else x + 1Z) else 0Z
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
let[@def] rec sum_out (l : word list) (i : t) (j : t) (up : bool) (left : bool) (n : t) (m : among) (x : t) : t =
  if 0Z <= x && x < wide l then sum_in l i j (quarter_of up left) n m x (high l - 1Z) + sum_out l i j up left n m (if left then x - 1Z else x + 1Z) else 0Z
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
let rec (left_out @ total) (l : word list) (i : {i : t | i < wide l}) (j : t) (up : bool) (n : t) (m : among) (x : {x : t | x < wide l}) :
    {u : unit | let q = quarter_of up true in (i < x || (count_to l i j q n m x = count_out l i j up true n m x && sum_to l i j q n m x = sum_out l i j up true n m x))
      && (x < i || -1Z > i || (count_to l i j q n m x = count_to l i j q n m i && sum_to l i j q n m x = sum_to l i j q n m i))} =
  let q = quarter_of up true in count_to_def l i j q n m x; sum_to_def l i j q n m x; count_out_def l i j up true n m x; sum_out_def l i j up true n m x; on_side_def true i x;
  if x < 0Z then () else begin (if i < x then column_off l i j up true n m x (high l - 1Z) else ()); left_out l i j up n m (x - 1Z) end
[@@decreases if x < 0Z then 0Z else x + 1Z]
let rec (right_off @ total) (l : word list) (i : t) (j : t) (up : bool) (n : t) (m : among) (x : {x : t | x <= i}) : {u : unit | count_to l i j (quarter_of up false) n m x = 0Z && sum_to l i j (quarter_of up false) n m x = 0Z} =
  let q = quarter_of up false in count_to_def l i j q n m x; sum_to_def l i j q n m x; on_side_def false i x; if x < 0Z then () else begin column_off l i j up false n m x (high l - 1Z); right_off l i j up n m (x - 1Z) end
[@@decreases if x < 0Z then 0Z else x + 1Z]
let rec (right_out @ total) (l : word list) (i : t) (j : t) (up : bool) (n : t) (m : among) (x : {x : t | 0Z <= x && x <= wide l}) :
    {u : unit | let q = quarter_of up false in let w = wide l - 1Z in count_to l i j q n m w = count_to l i j q n m (x - 1Z) + count_out l i j up false n m x && sum_to l i j q n m w = sum_to l i j q n m (x - 1Z) + sum_out l i j up false n m x} =
  let q = quarter_of up false in count_out_def l i j up false n m x; sum_out_def l i j up false n m x; if x = wide l then () else begin count_to_def l i j q n m x; sum_to_def l i j q n m x; right_out l i j up n m (x + 1Z) end
[@@decreases wide l - x]
let[@def] first_column (left : bool) (i : t) : t = if left then i else i + 1Z
let (whole_raster @ total) (l : word list) (i : {i : t | 0Z <= i && i < wide l}) (j : t) (up : bool) (left : bool) (n : t) (m : among) :
    {u : unit | let q = quarter_of up left in count l i j q n m = count_out l i j up left n m (first_column left i) && total l i j q n m = sum_out l i j up left n m (first_column left i)} =
  let q = quarter_of up left in count_def l i j q n m; total_def l i j q n m; first_column_def left i;
  if left then begin left_out l i j up n m i; left_out l i j up n m (wide l - 1Z) end else begin right_off l i j up n m i; right_out l i j up n m (i + 1Z) end
