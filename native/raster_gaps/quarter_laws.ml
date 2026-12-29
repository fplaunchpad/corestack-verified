(* The search over a pile gives the distance and the value that rule_plain.ml says for the quarter. *)
open Bigint
open Word_spec
open Gaps_spec
open Plain
open Rule_plain
open Pile_laws
open Count_laws
open Best_laws

(* No other cell is at the place of the gap. *)
let (apart @ total) (i : t) (j : t) (x : t) (y : t) : {u : unit | 0Z <= distance i j x y && (1Z <= distance i j x y || (x = i && y = j))} =
  distance_def i j x y; let p = ghost_ (x - i) in let q = ghost_ (y - j) in let _ : {u : unit | 0Z <= p * p && 0Z <= q * q && (p = 0Z || 1Z <= p * p) && (q = 0Z || 1Z <= q * q)} = () in ()
let rec (rows_apart_ @ total) (l : word list) (i : t) (j : {j : t | not (is_valid l i j)}) (q : quarter) (n : {n : t | n <= 0Z}) (m : among) (x : t) (y : t) : {u : unit | count_in l i j q n m x y = 0Z} =
  count_in_def l i j q n m x y; if y < 0Z then () else begin is_picked_def l i j q n m x y; apart i j x y; rows_apart_ l i j q n m x (y - 1Z) end
[@@decreases if y < 0Z then 0Z else y + 1Z]
let rec (none_at_gap @ total) (l : word list) (i : t) (j : {j : t | not (is_valid l i j)}) (q : quarter) (n : {n : t | n <= 0Z}) (m : among) (x : t) : {u : unit | count_to l i j q n m x = 0Z} =
  count_to_def l i j q n m x; if x < 0Z then () else begin rows_apart_ l i j q n m x (high l - 1Z); none_at_gap l i j q n m (x - 1Z) end
[@@decreases if x < 0Z then 0Z else x + 1Z]

(* {1 The searches of rule_plain.ml}  Each ends at the number for which there is a cell and before which there is none. *)

let rec (nearest_found @ total) (l : word list) (tie : t) (up : bool) (left : bool) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l}) (last : t) (p : {p : best | p.n = last + 1Z}) (n : {n : t | n <= last + 1Z && n <= (from_all l tie up left i j (first_column left i) p).n}) :
    {u : unit | let s = (from_all l tie up left i j (first_column left i) p).n in nearest_from l i j (quarter_of up left) n last = (if last < s then 0Z else s)} =
  let x = first_column left i in let s = (from_all l tie up left i j x p).n in let q = quarter_of up left in nearest_from_def l i j q n last; first_column_def left i; on_side_def left i x; falls l tie up left i j x p; whole_raster l i j up left n All;
  if last < n then () else if n = s then one_is_there l tie up left i j x p else begin none_nearer l tie up left i j x p All n; nearest_found l tie up left i j last p (n + 1Z) end
[@@decreases last + 1Z - n]
let rec (columns_found @ total) (l : word list) (up : bool) (left : bool) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l}) (p : {p : best | (from_all l 1Z up left i j (first_column left i) p).n < p.n}) (e : {e : t | e <= first_with l up left i j (from_all l 1Z up left i j (first_column left i) p).n (first_column left i)}) :
    {u : unit | let x = first_column left i in let n = (from_all l 1Z up left i j x p).n in fewest_columns l i j (quarter_of up left) n e = first_with l up left i j n x} =
  let x = first_column left i in let n = (from_all l 1Z up left i j x p).n in let q = quarter_of up left in first_column_def left i; on_side_def left i x; fewest_columns_def l i j q n e; column_told_ l up left i j x p e; whole_raster l i j up left n (Columns_off e);
  if e = first_with l up left i j n x then () else columns_found l up left i j p (e + 1Z)
[@@decreases first_with l up left i j (from_all l 1Z up left i j (first_column left i) p).n (first_column left i) - e]
let rec (rows_found @ total) (l : word list) (up : bool) (left : bool) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l}) (p : {p : best | (from_all l 2Z up left i j (first_column left i) p).n < p.n}) (e : {e : t | e <= last_with l up left i j (from_all l 2Z up left i j (first_column left i) p).n (first_column left i)}) :
    {u : unit | let x = first_column left i in let n = (from_all l 2Z up left i j x p).n in fewest_rows l i j (quarter_of up left) n e = last_with l up left i j n x} =
  let x = first_column left i in let n = (from_all l 2Z up left i j x p).n in let q = quarter_of up left in first_column_def left i; on_side_def left i x; fewest_rows_def l i j q n e; row_told_ l up left i j x p e; whole_raster l i j up left n (Rows_off e);
  if e = last_with l up left i j n x then () else rows_found l up left i j p (e + 1Z)
[@@decreases last_with l up left i j (from_all l 2Z up left i j (first_column left i) p).n (first_column left i) - e]

(* {1 A quarter} *)

let (quarter_is @ total) (l : word list) (up : bool) (left : bool) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l && not (is_valid l i j)}) (tie : {tie : t | tie = number_at l 2Z && 0Z <= tie && tie <= 2Z}) (far : {far : t | far = reach l * reach l}) :
    {u : unit | let q = quarter_of up left in let r = nearest_in tie far i (pile_from l up left j (first_column left i)) in
      r.n = squared l i j q && r.top = top l i j q && r.many = many l i j q && (r.many = 0Z) === (nearest l i j q = 0Z) && 0Z <= r.many && 1Z <= r.n && (r.many <> 0Z || (r.top = 0Z && r.n = 1Z))} =
  let q = quarter_of up left in let x = first_column left i in let p = { n = far + 1Z; top = 0Z; many = 0Z } in let pile = pile_from l up left j x in
  nearest_in_def tie far i pile; first_column_def left i; on_side_def left i x; is_beyond_def left i x; pile_is l tie up left i j x p; let r = from_all l tie up left i j x p in
  let n = r.n in let _ : {u : unit | 0Z <= far} = () in falls l tie up left i j x p; whole_raster l i j up left n All; count_def l i j q n All; (if n < p.n then one_is_there l tie up left i j x p else ()); (if n <= 0Z then none_at_gap l i j q n All (wide l - 1Z) else ());
  let _ : {u : unit | 1Z <= n} = () in nearest_found l tie up left i j far p 1Z; nearest_def l i j q; squared_def l i j q; top_def l i j q; many_def l i j q; chosen_def l i j q n;
  if far < n then ()
  else if tie = 0Z then mean_told l up left i j x p
  else if tie = 1Z then begin let d = first_with l up left i j n x in column_told_ l up left i j x p 0Z; columns_found l up left i j p 0Z; whole_raster l i j up left n (Columns_off d) end
  else begin let d = last_with l up left i j n x in row_told_ l up left i j x p 0Z; rows_found l up left i j p 0Z; whole_raster l i j up left n (Rows_off d) end
