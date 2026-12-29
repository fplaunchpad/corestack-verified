(* What is left when all columns of a quarter have been looked at: the smallest distance, and the value that [tie] asks for. *)
open Bigint
open Word_spec
open Gaps_spec
open Plain
open Rule_plain
open Pile_laws
open Count_laws

let[@def] onward (left : bool) (x : t) : t = if left then x - 1Z else x + 1Z
let (side_goes_on @ total) (left : bool) (i : t) (x : {x : t | on_side left i x}) : {u : unit | on_side left i (onward left x)} = on_side_def left i x; onward_def left x; on_side_def left i (onward left x)

(* {1 The smallest distance} *)

let rec (falls @ total) (l : word list) (tie : t) (up : bool) (left : bool) (i : t) (j : t) (x : t) (p : best) : {u : unit | (from_all l tie up left i j x p).n <= p.n} =
  from_all_def l tie up left i j x p; if 0Z <= x && x < wide l then begin
    let c = seen_at l up x j in with_column_def tie i j x c p; (match c with None -> () | Some c -> cell_smaller tie (distance i j x c.y) c.v p); falls l tie up left i j (if left then x - 1Z else x + 1Z) (with_column tie i j x c p) end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
(* No cell is nearer than the one that is found. *)
let rec (none_nearer @ total) (l : word list) (tie : t) (up : bool) (left : bool) (i : t) (j : {j : t | 0Z <= j && j < high l}) (x : {x : t | on_side left i x}) (p : best) (m : among) (n : {n : t | n < (from_all l tie up left i j x p).n}) :
    {u : unit | count_out l i j up left n m x = 0Z && sum_out l i j up left n m x = 0Z} =
  from_all_def l tie up left i j x p; count_out_def l i j up left n m x; sum_out_def l i j up left n m x;
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let c = seen_at l up x j in with_column_def tie i j x c p; side_goes_on left i x; onward_def left x; let r = with_column tie i j x c p in falls l tie up left i j y r;
    column_told l i j up left n m x; let q = quarter_of up left in let h = high l - 1Z in says_one_def l i j n m x c (count_in l i j q n m x h) (sum_in l i j q n m x h);
    (match c with None -> () | Some c -> is_that_def n m i j x c; cell_smaller tie (distance i j x c.y) c.v p);
    none_nearer l tie up left i j y r m n
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
let rec (counts_up @ total) (l : word list) (i : t) (j : {j : t | 0Z <= j && j < high l}) (up : bool) (left : bool) (n : t) (m : among) (x : t) (y : t) : {u : unit | 0Z <= count_in l i j (quarter_of up left) n m x y} =
  count_in_def l i j (quarter_of up left) n m x y; if y < 0Z then () else counts_up l i j up left n m x (y - 1Z)
[@@decreases if y < 0Z then 0Z else y + 1Z]
let rec (out_up @ total) (l : word list) (i : t) (j : {j : t | 0Z <= j && j < high l}) (up : bool) (left : bool) (n : t) (m : among) (x : t) : {u : unit | 0Z <= count_out l i j up left n m x} =
  count_out_def l i j up left n m x; if 0Z <= x && x < wide l then begin counts_up l i j up left n m x (high l - 1Z); out_up l i j up left n m (if left then x - 1Z else x + 1Z) end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
(* What column [x] adds for the distance that is found in the end. *)
let (column_adds @ total) (l : word list) (tie : t) (up : bool) (left : bool) (i : t) (j : {j : t | 0Z <= j && j < high l}) (x : {x : t | on_side left i x && 0Z <= x && x < wide l}) (p : best) (m : among) (n : {n : t | n <= (with_column tie i j x (seen_at l up x j) p).n}) :
    {u : unit | let y = if left then x - 1Z else x + 1Z in on_side left i y && (match seen_at l up x j with
      | None -> count_out l i j up left n m x = count_out l i j up left n m y && sum_out l i j up left n m x = sum_out l i j up left n m y
      | Some c -> n <= distance i j x c.y && count_out l i j up left n m x = count_out l i j up left n m y + (if is_that n m i j x c then 1Z else 0Z) && sum_out l i j up left n m x = sum_out l i j up left n m y + (if is_that n m i j x c then c.v else 0Z))} =
  count_out_def l i j up left n m x; sum_out_def l i j up left n m x; let c = seen_at l up x j in with_column_def tie i j x c p; side_goes_on left i x; onward_def left x;
  column_told l i j up left n m x; let q = quarter_of up left in let h = high l - 1Z in says_one_def l i j n m x c (count_in l i j q n m x h) (sum_in l i j q n m x h);
  match c with None -> () | Some c -> cell_smaller tie (distance i j x c.y) c.v p
(* A smaller distance than at first has a cell. *)
let rec (one_is_there @ total) (l : word list) (tie : t) (up : bool) (left : bool) (i : t) (j : {j : t | 0Z <= j && j < high l}) (x : {x : t | on_side left i x}) (p : {p : best | (from_all l tie up left i j x p).n < p.n}) :
    {u : unit | 1Z <= count_out l i j up left (from_all l tie up left i j x p).n All x} =
  from_all_def l tie up left i j x p; let n = (from_all l tie up left i j x p).n in
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let c = seen_at l up x j in with_column_def tie i j x c p; let r = with_column tie i j x c p in falls l tie up left i j y r; column_adds l tie up left i j x p All n; out_up l i j up left n All y;
    if n < r.n then (match c with None -> one_is_there l tie up left i j y r | Some _ -> one_is_there l tie up left i j y r)
    else (match c with None -> () | Some c -> with_cell_def tie (distance i j x c.y) c.v p; is_that_def n All i j x c; is_among_def All i j x c.y)
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]

(* {1 The value for mean} *)

let rec (mean_told @ total) (l : word list) (up : bool) (left : bool) (i : t) (j : {j : t | 0Z <= j && j < high l}) (x : {x : t | on_side left i x}) (p : best) :
    {u : unit | let r = from_all l 0Z up left i j x p in r.many = (if r.n = p.n then p.many else 0Z) + count_out l i j up left r.n All x && r.top = (if r.n = p.n then p.top else 0Z) + sum_out l i j up left r.n All x} =
  from_all_def l 0Z up left i j x p; let n = (from_all l 0Z up left i j x p).n in
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let c = seen_at l up x j in with_column_def 0Z i j x c p; let r = with_column 0Z i j x c p in falls l 0Z up left i j y r; column_adds l 0Z up left i j x p All n; mean_told l up left i j y r;
    match c with None -> () | Some c -> with_cell_def 0Z (distance i j x c.y) c.v p; is_that_def n All i j x c; is_among_def All i j x c.y
  end else begin count_out_def l i j up left n All x; sum_out_def l i j up left n All x end
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]

(* {1 The value for column}  The first column with the distance, from the gap on, gives it. *)

let[@def] rec first_with (l : word list) (up : bool) (left : bool) (i : t) (j : t) (n : t) (x : t) : t =
  if 0Z <= x && x < wide l then (match seen_at l up x j with Some c -> if distance i j x c.y = n then steps i x else first_with l up left i j n (if left then x - 1Z else x + 1Z) | None -> first_with l up left i j n (if left then x - 1Z else x + 1Z)) else 0Z - 1Z
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
(* Fewer columns than to [x] has none of the columns from [x] on. *)
let rec (columns_further @ total) (l : word list) (tie : t) (up : bool) (left : bool) (i : t) (j : {j : t | 0Z <= j && j < high l}) (x : {x : t | on_side left i x}) (p : best) (n : {n : t | n <= (from_all l tie up left i j x p).n}) (d : {d : t | d < steps i x}) :
    {u : unit | count_out l i j up left n (Columns_off d) x = 0Z && sum_out l i j up left n (Columns_off d) x = 0Z} =
  from_all_def l tie up left i j x p; let m = Columns_off d in count_out_def l i j up left n m x; sum_out_def l i j up left n m x;
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let c = seen_at l up x j in let r = with_column tie i j x c p in falls l tie up left i j y r; column_adds l tie up left i j x p m n; steps_def i x; steps_def i y; on_side_def left i x; columns_further l tie up left i j y r n d;
    match c with None -> () | Some c -> is_that_def n m i j x c; is_among_def m i j x c.y
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
let (steps_small @ total) (i : t) (j : t) (x : t) (y : t) : {u : unit | 0Z <= steps i x && 0Z <= steps j y && steps i x <= distance i j x y && steps j y <= distance i j x y && distance i j x y = steps i x * steps i x + steps j y * steps j y} =
  steps_def i x; steps_def j y; distance_def i j x y; let p = ghost_ (steps i x) in let q = ghost_ (steps j y) in let _ : {u : unit | p <= p * p && q <= q * q && (x - i) * (x - i) = p * p && (y - j) * (y - j) = q * q} = () in ()
let rec (column_told_ @ total) (l : word list) (up : bool) (left : bool) (i : t) (j : {j : t | 0Z <= j && j < high l}) (x : {x : t | on_side left i x}) (p : best) (e : t) :
    {u : unit | let r = from_all l 1Z up left i j x p in let d = first_with l up left i j r.n x in
      if r.n = p.n then r === p else r.many = 1Z && 0Z <= d && d <= r.n && count_out l i j up left r.n (Columns_off d) x = 1Z && sum_out l i j up left r.n (Columns_off d) x = r.top && (d <= e || count_out l i j up left r.n (Columns_off e) x = 0Z)} =
  from_all_def l 1Z up left i j x p; let s = from_all l 1Z up left i j x p in let n = s.n in first_with_def l up left i j n x; let d = first_with l up left i j n x in
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let c = seen_at l up x j in with_column_def 1Z i j x c p; let r = with_column 1Z i j x c p in falls l 1Z up left i j y r; falls l 1Z up left i j x p;
    column_adds l 1Z up left i j x p (Columns_off d) n; column_adds l 1Z up left i j x p (Columns_off e) n; column_told_ l up left i j y r e; steps_def i x; steps_def i y; on_side_def left i x;
    match c with
    | None -> ()
    | Some c ->
      with_cell_def 1Z (distance i j x c.y) c.v p; is_that_def n (Columns_off d) i j x c; is_that_def n (Columns_off e) i j x c; is_among_def (Columns_off d) i j x c.y; is_among_def (Columns_off e) i j x c.y; steps_small i j x c.y;
      if distance i j x c.y = n then begin columns_further l 1Z up left i j y r n (steps i x); if e < steps i x then columns_further l 1Z up left i j y r n e else () end else ()
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]

(* {1 The value for row}  The last column with the distance gives it, as its cell is the nearest to the row. *)

let[@def] rec last_with (l : word list) (up : bool) (left : bool) (i : t) (j : t) (n : t) (x : t) : t =
  if 0Z <= x && x < wide l then begin
    let d = last_with l up left i j n (if left then x - 1Z else x + 1Z) in
    if 0Z <= d then d else match seen_at l up x j with Some c -> if distance i j x c.y = n then steps j c.y else 0Z - 1Z | None -> 0Z - 1Z
  end else 0Z - 1Z
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
(* No column from [x] on has the distance [n]. *)
let rec (none_with @ total) (l : word list) (tie : t) (up : bool) (left : bool) (i : t) (j : {j : t | 0Z <= j && j < high l}) (x : {x : t | on_side left i x}) (p : best) (n : {n : t | n <= (from_all l tie up left i j x p).n && last_with l up left i j n x < 0Z}) (m : among) :
    {u : unit | count_out l i j up left n m x = 0Z && sum_out l i j up left n m x = 0Z} =
  from_all_def l tie up left i j x p; count_out_def l i j up left n m x; sum_out_def l i j up left n m x; last_with_def l up left i j n x;
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let c = seen_at l up x j in let r = with_column tie i j x c p in falls l tie up left i j y r; column_adds l tie up left i j x p m n; none_with l tie up left i j y r n m;
    match c with None -> () | Some c -> is_that_def n m i j x c; steps_small i j x c.y
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
(* The rows of the last column with the distance [n] are fewer than those of any that is nearer to the gap. *)
let (rows_fewer @ total) (n : t) (p : {p : t | 0Z <= p}) (q : {q : t | 0Z <= q && p * p + q * q = n}) (r : {r : t | p < r}) (s : {s : t | 0Z <= s && r * r + s * s = n}) : {u : unit | s < q} =
  let _ : {u : unit | p * p < r * r} = () in if q <= s then (let _ : {u : unit | q * q <= s * s} = () in ()) else ()
let rec (last_fewer @ total) (l : word list) (up : bool) (left : bool) (i : t) (j : {j : t | 0Z <= j && j < high l}) (x : {x : t | on_side left i x}) (n : t) (c : {c : t | 0Z <= c && c < steps i x}) (q : {q : t | 0Z <= q && c * c + q * q = n}) :
    {u : unit | last_with l up left i j n x < q} =
  last_with_def l up left i j n x;
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in steps_def i x; steps_def i y; on_side_def left i x; side_goes_on left i x; onward_def left x; last_fewer l up left i j y n c q;
    match seen_at l up x j with None -> () | Some s -> steps_small i j x s.y; if distance i j x s.y = n then rows_fewer n c q (steps i x) (steps j s.y) else ()
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
let rec (row_told_ @ total) (l : word list) (up : bool) (left : bool) (i : t) (j : {j : t | 0Z <= j && j < high l}) (x : {x : t | on_side left i x}) (p : best) (e : t) :
    {u : unit | let r = from_all l 2Z up left i j x p in let d = last_with l up left i j r.n x in
      if d < 0Z then r === p else r.many = 1Z && d <= r.n && count_out l i j up left r.n (Rows_off d) x = 1Z && sum_out l i j up left r.n (Rows_off d) x = r.top && (d <= e || count_out l i j up left r.n (Rows_off e) x = 0Z)} =
  from_all_def l 2Z up left i j x p; let s = from_all l 2Z up left i j x p in let n = s.n in last_with_def l up left i j n x; let d = last_with l up left i j n x in
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let c = seen_at l up x j in with_column_def 2Z i j x c p; let r = with_column 2Z i j x c p in falls l 2Z up left i j y r; let f = last_with l up left i j n y in
    column_adds l 2Z up left i j x p (Rows_off d) n; column_adds l 2Z up left i j x p (Rows_off e) n; row_told_ l up left i j y r e; steps_def i x; steps_def i y; on_side_def left i x;
    (if f < 0Z then begin none_with l 2Z up left i j y r n (Rows_off d); none_with l 2Z up left i j y r n (Rows_off e) end else ());
    match c with
    | None -> ()
    | Some c ->
      with_cell_def 2Z (distance i j x c.y) c.v p; is_that_def n (Rows_off d) i j x c; is_that_def n (Rows_off e) i j x c; is_among_def (Rows_off d) i j x c.y; is_among_def (Rows_off e) i j x c.y; steps_small i j x c.y;
      if distance i j x c.y = n then last_fewer l up left i j y n (steps i x) (steps j c.y) else ()
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
