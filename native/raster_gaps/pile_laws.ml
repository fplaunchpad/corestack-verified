(* The lists and piles of gaps_spec.ml, said by the places of the line, and that a pile finds the same as all columns do. *)
open Bigint
open Word_spec
open Gaps_spec
open Plain
open Place_laws
open Rule_plain

(* {1 The last valid cell above, and the first below} *)

(* In column [x], of the rows up to [y], and of those behind it. *)
let[@def] rec above (l : word list) (x : t) (y : t) : cell option = if y < 0Z then None else if is_valid l x y then Some { y; v = value_at l x y } else above l x (y - 1Z)
[@@decreases if y < 0Z then 0Z else y + 1Z]
let[@def] rec below (l : word list) (x : t) (y : t) : cell option =
  if high l <= y + 1Z then None else if is_valid l x (y + 1Z) then Some { y = y + 1Z; v = value_at l x (y + 1Z) } else below l x (y + 1Z)
[@@decreases if high l <= y + 1Z then 0Z else high l - y]
let[@def] seen_at (l : word list) (up : bool) (x : t) (y : t) : cell option = if up then above l x y else below l x y
let[@def] rec seen_from (l : word list) (up : bool) (y : t) (x : t) : cell option list = if wide l <= x then [] else seen_at l up x y :: seen_from l up y (x + 1Z)
[@@decreases if wide l <= x then 0Z else wide l - x]
let[@def] cell_at (l : word list) (x : t) (y : t) : t option = if is_valid l x y then Some (value_at l x y) else None
let[@def] rec cells_from (l : word list) (y : t) (x : t) : t option list = if wide l <= x then [] else cell_at l x y :: cells_from l y (x + 1Z)
[@@decreases if wide l <= x then 0Z else wide l - x]

(* The line has all its words. *)
let[@def] is_full (l : word list) : bool = 0Z <= wide l && 0Z <= high l && amount l = 7Z + wide l * high l
let (place_in @ total) (l : {l : word list | is_full l}) (x : {x : t | 0Z <= x && x <= wide l}) (y : {y : t | 0Z <= y && y < high l}) :
    {u : unit | 7Z <= place l x y && place l x y <= amount l && (x = wide l || place l x y < amount l) && place l (x + 1Z) y = place l x y + 1Z && place l (wide l) y = place l 0Z (y + 1Z)} =
  is_full_def l; place_def l x y; place_def l (x + 1Z) y; place_def l (wide l) y; place_def l 0Z (y + 1Z);
  let w = ghost_ (wide l) in let h = ghost_ (high l) in let _ : {u : unit | 0Z <= y * w && 0Z <= (h - 1Z - y) * w && w * h = y * w + w + (h - 1Z - y) * w} = () in ()
let rec (row_is @ total) (l : {l : word list | is_full l}) (y : {y : t | 0Z <= y && y < high l}) (x : {x : t | 0Z <= x && x <= wide l}) :
    {u : unit | let g = take_row (number_at l 0Z) (wide l - x) (rest_at l (place l x y)) in g.row === cells_from l y x && g.behind === rest_at l (place l 0Z (y + 1Z))} =
  place_in l x y; let r = rest_at l (place l x y) in take_row_def (number_at l 0Z) (wide l - x) r; cells_from_def l y x; step l (place l x y);
  if x = wide l then () else begin
    row_is l y (x + 1Z); cell_at_def l x y; is_valid_def l x y; value_at_def l x y; word_is l (place l x y); valid_in_def (number_at l 0Z) (word_at l (place l x y))
  end
[@@decreases wide l - x]
let rec (blanks_are @ total) (l : word list) (x : {x : t | 0Z <= x && x <= wide l}) : {u : unit | blanks (wide l - x) === seen_from l true (-1Z) x && blanks (wide l - x) === seen_from l false (high l - 1Z) x} =
  blanks_def (wide l - x); seen_from_def l true (-1Z) x; seen_from_def l false (high l - 1Z) x;
  if x = wide l then () else begin seen_at_def l true x (-1Z); seen_at_def l false x (high l - 1Z); above_def l x (-1Z); below_def l x (high l - 1Z); blanks_are l (x + 1Z) end
[@@decreases wide l - x]
(* The row [y] passed on the way down, and on the way up. *)
let rec (renewed @ total) (l : word list) (y : {y : t | 0Z <= y && y < high l}) (x : t) :
    {u : unit | renew y (cells_from l y x) (seen_from l true (y - 1Z) x) === seen_from l true y x && renew y (cells_from l y x) (seen_from l false y x) === seen_from l false (y - 1Z) x} =
  let c = cells_from l y x in cells_from_def l y x; seen_from_def l true (y - 1Z) x; seen_from_def l true y x; seen_from_def l false (y - 1Z) x; seen_from_def l false y x;
  renew_def y c (seen_from l true (y - 1Z) x); renew_def y c (seen_from l false y x);
  if wide l <= x then () else begin
    seen_at_def l true x (y - 1Z); seen_at_def l true x y; seen_at_def l false x (y - 1Z); seen_at_def l false x y; above_def l x y; below_def l x (y - 1Z); cell_at_def l x y; renewed l y (x + 1Z)
  end
[@@decreases if wide l <= x then 0Z else wide l - x]

(* {1 The columns from the gap on}  To the left when [left], and to the right otherwise. *)

(* The pile of the columns from [x] on, for row [j]. *)
let[@def] rec pile_from (l : word list) (up : bool) (left : bool) (j : t) (x : t) : piled list =
  if 0Z <= x && x < wide l then push x j (seen_at l up x j) (pile_from l up left j (if left then x - 1Z else x + 1Z)) else []
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
(* What all these columns give, one after the other. *)
let[@def] with_column (tie : t) (i : t) (j : t) (x : t) (c : cell option) (p : best) : best = match c with None -> p | Some c -> with_cell tie (distance i j x c.y) c.v p
let[@def] rec from_all (l : word list) (tie : t) (up : bool) (left : bool) (i : t) (j : t) (x : t) (p : best) : best =
  if 0Z <= x && x < wide l then from_all l tie up left i j (if left then x - 1Z else x + 1Z) (with_column tie i j x (seen_at l up x j) p) else p
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]

(* Each cell of the pile is further out than column [x], and than the one on top of it. *)
let[@def] is_beyond (left : bool) (x : t) (z : t) : bool = if left then z < x else x < z
let[@def] rec beyond (left : bool) (x : t) (pile : piled list) : bool = match pile with [] -> true | e :: r -> is_beyond left x e.x && beyond left e.x r
let rec (widened @ total) (left : bool) (x : t) (z : t) (pile : {p : piled list | beyond left z p && (x = z || is_beyond left x z)}) : {u : unit | beyond left x pile} =
  beyond_def left z pile; beyond_def left x pile; is_beyond_def left x z; match pile with [] -> () | e :: _ -> is_beyond_def left x e.x; is_beyond_def left z e.x
let rec (dropped_beyond @ total) (left : bool) (x : t) (deep : t) (pile : {p : piled list | beyond left x p}) : {u : unit | beyond left x (drop deep pile)} =
  drop_def deep pile; beyond_def left x pile; match pile with [] -> () | e :: r -> if deep <= e.deep then begin widened left x e.x r; dropped_beyond left x deep r end else ()
let (squares_apart @ total) (left : bool) (i : t) (x : {x : t | x = i || is_beyond left i x}) (z : {z : t | is_beyond left x z}) : {u : unit | (x - i) * (x - i) < (z - i) * (z - i)} =
  is_beyond_def left i x; is_beyond_def left x z;
  if left then begin let p = ghost_ (i - x) in let q = ghost_ (x - z) in let _ : {u : unit | 0Z <= p * q && 1Z <= q * q && (z - i) * (z - i) = p * p + 2Z * (p * q) + q * q && (x - i) * (x - i) = p * p} = () in () end
  else begin let p = ghost_ (x - i) in let q = ghost_ (z - x) in let _ : {u : unit | 0Z <= p * q && 1Z <= q * q && (z - i) * (z - i) = p * p + 2Z * (p * q) + q * q && (x - i) * (x - i) = p * p} = () in () end
(* When column [x] is already too far away, nothing further out counts. *)
let (search_ends @ total) (tie : t) (left : bool) (i : t) (x : {x : t | x = i || is_beyond left i x}) (pile : {p : piled list | beyond left x p}) (p : {p : best | p.n < (x - i) * (x - i)}) : {u : unit | search tie i pile p === p} =
  search_def tie i pile p; beyond_def left x pile; match pile with [] -> () | e :: _ -> squares_apart left i x e.x
(* What is taken off the pile when a cell in column [x] is laid on it would not have counted behind that cell. *)
let rec (search_dropped @ total) (tie : t) (left : bool) (i : t) (x : {x : t | x = i || is_beyond left i x}) (deep : t) (pile : {p : piled list | beyond left x p}) (p : {p : best | p.n <= (x - i) * (x - i) + deep}) :
    {u : unit | search tie i (drop deep pile) p === search tie i pile p} =
  drop_def deep pile; beyond_def left x pile;
  match pile with
  | [] -> ()
  | e :: r ->
    if deep <= e.deep then begin
      search_def tie i pile p; squares_apart left i x e.x; is_beyond_def left i x; is_beyond_def left x e.x; is_beyond_def left i e.x; let s = (e.x - i) * (e.x - i) in with_cell_def tie (s + e.deep) e.w p;
      widened left x e.x r;
      if p.n < s then begin dropped_beyond left e.x deep r; search_ends tie left i e.x (drop deep r) p end else search_dropped tie left i x deep r p
    end else ()
let rec (pile_beyond @ total) (l : word list) (up : bool) (left : bool) (j : t) (x : t) (z : {z : t | is_beyond left z x}) : {u : unit | beyond left z (pile_from l up left j x)} =
  let p = pile_from l up left j x in pile_from_def l up left j x; beyond_def left z p; is_beyond_def left z x;
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let q = pile_from l up left j y in is_beyond_def left x y; is_beyond_def left z y; pile_beyond l up left j y x; let c = seen_at l up x j in push_def x j c q;
    match c with None -> widened left z x q | Some c -> dropped_beyond left x ((c.y - j) * (c.y - j)) q
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
let (cell_smaller @ total) (tie : t) (d : t) (v : t) (p : best) : {u : unit | (with_cell tie d v p).n <= d && (with_cell tie d v p).n <= p.n && (d <= p.n || with_cell tie d v p === p)} = with_cell_def tie d v p
let rec (all_end @ total) (l : word list) (tie : t) (up : bool) (left : bool) (i : t) (j : t) (x : {x : t | x = i || is_beyond left i x}) (p : {p : best | p.n < (x - i) * (x - i)}) : {u : unit | from_all l tie up left i j x p === p} =
  from_all_def l tie up left i j x p;
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let c = seen_at l up x j in with_column_def tie i j x c p; is_beyond_def left i x; is_beyond_def left i y; is_beyond_def left x y; squares_apart left i x y;
    (match c with None -> () | Some c -> distance_def i j x c.y; let _ : {u : unit | 0Z <= (c.y - j) * (c.y - j)} = () in with_cell_def tie (distance i j x c.y) c.v p);
    all_end l tie up left i j y p
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
(* The pile finds what all columns give. *)
let rec (pile_is @ total) (l : word list) (tie : t) (up : bool) (left : bool) (i : t) (j : t) (x : {x : t | x = i || is_beyond left i x}) (p : best) :
    {u : unit | search tie i (pile_from l up left j x) p === from_all l tie up left i j x p} =
  let pile = pile_from l up left j x in pile_from_def l up left j x; from_all_def l tie up left i j x p; search_def tie i pile p;
  if 0Z <= x && x < wide l then begin
    let y = if left then x - 1Z else x + 1Z in let q = pile_from l up left j y in is_beyond_def left x y; is_beyond_def left i x; is_beyond_def left i y; pile_beyond l up left j y x;
    let c = seen_at l up x j in push_def x j c q; with_column_def tie i j x c p; let s = (x - i) * (x - i) in
    match c with
    | None -> pile_is l tie up left i j y p
    | Some c ->
      let deep = (c.y - j) * (c.y - j) in distance_def i j x c.y; let r = with_cell tie (s + deep) c.v p in cell_smaller tie (s + deep) c.v p;
      if p.n < s then all_end l tie up left i j x p
      else begin search_dropped tie left i x deep q r; pile_is l tie up left i j y r end
  end else ()
[@@decreases if 0Z <= x && x < wide l then (if left then x + 1Z else wide l - x) else 0Z]
