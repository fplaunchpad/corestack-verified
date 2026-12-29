(* Section 5 of rule_6.md: two columns that should agree. Definition. index.ml runs it with a faster way to put lists in order. *)
open Bigint
open Word_spec
open Frac_spec
open Line_spec
open Asked_spec

let[@def] rec pairs_in (l : cell list) : pair list = match l with [] -> [] | c :: r -> { x = whole c.actual; y = whole c.predicted } :: pairs_in r
let[@def] rec errors (l : cell list) : frac list = match l with [] -> [] | c :: r -> let e = c.actual - c.predicted in whole (if e < 0Z then 0Z - e else e) :: errors r
let[@def] rec all_x (l : cell list) : frac list = match l with [] -> [] | c :: r -> whole c.actual :: all_x r
let[@def] rec all_y (l : cell list) : frac list = match l with [] -> [] | c :: r -> whole c.predicted :: all_y r

(* {1 The slopes of all two pairs with different x}  In front of [l]. *)

let[@def] slope_of (c : cell) (d : cell) : frac option =
  if c.actual < d.actual then Some { top = d.predicted - c.predicted; low = d.actual - c.actual } else if d.actual < c.actual then Some { top = c.predicted - d.predicted; low = c.actual - d.actual } else None
let[@def] rec slopes_with (c : cell) (r : cell list) (l : frac list) : frac list = match r with [] -> l | d :: r -> slopes_with c r (match slope_of c d with Some v -> v :: l | None -> l)
let[@def] rec slopes_in (r : cell list) (l : frac list) : frac list = match r with [] -> l | c :: r -> slopes_in r (slopes_with c r l)

(* {1 The answer}  Each figure with its reason. *)

(* The middle of all y, minus the slope [v] times the middle of all x. *)
let[@def] middle_offset (v : frac) (x : frac) (y : frac) : frac = let p = product_of v x in sum_of y { top = 0Z - p.top; low = p.low }
let[@def] given (why : t) (v : frac) (s : scale) (l : t option list) : t option list = if why <> 0Z then None :: Some why :: l else Some (rounded v s) :: Some 0Z :: l
let[@def] cells_figures (q : cells) : t option list =
  let s = sums_of (pairs_in q.pairs) in let error = middle (errors q.pairs) in
  let why = if s.n < q.at_least then 1Z else if e_of s = 0Z then 2Z else 0Z in let why_square = if why = 0Z && f_of s = 0Z then 3Z else why in
  let v = middle (slopes_in q.pairs []) in let w = middle_offset v (middle (all_x q.pairs)) (middle (all_y q.pairs)) in
  given why (slope s) q.ratio (given why (offset s) q.area (given why_square (square s) q.ratio (given why v q.ratio (given why w q.area
    (given 0Z error q.area (given 0Z error { a = 10_000Z; b = q.whole_cell } []))))))
