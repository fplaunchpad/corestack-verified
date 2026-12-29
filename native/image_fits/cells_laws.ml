(* Two columns: the answer of cells_spec.ml is right by plain_cells.ml, and no other is. *)
open Bigint
open Frac_spec
open Line_spec
open Asked_spec
open Cells_spec
open Order_laws
open Plain
open Plain_middle
open Plain_line
open Plain_series
open Plain_cells
open Near_laws

let rec (columns_are @ total) (l : cell list) : {u : unit | pairs_in l === both l && errors l === apart_by l && all_x l === actuals l && all_y l === predictions l && Least_laws.proper (both l)} =
  pairs_in_def l; both_def l; errors_def l; apart_by_def l; all_x_def l; actuals_def l; all_y_def l; predictions_def l; Least_laws.proper_def (both l);
  match l with [] -> () | c :: r -> columns_are r; whole_def c.actual; whole_def c.predicted; let e = c.actual - c.predicted in whole_def (if e < 0Z then 0Z - e else e)

(* {1 The slopes}  The definition takes each two cells once, and the second statement goes from each cell to all with a larger x. Both lists have the same fractions, in
   another order. [kind] says what is counted: 0 all, 1 those before [y] and 2 those behind it. *)

let[@def] counts (y : frac) (kind : t) (v : frac) : t = if kind = 0Z then 1Z else if kind = 1Z then (if before v y then 1Z else 0Z) else if before y v then 1Z else 0Z
let[@def] rec total (y : frac) (kind : t) (l : frac list) : t = match l with [] -> 0Z | v :: r -> counts y kind v + total y kind r
let rec (totals_are @ total) (y : frac) (l : frac list) : {u : unit | total y 0Z l = many l && total y 1Z l = before_many y l && total y 2Z l = behind_many y l} =
  total_def y 0Z l; total_def y 1Z l; total_def y 2Z l; many_def l; before_many_def y l; behind_many_def y l; match l with [] -> () | v :: r -> totals_are y r; counts_def y 0Z v; counts_def y 1Z v; counts_def y 2Z v
let[@def] rising_slope (c : cell) (d : cell) : frac = { top = d.predicted - c.predicted; low = d.actual - c.actual }
let[@def] rec out_of (y : frac) (kind : t) (c : cell) (all : cell list) : t = match all with [] -> 0Z | d :: r -> (if c.actual < d.actual then counts y kind (rising_slope c d) else 0Z) + out_of y kind c r
let[@def] rec into (y : frac) (kind : t) (cs : cell list) (d : cell) : t = match cs with [] -> 0Z | c :: r -> (if c.actual < d.actual then counts y kind (rising_slope c d) else 0Z) + into y kind r d
let rec (from_one_is @ total) (y : frac) (kind : t) (c : cell) (all : cell list) (l : frac list) : {u : unit | total y kind (from_one c all l) = out_of y kind c all + total y kind l} =
  from_one_def c all l; out_of_def y kind c all; total_def y kind (from_one c all l); match all with [] -> () | d :: r -> from_one_is y kind c r l; rising_slope_def c d
let rec (from_each_more @ total) (y : frac) (kind : t) (cs : cell list) (d : cell) (all : cell list) : {u : unit | total y kind (from_each cs (d :: all)) = into y kind cs d + total y kind (from_each cs all)} =
  from_each_def cs (d :: all); from_each_def cs all; into_def y kind cs d;
  match cs with [] -> () | c :: r -> from_each_more y kind r d all; from_one_is y kind c (d :: all) (from_each r (d :: all)); from_one_is y kind c all (from_each r all); out_of_def y kind c (d :: all)
let rec (slopes_with_is @ total) (y : frac) (kind : t) (c : cell) (r : cell list) (l : frac list) : {u : unit | total y kind (slopes_with c r l) = out_of y kind c r + into y kind r c + total y kind l} =
  slopes_with_def c r l; out_of_def y kind c r; into_def y kind r c;
  match r with
  | [] -> ()
  | d :: s -> slope_of_def c d; rising_slope_def c d; rising_slope_def d c; (match slope_of c d with Some v -> total_def y kind (v :: l); slopes_with_is y kind c s (v :: l) | None -> slopes_with_is y kind c s l)
let rec (slopes_in_is @ total) (y : frac) (kind : t) (l : cell list) (a : frac list) : {u : unit | total y kind (slopes_in l a) = total y kind (from_each l l) + total y kind a} =
  slopes_in_def l a; from_each_def l l; total_def y kind [];
  match l with
  | [] -> ()
  | c :: r -> slopes_with_is y kind c r a; slopes_in_is y kind r (slopes_with c r a); from_one_is y kind c l (from_each r l); from_each_more y kind r c r; out_of_def y kind c l
let rec (from_one_up @ total) (c : cell) (all : cell list) (l : {l : frac list | all_up l}) : {u : unit | all_up (from_one c all l)} =
  from_one_def c all l; all_up_def (from_one c all l); match all with [] -> () | d :: r -> from_one_up c r l; let v = { top = d.predicted - c.predicted; low = d.actual - c.actual } in is_up_def v
let rec (from_each_up @ total) (cs : cell list) (all : cell list) : {u : unit | all_up (from_each cs all)} = from_each_def cs all; all_up_def []; match cs with [] -> () | c :: r -> from_each_up r all; from_one_up c all (from_each r all)
(* With no slope all x are equal. *)
let rec (never_out @ total) (y : frac) (c : cell) (all : cell list) : {u : unit | 0Z <= out_of y 0Z c all && 0Z <= into y 0Z all c && (0Z < out_of y 0Z c all + into y 0Z all c || Best_line_laws.all_x_are (whole c.actual) (both all))} =
  out_of_def y 0Z c all; into_def y 0Z all c; both_def all; Best_line_laws.all_x_are_def (whole c.actual) (both all);
  match all with [] -> () | d :: r -> never_out y c r; counts_def y 0Z (rising_slope c d); counts_def y 0Z (rising_slope d c); whole_def c.actual; Best_line_laws.same_def { top = d.actual; low = 1Z } (whole c.actual)
let (some_slope @ total) (l : {l : cell list | e_of (sums_of (both l)) <> 0Z}) : {u : unit | match from_each l l with [] -> false | _ :: _ -> true} =
  let y = whole 0Z in columns_are l; totals_are y (from_each l l); many_up (from_each l l); both_def l;
  match l with
  | [] -> sums_of_def []; no_sums_def (); e_of_def (no_sums ())
  | c :: r -> let v = whole c.actual in whole_def c.actual; never_out y c r; from_each_def l l; from_one_is y 0Z c l (from_each r l); from_each_more y 0Z r c r; out_of_def y 0Z c l; totals_are y (from_each r r); many_up (from_each r r);
    Best_line_laws.all_x_are_def v (both l); Best_line_laws.same_def { top = c.actual; low = 1Z } v; if Best_line_laws.all_x_are v (both l) then Best_line_laws.equal_no_line (both l) v else ()
let (middle_slope_is @ total) (l : {l : cell list | e_of (sums_of (both l)) <> 0Z}) : {u : unit | middle (slopes_in l []) === centre (from_each l l) && 0Z < (centre (from_each l l)).low} =
  let a = from_each l l in let b = slopes_in l [] in some_slope l; from_each_up l l; all_up_def []; Up_laws.slopes_up l []; many_up a; many_up b; let y = whole 0Z in totals_are y a; totals_are y b; slopes_in_is y 0Z l []; total_def y 0Z [];
  Middle_laws.middle_same a b (fun y -> totals_are y a; totals_are y b; slopes_in_is y 1Z l []; slopes_in_is y 2Z l []; total_def y 1Z []; total_def y 2Z []); Middle_laws.centre_is a; Up_laws.middle_up a; is_up_def (middle a)

(* {1 The answer is right} *)

let[@def] is_sound (q : cells) : bool = 1Z <= many_cells q.pairs && 0Z < q.whole_cell && 0Z < q.ratio.b && 0Z < q.area.b
let (medians_are @ total) (l : {l : cell list | 1Z <= many_cells l}) : {u : unit | middle (errors l) === centre (apart_by l) && 0Z < (centre (apart_by l)).low && middle (all_x l) === centre (actuals l) && 0Z < (centre (actuals l)).low
    && middle (all_y l) === centre (predictions l) && 0Z < (centre (predictions l)).low} =
  columns_are l; Up_laws.cells_up l; many_up (errors l); many_up (all_x l); many_up (all_y l); let one (m : {m : frac list | all_up m && (match m with [] -> false | _ :: _ -> true)}) : {u : unit | centre m === middle m && 0Z < (middle m).low} =
    (Middle_laws.centre_is m; Up_laws.middle_up m; is_up_def (middle m)) in one (errors l); one (all_x l); one (all_y l)
let (figure_told @ total) (why : t) (v : frac) (x : {x : frac | why <> 0Z || (0Z < v.low && 0Z < x.low && v.top * x.low = x.top * v.low)}) (s : {s : scale | 0Z < s.b}) (l : t option list) :
    {u : unit | match given why v s l with a :: w :: r -> says_figure why a w x s && r === l | _ -> false} =
  given_def why v s l; match given why v s l with a :: w :: _ -> says_figure_def why a w x s; is_that w why; gone_is a; if why = 0Z then near_told v x s else () | _ -> ()
let (percent_told @ total) (v : {v : frac | 0Z < v.low}) (cell : {c : t | 0Z < c}) (l : t option list) :
    {u : unit | match given 0Z v { a = 10_000Z; b = cell } l with a :: w :: r -> says_figure 0Z a w { top = v.top * 10_000Z; low = v.low * cell } { a = 1Z; b = 1Z } && r === l | _ -> false} =
  let s = { a = 10_000Z; b = cell } in given_def 0Z v s l; rounded_def v s; Quotient_laws.product_up v.low cell; Place_laws.nearest_is (v.top * 10_000Z) (v.low * cell);
  match given 0Z v s l with a :: w :: _ -> let x = { top = v.top * 10_000Z; low = v.low * cell } in says_figure_def 0Z a w x { a = 1Z; b = 1Z }; is_that w 0Z; is_near_def a x { a = 1Z; b = 1Z } | _ -> ()
let[@def] offset_at (m : frac) (x : frac) (y : frac) : frac = { top = y.top * (m.low * x.low) - m.top * x.top * y.low; low = y.low * (m.low * x.low) }
let (offset_is @ total) (m : {m : frac | 0Z < m.low}) (x : {x : frac | 0Z < x.low}) (y : {y : frac | 0Z < y.low}) : {u : unit | middle_offset m x y === offset_at m x y && 0Z < (offset_at m x y).low} =
  offset_at_def m x y; middle_offset_def m x y; product_of_def m x; let p = product_of m x in sum_of_def y { top = 0Z - p.top; low = p.low }; Quotient_laws.product_up m.low x.low; Quotient_laws.product_up y.low (m.low * x.low)
let (cells_told @ total) (q : {q : cells | is_sound q}) : {u : unit | says_cells q (Some 0Z :: cells_figures q)} =
  let l = q.pairs in is_sound_def q; cells_figures_def q; says_cells_def q (Some 0Z :: cells_figures q); columns_are l; medians_are l; let s = sums_of (both l) in let f = fit_of (both l) in Series_laws.fit_told (both l) q.at_least; Series_laws.is_fit_def s f;
  Series_spec.because_def q.at_least s; no_line_def f q.at_least; let why = Series_spec.because q.at_least s in let why_square = if why = 0Z && f_of s = 0Z then 3Z else why in
  (if f_of s = 0Z then () else Quotient_laws.product_up s.n (f_of s));
  let error = middle (errors l) in let x = middle (all_x l) in let y = middle (all_y l) in let v = middle (slopes_in l []) in let w = middle_offset v x y in let none = { top = 0Z; low = 1Z } in
  (if why = 0Z then begin middle_slope_is l; offset_is v x y; offset_at_def v x y; Series_laws.slope_told s f; Series_laws.offset_told s f end else ()); (if why_square = 0Z then Series_laws.square_told s f else ());
  let l7 = given 0Z error { a = 10_000Z; b = q.whole_cell } [] in percent_told error q.whole_cell []; let l6 = given 0Z error q.area l7 in figure_told 0Z error error q.area l7;
  let m = centre (from_each l l) in let l5 = given why w q.area l6 in figure_told why w (offset_at m x y) q.area l6; offset_at_def m x y; let l4 = given why v q.ratio l5 in figure_told why v m q.ratio l5;
  let l3 = given why_square (square s) q.ratio l4 in figure_told why_square (square s) (closeness f) q.ratio l4; let l2 = given why (offset s) q.area l3 in figure_told why (offset s) (height f none) q.area l3;
  figure_told why (slope s) (steepness f) q.ratio l2

(* {1 No other answer} *)

let (figure_one @ total) (why : t) (x : {x : frac | why <> 0Z || 0Z < x.low}) (s : {s : scale | 0Z < s.b}) (v : t option) (w : {w : t option | says_figure why v w x s}) (v' : t option) (w' : {w : t option | says_figure why v' w x s}) : {u : unit | v === v' && w === w'} =
  says_figure_def why v w x s; says_figure_def why v' w' x s; is_that w why; is_that w' why; gone_is v; gone_is v'; if why = 0Z then near_one x s v v' else ()
let (cells_one @ total) (q : {q : cells | is_sound q}) (a : {a : t option list | gives a 0Z 0Z && says_cells q a}) (b : {b : t option list | gives b 0Z 0Z && says_cells q b}) : {u : unit | a === b} =
  let l = q.pairs in is_sound_def q; says_cells_def q a; says_cells_def q b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z; columns_are l; medians_are l;
  let s = sums_of (both l) in let f = fit_of (both l) in Series_laws.fit_told (both l) q.at_least; Series_laws.is_fit_def s f; no_line_def f q.at_least; let why = no_line f q.at_least in let why_square = if why = 0Z && f.high = 0Z then 3Z else why in
  let error = centre (apart_by l) in let x = centre (actuals l) in let y = centre (predictions l) in let m = centre (from_each l l) in let none = { top = 0Z; low = 1Z } in let w = offset_at m x y in offset_at_def m x y;
  (if why = 0Z then begin middle_slope_is l; offset_is m x y; Series_laws.slope_told s f; Series_laws.offset_told s f end else ()); (if why_square = 0Z then Series_laws.square_told s f else ());
  Quotient_laws.product_up error.low q.whole_cell;
  match a, b with
  | [ _; a1; w1; a2; w2; a3; w3; a4; w4; a5; w5; a6; w6; a7; w7 ], [ _; b1; v1; b2; v2; b3; v3; b4; v4; b5; v5; b6; v6; b7; v7 ] ->
    figure_one why (steepness f) q.ratio a1 w1 b1 v1; figure_one why (height f none) q.area a2 w2 b2 v2; figure_one why_square (closeness f) q.ratio a3 w3 b3 v3; figure_one why m q.ratio a4 w4 b4 v4; figure_one why w q.area a5 w5 b5 v5;
    figure_one 0Z error q.area a6 w6 b6 v6; figure_one 0Z { top = error.top * 10_000Z; low = error.low * q.whole_cell } { a = 1Z; b = 1Z } a7 w7 b7 v7
  | _ -> ()
