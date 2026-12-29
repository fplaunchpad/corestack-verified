(* How each cell is made: two heights in order, and between them two sides in order at the middle height. So no area is below 0, and a cell with an area
   has a point strictly within. *)
open Bigint
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Slab_laws
open Row_laws
open Cell_laws

let[@def] good_cell (c : cell) : bool =
  let a = c.bottom in let b = c.top in let q = At_mid (mid_above a b, mid_below a b) in 0Z < a.below && 0Z < b.below && before a b && passes q c.to_west && passes q c.to_east && before c.to_east c.to_west
let[@def] rec all_good (l : cell list) : bool = match l with [] -> true | c :: rest -> good_cell c && all_good rest

let rec (row_good @ total) (a : item) (b : {b : item | 0Z < a.below && 0Z < b.below && before a b}) (held : passed) (e : item) (l : {l : item list | rising (e :: l) && all_pass (At_mid (mid_above a b, mid_below a b)) (e :: l)}) (more : {l : cell list | all_good l}) :
    {u : unit | all_good (row a b held e l more)} =
  let q = At_mid (mid_above a b, mid_below a b) in row_def a b held e l more; all_pass_def q (e :: l); rising_def (e :: l);
  match l with [] -> () | f :: rest -> all_pass_def q l; let c = { bottom = a; top = b; to_west = f; to_east = e; held } in good_cell_def c; all_good_def (row a b held e l more); row_good a b (pass held f.of_) f rest more
let rec (picked_mid @ total) (l : {l : side list | right_sides l}) (m : t) (d : t) : {u : unit | all_pass (At_mid (m, d)) (at_height m d l)} =
  let k = at_height m d l in let q = At_mid (m, d) in at_height_def m d l; right_sides_def l; all_pass_def q k;
  match l with [] -> () | e :: later -> picked_mid later m d; passes_def q { above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e }
let (slab_good @ total) (l : {l : side list | right_sides l}) (a : item) (b : {b : item | 0Z < a.below && 0Z < b.below && before a b}) (more : {l : cell list | all_good l}) : {u : unit | all_good (slab l a b more)} =
  let m = mid_above a b in let d = mid_below a b in let k = at_height m d l in slab_def l a b more; picked_mid l m d; sorted_keeps (At_mid (m, d)) Weighted { x_ = 0Z; y_ = 0Z; n_ = 1Z } k; sorted_rises k;
  match sorted k with [] -> () | e :: rest -> row_good a b (pass (start ()) e.of_) e rest more
let rec (slabs_good @ total) (l : {l : side list | right_sides l}) (a : {a : item | 0Z < a.below}) (heights : {h : item list | rising (a :: h) && all_pass Positive h}) (more : {l : cell list | all_good l}) : {u : unit | all_good (slabs l a heights more)} =
  slabs_def l a heights more; rising_def (a :: heights); all_pass_def Positive heights;
  match heights with [] -> () | b :: later -> passes_def Positive b; slabs_good l b later more; slab_good l a b (slabs l b later more)
let (strip_good @ total) (l : {l : side list | right_sides l}) (bottom : t) (top : {t_ : t | bottom < t_}) (more : {l : cell list | all_good l}) : {u : unit | all_good (strip l bottom top more)} =
  let here = passing bottom top l in let s = { bottom_ = bottom; top_ = top } in let h = height top 1Z in let a = height bottom 1Z in let k = crossings bottom top here [ h ] in let raw = side_ends bottom top here k in
  let w = { x_ = 0Z; y_ = 0Z; n_ = 1Z } in let f = first_test s in let g = last_test s in
  strip_def l bottom top more; few_right l bottom top; height_def top 1Z; height_def bottom 1Z; before_def h h; before_def a h;
  all_pass_def Positive [ h ]; all_pass_def f [ h ]; all_pass_def g [ h ]; all_pass_def Positive []; all_pass_def f []; all_pass_def g []; passes_def Positive h; passes_def f h; passes_def g h;
  crossings_right s here [ h ]; ends_right s here k; sorted_keeps Positive Weighted w raw; sorted_keeps f Weighted w raw; sorted_rises raw;
  let heights = sorted raw in rising_def (a :: heights); all_pass_def f heights; (match heights with [] -> () | b :: _ -> passes_def f b); slabs_good here a heights more
let rec (strips_good @ total) (l : {l : side list | right_sides l}) (u : t) (bottom : t) (top : t) : {u_ : unit | all_good (strips l u bottom top)} =
  strips_def l u bottom top; all_good_def []; if 0Z < u && bottom < top then begin strips_good l u (bottom + u) top; strip_good l bottom (bottom + u) (strips l u (bottom + u) top) end else ()
[@@decreases if bottom < top then top - bottom else 0Z]

(* {1 Area and points} *)

let (area_up @ total) (c : {c : cell | good_cell c}) : {u : unit | let f = cell_area c in 0Z <= f.n && 0Z < f.d} =
  let a = c.bottom in let b = c.top in let q = At_mid (mid_above a b, mid_below a b) in let w = c.to_west in let e = c.to_east in
  good_cell_def c; passes_def q w; passes_def q e; right_side_def w.of_; right_side_def e.of_; before_def a b; before_def e w; cell_area_def c;
  product (w.above * e.below - e.above * w.below) (b.above * a.below - a.above * b.below); product a.below b.below; product b.below a.below; product w.below e.below; product (w.below * e.below) (mid_below a b); product ((w.below * e.below) * mid_below a b) (b.below * a.below)
(* A number above 0: the given one, if it is so. *)
let[@def] or_one (n : t) : {m : t | 0Z < m} = if 0Z < n then n else 1Z
(* The point in the middle of a cell. *)
let[@def] middle (c : cell) : height_spot =
  let e = c.to_east in let w = c.to_west in let n = 2Z * (mid_below c.bottom c.top * (e.below * w.below)) in
  { x_ = 0Z - (e.above * w.below + w.above * e.below); y_ = 2Z * (mid_above c.bottom c.top * (e.below * w.below)); n_ = or_one n }
let (line_at @ total) (i : {i : side | true}) (m : t) (d : t) (k : t) : {u : unit | i.cut * (2Z * (d * k)) + (2Z * (m * k)) * i.lean = (2Z * k) * (i.cut * d + m * i.lean)} = ()
let (has_middle @ total) (c : {c : cell | good_cell c && has_area c}) : {u : unit | strictly_in_cell c (middle c)} =
  let a = c.bottom in let b = c.top in let m = mid_above a b in let d = mid_below a b in let q = At_mid (m, d) in let w = c.to_west in let e = c.to_east in
  let p = middle c in let k = e.below * w.below in let eb = e.below in let wb = w.below in
  good_cell_def c; passes_def q w; passes_def q e; right_side_def w.of_; right_side_def e.of_; before_def a b; before_def e w; has_area_def c; cell_area_def c; middle_def c; or_one_def (2Z * (mid_below c.bottom c.top * (e.below * w.below)));
  product (w.above * eb - e.above * wb) (b.above * a.below - a.above * b.below); product a.below b.below; product eb wb; product d k; mid_right a b;
  strictly_in_cell_def c p; is_between_def a b p; east_of_side_def w.of_ p; west_of_side_def e.of_ p;
  scaled (2Z * k) (a.above * d) (m * a.below); scaled (2Z * k) (m * b.below) (b.above * d);
  let _ : {u : unit | a.above * p.n_ = (2Z * k) * (a.above * d) && p.y_ * a.below = (2Z * k) * (m * a.below) && p.y_ * b.below = (2Z * k) * (m * b.below) && b.above * p.n_ = (2Z * k) * (b.above * d)} = () in
  line_at w.of_ m d k; line_at e.of_ m d k;
  let x = e.above * wb in let y = w.above * eb in scaled wb x y; scaled eb x y;
  let _ : {u : unit | (2Z * k) * (0Z - w.above) = 0Z - (wb * y + wb * y) && p.x_ * wb = 0Z - (wb * x + wb * y) && (2Z * k) * (0Z - e.above) = 0Z - (eb * x + eb * x) && p.x_ * eb = 0Z - (eb * x + eb * y)} = () in ()
