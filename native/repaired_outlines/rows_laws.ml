(* All rows of an outline: each begins at the height where the one before it ends, its walls are in order, and for each point of the plane the walls to the
   east of it turn once around it when it is in the shape and not at all when it is not. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Slab_laws
open Cell_laws
open Held_laws
open Border_spec
open Count_laws
open Meet_laws
open Wall_laws
open Seen_laws
open Turn_laws

let[@def transparent] fills (fill : fill) (o : outline) (w : height_spot) : bool = is_filled fill (outline_times w.n_ o) w.x_ w.y_

(* {1 A point far to the west} *)

let (more_west @ total) (e : {e : side | 0Z < e.rise}) (v : height_spot) (w : {w : height_spot | w.y_ = v.y_ && w.n_ = v.n_ && w.x_ <= v.x_}) : {u : unit | not (west_of_side e v) || west_of_side e w} =
  west_of_side_def e v; west_of_side_def e w; scaled e.rise w.x_ v.x_
let rec (all_more_west @ total) (l : {l : side list | right_sides l}) (v : {v : height_spot | all_east l v}) (w : {w : height_spot | w.y_ = v.y_ && w.n_ = v.n_ && w.x_ <= v.x_}) : {u : unit | all_east l w} =
  all_east_def l v; all_east_def l w; right_sides_def l; match l with [] -> () | e :: rest -> right_side_def e; more_west e v w; spans_def e v; spans_def e w; all_more_west rest v w
let rec (far_west @ total) (l : {l : side list | right_sides l}) (y : t) (n : {n : t | 0Z < n}) : {w : height_spot | w.y_ = y && w.n_ = n && w.x_ < 0Z && all_east l w} =
  ghost_ (right_sides_def l);
  match l with
  | [] -> let w = { x_ = -1Z; y_ = y; n_ = n } in ghost_ (all_east_def l w); w
  | e :: rest ->
    let v = far_west rest y n in let c = e.cut * n + y * e.lean in let x = if c <= v.x_ then c - 1Z else v.x_ in let w = { x_ = x; y_ = y; n_ = n } in
    ghost_ (right_side_def e; all_more_west rest v w; all_east_def l w; west_of_side_def e w; product (0Z - x) (e.rise - 1Z); let _ : {u : unit | (0Z - x) * (e.rise - 1Z) = x - x * e.rise} = () in ()); w

(* {1 One row} *)

let[@def] row_right (fill : fill) (o : outline) (w : height_spot) (r : row) : bool =
  good_slab r.base r.upto && good_walls false r.walls r.base r.upto && (not (from_base r.base r.upto w) || wall_turns w r.walls = one_if (fills fill o w))
let (at_middle @ total) (a : item) (b : {b : item | good_slab a b}) (x : t) : {w : height_spot | w.x_ = x && w.y_ = mid_above a b && w.n_ = mid_below a b && from_base a b w && is_between a b w} =
  ghost_ (mid_right a b); let w = { x_ = x; y_ = mid_above a b; n_ = mid_below a b } in ghost_ (from_base_def a b w; is_between_def a b w); w
let rec (all_passed @ total) (w : height_spot) (held : passed) (l : {l : item list | all_pass (West w) l}) : {u : unit | held_east w held l === pass_all held l} =
  held_east_def w held l; pass_all_def held l; all_pass_def (West w) l; match l with [] -> () | e :: rest -> passes_def (West w) e; all_passed w (pass held e.of_) rest
let rec (some_sides @ total) (l : side list) (bottom : t) (top : t) (w : {w : height_spot | all_east l w}) : {u : unit | all_east (passing bottom top l) w} =
  let k = passing bottom top l in passing_def bottom top l; all_east_def l w; all_east_def k w; match l with [] -> () | _ :: later -> some_sides later bottom top w
let rec (items_east @ total) (l : side list) (a : item) (b : {b : item | good_slab a b && sides_clear l a b}) (w : {w : height_spot | from_base a b w && all_east l w}) : {u : unit | all_pass (West w) (at_height (mid_above a b) (mid_below a b) l)} =
  let m = mid_above a b in let d = mid_below a b in let k = at_height m d l in at_height_def m d l; sides_clear_def l a b; all_pass_def (West w) k; all_east_def l w; mid_right a b;
  match l with [] -> () | e :: later -> right_side_def e; items_east later a b w; there_or_not e a b m d; there_from_base e a b w; let i = { above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e } in passes_def (West w) i
let (items_sound @ total) (o : outline) (p : {p : place_in | let here = passing p.strip_from p.strip_to (all_sides o) in good_slab p.a_of p.b_of && sides_clear here p.a_of p.b_of && pairs_calm here p.a_of p.b_of}) : {u : unit | sound (row_items o p) p.a_of p.b_of} =
  let a = p.a_of in let b = p.b_of in let here = passing p.strip_from p.strip_to (all_sides o) in let m = mid_above a b in let d = mid_below a b in let k = at_height m d here in
  row_items_def o p; let w = at_middle a b 0Z in picked_items Weighted here a b w; all_calm here a b; sorted_keeps (There (m, d, a, b)) Weighted w k; sorted_keeps (Calm_all (k, a, b)) Weighted w k; calm_sorted (sorted k) k a b w; sorted_rises k; is_sound (sorted k) a b
let (sides_right @ total) (o : outline) : {u : unit | right_sides (all_sides o)} = both_right { one = o; two = [] }; one_outline o
let (row_told @ total) (fill : fill) (o : outline) (p : {p : place_in | let here = passing p.strip_from p.strip_to (all_sides o) in good_slab p.a_of p.b_of && sides_clear here p.a_of p.b_of && pairs_calm here p.a_of p.b_of
      && p.strip_from * p.a_of.below <= p.a_of.above && p.b_of.above <= p.strip_to * p.b_of.below}) (w : height_spot) : {u : unit | row_right fill o w (row_of fill (passing p.strip_from p.strip_to (all_sides o)) p.a_of p.b_of)} =
  let a = p.a_of in let b = p.b_of in let here = passing p.strip_from p.strip_to (all_sides o) in let r = row_of fill here a b in let l = row_items o p in
  row_of_def fill here a b; row_items_def o p; row_right_def fill o w r; items_sound o p; start_is_out fill; let s = In_row p in
  (* Points of the row are in the strip. *)
  let inside (v : {v : height_spot | from_base a b v}) : {u : unit | in_strip p.strip_from p.strip_to v} =
    from_base_def a b v; let n = v.n_ in let bottom = p.strip_from in let top = p.strip_to in
    scaled n (bottom * a.below) a.above; scaled a.below (bottom * n) v.y_; scaled n b.above (top * b.below); scaled b.below v.y_ (top * n);
    let _ : {u : unit | n * (bottom * a.below) = a.below * (bottom * n) && n * (top * b.below) = b.below * (top * n)} = () in () in
  let v = (sides_right o; let v = far_west (all_sides o) (mid_above a b) (mid_right a b; mid_below a b) in at_middle a b v.x_) in
  inside v; goes_east_first l a b v; sees_def o s v; sees_def o West v; seen_told fill o s v; seen_told fill o West v; what_held_def o s v; what_held_def o West v;
  some_sides (all_sides o) p.strip_from p.strip_to v; items_east here a b v; sorted_keeps (West v) Weighted v (at_height (mid_above a b) (mid_below a b) here); all_passed v (start ()) l;
  walls_good fill (start ()) false l a b;
  if from_base a b w then begin inside w; goes_east_first l a b w; sees_def o s w; seen_told fill o s w; what_held_def o s w; walls_turn fill (start ()) false l a b w end else ()

(* {1 All rows} *)

(* The rows begin at the height [y] and end at the height [upto], with no gap between them. *)
let[@def] rec rows_right (fill : fill) (o : outline) (w : height_spot) (l : row list) (y : item) (upto : item) : bool =
  match l with [] -> same_height y upto | r :: rest -> same_height r.base y && row_right fill o w r && rows_right fill o w rest r.upto upto
let (same_as @ total) (a : {a : item | 0Z < a.below}) (b : {b : item | 0Z < b.below && same_height a b}) (c : {c : item | 0Z < c.below && same_height b c}) : {u : unit | same_height a c} = reach_over a b c; reach_over c b a
let (rows_from @ total) (fill : fill) (o : outline) (w : height_spot) (l : row list) (y : {y : item | 0Z < y.below}) (upto : {t_ : item | 0Z < t_.below && rows_right fill o w l y t_}) (z : {z : item | 0Z < z.below && same_height y z}) : {u : unit | rows_right fill o w l z upto} =
  rows_right_def fill o w l y upto; rows_right_def fill o w l z upto; match l with [] -> same_as z y upto | r :: _ -> row_right_def fill o w r; same_as r.base y z
let rec (heights_told @ total) (fill : fill) (o : outline) (w : height_spot) (s : span)
    (all : {k : item list | let here = passing s.bottom_ s.top_ (all_sides o) in k === heights_of here s.bottom_ s.top_ && all_pass Positive k && all_pass (last_test s) k && right_sides here})
    (a : {a : item | 0Z < a.below && s.bottom_ * a.below <= a.above}) (heights : {h : item list | rising (a :: h) && all_pass Positive h && all_pass (last_test s) h && placed all a h && (match h with [] -> same_height a (height s.top_ 1Z) | _ -> ends_with h s.top_)})
    (more : row list) (upto : {t_ : item | 0Z < t_.below && rows_right fill o w more (height s.top_ 1Z) t_}) :
    {u : unit | rows_right fill o w (rows_at fill (passing s.bottom_ s.top_ (all_sides o)) a heights more) a upto} =
  let here = passing s.bottom_ s.top_ (all_sides o) in let top = height s.top_ 1Z in height_def s.top_ 1Z;
  rows_at_def fill here a heights more; rising_def (a :: heights); all_pass_def Positive heights; all_pass_def (last_test s) heights; ends_with_def heights s.top_;
  match heights with
  | [] -> rows_from fill o w more top upto a
  | b :: later ->
    passes_def Positive b; passes_def (last_test s) b; before_def b top; before_def top b; before_def a b; before_def b a; placed_on all a b later; rising_def (b :: later);
    scaled b.below (s.bottom_ * a.below) a.above; scaled a.below (s.bottom_ * b.below) b.above; let _ : {u : unit | b.below * (s.bottom_ * a.below) = a.below * (s.bottom_ * b.below)} = () in
    heights_told fill o w s all b later more upto; let next = rows_at fill here b later more in
    if before b a then rows_from fill o w next b upto a
    else begin
      let rest = crossings s.bottom_ s.top_ here [ top ] in let raw = side_ends s.bottom_ s.top_ here rest in let r = row_of fill here a b in
      heights_of_def here s.bottom_ s.top_; in_span_def s a b; all_outside all a b later; sorted_keeps (Outside (a, b)) Weighted w raw; ends_clear s here rest a b; pairs_clear s here [ top ] a b;
      row_told fill o { a_of = a; b_of = b; strip_from = s.bottom_; strip_to = s.top_ } w; row_of_def fill here a b; rows_right_def fill o w (r :: next) a upto; before_def a a end
let (strip_rows_told @ total) (fill : fill) (o : outline) (w : height_spot) (bottom : t) (top : {t_ : t | bottom < t_}) (more : row list) (upto : {t_ : item | 0Z < t_.below && rows_right fill o w more (height top 1Z) t_}) :
    {u : unit | rows_right fill o w (strip_rows fill (all_sides o) bottom top more) (height bottom 1Z) upto} =
  let l = all_sides o in let here = passing bottom top l in let s = { bottom_ = bottom; top_ = top } in let h = height top 1Z in let a = height bottom 1Z in
  let rest = crossings bottom top here [ h ] in let raw = side_ends bottom top here rest in let heights = heights_of here bottom top in
  strip_rows_def fill l bottom top more; heights_of_def here bottom top; sides_right o; few_right l bottom top; height_def top 1Z; height_def bottom 1Z; before_def h h; before_def a h;
  let f = first_test s in let g = last_test s in
  all_pass_def Positive [ h ]; all_pass_def f [ h ]; all_pass_def g [ h ]; all_pass_def (Below h) [ h ]; all_pass_def Positive []; all_pass_def f []; all_pass_def g []; passes_def Positive h; passes_def f h; passes_def g h; passes_def (Below h) h;
  crossings_right s here [ h ]; ends_right s here rest; let q = Weighted in
  sorted_keeps Positive q w raw; sorted_keeps f q w raw; sorted_keeps g q w raw; sorted_keeps (Below h) q w raw; sorted_rises raw; crossings_keep_top s here h; ends_keep_top s here rest h; ends_at_top heights top;
  rising_def (a :: heights); all_pass_def f heights; (match heights with [] -> ends_with_def heights top | b :: _ -> passes_def f b); placed_first heights a;
  heights_told fill o w s heights a heights more upto
(* The height at which the last strip ends. *)
let[@def] rec strips_end (u : t) (bottom : t) (top : t) : t = if 0Z < u && bottom < top then strips_end u (bottom + u) top else bottom
[@@decreases if bottom < top then top - bottom else 0Z]
let rec (all_rows_told @ total) (fill : fill) (o : outline) (w : height_spot) (u : {u : t | 0Z < u}) (bottom : t) (top : t) :
    {r : unit | rows_right fill o w (all_rows fill (all_sides o) u bottom top) (height bottom 1Z) (height (strips_end u bottom top) 1Z) && bottom <= strips_end u bottom top && top <= strips_end u bottom top} =
  let e = strips_end u bottom top in let l = all_sides o in all_rows_def fill l u bottom top; strips_end_def u bottom top; let h = height bottom 1Z in let k = height e 1Z in height_def bottom 1Z; height_def e 1Z;
  if bottom < top then begin all_rows_told fill o w u (bottom + u) top; strip_rows_told fill o w bottom (bottom + u) (all_rows fill l u (bottom + u) top) k end
  else begin rows_right_def fill o w [] h k; before_def h k end
[@@decreases if bottom < top then top - bottom else 0Z]
