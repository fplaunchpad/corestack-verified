(* The edges of a repaired outline, seen from the numbers of their corners alone: what they are at each point of the plane, for every outline and in each of the
   three ways. Condition 1 of section 6 is [turns_told], condition 2 [begin_and_end], condition 3 [two_apart] and [has_length], and condition 4 [bent]. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Border_spec
open Count_laws
open Spot_laws
open Meet_laws
open Border_laws
open Edge_spec
open Edge_plain
open Arrow_laws

(* {1 What is asked of an edge at a point} *)

(* [Both] are the edges without a length at the point, and [Not_lowest] those with a corner that is not in lowest terms. There are none of either. *)
type ask = Turning | Beginning | Ending | Having | Inner | Both | Not_lowest | Along of way
let[@def] is_lowest_edge (a : arrow) : bool = is_lowest a.from_.px && is_lowest a.from_.py && is_lowest a.to_.px && is_lowest a.to_.py
let[@def] told (q : ask) (a : arrow) (w : location) : t =
  match q with
  | Turning -> turn_at a w | Beginning -> counted_if (begins_at a w) | Ending -> counted_if (ends_at a w) | Having -> counted_if (has_point a w)
  | Inner -> counted_if (has_point a w && not (begins_at a w) && not (ends_at a w))
  | Both -> counted_if (begins_at a w && ends_at a w) | Not_lowest -> counted_if (not (is_lowest_edge a))
  | Along d -> counted_if ((begins_at a w || ends_at a w) && is_along a d.dx d.dy)
let[@def] rec all_told (q : ask) (l : arrow list) (w : location) : t = match l with [] -> 0Z | a :: rest -> told q a w + all_told q rest w
let rec (counted @ total) (l : arrow list) (w : location) : {u : unit | turns_at l w = all_told Turning l w && begin_at l w = all_told Beginning l w && end_at l w = all_told Ending l w && have_point l w = all_told Having l w} =
  turns_at_def l w; begin_at_def l w; end_at_def l w; have_point_def l w; all_told_def Turning l w; all_told_def Beginning l w; all_told_def Ending l w; all_told_def Having l w;
  match l with [] -> () | a :: rest -> counted rest w; told_def Turning a w; told_def Beginning a w; told_def Ending a w; told_def Having a w

(* {1 The order changes nothing} *)

let rec (joined_told @ total) (q : ask) (w : location) (k : arrow list) (l : arrow list) : {u : unit | all_told q (joined k l) w = all_told q k w + all_told q l w} =
  joined_def k l; all_told_def q k w; all_told_def q l w; all_told_def q (joined k l) w;
  match k with [] -> () | a :: k_later -> (match l with [] -> () | b :: l_later -> length_def k; length_def l; length_up k_later; length_up l_later; if not_after a b then joined_told q w k_later l else joined_told q w k l_later)
[@@decreases length k + length l]
let[@def] rec lists_told (q : ask) (l : arrow list list) (w : location) : t = match l with [] -> 0Z | k :: rest -> all_told q k w + lists_told q rest w
let rec (by_two_told @ total) (q : ask) (w : location) (l : arrow list list) : {u : unit | lists_told q (joined_by_two l) w = lists_told q l w} =
  joined_by_two_def l; lists_told_def q l w; lists_told_def q (joined_by_two l) w; match l with [] -> () | k :: later -> lists_told_def q later w; (match later with [] -> () | m :: rest -> joined_told q w k m; by_two_told q w rest)
let rec (all_joined_told @ total) (q : ask) (w : location) (l : arrow list list) : {u : unit | all_told q (all_joined l) w = lists_told q l w} =
  all_joined_def l; lists_told_def q l w; all_told_def q [] w; match l with [] -> () | k :: later -> all_joined_told q w later; joined_told q w k (all_joined later)
let rec (joined_in_told @ total) (rounds : t) (q : ask) (w : location) (l : arrow list list) : {u : unit | all_told q (joined_in rounds l) w = lists_told q l w} =
  joined_in_def rounds l; if 0Z < rounds then begin by_two_told q w l; joined_in_told (rounds - 1Z) q w (joined_by_two l) end else all_joined_told q w l
[@@decreases if 0Z < rounds then rounds else 0Z]
let rec (each_alone_told @ total) (q : ask) (w : location) (l : arrow list) : {u : unit | lists_told q (each_alone l) w = all_told q l w} =
  each_alone_def l; lists_told_def q (each_alone l) w; all_told_def q l w; match l with [] -> () | a :: later -> let k = [ a ] in all_told_def q k w; all_told_def q [] w; each_alone_told q w later
let (order_told @ total) (q : ask) (w : location) (l : arrow list) : {u : unit | all_told q (in_order l) w = all_told q l w} = in_order_def l; each_alone_told q w l; joined_in_told 32Z q w (each_alone l)

(* {1 A piece and its edge} *)

let (slanted_way @ total) (dx : t) (dy : t) (r : {r : t | 0Z < r}) (lean : {l : t | dx * r = dy * l && dy <> 0Z}) (d : {d : way | is_way d}) : {u : unit | (dx * d.dy = dy * d.dx) === (d.dy <> 0Z && lean * d.dy = r * d.dx)} =
  is_way_def d; product dy d.dx; let _ : {u : unit | (dx * d.dy) * r = (dx * r) * d.dy && (dy * lean) * d.dy = dy * (lean * d.dy) && (dy * d.dx) * r = dy * (r * d.dx)} = () in
  product r (dx * d.dy - dy * d.dx); product dy (lean * d.dy - r * d.dx); let _ : {u : unit | r * (dx * d.dy - dy * d.dx) = dy * (lean * d.dy - r * d.dx)} = () in ()
let (one_way_whole @ total) (l : on_one_line) (a : {a : corner | apart l a = 0Z}) (b : {b : corner | apart l b = 0Z}) : {u : unit | (b.x - a.x) * l.rise_ = (b.y - a.y) * l.lean_} = ()
let (opposite @ total) (dx : t) (dy : t) (r : t) (lean : {l : t | dx * r = dy * l}) : {u : unit | (0Z - dx) * r = (0Z - dy) * lean} = ()
let (piece_way @ total) (p : {p : piece | sound_piece p}) (d : {d : way | is_way d}) :
    {u : unit | is_along (arrow_of p) d.dx d.dy === (match p with Slanted (o, _) -> along_way o.wall.along d.dx d.dy | Level _ -> d.dy = 0Z)} =
  sound_piece_def p; arrow_of_def p; let a = arrow_of p in let w = spot_of a.from_ in is_along_def a d.dx d.dy;
  match p with
  | Slanted (o, y) ->
    let e = o.wall.along in along_way_def e d.dx d.dy; let low = point_of e o.from in let high = point_of e y in let s = spot_of low in let t_ = spot_of high in laid_out_def a w; point_stands e o.from; point_stands e y;
    both_times s t_ w; higher o.from y w s t_ e; line_whole e o.from s (t_.n_ * w.n_); line_whole e y t_ (s.n_ * w.n_);
    let g = (laid_out a w).edge_ in let dx = g.b.x - g.a.x in let dy = g.b.y - g.a.y in
    let l = { cut_ = e.cut; lean_ = e.lean; rise_ = e.rise; m_ = w.n_ * (s.n_ * t_.n_) } in one_way_whole l { x = s.x_ * (t_.n_ * w.n_); y = s.y_ * (t_.n_ * w.n_) } { x = t_.x_ * (s.n_ * w.n_); y = t_.y_ * (s.n_ * w.n_) };
    (if o.wall.north then () else opposite (0Z - dx) (0Z - dy) e.rise e.lean); slanted_way dx dy e.rise e.lean d
  | Level (y, e, f) -> level_lies e f y w; let g = (laid_out a w).edge_ in product (g.b.x - g.a.x) d.dy
let (piece_told @ total) (p : {p : piece | sound_piece p}) (w : location) (d : {d : way | is_way d}) :
    {u : unit | let a = arrow_of p in told Turning a w = measure Turns w p && told Beginning a w - told Ending a w = measure Net w p && told Beginning a w + told Ending a w = measure Ends w p && told Having a w = measure Touching w p
      && told Inner a w = measure Inside w p && told Both a w = 0Z && told Not_lowest a w = 0Z && told (Along d) a w = measure (Ends_along (d.dx, d.dy)) w p} =
  sound_piece_def p; arrow_of_def p; let a = arrow_of p in told_def Turning a w; told_def Beginning a w; told_def Ending a w; told_def Having a w; told_def Inner a w; told_def Both a w; told_def Not_lowest a w; is_lowest_edge_def a; told_def (Along d) a w; piece_way p d;
  let along = Ends_along (d.dx, d.dy) in measure_def Turns w p; measure_def Net w p; measure_def Ends w p; measure_def Touching w p; measure_def Inside w p; measure_def along w p;
  match p with
  | Slanted (o, y) ->
    let e = o.wall.along in point_stands e o.from; point_stands e y; slanted_lies e o.from y w o.wall.north; carried_def Turns w o; carried_def Net w o; carried_def Ends w o; carried_def Touching w o; carried_def Inside w o; carried_def along w o;
    is_corner_def e y w; is_corner_def e o.from w; not_both y w; not_both o.from w; before_def y o.from; two_heights o.from y w
  | Level (y, e, f) -> point_stands e y; point_stands f y; level_lies e f y w; one_place_of e w; one_place_of f w
let rec (pieces_told @ total) (l : {l : piece list | sound_pieces l}) (w : location) (d : {d : way | is_way d}) :
    {u : unit | let k = arrows_of l in all_told Turning k w = total Turns w l && all_told Beginning k w - all_told Ending k w = total Net w l && all_told Beginning k w + all_told Ending k w = total Ends w l && all_told Having k w = total Touching w l
      && all_told Inner k w = total Inside w l && all_told Both k w = 0Z && all_told Not_lowest k w = 0Z && all_told (Along d) k w = total (Ends_along (d.dx, d.dy)) w l} =
  sound_pieces_def l; arrows_of_def l; let k = arrows_of l in all_told_def Turning k w; all_told_def Beginning k w; all_told_def Ending k w; all_told_def Having k w; all_told_def Inner k w; all_told_def Both k w; all_told_def Not_lowest k w; all_told_def (Along d) k w;
  let along = Ends_along (d.dx, d.dy) in total_def Turns w l; total_def Net w l; total_def Ends w l; total_def Touching w l; total_def Inside w l; total_def along w l;
  match l with [] -> () | p :: rest -> piece_told p w d; pieces_told rest w d
let (edges_told @ total) (fill : fill) (o : outline) (w : location) (d : {d : way | is_way d}) :
    {u : unit | let l = repaired fill o in let ends = all_told Beginning l w + all_told Ending l w in all_told Turning l w = counted_if (is_in_shape fill o w) && all_told Beginning l w = all_told Ending l w && (all_told Inner l w = 0Z || all_told Having l w = 1Z) && all_told Both l w = 0Z && all_told Not_lowest l w = 0Z && (all_told (Along d) l w <= 1Z || 3Z <= ends)} =
  let b = border fill o in repaired_def fill o; border_sound fill o; border_right fill o w d.dx d.dy; right_at_def fill o w d.dx d.dy b; pieces_told b w d; is_in_shape_def fill o w;
  let k = arrows_of b in order_told Turning w k; order_told Beginning w k; order_told Ending w k; order_told Having w k; order_told Inner w k; order_told Both w k; order_told Not_lowest w k; order_told (Along d) w k

(* {1 For a reader} *)

let (told_up @ total) (q : {q : ask | match q with Turning -> false | _ -> true}) (a : arrow) (w : location) : {u : unit | 0Z <= told q a w} = told_def q a w
let rec (all_told_up @ total) (q : {q : ask | match q with Turning -> false | _ -> true}) (l : arrow list) (w : location) : {u : unit | 0Z <= all_told q l w} = all_told_def q l w; match l with [] -> () | a :: rest -> told_up q a w; all_told_up q rest w
let rec (one_of_all @ total) (q : {q : ask | match q with Turning -> false | _ -> true}) (l : arrow list) (w : location) (i : t) (a : {a : arrow | edge_at l i === Some a}) : {u : unit | told q a w <= all_told q l w} =
  edge_at_def l i; all_told_def q l w; match l with [] -> () | b :: rest -> told_up q b w; all_told_up q rest w; if i = 0Z then () else begin one_of_all q rest w (i - 1Z) a end
let rec (two_of_all @ total) (q : {q : ask | match q with Turning -> false | _ -> true}) (l : arrow list) (w : location) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at l i === Some a}) (b : {b : arrow | edge_at l j === Some b}) : {u : unit | told q a w + told q b w <= all_told q l w} =
  edge_at_def l i; edge_at_def l j; all_told_def q l w;
  match l with [] -> () | c :: rest -> told_up q c w;
    if i = 0Z then one_of_all q rest w (j - 1Z) b else if j = 0Z then one_of_all q rest w (i - 1Z) a else two_of_all q rest w (i - 1Z) (j - 1Z) a b

let[@def transparent] north (u : unit) : way = { dx = 0Z; dy = 1Z }
(* 1. The edges turn once around each point of the shape, and not at all around the others. *)
let (turns_told @ total) (fill : fill) (o : outline) (w : location) : {u : unit | turns_at (repaired fill o) w = counted_if (is_in_shape fill o w)} = let d = north () in is_way_def d; edges_told fill o w d; counted (repaired fill o) w
(* 2. At each point as many begin as end. *)
let (begin_and_end @ total) (fill : fill) (o : outline) (w : location) : {u : unit | let l = repaired fill o in begin_at l w = end_at l w} = let d = north () in is_way_def d; edges_told fill o w d; counted (repaired fill o) w
(* 3. A point of two edges is an end of both; and no edge begins where it ends. *)
let (two_apart @ total) (fill : fill) (o : outline) (w : location) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at (repaired fill o) i === Some a}) (b : {b : arrow | edge_at (repaired fill o) j === Some b}) :
    {u : unit | not (has_point a w && has_point b w) || ((begins_at a w || ends_at a w) && (begins_at b w || ends_at b w))} =
  let l = repaired fill o in let d = north () in is_way_def d; edges_told fill o w d; two_of_all Having l w i j a b; one_of_all Inner l w i a; one_of_all Inner l w j b; told_def Having a w; told_def Having b w; told_def Inner a w; told_def Inner b w
let (has_length @ total) (fill : fill) (o : outline) (w : location) (i : t) (a : {a : arrow | edge_at (repaired fill o) i === Some a}) : {u : unit | not (begins_at a w && ends_at a w)} =
  let l = repaired fill o in let d = north () in is_way_def d; edges_told fill o w d; one_of_all Both l w i a; told_def Both a w; told_up Both a w
(* 4. Where one edge ends and one begins, they are not in one line. *)
let (bent @ total) (fill : fill) (o : outline) (w : location) (i : t) (j : t) (a : {a : arrow | edge_at (repaired fill o) i === Some a}) (b : {b : arrow | edge_at (repaired fill o) j === Some b}) :
    {u : unit | let l = repaired fill o in not (ends_at a w && begins_at b w && begin_at l w = 1Z && end_at l w = 1Z) || not (one_direction a b)} =
  let l = repaired fill o in if ends_at a w && begins_at b w then begin
    has_length fill o w i a; let s = spot_of a.from_ in has_length fill o s i a; begins_at_def a s; ends_at_def a s; laid_out_def a s; let g = (laid_out a s).edge_ in
    let d = { dx = g.b.x - g.a.x; dy = g.b.y - g.a.y } in let _ : {u : unit | (spot_of a.to_).n_ * s.n_ = s.n_ * (spot_of a.to_).n_} = () in is_way_def d;
    edges_told fill o w d; counted l w; let q = Along d in two_of_all q l w i j a b; told_def q a w; told_def q b w; is_along_def a d.dx d.dy; is_along_def b d.dx d.dy; one_direction_def a b end else ()
(* Every corner is in lowest terms. *)
let rec (none_not_lowest @ total) (l : arrow list) (w : {w : location | all_told Not_lowest l w = 0Z}) : {u : unit | all_lowest l} =
  all_told_def Not_lowest l w; all_lowest_def l; match l with [] -> () | a :: rest -> told_def Not_lowest a w; is_lowest_edge_def a; all_told_up Not_lowest rest w; none_not_lowest rest w
let (corners_lowest @ total) (fill : fill) (o : outline) : {u : unit | all_lowest (repaired fill o)} = let w = { Sort_laws.x_ = 0Z; y_ = 0Z; n_ = 1Z } in let d = north () in is_way_def d; edges_told fill o w d; none_not_lowest (repaired fill o) w

(* {1 In order} *)

let (either_first @ total) (a : arrow) (b : arrow) : {u : unit | not_after a b || not_after b a} =
  not_after_def a b; not_after_def b a; let p = a.from_ in let q = b.from_ in let r = a.to_ in let s = b.to_ in
  is_less_def p.py q.py; is_less_def q.py p.py; is_less_def p.px q.px; is_less_def q.px p.px; is_less_def r.py s.py; is_less_def s.py r.py; is_less_def r.px s.px; is_less_def s.px r.px
let[@def] rec lists_in_order (l : arrow list list) : bool = match l with [] -> true | k :: rest -> all_in_order k && lists_in_order rest
let[@def] behind (a : arrow) (l : arrow list) : bool = match l with [] -> true | b :: _ -> not_after a b
let rec (joined_in_order @ total) (p : arrow) (k : {k : arrow list | all_in_order k}) (l : {l : arrow list | all_in_order l}) : {u : unit | all_in_order (joined k l) && (not (behind p k && behind p l) || behind p (joined k l))} =
  joined_def k l; let m = joined k l in all_in_order_def k; all_in_order_def l; all_in_order_def m; behind_def p k; behind_def p l; behind_def p m;
  match k with [] -> () | a :: k_later -> (match l with [] -> () | b :: l_later ->
    length_def k; length_def l; length_up k_later; length_up l_later; either_first a b;
    if not_after a b then begin joined_in_order a k_later l; behind_def a k_later; behind_def a l; behind_def a (joined k_later l) end
    else begin joined_in_order b k l_later; behind_def b k; behind_def b l_later; behind_def b (joined k l_later) end)
[@@decreases length k + length l]
let[@def transparent] no_arrow (u : unit) : arrow = let f = { Area_spec.n = 0Z; d = 1Z } in let p = { px = f; py = f } in { from_ = p; to_ = p }
let rec (by_two_in_order @ total) (l : {l : arrow list list | lists_in_order l}) : {u : unit | lists_in_order (joined_by_two l)} =
  joined_by_two_def l; lists_in_order_def l; lists_in_order_def (joined_by_two l); match l with [] -> () | k :: later -> lists_in_order_def later; (match later with [] -> () | m :: rest -> joined_in_order (no_arrow ()) k m; by_two_in_order rest)
let rec (all_in_order_joined @ total) (l : {l : arrow list list | lists_in_order l}) : {u : unit | all_in_order (all_joined l)} =
  all_joined_def l; lists_in_order_def l; all_in_order_def []; match l with [] -> () | k :: later -> all_in_order_joined later; joined_in_order (no_arrow ()) k (all_joined later)
let rec (joined_in_in_order @ total) (rounds : t) (l : {l : arrow list list | lists_in_order l}) : {u : unit | all_in_order (joined_in rounds l)} =
  joined_in_def rounds l; if 0Z < rounds then begin by_two_in_order l; joined_in_in_order (rounds - 1Z) (joined_by_two l) end else all_in_order_joined l
[@@decreases if 0Z < rounds then rounds else 0Z]
let rec (alone_in_order @ total) (l : arrow list) : {u : unit | lists_in_order (each_alone l)} = each_alone_def l; lists_in_order_def (each_alone l); match l with [] -> () | a :: later -> all_in_order_def [ a ]; all_in_order_def []; alone_in_order later
let (edges_in_order @ total) (fill : fill) (o : outline) : {u : unit | all_in_order (repaired fill o)} = repaired_def fill o; let l = arrows_of (border fill o) in in_order_def l; alone_in_order l; joined_in_in_order 32Z (each_alone l)
