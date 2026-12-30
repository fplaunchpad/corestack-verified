(* A point and the row it is in, from its base on and below its top: what was passed east of the point says whether it is in the shape, for each of the three
   ways. The laws of native/shapes say this for points strictly within a cell; here the base of a row belongs to it, and so do the points on the sides. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Parity_laws
open Sort_laws
open Slab_laws
open Row_laws
open Cell_laws
open Side_laws
open Held_laws
open In_laws

(* {1 The sides that count for the point} *)

let[@def] from_base (a : item) (b : item) (w : height_spot) : bool = a.above * w.n_ <= w.y_ * a.below && w.y_ * b.below < b.above * w.n_
let (there_from_base @ total) (e : {e : side | 0Z < e.rise && e.high = e.low + e.rise}) (a : item) (b : {b : item | good_slab a b && (reaches e a b || beside e a b)}) (w : {w : height_spot | from_base a b w}) : {u : unit | spans e w === reaches e a b} =
  reaches_def e a b; beside_def e a b; spans_def e w; from_base_def a b w; let n = w.n_ in let y = w.y_ in
  let low_a (v : t) : {u : unit | not (v * a.below <= a.above) || v * n <= y} =
    scaled n (v * a.below) a.above; scaled a.below (v * n) y; let _ : {u : unit | n * (v * a.below) = a.below * (v * n) && n * a.above = a.above * n && a.below * y = y * a.below} = () in () in
  let high_b (v : t) : {u : unit | not (b.above <= v * b.below) || y < v * n} =
    scaled n b.above (v * b.below); scaled b.below y (v * n); let _ : {u : unit | n * (v * b.below) = b.below * (v * n) && n * b.above = b.above * n && b.below * y = y * b.below} = () in () in
  low_a e.low; low_a e.high; high_b e.high; high_b e.low
let rec (items_from_base @ total) (q : sum) (l : side list) (a : item) (b : {b : item | good_slab a b && sides_clear l a b}) (w : {w : height_spot | from_base a b w}) :
    {u : unit | tally q l w = east_tally q (at_height (mid_above a b) (mid_below a b) l) w} =
  let m = mid_above a b in let d = mid_below a b in at_height_def m d l; sides_clear_def l a b; tally_def q l w; east_tally_def q (at_height m d l) w; mid_right a b;
  match l with [] -> () | e :: later -> right_side_def e; items_from_base q later a b w; there_or_not e a b m d; there_from_base e a b w; counts_def e w
let[@def transparent] in_strip (bottom : t) (top : t) (w : height_spot) : bool = bottom * w.n_ <= w.y_ && w.y_ < top * w.n_
let rec (strip_sides @ total) (q : sum) (l : side list) (bottom : t) (top : t) (w : {w : height_spot | in_strip bottom top w}) : {u : unit | tally q (passing bottom top l) w = tally q l w} =
  let k = passing bottom top l in passing_def bottom top l; tally_def q l w; tally_def q k w;
  match l with [] -> () | e :: later -> strip_sides q later bottom top w; counts_def e w; spans_def e w; scaled w.n_ top e.low; scaled w.n_ e.high bottom; scaled w.n_ e.low top; scaled w.n_ bottom e.high

(* {1 What was passed}  The items that are east of the point come first. *)

let[@def] rec none_west (w : height_spot) (l : item list) : bool = match l with [] -> true | e :: rest -> not (west_of_side e.of_ w) && none_west w rest
let[@def] rec east_first (w : height_spot) (l : item list) : bool = match l with [] -> true | e :: rest -> (west_of_side e.of_ w || none_west w rest) && east_first w rest
let[@def] rec held_east (w : height_spot) (held : passed) (l : item list) : passed = match l with [] -> held | e :: rest -> if west_of_side e.of_ w then held_east w (pass held e.of_) rest else held
let rec (none_tallied @ total) (q : sum) (w : height_spot) (l : {l : item list | none_west w l}) : {u : unit | east_tally q l w = 0Z} = none_west_def w l; east_tally_def q l w; match l with [] -> () | _ :: rest -> none_tallied q w rest
let rec (held_agrees @ total) (q : sum) (w : height_spot) (held : passed) (v : {v : t | agrees held q v}) (l : {l : item list | east_first w l}) : {u : unit | agrees (held_east w held l) q (v + east_tally q l w)} =
  east_first_def w l; held_east_def w held l; east_tally_def q l w;
  match l with [] -> () | e :: rest -> if west_of_side e.of_ w then begin passed_one held e.of_ q v; held_agrees q w (pass held e.of_) (v + weight_at q e.of_) rest end else none_tallied q w rest

(* Where a point is seen from: west of all sides at its height, or in a row of a strip. *)
type place_in = { a_of : item; b_of : item; strip_from : t; strip_to : t }
type seen = West | In_row of place_in
let[@def transparent] all_sides (o : outline) : side list = outline_sides 0Z 1Z o []
let[@def] row_items (o : outline) (p : place_in) : item list = sorted (at_height (mid_above p.a_of p.b_of) (mid_below p.a_of p.b_of) (passing p.strip_from p.strip_to (all_sides o)))
let[@def] what_held (o : outline) (s : seen) (w : height_spot) : passed = match s with West -> start () | In_row p -> held_east w (start ()) (row_items o p)
let[@def] sees (o : outline) (s : seen) (w : height_spot) : bool =
  match s with
  | West -> all_east (all_sides o) w
  | In_row p -> good_slab p.a_of p.b_of && sides_clear (passing p.strip_from p.strip_to (all_sides o)) p.a_of p.b_of && from_base p.a_of p.b_of w && in_strip p.strip_from p.strip_to w && east_first w (row_items o p)
let (one_outline @ total) (o : outline) : {u : unit | sides_of_both { one = o; two = [] } === all_sides o} = sides_of_both_def { one = o; two = [] }; outline_sides_def (-1Z) (-1Z) [] []
let (held_told @ total) (o : outline) (s : seen) (w : {w : height_spot | sees o s w}) (q : sum) : {u : unit | agrees (what_held o s w) q (tally q (all_sides o) w)} =
  let l = all_sides o in sees_def o s w; what_held_def o s w; nothing_passed q;
  match s with
  | West -> one_outline o; west_of_both_outlines q { one = o; two = [] } w; nothing_agrees q (tally q l w)
  | In_row p ->
    let a = p.a_of in let b = p.b_of in let here = passing p.strip_from p.strip_to l in let k = at_height (mid_above a b) (mid_below a b) here in row_items_def o p;
    strip_sides q l p.strip_from p.strip_to w; items_from_base q here a b w; sorted_keeps Positive q w k; held_agrees q w (start ()) 0Z (sorted k)

(* {1 In the shape}  In the three ways, as in in_laws.ml of native/shapes, whose lemmas about outlines are used. *)

let (seen_odd @ total) (o : outline) (s : seen) (w : {w : height_spot | sees o s w}) (k : t) : {u : unit | has_number (what_held o s w).odd k === (0Z <= k && odd_part o 0Z 1Z k w)} =
  let q = Of_part k in held_told o s w q; let v = tally q (all_sides o) w in agrees_def (what_held o s w) q v; one_outline o; odd_of_both { one = o; two = [] } k w; odd_def v; odd_part_def [] (-1Z) (-1Z) k w
let (seen_by_number @ total) (o : outline) (s : seen) (w : {w : height_spot | sees o s w}) : {u : unit | one_of_first (what_held o s w).odd === in_outline (outline_times w.n_ o) w.x_ w.y_} =
  let l = (what_held o s w).odd in outline_in w o;
  if one_of_first l then begin let k = first_one l in seen_odd o s w k; odd_is_in o 0Z 1Z k w end
  else if outline_at w.n_ o w.x_ w.y_ then begin let k = part_odd o 0Z 1Z w in seen_odd o s w k; has_first l k end else ()
let (seen_turns @ total) (o : outline) (s : seen) (w : {w : height_spot | sees o s w}) (k : t) (g : t) : {u : unit | turns_of (what_held o s w).wound k g = ring_of_part o 0Z 1Z k g w} =
  let q = Of_ring (k, g) in let l = all_sides o in held_told o s w q; agrees_def (what_held o s w) q (tally q l w); outline_sides_told q 0Z 1Z o [] w; tally_def q [] w; outline_adds_def q 0Z 1Z o w (tally q l w)
let (seen_by_turns @ total) (o : outline) (s : seen) (w : {w : height_spot | sees o s w}) : {u : unit | let l = (what_held o s w).wound in one_round l l === in_round (outline_times w.n_ o) w.x_ w.y_} =
  let l = (what_held o s w).wound in
  if one_round l l then begin
    let k = round_entry l l in seen_turns o s w k 0Z;
    if round_at o 0Z k w then round_is o 0Z k w else begin let g = hole_found o 0Z k w in seen_turns o s w k g; has_entry l l k g end end
  else if in_round (outline_times w.n_ o) w.x_ w.y_ then begin
    let k = round_found o 0Z w in seen_turns o s w k 0Z; round_rings o 0Z k 0Z w; has_entry l l k 0Z;
    if hole_wound l l k then begin let g = wound_hole l l k in seen_turns o s w k g; round_rings o 0Z k g w end else () end
  else ()
let (seen_by_sum @ total) (o : outline) (s : seen) (w : {w : height_spot | sees o s w}) : {u : unit | (what_held o s w).sum = side_sum (outline_times w.n_ o) w.x_ w.y_} =
  let q = Weighted in let l = all_sides o in held_told o s w q; agrees_def (what_held o s w) q (tally q l w); outline_sides_told q 0Z 1Z o [] w; tally_def q [] w; outline_adds_def q 0Z 1Z o w (tally q l w); sum_filled_told o w
let (seen_told @ total) (fill : fill) (o : outline) (s : seen) (w : {w : height_spot | sees o s w}) : {u : unit | is_in fill (what_held o s w) === is_filled fill (outline_times w.n_ o) w.x_ w.y_} =
  is_in_def fill (what_held o s w); is_filled_def fill (outline_times w.n_ o) w.x_ w.y_; match fill with Odd -> seen_by_number o s w | Round -> seen_by_turns o s w | Side -> seen_by_sum o s w
let (start_is_out @ total) (fill : fill) : {u : unit | not (is_in fill (start ()))} = start_def (); is_in_def fill (start ()); one_of_first_def []; one_round_def [] []
