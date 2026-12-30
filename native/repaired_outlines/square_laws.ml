(* The border of one square, worked out step by step: at its corner (2, 2) one edge ends and one begins. So there is an outline of which condition 4 of the rule says something. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Border_spec
open Count_laws
open Edge_spec
open Edge_plain

let rec (one_list_left @ total) (n : t) (k : item list) : {u : unit | merged_in n [ k ] === k} =
  let none : item list list = [] in let l = [ k ] in
  merged_in_def n l; merged_by_two_def l; merged_by_two_def none; all_merged_def l; all_merged_def none; (match k with [] -> merged_def k [] | _ -> merged_def k []);
  if 0Z < n then one_list_left (n - 1Z) k else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (none_left @ total) (n : t) : {u : unit | merged_in n [] === []} =
  let no : item list list = [] in merged_in_def n no; merged_by_two_def no; all_merged_def no; if 0Z < n then none_left (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let (sorted_none @ total) (u : unit) : {u : unit | sorted [] === []} = let none : item list = [] in sorted_def none; single_def none; none_left 24Z
(* Two and three that are in order stay as they are. *)
let (sorted_two @ total) (p : item) (q : {q : item | before p q}) : {u : unit | sorted [ p; q ] === [ p; q ]} =
  let none : item list = [] in let no : item list list = [] in let l1 = [ q ] in let l2 = p :: l1 in let k1 = [ p ] in
  sorted_def l2; single_def l2; single_def l1; single_def none; let m1 = [ l1 ] in let m2 = k1 :: m1 in merged_in_def 24Z m2; merged_by_two_def m2; merged_by_two_def no; merged_def k1 l1; merged_def none l1; one_list_left 23Z l2
let (sorted_three @ total) (p : item) (q : {q : item | before p q}) (r : {r : item | before p r && before q r}) : {u : unit | sorted [ p; q; r ] === [ p; q; r ]} =
  let none : item list = [] in let no : item list list = [] in let l1 = [ r ] in let l2 = q :: l1 in let l3 = p :: l2 in let kp = [ p ] in let kq = [ q ] in let pq = p :: kq in
  sorted_def l3; single_def l3; single_def l2; single_def l1; single_def none; let m1 = [ l1 ] in let m2 = kq :: m1 in let m3 = kp :: m2 in
  merged_in_def 24Z m3; merged_by_two_def m3; merged_by_two_def m1; merged_def kp kq; merged_def none kq;
  let n2 = pq :: m1 in merged_in_def 23Z n2; merged_by_two_def n2; merged_by_two_def no; merged_def pq l1; merged_def kq l1; merged_def none l1; one_list_left 22Z l3

(* {1 The square between (0, 0) and (2, 2)} *)

let[@def] a_square (u : unit) : outline = [ [ [ { x = 0Z; y = 0Z }; { x = 2Z; y = 0Z }; { x = 2Z; y = 2Z }; { x = 0Z; y = 2Z } ] ] ]
(* Its sides that are not level: the eastern one goes north, and the western one south. *)
let[@def] east (u : unit) : side = { low = 0Z; high = 2Z; cut = 4Z; lean = 0Z; rise = 2Z; of_part = 0Z; of_ring = 0Z; climbs = 1Z; weight = 1Z }
let[@def] west (u : unit) : side = { low = 0Z; high = 2Z; cut = 0Z; lean = 0Z; rise = 2Z; of_part = 0Z; of_ring = 0Z; climbs = -1Z; weight = 1Z }
let (sides_there @ total) (u : unit) : {u : unit | outline_sides 0Z 1Z (a_square ()) [] === [ east (); west () ]} =
  let a = { x = 0Z; y = 0Z } in let b = { x = 2Z; y = 0Z } in let c = { x = 2Z; y = 2Z } in let d = { x = 0Z; y = 2Z } in
  let l3 = [ d ] in let l2 = c :: l3 in let l1 = b :: l2 in let r = a :: l1 in let g = [ r ] in let o = [ g ] in let none : side list = [] in a_square_def (); east_def (); west_def ();
  let e4 = { a = d; b = a } in let e3 = { a = c; b = d } in let e2 = { a = b; b = c } in let e1 = { a; b } in
  let k0 : edge list = [] in let k4 = [ e4 ] in let k3 = e3 :: k4 in let k2 = e2 :: k3 in let k1 = e1 :: k2 in
  outline_sides_def 0Z 1Z o none; outline_sides_def 1Z 1Z [] none; part_sides_def 0Z 0Z g none; part_sides_def 0Z 1Z [] none;
  ring_edges_def r; path_def a a l1; path_def a b l2; path_def a c l3; path_def a d [];
  direction_def r; circling_def k1; circling_def k2; circling_def k3; circling_def k4; circling_def k0;
  sides_of_def 0Z 0Z 1Z k1 none; sides_of_def 0Z 0Z 1Z k2 none; sides_of_def 0Z 0Z 1Z k3 none; sides_of_def 0Z 0Z 1Z k4 none; sides_of_def 0Z 0Z 1Z k0 none;
  upright_def 0Z 0Z 1Z 1Z b c; upright_def 0Z 0Z 1Z (-1Z) a d

(* {2 The walls}  Between the heights 0 and 2 there are both sides, and between 2 and 3 there is none. *)
let (h0 @ total) (u : unit) : {h : item | h === height 0Z 1Z} = height_def 0Z 1Z; nowhere_def (); { above = 0Z; below = 1Z; of_ = nowhere () }
let (h2 @ total) (u : unit) : {h : item | h === height 2Z 1Z} = height_def 2Z 1Z; { above = 2Z; below = 1Z; of_ = nowhere () }
let (h3 @ total) (u : unit) : {h : item | h === height 3Z 1Z} = height_def 3Z 1Z; { above = 3Z; below = 1Z; of_ = nowhere () }
let (inside_first @ total) (fill : fill) : {u : unit | let s = pass (start ()) (east ()) in is_in fill s && not (is_in fill (pass s (west ())))} =
  let s0 = start () in let e = east () in let w = west () in let s = pass s0 e in let z = pass s w in let n0 : t list = [] in let w0 : wound list = [] in
  east_def (); west_def (); start_def (); pass_def s0 e; pass_def s w; has_number_def n0 0Z; turns_of_def w0 0Z 0Z; without_ring_def w0 0Z 0Z;
  has_number_def [ 0Z ] 0Z; without_def [ 0Z ] 0Z; without_def n0 0Z; let one = [ { p = 0Z; r = 0Z; k = 1Z } ] in turns_of_def one 0Z 0Z; without_ring_def one 0Z 0Z;
  is_in_def fill s; is_in_def fill z; one_of_first_def [ 0Z ]; one_of_first_def n0; one_round_def one one; one_round_def w0 w0; hole_wound_def one one 0Z; hole_wound_def one w0 0Z
let[@def] east_wall (u : unit) : wall = { along = east (); north = true }
let[@def] west_wall (u : unit) : wall = { along = west (); north = false }
let (two_walls @ total) (fill : fill) : {u : unit | (row_of fill [ east (); west () ] (h0 ()) (h2 ())).walls === [ east_wall (); west_wall () ]} =
  let e = east () in let w = west () in let a = h0 () in let b = h2 () in let l1 = [ w ] in let l = e :: l1 in let none : side list = [] in
  east_def (); west_def (); east_wall_def (); west_wall_def (); height_def 0Z 1Z; height_def 2Z 1Z; row_of_def fill l a b; at_height_def 2Z 2Z l; at_height_def 2Z 2Z l1; at_height_def 2Z 2Z none;
  let i = { above = -8Z; below = 2Z; of_ = e } in let j = { above = 0Z; below = 2Z; of_ = w } in before_def i j; before_def j i; sorted_two i j;
  let k1 = [ j ] in let k = i :: k1 in let s = start () in let t1 = pass s e in let t2 = pass t1 w in let no : item list = [] in
  inside_first fill; walls_of_def fill s false k; walls_of_def fill t1 true k1; walls_of_def fill t2 false no; differ_def true false; differ_def false true
let (no_wall @ total) (fill : fill) : {u : unit | (row_of fill [ east (); west () ] (h2 ()) (h3 ())).walls === []} =
  let e = east () in let w = west () in let a = h2 () in let b = h3 () in let l1 = [ w ] in let l = e :: l1 in let none : side list = [] in
  east_def (); west_def (); height_def 2Z 1Z; height_def 3Z 1Z; row_of_def fill l a b; at_height_def 5Z 2Z l; at_height_def 5Z 2Z l1; at_height_def 5Z 2Z none; sorted_none ();
  let no : item list = [] in walls_of_def fill (start ()) false no
let (rows_there @ total) (fill : fill) : {u : unit | let l = [ east (); west () ] in all_rows fill l 3Z 0Z 2Z === [ row_of fill l (h0 ()) (h2 ()); row_of fill l (h2 ()) (h3 ()) ]} =
  let e = east () in let w = west () in let a = h0 () in let b = h2 () in let c = h3 () in let l1 = [ w ] in let l = e :: l1 in let none : side list = [] in let no : row list = [] in
  east_def (); west_def (); height_def 0Z 1Z; height_def 2Z 1Z; height_def 3Z 1Z; all_rows_def fill l 3Z 0Z 2Z; all_rows_def fill l 3Z 3Z 2Z; strip_rows_def fill l 0Z 3Z no;
  passing_def 0Z 3Z l; passing_def 0Z 3Z l1; passing_def 0Z 3Z none;
  let k1 = [ c ] in crossings_def 0Z 3Z l k1; crossings_def 0Z 3Z l1 k1; crossings_def 0Z 3Z none k1; crossings_of_def 0Z 3Z w none k1; crossings_of_def 0Z 3Z e l1 k1; crossings_of_def 0Z 3Z e none k1; crossing_def 0Z 3Z e w k1;
  let k2 = b :: k1 in let k3 = b :: k2 in side_ends_def 0Z 3Z l k1; side_ends_def 0Z 3Z l1 k1; side_ends_def 0Z 3Z none k1;
  inner_def 0Z 3Z 2Z k1; inner_def 0Z 3Z 0Z k2; inner_def 0Z 3Z 2Z k2; inner_def 0Z 3Z 0Z k3;
  before_def b b; before_def b c; before_def b a; before_def c b; sorted_three b b c;
  let nil : item list = [] in rows_at_def fill l a k3 no; rows_at_def fill l b k2 no; rows_at_def fill l b k1 no; rows_at_def fill l c nil no
(* {2 The pieces} *)
let (border_there @ total) (fill : fill) : {u : unit | border fill (a_square ()) === [ Level (h0 (), west (), east ()); Slanted ({ wall = east_wall (); from = h0 () }, h2 ()); Level (h2 (), east (), west ()); Slanted ({ wall = west_wall (); from = h0 () }, h2 ()) ]} =
  let e = east () in let w = west () in let a = h0 () in let b = h2 () in let c = h3 () in let l1 = [ w ] in let l = e :: l1 in let none : side list = [] in
  let we = east_wall () in let ww = west_wall () in let o = a_square () in
  sides_there (); border_def fill o; lowest_def 0Z l1; lowest_def 0Z none; highest_def 2Z l1; highest_def 2Z none; east_def (); west_def (); east_wall_def (); west_wall_def ();
  least_def 0Z 0Z; most_def 2Z 2Z; passing_def 0Z 2Z l; passing_def 0Z 2Z l1; passing_def 0Z 2Z none; strip_height_def l 0Z 2Z; count_def l; count_def l1; count_def none; least_def 0Z 1000Z;
  rows_there fill; two_walls fill; no_wall fill; let r1 = row_of fill l a b in let r2 = row_of fill l b c in row_of_def fill l a b; row_of_def fill l b c;
  height_def 0Z 1Z; height_def 2Z 1Z; height_def 3Z 1Z;
  let no : opened list = [] in let nw : wall list = [] in let np : piece list = [] in let rows1 = [ r2 ] in let rows = r1 :: rows1 in let nr : row list = [] in
  let oe = { wall = we; from = a } in let ow = { wall = ww; from = a } in let k1 = [ ow ] in let k = oe :: k1 in let v1 = [ ww ] in let v = we :: v1 in
  pieces_from_def a no rows; pieces_from_def b k rows1; pieces_from_def c no nr;
  meet_at_def a false false None no v; meet_at_def a true false (Some e) no v1; meet_at_def a false false (Some w) no nw;
  meet_at_def b false false None k nw; meet_at_def b false true (Some e) k1 nw; meet_at_def b false false (Some w) no nw; meet_at_def c false false None no nw;
  differ_def false false; differ_def true false; differ_def false true; is_west_def w e a; is_west_def w e b; place_def w a; place_def e a; place_def w b; place_def e b;
  let p1 = Level (a, w, e) in let p2 = Slanted (oe, b) in let p3 = Level (b, e, w) in let p4 = Slanted (ow, b) in
  let q4 = [ p4 ] in let q3 = p3 :: q4 in let q2 = p2 :: q3 in let q1 = [ p1 ] in
  across_def a false false None e q1; across_def a true false (Some e) w np; across_def b false false None e q2; across_def b false true (Some e) w q4;
  pieces_and_def q1 q2; pieces_and_def np q2; pieces_and_def q2 np; pieces_and_def q3 np; pieces_and_def q4 np; pieces_and_def np np

(* {1 Its corner (2, 2)} *)

let[@def] far_corner (u : unit) : location = { Sort_laws.x_ = 2Z; y_ = 2Z; n_ = 1Z }
let (two_ends @ total) (fill : fill) : {u : unit | total Ends (far_corner ()) (border fill (a_square ())) = 2Z} =
  let e = east () in let w = west () in let a = h0 () in let b = h2 () in let v = far_corner () in let oe = { wall = east_wall (); from = a } in let ow = { wall = west_wall (); from = a } in
  border_there fill; far_corner_def (); east_def (); west_def (); east_wall_def (); west_wall_def (); height_def 0Z 1Z; height_def 2Z 1Z;
  let p1 = Level (a, w, e) in let p2 = Slanted (oe, b) in let p3 = Level (b, e, w) in let p4 = Slanted (ow, b) in
  let q0 : piece list = [] in let q4 = [ p4 ] in let q3 = p3 :: q4 in let q2 = p2 :: q3 in let q1 = p1 :: q2 in
  total_def Ends v q1; total_def Ends v q2; total_def Ends v q3; total_def Ends v q4; total_def Ends v q0; measure_def Ends v p1; measure_def Ends v p2; measure_def Ends v p3; measure_def Ends v p4;
  level_def a v; level_def b v; beneath_def b v; is_corner_def e b v; is_corner_def w b v; Sort_laws.on_line_of_def e v; Sort_laws.on_line_of_def w v;
  Sort_laws.west_of_side_def e v; Sort_laws.west_of_side_def w v; Sort_laws.east_of_side_def e v; Sort_laws.east_of_side_def w v
let (one_and_one @ total) (fill : fill) : {u : unit | let l = repaired fill (a_square ()) in begin_at l (far_corner ()) = 1Z && end_at l (far_corner ()) = 1Z} =
  let o = a_square () in let v = far_corner () in let b = border fill o in let k = arrows_of b in let d = Edge_laws.north () in Arrow_laws.is_way_def d; two_ends fill; Edge_laws.begin_and_end fill o v; repaired_def fill o; Border_laws.border_sound fill o;
  Edge_laws.pieces_told b v d; Edge_laws.order_told Edge_laws.Beginning v k; Edge_laws.order_told Edge_laws.Ending v k; Edge_laws.counted (repaired fill o) v
(* The number of an edge that ends at the point. *)
let rec (ender @ total) (l : arrow list) (w : {w : location | 0Z < end_at l w}) : {i : t | 0Z <= i && (match edge_at l i with None -> false | Some a -> ends_at a w)} =
  ghost_ (end_at_def l w); match l with
  | [] -> 0Z
  | a :: r -> if ends_at a w then (ghost_ (edge_at_def l 0Z); 0Z) else let i = ender r w in ghost_ (edge_at_def l (i + 1Z)); i + 1Z
