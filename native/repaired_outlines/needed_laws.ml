(* The four conditions can be met, and each is needed: lists of edges whose corners are whole numbers. *)
open Bigint
open In_shapes
open Shape_spec
open Point_laws
open Edge_spec
open Edge_plain
open Near_laws
open Alike_laws
open Scale_laws
open One_spec

(* {1 Edges between whole corners} *)

let[@def transparent] whole (n : t) : Area_spec.fraction = { Area_spec.n = n; d = 1Z }
(* An edge from (a, b) to (c, d). *)
let[@def transparent] edge (a : t) (b : t) (c : t) (d : t) : arrow = { from_ = { px = whole a; py = whole b }; to_ = { px = whole c; py = whole d } }
let[@def transparent] line (a : t) (b : t) (c : t) (d : t) : edge = { a = { x = a; y = b }; b = { x = c; y = d } }
(* What such an edge does at a point, with numbers that stand beside [n_] only. *)
let (edge_told @ total) (a : t) (b : t) (c : t) (d : t) (w : location) :
    {u : unit | let g = edge a b c d in let e = line a b c d in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let n = w.Sort_laws.n_ in
      turn_at g w = turn e n x y && has_point g w === on e n x y && begins_at g w === (x = n * a && y = n * b) && ends_at g w === (x = n * c && y = n * d)} =
  let g = edge a b c d in below_def g; spot_of_def g.from_; spot_of_def g.to_; whole_of_def 1Z; one_arrow g 1Z w.Sort_laws.n_ w.Sort_laws.x_ w.Sort_laws.y_ w
let (beside_told @ total) (a : t) (b : t) (c : t) (d : t) (n : t) (x : t) (y : t) : {u : unit | beside (line a b c d) n x y = (c - a) * (y - n * b) - (d - b) * (x - n * a)} = beside_def (line a b c d) n x y
let (by_side @ total) (e : Shape_spec.edge) (n : t) (x : t) (y : t) (v : {v : t | v = beside e n x y}) :
    {u : unit | turn e n x y = (if n * e.a.y <= y && y < n * e.b.y && 0Z < v then 1Z else if n * e.b.y <= y && y < n * e.a.y && v < 0Z then -1Z else 0Z) && on e n x y === (v = 0Z && amid (n * e.a.x) (n * e.b.x) x && amid (n * e.a.y) (n * e.b.y) y)} =
  turn_def e n x y; on_def e n x y
let (line_told @ total) (a : t) (b : t) (c : t) (d : t) (n : t) (x : t) (y : t) :
    {u : unit | let e = line a b c d in let v = (c - a) * (y - n * b) - (d - b) * (x - n * a) in
      turn e n x y = (if n * b <= y && y < n * d && 0Z < v then 1Z else if n * d <= y && y < n * b && v < 0Z then -1Z else 0Z) && on e n x y === (v = 0Z && amid (n * a) (n * c) x && amid (n * b) (n * d) y)} =
  beside_told a b c d n x y; by_side (line a b c d) n x y ((c - a) * (y - n * b) - (d - b) * (x - n * a))

(* {1 The points of an outline}  The edges of an outline taken [n] times, against those of the outline. *)

let[@def] rec odd_of (l : Shape_spec.edge list) (n : t) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> differ (turn e n x y <> 0Z) (odd_of rest n x y)
let (turn_times @ total) (n : {n : t | 0Z < n}) (x : t) (y : t) (p : corner) (q : corner) : {u : unit | let f = { a = corner_times n p; b = corner_times n q } in let v = turn { a = p; b = q } n x y in crosses f x y === (v <> 0Z) && (if crosses f x y then climb f else 0Z) = v} =
  let e = { a = p; b = q } in let f = { a = corner_times n p; b = corner_times n q } in crosses_def f x y; climb_def f; turn_def e n x y; left_def f x y; beside_def e n x y;
  let v = wide e in let h = high e in let i = x - n * p.x in let j = y - n * p.y in less_times n q.x p.x; less_times n q.y p.y; side_told n v h i j (f.b.x - f.a.x) (f.b.y - f.a.y) (x - f.a.x) (y - f.a.y);
  product n (v * j - h * i)
let rec (path_told @ total) (n : {n : t | 0Z < n}) (x : t) (y : t) (first : corner) (from : corner) (later : ring) :
    {u : unit | let k = path (corner_times n first) (corner_times n from) (ring_times n later) in let l = path first from later in odd_crossed k x y === odd_of l n x y && turns k x y = turns_of l n x y} =
  let f = corner_times n first in let g = corner_times n from in let r = ring_times n later in let k = path f g r in let l = path first from later in path_def f g r; path_def first from later; ring_times_def n later;
  odd_crossed_def k x y; odd_of_def l n x y; turns_def k x y; turns_of_def l n x y; odd_crossed_def [] x y; odd_of_def [] n x y; turns_def [] x y; turns_of_def [] n x y;
  match later with [] -> turn_times n x y from first | c :: rest -> turn_times n x y from c; path_told n x y first c rest
let (ring_told @ total) (n : {n : t | 0Z < n}) (x : t) (y : t) (r : ring) : {u : unit | let k = ring_edges (ring_times n r) in let l = ring_edges r in odd_crossed k x y === odd_of l n x y && turns k x y = turns_of l n x y} =
  ring_times_def n r; ring_edges_def r; ring_edges_def (ring_times n r); odd_crossed_def [] x y; odd_of_def [] n x y; turns_def [] x y; turns_of_def [] n x y; match r with [] -> () | c :: rest -> path_told n x y c c rest
(* A ring of four corners. *)
let (four_told @ total) (p : corner) (q : corner) (r : corner) (s : corner) (n : t) (x : t) (y : t) :
    {u : unit | let l = ring_edges [ p; q; r; s ] in let v = turn { a = p; b = q } n x y in let w = turn { a = q; b = r } n x y in let z = turn { a = r; b = s } n x y in let k = turn { a = s; b = p } n x y in
      turns_of l n x y = v + w + z + k && odd_of l n x y === differ (v <> 0Z) (differ (w <> 0Z) (differ (z <> 0Z) (k <> 0Z)))} =
  let k = { a = s; b = p } in let z = { a = r; b = s } in let w = { a = q; b = r } in let v = { a = p; b = q } in
  ring_edges_def [ p; q; r; s ]; path_def p p [ q; r; s ]; path_def p q [ r; s ]; path_def p r [ s ]; path_def p s [];
  turns_of_def [ v; w; z; k ] n x y; turns_of_def [ w; z; k ] n x y; turns_of_def [ z; k ] n x y; turns_of_def [ k ] n x y; turns_of_def [] n x y;
  odd_of_def [ v; w; z; k ] n x y; odd_of_def [ w; z; k ] n x y; odd_of_def [ z; k ] n x y; odd_of_def [ k ] n x y; odd_of_def [] n x y

(* {1 A square of 2 by 2} *)

let[@def transparent] at_ (x : t) (y : t) : corner = { x; y }
let[@def transparent] a_square (_ : unit) : outline = [ [ [ at_ 0Z 0Z; at_ 2Z 0Z; at_ 2Z 2Z; at_ 0Z 2Z ] ] ]
let (in_a_square @ total) (w : location) : {u : unit | let n = w.Sort_laws.n_ in is_in_shape Odd (a_square ()) w === (0Z <= w.Sort_laws.y_ && w.Sort_laws.y_ < 2Z * n && 0Z <= w.Sort_laws.x_ && w.Sort_laws.x_ < 2Z * n)} =
  let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let o = a_square () in let r = [ at_ 0Z 0Z; at_ 2Z 0Z; at_ 2Z 2Z; at_ 0Z 2Z ] in let p = [ r ] in let s = ring_times n r in
  is_in_shape_def Odd o w; outline_times_def n o; outline_times_def n []; part_times_def n p; part_times_def n []; is_filled_def Odd (outline_times n o) x y; let q = part_times n p in in_outline_def [ q ] x y; in_outline_def [] x y; in_part_def [ s ] x y; in_part_def [] x y;
  ring_told n x y r; four_told (at_ 0Z 0Z) (at_ 2Z 0Z) (at_ 2Z 2Z) (at_ 0Z 2Z) n x y; line_told 0Z 0Z 2Z 0Z n x y; line_told 2Z 0Z 2Z 2Z n x y; line_told 2Z 2Z 0Z 2Z n x y; line_told 0Z 2Z 0Z 0Z n x y

(* {1 Lists of edges between whole corners}  One edge in front of a list, at a point: what its numbers say. *)

(* The point is on the edge from (a, b) to (c, d); it is one of its ends. *)
let[@def transparent] on_line (e : Shape_spec.edge) (w : location) : bool = let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in
  (e.b.x - e.a.x) * (y - n * e.a.y) - (e.b.y - e.a.y) * (x - n * e.a.x) = 0Z && amid (n * e.a.x) (n * e.b.x) x && amid (n * e.a.y) (n * e.b.y) y
let[@def transparent] is_at (c : corner) (w : location) : bool = w.Sort_laws.x_ = w.Sort_laws.n_ * c.x && w.Sort_laws.y_ = w.Sort_laws.n_ * c.y
let[@def transparent] arrow_along (e : Shape_spec.edge) : arrow = edge e.a.x e.a.y e.b.x e.b.y
let (in_front @ total) (e : Shape_spec.edge) (rest : arrow list) (w : location) (i : t) :
    {u : unit | let a = arrow_along e in let l = a :: rest in let n = w.Sort_laws.n_ in edge_at l i === (if i = 0Z then Some a else edge_at rest (i - 1Z))
      && turns_at l w = turn e n w.Sort_laws.x_ w.Sort_laws.y_ + turns_at rest w && begin_at l w = counted_if (is_at e.a w) + begin_at rest w && end_at l w = counted_if (is_at e.b w) + end_at rest w
      && begins_at a w === is_at e.a w && ends_at a w === is_at e.b w && has_point a w === on_line e w} =
  let a = arrow_along e in let l = a :: rest in edge_at_def l i; turns_at_def l w; begin_at_def l w; end_at_def l w; edge_told e.a.x e.a.y e.b.x e.b.y w; line_told e.a.x e.a.y e.b.x e.b.y w.Sort_laws.n_ w.Sort_laws.x_ w.Sort_laws.y_
let (nothing_there @ total) (w : location) (i : t) : {u : unit | let l : arrow list = [] in edge_at l i === None && turns_at l w = 0Z && begin_at l w = 0Z && end_at l w = 0Z} = let l : arrow list = [] in edge_at_def l i; turns_at_def l w; begin_at_def l w; end_at_def l w

let[@def transparent] square_edges (u : unit) : arrow list = [ edge 0Z 0Z 2Z 0Z; edge 2Z 0Z 2Z 2Z; edge 0Z 2Z 0Z 0Z; edge 2Z 2Z 0Z 2Z ]
let (square_seen @ total) (w : location) (i : t) :
    {u : unit | let l = square_edges () in let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let e1 = line 0Z 0Z 2Z 0Z in let e2 = line 2Z 0Z 2Z 2Z in let e3 = line 0Z 2Z 0Z 0Z in let e4 = line 2Z 2Z 0Z 2Z in
      edge_at l i === (if i = 0Z then Some (arrow_along e1) else if i = 1Z then Some (arrow_along e2) else if i = 2Z then Some (arrow_along e3) else if i = 3Z then Some (arrow_along e4) else None)
      && turns_at l w = turn e1 n x y + turn e2 n x y + turn e3 n x y + turn e4 n x y
      && begin_at l w = counted_if (is_at e1.a w) + counted_if (is_at e2.a w) + counted_if (is_at e3.a w) + counted_if (is_at e4.a w)
      && end_at l w = counted_if (is_at e1.b w) + counted_if (is_at e2.b w) + counted_if (is_at e3.b w) + counted_if (is_at e4.b w)} =
  let l4 = [ edge 2Z 2Z 0Z 2Z ] in let l3 = edge 0Z 2Z 0Z 0Z :: l4 in let l2 = edge 2Z 0Z 2Z 2Z :: l3 in
  in_front (line 0Z 0Z 2Z 0Z) l2 w i; in_front (line 2Z 0Z 2Z 2Z) l3 w (i - 1Z); in_front (line 0Z 2Z 0Z 0Z) l4 w (i - 2Z); in_front (line 2Z 2Z 0Z 2Z) [] w (i - 3Z); nothing_there w (i - 4Z)
let[@def transparent] by_numbers (e : Shape_spec.edge) (w : location) : bool = let a = arrow_along e in not (differ (begins_at a w) (is_at e.a w)) && not (differ (ends_at a w) (is_at e.b w)) && not (differ (has_point a w) (on_line e w))
let (one_seen @ total) (e : Shape_spec.edge) (w : location) : {u : unit | by_numbers e w} = in_front e [] w 0Z
let (direction_told @ total) (e : Shape_spec.edge) (f : Shape_spec.edge) : {u : unit | let a = arrow_along e in let b = arrow_along f in one_direction a b === ((e.b.x - e.a.x) * (f.b.y - f.a.y) = (e.b.y - e.a.y) * (f.b.x - f.a.x))} =
  let a = arrow_along e in let b = arrow_along f in spot_of_def a.from_; spot_of_def a.to_; spot_of_def b.from_; spot_of_def b.to_; whole_of_def 1Z; One_laws.one_line_word a b 1Z 1Z e f
let (lowest_told @ total) (n : t) : {u : unit | is_lowest (whole n)} =
  is_lowest_def (whole n); let m = if n < 0Z then 0Z - n else n in Area_spec.divisor_def m 1Z; let r = m mod 1Z in let _ : {u : unit | r = 0Z} = () in Area_spec.divisor_def 1Z r

let (square_parts @ total) (w : location) : {u : unit | by_numbers (line 0Z 0Z 2Z 0Z) w && by_numbers (line 2Z 0Z 2Z 2Z) w && by_numbers (line 0Z 2Z 0Z 0Z) w && by_numbers (line 2Z 2Z 0Z 2Z) w} =
  one_seen (line 0Z 0Z 2Z 0Z) w; one_seen (line 2Z 0Z 2Z 2Z) w; one_seen (line 0Z 2Z 0Z 0Z) w; one_seen (line 2Z 2Z 0Z 2Z) w
let (square_turns_told @ total) (w : {w : location | not (on_outline (a_square ()) w) && have_point (square_edges ()) w = 0Z}) : {u : unit | turns_at (square_edges ()) w = counted_if (is_in_shape Odd (a_square ()) w)} =
  square_seen w 0Z; in_a_square w; let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in line_told 0Z 0Z 2Z 0Z n x y; line_told 2Z 0Z 2Z 2Z n x y; line_told 2Z 2Z 0Z 2Z n x y; line_told 0Z 2Z 0Z 0Z n x y
let (square_begin_and_end @ total) (w : location) : {u : unit | begin_at (square_edges ()) w = end_at (square_edges ()) w} =
  square_seen w 0Z
let (square_two_apart @ total) (w : location) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at (square_edges ()) i === Some a && has_point a w}) (b : {b : arrow | edge_at (square_edges ()) j === Some b && has_point b w}) : {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)} =
  square_seen w i; square_seen w j; square_parts w
let (square_has_length @ total) (w : location) (i : t) (a : {a : arrow | edge_at (square_edges ()) i === Some a}) : {u : unit | not (begins_at a w && ends_at a w)} =
  square_seen w i; square_parts w
let (square_bent @ total) (w : {w : location | begin_at (square_edges ()) w = 1Z && end_at (square_edges ()) w = 1Z}) (i : t) (j : t) (a : {a : arrow | edge_at (square_edges ()) i === Some a && ends_at a w}) (b : {b : arrow | edge_at (square_edges ()) j === Some b && begins_at b w}) : {u : unit | not (one_direction a b)} =
  square_seen w i; square_seen w j; square_parts w; let e1 = line 0Z 0Z 2Z 0Z in let e2 = line 2Z 0Z 2Z 2Z in let e3 = line 0Z 2Z 0Z 0Z in let e4 = line 2Z 2Z 0Z 2Z in
      direction_told e1 e2; direction_told e2 e4; direction_told e4 e3; direction_told e3 e1

(* {1 A figure of eight}  One ring that crosses itself at (1, 1). *)

let[@def transparent] an_eight (u : unit) : outline = [ [ [ at_ 0Z 0Z; at_ 2Z 2Z; at_ 2Z 0Z; at_ 0Z 2Z ] ] ]
let (in_an_eight @ total) (w : location) : {u : unit | let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in is_in_shape Odd (an_eight ()) w === (differ (turn (line 0Z 0Z 2Z 2Z) n x y <> 0Z) (differ (turn (line 2Z 2Z 2Z 0Z) n x y <> 0Z) (differ (turn (line 2Z 0Z 0Z 2Z) n x y <> 0Z) (turn (line 0Z 2Z 0Z 0Z) n x y <> 0Z))))} =
  let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let o = an_eight () in let r = [ at_ 0Z 0Z; at_ 2Z 2Z; at_ 2Z 0Z; at_ 0Z 2Z ] in let p = [ r ] in let s = ring_times n r in
  is_in_shape_def Odd o w; outline_times_def n o; outline_times_def n []; part_times_def n p; part_times_def n []; is_filled_def Odd (outline_times n o) x y; let q = part_times n p in in_outline_def [ q ] x y; in_outline_def [] x y; in_part_def [ s ] x y; in_part_def [] x y;
  ring_told n x y r; four_told (at_ 0Z 0Z) (at_ 2Z 2Z) (at_ 2Z 0Z) (at_ 0Z 2Z) n x y

(* Its edges. *)
let[@def transparent] eight_edges (u : unit) : arrow list = [ edge 0Z 0Z 1Z 1Z; edge 2Z 0Z 2Z 2Z; edge 1Z 1Z 2Z 0Z; edge 1Z 1Z 0Z 2Z; edge 0Z 2Z 0Z 0Z; edge 2Z 2Z 1Z 1Z ]
let (eight_seen @ total) (w : location) (i : t) :
    {u : unit | let l = eight_edges () in let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let e1 = line 0Z 0Z 1Z 1Z in let e2 = line 2Z 0Z 2Z 2Z in let e3 = line 1Z 1Z 2Z 0Z in let e4 = line 1Z 1Z 0Z 2Z in let e5 = line 0Z 2Z 0Z 0Z in let e6 = line 2Z 2Z 1Z 1Z in
      edge_at l i === (if i = 0Z then Some (edge 0Z 0Z 1Z 1Z) else if i = 1Z then Some (edge 2Z 0Z 2Z 2Z) else if i = 2Z then Some (edge 1Z 1Z 2Z 0Z) else if i = 3Z then Some (edge 1Z 1Z 0Z 2Z) else if i = 4Z then Some (edge 0Z 2Z 0Z 0Z) else if i = 5Z then Some (edge 2Z 2Z 1Z 1Z) else None)
      && turns_at l w = turn e1 n x y + turn e2 n x y + turn e3 n x y + turn e4 n x y + turn e5 n x y + turn e6 n x y
      && begin_at l w = counted_if (is_at e1.a w) + counted_if (is_at e2.a w) + counted_if (is_at e3.a w) + counted_if (is_at e4.a w) + counted_if (is_at e5.a w) + counted_if (is_at e6.a w)
      && end_at l w = counted_if (is_at e1.b w) + counted_if (is_at e2.b w) + counted_if (is_at e3.b w) + counted_if (is_at e4.b w) + counted_if (is_at e5.b w) + counted_if (is_at e6.b w)} =
  let l6 = edge 2Z 2Z 1Z 1Z :: [] in let l5 = edge 0Z 2Z 0Z 0Z :: l6 in let l4 = edge 1Z 1Z 0Z 2Z :: l5 in let l3 = edge 1Z 1Z 2Z 0Z :: l4 in let l2 = edge 2Z 0Z 2Z 2Z :: l3 in
  in_front (line 0Z 0Z 1Z 1Z) l2 w (i - 0Z); in_front (line 2Z 0Z 2Z 2Z) l3 w (i - 1Z); in_front (line 1Z 1Z 2Z 0Z) l4 w (i - 2Z); in_front (line 1Z 1Z 0Z 2Z) l5 w (i - 3Z); in_front (line 0Z 2Z 0Z 0Z) l6 w (i - 4Z); in_front (line 2Z 2Z 1Z 1Z) [] w (i - 5Z); nothing_there w (i - 6Z)
let (eight_parts @ total) (w : location) : {u : unit | by_numbers (line 0Z 0Z 1Z 1Z) w && by_numbers (line 2Z 0Z 2Z 2Z) w && by_numbers (line 1Z 1Z 2Z 0Z) w && by_numbers (line 1Z 1Z 0Z 2Z) w && by_numbers (line 0Z 2Z 0Z 0Z) w && by_numbers (line 2Z 2Z 1Z 1Z) w} =
  one_seen (line 0Z 0Z 1Z 1Z) w; one_seen (line 2Z 0Z 2Z 2Z) w; one_seen (line 1Z 1Z 2Z 0Z) w; one_seen (line 1Z 1Z 0Z 2Z) w; one_seen (line 0Z 2Z 0Z 0Z) w; one_seen (line 2Z 2Z 1Z 1Z) w
let (eight_turns_told @ total) (w : {w : location | not (on_outline (an_eight ()) w) && have_point (eight_edges ()) w = 0Z}) : {u : unit | turns_at (eight_edges ()) w = counted_if (is_in_shape Odd (an_eight ()) w)} =
  eight_seen w 0Z; in_an_eight w; let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in
      line_told 0Z 0Z 1Z 1Z n x y; line_told 2Z 0Z 2Z 2Z n x y; line_told 1Z 1Z 2Z 0Z n x y; line_told 1Z 1Z 0Z 2Z n x y; line_told 0Z 2Z 0Z 0Z n x y; line_told 2Z 2Z 1Z 1Z n x y; line_told 0Z 0Z 2Z 2Z n x y; line_told 2Z 2Z 2Z 0Z n x y; line_told 2Z 0Z 0Z 2Z n x y; line_told 0Z 2Z 0Z 0Z n x y
let (eight_begin_and_end @ total) (w : location) : {u : unit | begin_at (eight_edges ()) w = end_at (eight_edges ()) w} =
  eight_seen w 0Z
let (eight_two_apart @ total) (w : location) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at (eight_edges ()) i === Some a && has_point a w}) (b : {b : arrow | edge_at (eight_edges ()) j === Some b && has_point b w}) : {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)} =
  eight_seen w i; eight_seen w j; eight_parts w
let (eight_has_length @ total) (w : location) (i : t) (a : {a : arrow | edge_at (eight_edges ()) i === Some a}) : {u : unit | not (begins_at a w && ends_at a w)} =
  eight_seen w i; eight_parts w
let (eight_bent @ total) (w : {w : location | begin_at (eight_edges ()) w = 1Z && end_at (eight_edges ()) w = 1Z}) (i : t) (j : t) (a : {a : arrow | edge_at (eight_edges ()) i === Some a && ends_at a w}) (b : {b : arrow | edge_at (eight_edges ()) j === Some b && begins_at b w}) : {u : unit | not (one_direction a b)} =
  eight_seen w i; eight_seen w j; eight_parts w;
      direction_told (line 0Z 0Z 1Z 1Z) (line 1Z 1Z 2Z 0Z); direction_told (line 0Z 0Z 1Z 1Z) (line 1Z 1Z 0Z 2Z); direction_told (line 2Z 0Z 2Z 2Z) (line 2Z 2Z 1Z 1Z); direction_told (line 1Z 1Z 2Z 0Z) (line 2Z 0Z 2Z 2Z); direction_told (line 1Z 1Z 0Z 2Z) (line 0Z 2Z 0Z 0Z); direction_told (line 0Z 2Z 0Z 0Z) (line 0Z 0Z 1Z 1Z); direction_told (line 2Z 2Z 1Z 1Z) (line 1Z 1Z 2Z 0Z); direction_told (line 2Z 2Z 1Z 1Z) (line 1Z 1Z 0Z 2Z)

(* {1 A square of 3 by 3 with a hole of 1 by 1} *)

let[@def transparent] with_hole (u : unit) : outline = [ [ [ at_ 0Z 0Z; at_ 3Z 0Z; at_ 3Z 3Z; at_ 0Z 3Z ]; [ at_ 1Z 1Z; at_ 2Z 1Z; at_ 2Z 2Z; at_ 1Z 2Z ] ] ]
let (run_left @ total) (p : corner) (q : corner) (r : corner) (s : corner) : {u : unit | direction [ p; q; r; s ] = (if 0Z < (p.x * q.y - q.x * p.y) + (q.x * r.y - r.x * q.y) + (r.x * s.y - s.x * r.y) + (s.x * p.y - p.x * s.y) then 1Z else -1Z)} =
  let k = { a = s; b = p } in let z = { a = r; b = s } in let w = { a = q; b = r } in let v = { a = p; b = q } in direction_def [ p; q; r; s ];
  ring_edges_def [ p; q; r; s ]; path_def p p [ q; r; s ]; path_def p q [ r; s ]; path_def p r [ s ]; path_def p s [];
  circling_def [ v; w; z; k ]; circling_def [ w; z; k ]; circling_def [ z; k ]; circling_def [ k ]; circling_def []
let (in_with_hole @ total) (fill : fill) (w : location) : {u : unit | let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in
    is_in_shape fill (with_hole ()) w === (0Z <= x && x < 3Z * n && 0Z <= y && y < 3Z * n && not (n <= x && x < 2Z * n && n <= y && y < 2Z * n))} =
  let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let o = with_hole () in let r = [ at_ 0Z 0Z; at_ 3Z 0Z; at_ 3Z 3Z; at_ 0Z 3Z ] in let h = [ at_ 1Z 1Z; at_ 2Z 1Z; at_ 2Z 2Z; at_ 1Z 2Z ] in let p = [ r; h ] in let s = ring_times n r in let g = ring_times n h in
  is_in_shape_def fill o w; outline_times_def n o; outline_times_def n []; part_times_def n p; part_times_def n [ h ]; part_times_def n []; let q = [ s; g ] in let m = [ q ] in is_filled_def fill m x y;
  in_outline_def m x y; in_outline_def [] x y; in_part_def q x y; in_part_def [ g ] x y; in_part_def [] x y;
  in_round_def m x y; in_round_def [] x y; still_def [ g ] x y; still_def [] x y; side_sum_def m x y; side_sum_def [] x y; holes_sum_def [ g ] x y; holes_sum_def [] x y;
  In_laws.ring_filled_told w r; In_laws.ring_filled_told w h; run_left (at_ 0Z 0Z) (at_ 3Z 0Z) (at_ 3Z 3Z) (at_ 0Z 3Z); run_left (at_ 1Z 1Z) (at_ 2Z 1Z) (at_ 2Z 2Z) (at_ 1Z 2Z);
  ring_told n x y r; ring_told n x y h; four_told (at_ 0Z 0Z) (at_ 3Z 0Z) (at_ 3Z 3Z) (at_ 0Z 3Z) n x y; four_told (at_ 1Z 1Z) (at_ 2Z 1Z) (at_ 2Z 2Z) (at_ 1Z 2Z) n x y;
  line_told 0Z 0Z 3Z 0Z n x y; line_told 3Z 0Z 3Z 3Z n x y; line_told 3Z 3Z 0Z 3Z n x y; line_told 0Z 3Z 0Z 0Z n x y; line_told 1Z 1Z 2Z 1Z n x y; line_told 2Z 1Z 2Z 2Z n x y; line_told 2Z 2Z 1Z 2Z n x y; line_told 1Z 2Z 1Z 1Z n x y

(* Its edges. *)
let[@def transparent] hole_edges (u : unit) : arrow list = [ edge 0Z 0Z 3Z 0Z; edge 3Z 0Z 3Z 3Z; edge 1Z 1Z 1Z 2Z; edge 2Z 1Z 1Z 1Z; edge 1Z 2Z 2Z 2Z; edge 2Z 2Z 2Z 1Z; edge 0Z 3Z 0Z 0Z; edge 3Z 3Z 0Z 3Z ]
let (hole_seen @ total) (w : location) (i : t) :
    {u : unit | let l = hole_edges () in let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let e1 = line 0Z 0Z 3Z 0Z in let e2 = line 3Z 0Z 3Z 3Z in let e3 = line 1Z 1Z 1Z 2Z in let e4 = line 2Z 1Z 1Z 1Z in let e5 = line 1Z 2Z 2Z 2Z in let e6 = line 2Z 2Z 2Z 1Z in let e7 = line 0Z 3Z 0Z 0Z in let e8 = line 3Z 3Z 0Z 3Z in
      edge_at l i === (if i = 0Z then Some (edge 0Z 0Z 3Z 0Z) else if i = 1Z then Some (edge 3Z 0Z 3Z 3Z) else if i = 2Z then Some (edge 1Z 1Z 1Z 2Z) else if i = 3Z then Some (edge 2Z 1Z 1Z 1Z) else if i = 4Z then Some (edge 1Z 2Z 2Z 2Z) else if i = 5Z then Some (edge 2Z 2Z 2Z 1Z) else if i = 6Z then Some (edge 0Z 3Z 0Z 0Z) else if i = 7Z then Some (edge 3Z 3Z 0Z 3Z) else None)
      && turns_at l w = turn e1 n x y + turn e2 n x y + turn e3 n x y + turn e4 n x y + turn e5 n x y + turn e6 n x y + turn e7 n x y + turn e8 n x y
      && begin_at l w = counted_if (is_at e1.a w) + counted_if (is_at e2.a w) + counted_if (is_at e3.a w) + counted_if (is_at e4.a w) + counted_if (is_at e5.a w) + counted_if (is_at e6.a w) + counted_if (is_at e7.a w) + counted_if (is_at e8.a w)
      && end_at l w = counted_if (is_at e1.b w) + counted_if (is_at e2.b w) + counted_if (is_at e3.b w) + counted_if (is_at e4.b w) + counted_if (is_at e5.b w) + counted_if (is_at e6.b w) + counted_if (is_at e7.b w) + counted_if (is_at e8.b w)} =
  let l8 = edge 3Z 3Z 0Z 3Z :: [] in let l7 = edge 0Z 3Z 0Z 0Z :: l8 in let l6 = edge 2Z 2Z 2Z 1Z :: l7 in let l5 = edge 1Z 2Z 2Z 2Z :: l6 in let l4 = edge 2Z 1Z 1Z 1Z :: l5 in let l3 = edge 1Z 1Z 1Z 2Z :: l4 in let l2 = edge 3Z 0Z 3Z 3Z :: l3 in
  in_front (line 0Z 0Z 3Z 0Z) l2 w (i - 0Z); in_front (line 3Z 0Z 3Z 3Z) l3 w (i - 1Z); in_front (line 1Z 1Z 1Z 2Z) l4 w (i - 2Z); in_front (line 2Z 1Z 1Z 1Z) l5 w (i - 3Z); in_front (line 1Z 2Z 2Z 2Z) l6 w (i - 4Z); in_front (line 2Z 2Z 2Z 1Z) l7 w (i - 5Z); in_front (line 0Z 3Z 0Z 0Z) l8 w (i - 6Z); in_front (line 3Z 3Z 0Z 3Z) [] w (i - 7Z); nothing_there w (i - 8Z)
let (hole_parts @ total) (w : location) : {u : unit | by_numbers (line 0Z 0Z 3Z 0Z) w && by_numbers (line 3Z 0Z 3Z 3Z) w && by_numbers (line 1Z 1Z 1Z 2Z) w && by_numbers (line 2Z 1Z 1Z 1Z) w && by_numbers (line 1Z 2Z 2Z 2Z) w && by_numbers (line 2Z 2Z 2Z 1Z) w && by_numbers (line 0Z 3Z 0Z 0Z) w && by_numbers (line 3Z 3Z 0Z 3Z) w} =
  one_seen (line 0Z 0Z 3Z 0Z) w; one_seen (line 3Z 0Z 3Z 3Z) w; one_seen (line 1Z 1Z 1Z 2Z) w; one_seen (line 2Z 1Z 1Z 1Z) w; one_seen (line 1Z 2Z 2Z 2Z) w; one_seen (line 2Z 2Z 2Z 1Z) w; one_seen (line 0Z 3Z 0Z 0Z) w; one_seen (line 3Z 3Z 0Z 3Z) w
let (hole_turns_told @ total) (way_ : fill) (w : {w : location | not (on_outline (with_hole ()) w) && have_point (hole_edges ()) w = 0Z}) : {u : unit | turns_at (hole_edges ()) w = counted_if (is_in_shape way_ (with_hole ()) w)} =
  hole_seen w 0Z; in_with_hole way_ w; let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in
      line_told 0Z 0Z 3Z 0Z n x y; line_told 3Z 0Z 3Z 3Z n x y; line_told 1Z 1Z 1Z 2Z n x y; line_told 2Z 1Z 1Z 1Z n x y; line_told 1Z 2Z 2Z 2Z n x y; line_told 2Z 2Z 2Z 1Z n x y; line_told 0Z 3Z 0Z 0Z n x y; line_told 3Z 3Z 0Z 3Z n x y
let (hole_begin_and_end @ total) (w : location) : {u : unit | begin_at (hole_edges ()) w = end_at (hole_edges ()) w} =
  hole_seen w 0Z
let (hole_two_apart @ total) (w : location) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at (hole_edges ()) i === Some a && has_point a w}) (b : {b : arrow | edge_at (hole_edges ()) j === Some b && has_point b w}) : {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)} =
  hole_seen w i; hole_seen w j; hole_parts w
let (hole_has_length @ total) (w : location) (i : t) (a : {a : arrow | edge_at (hole_edges ()) i === Some a}) : {u : unit | not (begins_at a w && ends_at a w)} =
  hole_seen w i; hole_parts w
let (hole_bent @ total) (w : {w : location | begin_at (hole_edges ()) w = 1Z && end_at (hole_edges ()) w = 1Z}) (i : t) (j : t) (a : {a : arrow | edge_at (hole_edges ()) i === Some a && ends_at a w}) (b : {b : arrow | edge_at (hole_edges ()) j === Some b && begins_at b w}) : {u : unit | not (one_direction a b)} =
  hole_seen w i; hole_seen w j; hole_parts w;
      direction_told (line 0Z 0Z 3Z 0Z) (line 3Z 0Z 3Z 3Z); direction_told (line 3Z 0Z 3Z 3Z) (line 3Z 3Z 0Z 3Z); direction_told (line 1Z 1Z 1Z 2Z) (line 1Z 2Z 2Z 2Z); direction_told (line 2Z 1Z 1Z 1Z) (line 1Z 1Z 1Z 2Z); direction_told (line 1Z 2Z 2Z 2Z) (line 2Z 2Z 2Z 1Z); direction_told (line 2Z 2Z 2Z 1Z) (line 2Z 1Z 1Z 1Z); direction_told (line 0Z 3Z 0Z 0Z) (line 0Z 0Z 3Z 0Z); direction_told (line 3Z 3Z 0Z 3Z) (line 0Z 3Z 0Z 0Z)

(* {1 As the program writes them}  In lowest terms and in order. *)

let (in_a_row @ total) (e : Shape_spec.edge) (f : Shape_spec.edge) :
    {u : unit | not_after (arrow_along e) (arrow_along f) === (e.a.y < f.a.y || (e.a.y = f.a.y && (e.a.x < f.a.x || (e.a.x = f.a.x && (e.b.y < f.b.y || (e.b.y = f.b.y && e.b.x <= f.b.x))))))} =
  not_after_def (arrow_along e) (arrow_along f); let one (p : t) (q : t) : {u : unit | is_less (whole p) (whole q) === (p < q) && is_less (whole q) (whole p) === (q < p)} = is_less_def (whole p) (whole q); is_less_def (whole q) (whole p) in
  one e.a.x f.a.x; one e.a.y f.a.y; one e.b.x f.b.x; one e.b.y f.b.y
let (square_written @ total) (u : unit) : {u : unit | written (square_edges ())} =
  let l5 : arrow list = [] in let l4 = edge 2Z 2Z 0Z 2Z :: l5 in let l3 = edge 0Z 2Z 0Z 0Z :: l4 in let l2 = edge 2Z 0Z 2Z 2Z :: l3 in let l1 = edge 0Z 0Z 2Z 0Z :: l2 in
  written_def l1; lowest_told 0Z; lowest_told 2Z; all_lowest_def l1; all_in_order_def l1; all_lowest_def l2; all_in_order_def l2; all_lowest_def l3; all_in_order_def l3; all_lowest_def l4; all_in_order_def l4; all_lowest_def l5; all_in_order_def l5;
  in_a_row (line 0Z 0Z 2Z 0Z) (line 2Z 0Z 2Z 2Z); in_a_row (line 2Z 0Z 2Z 2Z) (line 0Z 2Z 0Z 0Z); in_a_row (line 0Z 2Z 0Z 0Z) (line 2Z 2Z 0Z 2Z)
let (eight_written @ total) (u : unit) : {u : unit | written (eight_edges ())} =
  let l7 : arrow list = [] in let l6 = edge 2Z 2Z 1Z 1Z :: l7 in let l5 = edge 0Z 2Z 0Z 0Z :: l6 in let l4 = edge 1Z 1Z 0Z 2Z :: l5 in let l3 = edge 1Z 1Z 2Z 0Z :: l4 in let l2 = edge 2Z 0Z 2Z 2Z :: l3 in let l1 = edge 0Z 0Z 1Z 1Z :: l2 in
  written_def l1; lowest_told 0Z; lowest_told 1Z; lowest_told 2Z; all_lowest_def l1; all_in_order_def l1; all_lowest_def l2; all_in_order_def l2; all_lowest_def l3; all_in_order_def l3; all_lowest_def l4; all_in_order_def l4; all_lowest_def l5; all_in_order_def l5; all_lowest_def l6; all_in_order_def l6; all_lowest_def l7; all_in_order_def l7;
  in_a_row (line 0Z 0Z 1Z 1Z) (line 2Z 0Z 2Z 2Z); in_a_row (line 2Z 0Z 2Z 2Z) (line 1Z 1Z 2Z 0Z); in_a_row (line 1Z 1Z 2Z 0Z) (line 1Z 1Z 0Z 2Z); in_a_row (line 1Z 1Z 0Z 2Z) (line 0Z 2Z 0Z 0Z); in_a_row (line 0Z 2Z 0Z 0Z) (line 2Z 2Z 1Z 1Z)
let (hole_written @ total) (u : unit) : {u : unit | written (hole_edges ())} =
  let l9 : arrow list = [] in let l8 = edge 3Z 3Z 0Z 3Z :: l9 in let l7 = edge 0Z 3Z 0Z 0Z :: l8 in let l6 = edge 2Z 2Z 2Z 1Z :: l7 in let l5 = edge 1Z 2Z 2Z 2Z :: l6 in let l4 = edge 2Z 1Z 1Z 1Z :: l5 in let l3 = edge 1Z 1Z 1Z 2Z :: l4 in let l2 = edge 3Z 0Z 3Z 3Z :: l3 in let l1 = edge 0Z 0Z 3Z 0Z :: l2 in
  written_def l1; lowest_told 0Z; lowest_told 1Z; lowest_told 2Z; lowest_told 3Z; all_lowest_def l1; all_in_order_def l1; all_lowest_def l2; all_in_order_def l2; all_lowest_def l3; all_in_order_def l3; all_lowest_def l4; all_in_order_def l4; all_lowest_def l5; all_in_order_def l5; all_lowest_def l6; all_in_order_def l6; all_lowest_def l7; all_in_order_def l7; all_lowest_def l8; all_in_order_def l8; all_lowest_def l9; all_in_order_def l9;
  in_a_row (line 0Z 0Z 3Z 0Z) (line 3Z 0Z 3Z 3Z); in_a_row (line 3Z 0Z 3Z 3Z) (line 1Z 1Z 1Z 2Z); in_a_row (line 1Z 1Z 1Z 2Z) (line 2Z 1Z 1Z 1Z); in_a_row (line 2Z 1Z 1Z 1Z) (line 1Z 2Z 2Z 2Z); in_a_row (line 1Z 2Z 2Z 2Z) (line 2Z 2Z 2Z 1Z); in_a_row (line 2Z 2Z 2Z 1Z) (line 0Z 3Z 0Z 0Z); in_a_row (line 0Z 3Z 0Z 0Z) (line 3Z 3Z 0Z 3Z)

(* {1 Each condition is needed}  For each a list that meets the others, in lowest terms and in order, with other edges than the one of the program has. *)

let (same_whole @ total) (e : Shape_spec.edge) (f : Shape_spec.edge) : {u : unit | same_edge (arrow_along e) (arrow_along f) === (e.a.x = f.a.x && e.a.y = f.a.y && e.b.x = f.b.x && e.b.y = f.b.y)} =
  let a = arrow_along e in let b = arrow_along f in same_edge_def a b; spot_of_def b.from_; spot_of_def b.to_; whole_of_def 1Z; one_seen e (spot_of b.from_); one_seen e (spot_of b.to_)
let (in_nothing @ total) (w : location) : {u : unit | not (is_in_shape Odd [] w)} = let o : outline = [] in is_in_shape_def Odd o w; outline_times_def w.Sort_laws.n_ o; is_filled_def Odd o w.Sort_laws.x_ w.Sort_laws.y_; in_outline_def o w.Sort_laws.x_ w.Sort_laws.y_
(* An outline with nothing in it, and no edge. *)
let (nothing_other @ total) (u : unit) : {u : unit | written []} = let list_ : arrow list = [] in written_def list_; all_lowest_def list_; all_in_order_def list_
let (nothing_turns_told @ total) (w : {w : location | not (on_outline [] w) && have_point [] w = 0Z}) : {u : unit | turns_at [] w = counted_if (is_in_shape Odd [] w)} =
  nothing_there w 0Z; in_nothing w
let (nothing_begin_and_end @ total) (w : location) : {u : unit | begin_at [] w = end_at [] w} =
  nothing_there w 0Z
let (nothing_two_apart @ total) (w : location) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at [] i === Some a && has_point a w}) (b : {b : arrow | edge_at [] j === Some b && has_point b w}) : {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)} =
  nothing_there w i
let (nothing_has_length @ total) (w : location) (i : t) (a : {a : arrow | edge_at [] i === Some a}) : {u : unit | not (begins_at a w && ends_at a w)} =
  nothing_there w i
let (nothing_bent @ total) (w : {w : location | begin_at [] w = 1Z && end_at [] w = 1Z}) (i : t) (j : t) (a : {a : arrow | edge_at [] i === Some a && ends_at a w}) (b : {b : arrow | edge_at [] j === Some b && begins_at b w}) : {u : unit | not (one_direction a b)} =
  nothing_there w i
(* Without condition 1: no edge at all, for the square. The other conditions hold as for the outline with nothing in it. *)
let (no_turns_other @ total) (u : unit) : {u : unit | written [] && not (same_edges (square_edges ()) [])} = let list_ : arrow list = [] in written_def list_; all_lowest_def list_; all_in_order_def list_; let k = square_edges () in same_edges_def k list_; each_second_def k list_; has_second_def (edge 0Z 0Z 2Z 0Z) list_

(* Without condition 2: the square without its level edges. *)
let[@def transparent] upright_edges (u : unit) : arrow list = [ edge 2Z 0Z 2Z 2Z; edge 0Z 2Z 0Z 0Z ]
let (upright_seen @ total) (w : location) (i : t) :
    {u : unit | let l = upright_edges () in let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let e1 = line 2Z 0Z 2Z 2Z in let e2 = line 0Z 2Z 0Z 0Z in
      edge_at l i === (if i = 0Z then Some (edge 2Z 0Z 2Z 2Z) else if i = 1Z then Some (edge 0Z 2Z 0Z 0Z) else None)
      && turns_at l w = turn e1 n x y + turn e2 n x y
      && begin_at l w = counted_if (is_at e1.a w) + counted_if (is_at e2.a w)
      && end_at l w = counted_if (is_at e1.b w) + counted_if (is_at e2.b w)} =
  let l2 = edge 0Z 2Z 0Z 0Z :: [] in
  in_front (line 2Z 0Z 2Z 2Z) l2 w (i - 0Z); in_front (line 0Z 2Z 0Z 0Z) [] w (i - 1Z); nothing_there w (i - 2Z)
let (upright_parts @ total) (w : location) : {u : unit | by_numbers (line 2Z 0Z 2Z 2Z) w && by_numbers (line 0Z 2Z 0Z 0Z) w} =
  one_seen (line 2Z 0Z 2Z 2Z) w; one_seen (line 0Z 2Z 0Z 0Z) w
let (upright_written @ total) (u : unit) : {u : unit | written (upright_edges ())} =
  let l3 : arrow list = [] in let l2 = edge 0Z 2Z 0Z 0Z :: l3 in let l1 = edge 2Z 0Z 2Z 2Z :: l2 in
  written_def l1; lowest_told 0Z; lowest_told 2Z; all_lowest_def l1; all_in_order_def l1; all_lowest_def l2; all_in_order_def l2; all_lowest_def l3; all_in_order_def l3;
  in_a_row (line 2Z 0Z 2Z 2Z) (line 0Z 2Z 0Z 0Z)
let (no_ends_other @ total) (u : unit) : {u : unit | written (upright_edges ()) && not (same_edges (square_edges ()) (upright_edges ()))} = upright_written (); let l3 : arrow list = [] in let l2 = edge 0Z 2Z 0Z 0Z :: l3 in let l1 = edge 2Z 0Z 2Z 2Z :: l2 in let k = square_edges () in same_edges_def k l1; each_second_def k l1; has_second_def (edge 0Z 0Z 2Z 0Z) l1; has_second_def (edge 0Z 0Z 2Z 0Z) l2; has_second_def (edge 0Z 0Z 2Z 0Z) l3; same_whole (line 0Z 0Z 2Z 0Z) (line 2Z 0Z 2Z 2Z); same_whole (line 0Z 0Z 2Z 0Z) (line 0Z 2Z 0Z 0Z)
let (no_ends_turns_told @ total) (w : {w : location | not (on_outline (a_square ()) w) && have_point (upright_edges ()) w = 0Z}) : {u : unit | turns_at (upright_edges ()) w = counted_if (is_in_shape Odd (a_square ()) w)} =
  upright_seen w 0Z; in_a_square w; let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in
      line_told 2Z 0Z 2Z 2Z n x y; line_told 0Z 2Z 0Z 0Z n x y; line_told 0Z 0Z 2Z 0Z n x y; line_told 2Z 2Z 0Z 2Z n x y
let (no_ends_two_apart @ total) (w : location) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at (upright_edges ()) i === Some a && has_point a w}) (b : {b : arrow | edge_at (upright_edges ()) j === Some b && has_point b w}) : {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)} =
  upright_seen w i; upright_seen w j; upright_parts w
let (no_ends_has_length @ total) (w : location) (i : t) (a : {a : arrow | edge_at (upright_edges ()) i === Some a}) : {u : unit | not (begins_at a w && ends_at a w)} =
  upright_seen w i; upright_parts w
let (no_ends_bent @ total) (w : {w : location | begin_at (upright_edges ()) w = 1Z && end_at (upright_edges ()) w = 1Z}) (i : t) (j : t) (a : {a : arrow | edge_at (upright_edges ()) i === Some a && ends_at a w}) (b : {b : arrow | edge_at (upright_edges ()) j === Some b && begins_at b w}) : {u : unit | not (one_direction a b)} =
  upright_seen w i; upright_seen w j; upright_parts w

(* Without the first half of condition 3: for the outline with nothing in it, an edge there and back, twice. *)
let[@def transparent] twice_edges (u : unit) : arrow list = [ edge 0Z 0Z 1Z 0Z; edge 0Z 0Z 1Z 0Z; edge 1Z 0Z 0Z 0Z; edge 1Z 0Z 0Z 0Z ]
let (twice_seen @ total) (w : location) (i : t) :
    {u : unit | let l = twice_edges () in let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let e1 = line 0Z 0Z 1Z 0Z in let e2 = line 0Z 0Z 1Z 0Z in let e3 = line 1Z 0Z 0Z 0Z in let e4 = line 1Z 0Z 0Z 0Z in
      edge_at l i === (if i = 0Z then Some (edge 0Z 0Z 1Z 0Z) else if i = 1Z then Some (edge 0Z 0Z 1Z 0Z) else if i = 2Z then Some (edge 1Z 0Z 0Z 0Z) else if i = 3Z then Some (edge 1Z 0Z 0Z 0Z) else None)
      && turns_at l w = turn e1 n x y + turn e2 n x y + turn e3 n x y + turn e4 n x y
      && begin_at l w = counted_if (is_at e1.a w) + counted_if (is_at e2.a w) + counted_if (is_at e3.a w) + counted_if (is_at e4.a w)
      && end_at l w = counted_if (is_at e1.b w) + counted_if (is_at e2.b w) + counted_if (is_at e3.b w) + counted_if (is_at e4.b w)} =
  let l4 = edge 1Z 0Z 0Z 0Z :: [] in let l3 = edge 1Z 0Z 0Z 0Z :: l4 in let l2 = edge 0Z 0Z 1Z 0Z :: l3 in
  in_front (line 0Z 0Z 1Z 0Z) l2 w (i - 0Z); in_front (line 0Z 0Z 1Z 0Z) l3 w (i - 1Z); in_front (line 1Z 0Z 0Z 0Z) l4 w (i - 2Z); in_front (line 1Z 0Z 0Z 0Z) [] w (i - 3Z); nothing_there w (i - 4Z)
let (twice_parts @ total) (w : location) : {u : unit | by_numbers (line 0Z 0Z 1Z 0Z) w && by_numbers (line 1Z 0Z 0Z 0Z) w} =
  one_seen (line 0Z 0Z 1Z 0Z) w; one_seen (line 1Z 0Z 0Z 0Z) w
let (twice_written @ total) (u : unit) : {u : unit | written (twice_edges ())} =
  let l5 : arrow list = [] in let l4 = edge 1Z 0Z 0Z 0Z :: l5 in let l3 = edge 1Z 0Z 0Z 0Z :: l4 in let l2 = edge 0Z 0Z 1Z 0Z :: l3 in let l1 = edge 0Z 0Z 1Z 0Z :: l2 in
  written_def l1; lowest_told 0Z; lowest_told 1Z; all_lowest_def l1; all_in_order_def l1; all_lowest_def l2; all_in_order_def l2; all_lowest_def l3; all_in_order_def l3; all_lowest_def l4; all_in_order_def l4; all_lowest_def l5; all_in_order_def l5;
  in_a_row (line 0Z 0Z 1Z 0Z) (line 0Z 0Z 1Z 0Z); in_a_row (line 0Z 0Z 1Z 0Z) (line 1Z 0Z 0Z 0Z); in_a_row (line 1Z 0Z 0Z 0Z) (line 1Z 0Z 0Z 0Z)
let (not_apart_other @ total) (u : unit) : {u : unit | written (twice_edges ()) && not (same_edges [] (twice_edges ()))} = twice_written (); let l5 : arrow list = [] in let l4 = edge 1Z 0Z 0Z 0Z :: l5 in let l3 = edge 1Z 0Z 0Z 0Z :: l4 in let l2 = edge 0Z 0Z 1Z 0Z :: l3 in let l1 = edge 0Z 0Z 1Z 0Z :: l2 in let k : arrow list = [] in same_edges_def k l1; each_first_def k l1; has_first_def k (edge 0Z 0Z 1Z 0Z)
let (not_apart_turns_told @ total) (w : {w : location | not (on_outline [] w) && have_point (twice_edges ()) w = 0Z}) : {u : unit | turns_at (twice_edges ()) w = counted_if (is_in_shape Odd [] w)} =
  twice_seen w 0Z; in_nothing w; let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in line_told 0Z 0Z 1Z 0Z n x y; line_told 1Z 0Z 0Z 0Z n x y
let (not_apart_begin_and_end @ total) (w : location) : {u : unit | begin_at (twice_edges ()) w = end_at (twice_edges ()) w} =
  twice_seen w 0Z
let (not_apart_has_length @ total) (w : location) (i : t) (a : {a : arrow | edge_at (twice_edges ()) i === Some a}) : {u : unit | not (begins_at a w && ends_at a w)} =
  twice_seen w i; twice_parts w
let (not_apart_bent @ total) (w : {w : location | begin_at (twice_edges ()) w = 1Z && end_at (twice_edges ()) w = 1Z}) (i : t) (j : t) (a : {a : arrow | edge_at (twice_edges ()) i === Some a && ends_at a w}) (b : {b : arrow | edge_at (twice_edges ()) j === Some b && begins_at b w}) : {u : unit | not (one_direction a b)} =
  twice_seen w i; twice_seen w j; twice_parts w;
      direction_told (line 0Z 0Z 1Z 0Z) (line 1Z 0Z 0Z 0Z); direction_told (line 1Z 0Z 0Z 0Z) (line 0Z 0Z 1Z 0Z)

(* Without the second half of condition 3: for the same outline, two edges of length 0 at one point. *)
let[@def transparent] dots_edges (u : unit) : arrow list = [ edge 0Z 0Z 0Z 0Z; edge 0Z 0Z 0Z 0Z ]
let (dots_seen @ total) (w : location) (i : t) :
    {u : unit | let l = dots_edges () in let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let e1 = line 0Z 0Z 0Z 0Z in let e2 = line 0Z 0Z 0Z 0Z in
      edge_at l i === (if i = 0Z then Some (edge 0Z 0Z 0Z 0Z) else if i = 1Z then Some (edge 0Z 0Z 0Z 0Z) else None)
      && turns_at l w = turn e1 n x y + turn e2 n x y
      && begin_at l w = counted_if (is_at e1.a w) + counted_if (is_at e2.a w)
      && end_at l w = counted_if (is_at e1.b w) + counted_if (is_at e2.b w)} =
  let l2 = edge 0Z 0Z 0Z 0Z :: [] in
  in_front (line 0Z 0Z 0Z 0Z) l2 w (i - 0Z); in_front (line 0Z 0Z 0Z 0Z) [] w (i - 1Z); nothing_there w (i - 2Z)
let (dots_parts @ total) (w : location) : {u : unit | by_numbers (line 0Z 0Z 0Z 0Z) w} =
  one_seen (line 0Z 0Z 0Z 0Z) w
let (dots_written @ total) (u : unit) : {u : unit | written (dots_edges ())} =
  let l3 : arrow list = [] in let l2 = edge 0Z 0Z 0Z 0Z :: l3 in let l1 = edge 0Z 0Z 0Z 0Z :: l2 in
  written_def l1; lowest_told 0Z; all_lowest_def l1; all_in_order_def l1; all_lowest_def l2; all_in_order_def l2; all_lowest_def l3; all_in_order_def l3;
  in_a_row (line 0Z 0Z 0Z 0Z) (line 0Z 0Z 0Z 0Z)
let (no_length_other @ total) (u : unit) : {u : unit | written (dots_edges ()) && not (same_edges [] (dots_edges ()))} = dots_written (); let l3 : arrow list = [] in let l2 = edge 0Z 0Z 0Z 0Z :: l3 in let l1 = edge 0Z 0Z 0Z 0Z :: l2 in let k : arrow list = [] in same_edges_def k l1; each_first_def k l1; has_first_def k (edge 0Z 0Z 0Z 0Z)
let (no_length_turns_told @ total) (w : {w : location | not (on_outline [] w) && have_point (dots_edges ()) w = 0Z}) : {u : unit | turns_at (dots_edges ()) w = counted_if (is_in_shape Odd [] w)} =
  dots_seen w 0Z; in_nothing w; let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in line_told 0Z 0Z 0Z 0Z n x y
let (no_length_begin_and_end @ total) (w : location) : {u : unit | begin_at (dots_edges ()) w = end_at (dots_edges ()) w} =
  dots_seen w 0Z
let (no_length_two_apart @ total) (w : location) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at (dots_edges ()) i === Some a && has_point a w}) (b : {b : arrow | edge_at (dots_edges ()) j === Some b && has_point b w}) : {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)} =
  dots_seen w i; dots_seen w j; dots_parts w
let (no_length_bent @ total) (w : {w : location | begin_at (dots_edges ()) w = 1Z && end_at (dots_edges ()) w = 1Z}) (i : t) (j : t) (a : {a : arrow | edge_at (dots_edges ()) i === Some a && ends_at a w}) (b : {b : arrow | edge_at (dots_edges ()) j === Some b && begins_at b w}) : {u : unit | not (one_direction a b)} =
  dots_seen w i; dots_seen w j; dots_parts w;
      direction_told (line 0Z 0Z 0Z 0Z) (line 0Z 0Z 0Z 0Z)

(* Without condition 4: a corner of the square in the middle of a side. *)
let[@def transparent] parted_edges (u : unit) : arrow list = [ edge 0Z 0Z 1Z 0Z; edge 1Z 0Z 2Z 0Z; edge 2Z 0Z 2Z 2Z; edge 0Z 2Z 0Z 0Z; edge 2Z 2Z 0Z 2Z ]
let (parted_seen @ total) (w : location) (i : t) :
    {u : unit | let l = parted_edges () in let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in let e1 = line 0Z 0Z 1Z 0Z in let e2 = line 1Z 0Z 2Z 0Z in let e3 = line 2Z 0Z 2Z 2Z in let e4 = line 0Z 2Z 0Z 0Z in let e5 = line 2Z 2Z 0Z 2Z in
      edge_at l i === (if i = 0Z then Some (edge 0Z 0Z 1Z 0Z) else if i = 1Z then Some (edge 1Z 0Z 2Z 0Z) else if i = 2Z then Some (edge 2Z 0Z 2Z 2Z) else if i = 3Z then Some (edge 0Z 2Z 0Z 0Z) else if i = 4Z then Some (edge 2Z 2Z 0Z 2Z) else None)
      && turns_at l w = turn e1 n x y + turn e2 n x y + turn e3 n x y + turn e4 n x y + turn e5 n x y
      && begin_at l w = counted_if (is_at e1.a w) + counted_if (is_at e2.a w) + counted_if (is_at e3.a w) + counted_if (is_at e4.a w) + counted_if (is_at e5.a w)
      && end_at l w = counted_if (is_at e1.b w) + counted_if (is_at e2.b w) + counted_if (is_at e3.b w) + counted_if (is_at e4.b w) + counted_if (is_at e5.b w)} =
  let l5 = edge 2Z 2Z 0Z 2Z :: [] in let l4 = edge 0Z 2Z 0Z 0Z :: l5 in let l3 = edge 2Z 0Z 2Z 2Z :: l4 in let l2 = edge 1Z 0Z 2Z 0Z :: l3 in
  in_front (line 0Z 0Z 1Z 0Z) l2 w (i - 0Z); in_front (line 1Z 0Z 2Z 0Z) l3 w (i - 1Z); in_front (line 2Z 0Z 2Z 2Z) l4 w (i - 2Z); in_front (line 0Z 2Z 0Z 0Z) l5 w (i - 3Z); in_front (line 2Z 2Z 0Z 2Z) [] w (i - 4Z); nothing_there w (i - 5Z)
let (parted_parts @ total) (w : location) : {u : unit | by_numbers (line 0Z 0Z 1Z 0Z) w && by_numbers (line 1Z 0Z 2Z 0Z) w && by_numbers (line 2Z 0Z 2Z 2Z) w && by_numbers (line 0Z 2Z 0Z 0Z) w && by_numbers (line 2Z 2Z 0Z 2Z) w} =
  one_seen (line 0Z 0Z 1Z 0Z) w; one_seen (line 1Z 0Z 2Z 0Z) w; one_seen (line 2Z 0Z 2Z 2Z) w; one_seen (line 0Z 2Z 0Z 0Z) w; one_seen (line 2Z 2Z 0Z 2Z) w
let (parted_written @ total) (u : unit) : {u : unit | written (parted_edges ())} =
  let l6 : arrow list = [] in let l5 = edge 2Z 2Z 0Z 2Z :: l6 in let l4 = edge 0Z 2Z 0Z 0Z :: l5 in let l3 = edge 2Z 0Z 2Z 2Z :: l4 in let l2 = edge 1Z 0Z 2Z 0Z :: l3 in let l1 = edge 0Z 0Z 1Z 0Z :: l2 in
  written_def l1; lowest_told 0Z; lowest_told 1Z; lowest_told 2Z; all_lowest_def l1; all_in_order_def l1; all_lowest_def l2; all_in_order_def l2; all_lowest_def l3; all_in_order_def l3; all_lowest_def l4; all_in_order_def l4; all_lowest_def l5; all_in_order_def l5; all_lowest_def l6; all_in_order_def l6;
  in_a_row (line 0Z 0Z 1Z 0Z) (line 1Z 0Z 2Z 0Z); in_a_row (line 1Z 0Z 2Z 0Z) (line 2Z 0Z 2Z 2Z); in_a_row (line 2Z 0Z 2Z 2Z) (line 0Z 2Z 0Z 0Z); in_a_row (line 0Z 2Z 0Z 0Z) (line 2Z 2Z 0Z 2Z)
let (not_bent_other @ total) (u : unit) : {u : unit | written (parted_edges ()) && not (same_edges (square_edges ()) (parted_edges ()))} = parted_written (); let l6 : arrow list = [] in let l5 = edge 2Z 2Z 0Z 2Z :: l6 in let l4 = edge 0Z 2Z 0Z 0Z :: l5 in let l3 = edge 2Z 0Z 2Z 2Z :: l4 in let l2 = edge 1Z 0Z 2Z 0Z :: l3 in let l1 = edge 0Z 0Z 1Z 0Z :: l2 in let k = square_edges () in same_edges_def k l1; each_second_def k l1; has_second_def (edge 0Z 0Z 2Z 0Z) l1; has_second_def (edge 0Z 0Z 2Z 0Z) l2; has_second_def (edge 0Z 0Z 2Z 0Z) l3; has_second_def (edge 0Z 0Z 2Z 0Z) l4; has_second_def (edge 0Z 0Z 2Z 0Z) l5; has_second_def (edge 0Z 0Z 2Z 0Z) l6; same_whole (line 0Z 0Z 2Z 0Z) (line 0Z 0Z 1Z 0Z); same_whole (line 0Z 0Z 2Z 0Z) (line 1Z 0Z 2Z 0Z); same_whole (line 0Z 0Z 2Z 0Z) (line 2Z 0Z 2Z 2Z); same_whole (line 0Z 0Z 2Z 0Z) (line 0Z 2Z 0Z 0Z); same_whole (line 0Z 0Z 2Z 0Z) (line 2Z 2Z 0Z 2Z)
let (not_bent_turns_told @ total) (w : {w : location | not (on_outline (a_square ()) w) && have_point (parted_edges ()) w = 0Z}) : {u : unit | turns_at (parted_edges ()) w = counted_if (is_in_shape Odd (a_square ()) w)} =
  parted_seen w 0Z; in_a_square w; let n = w.Sort_laws.n_ in let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in
      line_told 0Z 0Z 1Z 0Z n x y; line_told 1Z 0Z 2Z 0Z n x y; line_told 2Z 0Z 2Z 2Z n x y; line_told 0Z 2Z 0Z 0Z n x y; line_told 2Z 2Z 0Z 2Z n x y; line_told 0Z 0Z 2Z 0Z n x y
let (not_bent_begin_and_end @ total) (w : location) : {u : unit | begin_at (parted_edges ()) w = end_at (parted_edges ()) w} =
  parted_seen w 0Z
let (not_bent_two_apart @ total) (w : location) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at (parted_edges ()) i === Some a && has_point a w}) (b : {b : arrow | edge_at (parted_edges ()) j === Some b && has_point b w}) : {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)} =
  parted_seen w i; parted_seen w j; parted_parts w
let (not_bent_has_length @ total) (w : location) (i : t) (a : {a : arrow | edge_at (parted_edges ()) i === Some a}) : {u : unit | not (begins_at a w && ends_at a w)} =
  parted_seen w i; parted_parts w
