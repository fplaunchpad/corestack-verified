(* The words for what the edges of an answer do at a point, without a word of the way in which they are found. An edge, two corners and a point are whole numbers
   after they are taken so many times that no fraction is left, and then the words are those of places section 2 and of shapes section 2. *)
open Bigint
open In_shapes
open Shape_spec
open Edge_spec

(* The point (x_ / n_, y_ / n_). Each point whose coordinates are fractions can be said so. *)
type location = Sort_laws.height_spot
(* A number for the place below the line: [d], when it is one that can stand there. *)
let[@def] whole_of (d : t) : {n : t | 0Z < n} = if 0Z < d then d else 1Z
let[@def] spot_of (p : point) : location =
  let d = p.px.Area_spec.d * p.py.Area_spec.d in
  { Sort_laws.x_ = p.px.Area_spec.n * p.py.Area_spec.d; y_ = p.py.Area_spec.n * p.px.Area_spec.d; n_ = whole_of d }
(* The edge and the point, all taken so many times that they are whole. *)
type laid = { edge_ : edge; at_ : corner }
let[@def] laid_out (a : arrow) (w : location) : laid =
  let p = spot_of a.from_ in let q = spot_of a.to_ in let n = w.Sort_laws.n_ in let i = p.Sort_laws.n_ in let j = q.Sort_laws.n_ in
  { edge_ = { a = { x = p.Sort_laws.x_ * (j * n); y = p.Sort_laws.y_ * (j * n) }; b = { x = q.Sort_laws.x_ * (i * n); y = q.Sort_laws.y_ * (i * n) } }; at_ = { x = w.Sort_laws.x_ * (i * j); y = w.Sort_laws.y_ * (i * j) } }

let[@def transparent] same_point (c : corner) (d : corner) : bool = c.x = d.x && c.y = d.y
let[@def transparent] counted_if (b : bool) : t = if b then 1Z else 0Z
(* 1 for an edge that goes north and counts for the point, -1 for one that goes south and counts, else 0. *)
let[@def] turn_at (a : arrow) (w : location) : t = let l = laid_out a w in if crosses l.edge_ l.at_.x l.at_.y then climb l.edge_ else 0Z
let[@def] begins_at (a : arrow) (w : location) : bool = let l = laid_out a w in same_point l.edge_.a l.at_
let[@def] ends_at (a : arrow) (w : location) : bool = let l = laid_out a w in same_point l.edge_.b l.at_
let[@def] has_point (a : arrow) (w : location) : bool = let l = laid_out a w in on_edge l.edge_ l.at_.x l.at_.y

(* Over all edges: the turns, and how many begin there, end there, and have the point. *)
let[@def] rec turns_at (l : arrow list) (w : location) : t = match l with [] -> 0Z | a :: rest -> turn_at a w + turns_at rest w
let[@def] rec begin_at (l : arrow list) (w : location) : t = match l with [] -> 0Z | a :: rest -> counted_if (begins_at a w) + begin_at rest w
let[@def] rec end_at (l : arrow list) (w : location) : t = match l with [] -> 0Z | a :: rest -> counted_if (ends_at a w) + end_at rest w
let[@def] rec have_point (l : arrow list) (w : location) : t = match l with [] -> 0Z | a :: rest -> counted_if (has_point a w) + have_point rest w

(* The edge number [i], from 0 on. *)
let[@def] rec edge_at (l : arrow list) (i : t) : arrow option = match l with [] -> None | a :: rest -> if i = 0Z then Some a else edge_at rest (i - 1Z)
(* Two edges are in one line or beside each other: their directions, each taken so many times that it is whole, are the same or opposite. *)
let[@def] one_direction (a : arrow) (b : arrow) : bool =
  let e = (laid_out a (spot_of a.from_)).edge_ in let f = (laid_out b (spot_of b.from_)).edge_ in (e.b.x - e.a.x) * (f.b.y - f.a.y) = (e.b.y - e.a.y) * (f.b.x - f.a.x)
(* The point is in the outline that is repaired, by shapes section 2. *)
let[@def] is_in_shape (fill : fill) (o : outline) (w : location) : bool = is_filled fill (outline_times w.Sort_laws.n_ o) w.Sort_laws.x_ w.Sort_laws.y_
(* A fraction in lowest terms with a number above 0 below the line. *)
let[@def] is_lowest (f : Area_spec.fraction) : bool = 0Z < f.Area_spec.d && Area_spec.divisor (if f.Area_spec.n < 0Z then 0Z - f.Area_spec.n else f.Area_spec.n) f.Area_spec.d = 1Z
let[@def] rec all_lowest (l : arrow list) : bool = match l with [] -> true | a :: rest -> is_lowest a.from_.px && is_lowest a.from_.py && is_lowest a.to_.px && is_lowest a.to_.py && all_lowest rest
let[@def] rec all_in_order (l : arrow list) : bool = match l with [] -> true | a :: rest -> (match rest with [] -> true | b :: _ -> not_after a b) && all_in_order rest
