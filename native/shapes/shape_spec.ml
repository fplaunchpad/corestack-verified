(* Points, edges and outlines: section 1 of the rule, and the three ways of section 2 to say which points a shape has. Definition. x goes to the east
   and y to the north, both whole numbers without a bound, in units of 10^-15 degree. *)
open Bigint

type corner = { x : t; y : t }
type ring = corner list
type part = ring list
type outline = part list

(* {1 Edges}  Each corner is joined to the next, and the last to the first. A ring of one corner has an edge from it to itself. *)

type edge = { a : corner; b : corner }
let[@def] rec path (first : corner) (from : corner) (later : ring) : edge list =
  match later with [] -> [ { a = from; b = first } ] | c :: rest -> { a = from; b = c } :: path first c rest
let[@def] ring_edges (r : ring) : edge list = match r with [] -> [] | c :: rest -> path c c rest

(* {1 In an outline} *)

(* The cross product: above 0 when (x, y) is to the left of the line from a to b, and 0 when it is on the line. *)
let[@def] left (e : edge) (x : t) (y : t) : t = (e.b.x - e.a.x) * (y - e.a.y) - (e.b.y - e.a.y) * (x - e.a.x)

(* The edge counts for the point (x, y): exactly one end is strictly north of it, and the edge passes strictly east of it. The point is then to the left
   of an edge that goes north, and to the right of one that goes south. *)
let[@def] crosses (e : edge) (x : t) (y : t) : bool =
  if y < e.a.y then (if y < e.b.y then false else left e x y < 0Z) else if y < e.b.y then 0Z < left e x y else false

let[@def transparent] differ (p : bool) (q : bool) = if p then not q else q
let[@def] rec odd_crossed (l : edge list) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> differ (crosses e x y) (odd_crossed rest x y)
let[@def] rec in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> differ (odd_crossed (ring_edges r) x y) (in_part rest x y)
let[@def] rec in_outline (o : outline) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> in_part p x y || in_outline rest x y

(* {1 Turns}  Of the edges that count, those that go north less those that go south. *)

let[@def] climb (e : edge) : t = if e.a.y < e.b.y then 1Z else -1Z
let[@def] rec turns (l : edge list) (x : t) (y : t) : t = match l with [] -> 0Z | e :: rest -> turns rest x y + (if crosses e x y then climb e else 0Z)
let[@def] rec circling (l : edge list) : t = match l with [] -> 0Z | e :: rest -> circling rest + (e.a.x * e.b.y - e.b.x * e.a.y)
let[@def] direction (r : ring) : t = if 0Z < circling (ring_edges r) then 1Z else -1Z

type fill = Odd | Round | Side
let[@def] rec still (holes : part) (x : t) (y : t) : bool = match holes with [] -> true | r :: rest -> turns (ring_edges r) x y = 0Z && still rest x y
let[@def] rec in_round (o : outline) (x : t) (y : t) : bool =
  match o with [] -> false | p :: rest -> (match p with [] -> false | r :: holes -> turns (ring_edges r) x y <> 0Z && still holes x y) || in_round rest x y
let[@def] rec holes_sum (holes : part) (x : t) (y : t) : t = match holes with [] -> 0Z | r :: rest -> direction r * turns (ring_edges r) x y + holes_sum rest x y
let[@def] rec side_sum (o : outline) (x : t) (y : t) : t =
  match o with [] -> 0Z | p :: rest -> (match p with [] -> 0Z | r :: holes -> direction r * turns (ring_edges r) x y - holes_sum holes x y) + side_sum rest x y
let[@def] is_filled (fill : fill) (o : outline) (x : t) (y : t) : bool =
  match fill with Odd -> in_outline o x y | Round -> in_round o x y | Side -> 1Z <= side_sum o x y

(* {1 Points of an edge} *)

let[@def] least (p : t) (q : t) : t = if q < p then q else p
let[@def] most (p : t) (q : t) : t = if p < q then q else p
let[@def] on_edge (e : edge) (x : t) (y : t) : bool =
  left e x y = 0Z && least e.a.x e.b.x <= x && x <= most e.a.x e.b.x && least e.a.y e.b.y <= y && y <= most e.a.y e.b.y
let[@def] rec on_one (l : edge list) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> on_edge e x y || on_one rest x y
(* All edges of a part and of an outline as one list. *)
let[@def] rec edges_and (l : edge list) (more : edge list) : edge list = match l with [] -> more | e :: rest -> e :: edges_and rest more
let[@def] rec part_edges (p : part) : edge list = match p with [] -> [] | r :: rest -> edges_and (ring_edges r) (part_edges rest)
let[@def] rec all_edges (o : outline) : edge list = match o with [] -> [] | p :: rest -> edges_and (part_edges p) (all_edges rest)
let[@def] belongs (o : outline) (x : t) (y : t) : bool = in_outline o x y || on_one (all_edges o) x y

(* {1 Two outlines that touch} *)

let[@def transparent] one_side (p : t) (q : t) : bool = (p < 0Z && q < 0Z) || (0Z < p && 0Z < q)
(* Two edges have a point in common: their boxes do, and neither has both ends strictly on one side of the line of the other. *)
let[@def] share_point (e : edge) (f : edge) : bool =
  least e.a.x e.b.x <= most f.a.x f.b.x && least f.a.x f.b.x <= most e.a.x e.b.x && least e.a.y e.b.y <= most f.a.y f.b.y && least f.a.y f.b.y <= most e.a.y e.b.y
  && not (one_side (left e f.a.x f.a.y) (left e f.b.x f.b.y)) && not (one_side (left f e.a.x e.a.y) (left f e.b.x e.b.y))
let[@def] rec meets_one (e : edge) (l : edge list) : bool = match l with [] -> false | f :: rest -> share_point e f || meets_one e rest
let[@def] rec edges_meet (k : edge list) (l : edge list) : bool = match k with [] -> false | e :: rest -> meets_one e l || edges_meet rest l
(* An edge begins at each corner of an outline. *)
let[@def] rec corner_in (k : edge list) (o : outline) : bool = match k with [] -> false | e :: rest -> belongs o e.a.x e.a.y || corner_in rest o
let[@def] touches (o : outline) (p : outline) : bool = edges_meet (all_edges o) (all_edges p) || corner_in (all_edges o) p || corner_in (all_edges p) o

(* {1 Distances on the ground}  A degree is [kx] mm to the east and [ky] mm to the north. The point is (x / n, y / n). *)

let[@def] square (v : t) : t = v * v
(* The edge has a point at most [reach] away from (x, y): it is an end, or the foot of the point on the edge. *)
let[@def] within (e : edge) (reach : t) (x : t) (y : t) : bool =
  let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in
  let along = (x - e.a.x) * dx + (y - e.a.y) * dy in let long = square dx + square dy in
  if along <= 0Z then square (x - e.a.x) + square (y - e.a.y) <= square reach
  else if long <= along then square (x - e.b.x) + square (y - e.b.y) <= square reach
  else square (left e x y) <= square reach * long
(* The edge in units of 10^-15 mm, taken [n] times. *)
let[@def] on_ground (kx : t) (ky : t) (n : t) (e : edge) : edge =
  { a = { x = n * kx * e.a.x; y = n * ky * e.a.y }; b = { x = n * kx * e.b.x; y = n * ky * e.b.y } }
let[@def] is_near (kx : t) (ky : t) (reach : t) (n : t) (e : edge) (x : t) (y : t) : bool = within (on_ground kx ky n e) (n * reach * 1_000_000_000_000_000Z) (kx * x) (ky * y)
let[@def] rec one_near (kx : t) (ky : t) (reach : t) (n : t) (l : edge list) (x : t) (y : t) : bool =
  match l with [] -> false | e :: rest -> is_near kx ky reach n e x y || one_near kx ky reach n rest x y

(* {1 Squares} *)

type box = { west : t; east : t; south : t; north : t }
(* The edge has a point strictly within the box: it is not wholly on one side of the box, and the box is not wholly on one side of its line. *)
let[@def] enters (e : edge) (q : box) : bool =
  let nw = left e q.west q.north in let ne = left e q.east q.north in let sw = left e q.west q.south in let se = left e q.east q.south in
  least e.a.x e.b.x < q.east && q.west < most e.a.x e.b.x && least e.a.y e.b.y < q.north && q.south < most e.a.y e.b.y
  && ((e.a.x = e.b.x && e.a.y = e.b.y) || ((nw < 0Z || ne < 0Z || sw < 0Z || se < 0Z) && (0Z < nw || 0Z < ne || 0Z < sw || 0Z < se)))
let[@def] rec one_enters (l : edge list) (q : box) : bool = match l with [] -> false | e :: rest -> enters e q || one_enters rest q
(* The outline with all numbers taken [n] times. The point (x / n, y / n) is in an outline when (x, y) is in this one. *)
let[@def transparent] corner_times (n : t) (c : corner) : corner = { x = n * c.x; y = n * c.y }
let[@def] rec ring_times (n : t) (r : ring) : ring = match r with [] -> [] | c :: rest -> corner_times n c :: ring_times n rest
let[@def] rec part_times (n : t) (p : part) : part = match p with [] -> [] | r :: rest -> ring_times n r :: part_times n rest
let[@def] rec outline_times (n : t) (o : outline) : outline = match o with [] -> [] | p :: rest -> part_times n p :: outline_times n rest
