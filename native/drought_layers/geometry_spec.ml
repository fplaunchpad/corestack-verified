(* Which points are in an outline, which squares an edge enters, and which are near it. Definition. x goes to the east and y to the north, both whole
   numbers without a bound. The corners are those of native/overlaps/area_spec.ml. *)
open Bigint

type corner = Area_spec.corner
type ring = corner list
type part = ring list
type outline = part list

(* {1 Edges}  Each corner is joined to the next, and the last to the first. A ring with one corner has an edge from it to itself. *)

type edge = { a : corner; b : corner }
let[@def] rec path (first : corner) (from : corner) (later : ring) : edge list =
  match later with [] -> [ { a = from; b = first } ] | c :: rest -> { a = from; b = c } :: path first c rest
let[@def] ring_edges (r : ring) : edge list = match r with [] -> [] | c :: rest -> path c c rest

(* {1 In an outline} *)

(* The cross product: above 0 when (x, y) is to the left of the line from a to b, and 0 when it is on the line. *)
let[@def] left (e : edge) (x : t) (y : t) : t = (e.b.x - e.a.x) * (y - e.a.y) - (e.b.y - e.a.y) * (x - e.a.x)

(* The ray from (x, y) to the east crosses the edge: exactly one end is strictly north of the ray, and it passes strictly east of the point, which
   is then to the left when the edge goes north and to the right when it goes south. *)
let[@def] crosses (e : edge) (x : t) (y : t) : bool =
  if y < e.a.y then (if y < e.b.y then false else left e x y < 0Z) else if y < e.b.y then 0Z < left e x y else false

let[@def transparent] differ (p : bool) (q : bool) = if p then not q else q
let[@def] rec odd_crossed (l : edge list) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> differ (crosses e x y) (odd_crossed rest x y)
let[@def] rec in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> differ (odd_crossed (ring_edges r) x y) (in_part rest x y)
let[@def] rec in_outline (o : outline) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> in_part p x y || in_outline rest x y

(* {1 A box and an edge} *)

type box = { west : t; east : t; south : t; north : t }
let[@def] least (p : t) (q : t) : t = if q < p then q else p
let[@def] most (p : t) (q : t) : t = if p < q then q else p

(* The edge has a point strictly within the box: it is not wholly on one side of the box, and the box is not wholly on one side of its line. *)
let[@def] enters (e : edge) (q : box) : bool =
  let nw = left e q.west q.north in let ne = left e q.east q.north in let sw = left e q.west q.south in let se = left e q.east q.south in
  least e.a.x e.b.x < q.east && q.west < most e.a.x e.b.x && least e.a.y e.b.y < q.north && q.south < most e.a.y e.b.y
  && ((e.a.x = e.b.x && e.a.y = e.b.y) || ((nw < 0Z || ne < 0Z || sw < 0Z || se < 0Z) && (0Z < nw || 0Z < ne || 0Z < sw || 0Z < se)))
(* The same with the sides of the box. *)
let[@def] meets (e : edge) (q : box) : bool =
  let nw = left e q.west q.north in let ne = left e q.east q.north in let sw = left e q.west q.south in let se = left e q.east q.south in
  least e.a.x e.b.x <= q.east && q.west <= most e.a.x e.b.x && least e.a.y e.b.y <= q.north && q.south <= most e.a.y e.b.y
  && (nw <= 0Z || ne <= 0Z || sw <= 0Z || se <= 0Z) && (0Z <= nw || 0Z <= ne || 0Z <= sw || 0Z <= se)

let[@def] square (v : t) : t = v * v
(* The edge has a point at most [reach] away from (x, y): it is an end, or the foot of the point on the edge. *)
let[@def] within (e : edge) (reach : t) (x : t) (y : t) : bool =
  let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in
  let along = (x - e.a.x) * dx + (y - e.a.y) * dy in let long = square dx + square dy in
  if along <= 0Z then square (x - e.a.x) + square (y - e.a.y) <= square reach
  else if long <= along then square (x - e.b.x) + square (y - e.b.y) <= square reach
  else square (left e x y) <= square reach * long
(* The edge has a point at most [reach] away from the box. The points that near are those of two wider boxes and of a disc round each corner. *)
let[@def] near (e : edge) (reach : t) (q : box) : bool =
  meets e { q with west = q.west - reach; east = q.east + reach } || meets e { q with south = q.south - reach; north = q.north + reach }
  || within e reach q.west q.north || within e reach q.east q.north || within e reach q.west q.south || within e reach q.east q.south

let[@def] rec one_enters (l : edge list) (q : box) : bool = match l with [] -> false | e :: rest -> enters e q || one_enters rest q
let[@def] rec one_near (l : edge list) (reach : t) (q : box) : bool = match l with [] -> false | e :: rest -> near e reach q || one_near rest reach q
let[@def] rec part_enters (p : part) (q : box) : bool = match p with [] -> false | r :: rest -> one_enters (ring_edges r) q || part_enters rest q
let[@def] rec part_near (p : part) (reach : t) (q : box) : bool = match p with [] -> false | r :: rest -> one_near (ring_edges r) reach q || part_near rest reach q
let[@def] rec outline_enters (o : outline) (q : box) : bool = match o with [] -> false | p :: rest -> part_enters p q || outline_enters rest q
let[@def] rec outline_near (o : outline) (reach : t) (q : box) : bool = match o with [] -> false | p :: rest -> part_near p reach q || outline_near rest reach q
