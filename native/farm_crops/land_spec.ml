(* The land of section 2: watersheds, their edges, and which points belong to them. Definition. x is the longitude and y the latitude, both in units of
   10^-15 degrees, and whole numbers without a bound. *)
open Bigint

type corner = { x : t; y : t }
type ring = corner list
type part = ring list
type shed = part list

(* {1 Edges}  Each corner is joined to the next, and the last to the first. *)

type edge = { a : corner; b : corner }
let[@def] rec path (first : corner) (from : corner) (later : ring) : edge list =
  match later with [] -> [ { a = from; b = first } ] | c :: rest -> { a = from; b = c } :: path first c rest
let[@def] ring_edges (r : ring) : edge list = match r with [] -> [] | c :: rest -> path c c rest

(* {1 On an edge} *)

(* The cross product: above 0 when (x, y) is to the left of the line from a to b, and 0 when it is on the line. *)
let[@def] left (e : edge) (x : t) (y : t) : t = (e.b.x - e.a.x) * (y - e.a.y) - (e.b.y - e.a.y) * (x - e.a.x)
let[@def] least (p : t) (q : t) : t = if q < p then q else p
let[@def] most (p : t) (q : t) : t = if p < q then q else p
let[@def] on_edge (e : edge) (x : t) (y : t) : bool =
  least e.a.x e.b.x <= x && x <= most e.a.x e.b.x && least e.a.y e.b.y <= y && y <= most e.a.y e.b.y && left e x y = 0Z
let[@def] rec on_one (l : edge list) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> on_edge e x y || on_one rest x y
let[@def] rec on_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> on_one (ring_edges r) x y || on_part rest x y
let[@def] rec on_shed (o : shed) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> on_part p x y || on_shed rest x y

(* {1 In a part}  The ray from (x, y) to the east crosses an edge when exactly one end is strictly north of the ray and the edge meets it strictly east of
   the point. The point is then to the left of an edge that goes north and to the right of one that goes south. *)

let[@def] crosses (e : edge) (x : t) (y : t) : bool =
  if y < e.a.y then (if y < e.b.y then false else left e x y < 0Z) else if y < e.b.y then 0Z < left e x y else false
let[@def transparent] differ (p : bool) (q : bool) = if p then not q else q
(* An odd number of the edges is crossed. *)
let[@def] rec odd_crossed (l : edge list) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> differ (crosses e x y) (odd_crossed rest x y)
(* The point is in an odd number of the rings. *)
let[@def] rec in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> differ (odd_crossed (ring_edges r) x y) (in_part rest x y)
let[@def] rec in_shed (o : shed) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> in_part p x y || in_shed rest x y

(* {1 The land}  Every point on an edge, and every point in a part of a watershed. *)

let[@def] rec on_land (l : shed list) (x : t) (y : t) : bool = match l with [] -> false | o :: rest -> on_shed o x y || in_shed o x y || on_land rest x y
