(* Outlines, and which points are in them: section 1 of the rule. Definition. x goes to the east and y to the north, in units of 10^-15 degree. *)
open Bigint
open Fraction_spec

type point = { x : t; y : t }
type path = point list
(* The first ring of a part is its outer one, the others are holes. *)
type part = path list
type region = part list

(* A place between the points of the unit: (sx / size, sy / size). *)
type spot = { sx : t; sy : t; size : above }

type edge = { a : point; b : point }

(* {1 Edges} *)

let[@def] is_north (p : point) (s : spot) : bool = let k : t = s.size in s.sy < p.y * k
(* How the spot lies to the line from one point to another: 0 on it, above 0 on its right side and below 0 on its left side. *)
let[@def] turn (a : point) (b : point) (s : spot) : t = let k : t = s.size in (s.sx - a.x * k) * (b.y - a.y) - (s.sy - a.y * k) * (b.x - a.x)
(* The edge from [low] up to [high] is strictly east of the spot at the latitude of the spot. *)
let[@def] is_east (low : point) (high : point) (s : spot) : bool = turn low high s < 0Z
let[@def] counts (e : edge) (s : spot) : bool =
  if is_north e.a s then not (is_north e.b s) && is_east e.b e.a s else is_north e.b s && is_east e.a e.b s

(* {1 Rings, parts and outlines} *)

let[@def] rec last (from : point) (p : path) : point = match p with [] -> from | next :: rest -> last next rest
(* The edges along a path, and then those of [onto]. *)
let[@def] rec path_edges (from : point) (p : path) (onto : edge list) : edge list = match p with [] -> onto | next :: rest -> { a = from; b = next } :: path_edges next rest onto
(* A ring of one corner has one edge, from the corner to itself. *)
let[@def] ring_edges (p : path) (onto : edge list) : edge list = match p with [] -> onto | first :: rest -> { a = last first rest; b = first } :: path_edges first rest onto

let[@def transparent] differ (a : bool) (b : bool) : bool = if a then not b else b
let[@def] rec odd_edges (l : edge list) (s : spot) : bool = match l with [] -> false | e :: rest -> differ (counts e s) (odd_edges rest s)
let[@def] in_ring (p : path) (s : spot) : bool = odd_edges (ring_edges p []) s
let[@def] rec in_part (p : part) (s : spot) : bool = match p with [] -> false | r :: rest -> differ (in_ring r s) (in_part rest s)
let[@def] rec in_region (r : region) (s : spot) : bool = match r with [] -> false | p :: rest -> in_part p s || in_region rest s

(* The same with an outline as the edges of each part. *)
let[@def] rec edges_of_part (p : part) : edge list = match p with [] -> [] | r :: rest -> ring_edges r (edges_of_part rest)
let[@def] rec edges_of (r : region) : edge list list = match r with [] -> [] | p :: rest -> edges_of_part p :: edges_of rest
let[@def] rec in_some (l : edge list list) (s : spot) : bool = match l with [] -> false | p :: rest -> odd_edges p s || in_some rest s

(* {1 Counting, and the range of the corners} *)

let[@def] rec corners (p : path) : t = match p with [] -> 0Z | _ :: rest -> 1Z + corners rest
(* Rings with their corners, and parts with these. *)
let[@def] rec size_of_part (p : part) : t = match p with [] -> 0Z | r :: rest -> 1Z + corners r + size_of_part rest
let[@def] rec size_of_region (r : region) : t = match r with [] -> 0Z | p :: rest -> 1Z + size_of_part p + size_of_region rest

let[@def] is_place (p : point) : bool =
  -180_000_000_000_000_000Z <= p.x && p.x <= 180_000_000_000_000_000Z && -60_000_000_000_000_000Z <= p.y && p.y <= 60_000_000_000_000_000Z
let[@def] rec path_right (p : path) : bool = match p with [] -> true | c :: rest -> is_place c && path_right rest
let[@def] rec part_right (p : part) : bool = match p with [] -> true | r :: rest -> path_right r && part_right rest
let[@def] rec region_right (r : region) : bool = match r with [] -> true | p :: rest -> part_right p && region_right rest
