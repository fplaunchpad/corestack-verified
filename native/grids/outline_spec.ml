(* Section 2 of the rule: positions, rings, parts and outlines, and which points an outline has. Definition. x goes to the east and y to the north, both
   whole numbers, in units of 10^-15 degree. *)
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

let[@def transparent] differ (p : bool) (q : bool) : bool = if p then not q else q
let[@def] rec odd_crossed (l : edge list) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> differ (crosses e x y) (odd_crossed rest x y)
let[@def] rec in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> differ (odd_crossed (ring_edges r) x y) (in_part rest x y)
let[@def] rec in_outline (o : outline) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> in_part p x y || in_outline rest x y

(* The outline with all numbers taken [n] times. The point (x / n, y / n) is in an outline when (x, y) is in this one. *)
let[@def transparent] corner_times (n : t) (c : corner) : corner = { x = n * c.x; y = n * c.y }
let[@def] rec ring_times (n : t) (r : ring) : ring = match r with [] -> [] | c :: rest -> corner_times n c :: ring_times n rest
let[@def] rec part_times (n : t) (p : part) : part = match p with [] -> [] | r :: rest -> ring_times n r :: part_times n rest
let[@def] rec outline_times (n : t) (o : outline) : outline = match o with [] -> [] | p :: rest -> part_times n p :: outline_times n rest

(* {1 The frame}  From the smallest to the largest x and y of the corners, of holes too. *)

let[@def] least (p : t) (q : t) : t = if q < p then q else p
let[@def] most (p : t) (q : t) : t = if p < q then q else p

type box = { west : t; east : t; south : t; north : t }
let[@def] with_corner (c : corner) (f : box option) : box option =
  match f with
  | None -> Some { west = c.x; east = c.x; south = c.y; north = c.y }
  | Some f -> Some { west = least c.x f.west; east = most c.x f.east; south = least c.y f.south; north = most c.y f.north }
let[@def] rec ring_frame (r : ring) (more : box option) : box option = match r with [] -> more | c :: rest -> with_corner c (ring_frame rest more)
let[@def] rec part_frame (p : part) (more : box option) : box option = match p with [] -> more | r :: rest -> ring_frame r (part_frame rest more)
let[@def] rec frame (o : outline) : box option = match o with [] -> None | p :: rest -> part_frame p (frame rest)
