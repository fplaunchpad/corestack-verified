(* Which pixels belong to an outline. Definition.

   All coordinates are whole numbers without a bound, x to the east and y to the north, in
   any unit that outline and grid share. [Outline_exact] makes them from the numbers of the
   files. *)

let[@def transparent] differ (a : bool) (b : bool) = if a then not b else b

(* Below this line +, -, *, < and the like are those of numbers without a bound. *)
open Bigint

type number = Bigint.t

type positive = {n : number | n > 0Z}

type point = { x : number; y : number }

(* The corners in order. An edge goes from each corner to the next, and one from the last
   to the first. A first corner that is repeated at the end changes nothing. *)
type ring = point list

(* An outer ring and its holes. *)
type part = ring list

type region = part list

(* The north-west corner of pixel (0, 0), and half the width and half the height of a
   pixel. Rows go south and columns go east, also below 0 and without an end. *)
type grid = { west : number; north : number; half_width : positive; half_height : positive }

(* {1 Definition} *)

(* The centre of the pixels of column [c] and of row [r]. *)
let[@def] centre_x (g : grid) (c : int) =
  let h : number = g.half_width in (g.west + (2Z * of_int c + 1Z) * h)
let[@def] centre_y (g : grid) (r : int) =
  let h : number = g.half_height in (g.north - (2Z * of_int r + 1Z) * h)

(* The edge from [low] up to [high] passes the line through (x, y) from west to east
   strictly east of x. *)
let[@def] east_of (low : point) (high : point) (x : number) (y : number) =
  ((x - low.x) * (high.y - low.y) < (y - low.y) * (high.x - low.x))

(* The ray from (x, y) to the east crosses the edge between [a] and [b]. An end of the edge
   counts as north of the ray only when it is strictly north. So the ray never runs through
   a corner, and a horizontal edge is never crossed. *)
let[@def] crosses (a : point) (b : point) (x : number) (y : number) =
  if a.y > y then (if b.y > y then false else east_of b a x y)
  else if b.y > y then east_of a b x y else false

(* Whether an odd number of the edges along a path are crossed. *)
let[@def] rec odd_path (from : point) (path : point list) (x : number) (y : number) =
  match path with
  | [] -> false
  | next :: rest -> differ (crosses from next x y) (odd_path next rest x y)

let[@def] rec last (from : point) (path : point list) =
  match path with
  | [] -> from
  | next :: rest -> last next rest

let[@def] in_ring (ring : ring) (x : number) (y : number) =
  match ring with
  | [] -> false
  | first :: rest -> differ (odd_path first rest x y) (crosses (last first rest) first x y)

(* Even-odd: a point in a hole is in two rings of the part. *)
let[@def] rec in_part (part : part) (x : number) (y : number) =
  match part with
  | [] -> false
  | ring :: rest -> differ (in_ring ring x y) (in_part rest x y)

let[@def] rec in_region (region : region) (x : number) (y : number) =
  match region with
  | [] -> false
  | part :: rest -> in_part part x y || in_region rest x y

(* The pixel in row [r] and column [c] belongs to the outline when its centre does. *)
let[@def] belongs (g : grid) (region : region) (r : int) (c : int) =
  in_region region (centre_x g c) (centre_y g r)
