(* The answer for one point of section 2. Definition. meaning_laws.ml proves what [free_square] is, in points of the plane. *)
open Bigint
open Land_spec
open Half_planes

let[@def] rec joined (a : edge list) (b : edge list) : edge list = match a with [] -> b | e :: rest -> e :: joined rest b
let[@def] rec part_edges (p : part) : edge list = match p with [] -> [] | r :: rest -> joined (ring_edges r) (part_edges rest)
let[@def] rec shed_edges (o : shed) : edge list = match o with [] -> [] | p :: rest -> joined (part_edges p) (shed_edges rest)
let[@def] rec land_edges (l : shed list) : edge list = match l with [] -> [] | o :: rest -> joined (shed_edges o) (land_edges rest)

(* The square with the side [s] and its south-west corner at (a / n, b / n) has the point [p] within it or on its border: p.x - s <= a / n <= p.x, and
   the same for y. *)
let[@def] around (s : t) (p : corner) : line list =
  [ { p = -1Z; q = 0Z; r = p.x; strict = false }; { p = 1Z; q = 0Z; r = s - p.x; strict = false };
    { p = 0Z; q = -1Z; r = p.y; strict = false }; { p = 0Z; q = 1Z; r = s - p.y; strict = false } ]
(* A square with the side 2 t that has the point and no edge. *)
let[@def] free_square (t : t) (l : shed list) (p : corner) : spot option = Squares.search (2Z * t) (around (2Z * t) p) (land_edges l)

(* 1 on the land, 0 outside, and 2 in a gap that is closed. *)
let[@def] kind_of (t : t) (l : shed list) (p : corner) : t =
  if on_land l p.x p.y then 1Z else match free_square t l p with Some _ -> 0Z | None -> 2Z
