(* Points in outlines, outlines that touch, and shared areas, section 2 of the rule. Definition.

   A point in an outline is that of ../outline/outline_spec.ml, and an area that of ../overlaps/area_spec.ml with [Degrees], both unchanged. Two edges
   are compared by ../near/number_spec.ml. *)
open Form_spec

(* {1 In} *)

let[@def] big (v : int) : Bigint.t = Bigint.of_int v
let[@def] point (p : corner) : Outline_spec.point = { Outline_spec.x = big p.x; y = big p.y }
let[@def] rec points (l : corner list) : Outline_spec.ring = match l with [] -> [] | p :: later -> point p :: points later
let[@def] rec point_rings (l : corner list list) : Outline_spec.part = match l with [] -> [] | r :: later -> points r :: point_rings later
let[@def] rec region (l : outline) : Outline_spec.region = match l with [] -> [] | p :: later -> point_rings p :: region later
let[@def] inside (p : corner) (o : outline) : bool = Outline_spec.in_region (region o) (big p.x) (big p.y)

(* {1 Touch} *)

type edge = { from : corner; upto : corner }
(* From [p] along [l] and back to [first]. *)
let[@def] rec edges_on (first : corner) (p : corner) (l : corner list) (rest : edge list) : edge list =
  match l with [] -> { from = p; upto = first } :: rest | q :: later -> { from = p; upto = q } :: edges_on first q later rest
let[@def] ring_edges (r : corner list) (rest : edge list) : edge list = match r with [] -> rest | p :: later -> edges_on p p later rest
let[@def] rec part_edges (l : corner list list) (rest : edge list) : edge list = match l with [] -> rest | r :: later -> ring_edges r (part_edges later rest)
let[@def] rec edges (l : outline) (rest : edge list) : edge list = match l with [] -> rest | p :: later -> part_edges p (edges later rest)

let[@def] on_edge (p : corner) (e : edge) : bool = Number_spec.on_side (big p.x) (big p.y) (big e.from.x) (big e.from.y) (big e.upto.x) (big e.upto.y)
let[@def] cross (e : edge) (f : edge) : bool =
  Number_spec.crossing (big e.from.x) (big e.from.y) (big e.upto.x) (big e.upto.y) (big f.from.x) (big f.from.y) (big f.upto.x) (big f.upto.y)
(* The two have a point in common. *)
let[@def] meet (e : edge) (f : edge) : bool = cross e f || on_edge e.from f || on_edge e.upto f || on_edge f.from e || on_edge f.upto e
let[@def] rec on_some (p : corner) (l : edge list) : bool = match l with [] -> false | e :: later -> on_edge p e || on_some p later
let[@def] rec meets_some (e : edge) (l : edge list) : bool = match l with [] -> false | f :: later -> meet e f || meets_some e later
let[@def] rec some_meet (l : edge list) (m : edge list) : bool = match l with [] -> false | e :: later -> meets_some e m || some_meet later m
(* Some corner, where one of these edges begins, is in the outline. *)
let[@def] rec some_inside (l : edge list) (o : outline) : bool = match l with [] -> false | e :: later -> inside e.from o || some_inside later o
let[@def] touch (o : outline) (r : outline) : bool =
  let l = edges o [] in let m = edges r [] in some_meet l m || some_inside l r || some_inside m o
let[@def] point_touches (p : corner) (o : outline) : bool = inside p o || on_some p (edges o [])

(* {1 Areas}  In 1 / 100,000 of a square degree. *)

let[@def] area_corner (p : corner) : Area_spec.corner = { Area_spec.x = big p.x; y = big p.y }
let[@def] rec area_ring (l : corner list) : Area_spec.corner list = match l with [] -> [] | p :: later -> area_corner p :: area_ring later
let[@def] rec area_part (l : corner list list) : Area_spec.corner list list = match l with [] -> [] | r :: later -> area_ring r :: area_part later
let[@def] rec area_shape (l : outline) : Area_spec.corner list list list = match l with [] -> [] | p :: later -> area_part p :: area_shape later
(* The units in a hundredth of a degree. *)
let[@def] units (u : unit) : Bigint.t = 10_000_000_000_000Z
let[@def] nothing (u : unit) : Area_spec.fraction = { Area_spec.n = 0Z; d = 1Z }
(* An area is a fraction with a number above 0 below its line, and is not below 0 itself. That this is so is proved in Lean in ../overlaps. *)
let[@def] fit (f : Area_spec.fraction) : Area_spec.fraction = if Bigint.( < ) 0Z f.Area_spec.d && Bigint.( <= ) 0Z f.Area_spec.n then f else nothing ()
let[@def] area (o : outline) : Area_spec.fraction = fit (Area_spec.area Area_spec.Degrees (units ()) (area_shape o))
let[@def] shared (o : outline) (r : outline) : Area_spec.fraction = fit (Area_spec.shared Area_spec.Degrees (units ()) (area_shape o) (area_shape r))

(* {1 Shares} *)

type cell = M | N of Bigint.t
(* [f] / [g] in millionths, the nearest whole number, and [M] when [g] is 0. *)
let[@def] nearest (n : Bigint.t) (d : Bigint.t) : Bigint.t = Bigint.div (Bigint.add (Bigint.mul 2Z n) d) (Bigint.mul 2Z d)
let[@def] share (f : Area_spec.fraction) (g : Area_spec.fraction) : cell =
  let d = Bigint.mul f.Area_spec.d g.Area_spec.n in
  if Bigint.( <= ) d 0Z then M else N (nearest (Bigint.mul (Bigint.mul 1_000_000Z f.Area_spec.n) g.Area_spec.d) d)
let[@def] larger (f : Area_spec.fraction) (g : Area_spec.fraction) : bool = Bigint.( < ) (Bigint.mul g.Area_spec.n f.Area_spec.d) (Bigint.mul f.Area_spec.n g.Area_spec.d)
let[@def] positive (f : Area_spec.fraction) : bool = Bigint.( < ) 0Z f.Area_spec.n
