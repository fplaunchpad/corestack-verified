(* Shapes, the flat map and distances, section 2 of the rule. Definition, and the code: every function is total and runs as it stands.

   Positions are whole numbers over a unit that is above 0. *)
open Bigint

type corner = { x : t; y : t }
(* The corners of a ring or of a part of a line. *)
type run = corner list
(* A part of an outline is a list of rings, the outer one first. A line is a list of its parts. *)
type runs = run list
type outline = runs list
type shape = Line of runs | Outline of outline

(* The whole part of the root of [n], which is at least [low] and below [high]. *)
let[@def] rec root_between (n : t) (low : t) (high : t) : t =
  if high <= low + 1Z then low
  else let middle = (low + high) / 2Z in if middle * middle <= n then root_between n middle high else root_between n low middle
[@@decreases if low < high then high - low else 0Z]
let[@def] root (n : t) = root_between n 0Z (n + 1Z)

(* {1 The flat map} *)

(* Millimetres in a degree, and whether the bounds of both numbers round alike. *)
type scales = { east : t; north : t; sure : bool }
(* At the latitude [y] / [d]. *)
let[@def] scales (d : t) (y : t) : scales =
  let c = Number_spec.cosine (Number_spec.angle d y) in
  let w = Number_spec.shrink c in
  let r = root (w * Number_spec.one ()) in
  { east = Number_spec.scale_east c r; north = Number_spec.scale_north w r; sure = Number_spec.sure_east c r && Number_spec.sure_north w r }

(* {1 Sides} *)

type side = { a : corner; b : corner }

let[@def] rec append (l : side list) (m : side list) : side list = match l with [] -> m | s :: rest -> s :: append rest m

(* From [p] along [rest], and back to [first]. *)
let[@def] rec around (first : corner) (p : corner) (rest : run) : side list =
  match rest with [] -> [ { a = p; b = first } ] | q :: later -> { a = p; b = q } :: around first q later
let[@def] ring_sides (r : run) : side list = match r with [] -> [] | p :: rest -> around p p rest
let[@def] rec part_sides (l : runs) : side list = match l with [] -> [] | r :: rest -> append (ring_sides r) (part_sides rest)
let[@def] rec outline_sides (l : outline) : side list = match l with [] -> [] | p :: rest -> append (part_sides p) (outline_sides rest)

(* A part of a line that is one corner is a side from this corner to itself. *)
let[@def] rec along (p : corner) (rest : run) : side list = match rest with [] -> [] | q :: later -> { a = p; b = q } :: along q later
let[@def] run_sides (r : run) : side list = match r with [] -> [] | [ p ] -> [ { a = p; b = p } ] | p :: rest -> along p rest
let[@def] rec line_sides (l : runs) : side list = match l with [] -> [] | r :: rest -> append (run_sides r) (line_sides rest)

let[@def] shape_sides (s : shape) : side list = match s with Line l -> line_sides l | Outline o -> outline_sides o

(* {1 In an outline} *)

let[@def] ray_meets (p : corner) (s : side) = Number_spec.ray_meets p.x p.y s.a.x s.a.y s.b.x s.b.y
let[@def] rec odd_crossings (p : corner) (l : side list) = match l with [] -> false | s :: rest -> Stdlib.( <> ) (ray_meets p s) (odd_crossings p rest)
let[@def] in_ring (p : corner) (r : run) = odd_crossings p (ring_sides r)
let[@def] rec in_odd_rings (p : corner) (l : runs) = match l with [] -> false | r :: rest -> Stdlib.( <> ) (in_ring p r) (in_odd_rings p rest)

let[@def] on_side (p : corner) (s : side) = Number_spec.on_side p.x p.y s.a.x s.a.y s.b.x s.b.y
let[@def] rec on_border (p : corner) (l : side list) = match l with [] -> false | s :: rest -> on_side p s || on_border p rest

let[@def] in_part (p : corner) (l : runs) = on_border p (part_sides l) || in_odd_rings p l
let[@def] rec inside (p : corner) (o : outline) = match o with [] -> false | l :: rest -> in_part p l || inside p rest

(* Some corner is in the outline. *)
let[@def] rec run_inside (r : run) (o : outline) = match r with [] -> false | p :: rest -> inside p o || run_inside rest o
let[@def] rec runs_inside (l : runs) (o : outline) = match l with [] -> false | r :: rest -> run_inside r o || runs_inside rest o
let[@def] rec outline_inside (l : outline) (o : outline) = match l with [] -> false | p :: rest -> runs_inside p o || outline_inside rest o

(* A corner of one of the two is in the other. A line holds no corner. *)
let[@def] overlap (body : outline) (s : shape) =
  match s with Line l -> runs_inside l body | Outline o -> outline_inside o body || outline_inside body o

(* {1 Distances}  The square of a distance is [above] / [below], where [below] is above 0. *)

type square = { above : t; below : t }
let[@def] closer (a : square) (b : square) = Number_spec.closer a.above a.below b.above b.below
let[@def] smaller (a : square) (b : square) = if closer b a then b else a

let[@def] to_side (p : corner) (s : side) : square =
  { above = Number_spec.off_above p.x p.y s.a.x s.a.y s.b.x s.b.y; below = Number_spec.off_below p.x p.y s.a.x s.a.y s.b.x s.b.y }
let[@def] cross (s : side) (r : side) = Number_spec.crossing s.a.x s.a.y s.b.x s.b.y r.a.x r.a.y r.b.x r.b.y
let[@def] apart (s : side) (r : side) : square =
  if cross s r then { above = 0Z; below = 1Z }
  else smaller (smaller (to_side s.a r) (to_side s.b r)) (smaller (to_side r.a s) (to_side r.b s))

(* The smallest over all pairs of a side of [l] and one of [m]. There is none when one of the two has no side. *)
let[@def] rec from_side (s : side) (m : side list) (best : square option) : square option =
  match m with [] -> best | r :: rest -> let d = apart s r in from_side s rest (match best with None -> Some d | Some b -> Some (smaller b d))
let[@def] rec smallest (l : side list) (m : side list) (best : square option) : square option =
  match l with [] -> best | s :: rest -> smallest rest m (from_side s m best)

(* The sides on the flat map, in millimetres over the unit. *)
let[@def] flat_corner (k : scales) (p : corner) : corner = { x = p.x * k.east; y = p.y * k.north }
let[@def] rec flat (k : scales) (l : side list) : side list =
  match l with [] -> [] | s :: rest -> { a = flat_corner k s.a; b = flat_corner k s.b } :: flat k rest

(* From the body to a line or an outline. *)
let[@def] distance (k : scales) (body : outline) (s : shape) : square option =
  if overlap body s then Some { above = 0Z; below = 1Z } else smallest (flat k (outline_sides body)) (flat k (shape_sides s)) None

(* {2 Touching}  It is seen on the positions as they stand, without the flat map. *)

let[@def] touches_side (s : side) (r : side) = cross s r || on_side s.a r || on_side s.b r || on_side r.a s || on_side r.b s
let[@def] rec touches_one (s : side) (m : side list) = match m with [] -> false | r :: rest -> touches_side s r || touches_one s rest
let[@def] rec touches_any (l : side list) (m : side list) = match l with [] -> false | s :: rest -> touches_one s m || touches_any rest m
let[@def] touches (body : outline) (s : shape) = overlap body s || touches_any (outline_sides body) (shape_sides s)

(* {2 Millimetres}  The square is over [unit] times [unit]. *)

(* At most [limit] metres. *)
let[@def] within (limit : t) (unit : t) (d : square) = Number_spec.within limit unit d.above d.below
(* The nearest whole number to the root of [n] / [d]. *)
let[@def] nearest_root (n : t) (d : t) = (root (4Z * n / d) + 1Z) / 2Z
let[@def] millimetres (unit : t) (d : square) = nearest_root d.above (d.below * (unit * unit))

(* {1 The centre}  Sums over the sides, each ring turned so that its own sum of [t] is not negative. *)

type sums = { sa : t; sx : t; sy : t }
let[@def] zero (u : unit) = { sa = 0Z; sx = 0Z; sy = 0Z }
let[@def] plus (s : sums) (r : sums) = { sa = s.sa + r.sa; sx = s.sx + r.sx; sy = s.sy + r.sy }
let[@def] minus (s : sums) (r : sums) = { sa = s.sa - r.sa; sx = s.sx - r.sx; sy = s.sy - r.sy }
let[@def] of_side (s : side) =
  let t = s.a.x * s.b.y - s.b.x * s.a.y in { sa = t; sx = (s.a.x + s.b.x) * t; sy = (s.a.y + s.b.y) * t }
let[@def] rec of_sides (l : side list) = match l with [] -> zero () | s :: rest -> plus (of_side s) (of_sides rest)
(* A ring without an area adds nothing. *)
let[@def] turned (s : sums) = if s.sa < 0Z then minus (zero ()) s else if s.sa = 0Z then zero () else s
let[@def] of_ring (r : run) = turned (of_sides (ring_sides r))
let[@def] rec holes (l : runs) = match l with [] -> zero () | r :: rest -> plus (of_ring r) (holes rest)
let[@def] of_part (l : runs) = match l with [] -> zero () | r :: rest -> minus (of_ring r) (holes rest)
let[@def] rec of_outline (o : outline) = match o with [] -> zero () | l :: rest -> plus (of_part l) (of_outline rest)

let[@def] billion (u : unit) = 1_000_000_000Z
(* In billionths of a degree, for sums that have an area above 0. *)
let[@def] centre (u : t) (s : sums) : corner =
  { x = Number_spec.nearest (billion () * s.sx) (3Z * s.sa * u); y = Number_spec.nearest (billion () * s.sy) (3Z * s.sa * u) }

(* {1 What is refused of one shape}  0 when nothing is. *)

let[@def] in_range (u : t) (p : corner) = -180Z * u <= p.x && p.x <= 180Z * u && -60Z * u <= p.y && p.y <= 60Z * u
let[@def] rec run_in_range (u : t) (r : run) = match r with [] -> true | p :: rest -> in_range u p && run_in_range u rest
let[@def] rec runs_in_range (u : t) (l : runs) = match l with [] -> true | r :: rest -> run_in_range u r && runs_in_range u rest
let[@def] rec outline_in_range (u : t) (o : outline) = match o with [] -> true | l :: rest -> runs_in_range u l && outline_in_range u rest

let[@def] rec parts_have_rings (o : outline) = match o with [] -> true | l :: rest -> (match l with [] -> false | _ -> true) && parts_have_rings rest
let[@def] no_part (o : outline) = match o with [] -> true | _ -> not (parts_have_rings o)
let[@def] rec three_corners (l : runs) = match l with [] -> true | r :: rest -> (match r with _ :: _ :: _ :: _ -> true | _ -> false) && three_corners rest
let[@def] rec rings_have_three (o : outline) = match o with [] -> true | l :: rest -> three_corners l && rings_have_three rest

(* The smallest box around the corners. *)
type box = Nothing | Box of corner * corner
let[@def] wider (b : box) (p : corner) =
  match b with
  | Nothing -> Box (p, p)
  | Box (l, h) -> Box ({ x = (if p.x < l.x then p.x else l.x); y = (if p.y < l.y then p.y else l.y) }, { x = (if h.x < p.x then p.x else h.x); y = (if h.y < p.y then p.y else h.y) })
let[@def] rec run_box (b : box) (r : run) = match r with [] -> b | p :: rest -> run_box (wider b p) rest
let[@def] rec runs_box (b : box) (l : runs) = match l with [] -> b | r :: rest -> runs_box (run_box b r) rest
let[@def] rec outline_box (b : box) (o : outline) = match o with [] -> b | l :: rest -> outline_box (runs_box b l) rest
let[@def] narrow (u : t) (b : box) = match b with Nothing -> true | Box (l, h) -> h.x - l.x <= 2Z * u && h.y - l.y <= 2Z * u

(* The reasons as they are written, see README.md. *)
let[@def] body_fault (u : t) (o : outline) : t =
  if no_part o then 12Z else if not (rings_have_three o) then 13Z else if not (outline_in_range u o) then 14Z else if not (narrow u (outline_box Nothing o)) then 15Z else 0Z
(* The same for a body that needs a centre. *)
let[@def] centred_fault (u : t) (o : outline) : t =
  let f = body_fault u o in
  if f <> 0Z then f else let s = of_outline o in if s.sa <= 0Z then 16Z else if not (in_range (billion ()) (centre u s)) then 14Z else 0Z

let[@def] rec runs_have_corners (l : runs) = match l with [] -> true | r :: rest -> (match r with [] -> false | _ -> true) && runs_have_corners rest
let[@def] no_corner (l : runs) = match l with [] -> true | _ -> not (runs_have_corners l)
let[@def] shape_fault (u : t) (s : shape) : t =
  match s with
  | Line l -> if no_corner l then 18Z else if not (runs_in_range u l) then 19Z else 0Z
  | Outline o -> if no_part o then 20Z else if not (rings_have_three o) then 21Z else if not (outline_in_range u o) then 19Z else 0Z
