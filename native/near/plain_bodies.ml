(* What is refused of a shape, its centre and the flat map, a second time. *)
open Bigint
open Shape_spec
open Plain_shapes

(* {1 Whole numbers near a fraction} *)

(* [r] is the nearest whole number to [n] / [d], a half up: r - 1/2 <= n / d < r + 1/2. *)
let[@def] rounds (n : t) (d : t) (r : t) = 0Z < d && (2Z * r - 1Z) * d <= 2Z * n && 2Z * n < (2Z * r + 1Z) * d
(* [r] is the nearest whole number to the root of [n] / [d]. *)
let[@def] rounds_root (n : t) (d : t) (r : t) = 0Z <= r && 4Z * n < (2Z * r + 1Z) * (2Z * r + 1Z) * d && (r = 0Z || (2Z * r - 1Z) * (2Z * r - 1Z) * d <= 4Z * n)

(* {1 Why a shape is refused}  Each of these is about the parts, rings and corners at the places [v] and [w]. *)

let[@def] ring_at (o : outline) (w : place) : run option = match item o w.p with Some l -> item l w.q | None -> None
let[@def] is_empty (l : 'a list) = match l with [] -> true | _ -> false

(* There is no part, or part [w.p] has no ring. *)
let[@def] lacks_ring (o : outline) (w : place) = is_empty o || (match item o w.p with Some l -> is_empty l | None -> false)
(* The ring has no third corner. *)
let[@def] lacks_corner (o : outline) (w : place) = match ring_at o w with Some r -> (match item r 2Z with None -> true | Some _ -> false) | None -> false
let[@def] beyond (u : t) (c : corner) = c.x < -180Z * u || 180Z * u < c.x || c.y < -60Z * u || 60Z * u < c.y
let[@def] strays (u : t) (s : shape) (w : place) = match corner_at s w with Some c -> beyond u c | None -> false
(* One corner is more than 2 degrees to the east or to the north of another. *)
let[@def] too_wide (u : t) (s : shape) (v : place) (w : place) =
  match corner_at s v, corner_at s w with Some a, Some b -> 2Z * u < b.x - a.x || 2Z * u < b.y - a.y | _ -> false

(* The body is refused for [f], 0 for not at all: [v] and [w] show the reason, and no earlier one is found at any places [v'] and [w']. *)
let[@def] body_refused (u : t) (o : outline) (f : t) (v : place) (w : place) (v' : place) (w' : place) =
  if f = 12Z then lacks_ring o v
  else not (lacks_ring o v')
    && (if f = 13Z then lacks_corner o v
        else not (lacks_corner o v')
          && (if f = 14Z then strays u (Outline o) v
              else not (strays u (Outline o) v')
                && (if f = 15Z then too_wide u (Outline o) v w else f = 0Z && not (too_wide u (Outline o) v' w'))))

(* A river or a canal that is an outline is refused for the same, but not for its width, and a line for a part without a corner. *)
let[@def] lacks_part_or_corner (l : runs) (w : place) = is_empty l || (match item l w.q with Some r -> is_empty r | None -> false)
let[@def] shape_refused (u : t) (s : shape) (f : t) (v : place) (v' : place) =
  match s with
  | Line l ->
    if f = 18Z then lacks_part_or_corner l v
    else not (lacks_part_or_corner l v') && (if f = 19Z then strays u s v else f = 0Z && not (strays u s v'))
  | Outline o ->
    if f = 20Z then lacks_ring o v
    else not (lacks_ring o v') && (if f = 21Z then lacks_corner o v else not (lacks_corner o v') && (if f = 19Z then strays u s v else f = 0Z && not (strays u s v')))

(* {1 The centre}  Each ring is cut into triangles from its first corner. A triangle with corners a, b, c has the signed area
   s = ((b - a) x (c - a)) / 2 and its own centre (a + b + c) / 3. [area2] adds 2 s and [mx], [my] add 6 s times the centre. *)

type moments = { area2 : t; mx : t; my : t }
let[@def] rec fan (a : corner) (b : corner) (rest : run) : moments =
  match rest with
  | [] -> { area2 = 0Z; mx = 0Z; my = 0Z }
  | c :: later ->
    let s = (b.x - a.x) * (c.y - a.y) - (c.x - a.x) * (b.y - a.y) in let m = fan a c later in
    { area2 = s + m.area2; mx = (a.x + b.x + c.x) * s + m.mx; my = (a.y + b.y + c.y) * s + m.my }
let[@def] ring_fan (r : run) : moments = match r with [] -> { area2 = 0Z; mx = 0Z; my = 0Z } | a :: rest -> (match rest with [] -> { area2 = 0Z; mx = 0Z; my = 0Z } | b :: later -> fan a b later)
(* The turning of a ring does not matter: an outer ring counts for its area and a hole against it. Ring 0 of a part is the outer one. *)
let[@def] sign (m : moments) (outer : bool) = if m.area2 = 0Z then 0Z else if Stdlib.( = ) (0Z < m.area2) outer then 1Z else -1Z
let[@def] rec rings_sum (l : runs) (outer : bool) : moments =
  match l with
  | [] -> { area2 = 0Z; mx = 0Z; my = 0Z }
  | r :: rest ->
    let m = ring_fan r in let s = sign m outer in let n = rings_sum rest false in
    { area2 = s * m.area2 + n.area2; mx = s * m.mx + n.mx; my = s * m.my + n.my }
let[@def] rec parts_sum (o : outline) : moments =
  match o with [] -> { area2 = 0Z; mx = 0Z; my = 0Z } | l :: rest -> let m = rings_sum l true in let n = parts_sum rest in { area2 = m.area2 + n.area2; mx = m.mx + n.mx; my = m.my + n.my }

(* [c] is the centre in billionths of a degree. *)
let[@def] is_centre (u : t) (o : outline) (c : corner) =
  let m = parts_sum o in 0Z < m.area2 && rounds (1_000_000_000Z * m.mx) (3Z * m.area2 * u) c.x && rounds (1_000_000_000Z * m.my) (3Z * m.area2 * u) c.y

(* A body that needs a centre is refused for the same, and then for having no area, or for a centre [c] that is out of range. *)
let[@def] centred_refused (u : t) (o : outline) (f : t) (v : place) (w : place) (v' : place) (w' : place) (c : corner) =
  (f <> 0Z && f <> 16Z && body_refused u o f v w v' w')
  || (body_refused u o 0Z v w v' w' && (if (parts_sum o).area2 <= 0Z then f = 16Z else is_centre u o c && f = (if beyond 1_000_000_000Z c then 14Z else 0Z)))

(* {1 The flat map}  [c], [w] and [r] are the cosine, w and its root as lean/Results.lean has them, where it is proved how near
   the two scales are to kx and ky, and that [sure] says that they are the nearest whole numbers. *)
let[@def] are_scales (d : t) (y : t) (k : scales) (r : t) =
  let c = Number_spec.cosine (Number_spec.angle d y) in let w = Number_spec.shrink c in
  Number_spec.is_root (w * Number_spec.one ()) r && k.east = Number_spec.scale_east c r && k.north = Number_spec.scale_north w r
  && Stdlib.( = ) k.sure (Number_spec.sure_east c r && Number_spec.sure_north w r)
