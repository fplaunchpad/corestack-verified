(* Shapes a second time. Corners and sides are found by their numbers, counted from 0 on, and what is said of a shape is said of
   each of them. No function here is used by the definition. What is used of it are the numbers of number_spec.ml, whose meaning in
   the plane is proved in Lean. *)
open Bigint
open Shape_spec

(* Item [i] of a list. *)
let[@def] rec item (l : 'a list) (i : t) : 'a option = match l with [] -> None | v :: rest -> if i = 0Z then Some v else if i < 0Z then None else item rest (i - 1Z)

(* {1 Sides} *)

(* Side [j] of a ring goes from corner [j] to the next, and the last one goes to the first corner. *)
let[@def] ring_side (r : run) (j : t) : side option =
  match item r j, item r (j + 1Z), item r 0Z with Some a, Some b, _ -> Some { a; b } | Some a, None, Some b -> Some { a; b } | _ -> None
(* Side [j] of a part of a line has a corner behind it, but for a part of one corner. *)
let[@def] run_side (r : run) (j : t) : side option =
  match item r j, item r (j + 1Z) with Some a, Some b -> Some { a; b } | Some a, None -> if j = 0Z then Some { a; b = a } else None | _ -> None

(* Ring or part [q] of part [p], and side [j] of it. *)
type place = { p : t; q : t; j : t }
let[@def] side_of_runs (l : runs) (q : t) (j : t) : side option = match item l q with Some r -> ring_side r j | None -> None
let[@def] side_at (s : shape) (w : place) : side option =
  match s with
  | Line l -> if w.p = 0Z then (match item l w.q with Some r -> run_side r w.j | None -> None) else None
  | Outline o -> (match item o w.p with Some l -> side_of_runs l w.q w.j | None -> None)
let[@def] corner_at (s : shape) (w : place) : corner option =
  match s with
  | Line l -> if w.p = 0Z then (match item l w.q with Some r -> item r w.j | None -> None) else None
  | Outline o -> (match item o w.p with Some l -> (match item l w.q with Some r -> item r w.j | None -> None) | None -> None)

(* {1 In an outline}  A point is in a part when it lies on a side of it, or when the ray to the east meets an odd number of its sides. *)

(* How many sides of the ring from number [j] on the ray meets, for [n] sides. *)
let[@def] meets (c : corner) (s : side) : t = if Number_spec.ray_meets c.x c.y s.a.x s.a.y s.b.x s.b.y then 1Z else 0Z
let[@def] rec met (c : corner) (l : side list) : t = match l with [] -> 0Z | s :: rest -> meets c s + met c rest
let[@def] odd (n : t) = n mod 2Z = 1Z
let[@def] lies_on (c : corner) (s : side) = Number_spec.on_side c.x c.y s.a.x s.a.y s.b.x s.b.y

(* [w] is the number of a part and of a side that the corner lies on, or -1 for the side. *)
type witness = { part : t; side_no : t }
(* [c] is in [o]: part [w.part] has it. *)
let[@def] is_in (c : corner) (o : outline) (w : witness) =
  match item o w.part with
  | Some l -> let sides = part_sides l in odd (met c sides) || (match item sides w.side_no with Some s -> lies_on c s | None -> false)
  | None -> false
(* It is not in part [w.part], and not on side [w.side_no] of it, whichever these are. *)
let[@def] is_out (c : corner) (o : outline) (w : witness) =
  match item o w.part with
  | Some l -> let sides = part_sides l in not (odd (met c sides)) && (match item sides w.side_no with Some s -> not (lies_on c s) | None -> true)
  | None -> true

(* {1 Squares of distances}  [a] is not smaller than [b]. *)

let[@def] at_least (a : square) (b : square) = b.above * a.below <= a.above * b.below
let[@def] is_square (a : square) = 0Z <= a.above && 0Z < a.below
let[@def] same_square (a : square) (b : square) = a.above * b.below = b.above * a.below

(* The distance of one side from the other: 0 when they cross, and otherwise that of one of the four ends, which none of the others is nearer than. *)
let[@def] end_square (c : corner) (s : side) : square =
  { above = Number_spec.off_above c.x c.y s.a.x s.a.y s.b.x s.b.y; below = Number_spec.off_below c.x c.y s.a.x s.a.y s.b.x s.b.y }
let[@def] crosses (s : side) (r : side) = Number_spec.crossing s.a.x s.a.y s.b.x s.b.y r.a.x r.a.y r.b.x r.b.y
let[@def] apart_says (s : side) (r : side) (d : square) : bool @ ghost = ghost_ (
  is_square d
  && (if crosses s r then d.above = 0Z
      else (d === end_square s.a r || d === end_square s.b r || d === end_square r.a s || d === end_square r.b s)
        && at_least (end_square s.a r) d && at_least (end_square s.b r) d && at_least (end_square r.a s) d && at_least (end_square r.b s) d))

(* No end of one of the two sides is nearer to the other than [d], and when they cross, [d] is 0. *)
let[@def] not_nearer (s : side) (r : side) (d : square) =
  if crosses s r then d.above = 0Z else at_least (end_square s.a r) d && at_least (end_square s.b r) d && at_least (end_square r.a s) d && at_least (end_square r.b s) d

(* The side in millimetres over the unit, on the flat map. *)
let[@def] on_the_map (k : scales) (s : side) : side =
  { a = { x = k.east * s.a.x; y = k.north * s.a.y }; b = { x = k.east * s.b.x; y = k.north * s.b.y } }

(* Some corner of one is in the other: corner number [c] of all of it is in part [w.part]. *)
let[@def] shares_point (s : side) (r : side) = crosses s r || lies_on s.a r || lies_on s.b r || lies_on r.a s || lies_on r.b s

(* A corner of [s] that is in the outline [o]: the corner at [at], and [w] says where in [o] it is. *)
let[@def] holds_corner (o : outline) (s : shape) (at : place) (w : witness) = match corner_at s at with Some c -> is_in c o w | None -> false
let[@def] holds_no_corner (o : outline) (s : shape) (at : place) (w : witness) = match corner_at s at with Some c -> is_out c o w | None -> true

(* Why a body and a shape have a point in common: a corner of the shape in the body, a corner of the body in the shape when that is an
   outline, or two sides, by their numbers. *)
type common = Of_shape of place * witness | Of_body of place * witness | Of_sides of t * t
let[@def] corners_common (body : outline) (s : shape) (why : common) =
  match why with
  | Of_shape (at, w) -> holds_corner body s at w
  | Of_body (at, w) -> (match s with Line _ -> false | Outline o -> holds_corner o (Outline body) at w)
  | Of_sides _ -> false
let[@def] no_corners_common (body : outline) (s : shape) (at : place) (w : witness) =
  holds_no_corner body s at w && (match s with Line _ -> true | Outline o -> holds_no_corner o (Outline body) at w)

let[@def] has_common (body : outline) (s : shape) (why : common) =
  match why with
  | Of_sides (i, j) -> (match item (outline_sides body) i, item (shape_sides s) j with Some a, Some b -> shares_point a b | _ -> false)
  | _ -> corners_common body s why
let[@def] has_no_common (body : outline) (s : shape) (at : place) (w : witness) (i : t) (j : t) =
  no_corners_common body s at w && (match item (outline_sides body) i, item (shape_sides s) j with Some a, Some b -> not (shares_point a b) | _ -> true)

(* [d] is the square of the distance: 0 for a corner of one in the other, and otherwise that of a pair of sides, [why], and no other pair,
   [i] and [j], is nearer. Without a pair there is no distance. *)
let[@def] distance_says (k : scales) (body : outline) (s : shape) (d : square option) (why : common) (at : place) (w : witness) (i : t) (j : t) : bool @ ghost = ghost_ (
  let l = outline_sides body in let m = shape_sides s in
  match d with
  | None -> no_corners_common body s at w && (match item l i, item m j with Some _, Some _ -> false | _ -> true)
  | Some d ->
    is_square d
    && (match why with
        | Of_sides (i', j') ->
          no_corners_common body s at w
          && (match item l i', item m j' with Some a, Some b -> apart_says (on_the_map k a) (on_the_map k b) d | _ -> false)
          && (match item l i, item m j with Some a, Some b -> not_nearer (on_the_map k a) (on_the_map k b) d | _ -> true)
        | _ -> corners_common body s why && d.above = 0Z))
