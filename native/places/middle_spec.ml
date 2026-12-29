(* The point that stands for a village, section 7 of the rule. Definition. A fraction is a place of ../overlaps/area_spec.ml, [above] / [below], and
   the fractions are sorted there. *)
open Bigint
open Form_spec
open Shape_spec

(* {1 The level}  Each corner of a part is where one of its edges begins. *)

let[@def] height (e : edge) : t = big e.from.y
let[@def] rec lowest (l : edge list) (y : t) : t = match l with [] -> y | e :: later -> lowest later (if height e < y then height e else y)
let[@def] rec highest (l : edge list) (y : t) : t = match l with [] -> y | e :: later -> highest later (if y < height e then height e else y)
(* [twice] is two times the height in the middle. The highest corner that is not above it, and the lowest that is. *)
let[@def] rec below (l : edge list) (twice : t) : t option =
  match l with [] -> None | e :: later ->
    (match below later twice with None -> if 2Z * height e <= twice then Some (height e) else None | Some y -> if 2Z * height e <= twice && y < height e then Some (height e) else Some y)
let[@def] rec above (l : edge list) (twice : t) : t option =
  match l with [] -> None | e :: later ->
    (match above later twice with None -> if twice < 2Z * height e then Some (height e) else None | Some y -> if twice < 2Z * height e && height e < y then Some (height e) else Some y)
(* Two times the level. *)
let[@def] level (l : edge list) : t option =
  match l with [] -> None | e :: later ->
    let twice = lowest later (height e) + highest later (height e) in
    (match below l twice with None -> None | Some y -> (match above l twice with None -> None | Some z -> Some (y + z)))

(* {1 Pieces} *)

(* Where the line from [p] up to [q] is at the level: p.x + (level - p.y) (q.x - p.x) / (q.y - p.y). *)
let[@def] at_level (level : t) (p : corner) (q : corner) : Area_spec.place =
  let rise = 2Z * (big q.y - big p.y) in { Area_spec.above = big p.x * rise + (level - 2Z * big p.y) * (big q.x - big p.x); below = rise; of_part = 0Z }
let[@def] rec crossings (level : t) (l : edge list) : Area_spec.place list =
  match l with
  | [] -> []
  | e :: later ->
    if 2Z * big e.from.y < level && level < 2Z * big e.upto.y then at_level level e.from e.upto :: crossings level later
    else if 2Z * big e.upto.y < level && level < 2Z * big e.from.y then at_level level e.upto e.from :: crossings level later
    else crossings level later

type piece = { west : Area_spec.place; east : Area_spec.place; at : t }
(* The width is [wide_above] / [wide_below]. *)
let[@def] wide_above (p : piece) : t = p.east.Area_spec.above * p.west.Area_spec.below - p.west.Area_spec.above * p.east.Area_spec.below
let[@def] wide_below (p : piece) : t = p.east.Area_spec.below * p.west.Area_spec.below
let[@def] wider (p : piece) (q : piece) : bool = wide_above q * wide_below p < wide_above p * wide_below q
(* [p] takes the place of the one so far. *)
let[@def] takes (p : piece) (so_far : piece option) : bool = match so_far with None -> 0Z < wide_above p | Some q -> wider p q
(* The first with the second, the third with the fourth, and so on, from the west. *)
let[@def] rec widest (at : t) (l : Area_spec.place list) (so_far : piece option) : piece option =
  match l with
  | [] -> so_far
  | west :: later -> (match later with [] -> so_far | east :: rest -> let p = { west; east; at } in widest at rest (if takes p so_far then Some p else so_far))
let[@def] rec widest_of (o : outline) (so_far : piece option) : piece option =
  match o with
  | [] -> so_far
  | p :: later ->
    let l = part_edges p [] in
    widest_of later (match level l with None -> so_far | Some at -> widest at (Area_spec.sorted (crossings at l)) so_far)

let[@def] middle (p : piece) : cell list =
  [ N (nearest (p.west.Area_spec.above * p.east.Area_spec.below + p.east.Area_spec.above * p.west.Area_spec.below) (2Z * wide_below p)); N (nearest p.at 2Z) ]
let[@def] answer (q : question) : cell list list =
  match q.one with [] -> [] | h :: _ -> [ (match widest_of (Region_spec.shape_of h) None with None -> [ M; M ] | Some p -> middle p) ]
