(* Section 7 of the rule a second time: no longitudes are sorted here. A piece is known by how many crossings are at or west of its west end. *)
open Form_spec
open Shapes_plain
module A = Area_spec

(* {1 The level of a part}  [l] are the sides of the part, so each of its corners is the beginning of one. *)

type sought = Lowest | Highest | Below of Bigint.t | Above of Bigint.t
(* The latitude [y] can be the one sought: of those that are at most half of [m] the highest, and of those above it the lowest. *)
let[@def] can_be (s : sought) (y : Bigint.t) : bool = match s with Below m -> Bigint.( <= ) (Bigint.add y y) m | Above m -> Bigint.( < ) m (Bigint.add y y) | _ -> true
let[@def] at_least_as (s : sought) (y : Bigint.t) (z : Bigint.t) : bool =
  match s with Lowest -> Bigint.( <= ) y z | Highest -> Bigint.( <= ) z y | Below _ -> not (can_be s z) || Bigint.( <= ) z y | Above _ -> not (can_be s z) || Bigint.( <= ) y z
let[@def] rec as_all (s : sought) (y : Bigint.t) (l : side list) : bool = match l with [] -> true | t :: later -> as_all s y later && at_least_as s y (big t.a.y)
let[@def] rec found (s : sought) (all : side list) (l : side list) : Bigint.t option =
  match l with [] -> None | t :: later -> let y = big t.a.y in if can_be s y && as_all s y all then Some y else found s all later
let[@def] seek (s : sought) (l : side list) : Bigint.t option = found s l l
(* Two times the level. *)
let[@def] level (l : side list) : Bigint.t option =
  match seek Lowest l with
  | None -> None
  | Some lo ->
    (match seek Highest l with
     | None -> None
     | Some hi ->
       let mid = Bigint.add lo hi in
       (match seek (Below mid) l with None -> None | Some y -> (match seek (Above mid) l with None -> None | Some z -> Some (Bigint.add y z))))

(* {1 Pieces}  A longitude is a fraction, as sides cross the level between two units. *)

(* Where the side crosses the level, as the mean of its ends: each has the weight of the other one's distance from the level. *)
let[@def] crossing (twice : Bigint.t) (s : side) : A.fraction option =
  let v = Bigint.sub twice (Bigint.mul 2Z (big s.a.y)) in let w = Bigint.sub (Bigint.mul 2Z (big s.b.y)) twice in
  let n = Bigint.add (Bigint.mul (big s.a.x) w) (Bigint.mul (big s.b.x) v) in
  if Bigint.( < ) 0Z v && Bigint.( < ) 0Z w then Some { A.n; d = Bigint.add v w } else if Bigint.( < ) v 0Z && Bigint.( < ) w 0Z then Some { A.n = Bigint.neg n; d = Bigint.neg (Bigint.add v w) } else None
let[@def] rec crossed (twice : Bigint.t) (l : side list) : A.fraction list = match l with [] -> [] | s :: later -> (match crossing twice s with None -> crossed twice later | Some x -> x :: crossed twice later)

(* How many are at [x] or west of it. *)
let[@def] rec up_to (x : A.fraction) (l : A.fraction list) : Bigint.t = match l with [] -> 0Z | y :: later -> Bigint.add (up_to x later) (if is_more y x then 0Z else 1Z)
let[@def] rec some_between (w : A.fraction) (e : A.fraction) (l : A.fraction list) : bool = match l with [] -> false | y :: later -> some_between w e later || (is_more y w && is_more e y)
(* From the crossing [w] to the next one in the east, [e], when an odd number is not east of [w]. *)
let[@def] is_piece (l : A.fraction list) (w : A.fraction) (e : A.fraction) : bool = is_more e w && not (some_between w e l) && odd (up_to w l)

type piece = { west : A.fraction; east : A.fraction; twice : Bigint.t }
let[@def] width (p : piece) : A.fraction = { A.n = Bigint.sub (Bigint.mul p.east.A.n p.west.A.d) (Bigint.mul p.west.A.n p.east.A.d); d = Bigint.mul p.west.A.d p.east.A.d }
(* Of two pieces of a part the wider one, and of equal ones the one in the west. Of two parts the first, unless the other has a wider one. *)
let[@def] goes_before (p : piece) (q : piece) : bool = is_more (width p) (width q) || (not (is_more (width q) (width p)) && is_more q.west p.west)
let[@def] in_part (p : piece option) (q : piece option) : piece option = match p with None -> q | Some a -> (match q with None -> p | Some b -> if goes_before b a then q else p)
let[@def] of_parts (p : piece option) (q : piece option) : piece option = match p with None -> q | Some a -> (match q with None -> p | Some b -> if is_more (width b) (width a) then q else p)
let[@def] rec from_west (twice : Bigint.t) (all : A.fraction list) (w : A.fraction) (l : A.fraction list) : piece option =
  match l with [] -> None | e :: later -> in_part (if is_piece all w e then Some { west = w; east = e; twice } else None) (from_west twice all w later)
let[@def] rec best_piece (twice : Bigint.t) (all : A.fraction list) (l : A.fraction list) : piece option =
  match l with [] -> None | w :: later -> in_part (from_west twice all w all) (best_piece twice all later)
let[@def] rec widest (o : outline) : piece option =
  match o with
  | [] -> None
  | p :: later -> let l = ring_sides p [] in of_parts (match level l with None -> None | Some twice -> let c = crossed twice l in best_piece twice c c) (widest later)

let[@def] near_to (c : cell) (a : Bigint.t) (b : Bigint.t) : bool = match c with Shape_spec.M -> false | Shape_spec.N v -> is_nearest a b v
let[@def] row_says (o : outline) (r : cell list) : bool =
  match r with
  | [] -> false
  | x :: more ->
    (match more with
     | [] -> false
     | y :: more ->
       (match more with [] -> true | _ -> false)
       && (match widest o with
           | None -> is_missing x && is_missing y
           | Some p -> near_to y p.twice 2Z && near_to x (Bigint.add (Bigint.mul p.west.A.n p.east.A.d) (Bigint.mul p.east.A.n p.west.A.d)) (Bigint.mul 2Z (Bigint.mul p.west.A.d p.east.A.d))))
let[@def] answers (l : line list) (a : cell list list) : bool =
  match l with [] -> false | h :: more -> (match more with [] -> true | _ -> false) && (match a with [] -> false | r :: rest -> row_says (parts_of h) r && (match rest with [] -> true | _ -> false))
