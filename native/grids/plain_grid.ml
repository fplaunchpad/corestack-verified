(* The second statement of section 2. The area that two outlines share is [shared_area] of cell_spec.ml here too: the laws of area_laws.ml say in points and
   trapezia what it is. Everything around it is said anew. *)
open Bigint
open Plain
type spot = Outline_spec.corner
type loop = spot list
type region = loop list list
type area = Cell_spec.fraction

(* {1 Points}  A line from (x, y) to the east passes a side from [a] to [b] when one end is at the height y or below it and the other is above it, and the
   side is to the east of x at this height. This is multiplied out, so that nothing is divided. *)

let[@def] is_passed (a : spot) (b : spot) (x : t) (y : t) : bool =
  let up = b.Outline_spec.y - a.Outline_spec.y in let there = a.Outline_spec.x * up + (y - a.Outline_spec.y) * (b.Outline_spec.x - a.Outline_spec.x) in
  (a.Outline_spec.y <= y && y < b.Outline_spec.y && x * up < there) || (b.Outline_spec.y <= y && y < a.Outline_spec.y && there < x * up)
(* The sides from [from] on, and at last back to [first]. *)
let[@def] rec passed_from (first : spot) (from : spot) (later : loop) (x : t) (y : t) : t =
  match later with [] -> yes (is_passed from first x y) | c :: rest -> passed_from first c rest x y + yes (is_passed from c x y)
let[@def] passed_of (r : loop) (x : t) (y : t) : t = match r with [] -> 0Z | c :: rest -> passed_from c c rest x y
let[@def] rec passed_of_part (p : loop list) (x : t) (y : t) : t = match p with [] -> 0Z | r :: rest -> passed_of_part rest x y + passed_of r x y
(* A point is in a part when an odd number of its sides is passed, and in a region when it is in one of its parts. *)
let[@def] rec is_inside (o : region) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> is_inside rest x y || passed_of_part p x y mod 2Z = 1Z

(* {1 Shapes} *)

let[@def] rec first_loops (n : t) (p : loop list) : loop list = if n <= 0Z then [] else match p with [] -> [] | r :: rest -> r :: first_loops (n - 1Z) rest
let[@def] rec outer_loops (o : region) : region = match o with [] -> [] | p :: rest -> first_loops 1Z p :: outer_loops rest
let[@def] rec alone (o : region) : region list = match o with [] -> [] | p :: rest -> [ p ] :: alone rest
let[@def] shapes_said (apart : bool) (filled : bool) (o : region) : region list = if apart then alone (if filled then outer_loops o else o) else [ (if filled then outer_loops o else o) ]

(* {1 The frame}  The smallest and the largest number of each direction. *)

type direction = Eastward | Northward
let[@def] measured (d : direction) (c : spot) : t = match d with Eastward -> c.Outline_spec.x | Northward -> c.Outline_spec.y
let[@def] rec loop_numbers (d : direction) (r : loop) : t list = match r with [] -> [] | c :: rest -> measured d c :: loop_numbers d rest
let[@def] rec part_numbers (d : direction) (p : loop list) : t list = match p with [] -> [] | r :: rest -> follow (loop_numbers d r) (part_numbers d rest)
let[@def] rec region_numbers (d : direction) (o : region) : t list = match o with [] -> [] | p :: rest -> follow (part_numbers d p) (region_numbers d rest)
(* The smallest of the first and the others, and the largest. *)
let[@def] rec smallest (v : t) (l : t list) : t = match l with [] -> v | w :: rest -> smallest (if v <= w then v else w) rest
let[@def] rec largest (v : t) (l : t list) : t = match l with [] -> v | w :: rest -> largest (if w <= v then v else w) rest
type extent = { from_ : t; upto_ : t }
let[@def] extent_of (d : direction) (o : region) : extent option = match region_numbers d o with [] -> None | v :: rest -> Some { from_ = smallest v rest; upto_ = largest v rest }
(* How many squares there are in a direction. *)
let[@def] squares_in (side : t) (e : extent) : t = (e.upto_ - e.from_) / side + 1Z

(* {1 Squares}  They are numbered from 0: first those of the first column from the south to the north, then the next column. *)

let[@def] rectangle (west : t) (south : t) (east : t) (north : t) : region =
  [ [ [ { Outline_spec.x = west; y = south }; { Outline_spec.x = east; y = south }; { Outline_spec.x = east; y = north }; { Outline_spec.x = west; y = north } ] ] ]
let[@def] square_said (side : t) (e : extent) (n : extent) (i : t) (j : t) : region =
  let west = e.from_ + side * i in let south = n.from_ + side * j in rectangle west south (west + side) (south + side)
type square_kept = { column : t; row_ : t; has_ : area }
let[@def] enough (side : t) (least : t) (a : area) : bool = 0Z <= 1_000Z * a.Cell_spec.n - least * side * side * a.Cell_spec.d
(* The squares from number [k] on. *)
let[@def] rec squares_from (o : region) (side : t) (least : t) (e : extent) (n : extent) (k : t) : square_kept list =
  let rows = squares_in side n in
  if squares_in side e * rows <= k || rows <= 0Z then []
  else
    let i = k / rows in let j = k mod rows in let a = Cell_spec.shared_area o (square_said side e n i j) in let later = squares_from o side least e n (k + 1Z) in
    if enough side least a then { column = i; row_ = j; has_ = a } :: later else later
[@@decreases let rows = squares_in side n in if squares_in side e * rows <= k then 0Z else squares_in side e * rows - k]

(* {1 The answer} *)

let[@def] rec squares_said (side : t) (l : square_kept list) : t list =
  match l with [] -> [] | c :: rest -> c.column :: c.row_ :: rounded (c.has_.Cell_spec.n * 1_000_000Z) (c.has_.Cell_spec.d * side * side) :: squares_said side rest
(* What remains of an area when that of each square is taken away. *)
let[@def] rec remains (a : area) (l : square_kept list) : area =
  match l with
  | [] -> a
  | c :: rest -> remains { Cell_spec.n = a.Cell_spec.n * c.has_.Cell_spec.d - c.has_.Cell_spec.n * a.Cell_spec.d; d = a.Cell_spec.d * c.has_.Cell_spec.d } rest
let[@def] left_said (whole : area) (l : square_kept list) : t option =
  let r = remains whole l in if whole.Cell_spec.n = 0Z then None else Some (rounded (r.Cell_spec.n * whole.Cell_spec.d * 1_000_000Z) (r.Cell_spec.d * whole.Cell_spec.n))
let[@def] shape_said (side : t) (least : t) (o : region) : t list =
  match extent_of Eastward o, extent_of Northward o with
  | Some e, Some n ->
    let l = squares_from o side least e n 0Z in
    amount l :: follow (squares_said side l) (maybe_said (left_said (Cell_spec.shared_area o (rectangle e.from_ n.from_ e.upto_ n.upto_)) l))
  | _ -> 0Z :: maybe_said None
let[@def] rec all_said (side : t) (least : t) (l : region list) : t list = match l with [] -> [] | o :: rest -> follow (shape_said side least o) (all_said side least rest)
let[@def] grid_said (apart : bool) (filled : bool) (side : t) (least : t) (o : region) : t list = let l = shapes_said apart filled o in amount l :: all_said side least l

(* {1 Refusals} *)

let[@def] rec things_in_part (p : loop list) : t = match p with [] -> 0Z | r :: rest -> things_in_part rest + amount r + 1Z
let[@def] rec things_in (o : region) : t = match o with [] -> 1Z | p :: rest -> things_in rest + things_in_part p + 1Z
let[@def] squares_of (side : t) (o : region) : t = match extent_of Eastward o, extent_of Northward o with Some e, Some n -> squares_in side e * squares_in side n | _ -> 0Z
let[@def] rec squares_of_all (side : t) (l : region list) : t = match l with [] -> 0Z | o :: rest -> squares_of_all side rest + squares_of side o
let[@def] grid_reasons (apart : bool) (filled : bool) (side : t) (least : t) (o : region) : reason list =
  [ { given_out = [ 20Z ]; holds_ = 100_000_000Z < things_in o }; { given_out = [ 21Z ]; holds_ = out 1Z side 1_000_000_000_000_000Z }; { given_out = [ 22Z ]; holds_ = out 1Z least 1_000Z };
    { given_out = [ 23Z ];
      holds_ = some_out (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z (region_numbers Eastward o) || some_out (-60_000_000_000_000_000Z) 60_000_000_000_000_000Z (region_numbers Northward o) };
    { given_out = [ 24Z ]; holds_ = 10_000_000Z < squares_of_all side (shapes_said apart filled o) } ]
