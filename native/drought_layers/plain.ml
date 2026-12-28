(* The rule a second time, first half: what the numbers of a line are by their places alone, which lines are a question, and why one is refused. The
   answers are in plain_figures.ml and plain_maps.ml. Nothing of question_spec.ml, which reads, refuses and answers, is used in these three files, and of
   the definitions only the names of types and what the README lists. Number 0 is the first of a line. *)
open Bigint
open Figure_spec
open Geometry_spec
open Map_spec

(* {1 The numbers of a list} *)

let[@def] rec amount (l : t list) : t = match l with [] -> 0Z | _ :: rest -> amount rest + 1Z
(* 0 behind the end. *)
let[@def] rec number_at (l : t list) (i : t) : t = match l with [] -> 0Z | v :: rest -> if i <= 0Z then v else number_at rest (i - 1Z)
let[@def transparent] inside (low : t) (v : t) (high : t) = not (v < low) && not (high < v)

(* {1 What stands at a place} *)

(* A ring at place [p]: how many corners, and then x and y of each. *)
let[@def] corner_at (l : t list) (p : t) : corner = { Area_spec.x = number_at l p; y = number_at l (p + 1Z) }
let[@def] rec corners_from (l : t list) (p : t) (n : t) : ring = if n < 1Z then [] else corner_at l p :: corners_from l (p + 2Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] ring_end (l : t list) (p : t) : t = p + 1Z + 2Z * number_at l p
(* A part: how many rings, and then the rings. An outline is so many parts, and a list of outlines so many outlines. [p] is the place of the first
   of [n]. *)
let[@def] rec rings_from (l : t list) (p : t) (n : t) : part = if n < 1Z then [] else corners_from l (p + 1Z) (number_at l p) :: rings_from l (ring_end l p) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec rings_end (l : t list) (p : t) (n : t) : t = if n < 1Z then p else rings_end l (ring_end l p) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec parts_from (l : t list) (p : t) (n : t) : outline = if n < 1Z then [] else rings_from l (p + 1Z) (number_at l p) :: parts_from l (rings_end l (p + 1Z) (number_at l p)) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec parts_end (l : t list) (p : t) (n : t) : t = if n < 1Z then p else parts_end l (rings_end l (p + 1Z) (number_at l p)) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec outlines_from (l : t list) (p : t) (n : t) : outline list =
  if n < 1Z then [] else parts_from l (p + 1Z) (number_at l p) :: outlines_from l (parts_end l (p + 1Z) (number_at l p)) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec outlines_end (l : t list) (p : t) (n : t) : t = if n < 1Z then p else outlines_end l (parts_end l (p + 1Z) (number_at l p)) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]

(* Every count is there and at least 0, and what it counts is there. *)
let[@def] rec rings_fit (l : t list) (p : t) (n : t) : bool = n = 0Z || (0Z < n && p < amount l && 0Z <= number_at l p && ring_end l p <= amount l && rings_fit l (ring_end l p) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec parts_fit (l : t list) (p : t) (n : t) : bool =
  n = 0Z || (0Z < n && p < amount l && rings_fit l (p + 1Z) (number_at l p) && parts_fit l (rings_end l (p + 1Z) (number_at l p)) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec outlines_fit (l : t list) (p : t) (n : t) : bool =
  n = 0Z || (0Z < n && p < amount l && parts_fit l (p + 1Z) (number_at l p) && outlines_fit l (parts_end l (p + 1Z) (number_at l p)) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]

(* A member of a group: group, weight, 1 and the value or 0 and 0; and for the ratio, with [width] 6, the same for the second value. *)
let[@def] mark_at (l : t list) (p : t) : value = if number_at l p = 0Z then Missing else Known (number_at l (p + 1Z))
let[@def] rec members_from (l : t list) (width : t) (p : t) (n : t) : member list =
  if n < 1Z then []
  else { group = number_at l p; weight = number_at l (p + 1Z); first = mark_at l (p + 2Z); second = (if width = 6Z then mark_at l (p + 4Z) else Missing) } :: members_from l width (p + width) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] mark_fits (l : t list) (p : t) : bool = number_at l p = 1Z || (number_at l p = 0Z && number_at l (p + 1Z) = 0Z)
let[@def] rec marks_fit (l : t list) (width : t) (p : t) (n : t) : bool = n < 1Z || (mark_fits l (p + 2Z) && (width <> 6Z || mark_fits l (p + 4Z)) && marks_fit l width (p + width) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]

(* Three numbers for a fraction: 1, p and q, or 0, 0 and 1. *)
let[@def] rec fractions_from (l : t list) (p : t) (n : t) : fraction list =
  if n < 1Z then [] else (if number_at l p = 0Z then No_number else Over (number_at l (p + 1Z), number_at l (p + 2Z))) :: fractions_from l (p + 3Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec fractions_fit (l : t list) (p : t) (n : t) : bool =
  n < 1Z || (((number_at l p = 1Z && 1Z <= number_at l (p + 2Z)) || (number_at l p = 0Z && number_at l (p + 1Z) = 0Z && number_at l (p + 2Z) = 1Z)) && fractions_fit l (p + 3Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]

let[@def] rec numbers_from (l : t list) (p : t) (n : t) : t list = if n < 1Z then [] else number_at l p :: numbers_from l (p + 1Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
(* A tile: h, v, made, its rows, its columns, and the values row by row. *)
let[@def] tile_end (l : t list) (p : t) : t = p + 5Z + number_at l (p + 3Z) * number_at l (p + 4Z)
let[@def] rec tiles_from (l : t list) (p : t) (n : t) : tile list =
  if n < 1Z then []
  else
    { h = number_at l p; v = number_at l (p + 1Z); made = number_at l (p + 2Z); high = number_at l (p + 3Z); wide = number_at l (p + 4Z); values = numbers_from l (p + 5Z) (number_at l (p + 3Z) * number_at l (p + 4Z)) }
    :: tiles_from l (tile_end l p) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec tiles_fit (l : t list) (p : t) (n : t) : bool =
  (n = 0Z && p = amount l) || (0Z < n && p + 5Z <= amount l && 0Z <= number_at l (p + 3Z) && 0Z <= number_at l (p + 4Z) && tile_end l p <= amount l && tiles_fit l (tile_end l p) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]

(* {1 Which lines are a question} *)

let[@def] width_of (l : t list) : t = if number_at l 1Z = 2Z then 6Z else 4Z
let[@def] is_question (l : t list) : bool =
  let n = amount l in let v (i : t) = number_at l i in let kind = v 0Z in
  (kind = 1Z && 2Z <= n && outlines_fit l 2Z (v 1Z) && outlines_end l 2Z (v 1Z) = n)
  || (kind = 2Z && 8Z <= n && inside 0Z (v 1Z) 1Z && outlines_fit l 8Z (v 7Z) && outlines_end l 8Z (v 7Z) = n)
  || (kind = 3Z && 6Z <= n && inside 1Z (v 1Z) 3Z && inside 0Z (v 2Z) 2Z && n = 6Z + width_of l * v 5Z && marks_fit l (width_of l) 6Z (v 5Z))
  || (kind = 4Z && 8Z <= n && inside 0Z (v 1Z) 1Z && inside 0Z (v 2Z) 1Z && inside 0Z (v 4Z) 2Z && 1Z <= v 6Z && (v 4Z <> 0Z || (v 5Z = 0Z && v 6Z = 1Z)) && n = 8Z + 3Z * v 7Z && fractions_fit l 8Z (v 7Z))
  || (kind = 5Z && 6Z <= n && parts_fit l 6Z (v 5Z) && parts_end l 6Z (v 5Z) = n)
  || (kind = 6Z && 0Z <= v 7Z && 9Z + v 7Z <= n && tiles_fit l (9Z + v 7Z) (v (8Z + v 7Z)))

(* {1 Why a question is refused}  Each reason alone. *)

let[@def] far_off (v : t) : bool = v < -100_000_000_000_000_000_000_000Z || 100_000_000_000_000_000_000_000Z < v
let[@def] rec far_corner (r : ring) : bool = match r with [] -> false | c :: rest -> far_corner rest || far_off c.Area_spec.x || far_off c.Area_spec.y
let[@def] rec far_ring (p : part) : bool = match p with [] -> false | r :: rest -> far_ring rest || far_corner r
let[@def] rec far_part (o : outline) : bool = match o with [] -> false | p :: rest -> far_part rest || far_ring p
let[@def] rec far_outline (l : outline list) : bool = match l with [] -> false | o :: rest -> far_outline rest || far_part o
let[@def] odd_grid (side : t) (x0 : t) (y0 : t) : bool = side < 2Z || 100_000_000_000_000_000_000Z < side || 2Z * (side / 2Z) < side || far_off x0 || far_off y0

(* Every corner of the outline, one after the other. *)
let[@def] rec joined (a : ring) (b : ring) : ring = match a with [] -> b | c :: rest -> c :: joined rest b
let[@def] rec part_corners (p : part) : ring = match p with [] -> [] | r :: rest -> joined r (part_corners rest)
let[@def] rec all_corners (o : outline) : ring = match o with [] -> [] | p :: rest -> joined (part_corners p) (all_corners rest)
(* The least x and y among a corner and others, and the largest. *)
let[@def] rec west_most (v : t) (r : ring) : t = match r with [] -> v | c :: rest -> west_most (if c.Area_spec.x < v then c.Area_spec.x else v) rest
let[@def] rec east_most (v : t) (r : ring) : t = match r with [] -> v | c :: rest -> east_most (if v < c.Area_spec.x then c.Area_spec.x else v) rest
let[@def] rec south_most (v : t) (r : ring) : t = match r with [] -> v | c :: rest -> south_most (if c.Area_spec.y < v then c.Area_spec.y else v) rest
let[@def] rec north_most (v : t) (r : ring) : t = match r with [] -> v | c :: rest -> north_most (if v < c.Area_spec.y then c.Area_spec.y else v) rest
(* The part of the grid for the mask, from the corner [c] and the others: its first column and the first after it, and the same for rows. *)
let[@def] first_column (l : t list) (c : corner) (r : ring) : t = (west_most c.Area_spec.x r - number_at l 4Z - number_at l 2Z) / number_at l 1Z
let[@def] next_column (l : t list) (c : corner) (r : ring) : t = (east_most c.Area_spec.x r + number_at l 4Z - number_at l 2Z + number_at l 1Z - 1Z) / number_at l 1Z
let[@def] first_row (l : t list) (c : corner) (r : ring) : t = (number_at l 3Z - north_most c.Area_spec.y r - number_at l 4Z) / number_at l 1Z
let[@def] next_row (l : t list) (c : corner) (r : ring) : t = (number_at l 3Z - south_most c.Area_spec.y r + number_at l 4Z + number_at l 1Z - 1Z) / number_at l 1Z

let[@def] rec odd_group (last : t) (l : member list) : bool = match l with [] -> false | m :: rest -> odd_group last rest || m.group <= 0Z || last < m.group
let[@def] rec odd_weight (l : member list) : bool = match l with [] -> false | m :: rest -> odd_weight rest || m.weight <= 0Z || 1_000_001Z <= m.weight
let[@def] odd_value (v : value) : bool = match v with Missing -> false | Known v -> v <= -1_000_000_000_001Z || 1_000_000_000_001Z <= v
let[@def] rec some_odd_value (l : member list) : bool = match l with [] -> false | m :: rest -> some_odd_value rest || odd_value m.first || odd_value m.second

let[@def] rec odd_bit (l : t list) : bool = match l with [] -> false | v :: rest -> odd_bit rest || not (inside 0Z v 1Z)
let[@def] is_wide (v : t) : bool = v < -2_147_483_648Z || 2_147_483_648Z <= v
let[@def] rec some_wide (l : t list) : bool = match l with [] -> false | v :: rest -> some_wide rest || is_wide v
let[@def] is_huge (v : t) : bool = v < -1_000_000_000_000_000_000Z || 1_000_000_000_000_000_000Z < v
let[@def] rec odd_tile (size : t) (l : tile list) : bool =
  match l with [] -> false | k :: rest -> odd_tile size rest || k.high <> size || k.wide <> size || is_huge k.h || is_huge k.v || is_huge k.made || some_wide k.values

let[@def] wrong (l : t list) (why : t) : bool =
  let v (i : t) = number_at l i in
  if why = 10Z then far_outline (outlines_from l 2Z (v 1Z))
  else if why = 11Z then v 1Z < 1Z || 1_000_000Z < v 1Z
  else if why = 20Z then odd_grid (v 2Z) (v 3Z) (v 4Z) || not (inside 1Z (v 5Z) 100_000Z) || not (inside 1Z (v 6Z) 100_000Z)
  else if why = 21Z then far_outline (outlines_from l 8Z (v 7Z))
  else if why = 22Z then v 7Z < 1Z || 1_000_000Z < v 7Z
  else if why = 30Z then 10_000_000Z < v 5Z || not (inside 1Z (v 4Z) 1_000_000Z)
  else if why = 31Z then odd_group (v 4Z) (members_from l (width_of l) 6Z (v 5Z))
  else if why = 32Z then odd_weight (members_from l (width_of l) 6Z (v 5Z))
  else if why = 33Z then some_odd_value (members_from l (width_of l) 6Z (v 5Z))
  else if why = 34Z then v 3Z <= 0Z || 1_000_001Z <= v 3Z
  else if why = 40Z then v 3Z <= 0Z || 1_000_001Z <= v 3Z
  else if why = 50Z then odd_grid (v 1Z) (v 2Z) (v 3Z)
  else if why = 51Z then far_part (parts_from l 6Z (v 5Z))
  else if why = 52Z then v 4Z <= -1Z || 100_000_000_000_000_000_001Z <= v 4Z
  else if why = 53Z then (match all_corners (parts_from l 6Z (v 5Z)) with [] -> true | _ -> false)
  else if why = 54Z then
    (match all_corners (parts_from l 6Z (v 5Z)) with [] -> false | c :: r -> 100_000Z < next_column l c r - first_column l c r || 100_000Z < next_row l c r - first_row l c r)
  else if why = 60Z then
    not (inside 1Z (v 1Z) 10_000Z && inside 1Z (v 2Z) 100_000Z && inside 1Z (v 3Z) 100_000Z && inside (-1_000_000_000Z) (v 4Z) 1_000_000_000Z && inside (-1_000_000_000Z) (v 5Z) 1_000_000_000Z)
  else if why = 61Z then v 7Z <> v 2Z * v 3Z || odd_bit (numbers_from l 8Z (v 7Z))
  else if why = 62Z then is_wide (v 6Z) || odd_tile (v 1Z) (tiles_from l (9Z + v 7Z) (v (8Z + v 7Z)))
  else false

(* The reasons of question [kind] are numbered from ten times [kind] on, in the order of the rule. *)
let[@def] last_reason (kind : t) : t = if kind = 1Z then 11Z else if kind = 2Z then 22Z else if kind = 3Z then 34Z else if kind = 4Z then 40Z else if kind = 5Z then 54Z else 62Z
(* None of the reasons [from] to [last] holds. *)
let[@def] rec none_holds (l : t list) (from : t) (last : t) : bool = last < from || (not (wrong l from) && none_holds l (from + 1Z) last)
[@@decreases if from <= last then last + 1Z - from else 0Z]
let[@def] is_refused (l : t list) (why : t) : bool =
  let kind = number_at l 0Z in inside (10Z * kind) why (last_reason kind) && wrong l why && none_holds l (10Z * kind) (why - 1Z)
let[@def] is_accepted (l : t list) : bool = let kind = number_at l 0Z in none_holds l (10Z * kind) (last_reason kind)
