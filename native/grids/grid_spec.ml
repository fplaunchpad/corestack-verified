(* Section 2: the cells of a grid over an outline, what each shares with it, and what is left. Definition. *)
open Bigint
open Basic_spec
open Outline_spec
open Cell_spec

(* {1 Shapes} *)

let[@def] first_ring (p : part) : part = match p with [] -> [] | r :: _ -> [ r ]
let[@def] rec first_rings (o : outline) : outline = match o with [] -> [] | p :: rest -> first_ring p :: first_rings rest
let[@def] rec each_part (o : outline) : outline list = match o with [] -> [] | p :: rest -> [ p ] :: each_part rest
let[@def] shapes_of (by_parts : bool) (fill : bool) (o : outline) : outline list = let o = if fill then first_rings o else o in if by_parts then each_part o else [ o ]

(* {1 The grid of a shape}  [f] is its frame, and [side] is above 0. *)

let[@def] box_outline (q : box) : outline = [ [ [ { x = q.west; y = q.south }; { x = q.east; y = q.south }; { x = q.east; y = q.north }; { x = q.west; y = q.north } ] ] ]
let[@def] grid_square (f : box) (side : t) (i : t) (j : t) : box =
  { west = f.west + i * side; east = f.west + (i + 1Z) * side; south = f.south + j * side; north = f.south + (j + 1Z) * side }
let[@def] last_i (f : box) (side : t) : t = (f.east - f.west) / side
let[@def] last_j (f : box) (side : t) : t = (f.north - f.south) / side
let[@def] cell_count (side : t) (o : outline) : t = match frame o with None -> 0Z | Some f -> (last_i f side + 1Z) * (last_j f side + 1Z)
let[@def] rec cells_of_all (side : t) (l : outline list) : t = match l with [] -> 0Z | o :: rest -> cell_count side o + cells_of_all side rest

(* {1 The cells that are kept}  by i and then by j, each with the area that it shares with the shape. *)

type kept = { i_ : t; j_ : t; shared : fraction }
let[@def] is_enough (side : t) (least_ : t) (a : fraction) : bool = least_ * (side * side) * a.d <= 1_000Z * a.n
let[@def] rec kept_from (o : outline) (f : box) (side : t) (least_ : t) (i : t) (j : t) (more : kept list) : kept list =
  if last_j f side < j then more
  else
    let shared = shared_area o (box_outline (grid_square f side i j)) in let later = kept_from o f side least_ i (j + 1Z) more in
    if is_enough side least_ shared then { i_ = i; j_ = j; shared } :: later else later
[@@decreases if last_j f side < j then 0Z else last_j f side + 1Z - j]
let[@def] rec all_kept (o : outline) (f : box) (side : t) (least_ : t) (i : t) : kept list = if last_i f side < i then [] else kept_from o f side least_ i 0Z (all_kept o f side least_ (i + 1Z))
[@@decreases if last_i f side < i then 0Z else last_i f side + 1Z - i]

(* {1 The answer} *)

(* a / b in millionths. *)
let[@def] millionths (a : fraction) (b : fraction) : t = nearest (1_000_000Z * (a.n * b.d)) (a.d * b.n)
let[@def] rec kept_sum (l : kept list) : fraction = match l with [] -> nothing () | c :: rest -> plus c.shared (kept_sum rest)
let[@def] rec kept_written (side : t) (l : kept list) (more : t list) : t list =
  match l with [] -> more | c :: rest -> c.i_ :: c.j_ :: millionths c.shared { n = side * side; d = 1Z } :: kept_written side rest more
let[@def] less (a : fraction) (b : fraction) : fraction = { n = a.n * b.d - b.n * a.d; d = a.d * b.d }
(* Of the area of the shape, which is what its frame shares with it, the part that is in no kept cell. *)
let[@def] left_out (whole : fraction) (l : kept list) : t option = if whole.n = 0Z then None else Some (millionths (less whole (kept_sum l)) whole)
let[@def] shape_answer (side : t) (least_ : t) (o : outline) (more : t list) : t list =
  match frame o with
  | None -> 0Z :: 0Z :: more
  | Some f -> let l = all_kept o f side least_ 0Z in long_ l :: kept_written side l (maybe_written (left_out (shared_area o (box_outline f)) l) more)
let[@def] rec shapes_answer (side : t) (least_ : t) (l : outline list) : t list = match l with [] -> [] | o :: rest -> shape_answer side least_ o (shapes_answer side least_ rest)
let[@def] cells_answer (by_parts : bool) (fill : bool) (side : t) (least_ : t) (o : outline) : t list = let l = shapes_of by_parts fill o in long_ l :: shapes_answer side least_ l

(* {1 Refusals} *)

(* The outline, its parts, their rings and corners, each counted as one. *)
let[@def] rec rings_long (p : part) : t = match p with [] -> 0Z | r :: rest -> 1Z + long_ r + rings_long rest
let[@def] rec parts_long (o : outline) : t = match o with [] -> 0Z | p :: rest -> 1Z + rings_long p + parts_long rest
let[@def] corner_right (c : corner) : bool = from_to (-180_000_000_000_000_000Z) c.x 180_000_000_000_000_000Z && from_to (-60_000_000_000_000_000Z) c.y 60_000_000_000_000_000Z
let[@def] rec ring_right (r : ring) : bool = match r with [] -> true | c :: rest -> corner_right c && ring_right rest
let[@def] rec part_right (p : part) : bool = match p with [] -> true | r :: rest -> ring_right r && part_right rest
let[@def] rec outline_right (o : outline) : bool = match o with [] -> true | p :: rest -> part_right p && outline_right rest
