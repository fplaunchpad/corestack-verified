(* Section 3 a second time. Of the definition the types are used, [grid_of], which lays the grid, and [region_enters], which says that an edge has a
   point in a pixel. raster_laws.ml says of these two what they mean, in words of its own. *)
open Bigint
open Fraction_spec
open Region_spec
open Raster_spec

(* {1 A place in an outline} *)

let[@def] is_odd (n : t) : bool = n mod 2Z = 1Z
(* An edge seen from the place. It counts when it goes up from the latitude of the place or below it to one above and has the place on its left, or
   down with the place on its right. [turn] is twice the area of the triangle of the two ends and the place. *)
let[@def] passes (a : point) (b : point) (s : spot) : bool =
  let k : t = s.size in let ax = a.x * k - s.sx in let ay = a.y * k - s.sy in let bx = b.x * k - s.sx in let by = b.y * k - s.sy in
  let turn = ax * by - bx * ay in (ay <= 0Z && 0Z < by && 0Z < turn) || (by <= 0Z && 0Z < ay && turn < 0Z)
(* How many edges count from corner [from] to the end of the ring and back to its [first] corner. *)
let[@def] rec around (first : point) (from : point) (rest : path) (s : spot) : t =
  match rest with [] -> if passes from first s then 1Z else 0Z | next :: more -> (if passes from next s then 1Z else 0Z) + around first next more s
let[@def] ring_has (p : path) (s : spot) : bool = match p with [] -> false | first :: rest -> is_odd (around first first rest s)
let[@def] rec rings_with (p : part) (s : spot) : t = match p with [] -> 0Z | r :: rest -> rings_with rest s + (if ring_has r s then 1Z else 0Z)
let[@def] rec has (l : region) (s : spot) : bool = match l with [] -> false | p :: rest -> is_odd (rings_with p s) || has rest s

(* {1 The pixels} *)

(* The centre, half-way between the west and the east side, and between the south and the north side. *)
let[@def] heart (g : grid) (r : t) (c : t) : spot =
  let s : t = g.side in { sx = (g.left + c * s) + (g.left + (c + 1Z) * s); sy = (g.top - (r + 1Z) * s) + (g.top - r * s); size = 2Z }
let[@def] is_for (t : take) (g : grid) (r : t) (c : t) (o : outline) : bool = has o.parts (heart g r c) || (match t with Touched -> region_enters g o.parts r c | Centre -> false)
let[@def] rec for_none (t : take) (g : grid) (r : t) (c : t) (l : outline list) : bool = match l with [] -> true | o :: rest -> not (is_for t g r c o) && for_none t g r c rest
(* [v] is the value of an outline that takes the pixel while none behind it does, or it is missing and none takes it. *)
let[@def] rec value_right (t : take) (g : grid) (r : t) (c : t) (l : outline list) (v : t) : bool =
  match l with
  | [] -> v + 1_000_000_000_000_000_000Z = 0Z
  | o :: rest -> if for_none t g r c rest && is_for t g r c o then v = o.value else value_right t g r c rest v
(* The values from pixel (r, c) on: along the row and then in the rows below it, up to the last one. *)
let[@def] rec values_from (t : take) (g : grid) (l : outline list) (r : t) (c : t) (a : t list) : bool =
  match a with
  | [] -> r = g.rows && c = 0Z
  | v :: rest -> r < g.rows && value_right t g r c l v && (if c + 1Z = g.cols then values_from t g l (r + 1Z) 0Z rest else values_from t g l r (c + 1Z) rest)
let[@def] map_right (m : map) (a : t list) : bool =
  match grid_of m, a with Grid g, rows :: cols :: rest -> rows = g.rows && cols = g.cols && values_from m.take g m.outlines 0Z 0Z rest | _ -> false

(* {1 Why it is refused}  Each reason alone. *)

let[@def] beyond (low : t) (v : t) (high : t) : bool = v < low || high < v
let[@def] rec stray_corner (p : path) : bool =
  match p with [] -> false | c :: rest -> beyond (-180_000_000_000_000_000Z) c.x 180_000_000_000_000_000Z || beyond (-60_000_000_000_000_000Z) c.y 60_000_000_000_000_000Z || stray_corner rest
let[@def] rec stray_ring (p : part) : bool = match p with [] -> false | r :: rest -> stray_corner r || stray_ring rest
let[@def] rec stray_part (l : region) : bool = match l with [] -> false | p :: rest -> stray_ring p || stray_part rest
let[@def] rec stray_outline (l : outline list) : bool = match l with [] -> false | o :: rest -> stray_part o.parts || stray_outline rest
let[@def] rec stray_value (l : outline list) : bool =
  match l with [] -> false | o :: rest -> (o.value + 1_000_000_000_000_000_000Z <> 0Z && beyond (-1_000_000_000_000_000Z) o.value 1_000_000_000_000_000Z) || stray_value rest
let[@def] rec no_ring (p : part) : bool = match p with [] -> true | [] :: rest -> no_ring rest | _ -> false
let[@def] rec no_part (l : region) : bool = match l with [] -> true | p :: rest -> no_ring p && no_part rest
let[@def] rec no_outline (l : outline list) : bool = match l with [] -> true | o :: rest -> no_part o.parts && no_outline rest
let[@def] map_wrong (m : map) (why : t) : bool =
  if why = 32Z then beyond 1Z m.pixel_side 1_000_000_000_000_000Z
  else if why = 33Z then stray_outline m.outlines
  else if why = 34Z then stray_value m.outlines
  else if why = 35Z then no_outline m.outlines
  else if why = 36Z then (match grid_of m with Grid g -> g.rows <= 0Z || g.cols <= 0Z | _ -> false)
  else if why = 37Z then (match grid_of m with Grid g -> 1_000_000_001Z <= g.cols * g.rows | _ -> false)
  else false
