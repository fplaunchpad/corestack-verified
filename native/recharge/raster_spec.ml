(* Section 3, a number of an outline as a map of pixels. Definition. *)
open Bigint
open Fraction_spec
open Region_spec

type outline = { value : t; parts : region }

(* {1 The map}  It holds all corners of all outlines. *)

type sides = { west : t; south : t; east : t; north : t }
type box = No_corner | Box of sides
let[@def] least (a : t) (b : t) : t = if a < b then a else b
let[@def] most (a : t) (b : t) : t = if a < b then b else a
let[@def] with_corner (p : point) (b : box) : box =
  match b with
  | No_corner -> Box { west = p.x; south = p.y; east = p.x; north = p.y }
  | Box { west; south; east; north } -> Box { west = least p.x west; south = least p.y south; east = most p.x east; north = most p.y north }
let[@def] rec box_of_path (p : path) (b : box) : box = match p with [] -> b | c :: rest -> with_corner c (box_of_path rest b)
let[@def] rec box_of_part (p : part) (b : box) : box = match p with [] -> b | r :: rest -> box_of_path r (box_of_part rest b)
let[@def] rec box_of_region (r : region) (b : box) : box = match r with [] -> b | p :: rest -> box_of_part p (box_of_region rest b)
let[@def] rec box_of (l : outline list) : box = match l with [] -> No_corner | o :: rest -> box_of_region o.parts (box_of rest)

type ends = Cut | Whole
let[@def] sides_in (e : ends) (length : t) (side : above) : t = let s : t = side in match e with Cut -> length / s | Whole -> (length + s - 1Z) / s

(* The north-west corner of pixel (0, 0). *)
type grid = { left : t; top : t; side : above; rows : t; cols : t }

(* {1 Pixels} *)

(* The centre, with twice its coordinates. *)
let[@def] centre (g : grid) (r : t) (c : t) : spot =
  let s : t = g.side in { sx = 2Z * g.left + (2Z * c + 1Z) * s; sy = 2Z * g.top - (2Z * r + 1Z) * s; size = 2Z }

(* The part of an edge that lies strictly between two latitudes, [south] below [north], goes from longitude [from] to [upto], in either
   direction: at the end of the edge or where it leaves the strip. A level edge in the strip lies there with all of its length. *)
let[@def] x_at (low : point) (high : point) (y : t) : fraction =
  let k = high.y - low.y in if 0Z < k then { n = low.x * k + (y - low.y) * (high.x - low.x); d = k } else whole low.x
type stretch = Outside | Along of fraction * fraction
let[@def] stretch (e : edge) (south : t) (north : t) : stretch =
  let low = if e.a.y <= e.b.y then e.a else e.b in let high = if e.a.y <= e.b.y then e.b else e.a in
  if low.y < north && south < high.y then
    Along ((if south < low.y then whole low.x else x_at low high south), (if high.y < north then whole high.x else x_at low high north))
  else Outside
(* An edge has a point strictly within the square: the stretch reaches past its west side to the east and past its east side to the west. *)
let[@def] enters (g : grid) (e : edge) (r : t) (c : t) : bool =
  let s : t = g.side in
  match stretch e (g.top - (r + 1Z) * s) (g.top - r * s) with
  | Outside -> false
  | Along (from, upto) ->
    let w = whole (g.left + c * s) in let e = whole (g.left + (c + 1Z) * s) in
    (less w from || less w upto) && (less from e || less upto e)
let[@def] rec some_enters (g : grid) (l : edge list) (r : t) (c : t) : bool = match l with [] -> false | e :: rest -> enters g e r c || some_enters g rest r c
let[@def] rec part_enters (g : grid) (p : part) (r : t) (c : t) : bool = match p with [] -> false | q :: rest -> some_enters g (ring_edges q []) r c || part_enters g rest r c
let[@def] rec region_enters (g : grid) (l : region) (r : t) (c : t) : bool = match l with [] -> false | p :: rest -> part_enters g p r c || region_enters g rest r c

type take = Centre | Touched
let[@def] takes (t : take) (g : grid) (o : outline) (r : t) (c : t) : bool =
  in_region o.parts (centre g r c) || (match t with Centre -> false | Touched -> region_enters g o.parts r c)
(* -10^18 is a value that is missing. An outline that takes the pixel puts its value in the place of the one before. *)
let[@def] missing (u : unit) : t = -1_000_000_000_000_000_000Z
let[@def] rec value_after (t : take) (g : grid) (l : outline list) (r : t) (c : t) (before : t) : t =
  match l with [] -> before | o :: rest -> value_after t g rest r c (if takes t g o r c then o.value else before)
let[@def] pixel (t : take) (g : grid) (l : outline list) (r : t) (c : t) : t = value_after t g l r c (missing ())

(* {1 All pixels}  Row after row from the north, and in a row from the west. *)

let[@def] rec row_from (t : take) (g : grid) (l : outline list) (r : t) (c : t) (onto : t list) : t list =
  if c < g.cols then pixel t g l r c :: row_from t g l r (c + 1Z) onto else onto
[@@decreases if c < g.cols then g.cols - c else 0Z]
let[@def] rec rows_from (t : take) (g : grid) (l : outline list) (r : t) : t list =
  if r < g.rows then row_from t g l r 0Z (rows_from t g l (r + 1Z)) else []
[@@decreases if r < g.rows then g.rows - r else 0Z]

(* {1 What is asked, and why it is refused} *)

type map = { pixel_side : t; ends : ends; take : take; outlines : outline list }
let[@def] rec size_of_outlines (l : outline list) : t = match l with [] -> 0Z | o :: rest -> 1Z + size_of_region o.parts + size_of_outlines rest
let[@def] rec places_right (l : outline list) : bool = match l with [] -> true | o :: rest -> region_right o.parts && places_right rest
let[@def] rec values_right (l : outline list) : bool =
  match l with [] -> true | o :: rest -> (o.value = missing () || (-1_000_000_000_000_000Z <= o.value && o.value <= 1_000_000_000_000_000Z)) && values_right rest

type laid = No_side | Empty | Grid of grid
let[@def] grid_of (m : map) : laid =
  if 1Z <= m.pixel_side then
    let s : above = m.pixel_side in
    match box_of m.outlines with
    | No_corner -> Empty
    | Box { west; south; east; north } -> Grid { left = west; top = north; side = s; rows = sides_in m.ends (north - south) s; cols = sides_in m.ends (east - west) s }
  else No_side

let[@def] map_refusal (m : map) : t =
  if m.pixel_side < 1Z || 1_000_000_000_000_000Z < m.pixel_side then 32Z
  else if not (places_right m.outlines) then 33Z
  else if not (values_right m.outlines) then 34Z
  else match grid_of m with
    | No_side | Empty -> 35Z
    | Grid g -> if g.rows < 1Z || g.cols < 1Z then 36Z else if 1_000_000_000Z < g.rows * g.cols then 37Z else 0Z
let[@def] map_figures (m : map) : t list =
  match grid_of m with No_side | Empty -> [] | Grid g -> g.rows :: g.cols :: rows_from m.take g m.outlines 0Z
