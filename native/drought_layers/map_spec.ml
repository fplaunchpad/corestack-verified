(* Sections 2, 5 and 6 of the rule: the pixels of a watershed and its area, the mask of India, and a map from tiles. Definition. It says for each pixel
   what holds, one after the other. The program does not run it but for small things; rows.ml, layers.ml and tiles.ml find the same in less time. *)
open Bigint
open Geometry_spec

let[@def] rec append (a : t list) (b : t list) : t list = match a with [] -> b | v :: rest -> v :: append rest b
let[@def] rec length (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest
let[@def] one_if (b : bool) : t = if b then 1Z else 0Z

(* {1 The grid}  Row 0 is in the north. [side] is even. *)

type grid = { x0 : t; y0 : t; side : t; down : t; across : t }
let[@def] pixel (g : grid) (r : t) (c : t) : box =
  let west = g.x0 + c * g.side in let north = g.y0 - r * g.side in { west; east = west + g.side; south = north - g.side; north }
let[@def] centre_in (g : grid) (o : outline) (r : t) (c : t) : bool = in_outline o (g.x0 + c * g.side + g.side / 2Z) (g.y0 - r * g.side - g.side / 2Z)

(* {1 Section 2, the pixels of a watershed} *)

type claim = Each | Last

(* The pixel is inside one of these watersheds. *)
let[@def] rec taken (g : grid) (l : outline list) (r : t) (c : t) : bool = match l with [] -> false | o :: rest -> centre_in g o r c || taken g rest r c
(* Whether the watershed [o] has the pixel by its centre, or by touching it. [later] are the watersheds after it in the list. *)
let[@def] owns (claim : claim) (g : grid) (o : outline) (later : outline list) (r : t) (c : t) : bool =
  centre_in g o r c && (match claim with Each -> true | Last -> not (taken g later r c))
let[@def] touches (g : grid) (o : outline) (r : t) (c : t) : bool = centre_in g o r c || outline_enters o (pixel g r c)

(* The places from [p] up to and without [stop]. *)
let[@def] rec owned (claim : claim) (g : grid) (o : outline) (later : outline list) (p : t) (stop : t) : t list =
  if p < stop then (let rest = owned claim g o later (p + 1Z) stop in if owns claim g o later (p / g.across) (p mod g.across) then p :: rest else rest) else []
[@@decreases if p < stop then stop - p else 0Z]
let[@def] rec touched (g : grid) (o : outline) (p : t) (stop : t) : t list =
  if p < stop then (let rest = touched g o (p + 1Z) stop in if touches g o (p / g.across) (p mod g.across) then p :: rest else rest) else []
[@@decreases if p < stop then stop - p else 0Z]

(* 1 when the pixels are only touched, how many there are, and their places. *)
let[@def] listed (own : t list) (other : t list) (rest : t list) : t list =
  match own with
  | _ :: _ -> 0Z :: length own :: append own rest
  | [] -> (match other with [] -> 0Z | _ -> 1Z) :: length other :: append other rest
let[@def] rec watersheds (claim : claim) (g : grid) (l : outline list) : t list =
  match l with
  | [] -> []
  | o :: later -> let n = g.down * g.across in listed (owned claim g o later 0Z n) (touched g o 0Z n) (watersheds claim g later)

(* {2 The area}  area_spec.ml adds up the area between neighbouring heights where an edge begins, ends or crosses another one. It cuts the shape into
   strips of a height of [u], which changes nothing but the time; about 32 of them are quick. native/overlaps/lean proves that the value is 10^5 times the area of the points in
   units of (100 u)^2, for every u above 0. An hundredth of a square metre is 10^28 square units. *)

(* The area in square units. *)
let[@def] area_fraction (o : outline) : Area_spec.fraction =
  match Area_spec.shape_box o Area_spec.Nothing with
  | Area_spec.Nothing -> Area_spec.zero ()
  | Area_spec.Box (_, _, south, north) ->
    let u = (north - south) / 32Z + 1Z in let f = Area_spec.area Area_spec.Degrees u o in { Area_spec.n = f.n * (u * u); d = 10Z * f.d }
let[@def] hundredths (f : Area_spec.fraction) : t = let unit_ = 10_000_000_000_000_000_000_000_000_000Z in (2Z * f.n + unit_ * f.d) / (2Z * (unit_ * f.d))
let[@def] rec areas (l : outline list) : t list = match l with [] -> [] | o :: rest -> hundredths (area_fraction o) :: areas rest

(* {1 Section 5, the mask of India} *)

let[@def] up (a : t) (b : t) : t = 0Z - (0Z - a) / b
(* The first row and column of the part, and its size. *)
type extent = { row : t; col : t; rows : t; cols : t }
let[@def] extent (x0 : t) (y0 : t) (side : t) (reach : t) (o : outline) : extent =
  match Area_spec.shape_box o Area_spec.Nothing with
  | Area_spec.Nothing -> { row = 0Z; col = 0Z; rows = 0Z; cols = 0Z }
  | Area_spec.Box (a, b, c, d) ->
    let col = (a - reach - x0) / side in let row = (y0 - d - reach) / side in
    { row; col; rows = up (y0 - c + reach) side - row; cols = up (b + reach - x0) side - col }
(* A point of the square is at most [reach] away from a point of the outline. When none of its edges is that near, the square is wholly in the outline
   or wholly out of it, and so is its centre. *)
let[@def] masked (g : grid) (reach : t) (o : outline) (r : t) (c : t) : bool = centre_in g o r c || outline_near o reach (pixel g r c)
(* The bits of the places from [p] on, row by row from the row [row] and the column [col] of the grid. *)
let[@def] rec mask (g : grid) (e : extent) (reach : t) (o : outline) (p : t) : t list =
  if p < e.rows * e.cols then one_if (masked g reach o (e.row + p / e.cols) (e.col + p mod e.cols)) :: mask g e reach o (p + 1Z) else []
[@@decreases if p < e.rows * e.cols then e.rows * e.cols - p else 0Z]

(* {1 Section 6, a map from tiles} *)

type tile = { h : t; v : t; made : t; high : t; wide : t; values : t list }   (* [high] rows of [wide] values *)
type part_of = { size : t; rows_ : t; cols_ : t; row0 : t; col0 : t; gap : t }

(* 0 outside. *)
let[@def] rec nth (l : t list) (i : t) : t = match l with [] -> 0Z | v :: rest -> if i <= 0Z then v else nth rest (i - 1Z)
(* The tile that counts: of those that are there the first with the largest [made]. *)
type found = Absent | Present of tile
let[@def] rec find (l : tile list) (h : t) (v : t) : found =
  match l with
  | [] -> Absent
  | k :: rest ->
    let later = find rest h v in
    if k.h <> h || k.v <> v then later else (match later with Absent -> Present k | Present m -> if k.made < m.made then later else Present k)
let[@def] value_at (p : part_of) (mask : t list) (tiles : tile list) (i : t) : t =
  let row = p.row0 + i / p.cols_ in let col = p.col0 + i mod p.cols_ in
  if nth mask i = 0Z then p.gap
  else match find tiles (col / p.size) (row / p.size) with Absent -> p.gap | Present k -> nth k.values ((row mod p.size) * p.size + col mod p.size)
let[@def] rec picture (p : part_of) (mask : t list) (tiles : tile list) (i : t) : t list =
  if i < p.rows_ * p.cols_ then value_at p mask tiles i :: picture p mask tiles (i + 1Z) else []
[@@decreases if i < p.rows_ * p.cols_ then p.rows_ * p.cols_ - i else 0Z]

(* A pixel with mask 1 from place [i] on lies in the tile. *)
let[@def] rec wanted (p : part_of) (mask : t list) (h : t) (v : t) (i : t) : bool =
  i < p.rows_ * p.cols_
  && ((nth mask i <> 0Z && (p.col0 + i mod p.cols_) / p.size = h && (p.row0 + i / p.cols_) / p.size = v) || wanted p mask h v (i + 1Z))
[@@decreases if i < p.rows_ * p.cols_ then p.rows_ * p.cols_ - i else 0Z]
let[@def] is_missing (p : part_of) (mask : t list) (tiles : tile list) (h : t) (v : t) : bool =
  (match find tiles h v with Absent -> true | Present _ -> false) && wanted p mask h v 0Z
(* Each once, by h and then by v. *)
let[@def] rec missing_in (p : part_of) (mask : t list) (tiles : tile list) (h : t) (v : t) (last : t) : t list =
  if v <= last then (let rest = missing_in p mask tiles h (v + 1Z) last in if is_missing p mask tiles h v then h :: v :: rest else rest) else []
[@@decreases if v <= last then last + 1Z - v else 0Z]
let[@def] rec missing_from (p : part_of) (mask : t list) (tiles : tile list) (h : t) (last : t) : t list =
  if h <= last then append (missing_in p mask tiles h (p.row0 / p.size) ((p.row0 + p.rows_ - 1Z) / p.size)) (missing_from p mask tiles (h + 1Z) last) else []
[@@decreases if h <= last then last + 1Z - h else 0Z]
let[@def] missing (p : part_of) (mask : t list) (tiles : tile list) : t list = missing_from p mask tiles (p.col0 / p.size) ((p.col0 + p.cols_ - 1Z) / p.size)
