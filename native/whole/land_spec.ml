(* From the pixels of a watershed to its runoff. Specification.

   A pixel has a class of land for each year, a soil code and a gradient in millionths.
   [soil] and [gradient] should have the rows and columns of the maps, which is
   [has_shape]. *)
open Stages
open Join_spec

type layer = int iarray iarray

type pixels = {
  maps : Pixel_spec.maps;
  ground : Zone.areas;
  soil : layer;
  gradient : layer;
  water_runs_off : bool;
}

(* The number in row [r] and column [c], -1 when there is none. *)
let[@def] under (a : layer) (r : int) (c : int) =
  if 0 <= r && r < Iarray.length a then
    let i : {i : int | 0 <= i && i < Iarray.length a} = r in
    let row : int iarray = Iarray.Refined.get a i in
    cell row c
  else -1

(* From row [r] on, each row has [width] numbers, and there are [height] rows. *)
let[@def] rec has_shape (a : layer) (height : int) (width : int) (r : int) =
  if 0 <= r && r < Iarray.length a then
    let i : {i : int | 0 <= i && i < Iarray.length a} = r in
    let row : int iarray = Iarray.Refined.get a i in
    Iarray.length row = width && has_shape a height width (r + 1)
  else Iarray.length a = height
[@@decreases let r : int = r in if 0 <= r && r < Iarray.length a then Iarray.length a - r else 0]

(* What decides how much water a piece of land retains. *)
type land_ = { kind : int; soil : int; gradient : int }

(* Land without data has code 14 in the pixels and class 0 in [Join_spec.terrain]. *)
let[@def] kind_of (code : int) = if code = 14 then 0 else code

(* Whether a code is one of a pixel inside. *)
let[@def] counts (code : int) = 1 <= code && code <= 14

let[@def] land_at (x : pixels) (row : Zone.row) (r : int) (c : int) : land_ =
  { kind = kind_of (Zone.pixel row c); soil = under x.soil r c; gradient = under x.gradient r c }

(* As [Join_spec.retained], for a piece of land that need not be a part of a terrain. *)
let[@def] retention (water_runs_off : bool) (l : land_) (s : int) (column : int) =
  if l.kind = 0 then 10_000_000
  else
    let c : int = cover l.kind s in
    let g : int = group l.soil in
    let m : int = slope l.gradient in
    if Spec.known c g m then Spec.entry Table.ground water_runs_off c g m column else -1

(* {1 Sums over pixels}  Everything the runoff needs of the land is a sum over its pixels
   of a weight times the area of the pixel. *)
type measure =
  | Class of int  (* 1 for land of this class, 0 for the class without data *)
  | Land          (* 1 for land with data *)
  | Volume of bool * int * int * int
      (* The runoff in micrometres, 0 without data. Whether rain on water runs off, the
         season, the column for dry, average or wet ground, and the rain. *)

let[@def] weight (m : measure) (l : land_) =
  match m with
  | Class g -> if l.kind = g then 1 else 0
  | Land -> if l.kind = 0 then 0 else 1
  | Volume (w, s, column, p) -> if l.kind = 0 then 0 else Day.scs p (retention w l s column)

(* The first [n] pixels of row [r], each of area [p]. *)
let[@def] rec row_sum (m : measure) (x : pixels) (row : Zone.row) (r : int) (p : int) (n : int) =
  if 0 < n then
    row_sum m x row r p (n - 1)
    + (if counts (Zone.pixel row (n - 1)) then Arith.times (weight m (land_at x row r (n - 1))) p else 0)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] in_row (m : measure) (x : pixels) (z : Zone.rows) (r : int) =
  if 0 <= r && r < Iarray.length z then
    let i : {i : int | 0 <= i && i < Iarray.length z} = r in
    let row : Zone.row = Iarray.Refined.get z i in
    row_sum m x row r (Zone.area_at x.ground r) (Iarray.length row)
  else 0

(* The first [n] rows. *)
let[@def] rec rows_sum (m : measure) (x : pixels) (z : Zone.rows) (n : int) =
  if 0 < n then rows_sum m x z (n - 1) + in_row m x z (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* All pixels of year [j]. *)
let[@def] sum (m : measure) (x : pixels) (j : int) =
  if 0 <= j && j < Iarray.length x.maps then
    let i : {i : int | 0 <= i && i < Iarray.length x.maps} = j in
    let z : Zone.rows = Iarray.Refined.get x.maps i in
    rows_sum m x z (Iarray.length z)
  else 0

(* {1 Runoff}  As in [Join_spec], with sums over pixels for sums over parts. *)

let[@def] day_in (x : pixels) (rain : int iarray) (j : int) (s : int) (d : int) =
  if Spec.at rain d < 0 || Spec.gaps rain d > 0 then -1
  else if sum Land x j <= 0 then -1
  else
    Arith.over
      (sum (Volume (x.water_runs_off, s, column (Spec.wetness (Spec.five rain d)), Spec.at rain d)) x j)
      (sum Land x j)

let[@def] day (x : pixels) (rain : int iarray) (d : int) =
  day_in x rain (year_of d 0) (season_of d (year_of d 0)) d

let[@def] rec holds_days (q : int iarray) (x : pixels) (rain : int iarray) (k : int) (m : int) =
  if 0 <= k && k < m then cell q k = day x rain (k + 5) && holds_days q x rain (k + 1) m
  else true
[@@decreases let k : int = k in let m : int = m in if 0 <= k && k < m then m - k else 0]

(* The list holds the land without data of the years from [j] on. *)
let[@def] rec are_gaps (areas : int list) (x : pixels) (j : int) =
  match areas with
  | [] -> Iarray.length x.maps <= j
  | a :: rest ->
    j < Iarray.length x.maps && a = Pixel_spec.land_of x.maps x.ground j 14 && are_gaps rest x (j + 1)
