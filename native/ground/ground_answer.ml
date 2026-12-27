(* What the areas of the rows of a grid have to be. [Ground_spec.area] is the area on the ellipsoid, rounded:
   lean/Ground.lean proves that. *)
open Shared_whole

(* [rows] rows of a grid from row [first] on. *)
type input = { frame : frame; first : int; rows : int }

type refusal =
  | Not_whole          (* a number of the grid is no whole number of units, or a pixel has no width or height *)
  | Too_many           (* the rows are not from 0 to 1,000,000, or the first one is more than 10^12 from row 0 *)
  | No_pixel of int    (* the row of that number passes a pole, or a pixel is wider than a degree *)
  | No_area of int     (* a pixel of that row has less than 1 cm² or more than 2 * 10^9 cm² *)

(* The area of a pixel of each row in square centimetres. With [nearest] no whole number is nearer to any of
   them. Without it each is within 0.5002 cm². *)
type figures = { cm2 : int iarray; nearest : bool }
type answer = Refused of refusal | Areas of figures

let[@def] counted (i : input) =
  0 <= i.rows && i.rows <= 1_000_000 && -1_000_000_000_000 <= i.first && i.first <= 1_000_000_000_000

module Row = struct
  open Bigint
  (* The latitude of the north side of row [r] of the grid. *)
  let[@def] north (f : frame) (r : Bigint.t) = Exact.units f.top - r * Exact.units f.high
  let[@def] fits (f : frame) (r : int) =
    Ground_spec.fits (Exact.degree ()) (north f (of_int r)) (north f (of_int r + 1Z)) (Exact.units f.wide)
  let[@def] area (f : frame) (r : int) =
    Ground_spec.area (Exact.degree ()) (north f (of_int r)) (north f (of_int r + 1Z)) (Exact.units f.wide)
  let[@def] sure (f : frame) (r : int) =
    Ground_spec.sure (Exact.degree ()) (north f (of_int r)) (north f (of_int r + 1Z)) (Exact.units f.wide)
  let[@def] has_area (f : frame) (r : int) = 1Z <= area f r && area f r <= 2_000_000_000Z
end

let[@def] at (a : int iarray) (k : int) = if 0 <= k && k < Iarray.length a then Iarray.Refined.get a k else -1

(* The first [n] rows have pixels with an area, and [a] has it. *)
let[@def] rec are_areas (i : input) (a : int iarray) (n : int) =
  if 0 < n then
    let r = i.first + (n - 1) in
    Row.fits i.frame r && Row.has_area i.frame r && Bigint.( = ) (Bigint.of_int (at a (n - 1))) (Row.area i.frame r)
      && are_areas i a (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec all_sure (i : input) (n : int) = if 0 < n then Row.sure i.frame (i.first + (n - 1)) && all_sure i (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The reason of a refusal is true. *)
let[@def] refusal_right (i : input) (f : refusal) =
  match f with
  | Not_whole -> frame_exact i.frame = false
  | Too_many -> frame_exact i.frame && counted i = false
  | No_pixel r -> frame_exact i.frame && counted i && i.first <= r && r < i.first + i.rows && Row.fits i.frame r = false
  | No_area r -> frame_exact i.frame && counted i && i.first <= r && r < i.first + i.rows && Row.fits i.frame r
      && Row.has_area i.frame r = false

let[@def] right (i : input) (a : answer) =
  match a with
  | Refused f -> refusal_right i f
  | Areas f -> frame_exact i.frame && counted i && Iarray.length f.cm2 = i.rows && are_areas i f.cm2 i.rows
      && f.nearest = all_sure i i.rows
