(* The part that every join needs: the area of a pixel of a row, worked out from the frame of the maps alone, and
   an array with the areas of the rows of an outline. native/ground has the definition of the area and the proof
   that it is the area on the WGS 84 ellipsoid to 0.5002 cm². *)
open Shared_whole
module A = Ground_answer

(* Row [r] of the grid has pixels, and each has an area from 1 to 2 * 10^9 cm². *)
let[@def] has (f : frame) (r : int) = A.Row.fits f r && A.Row.has_area f r

(* The area of a pixel of row [r] in whole square centimetres, and 0 for a row that has none. *)
let[@def] cm2 (f : frame) (r : int) : int =
  if has f r then (match Bigint.to_int_opt (A.Row.area f r) with Some v -> v | None -> 0) else 0

(* As an argument of the contracts, which take the area of a pixel of each row. *)
let[@def] area : frame -> (int -> int) @ total = fun f r -> cm2 f r

(* It is the number that Lean speaks of. *)
let (cm2_is @ total) (f : frame) (r : int) :
    {u : unit | if has f r then 1 <= cm2 f r && cm2 f r <= 2_000_000_000
                  && Bigint.( = ) (Bigint.of_int (cm2 f r)) (A.Row.area f r)
      else cm2 f r = 0} =
  cm2_def f r; has_def f r; A.Row.has_area_def f r

(* [a] has the areas of the [n] rows from row [row] on, and each row has one. *)
let[@def] rec holds (a : int iarray) (f : frame) (row : int) (n : int) =
  if 0 < n then has f (row + (n - 1)) && A.at a (n - 1) = cm2 f (row + (n - 1)) && holds a f row (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (held @ total) (a : int iarray) (f : frame) (row : int) (n : {n : int | holds a f row n})
    (k : {k : int | 0 <= k && k < n}) : {u : unit | has f (row + k) && A.at a k = cm2 f (row + k)} =
  holds_def a f row n; if k = n - 1 then () else held a f row (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (from_ground @ total) (i : {i : A.input | A.counted i}) (a : int iarray)
    (n : {n : int | n <= i.rows && A.are_areas i a n}) : {u : unit | holds a i.frame i.first n} =
  A.counted_def i; A.are_areas_def i a n; holds_def a i.frame i.first n;
  if n <= 0 then () else begin
    let r = i.first + (n - 1) in from_ground i a (n - 1); has_def i.frame r; cm2_is i.frame r
  end
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Why a row has no area. *)
type lack =
  | Beyond of int     (* this row passes a pole, or its pixels are wider than a degree *)
  | Size of int       (* a pixel of this row has less than 1 cm² or more than 2 * 10^9 cm² *)

let[@def] lacks (f : frame) (row : int) (n : int) (l : lack) =
  match l with
  | Beyond r -> row <= r && r < row + n && A.Row.fits f r = false
  | Size r -> row <= r && r < row + n && A.Row.fits f r && A.Row.has_area f r = false

type rows = Areas of int iarray | Lack of lack

let areas (f : {f : frame | frame_exact f}) (row : {r : int | -1_000_000_000_000 <= r && r <= 1_000_000_000_000})
    (n : {n : int | 0 <= n && n <= 1_000_000}) :
    {o : rows | match o with Areas a -> Iarray.length a = n && holds a f row n | Lack l -> lacks f row n l} =
  let i : A.input = { frame = f; first = row; rows = n } in
  ghost_ (A.counted_def i);
  let a = Ground_kernel.run i in
  ghost_ (A.right_def i a);
  match a with
  | Areas x -> ghost_ (from_ground i x.cm2 n); Areas x.cm2
  | Refused w ->
    ghost_ (A.refusal_right_def i w);
    match w with
    | No_pixel r -> let l = Beyond r in ghost_ (lacks_def f row n l); Lack l
    | No_area r -> let l = Size r in ghost_ (lacks_def f row n l); Lack l
    | Not_whole | Too_many -> let never : {n : int | n < n} = 0 in Lack (Size never)

(* {1 The limits in numbers} *)

(* The sides of row [r] in units of the frame, and the area of a pixel between them. *)
module Limit = struct
  open Bigint
  let[@def] north (f : frame) (r : int) = Exact.units f.top - of_int r * Exact.units f.high
  let[@def] south (f : frame) (r : int) = north f r - Exact.units f.high
  let[@def] size (f : frame) (r : int) = Ground_spec.area (Exact.degree ()) (north f r) (south f r) (Exact.units f.wide)
  (* Both sides are at most 90 degrees from the equator, and a pixel is at most a degree wide. *)
  let[@def] on_earth (f : frame) (r : int) =
    let d = Exact.degree () in Stdlib.( && ) (north f r <= 90Z * d)
      (Stdlib.( && ) (0Z - 90Z * d <= south f r) (Exact.units f.wide <= d))
  let[@def] in_range (f : frame) (r : int) = Stdlib.( && ) (1Z <= size f r) (size f r <= 2_000_000_000Z)
  let (one_down @ total) (r : Bigint.t) (h : Bigint.t) (t : Bigint.t) : {u : unit | t - (r + 1Z) * h = t - r * h - h} = ()
end

let (limits @ total) (f : {f : frame | frame_exact f}) (r : int) :
    {u : unit | A.Row.fits f r = Limit.on_earth f r && A.Row.has_area f r = Limit.in_range f r
      && has f r = (Limit.on_earth f r && Limit.in_range f r)} =
  let d = Exact.degree () in let b = Bigint.of_int r in
  has_def f r; frame_exact_def f; Exact.degree_def (); Limit.on_earth_def f r; Limit.in_range_def f r; Limit.size_def f r;
  Limit.south_def f r; Limit.north_def f r; A.Row.fits_def f r; A.Row.has_area_def f r; A.Row.area_def f r;
  A.Row.north_def f b; A.Row.north_def f (Bigint.add b 1Z); Limit.one_down b (Exact.units f.high) (Exact.units f.top);
  Ground_spec.fits_def d (A.Row.north f b) (A.Row.north f (Bigint.add b 1Z)) (Exact.units f.wide)

(* The reason is one of the [n] rows from row [row] on, and which of the two limits it is beyond. *)
let[@def] because (f : frame) (row : int) (n : int) (l : lack) =
  match l with
  | Beyond r -> row <= r && r < row + n && not (Limit.on_earth f r)
  | Size r -> row <= r && r < row + n && Limit.on_earth f r && not (Limit.in_range f r)

let (reason @ total) (f : {f : frame | frame_exact f}) (row : int) (n : int) (l : lack) :
    {u : unit | lacks f row n l = because f row n l} =
  lacks_def f row n l; because_def f row n l; match l with Beyond r | Size r -> limits f r

(* For the runners. *)
let in_words (l : lack) = match l with
  | Beyond r -> Printf.sprintf ", pole or width: %d" r
  | Size r -> Printf.sprintf ", size: %d" r
