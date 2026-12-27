(* What follows from the contract alone. Each fact speaks of one row in the words of [Ground_spec], or of when
   there is an answer. *)
open Shared_whole
open Ground_answer

(* The latitudes of the north and the south side of a row, and the width of its pixels, are what Lean speaks of. *)
module Side = struct
  open Bigint
  let[@def] north (i : input) (k : int) = Exact.units i.frame.top - (of_int i.first + of_int k) * Exact.units i.frame.high
  let (south @ total) (t : Bigint.t) (r : Bigint.t) (h : Bigint.t) : {u : unit | t - (r + 1Z) * h = t - r * h - h} = ()
end

let rec (row @ total) (i : input) (a : int iarray) (n : {n : int | n <= i.rows && counted i && are_areas i a n})
    (k : {k : int | 0 <= k && k < n}) :
    {u : unit | Row.fits i.frame (i.first + k) && Row.has_area i.frame (i.first + k)
      && Bigint.( = ) (Bigint.of_int (at a k)) (Row.area i.frame (i.first + k))} =
  are_areas_def i a n; if k = n - 1 then () else row i a (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (sure_row @ total) (i : input) (n : {n : int | n <= i.rows && counted i && all_sure i n}) (k : {k : int | 0 <= k
    && k < n}) :
    {u : unit | Row.sure i.frame (i.first + k)} =
  all_sure_def i n; if k = n - 1 then () else sure_row i (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The figure of row [k] is the rounded area between the two latitudes, and the pixel is one for which Lean
   proves that. With [nearest] the row is sure too. *)
let (figure @ total) (i : input) (f : {f : figures | right i (Areas f)}) (k : {k : int | 0 <= k && k < i.rows}) :
    {u : unit | let d = Exact.degree () in let n = Side.north i k in let s = Bigint.sub n (Exact.units i.frame.high) in
      let w = Exact.units i.frame.wide in
      Iarray.length f.cm2 = i.rows && Ground_spec.fits d n s w
      && Bigint.( = ) (Bigint.of_int (at f.cm2 k)) (Ground_spec.area d n s w)
      && 1 <= at f.cm2 k && at f.cm2 k <= 2_000_000_000
      && (f.nearest = false || Ground_spec.sure d n s w)} =
  right_def i (Areas f); counted_def i; row i f.cm2 i.rows k; at_def f.cm2 k;
  let r = i.first + k in
  Row.fits_def i.frame r; Row.area_def i.frame r; Row.sure_def i.frame r; Row.has_area_def i.frame r; Side.north_def i k;
  Row.north_def i.frame (Bigint.of_int r); Row.north_def i.frame (Bigint.add (Bigint.of_int r) 1Z);
  Side.south (Exact.units i.frame.top) (Bigint.of_int r) (Exact.units i.frame.high);
  if f.nearest then sure_row i i.rows k else ()

(* A grid of whole units is answered when each of its rows has a pixel with an area. *)
let[@def] rec good_rows (i : input) (n : int) =
  if 0 < n then Row.fits i.frame (i.first + (n - 1)) && Row.has_area i.frame (i.first + (n - 1)) && good_rows i (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (good_row @ total) (i : input) (n : {n : int | 0 <= n && n <= i.rows && counted i && good_rows i n})
    (r : {r : int | i.first <= r && r < i.first + n}) :
    {u : unit | Row.fits i.frame r && Row.has_area i.frame r} =
  counted_def i; good_rows_def i n; if r = i.first + (n - 1) then () else good_row i (n - 1) r
[@@decreases let n : int = n in if 0 < n then n else 0]
let (answered @ total) (i : {i : input | frame_exact i.frame && counted i && good_rows i i.rows}) (a : {a : answer | right i a}) :
    {u : unit | match a with Areas _ -> true | Refused _ -> false} =
  right_def i a;
  match a with
  | Areas _ -> ()
  | Refused f -> refusal_right_def i f; counted_def i;
    (match f with No_pixel r | No_area r -> good_row i i.rows r | Not_whole | Too_many -> ())

(* {1 What is taken, said a second time} *)

(* The south is as good as the north: the mirror image of a pixel at the equator fits when the pixel does. *)
let (mirrored @ total) (d : Bigint.t) (n : Bigint.t) (s : Bigint.t) (w : Bigint.t) :
    {u : unit | Ground_spec.fits d n s w = Ground_spec.fits d (Bigint.sub 0Z s) (Bigint.sub 0Z n) w} =
  Ground_spec.fits_def d n s w; Ground_spec.fits_def d (Bigint.sub 0Z s) (Bigint.sub 0Z n) w

(* A row is taken when its sides are at most 90 degrees from the equator and a pixel is at most a degree wide,
   and its area is more than
   nothing and at most 200,000 square metres. A grid has up to a thousand times a thousand rows. *)
module Limits = struct
  open Bigint
  let[@def] row_taken (f : frame) (r : int) =
    let n = Exact.units f.top - of_int r * Exact.units f.high in let south = n - Exact.units f.high in
    let d = Exact.degree () in let most = 90Z * d in
    Stdlib.( && ) (Stdlib.( && ) (Stdlib.( && ) (n <= most) (0Z - most <= south)) (Exact.units f.wide <= d))
      (Stdlib.( && ) (0Z < Ground_spec.area d n south (Exact.units f.wide)) (Ground_spec.area d n south (Exact.units f.wide) <=
        200_000Z * 10_000Z))
  let (one_down @ total) (r : Bigint.t) (h : Bigint.t) (t : Bigint.t) : {u : unit | t - (r + 1Z) * h = t - r * h - h} = ()
end
let (row_limits @ total) (f : {f : frame | frame_exact f}) (r : int) :
    {u : unit | (Row.fits f r && Row.has_area f r) = Limits.row_taken f r} =
  let d = Exact.degree () in let b = Bigint.of_int r in
  frame_exact_def f; Exact.degree_def (); Limits.row_taken_def f r; Row.fits_def f r; Row.has_area_def f r; Row.area_def f r;
  Row.north_def f b; Row.north_def f (Bigint.add b 1Z); Limits.one_down b (Exact.units f.high) (Exact.units f.top);
  Ground_spec.fits_def d (Row.north f b) (Row.north f (Bigint.add b 1Z)) (Exact.units f.wide)
let (count_limits @ total) (i : input) : {u : unit | counted i = (0 <= i.rows && i.rows <= 1000 * 1000
    && - (1000 * 1000 * 1000 * 1000) <= i.first && i.first <= 1000 * 1000 * 1000 * 1000)} = counted_def i

(* {1 When [nearest] is true} *)

module Near = struct
  open Bigint
  (* With the errors on either side the number stays between the middles to the whole numbers beside [area]. *)
  let[@def] clear (d : Bigint.t) (n : Bigint.t) (s : Bigint.t) (w : Bigint.t) =
    let v = Ground_spec.above d n s w in let b = Ground_spec.below d in let e = Ground_spec.slack w in
      let q = Ground_spec.area d n s w in
    Stdlib.( && ) ((2Z * q - 1Z) * b <= 2Z * (v - e)) (2Z * (v + e) <= (2Z * q + 1Z) * b)
  let (parts @ total) (t : Bigint.t) (m : {m : Bigint.t | 0Z < m}) : {u : unit | t = t / m * m + t mod m} = ()
  let (regroup @ total) (q : Bigint.t) (b : Bigint.t) : {u : unit | q * (2Z * b) = 2Z * q * b && (2Z * q - 1Z) * b =
    2Z * q * b - b
      && (2Z * q + 1Z) * b = 2Z * q * b + b} = ()
end
let (sure_is @ total) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) (n : Bigint.t) (s : Bigint.t) (w : Bigint.t) :
    {u : unit | Ground_spec.sure d n s w = Near.clear d n s w} =
  let b = Ground_spec.below d in let t = Bigint.add (Bigint.mul 2Z (Ground_spec.above d n s w)) b in
  Ground_spec.sure_def d n s w; Ground_spec.area_def d n s w; Near.clear_def d n s w; Ground_spec.below_def d;
    Ground_spec.e_below_def ();
  Ground_spec.flat_def (); Ground_spec.ten20_def (); Ground_spec.scale_def ();
  Near.parts t (Bigint.mul 2Z b); Near.regroup (Ground_spec.area d n s w) b

(* [nearest] is true when every row is clear, and [figure] has the other direction. *)
let rec (all_clear @ total) (i : input) (n : {n : int | 0 <= n && n <= i.rows && counted i})
    (each : ((k : {k : int | 0 <= k && k < n}) -> {u : unit | Row.sure i.frame (i.first + k)}) @ total) : {u : unit | all_sure i
      n} =
  all_sure_def i n; if n = 0 then () else begin
    let m : {m : int | 0 <= m && m < n && m = n - 1} = n - 1 in
    let (fewer @ total) (k : {k : int | 0 <= k && k < m}) : {u : unit | Row.sure i.frame (i.first + k)} = each k in
    each m; all_clear i m fewer end
[@@decreases let n : int = n in n]
let (nearest_when @ total) (i : input) (f : {f : figures | right i (Areas f)})
    (each : ((k : {k : int | 0 <= k && k < i.rows}) -> {u : unit | Row.sure i.frame (i.first + k)}) @ total) : {u : unit |
      f.nearest} =
  right_def i (Areas f); counted_def i; all_clear i i.rows each
