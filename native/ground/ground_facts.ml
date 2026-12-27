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
