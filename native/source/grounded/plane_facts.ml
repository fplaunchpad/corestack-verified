(* What a contract on top of [Plane] says of a pixel, of an area and of a row without one, for any map of codes. *)
open Outline_spec
open Shared_sums
open Shared_terrain
open Plane

(* {1 Each pixel that is inside has an area} *)

let rec (along_least @ total) (at : (place -> int) @ total) (c : corner) (r : int) (from : int)
    (n : {n : int | 0 <= n && n <= 2_000_000_000_000}) :
    {u : unit | let x = no_area c in let f = area_if 15 in 0 <= along f at x r from n && along f at x r from n <= n} =
  let x = no_area c in let f = area_if 15 in along_def f at x r from n;
  if n = 0 then () else begin
    let p = { r; c = from + (n - 1) } in along_least at c r from (n - 1); weight_is at x 15 p;
    meant_def 15 (at p); no_area_def c r
  end
[@@decreases let n : int = n in n]

let rec (along_each @ total) (at : (place -> int) @ total) (c : corner) (r : int) (from : int)
    (n : {n : int | 0 <= n && n <= 2_000_000_000_000 && (let x = no_area c in let f = area_if 15 in along f at x r from n = 0)})
    (k : {k : int | 0 <= k && k < n}) : {u : unit | at { r; c = from + k } >= 15 || (no_area c) r = 0} =
  let x = no_area c in let f = area_if 15 in let p = { r; c = from + (n - 1) } in
  along_def f at x r from n; along_least at c r from (n - 1); weight_is at x 15 p; meant_def 15 (at p); no_area_def c r;
  if k = n - 1 then () else along_each at c r from (n - 1) k
[@@decreases let n : int = n in n]

(* Up to [n] rows of 2 * 10^12 pixels are summed: for the total to stay a machine number it is enough that each row adds 0. *)
let rec (over_each @ total) (at : (place -> int) @ total) (c : corner) (row : int) (col : int)
    (width : {n : int | 0 <= n && n <= 40_000}) (n : {n : int | 0 <= n && n <= 40_000
      && (let x = no_area c in let f = area_if 15 in over f at x row n col width = 0)})
    (i : {i : int | 0 <= i && i < n}) (k : {k : int | 0 <= k && k < width}) :
    {u : unit | at { r = row + i; c = col + k } >= 15 || (no_area c) (row + i) = 0} =
  let x = no_area c in let f = area_if 15 in
  let rec (least @ total) (n : {n : int | 0 <= n && n <= 40_000}) :
      {u : unit | 0 <= over f at x row n col width && over f at x row n col width <= 40_000 * n} =
    over_def f at x row n col width;
    if n = 0 then () else begin least (n - 1); along_least at c (row + (n - 1)) col width end
  [@@decreases let n : int = n in n] in
  over_def f at x row n col width; least (n - 1); along_least at c (row + (n - 1)) col width;
  if i = n - 1 then along_each at c (row + i) col width k else over_each at c row col width (n - 1) i k
[@@decreases let n : int = n in n]

(* A window with all pixels that are inside: outside it the code is 15. *)
type frame_ = {w : window | -1_000_000_000_000 <= w.row && 0 <= w.height && w.height <= 40_000
  && w.row + w.height <= 1_000_000_000_000 && w.row <= 1_000_000_000_000 && -1_000_000_000_000 <= w.col
  && 0 <= w.width && w.width <= 40_000 && w.col <= 1_000_000_000_000 && w.col + w.width <= 1_000_000_000_000}

(* The area of the pixel is that which Lean speaks of: from 1 to 2 * 10^9 cm² of a row that passes no pole. *)
let[@def] has_its_area (c : corner) (r : int) =
  let f = frame_of c in
  Earth.has f r && Ground_answer.Row.fits f r && 1 <= (area_in c) r && (area_in c) r <= 2_000_000_000
  && Bigint.( = ) (Bigint.of_int ((area_in c) r)) (Ground_answer.Row.area f r)

let (pixel_has @ total) (at : (place -> int) @ total) (c : {c : corner | all_have at c}) (w : frame_)
    (outside : ((r : int) -> (c : {c : int | out w.row w.height w.col w.width r c}) -> {u : unit | at { r; c } = 15}) @ total)
    (p : place) : {u : unit | at p >= 15 || has_its_area c p.r} =
  let x = no_area c in
  let (none @ total) (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | meant 15 (at { r;
      c }) = false} =
    outside r c; meant_def 15 (at { r; c }) in
  all_have_def at c; window at x 15 w.row w.height w.col w.width none; out_def w.row w.height w.col w.width p.r p.c;
  has_its_area_def c p.r; no_area_def c p.r; area_in_def c p.r; Earth.cm2_is (frame_of c) p.r; Earth.has_def (frame_of c) p.r;
  if out w.row w.height w.col w.width p.r p.c then outside p.r p.c
  else over_each at c w.row w.col w.width w.height (p.r - w.row) (p.c - w.col)

(* {1 An area is a number of pixels times their area, row by row}  With nothing lost to the size of a machine number.
   lean/Sums.lean has the error of such a sum. *)

let (area_bounds @ total) (c : corner) (r : int) : {u : unit | let x = area_in c in 0 <= x r && x r <= 2_000_000_000} =
  area_in_def c r; Earth.cm2_is (frame_of c) r

(* A pixel is counted when it has code [g], and with 15 for [g] when it is inside. *)
let (counted @ total) (at : (place -> int) @ total) (c : corner) (g : int) (p : place) :
    {u : unit | let x = area_in c in let f = area_if g in counts f at x p && f (at p) 1 = (if meant g (at p) then 1 else 0)} =
  let x = area_in c in let f = area_if g in counts_def f at x p; area_if_def g (at p) 1; area_if_def g (at p) (x p.r)

(* Row by row, the number of pixels with code [g] in a window times the area of one. *)
let[@def] area_of_code (at : (place -> int) @ total) (c : corner) (g : int) (row : int) (n : int) (col : int) (width : int) =
  let f = area_if g in let x = area_in c in Sum.area f at x row n col width

let (area_counts @ total) (at : (place -> int) @ total) (c : corner) (g : int) (w : frame_)
    (outside : ((r : int) -> (c : {c : int | out w.row w.height w.col w.width r c}) -> {u : unit | at { r; c } = 15}) @ total) :
    {u : unit | let x = area_in c in
      Bigint.( = ) (Bigint.of_int (everywhere at x g)) (area_of_code at c g w.row w.height w.col w.width)
      && 0 <= everywhere at x g} =
  let x = area_in c in let f = area_if g in
  let (none @ total) (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) :
      {u : unit | meant g (at { r; c }) = false} =
    outside r c; meant_def g (at { r; c }) in
  let (each @ total) (r : int) : {u : unit | 0 <= x r && x r <= 2_000_000_000} = area_bounds c r in
  let (is @ total) (p : place) : {u : unit | counts f at x p} = counted at c g p in
  area_of_code_def at c g w.row w.height w.col w.width; window at x g w.row w.height w.col w.width none;
  over_counts f at x w.row w.height w.col w.width each is

(* {1 A row without an area} *)

(* The row that a refusal names is one of the outline, and is beyond the limit that it says. *)
let[@def] is_bare (c : corner) (w : window) (l : Earth.lack) = Earth.because (frame_of c) w.row w.height l

let (bare_row @ total) (c : {c : corner | good_corner c}) (o : region) (w : window) (l : {l : Earth.lack | lacks_area c o w l}) :
    {u : unit | is_bare c w l && Outline_answer.right (grid_of c) o (Outline w)} =
  lacks_area_def c o w l; is_bare_def c w l; frame_is c; Earth.reason (frame_of c) w.row w.height l
