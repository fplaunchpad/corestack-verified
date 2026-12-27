(* The level of a value between ordered cuts.

   A scale has any number of cuts from low to high. For each cut it says whether a value
   equal to it lies above ([true]) or below ([false]). The level of a value is the number
   of cuts that it lies above. A missing value has the level that the scale states. *)
open Values

(* {1 Specification} *)

type cuts = {
  bounds : int iarray;
  above : bool iarray;
  range : range;
  missing : int;
}

let[@def] equal_above (s : cuts) (k : int) =
  if 0 <= k && k < Iarray.length s.above then
    let j : {i : int | 0 <= i && i < Iarray.length s.above} = k in
    let b : bool = Iarray.Refined.get s.above j in
    b
  else false

(* The value lies above cut [k]. *)
let[@def] passes (s : cuts) (x : int) (k : int) =
  if equal_above s k then item s.bounds k <= x else item s.bounds k < x

(* Cut [k] comes before the next one. Two cuts may share a bound when the bound itself
   lies between them: it is then a level of its own. *)
let[@def] edge (s : cuts) (k : int) =
  item s.bounds k < item s.bounds (k + 1)
  || (item s.bounds k = item s.bounds (k + 1) && equal_above s k && not (equal_above s (k + 1)))

(* The first [k] cuts are in order. *)
let[@def] rec ordered (s : cuts) (k : int) =
  if 2 <= k then edge s (k - 2) && ordered s (k - 1) else true
[@@decreases let k : int = k in if 0 < k then k else 0]

let[@def] good (s : cuts) =
  Iarray.length s.above = Iarray.length s.bounds && ordered s (Iarray.length s.bounds)

type scale = {s : cuts | good s}

(* How many of the first [k] cuts the value lies above. *)
let[@def] rec passed (s : cuts) (x : int) (k : int) =
  if 0 < k then passed s x (k - 1) + (if passes s x (k - 1) then 1 else 0) else 0
[@@decreases let k : int = k in if 0 < k then k else 0]

(* 0 for the lowest values, and one more after each cut. *)
let[@def] level (s : cuts) (x : int) =
  if present s.range x then passed s x (Iarray.length s.bounds) else s.missing

(* The same levels counted from the highest values. *)
let[@def] level_down (s : cuts) (x : int) =
  if present s.range x then Iarray.length s.bounds - passed s x (Iarray.length s.bounds) else s.missing

(* {1 Laws} *)

type natural = {n : int | 0 <= n}

let rec (passed_range @ total) (s : cuts) (x : int) (k : natural) :
    {u : unit | 0 <= passed s x k && passed s x k <= k} =
  passed_def s x k;
  if k = 0 then () else passed_range s x (k - 1)
[@@decreases let k : int = k in k]

let rec (passed_mono @ total) (s : cuts) (x : int) (y : {y : int | x <= y}) (k : natural) :
    {u : unit | passed s x k <= passed s y k} =
  passed_def s x k; passed_def s y k;
  if k = 0 then () else begin
    passed_range s x (k - 1); passed_range s y (k - 1);
    passes_def s x (k - 1); passes_def s y (k - 1);
    passed_mono s x y (k - 1)
  end
[@@decreases let k : int = k in k]

(* A larger value never has a lower level, and never a higher one counted from above. *)
let (level_mono @ total) (s : scale) (x : {x : int | present s.range x})
    (y : {y : int | x <= y && present s.range y}) :
    {u : unit | level s x <= level s y && level_down s y <= level_down s x} =
  let n = Iarray.length s.bounds in
  level_def s x; level_def s y; level_down_def s x; level_down_def s y;
  passed_range s x n; passed_range s y n;
  passed_mono s x y n

(* [n] cuts give the levels 0 to [n]. *)
let (level_range @ total) (s : scale) (x : {x : int | present s.range x}) :
    {u : unit | 0 <= level s x && level s x <= Iarray.length s.bounds
      && level_down s x = Iarray.length s.bounds - level s x} =
  level_def s x; level_down_def s x; passed_range s x (Iarray.length s.bounds)

let (level_missing @ total) (s : scale) (x : {x : int | not (present s.range x)}) :
    {u : unit | level s x = s.missing && level_down s x = s.missing} =
  level_def s x; level_down_def s x

(* With cuts in order, the last cut is passed only when all are. *)
let rec (last_cut @ total) (s : cuts) (x : int) (k : {k : natural | ordered s k}) :
    {u : unit | k = 0 || passes s x (k - 1) = (passed s x k = k)} =
  passed_def s x k; ordered_def s k;
  if k = 0 then ()
  else if k = 1 then passed_def s x 0
  else begin
    last_cut s x (k - 1); passed_range s x (k - 1);
    edge_def s (k - 2); passes_def s x (k - 1); passes_def s x (k - 2)
  end
[@@decreases let k : int = k in k]

let rec (cut_of_first @ total) (s : cuts) (x : int) (n : {n : natural | ordered s n})
    (k : {k : int | 0 <= k && k < n}) :
    {u : unit | passes s x k = (k < passed s x n)} =
  passed_def s x n; ordered_def s n; passed_range s x (n - 1); last_cut s x n;
  if k = n - 1 then ()
  else begin cut_of_first s x (n - 1) k; last_cut s x (n - 1) end
[@@decreases let n : int = n in n]

let rec (ordered_first @ total) (s : cuts) (n : {n : natural | ordered s n})
    (k : {k : int | 0 <= k && k <= n}) : {u : unit | ordered s k} =
  ordered_def s n;
  if k = n then () else if n = 1 then ordered_def s k else ordered_first s (n - 1) k
[@@decreases let n : int = n in n]

(* The level is the place of the value among the cuts: it lies above the cuts before that
   place, and below all others. *)
let (level_place @ total) (s : scale) (x : {x : int | present s.range x})
    (k : {k : int | 0 <= k && k < Iarray.length s.bounds}) :
    {u : unit | passes s x k = (k < level s x)} =
  good_def s; level_def s x; cut_of_first s x (Iarray.length s.bounds) k

(* {2 Scales written out in a program}  [one_cut] and then [next_cut] for each further cut
   show that the cuts are in order, so that no check is needed at run time. *)

let (one_cut @ total) (s : cuts) : {u : unit | ordered s 1} = ordered_def s 1

let (next_cut @ total) (s : cuts)
    (k : {k : int | 1 <= k && ordered s k && item s.bounds (k - 1) < item s.bounds k}) :
    {u : unit | ordered s (k + 1)} =
  ordered_def s (k + 1); edge_def s (k - 1)

(* {1 Code} *)

let[@inline] (at_cut @ total) (s : cuts) (k : int) : {b : bool | b = equal_above s k} =
  ghost_ (equal_above_def s k);
  0 <= k && k < Iarray.length s.above && Iarray.Refined.get s.above k

let[@inline] (is_above @ total) (s : cuts) (x : int) (k : int) : {b : bool | b = passes s x k} =
  ghost_ (passes_def s x k);
  let b = get s.bounds k in
  if at_cut s k then b <= x else b < x

(* Stops at the first cut that the value does not lie above. *)
let rec (climb @ total) (s : scale) (x : int)
    (k : {k : int | 0 <= k && k <= Iarray.length s.bounds && passed s x k = k}) :
    {l : int | l = passed s x (Iarray.length s.bounds)} =
  if k = Iarray.length s.bounds then k
  else if is_above s x k then begin
    ghost_ (passed_def s x (k + 1));
    climb s x (k + 1)
  end else begin
    ghost_ (good_def s; cut_of_first s x (Iarray.length s.bounds) k;
            passed_range s x (Iarray.length s.bounds);
            if k = 0 then () else begin
              ordered_first s (Iarray.length s.bounds) k; last_cut s x k;
              cut_of_first s x (Iarray.length s.bounds) (k - 1) end);
    k
  end
[@@decreases let k : int = k in Iarray.length s.bounds - k]

let (level_of @ total) (s : scale) (x : int) : {l : int | l = level s x} =
  ghost_ (level_def s x; passed_def s x 0);
  if is_present s.range x then climb s x 0 else s.missing

let (level_down_of @ total) (s : scale) (x : int) : {l : int | l = level_down s x} =
  ghost_ (level_down_def s x; passed_def s x 0);
  if is_present s.range x then Iarray.length s.bounds - climb s x 0 else s.missing

let rec (in_order @ total) (s : cuts) (k : int) : {b : bool | b = ordered s k} =
  ghost_ (ordered_def s k; edge_def s (k - 2));
  if 2 <= k then
    let a = get s.bounds (k - 2) in
    let b = get s.bounds (k - 1) in
    (a < b || (a = b && at_cut s (k - 2) && not (at_cut s (k - 1)))) && in_order s (k - 1)
  else true
[@@decreases let k : int = k in if 0 < k then k else 0]

(* The scale itself, or nothing when it is not a good one: the cuts are out of order, or the
   number of sides is not the number of cuts. *)
let (make @ total) (s : cuts) :
    {o : scale option | match o with Some g -> (let t : cuts = g in t === s) | None -> not (good s)} =
  ghost_ (good_def s);
  if Iarray.length s.above = Iarray.length s.bounds && in_order s (Iarray.length s.bounds) then
    let g : scale = s in
    Some g
  else None
