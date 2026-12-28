(* The old sums over pixels are the shared ones: for each code, map and areas, with no bound on any number. *)
module N = Shared_terrain
module Q = Shared_sums
module O = Old_sums
let rec (along_eq @ total) (at : (N.place -> int) @ total) (x : (int -> int) @ total) (g : int) (r : int) (from : int) (n : int) :
    {u : unit | let f = N.area_if g in O.along at x g r from n = Q.along f at x r from n} =
  let f = N.area_if g in let p : N.place = { r; c = from + (n - 1) } in
  O.along_def at x g r from n; Q.along_def f at x r from n; O.weight_def at x g p; N.weight_is at x g p;
  if n <= 0 then () else along_eq at x g r from (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (over_eq @ total) (at : (N.place -> int) @ total) (x : (int -> int) @ total) (g : int) (row : int) (n : int) (col : int)
    (width : int) : {u : unit | let f = N.area_if g in O.over at x g row n col width = Q.over f at x row n col width} =
  let f = N.area_if g in O.over_def at x g row n col width; Q.over_def f at x row n col width;
  if n <= 0 then () else begin over_eq at x g row (n - 1) col width; along_eq at x g (row + (n - 1)) col width end
[@@decreases let n : int = n in if 0 < n then n else 0]
let (everywhere_eq @ total) (at : (N.place -> int) @ total) (x : (int -> int) @ total) (g : int) :
    {u : unit | O.old_everywhere at x g = N.everywhere at x g} =
  let f = N.area_if g in O.old_everywhere_def at x g; N.everywhere_def at x g; Q.sum_def f at x;
  over_eq at x g (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000
let rec (number_eq @ total) (at : (N.place -> int) @ total) (g : int) (r : int) (from : int) (n : int) :
    {u : unit | let f = N.area_if g in O.number at g r from n = Q.number f at r from n} =
  let f = N.area_if g in let p : N.place = { r; c = from + (n - 1) } in
  O.number_def at g r from n; Q.number_def f at r from n; N.area_if_def g (at p) 1;
  if n <= 0 then () else number_eq at g r from (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (area_eq @ total) (at : (N.place -> int) @ total) (c : N.corner) (g : int) (row : int) (n : int) (col : int) (width : int) :
    {u : unit | let f = N.area_if g in let x = Plane.area_in c in O.Sum.area at c g row n col width = Q.Sum.area f at x row n col width} =
  let f = N.area_if g in let x = Plane.area_in c in O.Sum.area_def at c g row n col width; Q.Sum.area_def f at x row n col width;
  if n <= 0 then () else begin area_eq at c g row (n - 1) col width; number_eq at g (row + (n - 1)) col width end
[@@decreases let n : int = n in if 0 < n then n else 0]
let (area_of_code_eq @ total) (at : (N.place -> int) @ total) (c : N.corner) (g : int) (row : int) (n : int) (col : int) (width : int) :
    {u : unit | O.Sum.area at c g row n col width = Plane_facts.area_of_code at c g row n col width} =
  Plane_facts.area_of_code_def at c g row n col width; area_eq at c g row n col width
