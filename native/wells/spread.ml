(* Grids with weights that count days. Each day falls to at most one grid. So the sum of values and
   weights over the grids is the sum over the days of the value of the grid of each day. *)
open Exact

(* [hit k d]: day [d] counts for grid [k]. *)
type hits = (int -> int -> bool)
type f = (int -> int)

let[@def] rec count (hit : hits @ total stateless) (from : int) (k : int) (n : int) = if from < n then count hit from k (n - 1) + (if hit k (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in let f : int = from in if f < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int f) else 0Z]

(* Over the first [g] grids: value times days, for the days from [from] up to, and without, [n]. *)
let[@def] rec by_grid (hit : hits @ total stateless) (v : f @ total stateless) (from : int) (n : int) (g : int) : Bigint.t =
  if 0 < g then Bigint.add (by_grid hit v from n (g - 1)) (if present (v (g - 1)) then Bigint.mul (Bigint.of_int (v (g - 1))) (Bigint.of_int (count hit from (g - 1) n)) else 0Z) else 0Z
[@@decreases let g : int = g in if 0 < g then g else 0]

(* The value of day [d]. *)
let[@def] rec on_day (hit : hits @ total stateless) (v : f @ total stateless) (g : int) (d : int) =
  if g <= 0 then 0 else if hit (g - 1) d then (if present (v (g - 1)) then v (g - 1) else 0) else on_day hit v (g - 1) d
[@@decreases let g : int = g in if 0 < g then g else 0]

let[@def] rec by_day (hit : hits @ total stateless) (v : f @ total stateless) (g : int) (from : int) (n : int) : Bigint.t =
  if from < n then Bigint.add (by_day hit v g from (n - 1)) (Bigint.of_int (on_day hit v g (n - 1))) else 0Z
[@@decreases let n : int = n in let f : int = from in if f < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int f) else 0Z]

type day = {d : int | -1_000_000 <= d && d <= 1_000_000}

let rec (nobody @ total) (hit : hits @ total stateless) (v : f @ total stateless) (g : int) (d : int) (no : ((k : {k : int | 0 <= k && k < g}) -> {u : unit | not (hit k d)}) @ total) : {u : unit | on_day hit v g d = 0} =
  on_day_def hit v g d; if 0 < g then begin no (g - 1); nobody hit v (g - 1) d (fun k -> no k) end else ()
[@@decreases let g : int = g in if 0 < g then g else 0]

let rec (count_range @ total) (hit : hits @ total stateless) (from : day) (k : int) (n : {n : day | from <= n}) : {u : unit | 0 <= count hit from k n && count hit from k n <= n - from} =
  count_def hit from k n; if from = n then () else count_range hit from k (n - 1)
[@@decreases let n : int = n in let f : int = from in n - f]

let (once_more @ total) (v : int) (c : {c : int | 0 <= c && c <= 1_000_000_000}) :
    {u : unit | Bigint.mul (Bigint.of_int v) (Bigint.of_int (c + 1)) = Bigint.add (Bigint.mul (Bigint.of_int v) (Bigint.of_int c)) (Bigint.of_int v)} = ()

let rec (day_added @ total) (hit : hits @ total stateless) (v : f @ total stateless) (from : day) (n : {n : day | from < n}) (g : int)
    (one : ((k : {k : int | 0 <= k && k < g}) -> (l : {l : int | 0 <= l && l < k}) -> {u : unit | not (hit k (n - 1) && hit l (n - 1))}) @ total) :
    {u : unit | by_grid hit v from n g = Bigint.add (by_grid hit v from (n - 1) g) (Bigint.of_int (on_day hit v g (n - 1)))} =
  by_grid_def hit v from n g; by_grid_def hit v from (n - 1) g; on_day_def hit v g (n - 1);
  if 0 < g then begin
    count_def hit from (g - 1) n; count_range hit from (g - 1) (n - 1); once_more (v (g - 1)) (count hit from (g - 1) (n - 1)); day_added hit v from n (g - 1) (fun k l -> one k l);
    if hit (g - 1) (n - 1) then nobody hit v (g - 1) (n - 1) (fun l -> one (g - 1) l) else ()
  end else ()
[@@decreases let g : int = g in if 0 < g then g else 0]

let rec (nothing @ total) (hit : hits @ total stateless) (v : f @ total stateless) (from : int) (g : int) : {u : unit | by_grid hit v from from g = 0Z} =
  by_grid_def hit v from from g; if 0 < g then begin count_def hit from (g - 1) from; nothing hit v from (g - 1) end else ()
[@@decreases let g : int = g in if 0 < g then g else 0]

let rec (days_and_grids @ total) (hit : hits @ total stateless) (v : f @ total stateless) (g : int) (from : day) (n : {n : day | from <= n})
    (one : ((d : int) -> (k : {k : int | 0 <= k && k < g}) -> (l : {l : int | 0 <= l && l < k}) -> {u : unit | not (hit k d && hit l d)}) @ total) :
    {u : unit | by_grid hit v from n g = by_day hit v g from n} =
  by_day_def hit v g from n;
  if from = n then nothing hit v from g else begin day_added hit v from n g (fun k l -> one (n - 1) k l); days_and_grids hit v g from (n - 1) (fun d k l -> one d k l) end
[@@decreases let n : int = n in let f : int = from in n - f]

let rec (day_within @ total) (hit : hits @ total stateless) (v : f @ total stateless) (top : {t : int | 0 <= t}) (g : int) (d : int)
    (fits : ((k : int) -> {u : unit | not (present (v k)) || (0 <= v k && v k <= top)}) @ total) : {u : unit | 0 <= on_day hit v g d && on_day hit v g d <= top} =
  on_day_def hit v g d; if 0 < g then begin fits (g - 1); day_within hit v top (g - 1) d fits end else ()
[@@decreases let g : int = g in if 0 < g then g else 0]

let rec (days_within @ total) (hit : hits @ total stateless) (v : f @ total stateless) (top : {t : int | 0 <= t}) (g : int) (from : day) (n : {n : day | from <= n})
    (fits : ((k : int) -> {u : unit | not (present (v k)) || (0 <= v k && v k <= top)}) @ total) :
    {u : unit | Bigint.( <= ) 0Z (by_day hit v g from n) && Bigint.( <= ) (by_day hit v g from n) (Bigint.mul (Bigint.of_int top) (Bigint.of_int (n - from)))} =
  by_day_def hit v g from n; if from = n then () else begin day_within hit v top g (n - 1) fits; days_within hit v top g from (n - 1) fits end
[@@decreases let n : int = n in let f : int = from in n - f]
