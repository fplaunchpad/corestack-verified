(* The code that ships. It returns the list of periods that [Balance_spec]
   defines. *)
open Balance_spec

let (day @ total) (s : int iarray) (d : int) : {v : int | v = at s d} =
  ghost_ (at_def s d);
  if 0 <= d && d < Iarray.length s then
    let v = Iarray.Refined.get s d in
    if 0 <= v && v <= 10_000_000 then v else -1
  else -1

let (of_period @ total) (s : int iarray) (p : int) : {v : int | v = at_period s p} =
  ghost_ (at_period_def s p);
  if 0 <= p && p < Iarray.length s then
    let v = Iarray.Refined.get s p in
    if 0 <= v && v <= 1_000_000_000 then v else -1
  else -1

let[@inline] (add @ total) (a : int) (b : int) : {c : int | c = plus a b} =
  ghost_ (plus_def a b);
  if a < 0 || b < 0 then -1 else a + b

let rec (sum @ total) (s : int iarray) (a : int) (k : days) (i : {i : int | 0 <= i && i <= k})
    (t : {t : int | t = total s a i}) : {t : int | t = total s a k} =
  if i = k then t
  else begin
    ghost_ (total_def s a (i + 1));
    sum s a k (i + 1) (add t (day s (a + i)))
  end
[@@decreases let i : int = i in let k : int = k in k - i]

let (one @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : {l : int | 1 <= l && l <= 40_000}) (a : {a : days | a < n}) (p : int) (ok : bool) (w : int) :
    {x : period | x === period rain runoff et n len a p ok w} =
  let k = if a + len < n then len else n - a in
  ghost_ (length_from_def n len a; total_def rain a 0; total_def runoff a 0;
          period_def rain runoff et n len a p ok w);
  let r = sum rain a k 0 0 in
  let q = sum runoff a k 0 0 in
  let e = of_period et p in
  let g = 0 <= r && 0 <= q && 0 <= e in
  ghost_ (no_gap_def r q e);
  let c = if g then r - q - e else 0 in
  let s = ok && g in
  { first = a; days = k; rain = r; runoff = q; et = e; known = g; change = c;
    storage_known = s; storage = if s then w + c else 0 }

let rec (run @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : {l : int | 1 <= l && l <= 40_000}) (a : days) (p : int) (ok : bool) (w : int) :
    {ps : period list | ps === periods rain runoff et n len a p ok w} =
  ghost_ (periods_def rain runoff et n len a p ok w);
  if a < n then
    let x = one rain runoff et n len a p ok w in
    let b = if a + len < n then a + len else n in
    let rest = run rain runoff et n len b (p + 1) x.storage_known x.storage in
    x :: rest
  else []
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]
