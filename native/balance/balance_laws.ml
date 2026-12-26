(* Facts about the definitions in [Balance_spec]. *)
open Balance_spec

(* {1 Bounds} *)

let (at_range @ total) (s : int iarray) (d : int) : {u : unit | -1 <= at s d && at s d <= 10_000_000} =
  at_def s d; ()

let (at_period_range @ total) (s : int iarray) (p : int) :
    {u : unit | -1 <= at_period s p && at_period s p <= 1_000_000_000} =
  at_period_def s p; ()

(* A sum of days is missing, or 0 or more and without overflow. *)
let rec (total_range @ total) (s : int iarray) (a : int) (k : days) :
    {u : unit | -1 <= total s a k && total s a k <= k * 10_000_000} =
  total_def s a k;
  if k = 0 then () else begin
    total_range s a (k - 1);
    at_range s (a + (k - 1));
    plus_def (total s a (k - 1)) (at s (a + (k - 1)))
  end
[@@decreases let k : int = k in k]

(* {1 Missing values} *)

(* A missing day makes every sum with that day in it missing. *)
let rec (missing_day @ total) (s : int iarray) (a : days) (k : days)
    (d : {d : int | a <= d && d < a + k && at s d < 0}) : {u : unit | total s a k = -1} =
  total_def s a k;
  plus_def (total s a (k - 1)) (at s (a + (k - 1)));
  if d = a + (k - 1) then () else missing_day s a (k - 1) d
[@@decreases let k : int = k in k]

(* Without a missing day the sum is known. *)
let[@def] rec all_present (s : int iarray) (a : int) (k : int) =
  if 0 < k then all_present s a (k - 1) && 0 <= at s (a + (k - 1)) else true
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (known_total @ total) (s : int iarray) (a : days) (k : days) :
    {u : unit | (0 <= total s a k) = all_present s a k} =
  total_def s a k; all_present_def s a k;
  if k = 0 then () else begin
    known_total s a (k - 1);
    total_range s a (k - 1); at_range s (a + (k - 1));
    plus_def (total s a (k - 1)) (at s (a + (k - 1)))
  end
[@@decreases let k : int = k in k]

(* {1 Sums of parts} *)

let (plus_assoc @ total) (a : {a : int | -1 <= a && a <= 100_000_000_000_000})
    (b : {b : int | -1 <= b && b <= 100_000_000_000_000}) (c : {c : int | -1 <= c && c <= 100_000_000_000_000}) :
    {u : unit | plus (plus a b) c = plus a (plus b c)} =
  plus_def a b; plus_def (plus a b) c; plus_def b c; plus_def a (plus b c); ()

let (plus_zero @ total) (a : {a : int | -1 <= a}) : {u : unit | plus a 0 = a && plus 0 a = a} =
  plus_def a 0; plus_def 0 a; ()

(* The sum of [j + k] days is that of the first [j] and that of the next [k]. *)
let rec (split @ total) (s : int iarray) (a : days) (j : days) (k : {k : days | j + k <= 40_000}) :
    {u : unit | total s a (j + k) = plus (total s a j) (total s (a + j) k)} =
  total_def s (a + j) k; total_range s a j;
  if k = 0 then plus_zero (total s a j) else begin
    split s a j (k - 1);
    total_def s a (j + k);
    total_range s (a + j) (k - 1); at_range s (a + j + (k - 1));
    plus_assoc (total s a j) (total s (a + j) (k - 1)) (at s (a + j + (k - 1)))
  end
[@@decreases let k : int = k in k]

(* {1 The periods} *)

let[@def] rec sum_rain (ps : period list) =
  match ps with [] -> 0 | x :: rest -> plus x.rain (sum_rain rest)
let[@def] rec sum_runoff (ps : period list) =
  match ps with [] -> 0 | x :: rest -> plus x.runoff (sum_runoff rest)
let[@def] rec sum_et (ps : period list) =
  match ps with [] -> 0 | x :: rest -> plus x.et (sum_et rest)

type length = {l : int | 1 <= l && l <= 40_000}

let[@def] next (n : days) (len : length) (a : days) = if a + len < n then a + len else n

let (step @ total) (n : days) (len : length) (a : {a : days | a < n}) :
    {u : unit | a < next n len a && next n len a <= n && next n len a = a + length_from n len a
      && 1 <= length_from n len a && length_from n len a <= len} =
  next_def n len a; length_from_def n len a; ()

(* The rain of the periods adds up to the rain of the days. *)
let rec (rain_adds_up @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool) (w : int) :
    {u : unit | sum_rain (periods rain runoff et n len a p ok w) = total rain a (n - a)} =
  periods_def rain runoff et n len a p ok w;
  sum_rain_def (periods rain runoff et n len a p ok w);
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    let k : {k : days | k = length_from n len a} = length_from n len a in
    period_def rain runoff et n len a p ok w;
    let x : {x : period | x === period rain runoff et n len a p ok w} = period rain runoff et n len a p ok w in
    rain_adds_up rain runoff et n len b (p + 1) x.storage_known x.storage;
    split rain a k (n - b)
  end else total_def rain a (n - a)
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

(* The runoff of the periods adds up to the runoff of the days. *)
let rec (runoff_adds_up @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool) (w : int) :
    {u : unit | sum_runoff (periods rain runoff et n len a p ok w) = total runoff a (n - a)} =
  periods_def rain runoff et n len a p ok w;
  sum_runoff_def (periods rain runoff et n len a p ok w);
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    let k : {k : days | k = length_from n len a} = length_from n len a in
    period_def rain runoff et n len a p ok w;
    let x : {x : period | x === period rain runoff et n len a p ok w} = period rain runoff et n len a p ok w in
    runoff_adds_up rain runoff et n len b (p + 1) x.storage_known x.storage;
    split runoff a k (n - b)
  end else total_def runoff a (n - a)
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

(* How many periods there are, and the evapotranspiration of [m] periods from [p] on. *)
let[@def] rec count (ps : period list) = match ps with [] -> 0 | _ :: rest -> 1 + count rest

let[@def] rec total_et (et : int iarray) (p : int) (m : int) =
  if 0 < m then plus (at_period et p) (total_et et (p + 1) (m - 1)) else 0
[@@decreases let m : int = m in if 0 < m then m else 0]

(* There are at most as many periods as days. *)
let rec (count_range @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool) (w : int) :
    {u : unit | 0 <= count (periods rain runoff et n len a p ok w)
      && count (periods rain runoff et n len a p ok w) <= n - a} =
  periods_def rain runoff et n len a p ok w;
  count_def (periods rain runoff et n len a p ok w);
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    let x : {x : period | x === period rain runoff et n len a p ok w} = period rain runoff et n len a p ok w in
    count_range rain runoff et n len b (p + 1) x.storage_known x.storage
  end else ()
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

let rec (et_adds_up @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool) (w : int) :
    {u : unit | sum_et (periods rain runoff et n len a p ok w)
      = total_et et p (count (periods rain runoff et n len a p ok w))} =
  let ps : {ps : period list | ps === periods rain runoff et n len a p ok w} =
    periods rain runoff et n len a p ok w in
  periods_def rain runoff et n len a p ok w;
  count_range rain runoff et n len a p ok w;
  count_def ps; sum_et_def ps; total_et_def et p (count ps);
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    period_def rain runoff et n len a p ok w;
    let x : {x : period | x === period rain runoff et n len a p ok w} = period rain runoff et n len a p ok w in
    count_range rain runoff et n len b (p + 1) x.storage_known x.storage;
    et_adds_up rain runoff et n len b (p + 1) x.storage_known x.storage
  end else ()
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

(* {1 Each day is in one period} *)

let[@def] rec holding (d : int) (ps : period list) =
  match ps with
  | [] -> 0
  | x :: rest -> (if x.first <= d && d < x.first + x.days then 1 else 0) + holding d rest

let rec (partition @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool) (w : int) (d : int) :
    {u : unit | holding d (periods rain runoff et n len a p ok w) = (if a <= d && d < n then 1 else 0)} =
  periods_def rain runoff et n len a p ok w;
  holding_def d (periods rain runoff et n len a p ok w);
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    period_def rain runoff et n len a p ok w;
    let x : {x : period | x === period rain runoff et n len a p ok w} = period rain runoff et n len a p ok w in
    partition rain runoff et n len b (p + 1) x.storage_known x.storage d
  end else ()
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

(* {1 The running total} *)

let[@def] rec none_known (ps : period list) =
  match ps with [] -> true | x :: rest -> x.storage_known = false && none_known rest

(* After a period that is not known, no later storage is. *)
let[@def] rec stays_missing (ps : period list) =
  match ps with
  | [] -> true
  | x :: rest ->
    (if x.known then true else x.storage_known = false)
    && (if x.storage_known then true else none_known rest) && stays_missing rest

let rec (missing_from_start @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (w : int) :
    {u : unit | none_known (periods rain runoff et n len a p false w)} =
  periods_def rain runoff et n len a p false w;
  none_known_def (periods rain runoff et n len a p false w);
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    period_def rain runoff et n len a p false w;
    let x : {x : period | x === period rain runoff et n len a p false w} = period rain runoff et n len a p false w in
    missing_from_start rain runoff et n len b (p + 1) x.storage
  end else ()
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

let rec (missing_stays @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool) (w : int) :
    {u : unit | stays_missing (periods rain runoff et n len a p ok w)} =
  periods_def rain runoff et n len a p ok w;
  stays_missing_def (periods rain runoff et n len a p ok w);
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    period_def rain runoff et n len a p ok w;
    let x : {x : period | x === period rain runoff et n len a p ok w} = period rain runoff et n len a p ok w in
    missing_stays rain runoff et n len b (p + 1) x.storage_known x.storage;
    if x.storage_known then () else missing_from_start rain runoff et n len b (p + 1) x.storage
  end else ()
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

(* The storage at the end, given the storage [w] before the first period. *)
let[@def] rec final (w : int) (ps : period list) =
  match ps with [] -> w | x :: rest -> final x.storage rest
let[@def] rec final_known (ok : bool) (ps : period list) =
  match ps with [] -> ok | x :: rest -> final_known x.storage_known rest
let[@def] rec all_known (ps : period list) =
  match ps with [] -> true | x :: rest -> x.known && all_known rest
let[@def] rec sum_change (ps : period list) =
  match ps with [] -> 0 | x :: rest -> x.change + sum_change rest

(* The storage at the end is known exactly when every change is, and it is then
   the storage at the start with all changes added. *)
let rec (final_is_sum @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool) (w : int) :
    {u : unit | final_known ok (periods rain runoff et n len a p ok w)
        = (ok && all_known (periods rain runoff et n len a p ok w))
      && (if ok && all_known (periods rain runoff et n len a p ok w)
          then final w (periods rain runoff et n len a p ok w)
            = w + sum_change (periods rain runoff et n len a p ok w) else true)} =
  let ps : {ps : period list | ps === periods rain runoff et n len a p ok w} =
    periods rain runoff et n len a p ok w in
  periods_def rain runoff et n len a p ok w;
  final_def w ps; final_known_def ok ps; all_known_def ps; sum_change_def ps;
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    period_def rain runoff et n len a p ok w;
    let x : {x : period | x === period rain runoff et n len a p ok w} = period rain runoff et n len a p ok w in
    final_is_sum rain runoff et n len b (p + 1) x.storage_known x.storage
  end else ()
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

(* When every period is known, the changes add up to all rain less all runoff
   less all evapotranspiration, and none of the three is missing. *)
let rec (change_is_balance @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool) (w : int) :
    {u : unit | let ps : period list = periods rain runoff et n len a p ok w in
      if all_known ps then
        0 <= sum_rain ps && sum_rain ps <= (n - a) * 10_000_000
        && 0 <= sum_runoff ps && sum_runoff ps <= (n - a) * 10_000_000
        && 0 <= sum_et ps && sum_et ps <= (n - a) * 1_000_000_000
        && sum_change ps = sum_rain ps - sum_runoff ps - sum_et ps
      else true} =
  let ps : {ps : period list | ps === periods rain runoff et n len a p ok w} =
    periods rain runoff et n len a p ok w in
  periods_def rain runoff et n len a p ok w;
  all_known_def ps; sum_change_def ps; sum_rain_def ps; sum_runoff_def ps; sum_et_def ps;
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    let k : {k : days | k = length_from n len a} = length_from n len a in
    period_def rain runoff et n len a p ok w;
    let x : {x : period | x === period rain runoff et n len a p ok w} = period rain runoff et n len a p ok w in
    no_gap_def x.rain x.runoff x.et;
    total_range rain a k; total_range runoff a k; at_period_range et p;
    change_is_balance rain runoff et n len b (p + 1) x.storage_known x.storage;
    let rest : {r : period list | r === periods rain runoff et n len b (p + 1) x.storage_known x.storage} =
      periods rain runoff et n len b (p + 1) x.storage_known x.storage in
    plus_def x.rain (sum_rain rest); plus_def x.runoff (sum_runoff rest); plus_def x.et (sum_et rest)
  end else ()
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

(* The same for every period: its storage is the storage [w] at the start with
   the changes [c] of the periods before it and its own. *)
let[@def] rec running (ok : bool) (w : int) (c : int) (ps : period list) =
  match ps with
  | [] -> true
  | x :: rest ->
    x.storage_known = (ok && x.known)
    && (if x.storage_known then x.storage = w + (c + x.change) else true)
    && running x.storage_known w (c + x.change) rest

let rec (running_total @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool) (w : int) (c : int)
    (now : {now : int | if ok then now = w + c else true}) :
    {u : unit | running ok w c (periods rain runoff et n len a p ok now)} =
  periods_def rain runoff et n len a p ok now;
  running_def ok w c (periods rain runoff et n len a p ok now);
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    period_def rain runoff et n len a p ok now;
    let x : {x : period | x === period rain runoff et n len a p ok now} = period rain runoff et n len a p ok now in
    running_total rain runoff et n len b (p + 1) x.storage_known w (c + x.change) x.storage
  end else ()
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]

(* No storage overflows: each day changes it by at most 1,020 m. *)
let[@def] rec within (m : int) (ps : period list) =
  match ps with [] -> true | x :: rest -> -m <= x.storage && x.storage <= m && within m rest

let rec (storage_range @ total) (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : length) (a : {a : days | a <= n}) (p : int) (ok : bool)
    (w : {w : int | -1_000_000_000_000_000 - a * 1_020_000_000 <= w && w <= 1_000_000_000_000_000 + a * 1_020_000_000}) :
    {u : unit | within 2_000_000_000_000_000 (periods rain runoff et n len a p ok w)} =
  periods_def rain runoff et n len a p ok w;
  within_def 2_000_000_000_000_000 (periods rain runoff et n len a p ok w);
  if a < n then begin
    step n len a; next_def n len a;
    let b : {b : days | b = next n len a} = next n len a in
    let k : {k : days | k = length_from n len a} = length_from n len a in
    period_def rain runoff et n len a p ok w;
    let x : {x : period | x === period rain runoff et n len a p ok w} = period rain runoff et n len a p ok w in
    total_range rain a k; total_range runoff a k; at_period_range et p; no_gap_def x.rain x.runoff x.et;
    storage_range rain runoff et n len b (p + 1) x.storage_known x.storage
  end else ()
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]
