(* The deviation and its class a second time, on the numbers of the file. Each daily number counts with the weight of its cell, and the classes are said
   as shares of the normal.

   Of an accepted file number 4 is how many past years there are (P) and number 5 how many cells (C). The weight of cell i, counted from 0, is number 8 + i.
   Its rain on day t of year y is number 8 + C + 28 (P + 1) i + 28 y + t, where year 0 is the season and t goes from 0 to 27. *)
open Numbers
open Common_spec
open Deviation_spec

(* {1 The words of the law} *)

module Says = struct
  (* The first day of cell [i]. [p] and [c] are P and C. *)
  let[@def] home (p : int) (c : int) (i : int) = 8 + c + 28 * ((p + 1) * i)

  (* One week from day [t] of it on, 0 to 6: how many numbers are missing, and weight times rain of each day. [at] is the place of its first day. *)
  let[@def] rec lost (b : bytes) (at : int) (t : int) : int = if 0 <= t && t < 7 then (if num b (at + t) < 0 then 1 else 0) + lost b at (t + 1) else 0
  [@@decreases let t : int = t in if 0 <= t && t < 7 then 7 - t else 0]
  let[@def] rec share (b : bytes) (w : int) (at : int) (t : int) : Bigint.t =
    if 0 <= t && t < 7 then Bigint.add (Bigint.mul (Bigint.of_int w) (Bigint.of_int (num b (at + t)))) (share b w at (t + 1)) else 0Z
  [@@decreases let t : int = t in if 0 <= t && t < 7 then 7 - t else 0]
  (* The same week in the years from [y] up to and without [n]. [at] is its first day in year 0. *)
  let[@def] rec years_lost (b : bytes) (at : int) (y : int) (n : int) : int = if 0 <= y && y < n then lost b (at + 28 * y) 0 + years_lost b at (y + 1) n else 0
  [@@decreases let y : int = y in let n : int = n in if 0 <= y && y < n then n - y else 0]
  let[@def] rec years_share (b : bytes) (w : int) (at : int) (y : int) (n : int) : Bigint.t =
    if 0 <= y && y < n then Bigint.add (share b w (at + 28 * y) 0) (years_share b w at (y + 1) n) else 0Z
  [@@decreases let y : int = y in let n : int = n in if 0 <= y && y < n then n - y else 0]

  (* Week [k], 1 to 4, of the season (year 0) or of the normal (years 1 to P). *)
  let[@def] first (normal : bool) = if normal then 1 else 0
  let[@def] behind (p : int) (normal : bool) = if normal then p + 1 else 1
  let[@def] gaps (b : bytes) (p : int) (c : int) (normal : bool) (k : int) (i : int) = years_lost b (home p c i + 7 * (k - 1)) (first normal) (behind p normal)
  let[@def] rain (b : bytes) (p : int) (c : int) (normal : bool) (k : int) (w : int) (i : int) = years_share b w (home p c i + 7 * (k - 1)) (first normal) (behind p normal)

  (* Over the cells from [i] on, of those without a gap in this week: weight times rain, and the weight once for each year. Then how many cells have a gap. *)
  let[@def] rec amount (b : bytes) (p : int) (c : int) (normal : bool) (k : int) (i : int) : Bigint.t =
    if 0 <= i && i < c then Bigint.add (if gaps b p c normal k i = 0 then rain b p c normal k (num b (8 + i)) i else 0Z) (amount b p c normal k (i + 1)) else 0Z
  [@@decreases let i : int = i in let c : int = c in if 0 <= i && i < c then c - i else 0]
  let[@def] rec weights (b : bytes) (p : int) (c : int) (normal : bool) (k : int) (i : int) : Bigint.t =
    if 0 <= i && i < c then Bigint.add (if gaps b p c normal k i = 0 then Bigint.of_int (num b (8 + i)) else 0Z) (weights b p c normal k (i + 1)) else 0Z
  [@@decreases let i : int = i in let c : int = c in if 0 <= i && i < c then c - i else 0]
  let[@def] weighed (b : bytes) (p : int) (c : int) (normal : bool) (k : int) = Bigint.mul (Bigint.of_int (if normal then p else 1)) (weights b p c normal k 0)
  let[@def] rec holes (b : bytes) (p : int) (c : int) (normal : bool) (k : int) (i : int) : int =
    if 0 <= i && i < c then (if gaps b p c normal k i = 0 then 0 else 1) + holes b p c normal k (i + 1) else 0
  [@@decreases let i : int = i in let c : int = c in if 0 <= i && i < c then c - i else 0]

  (* a1 / v1 + a2 / v2 + a3 / v3 + a4 / v4 over the product of the four. *)
  let[@def] over (a1 : Bigint.t) (v1 : Bigint.t) (a2 : Bigint.t) (v2 : Bigint.t) (a3 : Bigint.t) (v3 : Bigint.t) (a4 : Bigint.t) (v4 : Bigint.t) : Bigint.t =
    Bigint.( + ) (Bigint.( + ) (Bigint.( * ) a1 (Bigint.( * ) v2 (Bigint.( * ) v3 v4))) (Bigint.( * ) a2 (Bigint.( * ) v1 (Bigint.( * ) v3 v4))))
      (Bigint.( + ) (Bigint.( * ) a3 (Bigint.( * ) v1 (Bigint.( * ) v2 v4))) (Bigint.( * ) a4 (Bigint.( * ) v1 (Bigint.( * ) v2 v3))))
  let[@def] top (b : bytes) (p : int) (c : int) (normal : bool) : Bigint.t =
    let a k = amount b p c normal k 0 in let v k = weighed b p c normal k in over (a 1) (v 1) (a 2) (v 2) (a 3) (v 3) (a 4) (v 4)
  let[@def] under (b : bytes) (p : int) (c : int) (normal : bool) : Bigint.t = let v k = weighed b p c normal k in Bigint.( * ) (v 1) (Bigint.( * ) (v 2) (Bigint.( * ) (v 3) (v 4)))

  (* Each week has a cell without a gap and, when [strict], no cell with one. *)
  let[@def] week_known (b : bytes) (p : int) (c : int) (strict : bool) (normal : bool) (k : int) =
    Bigint.( < ) 0Z (weights b p c normal k 0) && (not strict || holes b p c normal k 0 = 0)
  let[@def] weeks_known (b : bytes) (p : int) (c : int) (strict : bool) (normal : bool) =
    week_known b p c strict normal 1 && week_known b p c strict normal 2 && week_known b p c strict normal 3 && week_known b p c strict normal 4

  (* {2 Each cell on its own}  The rain of its 28 days with the weight 1. *)
  let[@def] all_gaps (b : bytes) (p : int) (c : int) (normal : bool) (i : int) = gaps b p c normal 1 i + gaps b p c normal 2 i + gaps b p c normal 3 i + gaps b p c normal 4 i
  let[@def] all_rain (b : bytes) (p : int) (c : int) (normal : bool) (i : int) : Bigint.t =
    Bigint.( + ) (Bigint.( + ) (rain b p c normal 1 1 i) (rain b p c normal 2 1 i)) (Bigint.( + ) (rain b p c normal 3 1 i) (rain b p c normal 4 1 i))
  let[@def] counts (b : bytes) (p : int) (c : int) (i : int) = all_gaps b p c false i = 0 && all_gaps b p c true i = 0 && Bigint.( < ) 0Z (all_rain b p c true i)
  (* Of the cells that count, from [i] on: the product of their normals, and the sum of weight times (P season - normal) / normal over this product. *)
  let[@def] rec product (b : bytes) (p : int) (c : int) (i : int) : Bigint.t =
    if 0 <= i && i < c then Bigint.( * ) (product b p c (i + 1)) (if counts b p c i then all_rain b p c true i else 1Z) else 1Z
  [@@decreases let i : int = i in let c : int = c in if 0 <= i && i < c then c - i else 0]
  let[@def] rec gains (b : bytes) (p : int) (c : int) (i : int) : Bigint.t =
    if 0 <= i && i < c then
      (if counts b p c i then
         Bigint.( + ) (Bigint.( * ) (gains b p c (i + 1)) (all_rain b p c true i))
           (Bigint.( * ) (Bigint.( * ) (Bigint.of_int (num b (8 + i))) (Bigint.( - ) (Bigint.( * ) (Bigint.of_int p) (all_rain b p c false i)) (all_rain b p c true i))) (product b p c (i + 1)))
       else gains b p c (i + 1))
    else 0Z
  [@@decreases let i : int = i in let c : int = c in if 0 <= i && i < c then c - i else 0]
  let[@def] rec counted (b : bytes) (p : int) (c : int) (i : int) : Bigint.t =
    if 0 <= i && i < c then Bigint.( + ) (if counts b p c i then Bigint.of_int (num b (8 + i)) else 0Z) (counted b p c (i + 1)) else 0Z
  [@@decreases let i : int = i in let c : int = c in if 0 <= i && i < c then c - i else 0]
  let[@def] rec left_out (b : bytes) (p : int) (c : int) (i : int) : int = if 0 <= i && i < c then (if counts b p c i then 0 else 1) + left_out b p c (i + 1) else 0
  [@@decreases let i : int = i in let c : int = c in if 0 <= i && i < c then c - i else 0]

  (* {2 The deviation}  It is 100 [gain] / [base] percent. Numbers 1, 2 and 3 of the file are [mean], [gaps] and [limits]. *)
  let[@def] known (b : bytes) = let p = num b 4 in let c = num b 5 in let strict = num b 2 = 1 in
    if num b 1 = 1 then Bigint.( < ) 0Z (counted b p c 0) && (not strict || left_out b p c 0 = 0)
    else weeks_known b p c strict false && weeks_known b p c strict true && Bigint.( < ) 0Z (top b p c true)
  let[@def] base (b : bytes) : Bigint.t = let p = num b 4 in let c = num b 5 in
    if num b 1 = 1 then Bigint.( * ) (product b p c 0) (counted b p c 0) else Bigint.( * ) (under b p c false) (top b p c true)
  let[@def] gain (b : bytes) : Bigint.t = let p = num b 4 in let c = num b 5 in
    if num b 1 = 1 then gains b p c 0 else Bigint.( - ) (Bigint.( * ) (top b p c false) (under b p c true)) (Bigint.( * ) (under b p c false) (top b p c true))

  (* The line: h is the nearest hundredth of a percent, a half upwards. The rain is in class 0 from 81 percent of the normal on, and in class 1 from 41
     percent on, or above 40 percent with the limits of the manual. t / u is the exact deviation. *)
  let[@def] line (b : bytes) (h : Bigint.t) (k : Bigint.t) (t : Bigint.t) (u : Bigint.t) =
    let g = gain b in let s = base b in let rain = Bigint.( + ) g s in
    if not (known b) then h = -1_000_000Z && k = -1Z && t = 0Z && u = 0Z
    else Bigint.( < ) 0Z s && Bigint.( < ) 0Z u && Bigint.( * ) t s = Bigint.( * ) (Bigint.( * ) 100Z g) u
      && Bigint.( <= ) (Bigint.( * ) (Bigint.( - ) (Bigint.( * ) 2Z h) 1Z) s) (Bigint.( * ) 20_000Z g) && Bigint.( < ) (Bigint.( * ) 20_000Z g) (Bigint.( * ) (Bigint.( + ) (Bigint.( * ) 2Z h) 1Z) s)
      && k = (if Bigint.( <= ) (Bigint.( * ) 81Z s) (Bigint.( * ) 100Z rain) then 0Z
              else if (if num b 3 = 1 then Bigint.( <= ) (Bigint.( * ) 41Z s) (Bigint.( * ) 100Z rain) else Bigint.( < ) (Bigint.( * ) 40Z s) (Bigint.( * ) 100Z rain)) then 1Z else 2Z)
end
open Says

(* {1 The weeks} *)

type accepted = {b : bytes | refused b (job_of b) === None}
type cell_no = {i : int | 0 <= i && i <= 100_000}
let (in_file @ total) (b : accepted) : {u : unit | let p = num b 4 in let c = num b 5 in 1 <= p && p <= 120 && 1 <= c && c <= 100_000 && all_in b 1 1_000_000 8 (8 + c) && all_in b (-1) 2_000_000 (8 + c) (count b)
      && count b = 8 + c + 28 * ((p + 1) * c) && flag (num b 1) && flag (num b 2) && flag (num b 3)} =
  let j = job_of b in job_of_def b; refused_def b j; fits_def b j; Size.wanted_def j;
  if 1 <= j.past && j.past <= 120 && 1 <= j.cells && j.cells <= 100_000 then Place.exact (j.past + 1) j.cells else ()

(* The day is one of the file. *)
let (home_next @ total) (p : {p : int | 1 <= p && p <= 120}) (c : {c : int | 1 <= c && c <= 100_000}) (i : {i : int | 0 <= i && i < c}) :
    {u : unit | home p c (i + 1) = home p c i + 28 * (p + 1) && 8 + c <= home p c i && home p c i + 28 * (p + 1) <= 8 + c + 28 * ((p + 1) * c) && home p c i <= 400_000_000} =
  home_def p c i; home_def p c (i + 1); Place.exact (p + 1) i; Place.exact (p + 1) (i + 1); Place.exact (p + 1) c;
  let q = Bigint.of_int (p + 1) in let x = Bigint.of_int i in let n = Bigint.of_int c in
  let step (q : {q : Bigint.t | Bigint.( <= ) 1Z q && Bigint.( <= ) q 121Z}) (x : Bigint.t) (n : {n : Bigint.t | Bigint.( <= ) (Bigint.( + ) x 1Z) n && Bigint.( <= ) 0Z n && Bigint.( <= ) n 100_000Z}) :
      {u : unit | Bigint.( * ) q (Bigint.( + ) x 1Z) = Bigint.( + ) (Bigint.( * ) q x) q && Bigint.( <= ) (Bigint.( * ) q (Bigint.( + ) x 1Z)) (Bigint.( * ) q n) && Bigint.( <= ) (Bigint.( * ) q n) 12_100_000Z} = () in
  step q x n

let (spread @ total) (w : Bigint.t) (a : Bigint.t) (c : Bigint.t) : {u : unit | Bigint.( * ) w (Bigint.( + ) a c) = Bigint.( + ) (Bigint.( * ) w a) (Bigint.( * ) w c)} = ()

let rec (week_is @ total) (b : accepted) (w : int) (at : {i : int | 8 + num b 5 <= i && i <= count b - 7}) (t : {t : int | 0 <= t && t <= 7}) :
    {u : unit | let v = week b (at + t) (7 - t) in 0 <= lost b at t && lost b at t <= 7 - t && v = (if lost b at t = 0 then v else -1) && -1 <= v && v <= 2_000_000 * (7 - t) && (v < 0 || lost b at t = 0)
      && (lost b at t <> 0 || (0 <= v && Bigint.( * ) (Bigint.of_int w) (Bigint.of_int v) = share b w at t))} =
  in_file b; count_def b; week_def b (at + t) (7 - t); lost_def b at t; share_def b w at t;
  if t < 7 then begin
    week_is b w at (t + 1); Common.in_range b (-1) 2_000_000 (8 + num b 5) (count b) (at + t);
    spread (Bigint.of_int w) (Bigint.of_int (num b (at + t))) (Bigint.of_int (week b (at + (t + 1)) (7 - (t + 1)))) end else ()
[@@decreases let t : int = t in 7 - t]

let rec (weeks_is @ total) (b : accepted) (w : int) (at : {i : int | 8 + num b 5 <= i}) (y : {y : int | 0 <= y}) (n : {n : int | y <= n && n <= 121 && (y = n || at <= count b - 7 - 28 * (n - 1))}) :
    {u : unit | let v = weeks b (at + 28 * y) (n - y) in 0 <= years_lost b at y n && years_lost b at y n <= 7 * (n - y) && -1 <= v && v <= 14_000_000 * (n - y) && (v < 0) = (0 < years_lost b at y n)
      && (v < 0 || Bigint.( * ) (Bigint.of_int w) (Bigint.of_int v) = years_share b w at y n)} =
  in_file b; count_def b; weeks_def b (at + 28 * y) (n - y); years_lost_def b at y n; years_share_def b w at y n;
  if y < n then begin
    let k = at + 28 * y in week_is b w k 0; weeks_is b w at (y + 1) n;
    spread (Bigint.of_int w) (Bigint.of_int (week b k 7)) (Bigint.of_int (weeks b (at + 28 * (y + 1)) (n - (y + 1)))) end else ()
[@@decreases let y : int = y in let n : int = n in n - y]

(* {1 One cell} *)

let (one_week @ total) (b : accepted) (i : {i : int | 8 + num b 5 <= i && i <= count b - 7}) : {u : unit | weeks b i 1 = week b i 7} = week_is b 0 i 0; weeks_def b i 1; weeks_def b (i + 28) 0; week_def b i 7
let (cell_is @ total) (b : accepted) (i : {i : int | 0 <= i && i < num b 5}) (normal : bool) (k : {k : int | 1 <= k && k <= 4}) (w : int) :
    {u : unit | let p = num b 4 in let c = num b 5 in let q = cell b (job_of b) (8 + i) (home p c i) in let v = pick (if normal then q.normal else q.rain) k in
      q.weight = num b (8 + i) && 1 <= q.weight && q.weight <= 1_000_000 && 0 <= gaps b p c normal k i && gaps b p c normal k i <= 900 && (v < 0) = (0 < gaps b p c normal k i) && -1 <= v && v <= 1_680_000_000
      && (v < 0 || Bigint.( * ) (Bigint.of_int w) (Bigint.of_int v) = rain b p c normal k w i)} =
  in_file b; let p = num b 4 in let c = num b 5 in let j = job_of b in job_of_def b; let a = home p c i in
  home_next p c i; cell_def b j (8 + i) a; let q = cell b j (8 + i) a in pick_def q.normal k; pick_def q.rain k;
  Common.in_range b 1 1_000_000 8 (8 + c) (8 + i);
  gaps_def b p c normal k i; rain_def b p c normal k w i; first_def normal; behind_def p normal;
  let at = a + 7 * (k - 1) in
  if normal then weeks_is b w at 1 (p + 1) else begin weeks_is b w at 0 1; one_week b at end

(* {1 All cells} *)

let rec (tally_is @ total) (b : accepted) (normal : bool) (k : {k : int | 1 <= k && k <= 4}) (i : {i : int | 0 <= i && i <= num b 5}) :
    {u : unit | let p = num b 4 in let c = num b 5 in let t = Exact.tally (cells b (job_of b) (8 + i) (home p c i) (c - i)) normal k in
      t.sum = amount b p c normal k i && t.weights = weights b p c normal k i && t.gap = (0 < holes b p c normal k i) && 0 <= holes b p c normal k i && holes b p c normal k i <= c - i
      && Bigint.( <= ) 0Z t.weights} =
  in_file b; let p = num b 4 in let c = num b 5 in let j = job_of b in job_of_def b;
  let l = cells b j (8 + i) (home p c i) (c - i) in cells_def b j (8 + i) (home p c i) (c - i); Exact.tally_def l normal k;
  amount_def b p c normal k i; weights_def b p c normal k i; holes_def b p c normal k i;
  if i < c then begin home_next p c i; cell_is b i normal k (num b (8 + i)); tally_is b normal k (i + 1) end else ()
[@@decreases let i : int = i in let c : int = num b 5 in if i < c then c - i else 0]

(* {1 Fractions}  Laws about exact numbers. *)

let[@def] both (a : bool) (b : bool) = (a && b) || (not a && not b)
module Fractions = struct
  open Bigint
(* [v] is the fraction a / n, and n is above 0. *)
let[@def] is (v : value) (a : Bigint.t) (n : Bigint.t) = Bigint.( < ) 0Z n && (match v with Missing -> false | Ratio r -> Bigint.( < ) 0Z r.bottom && Bigint.( * ) r.top n = Bigint.( * ) a r.bottom)

let (above @ total) (a : {a : Bigint.t | Bigint.( < ) 0Z a}) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) : {u : unit | Bigint.( < ) 0Z (Bigint.( * ) a b)} = ()
let (cross @ total) (t : Bigint.t) (u : Bigint.t) (a : Bigint.t) (v : {v : Bigint.t | Bigint.( * ) t v = Bigint.( * ) a u}) (m : Bigint.t) : {z : unit | Bigint.( * ) (Bigint.( * ) t v) m = Bigint.( * ) (Bigint.( * ) a u) m} = ()
let (sum_steps @ total) (t : Bigint.t) (u : Bigint.t) (a : Bigint.t) (v : Bigint.t) (s : Bigint.t) (w : Bigint.t) (c : Bigint.t) (n : Bigint.t) :
    {z : unit | (t * w + s * u) * (v * n) = (t * v) * (w * n) + (s * n) * (u * v) && (a * n + c * v) * (u * w) = (a * u) * (w * n) + (c * w) * (u * v)} =
  let shift (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) (d : Bigint.t) : {z : unit | (a * b) * (c * d) = (a * c) * (b * d)} = () in
  let split (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) : {z : unit | (a + b) * c = a * c + b * c} = () in
  let turn (a : Bigint.t) (b : Bigint.t) : {z : unit | a * b = b * a} = () in
  split (t * w) (s * u) (v * n); shift t w v n; turn v n; shift s u n v;
  split (a * n) (c * v) (u * w); shift a n u w; turn n w; turn u w; shift c v w u; turn v u

let (plus_is @ total) (x : value) (a : Bigint.t) (v : {v : Bigint.t | is x a v}) (y : value) (c : Bigint.t) (n : {n : Bigint.t | is y c n}) :
    {u : unit | is (Exact.plus x y) (Bigint.( + ) (Bigint.( * ) a n) (Bigint.( * ) c v)) (Bigint.( * ) v n)} =
  is_def x a v; is_def y c n; let r = Exact.plus x y in Exact.plus_def x y; is_def r (Bigint.( + ) (Bigint.( * ) a n) (Bigint.( * ) c v)) (Bigint.( * ) v n); above v n;
  match x, y with
  | Ratio x, Ratio y ->
    above x.bottom y.bottom; sum_steps x.top x.bottom a v y.top y.bottom c n;
    cross x.top x.bottom a v (Bigint.( * ) y.bottom n); cross y.top y.bottom c n (Bigint.( * ) x.bottom v)
  | _ -> ()

let (over_is @ total) (a1 : Bigint.t) (v1 : Bigint.t) (a2 : Bigint.t) (v2 : Bigint.t) (a3 : Bigint.t) (v3 : Bigint.t) (a4 : Bigint.t) (v4 : Bigint.t) :
    {u : unit | over a1 v1 a2 v2 a3 v3 a4 v4 = a1 * (v2 * (v3 * v4)) + (a2 * (v3 * v4) + (a3 * v4 + a4 * v3) * v2) * v1} = over_def a1 v1 a2 v2 a3 v3 a4 v4

(* 100 (a / v - c / n) / (c / n) is 100 (a n - v c) / (v c). *)
let (less_steps @ total) (t : Bigint.t) (u : Bigint.t) (a : Bigint.t) (v : {v : Bigint.t | Bigint.( * ) t v = Bigint.( * ) a u}) (s : Bigint.t) (w : Bigint.t) (c : Bigint.t) (n : {n : Bigint.t | Bigint.( * ) s n = Bigint.( * ) c w}) :
    {z : unit | (t * w - s * u) * (v * c) = (a * n - v * c) * (s * u)} =
  
  let one : {z : unit | (t * w) * (v * c) = (t * v) * (c * w)} = () in let two : {z : unit | (t * v) * (c * w) = (a * u) * (s * n)} = () in let three : {z : unit | (a * u) * (s * n) = (a * n) * (s * u)} = () in
  one; two; three; let four : {z : unit | (t * w - s * u) * (v * c) = (t * w) * (v * c) - (s * u) * (v * c)} = () in four;
  let five : {z : unit | (a * n - v * c) * (s * u) = (a * n) * (s * u) - (v * c) * (s * u)} = () in five

let (sign @ total) (t : Bigint.t) (u : {u : Bigint.t | Bigint.( < ) 0Z u}) (a : Bigint.t) (v : {v : Bigint.t | Bigint.( < ) 0Z v && Bigint.( * ) t v = Bigint.( * ) a u}) : {z : unit | both (Bigint.( < ) 0Z t) (Bigint.( < ) 0Z a)} =
  both_def (0Z < t) (0Z < a);
  if Bigint.( < ) 0Z t then (above t v; if Bigint.( < ) 0Z a then () else ()) else if Bigint.( < ) 0Z a then above a u else ()

let (hundred @ total) (d : Bigint.t) (m : Bigint.t) (e : Bigint.t) (k : {k : Bigint.t | Bigint.( * ) d m = Bigint.( * ) e k}) : {z : unit | (100Z * d) * m = (100Z * e) * k} = ()
let (deviation_is @ total) (x : value) (a : Bigint.t) (v : {v : Bigint.t | is x a v}) (y : value) (c : Bigint.t) (n : {n : Bigint.t | is y c n}) :
    {u : unit | let r = Exact.deviation x y in if 0Z < c then is r (100Z * (a * n - v * c)) (v * c) else r === Missing} =
  is_def x a v; is_def y c n; let r = Exact.deviation x y in Exact.deviation_def x y;
  is_def r (Bigint.( * ) 100Z (Bigint.( - ) (Bigint.( * ) a n) (Bigint.( * ) v c))) (Bigint.( * ) v c);
  match x, y with
  | Ratio x, Ratio y ->
    sign y.top y.bottom c n; both_def (0Z < y.top) (0Z < c);
    if Bigint.( < ) 0Z c then begin
      above v c; above y.top x.bottom; less_steps x.top x.bottom a v y.top y.bottom c n;
      hundred (x.top * y.bottom - y.top * x.bottom) (v * c) (a * n - v * c) (y.top * x.bottom) end else ()
  | _ -> ()

let (four_sum @ total) (a : int) (b : int) (c : int) (d : int) : {u : unit | 1Z * of_int a = of_int a && 1Z * of_int b = of_int b && 1Z * of_int c = of_int c && 1Z * of_int d = of_int d} = ()
let (gain_step @ total) (up : Bigint.t) (g : {g : Bigint.t | up = Bigint.( * ) 100Z g}) (n : Bigint.t) (w : Bigint.t) (d : Bigint.t) (m : Bigint.t) :
    {u : unit | up * n + w * (100Z * d) * m = 100Z * (g * n + (w * d) * m)} =
  let one : {u : unit | up * n = 100Z * (g * n)} = () in let two : {u : unit | w * (100Z * d) * m = 100Z * ((w * d) * m)} = () in one; two

(* t / u = 100 g / s, so any limit in one of them is a limit in the other. *)
let (limit_is @ total) (t : Bigint.t) (u : {u : Bigint.t | Bigint.( < ) 0Z u}) (e : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s && Bigint.( * ) t s = Bigint.( * ) e u}) (m : Bigint.t) (n : {n : Bigint.t | Bigint.( < ) 0Z n}) :
    {z : unit | both (m * u <= n * t) (m * s <= n * e) && both (m * u < n * t) (m * s < n * e)} =
  both_def (m * u <= n * t) (m * s <= n * e); both_def (m * u < n * t) (m * s < n * e);
  let d = n * t - m * u in let f = n * e - m * s in
  let one : {z : unit | d * s = n * (t * s) - (m * u) * s} = () in let two : {z : unit | f * u = n * (e * u) - (m * s) * u} = () in one; two;
  let three : {z : unit | d * s = f * u} = () in three;
  let pos (x : t) (s : {s : t | 0Z < s}) : {z : unit | both (0Z < x) (0Z < x * s) && both (x = 0Z) (x * s = 0Z)} = both_def (0Z < x) (0Z < x * s); both_def (x = 0Z) (x * s = 0Z); if 0Z < x then above x s else if x = 0Z then () else above (0Z - x) s in
  pos d s; pos f u; both_def (0Z < d) (0Z < d * s); both_def (d = 0Z) (d * s = 0Z); both_def (0Z < f) (0Z < f * u); both_def (f = 0Z) (f * u = 0Z)

let (half_up @ total) (t : Bigint.t) (u : {u : Bigint.t | Bigint.( < ) 0Z u}) :
    {z : unit | let h = (200Z * t + u) / (2Z * u) in (2Z * h - 1Z) * u <= 200Z * t && 200Z * t < (2Z * h + 1Z) * u} =
  let n = ghost_ (200Z * t + u) in let d = ghost_ (2Z * u) in let h = ghost_ (n / d) in
  let one : {z : unit | h * d <= n && n < h * d + d} = () in one;
  let two : {z : unit | h * d = 2Z * h * u && (2Z * h - 1Z) * u = 2Z * h * u - u && (2Z * h + 1Z) * u = 2Z * h * u + u} = () in two
end
open Fractions

(* {1 The mean by weight of all cells} *)

let (mean_is @ total) (b : accepted) (strict : bool) (normal : bool) (k : {k : int | 1 <= k && k <= 4}) :
    {u : unit | let p = num b 4 in let c = num b 5 in let v = Exact.mean strict (if normal then p else 1) (Exact.tally (cells b (job_of b) 8 (8 + c) c) normal k) in
      if week_known b p c strict normal k then is v (amount b p c normal k 0) (weighed b p c normal k) else v === Missing} =
  in_file b; let p = num b 4 in let c = num b 5 in job_of_def b; home_def p c 0; Place.exact (p + 1) 0; tally_is b normal k 0;
  let years = if normal then p else 1 in let t = Exact.tally (cells b (job_of b) 8 (8 + c) c) normal k in
  let v = Exact.mean strict years t in Exact.mean_def strict years t; week_known_def b p c strict normal k; weighed_def b p c normal k; is_def v (amount b p c normal k 0) (weighed b p c normal k);
  if Bigint.( < ) 0Z (weights b p c normal k 0) then above (Bigint.of_int years) (weights b p c normal k 0) else ()

let (missing_plus @ total) (x : value) (y : value) : {u : unit | (not (x === Missing) && not (y === Missing)) || Exact.plus x y === Missing} = Exact.plus_def x y
let (weeks_are @ total) (b : accepted) (strict : bool) (normal : bool) :
    {u : unit | let p = num b 4 in let c = num b 5 in let v = Exact.four_weeks strict (if normal then p else 1) normal (cells b (job_of b) 8 (8 + c) c) in
      if weeks_known b p c strict normal then is v (top b p c normal) (under b p c normal) else v === Missing} =
  let p = num b 4 in let c = num b 5 in let l = cells b (job_of b) 8 (8 + c) c in let years = if normal then p else 1 in
  Exact.four_weeks_def strict years normal l; weeks_known_def b p c strict normal; top_def b p c normal; under_def b p c normal;
  mean_is b strict normal 1; mean_is b strict normal 2; mean_is b strict normal 3; mean_is b strict normal 4;
  let m1 = Exact.mean strict years (Exact.tally l normal 1) in let m2 = Exact.mean strict years (Exact.tally l normal 2) in let m3 = Exact.mean strict years (Exact.tally l normal 3) in let m4 = Exact.mean strict years (Exact.tally l normal 4) in
  let r3 = Exact.plus m3 m4 in let r2 = Exact.plus m2 r3 in
  if weeks_known b p c strict normal then begin
    let a1 = amount b p c normal 1 0 in let a2 = amount b p c normal 2 0 in let a3 = amount b p c normal 3 0 in let a4 = amount b p c normal 4 0 in
    let v1 = weighed b p c normal 1 in let v2 = weighed b p c normal 2 in let v3 = weighed b p c normal 3 in let v4 = weighed b p c normal 4 in
    let open Bigint in
    let a34 = a3 * v4 + a4 * v3 in let v34 = v3 * v4 in let a234 = a2 * v34 + a34 * v2 in let v234 = v2 * v34 in
    plus_is m3 a3 v3 m4 a4 v4; plus_is m2 a2 v2 r3 a34 v34; plus_is m1 a1 v1 r2 a234 v234; over_is a1 v1 a2 v2 a3 v3 a4 v4
  end else begin missing_plus m3 m4; missing_plus m2 r3; missing_plus m1 r2 end

let (under_above @ total) (b : bytes) (p : int) (c : int) (n : bool) (v : {v : value | is v (top b p c n) (under b p c n)}) : {u : unit | Bigint.( < ) 0Z (under b p c n)} = is_def v (top b p c n) (under b p c n)

(* {1 The mean of the deviations} *)

let (whole_is @ total) (b : accepted) (i : {i : int | 0 <= i && i < num b 5}) (normal : bool) :
    {u : unit | let p = num b 4 in let c = num b 5 in let q = cell b (job_of b) (8 + i) (home p c i) in
      let v = Exact.whole (if normal then p else 1) (if normal then q.normal else q.rain) in
      if all_gaps b p c normal i = 0 then v === Ratio { top = all_rain b p c normal i; bottom = Bigint.of_int (if normal then p else 1) } else v === Missing} =
  let p = num b 4 in let c = num b 5 in let q = cell b (job_of b) (8 + i) (home p c i) in let f = if normal then q.normal else q.rain in
  Exact.whole_def (if normal then p else 1) f; all_gaps_def b p c normal i; all_rain_def b p c normal i;
  pick_def f 1; pick_def f 2; pick_def f 3; pick_def f 4; four_sum f.w1 f.w2 f.w3 f.w4;
  cell_is b i normal 1 1; cell_is b i normal 2 1; cell_is b i normal 3 1; cell_is b i normal 4 1

let (one_cell @ total) (b : accepted) (i : {i : int | 0 <= i && i < num b 5}) :
    {u : unit | let p = num b 4 in let c = num b 5 in let v = Exact.of_cell p (cell b (job_of b) (8 + i) (home p c i)) in let n = all_rain b p c true i in
      if counts b p c i then Bigint.( < ) 0Z n && (match v with Missing -> false | Ratio q -> q.bottom = n && q.top = Bigint.( * ) 100Z (Bigint.( - ) (Bigint.( * ) (Bigint.of_int p) (all_rain b p c false i)) n)) else v === Missing} =
  let p = num b 4 in let c = num b 5 in let q = cell b (job_of b) (8 + i) (home p c i) in
  Exact.of_cell_def p q; whole_is b i false; whole_is b i true; counts_def b p c i; let x = Exact.whole 1 q.rain in let y = Exact.whole p q.normal in Exact.deviation_def x y;
  cell_is b i false 1 1; cell_is b i false 2 1; cell_is b i false 3 1; cell_is b i false 4 1; cell_is b i true 1 1; cell_is b i true 2 1; cell_is b i true 3 1; cell_is b i true 4 1; all_gaps_def b p c false i; all_gaps_def b p c true i

let rec (mix_is @ total) (b : accepted) (i : {i : int | 0 <= i && i <= num b 5}) :
    {u : unit | let p = num b 4 in let c = num b 5 in let m = Exact.mix p (cells b (job_of b) (8 + i) (home p c i) (c - i)) in
      m.up = Bigint.( * ) 100Z (gains b p c i) && m.low = product b p c i && Bigint.( < ) 0Z m.low && m.weighed = counted b p c i && m.hole = (0 < left_out b p c i) && 0 <= left_out b p c i && left_out b p c i <= c - i} =
  in_file b; let p = num b 4 in let c = num b 5 in let j = job_of b in job_of_def b; let l = cells b j (8 + i) (home p c i) (c - i) in
  cells_def b j (8 + i) (home p c i) (c - i); Exact.mix_def p l; gains_def b p c i; product_def b p c i; counted_def b p c i; left_out_def b p c i;
  if i < c then begin
    home_next p c i; mix_is b (i + 1); one_cell b i; cell_def b j (8 + i) (home p c i);
    if counts b p c i then begin
      above (product b p c (i + 1)) (all_rain b p c true i); let m = Exact.mix p (cells b j (8 + (i + 1)) (home p c (i + 1)) (c - (i + 1))) in
      gain_step m.up (gains b p c (i + 1)) (all_rain b p c true i) (Bigint.of_int (num b (8 + i))) (Bigint.( - ) (Bigint.( * ) (Bigint.of_int p) (all_rain b p c false i)) (all_rain b p c true i)) (product b p c (i + 1)) end else () end else ()
[@@decreases let i : int = i in let c : int = num b 5 in if i < c then c - i else 0]

(* {1 The deviation} *)

let[@def] is_100 (v : value) (g : Bigint.t) (s : Bigint.t) = is v (Bigint.( * ) 100Z g) s
let (value_is @ total) (b : accepted) : {v : value | v === exact (job_of b) (cells b (job_of b) 8 (8 + num b 5) (num b 5)) && (if known b then is_100 v (gain b) (base b) else v === Missing)} =
  in_file b; let p = num b 4 in let c = num b 5 in let j = job_of b in job_of_def b; let l = cells b j 8 (8 + c) c in let v = exact j l in exact_def j l;
  let strict = num b 2 = 1 in known_def b; gain_def b; base_def b; is_100_def v (gain b) (base b);
  if num b 1 = 1 then begin
    home_def p c 0; Place.exact (p + 1) 0; mix_is b 0; Exact.of_ratios_def strict p l; is_def v (Bigint.( * ) 100Z (gain b)) (base b);
    if Bigint.( < ) 0Z (counted b p c 0) then above (product b p c 0) (counted b p c 0) else () end
  else begin
    Exact.of_totals_def strict p l; weeks_are b strict false; weeks_are b strict true;
    let x = Exact.four_weeks strict 1 false l in let y = Exact.four_weeks strict p true l in Exact.deviation_def x y;
    if weeks_known b p c strict false && weeks_known b p c strict true then deviation_is x (top b p c false) (under b p c false) y (top b p c true) (under b p c true) else () end;
  v

(* {1 The line} *)

(* The one line of an accepted file. *)
let (line_told @ total) (b : accepted) : {u : unit | match answer b with
    | [Numbers [h; k; t; u]] -> line b h k t u
    | _ -> false} =
  let v = value_is b in job_of_def b; answer_def b; let older = num b 3 = 1 in
  Exact.numbers_def older v; Exact.hundredths_def v; Exact.class_of_def older v; in_file b; flag_def (num b 3);
  let g = gain b in let s = base b in is_100_def v g s; is_def v (Bigint.( * ) 100Z g) s; let h = Exact.hundredths v in let k = Exact.class_of older v in
  match v with
  | Missing -> line_def b h k 0Z 0Z
  | Ratio r ->
    line_def b h k r.top r.bottom; let e = Bigint.( * ) 100Z g in
    half_up r.top r.bottom;
    let say (t : Bigint.t) (u : {u : Bigint.t | Bigint.( < ) 0Z u}) (e : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s && Bigint.( * ) t s = Bigint.( * ) e u}) (m : Bigint.t) (n : {n : Bigint.t | Bigint.( < ) 0Z n}) :
        {z : unit | Bigint.( <= ) (Bigint.( * ) m u) (Bigint.( * ) n t) = Bigint.( <= ) (Bigint.( * ) m s) (Bigint.( * ) n e) && Bigint.( < ) (Bigint.( * ) m u) (Bigint.( * ) n t) = Bigint.( < ) (Bigint.( * ) m s) (Bigint.( * ) n e)} =
      limit_is t u e s m n; both_def (Bigint.( <= ) (Bigint.( * ) m u) (Bigint.( * ) n t)) (Bigint.( <= ) (Bigint.( * ) m s) (Bigint.( * ) n e)); both_def (Bigint.( < ) (Bigint.( * ) m u) (Bigint.( * ) n t)) (Bigint.( < ) (Bigint.( * ) m s) (Bigint.( * ) n e)) in
    say r.top r.bottom e s (Bigint.( - ) (Bigint.( * ) 2Z h) 1Z) 200Z; say r.top r.bottom e s (Bigint.( + ) (Bigint.( * ) 2Z h) 1Z) 200Z;
    say r.top r.bottom e s (-19Z) 1Z; say r.top r.bottom e s (-59Z) 1Z; say r.top r.bottom e s (-60Z) 1Z
