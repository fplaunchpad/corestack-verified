(* The ET of a period in other words: day by day for a cell, and when it is missing. *)
open Values
open Exact
open Rule

type f = (int -> int)
type size = {n : int | 0 <= n}

(* {1 Which grid a day has} *)

let[@def] daily_hit : input @ immutable total -> (span @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun i s k d -> s.use && item i.daily.at k = d
let[@def] monthly_hit : input @ immutable total -> (span @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun i s k d ->
  in_month i (item i.monthly.at k) d && not (daily_day i s d)

type spans = {s : span | 0 <= s.from && s.from <= s.until && s.until <= 14_640}
type day = {d : int | 0 <= d && d <= 14_640}

let rec (daily_count @ total) (i : input) (s : {s : span | 0 <= s.from}) (k : int) (n : {n : day | s.from <= n}) :
    {u : unit | Spread.count ((daily_hit i) s) s.from k n = (if s.use && s.from <= item i.daily.at k && item i.daily.at k < n then 1 else 0)} =
  Spread.count_def ((daily_hit i) s) s.from k n; daily_hit_def i s k (n - 1); if s.from = n then () else daily_count i s k (n - 1)
[@@decreases let n : int = n in let f : int = s.from in n - f]

let rec (monthly_count @ total) (i : input) (s : {s : span | 0 <= s.from}) (k : int) (n : {n : day | s.from <= n}) :
    {u : unit | Spread.count ((monthly_hit i) s) s.from k n = monthly_days i s (item i.monthly.at k) n} =
  Spread.count_def ((monthly_hit i) s) s.from k n; monthly_days_def i s (item i.monthly.at k) n; monthly_hit_def i s k (n - 1); if s.from = n then () else monthly_count i s k (n - 1)
[@@decreases let n : int = n in let f : int = s.from in n - f]

(* A day has one month, and so one grid of each kind. *)
let (one_month @ total) (i : {i : input | 0 <= years i && years i <= 40}) (m : int) (l : int) (d : int) : {u : unit | not (in_month i m d && in_month i l d) || m = l} =
  in_month_def i m d; in_month_def i l d;
  if in_month i m d && in_month i l d then begin
    if m < l then begin Calendar.month_range i.year (m + 1); Calendar.month_rises i.year (m + 1) l end
    else if l < m then begin Calendar.month_range i.year (l + 1); Calendar.month_rises i.year (l + 1) m end else () end else ()

let (one_daily @ total) (i : {i : input | Once.once i.daily.at (Iarray.length i.daily.at)}) (s : span) (d : int) (k : {k : int | 0 <= k && k < Iarray.length i.daily.at}) (l : {l : int | 0 <= l && l < k}) :
    {u : unit | not (((daily_hit i) s) k d && ((daily_hit i) s) l d)} =
  daily_hit_def i s k d; daily_hit_def i s l d; Once.differ i.daily.at l k (Iarray.length i.daily.at)

let (one_monthly @ total) (i : {i : input | 0 <= years i && years i <= 40 && Once.once i.monthly.at (Iarray.length i.monthly.at)}) (s : span) (d : int) (k : {k : int | 0 <= k && k < Iarray.length i.monthly.at}) (l : {l : int | 0 <= l && l < k}) :
    {u : unit | not (((monthly_hit i) s) k d && ((monthly_hit i) s) l d)} =
  monthly_hit_def i s k d; monthly_hit_def i s l d; Once.differ i.monthly.at l k (Iarray.length i.monthly.at); one_month i (item i.monthly.at k) (item i.monthly.at l) d

(* {1 The sum of a cell, day by day} *)

let rec (as_grids @ total) (weight : f @ total stateless) (value : f @ total stateless) (hit : Spread.hits @ total stateless) (from : Spread.day) (n : {n : Spread.day | from <= n}) (g : int)
    (fact : ((k : {k : int | 0 <= k && k < g}) -> {u : unit | weight k = Spread.count hit from k n}) @ total) : {u : unit | amount weight value g = Spread.by_grid hit value from n g} =
  amount_def weight value g; Spread.by_grid_def hit value from n g;
  if 0 < g then begin
    fact (g - 1); Spread.count_range hit from (g - 1) n; 
    let _ : {u : unit | Bigint.mul (Bigint.of_int (value (g - 1))) 0Z = 0Z} = () in
    as_grids weight value hit from n (g - 1) (fun k -> fact k) end else ()
[@@decreases let g : int = g in if 0 < g then g else 0]

let rec (some_found @ total) (weight : f @ total stateless) (value : f @ total stateless) (n : int) (k : {k : int | 0 <= k && k < n && 0 < weight k && present (value k)}) : {u : unit | 0 < found weight value n} =
  found_def weight value n; Evaporation.ranges weight value (n - 1); if k = n - 1 then () else some_found weight value (n - 1) k
[@@decreases let n : int = n in let k : int = k in n - k]

let rec (which_found @ total) (weight : f @ total stateless) (value : f @ total stateless) (n : {n : int | found weight value n <> 0}) : {k : int | 0 <= k && k < n && 0 < weight k && present (value k)} =
  found_def weight value n; if 0 < weight (n - 1) && present (value (n - 1)) then n - 1 else which_found weight value (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (which_gap @ total) (weight : f @ total stateless) (value : f @ total stateless) (n : {n : int | found weight value n < used weight n}) : {k : int | 0 <= k && k < n && 0 < weight k && not (present (value k))} =
  found_def weight value n; used_def weight n; Evaporation.ranges weight value (n - 1); if 0 < weight (n - 1) && not (present (value (n - 1))) then n - 1 else which_gap weight value (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (no_gap @ total) (weight : f @ total stateless) (value : f @ total stateless) (n : {n : int | found weight value n = used weight n}) (k : {k : int | 0 <= k && k < n}) : {u : unit | weight k <= 0 || present (value k)} =
  found_def weight value n; used_def weight n; Evaporation.ranges weight value (n - 1); if k = n - 1 then () else no_gap weight value (n - 1) k
[@@decreases let n : int = n in let k : int = k in n - k]

(* A grid [at] that shows why the sum is there or missing, for any other grid [j] that has days in the period:
   a sum has a grid with a value, and with [gap] no grid without one. A missing sum has no grid with a
   value, or with [gap] a grid without one. *)
let[@def] shown (gap : int) (weight : f @ total stateless) (value : f @ total stateless) (n : int) (v : int) (at : int) (j : int) =
  let has = 0 <= at && at < n && 0 < weight at in
  let other = 0 <= j && j < n && 0 < weight j in
  if present v then has && present (value at) && (gap <> 1 || not other || present (value j))
  else (gap = 1 && has && not (present (value at))) || not other || not (present (value j))

let (why @ total) (gap : int) (weight : f @ total stateless) (value : f @ total stateless) (n : size) (j : int)
    (exact : {u : unit | Bigint.( <= ) 0Z (amount weight value n) && Bigint.( <= ) (amount weight value n) 4_000_000_000_000Z}) :
    {at : int | shown gap weight value n (cell_sum gap weight value n) at j} =
  let v = cell_sum gap weight value n in
  exact; cell_sum_def gap weight value n; Evaporation.ranges weight value n; whole_says (amount weight value n);
  let other = 0 <= j && j < n && 0 < weight j in
  if found weight value n = 0 then begin
    (if other && present (value j) then some_found weight value n j else ()); shown_def gap weight value n v 0 j; 0 end
  else if gap = 1 && found weight value n < used weight n then begin let at = which_gap weight value n in shown_def gap weight value n v at j; at end
  else begin let at = which_found weight value n in (if gap = 1 && other then no_gap weight value n j else ()); shown_def gap weight value n v at j; at end

(* {1 Values of an accepted input} *)

type accepted = {i : input | Accept.accepted i}

(* The weight of a grid is the number of the days that it stands for, whether it has values or not. With
   [gap] a day counts by its weight alone, so [daily_cell] and [monthly_cell] do not say this. *)
let (weights_told @ total) (i : input) (s : spans) (k : int) :
    {u : unit | ((daily_weight i) s) k = Spread.count ((daily_hit i) s) s.from k s.until && ((monthly_weight i) s) k = Spread.count ((monthly_hit i) s) s.from k s.until} =
  daily_weight_def i s k; daily_count i s k s.until; monthly_weight_def i s k; monthly_count i s k s.until

let (grid_fits @ total) (sheds : int) (g : {g : grids | Accept.grids_ok sheds g}) (k : int) (c : int) : {u : unit | let v = grid_value g k c in not (present v) || (-200_000_000 <= v && v <= 200_000_000)} =
  Accept.grids_ok_def sheds g; grid_value_def g k c; Vox_iarray.at_outside g.values k;
  if 0 <= k && k < Iarray.length g.values then begin
    Program.table_at { Accept.width = g.size; low = -200_000_000; high = 200_000_000 } g.values k c; Vox_iarray.at_get g.values k; item_def (Iarray.Refined.get g.values k) c end else ()

(* The value of cell [c] in the grid [k], as it stands in the input. *)
let[@def] stands (a : rows) (k : int) (c : int) = match Vox_iarray.at a k with Some r -> item r c | None -> -1_000_000_000_000

(* What each kind of grid counts for: below 0 the daily value is missing, and the monthly one 0 or missing. *)
let (values_say @ total) (i : accepted) (k : int) (c : int) :
    {u : unit | (let v = stands i.daily.values k c in let x = ((daily_value i) c) k in if 0 <= v then x = v && x <= 200_000_000 else x = -1_000_000_000_000)
      && (let v = stands i.monthly.values k c in let x = ((monthly_value i) c) k in
        if 0 <= v then x = v && x <= 200_000_000 else if v = -1_000_000_000_000 then x = v else if i.low = 1 then x = 0 else x = -1_000_000_000_000)} =
  Accept.accepted_def i; grid_fits i.sheds i.daily k c; grid_fits i.sheds i.monthly k c; daily_value_def i c k; monthly_value_def i c k; stands_def i.daily.values k c; stands_def i.monthly.values k c; grid_value_def i.daily k c; grid_value_def i.monthly k c

(* The sum of a cell is that of the days: with the grid of each daily day, or of the month of each monthly day. *)
let (daily_cell @ total) (i : accepted) (s : spans) (c : int) :
    {u : unit | let g = Iarray.length i.daily.at in let v = ((daily_sum i) s) c in let days = Spread.by_day ((daily_hit i) s) ((daily_value i) c) g s.from s.until in
      Bigint.( <= ) 0Z days && Bigint.( <= ) days (Bigint.of_int (200_000_000 * (s.until - s.from))) && days = amount ((daily_weight i) s) ((daily_value i) c) g
      && (not (present v) || Bigint.of_int v = days)} =
  Program.basics i; let g = Iarray.length i.daily.at in
  Accept.grids_ok_def i.sheds i.daily; daily_sum_def i s c; cell_sum_def i.gap ((daily_weight i) s) ((daily_value i) c) g;
  as_grids ((daily_weight i) s) ((daily_value i) c) ((daily_hit i) s) s.from s.until g (fun k -> daily_weight_def i s k; daily_count i s k s.until);
  Spread.days_and_grids ((daily_hit i) s) ((daily_value i) c) g s.from s.until (fun d k l -> one_daily i s d k l);
  Spread.days_within ((daily_hit i) s) ((daily_value i) c) 200_000_000 g s.from s.until (fun k -> values_say i k c);
  whole_says (amount ((daily_weight i) s) ((daily_value i) c) g)

let (monthly_cell @ total) (i : accepted) (s : spans) (c : int) :
    {u : unit | let g = Iarray.length i.monthly.at in let v = ((monthly_sum i) s) c in let days = Spread.by_day ((monthly_hit i) s) ((monthly_value i) c) g s.from s.until in
      Bigint.( <= ) 0Z days && Bigint.( <= ) days (Bigint.of_int (200_000_000 * (s.until - s.from))) && days = amount ((monthly_weight i) s) ((monthly_value i) c) g
      && (not (present v) || Bigint.of_int v = days)} =
  Program.basics i; let g = Iarray.length i.monthly.at in
  Accept.grids_ok_def i.sheds i.monthly; monthly_sum_def i s c; cell_sum_def i.gap ((monthly_weight i) s) ((monthly_value i) c) g;
  as_grids ((monthly_weight i) s) ((monthly_value i) c) ((monthly_hit i) s) s.from s.until g (fun k -> monthly_weight_def i s k; monthly_count i s k s.until);
  Spread.days_and_grids ((monthly_hit i) s) ((monthly_value i) c) g s.from s.until (fun d k l -> one_monthly i s d k l);
  Spread.days_within ((monthly_hit i) s) ((monthly_value i) c) 200_000_000 g s.from s.until (fun k -> values_say i k c);
  whole_says (amount ((monthly_weight i) s) ((monthly_value i) c) g)

(* Why the sum of a cell is there or missing, by a grid. *)
let (daily_why @ total) (i : accepted) (s : spans) (c : int) (j : int) :
    {at : int | shown i.gap ((daily_weight i) s) ((daily_value i) c) (Iarray.length i.daily.at) (((daily_sum i) s) c) at j} =
  daily_cell i s c; daily_sum_def i s c; why i.gap ((daily_weight i) s) ((daily_value i) c) (Iarray.length i.daily.at) j ()
let (monthly_why @ total) (i : accepted) (s : spans) (c : int) (j : int) :
    {at : int | shown i.gap ((monthly_weight i) s) ((monthly_value i) c) (Iarray.length i.monthly.at) (((monthly_sum i) s) c) at j} =
  monthly_cell i s c; monthly_sum_def i s c; why i.gap ((monthly_weight i) s) ((monthly_value i) c) (Iarray.length i.monthly.at) j ()

(* {1 The zone} *)

(* Three lists of a watershed. *)
type lists = { inside : column; meets : column; parts : column }
let (lists_of @ total) (i : accepted) (g : {g : grids | Accept.grids_ok i.sheds g}) (w : {w : int | 0 <= w && w < i.sheds}) :
    {l : lists | Vox_iarray.at g.centre w === Some l.inside && Vox_iarray.at g.touched w === Some l.meets && Vox_iarray.at g.share w === Some l.parts && Accept.lists_ok g.size l.inside l.meets l.parts} =
  Evaporation.zone_at i.sheds g w; Accept.grids_ok_def i.sheds g; Vox_iarray.at_get g.centre w; Vox_iarray.at_get g.touched w; Vox_iarray.at_get g.share w;
  { inside = Iarray.Refined.get g.centre w; meets = Iarray.Refined.get g.touched w; parts = Iarray.Refined.get g.share w }

let[@def] zone_of (i : input) (l : lists) : Zone_mean.zone = { Zone_mean.centre = l.inside; touched = l.meets; share = l.parts; by_share = (i.weight = 1) }

(* A part [v] over the cells of one list: 86,400 / 10^9 times the mean, rounded, in products without a quotient. *)
module Part = struct
  open Bigint
  let[@def] is_part (v : int) (amount : t) (weight : t) (days : int) =
    let two = of_int 2 * of_int v * (1_000_000_000Z * weight) in let a = 172_800Z * amount + 1_000_000_000Z * weight in
    0Z < weight && 0Z <= amount && two <= a && a < two + 2_000_000_000Z * weight && 0Z <= of_int v && of_int v <= 17_280Z * of_int days

  let (step @ total) (amount : t) (weight : {w : t | 0Z < w}) (days : {d : int | Stdlib.( <= ) 0 d && Stdlib.( <= ) d 14_640})
      (top : {u : unit | 0Z <= amount && amount <= 200_000_000Z * of_int days * weight}) (v : {v : int | of_int v = Exact.R.r (86_400Z * amount) (1_000_000_000Z * weight)}) :
      {u : unit | is_part v amount weight days} =
    top; is_part_def v amount weight days; Exact.R.says (86_400Z * amount) (1_000_000_000Z * weight);
    let _ : {u : unit | 86_400Z * amount <= 17_280Z * of_int days * (1_000_000_000Z * weight)} = () in
    Exact.R.within 0Z (17_280Z * of_int days) (86_400Z * amount) (1_000_000_000Z * weight)
end

(* The mean over a zone: over the cells of the first list with a sum if there is one, else over those of
   the second, and missing only if neither has any. [j] is any place in either list. *)
let[@def] zone_says (z : Zone_mean.zone) (value : f @ total stateless) (days : int) (v : int) (j : int) =
  let nc = Iarray.length z.centre in let nt = Iarray.length z.touched in
  let first = 0 <= j && j < nc && present (value (item z.centre j)) in let second = 0 <= j && j < nt && present (value (item z.touched j)) in
  if not (present v) then not first && not second
  else
    let shares = if z.by_share then Some z.share else None in
    Part.is_part v (Front.water_of value z.centre None 0) (Front.shares_of value z.centre None 0) days
    || (not first && Part.is_part v (Front.water_of value z.touched shares 0) (Front.shares_of value z.touched shares 0) days)

let (zone_law @ total) (size : int) (z : {z : Zone_mean.zone | Accept.lists_ok size z.centre z.touched z.share}) (value : f @ total stateless) (days : {d : int | 0 <= d && d <= 14_640})
    (fits : ((c : int) -> {u : unit | not (present (value c)) || (0 <= value c && value c <= 200_000_000 * days)}) @ total) (j : int) :
    {u : unit | zone_says z value days (Zone_mean.mean z value 86_400Z 1_000_000_000Z) j} =
  let nc = Iarray.length z.centre in let nt = Iarray.length z.touched in let top = 200_000_000 * days in
  let v = Zone_mean.mean z value 86_400Z 1_000_000_000Z in
  Accept.lists_ok_def size z.centre z.touched z.share;
  zone_says_def z value days v j; Zone_mean.mean_def z value 86_400Z 1_000_000_000Z;
  Zone_mean.sizes z true value top z.centre nc (fun k -> fits (item z.centre k); Zone_mean.factor_def z true k);
  Zone_mean.sizes z false value top z.touched nt (fun k -> fits (item z.touched k); Zone_mean.factor_def z false k; Evaporation.within_at 1 1_000_000 z.share k);
  (if 0 <= j && j < nc && present (value (item z.centre j)) then Zone_mean.some_at value z.centre nc j else ());
  (if 0 <= j && j < nt && present (value (item z.touched j)) then Zone_mean.some_at value z.touched nt j else ());
  let (part @ total) (centre : bool) (cells : {c : column | (if centre then c === z.centre else c === z.touched) && Zone_mean.some value c (Iarray.length c)}) :
      {u : unit | let n = Iarray.length cells in let v = Zone_mean.mean_of z centre value cells 86_400Z 1_000_000_000Z in
        Part.is_part v (Zone_mean.amount z centre value cells n) (Zone_mean.weight z centre value cells n) days && 0 <= v} =
    let n = Iarray.length cells in
    let a = Zone_mean.amount z centre value cells n in let w = Zone_mean.weight z centre value cells n in
    Zone_mean.mean_of_def z centre value cells 86_400Z 1_000_000_000Z;
    let _ : {u : unit | Bigint.( <= ) (Bigint.mul 86_400Z a) (Bigint.mul (Bigint.mul 17_280Z (Bigint.of_int days)) (Bigint.mul 1_000_000_000Z w))} = () in
    R.within 0Z (Bigint.mul 17_280Z (Bigint.of_int days)) (Bigint.mul 86_400Z a) (Bigint.mul 1_000_000_000Z w);
    whole_says (R.r (Bigint.mul 86_400Z a) (Bigint.mul 1_000_000_000Z w));
    Part.step a w days () (Zone_mean.mean_of z centre value cells 86_400Z 1_000_000_000Z); Part.is_part_def (Zone_mean.mean_of z centre value cells 86_400Z 1_000_000_000Z) a w days in
  Front.zone_from_front z true value z.centre None; Front.zone_from_front z false value z.touched (if z.by_share then Some z.share else None);
  if Zone_mean.some value z.centre nc then part true z.centre else if Zone_mean.some value z.touched nt then part false z.touched else ()
