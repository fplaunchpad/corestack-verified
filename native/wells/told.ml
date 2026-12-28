(* Every figure said a second time, for any place of it, in products and comparisons without a quotient.

   The laws take the answer that the program returns, [f], and nothing else of the program. Where a figure
   can be missing, the law says when, in both directions: with a number it holds for each value that goes
   in, here the one at the free place [j]; and for a missing one it gives a place that is the reason. *)
open Values
open Exact
open Borrow_iarray
open Rule
open Answer

type f = (int -> int)

(* {1 Words for the laws} *)

(* The number in row [a] at place [b]. *)
let[@def] look (r : rows) (a : int) (b : int) = match Vox_iarray.at r a with Some x -> item x b | None -> -1_000_000_000_000

module Say = struct
  open Bigint

  (* [v] is [s] / [c], rounded with a half up. *)
  let[@def] rounded (v : int) (s : t) (c : t) = of_int 2 * of_int v * c <= of_int 2 * s + c && of_int 2 * s + c < (of_int 2 * of_int v + of_int 2) * c

  (* The depth of [change] over a yield of [y] billionths, if it is not beyond 10^10. *)
  let[@def] beyond (change : int) (y : int) =
    let a = 2_000_000_000Z * of_int change + of_int y in a < (-20_000_000_000Z) * of_int y || 20_000_000_002Z * of_int y <= a

  let[@def] left (p : int) (q : int) (e : int) (change : int) = of_int p = of_int q + of_int e + of_int change
end

(* {2 A mean over lines} *)

let[@def] mean_says (key : f @ total stateless) (value : f @ total stateless) (k : int) (n : int) (v : int) (j : int) =
  if present v then 0 < Front.lines key value k 0 n && Say.rounded v (Front.summed key value k 0 n) (Bigint.of_int (Front.lines key value k 0 n))
  else not (0 <= j && j < n && key j = k && present (value j))

let (mean_law @ total) (key : f @ total stateless) (value : f @ total stateless) (k : int) (n : {n : int | 0 <= n})
    (fits : ((x : {x : int | 0 <= x && x < n}) -> {u : unit | not (present (value x)) || (0 <= value x && value x <= 10_000_000)}) @ total) (j : int) :
    {u : unit | mean_says key value k n (Lines.mean key value k n) j && (let v = Lines.mean key value k n in not (present v) || (0 <= v && v <= 10_000_000))} =
  let v = Lines.mean key value k n in
  Front.from_front key value k n; mean_says_def key value k n v j; Lines_laws.mean_says key value 0 10_000_000 k n (fun x -> fits x); Lines_laws.number_range key value k n;
  (if 0 <= j && j < n && key j = k && present (value j) then Lines_laws.counted key value k n j else ());
  if Lines.number key value k n = 0 then () else begin
    R.says (Lines.total key value k n) (Bigint.of_int (Lines.number key value k n)); Say.rounded_def v (Lines.total key value k n) (Bigint.of_int (Lines.number key value k n)) end

(* {2 plus} *)

let[@def] plus_says (g : f @ total stateless) (from : int) (until : int) (v : int) (at : int) (j : int) =
  if present v then Bigint.of_int v = Front.added g from until && (not (from <= j && j < until) || present (g j))
  else from <= at && at < until && not (present (g at))

let (plus_law @ total) (g : f @ total stateless) (from : {n : int | 0 <= n && n <= 14_640}) (until : {n : int | from <= n && n <= from + 366 && n <= 14_640}) (top : {t : int | 0 <= t && Bigint.( <= ) (Bigint.mul (Bigint.of_int t) (Bigint.of_int (until - from))) 900_000_000_000Z})
    (fits : ((k : {k : int | from <= k && k < until}) -> {u : unit | not (present (g k)) || (-top <= g k && g k <= top)}) @ total) (j : int) : {at : int | plus_says g from until (plus g from until) at j} =
  let v = plus g from until in
  plus_def g from until; Front.sum_from_front g from until;
  if gaps g from until = 0 then begin
    sum_within g (-top) top from until (fun k -> all_there g from until k; fits k); whole_says (sum g from until);
    (if from <= j && j < until then all_there g from until j else ());
    let _ : {u : unit | Bigint.of_int v = sum g from until && present v} = () in
    plus_says_def g from until v from j; from end
  else begin let at = gap g from until in plus_says_def g from until v at j; at end

let (plus_from_0 @ total) (g : f @ total stateless) (from : {n : int | 0 <= n && n <= 14_640}) (until : {n : int | from <= n && n <= from + 366 && n <= 14_640})
    (fits : ((k : {k : int | from <= k && k < until}) -> {u : unit | not (present (g k)) || (0 <= g k && g k <= 10_000_000)}) @ total) : {u : unit | not (present (plus g from until)) || 0 <= plus g from until} =
  plus_def g from until;
  if gaps g from until = 0 then begin sum_within g 0 10_000_000 from until (fun k -> all_there g from until k; fits k); whole_says (sum g from until) end else ()

(* {1 An accepted input and its figures} *)

type accepted = {i : input | Accept.accepted i}

let (gauge @ total) (i : accepted) : {u : unit | Rain.settings (hourly i) && Once.once (hourly i).hours (Iarray.length (hourly i).hours) && i.need = (hourly i).need} =
  Program.basics i; Accept.accepted_def i; Accept.hours_ok_def i; hourly_def i

(* {2 The rain of a day and cell} *)

let[@def] rain_says (h : Rain.hourly) (c : int) (d : int) (v : int) =
  let hours = Rain_laws.hours_with h c d (Iarray.length h.hours) 24 in
  hours <= 24 && (if hours < h.need then v = -1_000_000_000_000
    else 0 <= v && v <= 9_600_000 && Say.rounded v (Bigint.mul 24Z (Rain_laws.water h c d (Iarray.length h.hours) 24)) (Bigint.of_int hours))

let (rain_told @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (c : {c : int | 0 <= c && c < i.cells}) (d : {d : int | 0 <= d && d < i.days}) :
    {u : unit | rain_says { Rain.hours = i.hours; rates = i.rates; need = i.need; start = i.start } c d (look f.rain c d) && look f.rain c d = Rain.rain (hourly i) c d} =
  hourly_def i;
  Program.basics i; gauge i; are_figures_def gives i f; Program.is_rain_table_def i f.rain;
  let v = Program.rain_at i f.rain c d in
  Fill.every_at ((Rain.is_series (hourly i)) i.days) f.rain c 0 i.cells; Vox_iarray.at_get f.rain c; look_def f.rain c d;
  let r = Iarray.Refined.get f.rain c in
  Rain.is_series_def (hourly i) i.days c r; Fill.every_at ((Rain.is_rain (hourly i)) c) r d 0 i.days; Rain.is_rain_def (hourly i) c d (Iarray.Refined.get r d); item_def r d;
  rain_says_def (hourly i) c d v; Rain_laws.day_says (hourly i) c (fun k -> Program.rates_fit i k c) d;
  let h = hourly i in let s = Bigint.mul 24Z (Rain_laws.water h c d (Iarray.length h.hours) 24) in let k = Bigint.of_int (Rain_laws.hours_with h c d (Iarray.length h.hours) 24) in
  Say.rounded_def v s k

(* {2 A day} *)

let rec (day_at @ total) (gives : reader @ total stateless) (i : input) (days : day iarray) (n : {n : int | n <= Iarray.length days && are_days gives i days n}) (d : {d : int | 0 <= d && d < n}) :
    {v : day | Vox_iarray.at days d === Some v && is_day gives i d v} =
  are_days_def gives i days n; Vox_iarray.at_get days (n - 1); if d = n - 1 then Iarray.Refined.get days d else day_at gives i days (n - 1) d
[@@decreases let n : int = n in let d : int = d in n - d]

let (for_shed @ total) (i : input) (ok : (int -> int -> bool) @ total stateless) (a : {a : column | for_sheds i ok a}) (w : {w : int | 0 <= w && w < i.sheds}) : {u : unit | ok w (item a w)} =
  for_sheds_def i ok a; Fill.every_at ok a w 0 i.sheds; item_def a w

(* The values of the pixel [x] that go into a mean, from the figures and the numbers that were read. *)
let[@def] pixel_says (i : input) (f : figures) (d : int) (row : column) (x : int) =
  let cell = item i.cell x in let rain = ((pixel_rain i) d) x in let runoff = (pixel_runoff row) x in
  (if 1 <= cell && present (look f.rain (cell - 1) d) then rain = look f.rain (cell - 1) d else if i.gaps = 0 then rain = -1_000_000_000_000 else rain = 0)
  && (if item row x < 0 then runoff = -1_000_000_000_000 else runoff = item row x)

(* A day in the words of the pixels, also when no figures follow from it. *)
let (day_law @ total) (gives : reader @ total stateless) (i : accepted) (d : {d : int | 0 <= d && d < i.days}) (v : {v : day | is_day gives i d v}) (w : {w : int | 0 <= w && w < i.sheds}) (j : int) :
    {u : unit | gives d v.row && Accept.row_accepted i v.row && Iarray.length v.row = pixels i && Iarray.length v.rain = i.sheds && Iarray.length v.runoff = i.sheds
      && mean_says (item i.id) ((pixel_rain i) d) (w + 1) (pixels i) (item v.rain w) j && mean_says (item i.id) (pixel_runoff v.row) (w + 1) (pixels i) (item v.runoff w) j
      && (not (present (item v.rain w)) || (0 <= item v.rain w && item v.rain w <= 10_000_000)) && (not (present (item v.runoff w)) || (0 <= item v.runoff w && item v.runoff w <= 10_000_000))} @ ghost = ghost_ (
  Program.basics i; let row = v.row in
  is_day_def gives i d v; Accept.row_accepted_def i row; pixels_def i;
  for_shed i ((is_rain_mean i) d) v.rain w; is_rain_mean_def i d w (item v.rain w); rain_mean_def i d w; for_sheds_def i ((is_rain_mean i) d) v.rain;
  for_shed i ((is_runoff_mean i) row) v.runoff w; is_runoff_mean_def i row w (item v.runoff w); runoff_mean_def i row w; for_sheds_def i ((is_runoff_mean i) row) v.runoff;
  mean_law (item i.id) ((pixel_rain i) d) (w + 1) (pixels i) (fun x -> Program.pixel_rain_fits i d x) j;
  mean_law (item i.id) (pixel_runoff row) (w + 1) (pixels i) (fun x -> Program.runoff_fits i row x) j)

let (day_told @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (d : {d : int | 0 <= d && d < i.days}) (w : {w : int | 0 <= w && w < i.sheds}) (j : int) :
    {v : day | Vox_iarray.at f.days d === Some v && gives d v.row && Iarray.length v.row = pixels i && Iarray.length v.rain = i.sheds && Iarray.length v.runoff = i.sheds
      && mean_says (item i.id) ((pixel_rain i) d) (w + 1) (pixels i) (item v.rain w) j && mean_says (item i.id) (pixel_runoff v.row) (w + 1) (pixels i) (item v.runoff w) j
      && (not (0 <= j && j < pixels i) || (pixel_says i f d v.row j && (item v.row j = -2_147_483_648 || (0 <= item v.row j && item v.row j <= 10_000_000))))
      && (not (present (item v.rain w)) || (0 <= item v.rain w && item v.rain w <= 10_000_000)) && (not (present (item v.runoff w)) || (0 <= item v.runoff w && item v.runoff w <= 10_000_000))} @ ghost = ghost_ (
  Program.basics i; are_figures_def gives i f;
  let v = day_at gives i f.days i.days d in
  let row = v.row in
  day_law gives i d v w j; Accept.row_accepted_def i row; pixels_def i;
  (if 0 <= j && j < pixels i then begin
    pixel_says_def i f d row j; pixel_rain_def i d j; pixel_runoff_def row j; Accept.accepted_def i; Evaporation.within_at 0 i.cells i.cell j; Accept.arguments_ok_def i; Accept.switch_def i.gaps;
    Fill.every_at Accept.is_runoff row j 0 (pixels i); Accept.is_runoff_def j (Iarray.Refined.get row j); item_def row j;
    if 1 <= item i.cell j then rain_told gives i f (item i.cell j - 1) d else () end else ());
  v)

(* {2 The ET of a period} *)

type days = {d : int | 0 <= d && d <= 14_640}

let rec (covers @ total) (i : input) (n : {n : int | covered_to i n}) (k : {k : int | 0 <= k && k < n}) : {u : unit | item i.covered k = 1} =
  covered_to_def i n; if k = n - 1 then () else covers i (n - 1) k
[@@decreases let n : int = n in let k : int = k in n - k]
let rec (uncovered @ total) (i : input) (n : {n : int | not (covered_to i n)}) : {k : int | 0 <= k && k < n && item i.covered k <> 1} =
  covered_to_def i n; if item i.covered (n - 1) = 1 then uncovered i (n - 1) else n - 1
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (daily_some @ total) (i : input) (s : {s : span | 0 <= s.from}) (n : {n : days | s.from <= n}) (d : int) : {u : unit | 0 <= daily_days i s n && daily_days i s n <= n - s.from && (not (s.from <= d && d < n && daily_day i s d) || 0 < daily_days i s n)} =
  daily_days_def i s n; if s.from = n then () else daily_some i s (n - 1) d
[@@decreases let n : int = n in let f : int = s.from in n - f]
let rec (daily_which @ total) (i : input) (s : {s : span | 0 <= s.from}) (n : {n : days | s.from <= n && 0 < daily_days i s n}) : {d : int | s.from <= d && d < n && daily_day i s d} =
  daily_days_def i s n; if daily_day i s (n - 1) then n - 1 else daily_which i s (n - 1)
[@@decreases let n : int = n in let f : int = s.from in n - f]
let rec (monthly_some @ total) (i : input) (s : {s : span | 0 <= s.from}) (m : int) (n : {n : days | s.from <= n}) (d : int) :
    {u : unit | 0 <= monthly_days i s m n && monthly_days i s m n <= n - s.from && (not (s.from <= d && d < n && in_month i m d && not (daily_day i s d)) || 0 < monthly_days i s m n)} =
  monthly_days_def i s m n; if s.from = n then () else monthly_some i s m (n - 1) d
[@@decreases let n : int = n in let f : int = s.from in n - f]
let rec (monthly_which @ total) (i : input) (s : {s : span | 0 <= s.from}) (m : int) (n : {n : days | s.from <= n && 0 < monthly_days i s m n}) : {d : int | s.from <= d && d < n && in_month i m d && not (daily_day i s d)} =
  monthly_days_def i s m n; if in_month i m (n - 1) && not (daily_day i s (n - 1)) then n - 1 else monthly_which i s m (n - 1)
[@@decreases let n : int = n in let f : int = s.from in n - f]
let rec (any_month @ total) (i : input) (s : span) (n : int) (m : {m : int | 0 <= m && m < n && 0 < monthly_days i s m s.until}) : {u : unit | monthly_any i s n} =
  monthly_any_def i s n; if m = n - 1 then () else any_month i s (n - 1) m
[@@decreases let n : int = n in let m : int = m in n - m]
let rec (which_month @ total) (i : input) (s : span) (n : {n : int | monthly_any i s n}) : {m : int | 0 <= m && m < n && 0 < monthly_days i s m s.until} =
  monthly_any_def i s n; if 0 < monthly_days i s (n - 1) s.until then n - 1 else which_month i s (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (lacks_month @ total) (i : input) (s : span) (n : int) (m : {m : int | 0 <= m && m < n && 0 < monthly_days i s m s.until && not (Once.among i.monthly.at m (Iarray.length i.monthly.at))}) : {u : unit | lacks i s n} =
  lacks_def i s n; if m = n - 1 then () else lacks_month i s (n - 1) m
[@@decreases let n : int = n in let m : int = m in n - m]
let rec (which_lacks @ total) (i : input) (s : span) (n : {n : int | lacks i s n}) : {m : int | 0 <= m && m < n && 0 < monthly_days i s m s.until && not (Once.among i.monthly.at m (Iarray.length i.monthly.at))} =
  lacks_def i s n; if 0 < monthly_days i s (n - 1) s.until && not (Once.among i.monthly.at (n - 1) (Iarray.length i.monthly.at)) then n - 1 else which_lacks i s (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A day whose own daily grid is used, and a day that needs the grid of the month [m]. *)
let[@def] by_daily (i : input) (use : bool) (d : int) = use && Once.among i.daily.at d (Iarray.length i.daily.at)
let[@def] by_month (i : input) (use : bool) (m : int) (d : int) =
  0 <= m && m < 12 * years i && Calendar.month_start i.year m <= d && d < Calendar.month_start i.year (m + 1) && not (by_daily i use d)

(* What is used, and why the figure is missing or what it adds up to. [use] says whether the daily grids
   are, and [single] is a watershed that the daily grid does not cover, when that is the reason. The two
   parts are missing when they are not there. *)
type account = { use : bool; single : int; on_daily : int; on_monthly : int; month : int; daily_part : int; monthly_part : int }

(* [d] is any day of the period and [m] any month. *)
let[@def] et_says (i : input) (from : int) (until : int) (w : int) (v : int) (a : account) (d : int) (m : int) (other : int) =
  let inside (d : int) = from <= d && d < until in
  let has_daily = inside a.on_daily && by_daily i a.use a.on_daily in
  let has_monthly = inside a.on_monthly && by_month i a.use a.month a.on_monthly in
  (if i.each = 1 then a.use = (item i.covered w = 1)
   else if a.use then not (0 <= other && other < i.sheds) || item i.covered other = 1 else 0 <= a.single && a.single < i.sheds && item i.covered a.single <> 1)
  && (has_daily || not (inside d && by_daily i a.use d)) && (has_monthly || not (inside d && by_month i a.use m d))
  && (if present v then
      0 <= v && v <= 34_560 * (until - from) && (not (inside d && by_month i a.use m d) || Once.among i.monthly.at m (Iarray.length i.monthly.at))
      && (not has_daily || present a.daily_part) && (not has_monthly || present a.monthly_part) && v = (if has_daily then a.daily_part else 0) + (if has_monthly then a.monthly_part else 0)
    else (has_monthly && not (Once.among i.monthly.at a.month (Iarray.length i.monthly.at))) || (has_daily && not (present a.daily_part)) || (has_monthly && not (present a.monthly_part)))

(* The parts are means over the zone of the watershed, in the words of [Et_laws.zone_says]. *)
let[@def] parts_say (i : input) (from : int) (until : int) (a : account) (daily : Et_laws.lists) (monthly : Et_laws.lists) (j : int) =
  let s = { from; until; use = a.use } in
  Et_laws.zone_says (Et_laws.zone_of i daily) ((daily_sum i) s) (until - from) a.daily_part j && Et_laws.zone_says (Et_laws.zone_of i monthly) ((monthly_sum i) s) (until - from) a.monthly_part j

(* The lists are those of the watershed [w]. *)
let[@def] belongs (g : grids) (w : int) (l : Et_laws.lists) : bool @ ghost = ghost_ (
  Vox_iarray.at g.centre w === Some l.inside && Vox_iarray.at g.touched w === Some l.meets && Vox_iarray.at g.share w === Some l.parts)

type told = { account : account; daily_lists : Et_laws.lists; monthly_lists : Et_laws.lists }

let (zone_part @ total) (i : accepted) (g : {g : grids | Accept.grids_ok i.sheds g}) (w : {w : int | 0 <= w && w < i.sheds}) (sums : f @ total stateless) (n : days)
    (fits : ((c : int) -> {u : unit | not (present (sums c)) || (0 <= sums c && sums c <= 200_000_000 * n)}) @ total) (j : int) (l : {l : Et_laws.lists | belongs g w l && Accept.lists_ok g.size l.inside l.meets l.parts}) :
    {u : unit | Et_laws.zone_says (Et_laws.zone_of i l) sums n (over_zone i g w sums) j && (let v = over_zone i g w sums in not (present v) || (0 <= v && v <= 17_280 * n))} =
  Et_laws.zone_of_def i l; over_zone_def i g w sums; belongs_def g w l;
  let z = Et_laws.zone_of i l in
  Et_laws.zone_law g.size z sums n (fun c -> fits c) j;
  let v = over_zone i g w sums in
  Et_laws.zone_says_def z sums n v j;
  let shares = if z.by_share then Some z.share else None in
  Et_laws.Part.is_part_def v (Front.water_of sums z.centre None 0) (Front.shares_of sums z.centre None 0) n;
  Et_laws.Part.is_part_def v (Front.water_of sums z.touched shares 0) (Front.shares_of sums z.touched shares 0) n

let (same_days @ total) (i : input) (s : span) (m : int) (d : int) : {u : unit | daily_day i s d = by_daily i s.use d && (in_month i m d && not (daily_day i s d)) = by_month i s.use m d} =
  daily_day_def i s d; by_daily_def i s.use d; by_month_def i s.use m d; in_month_def i m d

let (et_law @ total) (i : accepted) (from : days) (until : {n : days | from < n}) (w : {w : int | 0 <= w && w < i.sheds}) (d : int) (m : int) (other : int) (j : int) :
    {t : told | et_says i from until w (et i from until w) t.account d m other && belongs i.daily w t.daily_lists && belongs i.monthly w t.monthly_lists
      && parts_say i from until t.account t.daily_lists t.monthly_lists j} =
  Program.basics i; et_def i from until w; allowed_def i w;
  let use = allowed i w in let s = { from; until; use } in let months = 12 * years i in
  let single = if i.each <> 1 && not use then uncovered i i.sheds else 0 in
  (if i.each <> 1 && use && 0 <= other && other < i.sheds then covers i i.sheds other else ());
  daily_some i s until d; same_days i s m d;
  let on_daily = if 0 < daily_days i s until then daily_which i s until else from - 1 in
  same_days i s 0 on_daily;
  let lack = lacks i s months in
  let any = monthly_any i s months in
  let month = if lack then which_lacks i s months else if any then which_month i s months else 0 in
  let on_monthly = if lack || any then monthly_which i s month until else from - 1 in
  same_days i s month on_monthly;
  (if lack then any_month i s months month else ());
  (if from <= d && d < until && by_month i use m d then begin
    by_month_def i use m d; monthly_some i s m until d; any_month i s months m;
    if Once.among i.monthly.at m (Iarray.length i.monthly.at) then () else lacks_month i s months m end else ());
  let daily_part = over_zone i i.daily w ((daily_sum i) s) in let monthly_part = over_zone i i.monthly w ((monthly_sum i) s) in
  let a = { use; single; on_daily; on_monthly; month; daily_part; monthly_part } in
  let daily = Et_laws.lists_of i i.daily w in let monthly = Et_laws.lists_of i i.monthly w in
  belongs_def i.daily w daily; belongs_def i.monthly w monthly;
  zone_part i i.daily w ((daily_sum i) s) (until - from) (fun c -> Et_laws.daily_cell i s c) j daily;
  zone_part i i.monthly w ((monthly_sum i) s) (until - from) (fun c -> Et_laws.monthly_cell i s c) j monthly;
  parts_say_def i from until a daily monthly j;
  et_in_def i s w; parts_def (0 < daily_days i s until) daily_part any monthly_part;
  et_says_def i from until w (et i from until w) a d m other; { account = a; daily_lists = daily; monthly_lists = monthly }

(* {2 A year} *)

(* What day [d] and year [y] bring to a sum are the numbers of the watershed in the lines of that day and year. *)
let[@def] of_day (days : day iarray) (w : int) (d : int) = match Vox_iarray.at days d with Some v -> ((rain_series days) w) d = item v.rain w && ((runoff_series days) w) d = item v.runoff w | None -> true
let[@def] of_year (years : year iarray) (w : int) (y : int) = match Vox_iarray.at years y with Some r -> ((depth_series years) w) y = item r.depth w | None -> true

let (year_at @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (y : {y : int | 0 <= y && y < years i}) :
    {r : year | Vox_iarray.at f.years y === Some r && ((is_year i) f.days) y r && (year_allowed i) y r} =
  are_figures_def gives i f; Fill.every_at ((is_year i) f.days) f.years y 0 (years i); Fill.every_at (year_allowed i) f.years y 0 (years i); Vox_iarray.at_get f.years y; Iarray.Refined.get f.years y

let[@def] depth_says (i : input) (w : int) (change : int) (v : int) =
  let y = item i.yield w in let k = item i.known w in
  let asked = present change && 1 <= y && i.part <= k in
  if present v then asked && -10_000_000_000 <= v && v <= 10_000_000_000 && Say.rounded v (Bigint.mul 1_000_000_000Z (Bigint.of_int change)) (Bigint.of_int y)
  else not asked || Say.beyond change y

let (depth_law @ total) (i : accepted) (w : {w : int | 0 <= w && w < i.sheds}) (change : int) : {u : unit | depth_says i w change (well_depth i w change)} =
  let y = item i.yield w in let k = item i.known w in
  Accept.accepted_def i; Accept.arguments_ok_def i; Accept.lengths_ok_def i; Accept.all_between_def 0 1_000_000_000 i.yield; Accept.all_between_def 0 10_000 i.known;
  Fill.every_at ((Accept.between 0) 1_000_000_000) i.yield w 0 i.sheds; Accept.between_def 0 1_000_000_000 w (Iarray.Refined.get i.yield w); item_def i.yield w;
  Fill.every_at ((Accept.between 0) 10_000) i.known w 0 i.sheds; Accept.between_def 0 10_000 w (Iarray.Refined.get i.known w); item_def i.known w;
  well_depth_def i w change; let v = well_depth i w change in depth_says_def i w change v; Say.beyond_def change y;
  if present change && 1 <= y && i.part <= k then begin
    let a = Bigint.mul 1_000_000_000Z (Bigint.of_int change) in let r = R.r a (Bigint.of_int y) in
    R.says a (Bigint.of_int y); whole_def r; Say.rounded_def v a (Bigint.of_int y) end else ()

(* The account of a year: a day without rain, one without runoff, and the account of its ET. *)
type year_told = { this : year; dry_day : int; no_runoff : int; of_et : told }

let[@def] year_says (i : input) (f : figures) (y : int) (w : int) (t : year_told) (d : int) (m : int) (other : int) (j : int) =
  let from = Calendar.year_start i.year y in let until = Calendar.year_start i.year (y + 1) in
  let p = item t.this.p w in let q = item t.this.q w in let e = item t.this.e w in let change = item t.this.change w in
  of_day f.days w d && plus_says ((rain_series f.days) w) from until p t.dry_day d && plus_says ((runoff_series f.days) w) from until q t.no_runoff d
  && (not (present p) || (0 <= p && p <= 100_000_000)) && (not (present q) || (0 <= q && q <= 100_000_000))
  && et_says i from until w e t.of_et.account d m other && parts_say i from until t.of_et.account t.of_et.daily_lists t.of_et.monthly_lists j
  && present change = (present p && present q && present e) && (not (present change) || Say.left p q e change)
  && depth_says i w change (item t.this.depth w)

let (series_at @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (w : {w : int | 0 <= w && w < i.sheds}) (d : int) :
    {u : unit | (let v = ((rain_series f.days) w) d in not (present v) || (0 <= v && v <= 10_000_000)) && (let v = ((runoff_series f.days) w) d in not (present v) || (0 <= v && v <= 10_000_000))} =
  rain_series_def f.days w d; runoff_series_def f.days w d; Vox_iarray.at_outside f.days d; are_figures_def gives i f;
  if 0 <= d && d < i.days then begin let _ = ghost_ (day_told gives i f d w 0) in () end else ()

let (year_told @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (y : {y : int | 0 <= y && y < years i}) (w : {w : int | 0 <= w && w < i.sheds})
    (d : int) (m : int) (other : int) (j : int) : {t : year_told | Vox_iarray.at f.years y === Some t.this && belongs i.daily w t.of_et.daily_lists && belongs i.monthly w t.of_et.monthly_lists && year_says i f y w t d m other j} =
  Program.basics i; Calendar.year_says i.year y; Calendar.year_says i.year (y + 1); Calendar.year_start_def i.year (y + 1); Program.year_inside i (y + 1); Program.year_inside i y;
  let from = Calendar.year_start i.year y in let until = Calendar.year_start i.year (y + 1) in
  let r = year_at gives i f y in
  is_year_def i f.days y r; year_allowed_def i y r;
  for_shed i (((is_p i) f.days) y) r.p w; is_p_def i f.days y w (item r.p w); p_of_def i f.days y w;
  for_shed i (((is_q i) f.days) y) r.q w; is_q_def i f.days y w (item r.q w); q_of_def i f.days y w;
  for_shed i ((is_e i) y) r.e w; is_e_def i y w (item r.e w); e_of_def i y w;
  for_shed i (is_change r) r.change w; is_change_def r w (item r.change w); balance_def (item r.p w) (item r.q w) (item r.e w);
  for_shed i ((is_depth i) r) r.depth w; is_depth_def i r w (item r.depth w);
  for_sheds_def i (((is_p i) f.days) y) r.p; for_sheds_def i (((is_q i) f.days) y) r.q;
  Fill.every_at is_allowed r.p w 0 i.sheds; is_allowed_def w (item r.p w); above_def (item r.p w); item_def r.p w;
  Fill.every_at is_allowed r.q w 0 i.sheds; is_allowed_def w (item r.q w); above_def (item r.q w); item_def r.q w;
  let dry_day = plus_law ((rain_series f.days) w) from until 10_000_000 (fun k -> series_at gives i f w k) d in
  let no_runoff = plus_law ((runoff_series f.days) w) from until 10_000_000 (fun k -> series_at gives i f w k) d in
  plus_from_0 ((rain_series f.days) w) from until (fun k -> series_at gives i f w k); plus_from_0 ((runoff_series f.days) w) from until (fun k -> series_at gives i f w k);
  plus_says_def ((rain_series f.days) w) from until (item r.p w) dry_day d; plus_says_def ((runoff_series f.days) w) from until (item r.q w) no_runoff d;
  let of_et = et_law i from until w d m other j in
  et_says_def i from until w (item r.e w) of_et.account d m other;
  depth_law i w (item r.change w);
  of_day_def f.days w d; rain_series_def f.days w d; runoff_series_def f.days w d;
  let t = { this = r; dry_day; no_runoff; of_et } in
  Say.left_def (item r.p w) (item r.q w) (item r.e w) (item r.change w);
  year_says_def i f y w t d m other j; t

(* {2 The net change}  Of the years [y] to [y + n - 1], for each [y] for which all of them are there. *)

let (depth_at @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (w : {w : int | 0 <= w && w < i.sheds}) (y : int) :
    {u : unit | let v = ((depth_series f.years) w) y in not (present v) || (-10_000_000_000 <= v && v <= 10_000_000_000)} =
  depth_series_def f.years w y; Vox_iarray.at_outside f.years y; are_figures_def gives i f;
  if 0 <= y && y < years i then begin
    let r = year_at gives i f y in is_year_def i f.days y r; for_shed i ((is_depth i) r) r.depth w; is_depth_def i r w (item r.depth w); depth_law i w (item r.change w); depth_says_def i w (item r.change w) (item r.depth w) end
  else ()

let (net_told @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (y : {y : int | 0 <= y && y <= years i - i.n}) (w : {w : int | 0 <= w && w < i.sheds}) (k : int) :
    {at : int | Iarray.length f.net = years i - i.n + 1 && of_year f.years w k && plus_says ((depth_series f.years) w) y (y + i.n) (look f.net y w) at k} =
  Program.basics i; are_figures_def gives i f; nets_def i;
  Fill.every_at ((is_net_row i) f.years) f.net y 0 (nets i); Vox_iarray.at_get f.net y; look_def f.net y w;
  let r = Iarray.Refined.get f.net y in
  is_net_row_def i f.years y r; for_shed i (((is_net i) f.years) y) r w; is_net_def i f.years y w (item r w); net_def i f.years y w;
  of_year_def f.years w k; depth_series_def f.years w k;
  plus_law ((depth_series f.years) w) y (y + i.n) 10_000_000_000 (fun k -> depth_at gives i f w k) k

let (no_net @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) : {u : unit | i.n <= years i || Iarray.length f.net = 0} =
  are_figures_def gives i f; nets_def i

(* {2 The periods that were asked for} *)

let (period_told @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (k : {k : int | 0 <= k && k < Iarray.length i.first}) (w : {w : int | 0 <= w && w < i.sheds})
    (d : int) (m : int) (other : int) (j : int) :
    {t : told | let from = item i.first k in let until = item i.last k in
      et_says i from until w (look f.periods k w) t.account d m other && belongs i.daily w t.daily_lists && belongs i.monthly w t.monthly_lists && parts_say i from until t.account t.daily_lists t.monthly_lists j} =
  Program.basics i; are_figures_def gives i f; Accept.accepted_def i; Fill.every_at (Accept.period_ok i) i.first k 0 (Iarray.length i.first); Accept.period_ok_def i k (Iarray.Refined.get i.first k); item_def i.first k;
  Fill.every_at (is_period_row i) f.periods k 0 (Iarray.length i.first); Vox_iarray.at_get f.periods k; look_def f.periods k w;
  let r = Iarray.Refined.get f.periods k in let p = { Evaporation.from = item i.first k; until = item i.last k } in
  is_period_row_def i k r; for_shed i ((Evaporation.is_et i) p) r w; Evaporation.is_et_def i p w (item r w);
  et_law i (item i.first k) (item i.last k) w d m other j

(* {1 Too much}  The sum of the days of that year is above the limit, and none of them is missing. The
   runoff is named only when the rain of that year and watershed is within the limit or missing. *)

let (too_much_told @ total) (file : column) (i : input) (t : {t : too_much | is_answer file i (Too_much t)}) (d : int) :
    {u : unit | let from = Calendar.year_start i.year t.y in let until = Calendar.year_start i.year (t.y + 1) in 0 <= t.y && t.y < years i && 0 <= t.w && t.w < i.sheds && of_day t.of_days t.w d && (t.rain || p_of i t.of_days t.y t.w <= 100_000_000)
      && (if t.rain then Bigint.( < ) 100_000_000Z (Front.added ((rain_series t.of_days) t.w) from until) && (not (from <= d && d < until) || present (((rain_series t.of_days) t.w) d))
          else Bigint.( < ) 100_000_000Z (Front.added ((runoff_series t.of_days) t.w) from until) && (not (from <= d && d < until) || present (((runoff_series t.of_days) t.w) d)))} @ ghost = ghost_ (
  is_answer_def file i (Too_much t); let gives = (in_file file) i in
  let days = t.of_days in let w = t.w in let y = t.y in
  of_day_def days w d; rain_series_def days w d; runoff_series_def days w d; Program.basics i; Calendar.year_says i.year y; Program.year_inside i y; Program.year_inside i (y + 1); Calendar.year_start_def i.year (y + 1);
  Front.sum_from_front ((rain_series days) w) (Calendar.year_start i.year y) (Calendar.year_start i.year (y + 1)); Front.sum_from_front ((runoff_series days) w) (Calendar.year_start i.year y) (Calendar.year_start i.year (y + 1));
  Program.basics i; Calendar.year_says i.year y; Calendar.year_says i.year (y + 1); Calendar.year_start_def i.year (y + 1); Program.year_inside i (y + 1); Program.year_inside i y;
  let from = Calendar.year_start i.year y in let until = Calendar.year_start i.year (y + 1) in
  let (fits @ total) (d : int) : {u : unit | (let v = ((rain_series days) w) d in not (present v) || (0 <= v && v <= 10_000_000)) && (let v = ((runoff_series days) w) d in not (present v) || (0 <= v && v <= 10_000_000))} =
    rain_series_def days w d; runoff_series_def days w d; Vox_iarray.at_outside days d;
    if 0 <= d && d < i.days then begin let v = day_at gives i days i.days d in day_law gives i d v w 0 end else () in
  p_of_def i days y w; q_of_def i days y w; above_def (p_of i days y w); above_def (if t.rain then p_of i days y w else q_of i days y w);
  if t.rain then begin
    let v = plus ((rain_series days) w) from until in let at = plus_law ((rain_series days) w) from until 10_000_000 (fun k -> fits k) d in plus_says_def ((rain_series days) w) from until v at d end
  else begin
    let v = plus ((runoff_series days) w) from until in let at = plus_law ((runoff_series days) w) from until 10_000_000 (fun k -> fits k) d in plus_says_def ((runoff_series days) w) from until v at d end)

(* {1 How long the lists are} *)

let (widths_told @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (k : int) :
    {u : unit | (match Vox_iarray.at f.rain k with Some r -> Iarray.length r = i.days | None -> true)
      && (match Vox_iarray.at f.days k with Some v -> Iarray.length v.rain = i.sheds && Iarray.length v.runoff = i.sheds | None -> true)
      && (match Vox_iarray.at f.years k with
          | Some r -> Iarray.length r.p = i.sheds && Iarray.length r.q = i.sheds && Iarray.length r.e = i.sheds && Iarray.length r.change = i.sheds && Iarray.length r.depth = i.sheds | None -> true)
      && (match Vox_iarray.at f.net k with Some r -> Iarray.length r = i.sheds | None -> true) && (match Vox_iarray.at f.periods k with Some r -> Iarray.length r = i.sheds | None -> true)} @ ghost = ghost_ (
  are_figures_def gives i f; Vox_iarray.at_outside f.rain k; Vox_iarray.at_outside f.days k; Vox_iarray.at_outside f.years k; Vox_iarray.at_outside f.net k; Vox_iarray.at_outside f.periods k; Program.basics i;
  (if 0 <= k && k < i.cells then begin
    Vox_iarray.at_get f.rain k; Fill.every_at ((Rain.is_series (hourly i)) i.days) f.rain k 0 i.cells; Rain.is_series_def (hourly i) i.days k (Iarray.Refined.get f.rain k) end else ());
  (if 0 <= k && k < i.days then begin
    let v = day_at gives i f.days i.days k in is_day_def gives i k v; for_sheds_def i ((is_rain_mean i) k) v.rain; for_sheds_def i ((is_runoff_mean i) v.row) v.runoff end else ());
  (if 0 <= k && k < years i then begin
    let r = year_at gives i f k in is_year_def i f.days k r; for_sheds_def i (((is_p i) f.days) k) r.p; for_sheds_def i (((is_q i) f.days) k) r.q; for_sheds_def i ((is_e i) k) r.e; for_sheds_def i (is_change r) r.change; for_sheds_def i ((is_depth i) r) r.depth end else ());
  (if 0 <= k && k < nets i then begin
    Vox_iarray.at_get f.net k; Fill.every_at ((is_net_row i) f.years) f.net k 0 (nets i); let r = Iarray.Refined.get f.net k in is_net_row_def i f.years k r; for_sheds_def i (((is_net i) f.years) k) r end else ());
  if 0 <= k && k < Iarray.length i.first then begin
    Vox_iarray.at_get f.periods k; Fill.every_at (is_period_row i) f.periods k 0 (Iarray.length i.first); let r = Iarray.Refined.get f.periods k in is_period_row_def i k r;
    for_sheds_def i ((Evaporation.is_et i) { Evaporation.from = item i.first k; until = item i.last k }) r end else ())
