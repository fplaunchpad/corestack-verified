(* The rule: from hourly rain, runoff and evapotranspiration to the change of the water level in wells.

   Definition only. Watersheds, cells, years and months are counted from 0 here, and the watershed [w]
   is the one with the id [w + 1]. -1,000,000,000,000 means missing, in inputs and results. *)
open Values
open Exact
open Borrow_iarray

type column = int iarray
type rows = int iarray iarray

(* {1 Inputs} *)

(* The grids of one kind of ET. [at] has the day or month of each grid, and [values] its cells. The
   other three have a list for each watershed. [share] belongs to [touched]. *)
type grids = { size : int; at : column; values : rows; centre : rows; touched : rows; share : rows }

type input = {
  year : int; month : int; day : int; days : int; cells : int; sheds : int;
  need : int; start : int; strict : int; gaps : int; low : int; gap : int; weight : int; each : int; part : int; n : int;
  hours : column; rates : rows;
  id : column; cell : column;
  daily : grids; monthly : grids; covered : column;
  yield : column; known : column;
  first : column; last : column }  (* periods for which ET is asked, besides the years *)

(* What is found on a day. [row] is the runoff of the pixels as it was read. *)
type day = { row : column @@ ghost; rain : column; runoff : column }

(* What is found for a year: a number for each watershed. *)
type year = { p : column; q : column; e : column; change : column; depth : column }

(* {2 Lengths} *)

let[@def] years (i : input) = Calendar.years_in i.days
let[@def] pixels (i : input) = Iarray.length i.id

(* {1 Step 1} *)

let[@def] hourly (i : input) : Rain.hourly = { Rain.hours = i.hours; rates = i.rates; need = i.need; start = i.start }

(* {1 Step 3} *)

(* The rain of the pixel [x] on day [d]. *)
let[@def] pixel_rain : input @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun i d x ->
  let v = if item i.cell x = 0 then -1_000_000_000_000 else Rain.rain (hourly i) (item i.cell x - 1) d in
  if v = -1_000_000_000_000 && i.gaps = 1 then 0 else v

(* The runoff of the pixel [x], from the 32-bit number in the file, where the smallest one means missing. *)
let[@def] pixel_runoff : column @ immutable total -> (int -> int) @ total stateless = fun row x ->
  if item row x = -2_147_483_648 then -1_000_000_000_000 else item row x

let[@def] rain_mean (i : input) (d : int) (w : int) = Lines.mean (item i.id) ((pixel_rain i) d) (w + 1) (pixels i)
let[@def] runoff_mean (i : input) (row : column) (w : int) = Lines.mean (item i.id) (pixel_runoff row) (w + 1) (pixels i)

(* {1 Step 4} *)

(* A period, and whether the daily grids are used in it. *)
type span = { from : int; until : int; use : bool }

let[@def] rec covered_to (i : input) (n : int) = n <= 0 || (item i.covered (n - 1) = 1 && covered_to i (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] allowed (i : input) (w : int) = if i.each = 1 then item i.covered w = 1 else covered_to i i.sheds

let[@def] daily_day (i : input) (s : span) (d : int) = s.use && Once.among i.daily.at d (Iarray.length i.daily.at)

let[@def] in_month (i : input) (m : int) (d : int) =
  0 <= m && m < 12 * years i && Calendar.month_start i.year m <= d && d < Calendar.month_start i.year (m + 1)

(* The days from [s.from] up to, and without, [n] that are daily days, and the monthly days of month [m]. *)
let[@def] rec daily_days (i : input) (s : span) (n : int) = if s.from < n then daily_days i s (n - 1) + (if daily_day i s (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in let f : int = s.from in if f < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int f) else 0Z]

let[@def] rec monthly_days (i : input) (s : span) (m : int) (n : int) =
  if s.from < n then monthly_days i s m (n - 1) + (if in_month i m (n - 1) && not (daily_day i s (n - 1)) then 1 else 0) else 0
[@@decreases let n : int = n in let f : int = s.from in if f < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int f) else 0Z]

(* One of the first [n] months has monthly days, and no grid. *)
let[@def] rec lacks (i : input) (s : span) (n : int) =
  0 < n && ((0 < monthly_days i s (n - 1) s.until && not (Once.among i.monthly.at (n - 1) (Iarray.length i.monthly.at))) || lacks i s (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] grid_value (g : grids) (k : int) (c : int) = match Vox_iarray.at g.values k with Some r -> item r c | None -> -1_000_000_000_000

(* The weight of grid [k], and its value in the cell [c]. *)
let[@def] daily_weight : input @ immutable total -> (span @ immutable total -> (int -> int) @ total stateless) @ total stateless = fun i s k ->
  let d = item i.daily.at k in if s.use && s.from <= d && d < s.until then 1 else 0
let[@def] daily_value : input @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun i c k ->
  let v = grid_value i.daily k c in if v < 0 then -1_000_000_000_000 else v
let[@def] monthly_weight : input @ immutable total -> (span @ immutable total -> (int -> int) @ total stateless) @ total stateless = fun i s k ->
  monthly_days i s (item i.monthly.at k) s.until
let[@def] monthly_value : input @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun i c k ->
  let v = grid_value i.monthly k c in if v < 0 && v <> -1_000_000_000_000 then (if i.low = 1 then 0 else -1_000_000_000_000) else v

(* Over the first [n] grids: how many have a weight, how many of these a value, and the sum of value and weight. *)
let[@def] rec used (weight : series @ total stateless) (n : int) = if 0 < n then used weight (n - 1) + (if 0 < weight (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec found (weight : series @ total stateless) (value : series @ total stateless) (n : int) =
  if 0 < n then found weight value (n - 1) + (if 0 < weight (n - 1) && present (value (n - 1)) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec amount (weight : series @ total stateless) (value : series @ total stateless) (n : int) : Bigint.t =
  if 0 < n then Bigint.add (amount weight value (n - 1))
    (if 0 < weight (n - 1) && present (value (n - 1)) then Bigint.mul (Bigint.of_int (value (n - 1))) (Bigint.of_int (weight (n - 1))) else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The sum of a cell. *)
let[@def] cell_sum (gap : int) (weight : series @ total stateless) (value : series @ total stateless) (n : int) =
  if found weight value n = 0 || (gap = 1 && found weight value n < used weight n) then -1_000_000_000_000 else whole (amount weight value n)

let[@def] daily_sum : input @ immutable total -> (span @ immutable total -> (int -> int) @ total stateless) @ total stateless = fun i s c ->
  cell_sum i.gap ((daily_weight i) s) ((daily_value i) c) (Iarray.length i.daily.at)
let[@def] monthly_sum : input @ immutable total -> (span @ immutable total -> (int -> int) @ total stateless) @ total stateless = fun i s c ->
  cell_sum i.gap ((monthly_weight i) s) ((monthly_value i) c) (Iarray.length i.monthly.at)

(* The mean over the watershed [w] of the sums of the cells, in µm. *)
let[@def] over_zone (i : input) (g : grids) (w : int) (sums : series @ total stateless) =
  match Vox_iarray.at g.centre w, Vox_iarray.at g.touched w, Vox_iarray.at g.share w with
  | Some centre, Some touched, Some share -> Zone_mean.mean { Zone_mean.centre; touched; share; by_share = (i.weight = 1) } sums 86_400Z 1_000_000_000Z
  | _ -> -1_000_000_000_000

let[@def] rec monthly_any (i : input) (s : span) (n : int) = 0 < n && (0 < monthly_days i s (n - 1) s.until || monthly_any i s (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The two parts together, of which [a] and [b] say whether they are there. *)
let[@def] parts (a : bool) (x : int) (b : bool) (y : int) =
  if (a && x = -1_000_000_000_000) || (b && y = -1_000_000_000_000) then -1_000_000_000_000 else (if a then x else 0) + (if b then y else 0)

let[@def] et_in (i : input) (s : span) (w : int) =
  let m = 12 * years i in
  if lacks i s m then -1_000_000_000_000
  else parts (0 < daily_days i s s.until) (over_zone i i.daily w ((daily_sum i) s)) (monthly_any i s m) (over_zone i i.monthly w ((monthly_sum i) s))

let[@def] et (i : input) (from : int) (until : int) (w : int) = et_in i { from; until; use = allowed i w } w

(* {1 Step 5} *)

let[@def] rain_series : day iarray @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun days w d ->
  match Vox_iarray.at days d with Some v -> item v.rain w | None -> -1_000_000_000_000
let[@def] runoff_series : day iarray @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun days w d ->
  match Vox_iarray.at days d with Some v -> item v.runoff w | None -> -1_000_000_000_000

let[@def] p_of (i : input) (days : day iarray) (y : int) (w : int) = plus ((rain_series days) w) (Calendar.year_start i.year y) (Calendar.year_start i.year (y + 1))
let[@def] q_of (i : input) (days : day iarray) (y : int) (w : int) = plus ((runoff_series days) w) (Calendar.year_start i.year y) (Calendar.year_start i.year (y + 1))
let[@def] e_of (i : input) (y : int) (w : int) = et i (Calendar.year_start i.year y) (Calendar.year_start i.year (y + 1)) w

let[@def] balance (p : int) (q : int) (e : int) =
  if p = -1_000_000_000_000 || q = -1_000_000_000_000 || e = -1_000_000_000_000 then -1_000_000_000_000 else p - q - e

(* [M] is no number above the limit. *)
let[@def] above (v : int) = 100_000_000 < v

(* {1 Steps 6 and 7} *)

let[@def] well_depth (i : input) (w : int) (change : int) =
  let y = item i.yield w in let k = item i.known w in
  if change = -1_000_000_000_000 || y = -1_000_000_000_000 || k = -1_000_000_000_000 || y = 0 || k < i.part then -1_000_000_000_000
  else
    let v = R.r (Bigint.mul 1_000_000_000Z (Bigint.of_int change)) (Bigint.of_int y) in
    if Bigint.( < ) v (-10_000_000_000Z) || Bigint.( < ) 10_000_000_000Z v then -1_000_000_000_000 else whole v

let[@def] depth_series : year iarray @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun years w y ->
  match Vox_iarray.at years y with Some v -> item v.depth w | None -> -1_000_000_000_000

let[@def] net (i : input) (years : year iarray) (y : int) (w : int) = plus ((depth_series years) w) y (y + i.n)

(* How many net changes there are. *)
let[@def] nets (i : input) = if years i < i.n then 0 else years i - i.n + 1
