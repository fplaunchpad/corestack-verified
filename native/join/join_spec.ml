(* From the land and the rain of a watershed to its water balance. Specification.

   Days are counted from 26 June 2017, day 0, so 1 July 2017 is day 5. Hydrological
   year [j] starts on 1 July of 2017 + j. It has three seasons, because crops hold
   other water in each: 0 from 1 July, 1 from 1 November, 2 from 1 March.

   Depths are in micrometres, areas in square centimetres, gradients in millionths.
   -1 is a missing value. *)

let[@def] cell (a : int iarray) (i : int) =
  if 0 <= i && i < Iarray.length a then
    let j : {i : int | 0 <= i && i < Iarray.length a} = i in
    let v : int = Iarray.Refined.get a j in
    v
  else -1

(* From place [i] on, every number lies between [low] and [high]. *)
let[@def] rec within (s : int iarray) (low : int) (high : int) (i : int) =
  if 0 <= i && i < Iarray.length s then
    low <= cell s i && cell s i <= high && within s low high (i + 1)
  else true
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length s then Iarray.length s - i else 0]

(* {1 Dates} *)

(* 1 July of year [j], for the years 2017 to 2098. The first leap day after day 0 is in year 2. *)
let[@def] july (j : int) =
  if 0 <= j && j <= 81 then 5 + 365 * j + Int.Refined.div (j + 1) 4 else 0

(* The first day of season [s] of year [j]. Season 3 is the next year. July to October
   have 123 days, and March to June 122. *)
let[@def] start (j : int) (s : int) =
  if j < 0 || j > 80 then 0
  else if s <= 0 then july j
  else if s = 1 then july j + 123
  else if s = 2 then july (j + 1) - 122
  else july (j + 1)

(* {1 Codes} *)

(* Classes of the land cover map: 1 built-up, 2 to 4 water in one, two or three
   seasons, 5 cropland before its season is known, 6 trees, 7 bare, 8 one crop in
   kharif, 9 one crop in another season, 10 two crops, 11 three crops, 12 shrub,
   13 plantation. 0 has no data.
   Covers of the runoff stage: 0 trees, 2 shrub, 3 bare, 4 crops, 5 built, 7 water.
   Land without a crop in a season counts as shrub. -1: no cover. *)
let[@def] cover (kind : int) (s : int) =
  if kind = 1 then 5
  else if 2 <= kind && kind <= 4 then 7
  else if kind = 5 || kind = 12 then 2
  else if kind = 6 || kind = 13 then 0
  else if kind = 7 then 3
  else if kind = 8 then (if s = 0 then 4 else 2)
  else if kind = 9 then (if s = 1 then 4 else 2)
  else if kind = 10 then (if s = 2 then 2 else 4)
  else if kind = 11 then 4
  else -1

(* Soil codes of HYSOGs250m to the groups A to D, 0 to 3. Codes 11 to 14 are soils with
   high ground water, taken as drained. Land without a code counts as D. *)
let[@def] group (soil : int) =
  if 1 <= soil && soil <= 4 then soil - 1
  else if 11 <= soil && soil <= 14 then soil - 11
  else if soil = 0 then 3
  else -1

(* Millionths to ten-thousandths, to the nearest. *)
let[@def] slope (gradient : int) =
  if 0 <= gradient && gradient <= 1_000_000_000 then Int.Refined.div (gradient + 50) 100 else -1

(* {1 Land}  The parts of a watershed with one class, soil and gradient. [area] has
   [years] numbers for each part, one after the other. *)
type terrain = {
  kind : int iarray;
  soil : int iarray;
  gradient : int iarray;
  area : int iarray;
  years : int;
  water_runs_off : bool;
}

(* Land without data is left out. *)
let[@def] area_of (l : terrain) (j : int) (i : int) =
  if cell l.kind i = 0 then 0
  else if 0 <= l.years && l.years <= 81 && 0 <= j && j < l.years && 0 <= i && i < 1_000_000
  then cell l.area (l.years * i + j)
  else -1

(* The land without data of year [j]. *)
let[@def] rec left_out (l : terrain) (j : int) (n : int) =
  if 0 < n then
    left_out l j (n - 1)
    + (if cell l.kind (n - 1) = 0 && 0 <= l.years && l.years <= 81 && 0 <= j && j < l.years && n <= 1_000_000
       then cell l.area (l.years * (n - 1) + j) else 0)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The list holds it for the years from [j] on. *)
let[@def] rec are_left_out (areas : int list) (l : terrain) (j : int) =
  match areas with
  | [] -> l.years <= j
  | a :: rest -> j < l.years && a = left_out l j (Iarray.length l.kind) && are_left_out rest l (j + 1)

(* What part [i] retains in season [s] on dry (0), average (1) or wet (2) ground. *)
let[@def] retained (l : terrain) (s : int) (column : int) (i : int) =
  let k : int = cell l.kind i in
  if k = 0 then 10_000_000
  else
    let c : int = cover k s in
    let g : int = group (cell l.soil i) in
    let m : int = slope (cell l.gradient i) in
    if Spec.known c g m then Spec.entry Table.ground l.water_runs_off c g m column else -1

(* From part [i] on, every class, soil code and gradient is a known one. *)
let[@def] rec known_land (l : terrain) (i : int) =
  if 0 <= i && i < Iarray.length l.kind then
    0 <= cell l.kind i && cell l.kind i <= 13 && 0 <= group (cell l.soil i)
    && 0 <= slope (cell l.gradient i) && known_land l (i + 1)
  else true
[@@decreases let i : int = i in
  if 0 <= i && i < Iarray.length l.kind then Iarray.length l.kind - i else 0]

(* What the water side takes: whole arrays, with -1 for missing rain and
   evapotranspiration and nothing else out of range. *)
let[@def] good_water (l : terrain) (rain : int iarray) (et : int iarray) =
  let n : int = Iarray.length l.kind in
  n <= 1_000_000 && 1 <= l.years && l.years <= 80 && Iarray.length l.soil = n
  && Iarray.length l.gradient = n && Iarray.length l.area = n * l.years
  && Iarray.length et <= 2_800 && Iarray.length rain <= 40_000
  && 14 * Iarray.length et + 5 <= Iarray.length rain
  && known_land l 0 && within l.area 0 2_000_000_000_000 0
  && within rain (-1) 2_000_000 0 && within et (-1) 1_000_000_000 0

(* {1 Runoff} *)

let[@def] rec land_area (l : terrain) (j : int) (n : int) =
  if 0 < n then land_area l j (n - 1) + area_of l j (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec volume (l : terrain) (j : int) (s : int) (column : int) (p : int) (n : int) =
  if 0 < n then
    volume l j s column p (n - 1)
    + Arith.times (Day.scs p (retained l s column (n - 1))) (area_of l j (n - 1))
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] column (w : Spec.wetness) =
  match w with Spec.Dry -> 0 | Spec.Average -> 1 | Spec.Wet -> 2

(* Runoff on day [d], with the land of season [s] of year [j]. The five days before
   it can lie in the season before. *)
let[@def] runoff_in (l : terrain) (n : int) (rain : int iarray) (j : int) (s : int) (d : int) =
  if Spec.at rain d < 0 || Spec.gaps rain d > 0 then -1
  else if land_area l j n <= 0 then -1
  else Arith.over (volume l j s (column (Spec.wetness (Spec.five rain d))) (Spec.at rain d) n)
      (land_area l j n)

(* The year that holds day [d], from year [j] on, for days from 1 July 2017. *)
let[@def] rec year_of (d : int) (j : int) : int =
  if 0 <= j && j < 80 && july (j + 1) <= d then year_of d (j + 1) else j
[@@decreases let j : int = j in if 0 <= j && j < 80 then 80 - j else 0]

let[@def] season_of (d : int) (j : int) =
  if d < start j 1 then 0 else if d < start j 2 then 1 else 2

let[@def] runoff (l : terrain) (n : int) (rain : int iarray) (d : int) =
  runoff_in l n rain (year_of d 0) (season_of d (year_of d 0)) d

(* Runoff on the days from [d] up to and without [e]. *)
let[@def] rec runoffs (l : terrain) (n : int) (rain : int iarray) (d : int) (e : int) : int list =
  if 0 <= d && d < e then runoff l n rain d :: runoffs l n rain (d + 1) e else []
[@@decreases let d : int = d in let e : int = e in if 0 <= d && d < e then e - d else 0]

(* {1 The balance}  It starts on 1 July 2017: its day [k] is day [k + 5]. The arrays
   [r] and [q] hold its rain and runoff from day [k] to day [m - 1]. *)

let[@def] rec holds_rain (r : int iarray) (rain : int iarray) (k : int) (m : int) =
  if 0 <= k && k < m then cell r k = Spec.at rain (k + 5) && holds_rain r rain (k + 1) m else true
[@@decreases let k : int = k in let m : int = m in if 0 <= k && k < m then m - k else 0]

let[@def] rec holds_runoff (q : int iarray) (l : terrain) (n : int) (rain : int iarray) (k : int) (m : int) =
  if 0 <= k && k < m then
    cell q k = runoff l n rain (k + 5) && holds_runoff q l n rain (k + 1) m
  else true
[@@decreases let k : int = k in let m : int = m in if 0 <= k && k < m then m - k else 0]

(* The balance of [f] fortnights, from no storage. *)
let[@def] fortnights (r : int iarray) (q : int iarray) (et : int iarray) (f : int) :
    Balance_spec.period list =
  if 0 <= f && f <= 2_800 then
    let n : Balance_spec.days = 14 * f in
    Balance_spec.periods r q et n 14 0 0 true 0
  else []
