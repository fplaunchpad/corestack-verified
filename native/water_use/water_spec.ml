(* Water use and drought of a pixel over its crop years. Definition only, in the order of rule_2.md.

   Months are counted from 0 here: place 0 is July and place 11 June. In the lists of 14 months, place 0
   is June before, and place k + 1 is place k of the crop year. *)
open Values

(* Stands for a missing value. *)
let gone : {v : int | v = -1_000_000_000_000} = -1_000_000_000_000

type row = int iarray

type year = {
  aet : row; pet : row;                               (* 12 months *)
  ndvi : row; sun : row; warm : row; cold : row; damp : row; press : row;   (* 14 months *)
  kind : int }

(* [plain] is the argument "land" of the rule, which is a word of OCaml. *)
type arguments = {
  again : int; plain : int; months : int; least : int; season : int list; limit : int; dry : int; need : int; blank : int }

(* [first] is the calendar year of the first July. *)
type input = { first : int; given : arguments; years : year list }

(* {1 What is accepted} *)

let[@def] from_to : int -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun low high _ v ->
  v = gone || (low <= v && v <= high)

let[@def] row_good (n : int) (low : int) (high : int) (a : row) =
  Iarray.length a = n && Fill.every ((from_to low) high) a 0 n

let[@def] year_good (y : year) =
  row_good 12 0 100_000 y.aet && row_good 12 0 100_000 y.pet
  && row_good 14 (-1_000_000) 1_000_000 y.ndvi && row_good 14 (-100_000) 2_000_000 y.sun
  && row_good 14 180_000 340_000 y.warm && row_good 14 180_000 340_000 y.cold
  && row_good 14 0 10_000_000 y.damp && row_good 14 40_000 110_000 y.press
  && (y.kind = gone || (0 <= y.kind && y.kind <= 255))

let[@def] rec years_good (l : year list) = match l with [] -> true | y :: later -> year_good y && years_good later

let[@def] rec has (m : int) (l : int list) = match l with [] -> false | n :: later -> m = n || has m later

(* Calendar months, none twice. *)
let[@def] rec season_good (l : int list) =
  match l with [] -> true | m :: later -> 1 <= m && m <= 12 && not (has m later) && season_good later

(* The length, or [most] + 1 when it is more. *)
let[@def] rec size (l : int list) (most : int) = match l with [] -> 0 | _ :: later -> if most <= 0 then 1 else 1 + size later (most - 1)
let[@def] rec size_of_years (l : year list) (most : int) = match l with [] -> 0 | _ :: later -> if most <= 0 then 1 else 1 + size_of_years later (most - 1)

let[@def] arguments_good (a : arguments) =
  (a.again = 0 || a.again = 1) && (a.plain = 0 || a.plain = 1) && 1 <= a.months && a.months <= 12 && 1 <= a.least && a.least <= 12
  && 1 <= size a.season 12 && size a.season 12 <= 12 && season_good a.season && 0 <= a.limit && a.limit <= 1_000_000_000
  && 1 <= a.dry && a.dry <= size a.season 12 && 1 <= a.need && a.need <= size a.season 12 && (a.blank = 0 || a.blank = 1)

let[@def] valid (i : input) =
  1900 <= i.first && i.first <= 2100 && arguments_good i.given && 1 <= size_of_years i.years 100 && size_of_years i.years 100 <= 100 && years_good i.years

(* {1 The tools} *)

(* R (a, b): the nearest whole number to a / b, a half up. *)
let[@def] round (a : int) (b : int) = if 0 < b && b <= 2_000_000_000_000_000_000 then Rounding.divide Rounding.Nearest a b else 0

(* The value at place [k] of [n] after the fill. *)
let[@def] filled (f : (int -> int) @ total) (n : int) (k : int) =
  if f k <> gone then f k
  else
    let before = if 0 < k then f (k - 1) else gone in
    let after = if k < n - 1 then f (k + 1) else gone in
    let s = (if before <> gone then before else 0) + (if after <> gone then after else 0) in
    let c = (if before <> gone then 1 else 0) + (if after <> gone then 1 else 0) in
    if c = 0 then gone else round s c

(* Every value that is not missing is in this range, and [gone] is not. *)
let[@def] a_value () = { low = 0; high = 1_000_000_000_000 }

let[@def] is_annual_mean (least : int) (a : row) (q : int) = Means.is_mean Rounding.Nearest (a_value ()) a 0 12 least gone q

let[@def] leap (year : int) = Int.Refined.rem year 4 = 0 && (Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)

(* July, August, ..., June. February is that of the next calendar year. *)
let[@def] days (year : int) (k : int) =
  if k = 0 then 31 else if k = 1 then 31 else if k = 2 then 30 else if k = 3 then 31 else if k = 4 then 30 else if k = 5 then 31
  else if k = 6 then 31 else if k = 7 then (if leap (year + 1) then 29 else 28) else if k = 8 then 31 else if k = 9 then 30 else if k = 10 then 31 else 30

let[@def] over_days (rate : int) (d : int) = if d = 31 then 31 * rate else if d = 30 then 30 * rate else if d = 29 then 29 * rate else 28 * rate

(* The first [k] months. *)
let[@def] rec sum_of_days (year : int) (a : row) (k : int) =
  if 0 < k then sum_of_days year a (k - 1) + over_days (item a (k - 1)) (days year (k - 1)) else 0
[@@decreases let k : int = k in if 0 < k then k else 0]

let[@def] annual_total (year : int) (months : int) (a : row) =
  let c = Means.count (a_value ()) a 0 12 in
  if c = 12 then sum_of_days year a 12 else if c < months then gone else round (365 * Means.sum (a_value ()) a 0 12) c

(* {1 One year} *)

let[@def] of_class (kind : int) : Light.land_class =
  if kind = 1 then { e = 962; tlow = -800; thigh = 831; vlow = 650; vhigh = 4600 }
  else if kind = 2 then { e = 1268; tlow = -800; thigh = 909; vlow = 800; vhigh = 3100 }
  else if kind = 3 then { e = 1086; tlow = -800; thigh = 1044; vlow = 650; vhigh = 2300 }
  else if kind = 4 then { e = 1165; tlow = -600; thigh = 994; vlow = 650; vhigh = 1650 }
  else if kind = 5 then { e = 1051; tlow = -700; thigh = 950; vlow = 650; vhigh = 2400 }
  else if kind = 6 then { e = 1281; tlow = -800; thigh = 861; vlow = 650; vhigh = 4700 }
  else if kind = 7 then { e = 841; tlow = -800; thigh = 880; vlow = 650; vhigh = 4800 }
  else if kind = 8 then { e = 1239; tlow = -800; thigh = 1139; vlow = 650; vhigh = 3200 }
  else if kind = 9 then { e = 1206; tlow = -800; thigh = 1139; vlow = 650; vhigh = 3100 }
  else if kind = 12 || kind = 14 then { e = 1044; tlow = -800; thigh = 1202; vlow = 650; vhigh = 4300 }
  else { e = 860; tlow = -800; thigh = 1202; vlow = 650; vhigh = 5300 }

let[@def] with_plants (kind : int) = (1 <= kind && kind <= 10) || kind = 12 || kind = 14

let[@def] has_parameters (plain : int) (kind : int) = kind <> gone && (plain = 0 || with_plants kind)

(* The NDVI at one of the 14 places, filled once. *)
let[@def] greenness (y : year) (k : int) = filled (item y.ndvi) 14 k

let[@def] has_growth (plain : int) (y : year) (k : int) =
  greenness y k <> gone && item y.sun k <> gone && item y.warm k <> gone && item y.cold k <> gone && item y.damp k <> gone && item y.press k <> gone
  && has_parameters plain y.kind

(* [g] is a growth of the month at one of the 14 places, within 1 of the real number of the rule. *)
let[@def] is_growth (plain : int) (y : year) (k : int) (g : int) =
  if has_growth plain y k then
    0 <= g && g <= 99_610_560
    && Light.is_close (item y.sun k) (greenness y k) (item y.warm k) (item y.cold k) (item y.damp k) (item y.press k) (of_class y.kind) g
  else g = gone

(* The first [k] places of [g]. *)
let[@def] rec are_growths (plain : int) (y : year) (g : row) (k : int) =
  if 0 < k then is_growth plain y (k - 1) (item g (k - 1)) && are_growths plain y g (k - 1) else true
[@@decreases let k : int = k in if 0 < k then k else 0]

(* From here on a month is a place of the crop year, and [g] has the growth of the 14 months before the fill. *)
let[@def] gpp : int -> (row -> (int -> int) @ total stateless) @ total stateless = fun again g k ->
  if again = 1 then filled (item g) 14 (k + 1) else item g (k + 1)

let[@def] mai_before : year -> (int -> int) @ total stateless = fun y k ->
  if item y.aet k = gone || item y.pet k = gone || item y.pet k = 0 then gone else round (1_000_000 * item y.aet k) (item y.pet k)

let[@def] mai : int -> (year -> (int -> int) @ total stateless) @ total stateless = fun again y k ->
  if again = 1 then filled (mai_before y) 12 k else (mai_before y) k

let[@def] rwdi : int -> (year -> (int -> int) @ total stateless) @ total stateless = fun again y k ->
  let m = ((mai again) y) k in
  if m = gone then gone else if 1_000_000 < m then 0 else 1_000_000 - m

let[@def] wue_before : int -> (year -> (row -> (int -> int) @ total stateless) @ total stateless) @ total stateless = fun again y g k ->
  if ((gpp again) g) k = gone || item y.aet k = gone || item y.aet k = 0 then gone else round (1000 * ((gpp again) g) k) (item y.aet k)

let[@def] wue : int -> (year -> (row -> (int -> int) @ total stateless) @ total stateless) @ total stateless = fun again y g k ->
  if again = 1 then filled (((wue_before again) y) g) 12 k else (((wue_before again) y) g) k

type year_result = {
  aet_total : int; pet_total : int;
  g14 : row;                                          (* the growth of the 14 months, before the fill *)
  gpp12 : row; mai12 : row; rwdi12 : row; wue12 : row;
  gpp_mean : int; mai_mean : int; rwdi_mean : int; wue_mean : int }

(* The first [k] places of the row are those of [f]. *)
let[@def] rec agrees (f : (int -> int) @ total) (a : row) (k : int) = if 0 < k then item a (k - 1) = f (k - 1) && agrees f a (k - 1) else true
[@@decreases let k : int = k in if 0 < k then k else 0]

let[@def] row_of (f : (int -> int) @ total) (a : row) = Iarray.length a = 12 && agrees f a 12

let[@def] is_year (a : arguments) (year : int) (y : year) (r : year_result) =
  r.aet_total = annual_total year a.months y.aet && r.pet_total = annual_total year a.months y.pet
  && Iarray.length r.g14 = 14 && are_growths a.plain y r.g14 14
  && row_of ((gpp a.again) r.g14) r.gpp12 && row_of ((mai a.again) y) r.mai12 && row_of ((rwdi a.again) y) r.rwdi12
  && row_of (((wue a.again) y) r.g14) r.wue12
  && is_annual_mean a.least r.gpp12 r.gpp_mean && is_annual_mean a.least r.mai12 r.mai_mean
  && is_annual_mean a.least r.rwdi12 r.rwdi_mean && is_annual_mean a.least r.wue12 r.wue_mean

let[@def] rec are_years (a : arguments) (year : int) (l : year list) (r : year_result list) =
  match l, r with
  | [], [] -> true
  | y :: later, s :: rest -> is_year a year y s && are_years a (year + 1) later rest
  | _ -> false

(* {1 All years} *)

(* The place of a calendar month, from 0. *)
let[@def] place (month : int) = let r = Int.Refined.rem (month - 7) 12 in if r < 0 then r + 12 else r

(* The months of the season with a value, those at or below the limit, and the sum of the values. *)
let[@def] rec seen (f : (int -> int) @ total) (l : int list) =
  match l with [] -> 0 | m :: later -> (if f (place m) <> gone then 1 else 0) + seen f later
let[@def] rec dry_months (f : (int -> int) @ total) (limit : int) (l : int list) =
  match l with [] -> 0 | m :: later -> (if f (place m) <> gone && f (place m) <= limit then 1 else 0) + dry_months f limit later
let[@def] rec sum_present (f : (int -> int) @ total) (l : int list) =
  match l with [] -> 0 | m :: later -> (if f (place m) <> gone then f (place m) else 0) + sum_present f later

type state = Unknown | No_drought | Drought of int

let[@def] state (a : arguments) (y : year) =
  let f = (mai a.again) y in
  let c = seen f a.season in
  if c < a.need then Unknown else if a.dry <= dry_months f a.limit a.season then Drought (round (sum_present f a.season) c) else No_drought

let[@def] rec droughts (a : arguments) (l : year list) =
  match l with [] -> 0 | y :: later -> (match state a y with Drought _ -> 1 | _ -> 0) + droughts a later
let[@def] rec counted (a : arguments) (l : year list) =
  match l with [] -> 0 | y :: later -> (match state a y with Unknown -> a.blank | _ -> 1) + counted a later
let[@def] rec strength (a : arguments) (l : year list) =
  match l with [] -> 0 | y :: later -> (match state a y with Drought m -> m | _ -> 0) + strength a later

let[@def] period (a : arguments) (l : year list) = if droughts a l = 0 then gone else round (1000 * counted a l) (droughts a l)
let[@def] intensity (a : arguments) (l : year list) = if droughts a l = 0 then gone else round (strength a l) (droughts a l)

(* {1 The answer} *)

type answer = { all : year_result list; return_period : int; drought_intensity : int }

(* Nothing stands for a refusal. *)
let[@def] is_answer (i : input) (r : answer option) =
  match r with
  | None -> not (valid i)
  | Some r -> valid i && are_years i.given i.first i.years r.all && r.return_period = period i.given i.years && r.drought_intensity = intensity i.given i.years
