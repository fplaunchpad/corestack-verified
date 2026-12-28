(* The water and the drought of a farm: sections 3 to 6 of the rule. Definition, and also the code. All numbers are whole and without a bound.
   A month has a place from 1 to 12, July first. Lists of months or years begin with the first. *)
open Bigint

(* {1 Section 1} *)

(* -10^18 stands for a number that is missing. *)
let[@def] missing (u : unit) : t = -1_000_000_000_000_000_000Z
let[@def] is_missing (v : t) : bool = v = missing ()
(* The largest whole number that is at most a / b + 1/2, for b above 0. *)
let[@def] nearest (a : t) (b : t) : t = (2Z * a + b) / (2Z * b)
(* Water is counted in 10^-14 mm: this many of them are a unit, 10^-4 mm. *)
let[@def] fine (u : unit) : t = 10_000_000_000Z
let[@def] one_if (b : bool) : t = if b then 1Z else 0Z

(* {2 The crop year} *)

let[@def] calendar_month (place : t) : t = if place <= 6Z then place + 6Z else place - 6Z
let[@def] is_leap (year : t) : bool = (year mod 4Z = 0Z && year mod 100Z <> 0Z) || year mod 400Z = 0Z
let[@def] days_in (year : t) (month : t) : t =
  if month = 2Z then (if is_leap year then 29Z else 28Z)
  else if month = 4Z || month = 6Z || month = 9Z || month = 11Z then 30Z
  else 31Z
(* The days of the month at a place of crop year [y], and those of the whole crop year, which has the February of [y] + 1. *)
let[@def] month_days (y : t) (place : t) : t = days_in (if place <= 6Z then y else y + 1Z) (calendar_month place)
let[@def] year_days (y : t) : t = if is_leap (y + 1Z) then 366Z else 365Z

(* {1 Section 3, evapotranspiration corrected by how much is cropped} *)

(* 10^-10 mm a day for a cropping intensity of 1, by the month of the calendar. *)
let[@def] rate (month : t) : t =
  if month = 1Z then 2_019_969_684Z else if month = 2Z then 3_440_359_873Z else if month = 3Z then 5_680_578_163Z else if month = 4Z then 8_140_359_873Z
  else if month = 5Z then 10_160_608_479Z else if month = 6Z then 11_200_000_000Z else if month = 7Z then 10_980_030_316Z else if month = 8Z then 9_559_640_127Z
  else if month = 9Z then 7_319_421_837Z else if month = 10Z then 4_859_640_127Z else if month = 11Z then 2_839_391_521Z else 1_800_000_000Z

let[@def] corrected (x : t) (place : t) (aet : t) : t =
  if is_missing aet || is_missing x then missing () else aet * fine () + x * rate (calendar_month place)
(* The months from [place] on. *)
let[@def] rec corrected_all (x : t) (place : t) (aets : t list) : t list =
  match aets with [] -> [] | aet :: rest -> corrected x place aet :: corrected_all x (place + 1Z) rest

(* Water of the months that have it, in 10^-14 mm; the days of these months; how many they are. *)
let[@def] rec water_sum (y : t) (place : t) (l : t list) : t =
  match l with [] -> 0Z | w :: rest -> (if is_missing w then 0Z else w * month_days y place) + water_sum y (place + 1Z) rest
let[@def] rec days_sum (y : t) (place : t) (l : t list) : t =
  match l with [] -> 0Z | w :: rest -> (if is_missing w then 0Z else month_days y place) + days_sum y (place + 1Z) rest
let[@def] rec months_there (l : t list) : t = match l with [] -> 0Z | w :: rest -> one_if (not (is_missing w)) + months_there rest

type gaps = Skip | Empty | Scale
(* An exact number: [over] / [under]. *)
type fraction = { over : t; under : t }
let[@def] corrected_year (gaps : gaps) (y : t) (l : t list) : fraction =
  let nothing = { over = missing (); under = 1Z } in
  if months_there l = 0Z then nothing
  else match gaps with
    | Skip -> { over = water_sum y 1Z l; under = 1Z }
    | Empty -> if months_there l = 12Z then { over = water_sum y 1Z l; under = 1Z } else nothing
    | Scale -> { over = water_sum y 1Z l * year_days y; under = days_sum y 1Z l }

(* From 10^-14 mm to units. *)
let[@def] in_units (w : fraction) : t = if is_missing w.over then missing () else nearest w.over (w.under * fine ())
(* The rounded months, and behind them [tail]. *)
let[@def] rec months_in_units (l : t list) (tail : t list) : t list = match l with [] -> tail | w :: rest -> in_units { over = w; under = 1Z } :: months_in_units rest tail
let[@def] rec put_before (l : t list) (tail : t list) : t list = match l with [] -> tail | v :: rest -> v :: put_before rest tail

(* The months and the year in units, the number of months, and then the exact months and the exact year as a fraction, for section 4. *)
let[@def] corrected_figures (gaps : gaps) (y : t) (x : t) (aets : t list) : t list =
  let l = corrected_all x 1Z aets in
  let year = corrected_year gaps y l in
  months_in_units l (in_units year :: months_there l :: put_before l [ year.over; year.under ])

(* {1 Section 4, the moisture adequacy index} *)

type water = Raw | Only | Mixed
type decide = Exact | Rounded
type annual = Band | Corrected

(* In 10^-14 mm a day. *)
let[@def] water_of (water : water) (aet : t) (w : t) : t =
  let raw = if is_missing aet then missing () else aet * fine () in
  match water with Raw -> raw | Only -> w | Mixed -> if is_missing w then raw else w

(* The index of [water] / [demand], both above or at 0 and in one unit. Missing when one of them is, or the demand is 0. *)
let[@def] has_ratio (water : t) (demand : t) : bool = not (is_missing water) && not (is_missing demand) && demand <> 0Z
let[@def] index (water : t) (demand : t) : t =
  if not (has_ratio water demand) then missing () else if demand <= water then 10_000Z else nearest (10_000Z * water) demand
let[@def] class_of (decide : decide) (water : t) (demand : t) : t =
  if not (has_ratio water demand) then missing ()
  else match decide with
    | Exact -> if 4Z * water <= demand then 2Z else if 2Z * water <= demand then 1Z else 0Z
    | Rounded -> if index water demand <= 2_500Z then 2Z else if index water demand <= 5_000Z then 1Z else 0Z
let[@def] is_cut (water : t) (demand : t) : bool = has_ratio water demand && demand < water
let[@def] demand_of (pet : t) : t = if is_missing pet then missing () else pet * fine ()

(* The months stand as AET, PET and corrected AET, one month after the other. Index and class of each, and behind them [tail]. *)
let[@def] rec month_figures (water : water) (decide : decide) (l : t list) (tail : t list) : t list =
  match l with
  | aet :: pet :: w :: rest ->
    let v = water_of water aet w in index v (demand_of pet) :: class_of decide v (demand_of pet) :: month_figures water decide rest tail
  | _ -> tail
let[@def] rec months_cut (water : water) (l : t list) : t =
  match l with aet :: pet :: w :: rest -> one_if (is_cut (water_of water aet w) (demand_of pet)) + months_cut water rest | _ -> 0Z

(* The indices of the first [n] months: their sum, and how many are there. *)
let[@def] rec index_sum (water : water) (n : t) (l : t list) : t =
  if n <= 0Z then 0Z
  else match l with
    | aet :: pet :: w :: rest -> let m = index (water_of water aet w) (demand_of pet) in (if is_missing m then 0Z else m) + index_sum water (n - 1Z) rest
    | _ -> 0Z
let[@def] rec index_count (water : water) (n : t) (l : t list) : t =
  if n <= 0Z then 0Z
  else match l with
    | aet :: pet :: w :: rest -> one_if (not (is_missing (index (water_of water aet w) (demand_of pet)))) + index_count water (n - 1Z) rest
    | _ -> 0Z
let[@def] season_index (water : water) (l : t list) : t =
  if index_count water 4Z l = 0Z then missing () else nearest (index_sum water 4Z l) (index_count water 4Z l)

(* The corrected year is the number [over] / [under] of 10^-14 mm, and missing when this is -10^18. *)
let[@def] is_missing_fraction (w : fraction) : bool = w.over = missing () * w.under
let[@def] year_index (annual : annual) (aet_year : t) (pet_year : t) (w : fraction) : t =
  match annual with
  | Band -> index aet_year pet_year
  | Corrected -> if is_missing pet_year || is_missing_fraction w then missing () else index w.over (w.under * pet_year * fine ())

let[@def] index_figures (water : water) (decide : decide) (annual : annual) (aet_year : t) (pet_year : t) (w : fraction) (months : t list) : t list =
  month_figures water decide months [ season_index water months; year_index annual aet_year pet_year w; months_cut water months ]

(* {1 Sections 5 and 6, how often drought comes and how strong it is} *)

(* The four months of a year: how many are there, how many of them have class 0, 1 and 2, and the sum of their indices. *)
type year = { there : t; good : t; moderate : t; severe : t; sum : t }
let[@def] no_month (u : unit) : year = { there = 0Z; good = 0Z; moderate = 0Z; severe = 0Z; sum = 0Z }
let[@def] with_month (mai : t) (cls : t) (y : year) : year =
  if is_missing mai then y
  else { there = y.there + 1Z; good = y.good + one_if (cls = 0Z); moderate = y.moderate + one_if (cls = 1Z); severe = y.severe + one_if (cls = 2Z); sum = y.sum + mai }

type kind = Mode | Worst
(* Which years are asked for: those with this many dry months at least, or those of a type. *)
type drought = Dry_months of t | Typed of kind * t

(* The class that most months have, and among equals the largest; or the largest class. *)
let[@def] type_of (kind : kind) (y : year) : t =
  match kind with
  | Mode -> if y.good <= y.severe && y.moderate <= y.severe then 2Z else if y.good <= y.moderate then 1Z else 0Z
  | Worst -> if 1Z <= y.severe then 2Z else if 1Z <= y.moderate then 1Z else 0Z
let[@def] is_drought (drought : drought) (y : year) : bool =
  match drought with Dry_months dry -> dry <= y.moderate + y.severe | Typed (kind, cls) -> type_of kind y = cls

(* Over the years that count: how many they are, how many are drought years, and the sum of the means of these. The mean of 1 to 4 whole
   numbers is a whole number of twelfths, so this sum is exact in twelfths. *)
type totals = { years : t; droughts : t; twelfths : t }
let[@def] twelfths_of (y : year) : t =
  if y.there = 1Z then 12Z * y.sum else if y.there = 2Z then 6Z * y.sum else if y.there = 3Z then 4Z * y.sum else 3Z * y.sum
let[@def] with_year (need : t) (drought : drought) (y : year) (s : totals) : totals =
  if y.there < need then s
  else if is_drought drought y then { years = s.years + 1Z; droughts = s.droughts + 1Z; twelfths = s.twelfths + twelfths_of y }
  else { years = s.years + 1Z; droughts = s.droughts; twelfths = s.twelfths }
(* Index and class of July, August, September and October of one year after the other. *)
let[@def] rec totals_of (need : t) (drought : drought) (l : t list) : totals =
  match l with
  | m7 :: c7 :: m8 :: c8 :: m9 :: c9 :: m10 :: c10 :: rest ->
    with_year need drought (with_month m7 c7 (with_month m8 c8 (with_month m9 c9 (with_month m10 c10 (no_month ()))))) (totals_of need drought rest)
  | _ -> { years = 0Z; droughts = 0Z; twelfths = 0Z }

(* The word is 0 for [no data], 1 for [none] and 2 for [drought]. Then the years, the drought years, the return period and the intensity. *)
let[@def] drought_figures (need : t) (drought : drought) (l : t list) (tail : t list) : t list =
  let s = totals_of need drought l in
  if s.years = 0Z then 0Z :: 0Z :: 0Z :: missing () :: missing () :: tail
  else if s.droughts = 0Z then 1Z :: s.years :: 0Z :: missing () :: missing () :: tail
  else 2Z :: s.years :: s.droughts :: nearest (100Z * s.years) s.droughts :: nearest s.twelfths (12Z * s.droughts) :: tail
