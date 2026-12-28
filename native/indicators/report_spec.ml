(* What the figures of one watershed are: the inputs of the rule, what is refused, and every result. *)
open Values
open Tools

(* {1 Inputs}  Units, ranges and names as in section 2 of the rule. [missing] is -10^12.
   A year is a place from 0 to [n - 1], and year [y] of the rule is the place [y - 1]. *)

type input = {
  n : int; k : int;
  rain : int iarray; kharif : int iarray; runoff : int iarray; storage : int iarray; intensity : int iarray;
  one : int iarray; two : int iarray; three : int iarray; farmland : int;
  labels : int iarray iarray; spell : int iarray; onset : int iarray;
  ndvi : int iarray; season : int iarray;
  least : int; drop : int; crit : int; level : int; weeks : int; sure : int; peak : int; by : int; dates : int }

(* {1 The real values of each list}  All but the areas are within what the library adds up. *)

let water : {r : Means.small | r.low = 0 && r.high = 100_000_000} = let r = { low = 0; high = 100_000_000 } in ghost_ (Means.fits_def r); r
let change : {r : Means.small | r.low = -100_000_000 && r.high = 100_000_000} = let r = { low = -100_000_000; high = 100_000_000 } in ghost_ (Means.fits_def r); r
let crops : {r : Means.small | r.low = 0 && r.high = 30_000} = let r = { low = 0; high = 30_000 } in ghost_ (Means.fits_def r); r
let area : {r : range | r.low = 0 && r.high = 100_000_000_000_000} = { low = 0; high = 100_000_000_000_000 }
let spells : {r : Means.small | r.low = 0 && r.high = 53} = let r = { low = 0; high = 53 } in ghost_ (Means.fits_def r); r
let days : {r : Means.small | r.low = 301 && r.high = 1_231} = let r = { low = 301; high = 1_231 } in ghost_ (Means.fits_def r); r
let green : {r : Means.small | r.low = -1_000_000 && r.high = 1_000_000} = let r = { low = -1_000_000; high = 1_000_000 } in ghost_ (Means.fits_def r); r

(* Running totals of up to 100 years. *)
let totals : {r : Means.small | r.low = -10_000_000_000 && r.high = 10_000_000_000} = let r = { low = -10_000_000_000; high = 10_000_000_000 } in ghost_ (Means.fits_def r); r
let rains : {r : Ratios.ranges | r.top.low = 0 && r.top.high = 100_000_000 && r.bottom.low = 0 && r.bottom.high = 100_000_000} = { Ratios.top = water; bottom = water }

(* {1 What is refused} *)

let[@def] between (low : int) (high : int) (v : int) = low <= v && v <= high

(* A value at any place of a list. *)
let[@def] entry : range -> (int -> int -> bool) @ total stateless = fun r _ v -> v = missing || present r v

let[@def] list_of (r : range) (a : int iarray) (n : int) = Iarray.length a = n && Fill.every (entry r) a 0 n

let[@def] days_in (month : int) = match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 -> 31 | 4 | 6 | 9 | 11 -> 30 | 2 -> 28 | _ -> 0

let[@def] month_of (v : int) = Int.Refined.div v 100
let[@def] day_of (v : int) = Int.Refined.rem v 100

(* 100 x month + day, from March to December. *)
let[@def] is_day (v : int) =
  0 <= v && between 3 12 (month_of v) && between 1 (days_in (month_of v)) (day_of v)

let[@def] onset_entry : (int -> int -> bool) @ total stateless = fun _ v -> v = missing || is_day v

(* From 1 to [n], and at least the one before. *)
let[@def] season_entry : int -> (int iarray @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless =
  fun n season i v -> between 1 n v && (i = 0 || item season (i - 1) <= v)

let[@def] label_entry : (int -> int iarray -> bool) @ total stateless = fun _ l -> Iarray.length l <= 53

let[@def] good_arguments (i : input) =
  between 1 100 i.least && between 0 99 i.drop && between 0 1_000_000_000 i.crit && between 0 1 i.level && between 1 53 i.weeks
  && between 0 1 i.sure && between 0 1 i.peak && between 0 1 i.by && between 1 27 i.dates

let[@def] good_lists (i : input) =
  list_of water i.rain i.n && list_of water i.kharif i.n && list_of water i.runoff i.n && list_of change i.storage i.n
  && list_of crops i.intensity i.n && list_of area i.one i.n && list_of area i.two i.n && list_of area i.three i.n
  && list_of spells i.spell i.n && list_of green i.ndvi i.k

let[@def] valid (i : input) =
  between 1 100 i.n && between 0 260 i.k && good_arguments i && good_lists i
  && (i.farmland = missing || present area i.farmland)
  && Iarray.length i.labels = i.n && Fill.every label_entry i.labels 0 i.n
  && Iarray.length i.onset = i.n && Fill.every onset_entry i.onset 0 i.n
  && Iarray.length i.season = i.k && Fill.every ((season_entry i.n) i.season) i.season 0 i.k

(* {1 Pieces of the definition} *)

(* How many of the first [n] places pass a test. *)
let[@def] rec how_many (ok : (int -> bool) @ total) (n : int) =
  if 0 < n then how_many ok (n - 1) + (if ok (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The largest, or smallest, score of the first [n] places that lies in the range. [missing]
   when there is none. *)
let[@def] largest (r : range) (score : (int -> int) @ total) (n : int) =
  let b : int = Best.best { Best.largest = true; tie = Best.First; range = r } score score n in if b < 0 then missing else score b

(* {2 Rain in kharif}  Years in which both figures are present. *)

let[@def] both_present : int iarray @ immutable total -> (int iarray @ immutable total -> (int -> bool) @ total) @ total =
  fun kharif rain y -> Ratios.both rains kharif rain y

let[@def] is_kharif_share (kharif : int iarray) (rain : int iarray) (n : int) (least : int) (q : int) =
  if how_many ((both_present kharif) rain) n < least then q = missing
  else Ratios.is_share Rounding.Nearest Shares.Per_ten_thousand rains kharif rain 0 n missing q

(* {2 Land by number of crops}  The product goes up to 10^22 and the share to 10^20, so both
   are numbers without a bound. *)

module Land = struct
  open Bigint

  let[@def] of_farmland (sum : int) (count : int) (farmland : int) (q : t) =
    Exact.is_r (of_int 1_000_000 * of_int sum) (of_int count * of_int farmland) q
end

let[@def] is_land_share (a : int iarray) (n : int) (farmland : int) (least : int) (q : Bigint.t) =
  if Means.count area a 0 n < least || farmland = missing || farmland = 0 then Bigint.equal q (Bigint.of_int missing)
  else Land.of_farmland (Means.sum area a 0 n) (Means.count area a 0 n) farmland q

(* {2 Drought} *)

let[@def] is_class : (int -> int -> bool) @ total stateless = fun _ v -> between 0 3 v

(* The year has labels, and all are 0, 1, 2 or 3. *)
let[@def] known_year : int iarray iarray @ immutable total -> (int -> bool) @ total = fun labels y ->
  match Vox_iarray.at labels y with
  | Some l -> 0 < Iarray.length l && Fill.every is_class l 0 (Iarray.length l)
  | None -> false

(* The number of entries of the year that are [c]. *)
let[@def] weeks_of (labels : int iarray iarray) (c : int) (y : int) =
  match Vox_iarray.at labels y with Some l -> Mode.votes l c (Iarray.length l) | None -> 0

(* m, s and m + s of a known year, and -1 for any other. *)
let[@def] moderate : int iarray iarray @ immutable total -> (int -> int) @ total = fun labels y -> if known_year labels y then weeks_of labels 2 y else -1
let[@def] severe : int iarray iarray @ immutable total -> (int -> int) @ total = fun labels y -> if known_year labels y then weeks_of labels 3 y else -1
let[@def] dry_weeks : int iarray iarray @ immutable total -> (int -> int) @ total = fun labels y -> if known_year labels y then weeks_of labels 2 y + weeks_of labels 3 y else -1

let[@def] dry_year : int iarray iarray @ immutable total -> (int -> (int -> bool) @ total) @ total = fun labels weeks y ->
  known_year labels y && weeks <= weeks_of labels 2 y + weeks_of labels 3 y

let[@def] up_to_two (d : int) = if d < 2 then d else 2

let[@def] drought_category (labels : int iarray iarray) (n : int) (least : int) (weeks : int) (sure : int) =
  let d : int = how_many ((dry_year labels) weeks) n in
  let u : int = n - how_many (known_year labels) n in
  if how_many (known_year labels) n < least then missing
  else if sure = 1 && up_to_two (d + u) <> up_to_two d then missing
  else up_to_two d

let[@def] drought_weeks (labels : int iarray iarray) (n : int) (least : int) (peak : int) =
  if how_many (known_year labels) n < least then missing
  else if peak = 0 then largest spells (moderate labels) n + largest spells (severe labels) n
  else largest spells (dry_weeks labels) n

(* {2 Dry spells} *)

let[@def] is_spell_mean (a : int iarray) (n : int) (least : int) (q : int) =
  if Means.count spells a 0 n < least then q = missing
  else Rounding.rounds Rounding.Nearest (10_000 * Means.sum spells a 0 n) (Means.count spells a 0 n) q

let[@def] spell_max (a : int iarray) (n : int) (least : int) =
  if Means.count spells a 0 n < least then missing else largest spells (item a) n

(* {2 Onset} *)

(* Days of the year before the month. *)
let[@def] rec before (month : int) = if 1 < month then before (month - 1) + days_in (month - 1) else 0
[@@decreases let month : int = month in if 1 < month then month else 0]

(* The place in a year without 29 February, and 0 for a missing onset. *)
let[@def] day_number : int iarray @ immutable total -> (int -> int) @ total = fun onset y ->
  if item onset y = missing then 0 else before (month_of (item onset y)) + day_of (item onset y)

(* The year with the earliest or the latest onset, or -1. *)
let[@def] onset_year (last : bool) (onset : int iarray) (n : int) =
  Best.best { Best.largest = last; tie = Best.First; range = { low = 1; high = 365 } } (day_number onset) (day_number onset) n

let[@def] onset_present (onset : int iarray) (n : int) = Means.count days onset 0 n

let[@def] onset_range (onset : int iarray) (n : int) (least : int) =
  if onset_present onset n < least then missing
  else day_number onset (onset_year true onset n) - day_number onset (onset_year false onset n)

let[@def] onset_at (last : bool) (onset : int iarray) (n : int) (least : int) =
  if onset_present onset n < least then missing else item onset (onset_year last onset n)

(* {2 Lists that are made for a trend} *)

(* The change of storage from the first year to the end of the year at [y]. *)
let[@def] is_total : int iarray @ immutable total -> (int -> int -> bool) @ total stateless = fun storage y v ->
  v = Means.total change storage 0 (y + 1) missing

let[@def] ndvi_or_0 : int iarray @ immutable total -> (int -> int) @ total stateless = fun ndvi i -> if known green ndvi i then item ndvi i else 0
let[@def] ndvi_there : int iarray @ immutable total -> (int -> int) @ total stateless = fun ndvi i -> if known green ndvi i then 1 else 0

(* The sum and the number of the present values of a year of the rule. *)
let[@def] year_sum (i : input) (year : int) = By_key.sum (item i.season) (ndvi_or_0 i.ndvi) year i.k
let[@def] year_count (i : input) (year : int) = By_key.sum (item i.season) (ndvi_there i.ndvi) year i.k

(* The mean of the NDVI of the year at [y], with at least [dates] values. *)
let[@def] is_year_mean : input @ immutable total -> (int -> int -> bool) @ total stateless = fun i y v ->
  if 0 < year_count i (y + 1) && i.dates <= year_count i (y + 1) then
    Rounding.rounds Rounding.Nearest (year_sum i (y + 1)) (year_count i (y + 1)) v
  else v = missing

(* {1 Results}  In the units of section 6 of the rule. The last two are the lists on which the trends of
   groundwater and NDVI are taken when [level] or [by] is 1. *)

type report = {
  rain_mean : int; runoff_mean : int; storage_mean : int; intensity_mean : int;
  rain_trend : int; intensity_trend : int; ground_trend : int; ndvi_trend : int;
  intensity_slope : int; ndvi_slope : int; kharif_share : int;
  one_share : Bigint.t; two_share : Bigint.t; three_share : Bigint.t;
  drought_category : int; drought_weeks : int; spell_mean : int; spell_max : int;
  onset_range : int; onset_first : int; onset_last : int; ndvi_mean : int;
  running : int iarray; yearly : int iarray }

let[@def] right_means (i : input) (r : report) =
  Means.is_mean Rounding.Nearest water i.rain 0 i.n i.least missing r.rain_mean
  && Means.is_mean Rounding.Nearest water i.runoff 0 i.n i.least missing r.runoff_mean
  && Means.is_mean Rounding.Nearest change i.storage 0 i.n i.least missing r.storage_mean
  && Means.is_mean Rounding.Nearest crops i.intensity 0 i.n i.least missing r.intensity_mean
  && Means.is_mean Rounding.Nearest green i.ndvi 0 i.k 1 missing r.ndvi_mean

let[@def] right_trends (i : input) (r : report) =
  r.rain_trend = trend water i.rain i.n i.crit
  && (if i.n <= i.drop then r.intensity_trend = missing && r.intensity_slope = missing
      else r.intensity_trend = trend crops i.intensity (i.n - i.drop) i.crit && is_slope crops i.intensity (i.n - i.drop) r.intensity_slope)
  && Iarray.length r.running = i.n && Fill.every (is_total i.storage) r.running 0 i.n
  && r.ground_trend = (if i.level = 0 then trend change i.storage i.n i.crit else trend totals r.running i.n i.crit)

let[@def] right_ndvi (i : input) (r : report) =
  Iarray.length r.yearly = i.n && Fill.every (is_year_mean i) r.yearly 0 i.n
  && (if i.by = 0 then r.ndvi_trend = trend green i.ndvi i.k i.crit && is_slope green i.ndvi i.k r.ndvi_slope
      else r.ndvi_trend = trend green r.yearly i.n i.crit && is_slope green r.yearly i.n r.ndvi_slope)

let[@def] right_shares (i : input) (r : report) =
  is_kharif_share i.kharif i.rain i.n i.least r.kharif_share
  && is_land_share i.one i.n i.farmland i.least r.one_share
  && is_land_share i.two i.n i.farmland i.least r.two_share
  && is_land_share i.three i.n i.farmland i.least r.three_share

let[@def] right_season (i : input) (r : report) =
  r.drought_category = drought_category i.labels i.n i.least i.weeks i.sure
  && r.drought_weeks = drought_weeks i.labels i.n i.least i.peak
  && is_spell_mean i.spell i.n i.least r.spell_mean
  && r.spell_max = spell_max i.spell i.n i.least
  && r.onset_range = onset_range i.onset i.n i.least
  && r.onset_first = onset_at false i.onset i.n i.least
  && r.onset_last = onset_at true i.onset i.n i.least

let[@def] right (i : input) (r : report) =
  right_means i r && right_trends i r && right_ndvi i r && right_shares i r && right_season i r
