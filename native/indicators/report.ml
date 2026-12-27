(* All figures of one watershed. Where the definition is a function that is quick to run, the code
   runs it. The means, the shares, the lists and the slopes have code of their own. *)
open Values
open Tools
open Report_spec
open Bounds

let (kharif_share_of @ total) (kharif : int iarray) (rain : int iarray) (n : years) (least : int) : {q : int | is_kharif_share kharif rain n least q} =
  if how_many ((both_present kharif) rain) n < least then begin
    ghost_ (is_kharif_share_def kharif rain n least missing); missing
  end else begin
    ghost_ (Rounding.Exact.covers_def rains.top.high n (Shares.most Shares.Per_ten_thousand));
    let q = Ratios.share_of Rounding.Nearest Shares.Per_ten_thousand rains kharif rain 0 n missing in
    ghost_ (is_kharif_share_def kharif rain n least q); q
  end

module Land_code = struct
  open Bigint

  let (divide @ total) (sum : int) (count : {c : int | of_int 0 < of_int c}) (farmland : {f : int | of_int 0 < of_int f}) :
      {q : t | Land.of_farmland sum count farmland q} =
    ghost_ (Sorted.Order.times (of_int 0) (of_int count) (of_int farmland));
    let q = Exact.r_of (of_int 1_000_000 * of_int sum) (of_int count * of_int farmland) in
    ghost_ (Land.of_farmland_def sum count farmland q); q
end

let (land_share_of @ total) (a : int iarray) (n : years) (farmland : {f : int | f = missing || 0 <= f}) (least : {l : int | 1 <= l}) :
    {q : Bigint.t | is_land_share a n farmland least q} =
  let count = Means.count area a 0 n in
  if count < least || farmland = missing || farmland = 0 then begin
    let q = Bigint.of_int missing in ghost_ (is_land_share_def a n farmland least q); q
  end else begin
    let q = Land_code.divide (Means.sum area a 0 n) count farmland in
    ghost_ (is_land_share_def a n farmland least q); q
  end

let (spell_mean_of @ total) (a : int iarray) (n : years) (least : {l : int | 1 <= l}) : {q : int | is_spell_mean a n least q} =
  let #{ Means.n = count; s } = Means.tally spells a 0 n in
  ghost_ (Means.ranges spells a 0 n; Rounding.Exact.covers_def spells.high n 5_300; Means.sum_at_most spells a 0 n n 5_300; Means.sum_at_least_0 spells a 0 n);
  if count < least then begin ghost_ (is_spell_mean_def a n least missing); missing end
  else begin
    let q = Rounding.divide Rounding.Nearest (10_000 * s) count in
    ghost_ (is_spell_mean_def a n least q); q
  end

(* The running total of every year. *)
let (running_of @ total) (storage : int iarray) (n : {n : years | Iarray.length storage = n}) :
    {t : int iarray | Iarray.length t = n && Fill.every (is_total storage) t 0 n} =
  Fill.tabulate (is_total storage) n (fun y ->
    let v = Means.total_of change storage 0 (y + 1) missing in ghost_ (is_total_def storage y v); v) storage

let (year_mean_of @ total) (i : {i : input | 0 <= i.k && i.k <= 260}) (y : int) : {v : int | (is_year_mean i) y v} =
  let count = year_count i (y + 1) in
  ghost_ (year_range i (y + 1) i.k; year_count_def i (y + 1));
  if 0 < count && i.dates <= count then begin
    let v = Rounding.divide Rounding.Nearest (year_sum i (y + 1)) count in ghost_ (is_year_mean_def i y v); v
  end else begin ghost_ (is_year_mean_def i y missing); missing end

(* [t] gives an array of the wanted length. *)
let (yearly_of @ total) (i : {i : input | 0 <= i.k && i.k <= 260}) (n : years) (t : {t : int iarray | Iarray.length t = n}) :
    {t : int iarray | Iarray.length t = n && Fill.every (is_year_mean i) t 0 n} =
  Fill.tabulate (is_year_mean i) n (fun y -> year_mean_of i y) t

(* {1 The report} *)

type line = { trend : int; slope : int }

let (line_of @ total) (top : Slope.top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : Slope.length) (crit : int) :
    {l : line | l.trend = trend r a n crit && is_slope r a n l.slope} =
  { trend = trend r a n crit; slope = Slope.slope_of top r a n }

let (intensity_of @ total) (i : {i : input | 1 <= i.n && i.n <= 100 && 0 <= i.drop}) :
    {l : line | if i.n <= i.drop then l.trend = missing && l.slope = missing
      else l.trend = trend crops i.intensity (i.n - i.drop) i.crit && is_slope crops i.intensity (i.n - i.drop) l.slope} =
  if i.n <= i.drop then { trend = missing; slope = missing } else line_of 30_000 crops i.intensity (i.n - i.drop) i.crit

(* [None] when the input is refused, and otherwise every figure of the rule. *)
let (report @ total) (i : input) : {r : report option | match r with None -> not (valid i) | Some r -> valid i && right i r} =
  if not (valid i) then None
  else begin
    ghost_ (valid_def i; between_def 1 100 i.n; between_def 0 260 i.k; good_arguments_def i; good_lists_def i;
      between_def 1 100 i.least; between_def 0 99 i.drop; present_def area i.farmland;
      list_of_def water i.rain i.n; list_of_def change i.storage i.n);
    let intensity = intensity_of i in
    let running = running_of i.storage i.n in
    let yearly = yearly_of i i.n i.rain in
    let ndvi = if i.by = 0 then line_of 1_000_000 green i.ndvi i.k i.crit else line_of 1_000_000 green yearly i.n i.crit in
    let r = {
      rain_mean = Means.mean_of Rounding.Nearest water i.rain 0 i.n i.least missing;
      runoff_mean = Means.mean_of Rounding.Nearest water i.runoff 0 i.n i.least missing;
      storage_mean = Means.mean_of Rounding.Nearest change i.storage 0 i.n i.least missing;
      intensity_mean = Means.mean_of Rounding.Nearest crops i.intensity 0 i.n i.least missing;
      rain_trend = trend water i.rain i.n i.crit;
      intensity_trend = intensity.trend; intensity_slope = intensity.slope;
      ground_trend = (if i.level = 0 then trend change i.storage i.n i.crit else trend totals running i.n i.crit);
      ndvi_trend = ndvi.trend; ndvi_slope = ndvi.slope;
      kharif_share = kharif_share_of i.kharif i.rain i.n i.least;
      one_share = land_share_of i.one i.n i.farmland i.least;
      two_share = land_share_of i.two i.n i.farmland i.least;
      three_share = land_share_of i.three i.n i.farmland i.least;
      drought_category = drought_category i.labels i.n i.least i.weeks i.sure;
      drought_weeks = drought_weeks i.labels i.n i.least i.peak;
      spell_mean = spell_mean_of i.spell i.n i.least; spell_max = spell_max i.spell i.n i.least;
      onset_range = onset_range i.onset i.n i.least;
      onset_first = onset_at false i.onset i.n i.least; onset_last = onset_at true i.onset i.n i.least;
      ndvi_mean = Means.mean_of Rounding.Nearest green i.ndvi 0 i.k 1 missing;
      running; yearly } in
    ghost_ (right_def i r; right_means_def i r; right_trends_def i r; right_ndvi_def i r; right_shares_def i r; right_season_def i r);
    Some r
  end
