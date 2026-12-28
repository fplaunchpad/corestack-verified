(* The input that is accepted and every figure of the report, said a second time as in [plain.ml]: by the
   values of the input, with the numbers of the rule written out. Only the names of the fields are shared
   with [report_spec.ml]. [Plain_input.same_input], [Plain_whole.same_report] and [Plain_whole.only_report] prove
   the link. *)
open Values
open Plain

type input = Report_spec.input
type report = Report_spec.report

(* {1 What is accepted} *)

let[@def] fits (low : int) (high : int) (v : int) = v = -1_000_000_000_000 || (low <= v && v <= high)

(* The days from 1 March to 31 December. *)
let[@def] is_date (v : int) =
  v = -1_000_000_000_000 || (301 <= v && v <= 331) || (401 <= v && v <= 430) || (501 <= v && v <= 531) || (601 <= v && v <= 630) || (701 <= v && v <= 731)
  || (801 <= v && v <= 831) || (901 <= v && v <= 930) || (1001 <= v && v <= 1031) || (1101 <= v && v <= 1130) || (1201 <= v && v <= 1231)

let[@def] good_year : input @ immutable total -> (int -> bool) @ total stateless = fun i y ->
  fits 0 100_000_000 (item i.rain y) && fits 0 100_000_000 (item i.kharif y) && fits 0 100_000_000 (item i.runoff y)
  && fits (-100_000_000) 100_000_000 (item i.storage y) && fits 0 30_000 (item i.intensity y)
  && fits 0 100_000_000_000_000 (item i.one y) && fits 0 100_000_000_000_000 (item i.two y) && fits 0 100_000_000_000_000 (item i.three y)
  && fits 0 53 (item i.spell y) && is_date (item i.onset y)
  && (match Vox_iarray.at i.labels y with Some l -> Iarray.length l < 54 | None -> false)

let[@def] good_date : input @ immutable total -> (int -> bool) @ total stateless = fun i d ->
  fits (-1_000_000) 1_000_000 (item i.ndvi d) && 0 < item i.season d && item i.season d <= i.n && (d = 0 || not (item i.season d < item i.season (d - 1)))

let[@def] good_lengths (i : input) =
  Iarray.length i.rain = i.n && Iarray.length i.kharif = i.n && Iarray.length i.runoff = i.n && Iarray.length i.storage = i.n && Iarray.length i.intensity = i.n
  && Iarray.length i.one = i.n && Iarray.length i.two = i.n && Iarray.length i.three = i.n && Iarray.length i.spell = i.n && Iarray.length i.onset = i.n
  && Iarray.length i.labels = i.n && Iarray.length i.ndvi = i.k && Iarray.length i.season = i.k

let[@def] good_numbers (i : input) =
  0 < i.n && i.n < 101 && 0 <= i.k && i.k < 261 && fits 0 100_000_000_000_000 i.farmland
  && 0 < i.least && i.least < 101 && 0 <= i.drop && i.drop < 100 && 0 <= i.crit && i.crit < 1_000_000_001 && (i.level = 0 || i.level = 1)
  && 0 < i.weeks && i.weeks < 54 && (i.sure = 0 || i.sure = 1) && (i.peak = 0 || i.peak = 1) && (i.by = 0 || i.by = 1) && 0 < i.dates && i.dates < 28

(* All years and all dates are good. *)
let[@def] accepted (i : input) =
  good_numbers i && good_lengths i && Bigint.equal (number (good_year i) 0 i.n) (Bigint.of_int i.n) && Bigint.equal (number (good_date i) 0 i.k) (Bigint.of_int i.k)

(* {1 Means and shares} *)

(* [q] is [unit] x [sum] / [whole] rounded, and missing when fewer than [least] values are there or there is no whole. *)
let[@def] is_quotient (unit : Bigint.t) (sum : Bigint.t) (whole : Bigint.t) (count : Bigint.t) (least : int) (q : Bigint.t) =
  if Bigint.( <= ) (Bigint.of_int least) count && Bigint.( < ) 0Z whole then Exactly.rounds unit sum whole q else Bigint.equal q (-1_000_000_000_000Z)

let[@def] is_mean (unit : Bigint.t) (a : int iarray) (n : int) (least : int) (q : int) =
  is_quotient unit (add (here a) (item a) 0 n) (number (here a) 0 n) (number (here a) 0 n) least (Bigint.of_int q)

let[@def] is_land (a : int iarray) (n : int) (farmland : int) (least : int) (q : Bigint.t) =
  is_quotient 1_000_000Z (add (here a) (item a) 0 n) (Bigint.mul (number (here a) 0 n) (Bigint.of_int farmland)) (number (here a) 0 n) least q

let[@def] is_kharif (i : input) (q : int) =
  is_quotient 10_000Z (add ((both i.kharif) i.rain) (item i.kharif) 0 i.n) (add ((both i.kharif) i.rain) (item i.rain) 0 i.n) (number ((both i.kharif) i.rain) 0 i.n) i.least (Bigint.of_int q)

(* The mean of NDVI of the year [y + 1]. *)
let[@def] is_yearly : input @ immutable total -> (int -> int -> bool) @ total stateless = fun i y q ->
  is_quotient 1Z (add (((in_year i.season) i.ndvi) (y + 1)) (item i.ndvi) 0 i.k) (number (((in_year i.season) i.ndvi) (y + 1)) 0 i.k)
    (number (((in_year i.season) i.ndvi) (y + 1)) 0 i.k) i.dates (Bigint.of_int q)

(* {1 Drought} *)

let[@def] is_code : int iarray @ immutable total -> (int -> (int -> bool) @ total stateless) @ total stateless = fun l c k -> item l k = c
let[@def] is_dry : int iarray @ immutable total -> (int -> bool) @ total stateless = fun l k -> item l k = 2 || item l k = 3
let[@def] is_strange : int iarray @ immutable total -> (int -> bool) @ total stateless = fun l k -> item l k < 0 || 3 < item l k

let[@def] whole_year (l : int iarray) = Iarray.length l <> 0 && Bigint.equal (number (is_strange l) 0 (Iarray.length l)) 0Z

let[@def] labelled : int iarray iarray @ immutable total -> (int -> bool) @ total stateless = fun labels y ->
  match Vox_iarray.at labels y with Some l -> whole_year l | None -> false

(* The weeks of a labelled year with the code [c], and with 2 or 3. *)
let[@def] code_weeks (labels : int iarray iarray) (c : int) (y : int) = match Vox_iarray.at labels y with Some l -> number ((is_code l) c) 0 (Iarray.length l) | None -> 0Z
let[@def] bad_weeks (labels : int iarray iarray) (y : int) = match Vox_iarray.at labels y with Some l -> number (is_dry l) 0 (Iarray.length l) | None -> 0Z

let[@def] in_drought : int iarray iarray @ immutable total -> (int -> (int -> bool) @ total stateless) @ total stateless = fun labels weeks y ->
  (labelled labels) y && Bigint.( >= ) (bad_weeks labels y) (Bigint.of_int weeks)

(* Two drought years decide. With fewer, any year that is not labelled leaves it open. *)
let[@def] category (labels : int iarray iarray) (n : int) (least : int) (weeks : int) (sure : int) =
  let droughts = number ((in_drought labels) weeks) 0 n in
  if Bigint.( < ) (number (labelled labels) 0 n) (Bigint.of_int least) then -1_000_000_000_000
  else if Bigint.( >= ) droughts 2Z then 2
  else if sure = 1 && Bigint.( < ) (number (labelled labels) 0 n) (Bigint.of_int n) then -1_000_000_000_000
  else if Bigint.equal droughts 1Z then 1
  else 0

(* The years with more such weeks than the year [m]. *)
let[@def] more_of_code : int iarray iarray @ immutable total -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless = fun labels c m y ->
  (labelled labels) y && Bigint.( > ) (code_weeks labels c y) (code_weeks labels c m)
let[@def] more_bad : int iarray iarray @ immutable total -> (int -> (int -> bool) @ total stateless) @ total stateless = fun labels m y ->
  (labelled labels) y && Bigint.( > ) (bad_weeks labels y) (bad_weeks labels m)

let[@def] year_of (m : int) (n : int) = 0 <= m && m < n

(* [m] and [s] are the years with the most moderate and the most severe weeks. With [peak] = 1, [m] is
   the one with the most of both. *)
let[@def] is_weeks (labels : int iarray iarray) (n : int) (least : int) (peak : int) (m : int) (s : int) (q : int) =
  if Bigint.( < ) (number (labelled labels) 0 n) (Bigint.of_int least) then q = -1_000_000_000_000
  else year_of m n && (labelled labels) m
    && (if peak = 1 then Bigint.equal (Bigint.of_int q) (bad_weeks labels m) && Bigint.equal (number ((more_bad labels) m) 0 n) 0Z
        else year_of s n && (labelled labels) s && Bigint.equal (Bigint.of_int q) (Bigint.add (code_weeks labels 2 m) (code_weeks labels 3 s))
          && Bigint.equal (number (((more_of_code labels) 2) m) 0 n) 0Z && Bigint.equal (number (((more_of_code labels) 3) s) 0 n) 0Z)

(* {1 Spells and onset} *)

(* The value at [m] is there, and none of the list is larger, or smaller. *)
let[@def] is_most (a : int iarray) (n : int) (m : int) = year_of m n && (here a) m && Bigint.equal (number ((higher a) m) 0 n) 0Z
let[@def] is_least (a : int iarray) (n : int) (m : int) = year_of m n && (here a) m && Bigint.equal (number ((lower a) m) 0 n) 0Z

let[@def] enough (a : int iarray) (n : int) (least : int) = Bigint.( >= ) (number (here a) 0 n) (Bigint.of_int least)

(* The days of the year before the month, without 29 February. *)
let[@def] date (v : int) =
  if v < 400 then v - 300 + 59 else if v < 500 then v - 400 + 90 else if v < 600 then v - 500 + 120 else if v < 700 then v - 600 + 151 else if v < 800 then v - 700 + 181
  else if v < 900 then v - 800 + 212 else if v < 1000 then v - 900 + 243 else if v < 1100 then v - 1000 + 273 else if v < 1200 then v - 1100 + 304 else v - 1200 + 334

(* {1 Lists for a trend} *)

(* The total up to a year is that up to the year before and its own change, if both are there. *)
let[@def] adds_up : int iarray @ immutable total -> (int iarray @ immutable total -> (int -> bool) @ total stateless) @ total stateless = fun a t y ->
  item t y = (if item a y = -1_000_000_000_000 then -1_000_000_000_000 else if y = 0 then item a 0
    else if item t (y - 1) = -1_000_000_000_000 then -1_000_000_000_000 else item t (y - 1) + item a y)

(* {1 The report} *)

type places = { ix : quotient; iy : quotient; nx : quotient; ny : quotient; moderate : int; severe : int; longest : int; first : int; last : int }

let[@def] says_means (i : input) (r : report) =
  is_mean 1Z i.rain i.n i.least r.rain_mean && is_mean 1Z i.runoff i.n i.least r.runoff_mean && is_mean 1Z i.storage i.n i.least r.storage_mean
  && is_mean 1Z i.intensity i.n i.least r.intensity_mean && is_mean 1Z i.ndvi i.k 1 r.ndvi_mean && is_mean 10_000Z i.spell i.n i.least r.spell_mean
  && is_kharif i r.kharif_share && is_land i.one i.n i.farmland i.least r.one_share && is_land i.two i.n i.farmland i.least r.two_share && is_land i.three i.n i.farmland i.least r.three_share

let[@def] says_trends (i : input) (r : report) (w : places) =
  r.rain_trend = trend i.rain i.n i.crit
  && (if 0 < i.n - i.drop then r.intensity_trend = trend i.intensity (i.n - i.drop) i.crit && is_slope i.intensity (i.n - i.drop) w.ix w.iy r.intensity_slope
      else r.intensity_trend = -1_000_000_000_000 && r.intensity_slope = -1_000_000_000_000)
  && Iarray.length r.running = i.n && Bigint.equal (number ((adds_up i.storage) r.running) 0 i.n) (Bigint.of_int i.n)
  && r.ground_trend = (if i.level = 1 then trend r.running i.n i.crit else trend i.storage i.n i.crit)
  && Iarray.length r.yearly = i.n && Fill.every (is_yearly i) r.yearly 0 i.n
  && (if i.by = 1 then r.ndvi_trend = trend r.yearly i.n i.crit && is_slope r.yearly i.n w.nx w.ny r.ndvi_slope
      else r.ndvi_trend = trend i.ndvi i.k i.crit && is_slope i.ndvi i.k w.nx w.ny r.ndvi_slope)

let[@def] says_season (i : input) (r : report) (w : places) =
  r.drought_category = category i.labels i.n i.least i.weeks i.sure && is_weeks i.labels i.n i.least i.peak w.moderate w.severe r.drought_weeks
  && (if enough i.spell i.n i.least then is_most i.spell i.n w.longest && r.spell_max = item i.spell w.longest else r.spell_max = -1_000_000_000_000)
  && (if enough i.onset i.n i.least then
        is_least i.onset i.n w.first && is_most i.onset i.n w.last && r.onset_first = item i.onset w.first && r.onset_last = item i.onset w.last
        && r.onset_range = date r.onset_last - date r.onset_first
      else r.onset_first = -1_000_000_000_000 && r.onset_last = -1_000_000_000_000 && r.onset_range = -1_000_000_000_000)

let[@def] says (i : input) (r : report) (w : places) = says_means i r && says_trends i r w && says_season i r w
