(* The limits of the input, in the numbers of sections 2 and 3 of the rule: the last value on each side is
   good and the next one is not. The statements hold for every input that has these values. *)
open Values
open Plain_report

(* {1 Numbers} *)

let (numbers_at_limits @ total) (low : {i : input | i.n = 1 && i.k = 0 && i.farmland = 0 && i.least = 1 && i.drop = 0 && i.crit = 0 && i.level = 0 && i.weeks = 1 && i.sure = 0 && i.peak = 0 && i.by = 0 && i.dates = 1})
    (high : {i : input | i.n = 100 && i.k = 260 && i.farmland = 100_000_000_000_000 && i.least = 100 && i.drop = 99 && i.crit = 1_000_000_000 && i.level = 1 && i.weeks = 53 && i.sure = 1
      && i.peak = 1 && i.by = 1 && i.dates = 27})
    (gap : {i : input | i.n = 1 && i.k = 0 && i.farmland = -1_000_000_000_000 && i.least = 1 && i.drop = 0 && i.crit = 0 && i.level = 0 && i.weeks = 1 && i.sure = 0 && i.peak = 0 && i.by = 0 && i.dates = 1}) :
    {u : unit | good_numbers low && good_numbers high && good_numbers gap} =
  good_numbers_def low; good_numbers_def high; good_numbers_def gap;
  fits_def 0 100_000_000_000_000 0; fits_def 0 100_000_000_000_000 100_000_000_000_000; fits_def 0 100_000_000_000_000 (-1_000_000_000_000)

let (numbers_outside @ total) (i : {i : input | i.n = 0 || i.n = 101 || i.k = -1 || i.k = 261 || i.farmland = -1 || i.farmland = 100_000_000_000_001 || i.least = 0 || i.least = 101
      || i.drop = -1 || i.drop = 100 || i.crit = -1 || i.crit = 1_000_000_001 || i.level = -1 || i.level = 2 || i.weeks = 0 || i.weeks = 54 || i.sure = -1 || i.sure = 2 || i.peak = -1 || i.peak = 2
      || i.by = -1 || i.by = 2 || i.dates = 0 || i.dates = 28}) : {u : unit | not (good_numbers i)} =
  good_numbers_def i; fits_def 0 100_000_000_000_000 i.farmland

(* {1 A year} *)

let (year_at_limits @ total) (y : int)
    (low : {i : input | item i.rain y = 0 && item i.kharif y = 0 && item i.runoff y = 0 && item i.storage y = -100_000_000 && item i.intensity y = 0 && item i.one y = 0 && item i.two y = 0
      && item i.three y = 0 && item i.spell y = 0 && item i.onset y = 301 && (match Vox_iarray.at i.labels y with Some l -> Iarray.length l = 0 | None -> false)})
    (high : {i : input | item i.rain y = 100_000_000 && item i.kharif y = 100_000_000 && item i.runoff y = 100_000_000 && item i.storage y = 100_000_000 && item i.intensity y = 30_000
      && item i.one y = 100_000_000_000_000 && item i.two y = 100_000_000_000_000 && item i.three y = 100_000_000_000_000 && item i.spell y = 53 && item i.onset y = 1231
      && (match Vox_iarray.at i.labels y with Some l -> Iarray.length l = 53 | None -> false)}) :
    {u : unit | (good_year low) y && (good_year high) y} =
  good_year_def low y; good_year_def high y; is_date_def 301; is_date_def 1231; let area = 100_000_000_000_000 in let water = 100_000_000 in
  fits_def 0 water 0; fits_def (-100_000_000) water (-100_000_000); fits_def 0 30_000 0; fits_def 0 area 0; fits_def 0 53 0;
  fits_def 0 water water; fits_def (-100_000_000) water water; fits_def 0 30_000 30_000; fits_def 0 area area; fits_def 0 53 53

let (year_outside @ total) (y : int) (i : {i : input | item i.rain y = -1 || item i.rain y = 100_000_001 || item i.kharif y = -1 || item i.kharif y = 100_000_001 || item i.runoff y = -1
      || item i.runoff y = 100_000_001 || item i.storage y = -100_000_001 || item i.storage y = 100_000_001 || item i.intensity y = -1 || item i.intensity y = 30_001
      || item i.one y = -1 || item i.one y = 100_000_000_000_001 || item i.two y = -1 || item i.two y = 100_000_000_000_001 || item i.three y = -1 || item i.three y = 100_000_000_000_001
      || item i.spell y = -1 || item i.spell y = 54 || item i.onset y = 0 || (match Vox_iarray.at i.labels y with Some l -> Iarray.length l = 54 | None -> true)}) :
    {u : unit | not ((good_year i) y)} =
  good_year_def i y; is_date_def (item i.onset y); let area = 100_000_000_000_000 in
  fits_def 0 100_000_000 (item i.rain y); fits_def 0 100_000_000 (item i.kharif y); fits_def 0 100_000_000 (item i.runoff y); fits_def (-100_000_000) 100_000_000 (item i.storage y);
  fits_def 0 30_000 (item i.intensity y); fits_def 0 area (item i.one y); fits_def 0 area (item i.two y); fits_def 0 area (item i.three y); fits_def 0 53 (item i.spell y)

(* The first and the last day of each month, and the days beside them. *)
let (days @ total) (v : int) :
    {u : unit | (is_date v || not (v = 301 || v = 331 || v = 401 || v = 430 || v = 501 || v = 531 || v = 601 || v = 630 || v = 701 || v = 731 || v = 801 || v = 831 || v = 901 || v = 930
        || v = 1001 || v = 1031 || v = 1101 || v = 1130 || v = 1201 || v = 1231 || v = -1_000_000_000_000))
      && not (is_date v && (v = 229 || v = 300 || v = 332 || v = 400 || v = 431 || v = 500 || v = 532 || v = 600 || v = 631 || v = 700 || v = 732 || v = 800 || v = 832 || v = 900 || v = 931
        || v = 1000 || v = 1032 || v = 1100 || v = 1131 || v = 1200 || v = 1232 || v = 101 || v = 1301))} =
  is_date_def v

(* {1 A date}  With 7 years. *)

let (date_at_limits @ total) (low : {i : input | i.n = 7 && item i.ndvi 0 = -1_000_000 && item i.season 0 = 1}) (high : {i : input | i.n = 7 && item i.ndvi 1 = 1_000_000 && item i.season 0 = 7 && item i.season 1 = 7})
    (gap : {i : input | i.n = 7 && item i.ndvi 1 = -1_000_000_000_000 && item i.season 0 = 1 && item i.season 1 = 7}) : {u : unit | (good_date low) 0 && (good_date high) 1 && (good_date gap) 1} =
  good_date_def low 0; good_date_def high 1; good_date_def gap 1;
  fits_def (-1_000_000) 1_000_000 (-1_000_000); fits_def (-1_000_000) 1_000_000 1_000_000; fits_def (-1_000_000) 1_000_000 (-1_000_000_000_000)

let (date_outside @ total) (i : {i : input | i.n = 7 && (item i.ndvi 1 = -1_000_001 || item i.ndvi 1 = 1_000_001 || item i.season 1 = 0 || item i.season 1 = 8 || (item i.season 0 = 5 && item i.season 1 = 4))}) :
    {u : unit | not ((good_date i) 1)} =
  good_date_def i 1; fits_def (-1_000_000) 1_000_000 (item i.ndvi 1)

(* {1 Lengths}  Three years and four dates. *)

let (right_lengths @ total) (i : {i : input | i.n = 3 && i.k = 4 && Iarray.length i.rain = 3 && Iarray.length i.kharif = 3 && Iarray.length i.runoff = 3 && Iarray.length i.storage = 3
      && Iarray.length i.intensity = 3 && Iarray.length i.one = 3 && Iarray.length i.two = 3 && Iarray.length i.three = 3 && Iarray.length i.spell = 3 && Iarray.length i.onset = 3
      && Iarray.length i.labels = 3 && Iarray.length i.ndvi = 4 && Iarray.length i.season = 4}) : {u : unit | good_lengths i} = good_lengths_def i

let (lengths @ total) (i : {i : input | i.n = 3 && i.k = 4}) :
    {u : unit | not (good_lengths i && (Iarray.length i.rain = 4 || Iarray.length i.kharif = 4 || Iarray.length i.runoff = 4 || Iarray.length i.storage = 4 || Iarray.length i.intensity = 4
      || Iarray.length i.one = 4 || Iarray.length i.two = 4 || Iarray.length i.three = 4 || Iarray.length i.spell = 4 || Iarray.length i.onset = 4 || Iarray.length i.labels = 4
      || Iarray.length i.ndvi = 3 || Iarray.length i.season = 3 || Iarray.length i.ndvi = 5 || Iarray.length i.season = 5 || Iarray.length i.rain = 2 || Iarray.length i.kharif = 2 || Iarray.length i.runoff = 2
      || Iarray.length i.storage = 2 || Iarray.length i.intensity = 2 || Iarray.length i.one = 2 || Iarray.length i.two = 2 || Iarray.length i.three = 2 || Iarray.length i.spell = 2
      || Iarray.length i.onset = 2 || Iarray.length i.labels = 2))} =
  good_lengths_def i

(* {1 All of it}  An input of two years and three dates is accepted when its numbers, its lengths, both years
   and all three dates are good, and not when one of them is not. *)

let (all_needed @ total) (i : {i : input | i.n = 2 && i.k = 3}) :
    {u : unit | accepted i = (good_numbers i && good_lengths i && (good_year i) 0 && (good_year i) 1 && (good_date i) 0 && (good_date i) 1 && (good_date i) 2)} =
  let year = good_year i in let date = good_date i in let one = Plain.single in
  accepted_def i; Plain.number_def year 0 2; Plain.number_def date 0 3; Plain.single_def 0; Plain.single_def 1; Plain.single_def 2;
  Plain.add_def year one 0 2; Plain.add_def year one 1 2; Plain.add_def year one 2 2;
  Plain.add_def date one 0 3; Plain.add_def date one 1 3; Plain.add_def date one 2 3; Plain.add_def date one 3 3

(* The first of each month and the last day, as days of a year of 365. *)
let (day_numbers @ total) () :
    {u : unit | date 301 = 60 && date 401 = 91 && date 501 = 121 && date 601 = 152 && date 701 = 182 && date 801 = 213 && date 901 = 244 && date 1001 = 274 && date 1101 = 305 && date 1201 = 335 && date 1231 = 365
      && date 331 = 90 && date 430 = 120 && date 531 = 151 && date 630 = 181 && date 731 = 212 && date 831 = 243 && date 930 = 273 && date 1031 = 304 && date 1130 = 334} =
  date_def 301; date_def 401; date_def 501; date_def 601; date_def 701; date_def 801; date_def 901; date_def 1001; date_def 1101; date_def 1201; date_def 1231;
  date_def 331; date_def 430; date_def 531; date_def 630; date_def 731; date_def 831; date_def 930; date_def 1031; date_def 1130
