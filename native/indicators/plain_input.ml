(* An input is valid exactly when [plain_report.ml] accepts it. *)
open Values
open Plain
open Plain_trend
open Plain_report
open Report_spec

let gone : {m : int | m = Tools.missing && m = -1_000_000_000_000} = Tools.missing

(* {1 All places pass} *)

type long = {n : int | 0 <= n && n <= 1_000_000}

let rec (number_range @ total) (ok : (int -> bool) @ total stateless) (n : long) :
    {u : unit | Bigint.( <= ) 0Z (number ok 0 n) && Bigint.( <= ) (number ok 0 n) (Bigint.of_int n)} =
  if n = 0 then none ok 0 0 else begin number_range ok (n - 1); last_number ok 0 n end
[@@decreases let n : int = n in n]

let rec (all_pass @ total) (ok : (int -> bool) @ total stateless) (n : long) (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | ok y}) @ total) :
    {u : unit | Bigint.equal (number ok 0 n) (Bigint.of_int n)} =
  if n = 0 then none ok 0 0 else begin all_pass ok (n - 1) (fun y -> each y); each (n - 1); last_number ok 0 n end
[@@decreases let n : int = n in n]

let rec (each_passes @ total) (ok : (int -> bool) @ total stateless) (n : {n : long | Bigint.equal (number ok 0 n) (Bigint.of_int n)}) (y : {y : int | 0 <= y && y < n}) : {u : unit | ok y} =
  last_number ok 0 n; number_range ok (n - 1);
  if y = n - 1 then () else each_passes ok (n - 1) y
[@@decreases let n : int = n in n]

let rec (none_passes @ total) (ok : (int -> bool) @ total stateless) (n : long) (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | not (ok y)}) @ total) :
    {u : unit | Bigint.equal (number ok 0 n) 0Z} =
  if n = 0 then none ok 0 0 else begin none_passes ok (n - 1) (fun y -> each y); each (n - 1); last_number ok 0 n end
[@@decreases let n : int = n in n]

let rec (one_passes @ total) (ok : (int -> bool) @ total stateless) (n : long) (y : {y : int | 0 <= y && y < n && ok y}) : {u : unit | Bigint.( < ) 0Z (number ok 0 n)} =
  last_number ok 0 n; number_range ok (n - 1);
  if y = n - 1 then () else one_passes ok (n - 1) y
[@@decreases let n : int = n in n]

(* {1 The onset}  The dates written out are those of [is_day]. *)

let (date_is_day @ total) (v : int) : {u : unit | is_date v = (v = Tools.missing || is_day v)} =
  let _ = gone in
  is_date_def v; is_day_def v; month_of_def v; day_of_def v; let m = month_of v in between_def 3 12 m; between_def 1 (days_in m) (day_of v); days_in_def m;
  if m = 3 || m = 4 || m = 5 || m = 6 || m = 7 || m = 8 || m = 9 || m = 10 || m = 11 || m = 12 then () else ()

(* {1 One list} *)

let (list_fits @ total) (r : range) (a : int iarray) (n : {n : int | list_of r a n}) (y : {y : int | 0 <= y && y < n}) : {u : unit | fits r.low r.high (item a y)} =
  let _ = gone in
  list_of_def r a n; Fill.every_at (entry r) a y 0 n; entry_def r y (Iarray.Refined.get a y); item_def a y; present_def r (item a y); fits_def r.low r.high (item a y)

let (fits_list @ total) (r : range) (a : int iarray) (n : {n : int | Iarray.length a = n})
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | fits r.low r.high (item a y)}) @ total) : {u : unit | list_of r a n} =
  let _ = gone in
  list_of_def r a n;
  Fill.every_from (entry r) a 0 n (fun y -> each y; Vox_iarray.at_get a y; entry_def r y (Iarray.Refined.get a y); item_def a y; present_def r (item a y); fits_def r.low r.high (item a y))

(* {1 Both directions} *)

let (numbers @ total) (i : input) : {u : unit | good_numbers i = (between 1 100 i.n && between 0 260 i.k && good_arguments i && (i.farmland = Tools.missing || present area i.farmland))} =
  let _ = gone in
  good_numbers_def i; good_arguments_def i; between_def 1 100 i.n; between_def 0 260 i.k; between_def 1 100 i.least; between_def 0 99 i.drop; between_def 0 1_000_000_000 i.crit;
  between_def 0 1 i.level; between_def 1 53 i.weeks; between_def 0 1 i.sure; between_def 0 1 i.peak; between_def 0 1 i.by; between_def 1 27 i.dates;
  present_def area i.farmland; fits_def 0 100_000_000_000_000 i.farmland

let (year_good @ total) (i : {i : input | valid i}) (y : {y : int | 0 <= y && y < i.n}) : {u : unit | (good_year i) y} =
  let _ = gone in
  valid_def i; good_lists_def i; good_year_def i y;
  list_fits water i.rain i.n y; list_fits water i.kharif i.n y; list_fits water i.runoff i.n y; list_fits change i.storage i.n y; list_fits crops i.intensity i.n y;
  list_fits area i.one i.n y; list_fits area i.two i.n y; list_fits area i.three i.n y; list_fits spells i.spell i.n y;
  Fill.every_at onset_entry i.onset y 0 i.n; onset_entry_def y (Iarray.Refined.get i.onset y); item_def i.onset y; date_is_day (item i.onset y);
  Fill.every_at label_entry i.labels y 0 i.n; label_entry_def y (Iarray.Refined.get i.labels y); Vox_iarray.at_get i.labels y

let (date_good @ total) (i : {i : input | valid i}) (d : {d : int | 0 <= d && d < i.k}) : {u : unit | (good_date i) d} =
  valid_def i; good_lists_def i; good_date_def i d; list_fits green i.ndvi i.k d;
  let s = i.season in
  Fill.every_at ((season_entry i.n) s) s d 0 i.k; season_entry_def i.n s d (Iarray.Refined.get s d); item_def s d; between_def 1 i.n (item s d)

let (valid_is_accepted @ total) (i : {i : input | valid i}) : {u : unit | accepted i} =
  accepted_def i; valid_def i; numbers i; good_lists_def i; good_lengths_def i; between_def 1 100 i.n; between_def 0 260 i.k;
  list_of_def water i.rain i.n; list_of_def water i.kharif i.n; list_of_def water i.runoff i.n; list_of_def change i.storage i.n; list_of_def crops i.intensity i.n;
  list_of_def area i.one i.n; list_of_def area i.two i.n; list_of_def area i.three i.n; list_of_def spells i.spell i.n; list_of_def green i.ndvi i.k;
  all_pass (good_year i) i.n (fun y -> year_good i y); all_pass (good_date i) i.k (fun d -> date_good i d)

let (accepted_is_valid @ total) (i : {i : input | accepted i}) : {u : unit | valid i} =
  let _ = gone in
  accepted_def i; valid_def i; numbers i; good_lists_def i; good_lengths_def i; between_def 1 100 i.n; between_def 0 260 i.k;
  let (year @ total) (y : {y : int | 0 <= y && y < i.n}) : {u : unit | (good_year i) y} = each_passes (good_year i) i.n y in
  let (day @ total) (d : {d : int | 0 <= d && d < i.k}) : {u : unit | (good_date i) d} = each_passes (good_date i) i.k d in
  fits_list water i.rain i.n (fun y -> year y; good_year_def i y); fits_list water i.kharif i.n (fun y -> year y; good_year_def i y);
  fits_list water i.runoff i.n (fun y -> year y; good_year_def i y); fits_list change i.storage i.n (fun y -> year y; good_year_def i y);
  fits_list crops i.intensity i.n (fun y -> year y; good_year_def i y); fits_list area i.one i.n (fun y -> year y; good_year_def i y);
  fits_list area i.two i.n (fun y -> year y; good_year_def i y); fits_list area i.three i.n (fun y -> year y; good_year_def i y);
  fits_list spells i.spell i.n (fun y -> year y; good_year_def i y); fits_list green i.ndvi i.k (fun d -> day d; good_date_def i d);
  Fill.every_from onset_entry i.onset 0 i.n (fun y -> year y; good_year_def i y; Vox_iarray.at_get i.onset y; onset_entry_def y (Iarray.Refined.get i.onset y); item_def i.onset y; date_is_day (item i.onset y));
  Fill.every_from label_entry i.labels 0 i.n (fun y -> year y; good_year_def i y; Vox_iarray.at_get i.labels y; label_entry_def y (Iarray.Refined.get i.labels y));
  let s = i.season in
  Fill.every_from ((season_entry i.n) s) s 0 i.k (fun d -> day d; good_date_def i d; Vox_iarray.at_get s d; season_entry_def i.n s d (Iarray.Refined.get s d); item_def s d; between_def 1 i.n (item s d))

(* What is refused is exactly what is not accepted. *)
let (same_input @ total) (i : input) : {u : unit | valid i = accepted i} =
  if valid i then valid_is_accepted i else if accepted i then accepted_is_valid i else ()
