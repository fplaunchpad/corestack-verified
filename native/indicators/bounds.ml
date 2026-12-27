(* That the sums of the definition do not overflow, and which values are present. *)
open Values
open Tools
open Report_spec

type years = {n : int | 0 <= n && n <= 100}

(* Areas up to 10^14 are above what [Means.ranges] covers. In 100 years they add up to 10^16. *)
let rec (land_range @ total) (a : int iarray) (n : years) :
    {u : unit | 0 <= Means.count area a 0 n && Means.count area a 0 n <= n
      && 0 <= Means.sum area a 0 n && Means.sum area a 0 n <= 100_000_000_000_000 * n} =
  Means.count_def area a 0 n; Means.sum_def area a 0 n;
  if n = 0 then () else begin land_range a (n - 1); known_def area a (n - 1); present_def area (item a (n - 1)) end
[@@decreases let n : int = n in n]

let rec (how_many_range @ total) (ok : (int -> bool) @ total) (n : {n : int | 0 <= n}) : {u : unit | 0 <= how_many ok n && how_many ok n <= n} =
  how_many_def ok n;
  if n = 0 then () else how_many_range ok (n - 1)
[@@decreases let n : int = n in n]

(* Up to 260 values of NDVI of one year. *)
let rec (year_range @ total) (i : input) (year : int) (k : {k : int | 0 <= k && k <= 260}) :
    {u : unit | 0 <= By_key.sum (item i.season) (ndvi_there i.ndvi) year k && By_key.sum (item i.season) (ndvi_there i.ndvi) year k <= k
      && Rounding.Exact.between (-1_000_000) 1_000_000 (By_key.sum (item i.season) (ndvi_or_0 i.ndvi) year k) (By_key.sum (item i.season) (ndvi_there i.ndvi) year k)} =
  let sum : int = By_key.sum (item i.season) (ndvi_or_0 i.ndvi) year k in
  let count : int = By_key.sum (item i.season) (ndvi_there i.ndvi) year k in
  By_key.sum_def (item i.season) (ndvi_or_0 i.ndvi) year k; By_key.sum_def (item i.season) (ndvi_there i.ndvi) year k;
  Rounding.Exact.between_def (-1_000_000) 1_000_000 sum count;
  if k = 0 then () else begin
    year_range i year (k - 1);
    Rounding.Exact.between_def (-1_000_000) 1_000_000 (By_key.sum (item i.season) (ndvi_or_0 i.ndvi) year (k - 1)) (By_key.sum (item i.season) (ndvi_there i.ndvi) year (k - 1));
    ndvi_or_0_def i.ndvi (k - 1); ndvi_there_def i.ndvi (k - 1); known_def green i.ndvi (k - 1); present_def green (item i.ndvi (k - 1))
  end
[@@decreases let k : int = k in k]

(* A value of a list that is not refused is present exactly when it is not [missing]. *)
let (present_or_missing @ total) (r : {r : range | -1_000_000_000_000 < r.low}) (a : int iarray) (n : {n : int | list_of r a n})
    (y : {y : int | 0 <= y && y < n}) : {u : unit | known r a y = (item a y <> missing)} =
  list_of_def r a n; Fill.every_at (entry r) a y 0 n; entry_def r y (Iarray.Refined.get a y); item_def a y; known_def r a y; present_def r (item a y)

let (onset_or_missing @ total) (i : {i : input | valid i}) (y : {y : int | 0 <= y && y < i.n}) :
    {u : unit | known days i.onset y = (item i.onset y <> missing)} =
  valid_def i; let a = i.onset in
  Fill.every_at onset_entry a y 0 i.n; let v = Iarray.Refined.get a y in onset_entry_def y v; item_def a y; known_def days a y; present_def days v;
  is_day_def v; month_of_def v; day_of_def v; days_in_def (month_of v); between_def 3 12 (month_of v); between_def 1 (days_in (month_of v)) (day_of v)

(* The same for the running totals and the yearly means: none is outside its range. *)
let (total_or_missing @ total) (storage : int iarray) (y : {y : int | 0 <= y && y < 100}) (v : {v : int | (is_total storage) y v}) :
    {u : unit | present totals v = (v <> missing) && (v <> missing) = (Means.count change storage 0 (y + 1) = y + 1)} =
  is_total_def storage y v; Means.total_def change storage 0 (y + 1) missing; Means.ranges change storage 0 (y + 1);
  Means.sum_between change storage 0 (y + 1); present_def totals v;
  Rounding.Exact.between_def change.low change.high (Means.sum change storage 0 (y + 1)) (Means.count change storage 0 (y + 1))

let (year_mean_or_missing @ total) (i : {i : input | 0 <= i.k && i.k <= 260}) (y : int) (v : {v : int | (is_year_mean i) y v}) :
    {u : unit | present green v = (v <> missing)} =
  is_year_mean_def i y v; year_range i (y + 1) i.k; year_sum_def i (y + 1); year_count_def i (y + 1); present_def green v;
  if 0 < year_count i (y + 1) && i.dates <= year_count i (y + 1) then
    Rounding.stays Rounding.Nearest (-1_000_000) 1_000_000 (year_sum i (y + 1)) (year_count i (y + 1)) v
  else ()
