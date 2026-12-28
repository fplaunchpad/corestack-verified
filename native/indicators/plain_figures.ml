(* Means and shares: a number is the figure of the report exactly when [plain_report.ml] says so. *)
open Values
open Plain
open Plain_trend
open Plain_report
open Plain_input
open Report_spec

(* {1 Quotients} *)

module Rounded = struct
  open Bigint

  let (small @ total) (unit : t) (a : t) (n : {n : int | of_int n = unit * a}) (d : int) (q : int) :
      {u : unit | Exactly.rounds unit a (of_int d) (of_int q) === Rounding.rounds Rounding.Nearest n d q} =
    Exactly.rounds_def unit a (of_int d) (of_int q); Rounding.rounds_def Rounding.Nearest n d q; Rounding.Exact.nearest_def n d q

  let (big @ total) (unit : t) (a : t) (d : t) (q : t) : {u : unit | Exactly.rounds unit a d q === Exact.is_r (unit * a) d q} =
    Exactly.rounds_def unit a d q; Exact.is_r_def (unit * a) d q
end

(* {1 Means} *)

(* The sum of the library is that of [plain.ml], for values within 10^14 of 0. *)
let rec (sum_plain @ total) (r : {r : range | -100_000_000_000_000 <= r.low && r.high <= 100_000_000_000_000}) (a : int iarray) (n : size)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) :
    {u : unit | Bigint.equal (Bigint.of_int (Means.sum r a 0 n)) (add (here a) (item a) 0 n)
      && -100_000_000_000_000 * n <= Means.sum r a 0 n && Means.sum r a 0 n <= 100_000_000_000_000 * n} =
  Means.sum_def r a 0 n; add_def (here a) (item a) 0 0;
  if n = 0 then () else begin
    sum_plain r a (n - 1) (fun y -> each y); each (n - 1); here_def a (n - 1); known_def r a (n - 1); present_def r (item a (n - 1)); last (here a) (item a) 0 n
  end
[@@decreases let n : int = n in n]

let (mean_plain @ total) (r : {r : Means.small | -1_000_000_000_000 < r.low}) (a : int iarray) (n : {n : size | list_of r a n}) (least : {l : int | 1 <= l})
    (q : int) :
    {u : unit | Means.is_mean Rounding.Nearest r a 0 n least Tools.missing q = is_mean 1Z a n least q} =
  let _ = gone in
  let (each @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | known r a y = (item a y <> -1_000_000_000_000)} = Bounds.present_or_missing r a n y in
  Means.fits_def r; Means.is_mean_def Rounding.Nearest r a 0 n least Tools.missing q; is_mean_def 1Z a n least q; sum_plain r a n (fun y -> each y); count_plain r a n (fun y -> each y);
  let sum = add (here a) (item a) 0 n in let count = number (here a) 0 n in
  is_quotient_def 1Z sum count count least (Bigint.of_int q); Rounded.small 1Z sum (Means.sum r a 0 n) (Means.count r a 0 n) q

let (spell_plain @ total) (a : int iarray) (n : {n : Bounds.years | list_of spells a n}) (least : {l : int | 1 <= l})
    (q : int) : {u : unit | is_spell_mean a n least q = is_mean 10_000Z a n least q} =
  let _ = gone in
  let (each @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | known spells a y = (item a y <> -1_000_000_000_000)} = Bounds.present_or_missing spells a n y in
  is_spell_mean_def a n least q; is_mean_def 10_000Z a n least q; sum_plain spells a n (fun y -> each y); count_plain spells a n (fun y -> each y);
  Rounding.Exact.covers_def spells.high n 5_300; Means.sum_at_most spells a 0 n n 5_300; Means.sum_at_least_0 spells a 0 n;
  let sum = add (here a) (item a) 0 n in let count = number (here a) 0 n in
  is_quotient_def 10_000Z sum count count least (Bigint.of_int q); Rounded.small 10_000Z sum (10_000 * Means.sum spells a 0 n) (Means.count spells a 0 n) q

(* {1 Shares} *)

module Product = struct
  open Bigint
  let (positive @ total) (a : t) (b : t) : {u : unit | if of_int 0 < a && of_int 0 <= b then (of_int 0 < a * b) === (of_int 0 < b) else true} =
    if of_int 0 < a && of_int 0 < b then Sorted.Order.times (of_int 0) a b else ()
end

let (land_plain @ total) (a : int iarray) (n : {n : Bounds.years | list_of area a n}) (farmland : {f : int | f = Tools.missing || 0 <= f}) (least : {l : int | 1 <= l})
    (q : Bigint.t) : {u : unit | is_land_share a n farmland least q = is_land a n farmland least q} =
  let _ = gone in
  let (each @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | known area a y = (item a y <> -1_000_000_000_000)} = Bounds.present_or_missing area a n y in
  is_land_share_def a n farmland least q; is_land_def a n farmland least q; sum_plain area a n (fun y -> each y); count_plain area a n (fun y -> each y);
  let sum = add (here a) (item a) 0 n in let count = number (here a) 0 n in
  let c = Means.count area a 0 n in let s = Means.sum area a 0 n in
  is_quotient_def 1_000_000Z sum (Bigint.mul count (Bigint.of_int farmland)) count least q;
  Product.positive count (Bigint.of_int farmland); Land.of_farmland_def s c farmland q;
  Rounded.big 1_000_000Z sum (Bigint.mul count (Bigint.of_int farmland)) q

let rec (ratio_plain @ total) (a : int iarray) (b : int iarray) (n : Bounds.years)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known water a y = (item a y <> -1_000_000_000_000) && known water b y = (item b y <> -1_000_000_000_000)}) @ total) :
    {u : unit | Bigint.equal (Bigint.of_int (Ratios.sum rains a b a 0 n)) (add ((both a) b) (item a) 0 n) && Bigint.equal (Bigint.of_int (Ratios.sum rains a b b 0 n)) (add ((both a) b) (item b) 0 n)
      && Bigint.equal (Bigint.of_int (how_many ((both_present a) b) n)) (number ((both a) b) 0 n) && 0 <= how_many ((both_present a) b) n && how_many ((both_present a) b) n <= n
      && 0 <= Ratios.sum rains a b a 0 n && Ratios.sum rains a b a 0 n <= 100_000_000 * n && 0 <= Ratios.sum rains a b b 0 n && Ratios.sum rains a b b 0 n <= 100_000_000 * n} =
  let ok = (both a) b in
  Ratios.sum_def rains a b a 0 n; Ratios.sum_def rains a b b 0 n; how_many_def ((both_present a) b) n; add_def ok (item a) 0 0; add_def ok (item b) 0 0; none ok 0 0;
  if n = 0 then () else begin
    ratio_plain a b (n - 1) (fun y -> each y); each (n - 1); both_def a b (n - 1); both_present_def a b (n - 1); Ratios.both_def rains a b (n - 1);
    known_def water a (n - 1); known_def water b (n - 1); present_def water (item a (n - 1)); present_def water (item b (n - 1));
    last ok (item a) 0 n; last ok (item b) 0 n; last_number ok 0 n
  end
[@@decreases let n : int = n in n]

let (kharif_plain @ total) (i : {i : input | valid i}) (q : int) : {u : unit | is_kharif_share i.kharif i.rain i.n i.least q = is_kharif i q} =
  let _ = gone in
  valid_def i; good_lists_def i; good_arguments_def i; between_def 1 100 i.n; between_def 1 100 i.least;
  let a = i.kharif in let b = i.rain in let n = i.n in
  ratio_plain a b n (fun y -> Bounds.present_or_missing water a n y; Bounds.present_or_missing water b n y);
  is_kharif_share_def a b n i.least q; is_kharif_def i q; let ok = (both a) b in
  let top = Ratios.sum rains a b a 0 n in let bottom = Ratios.sum rains a b b 0 n in
  let sum = add ok (item a) 0 n in let whole = add ok (item b) 0 n in
  is_quotient_def 10_000Z sum whole (number ok 0 n) i.least (Bigint.of_int q);
  Ratios.is_share_def Rounding.Nearest Shares.Per_ten_thousand rains a b 0 n Tools.missing q; Shares.is_share_def Rounding.Nearest Shares.Per_ten_thousand top bottom Tools.missing q;
  Shares.scaled_def Shares.Per_ten_thousand top; Rounded.small 10_000Z sum (top * 10_000) bottom q

(* {1 Yearly means of NDVI} *)

let rec (year_plain @ total) (i : {i : input | valid i}) (year : int) (k : {k : int | 0 <= k && k <= i.k && k <= 260}) :
    {u : unit | Bigint.equal (Bigint.of_int (By_key.sum (item i.season) (ndvi_or_0 i.ndvi) year k)) (add (((in_year i.season) i.ndvi) year) (item i.ndvi) 0 k)
      && Bigint.equal (Bigint.of_int (By_key.sum (item i.season) (ndvi_there i.ndvi) year k)) (number (((in_year i.season) i.ndvi) year) 0 k)
      && -1_000_000 * k <= By_key.sum (item i.season) (ndvi_or_0 i.ndvi) year k && By_key.sum (item i.season) (ndvi_or_0 i.ndvi) year k <= 1_000_000 * k
      && 0 <= By_key.sum (item i.season) (ndvi_there i.ndvi) year k && By_key.sum (item i.season) (ndvi_there i.ndvi) year k <= k} =
  let ok = ((in_year i.season) i.ndvi) year in
  By_key.sum_def (item i.season) (ndvi_or_0 i.ndvi) year k; By_key.sum_def (item i.season) (ndvi_there i.ndvi) year k; add_def ok (item i.ndvi) 0 0; none ok 0 0;
  if k = 0 then () else begin
    year_plain i year (k - 1); valid_def i; good_lists_def i; Bounds.present_or_missing green i.ndvi i.k (k - 1);
    ndvi_or_0_def i.ndvi (k - 1); ndvi_there_def i.ndvi (k - 1); in_year_def i.season i.ndvi year (k - 1);
    known_def green i.ndvi (k - 1); present_def green (item i.ndvi (k - 1)); last ok (item i.ndvi) 0 k; last_number ok 0 k
  end
[@@decreases let k : int = k in k]

let (yearly_plain @ total) (i : {i : input | valid i}) (y : int) (v : int) : {u : unit | (is_year_mean i) y v = (is_yearly i) y v} =
  let _ = gone in
  valid_def i; good_arguments_def i; between_def 1 27 i.dates; between_def 0 260 i.k; is_year_mean_def i y v; is_yearly_def i y v; year_sum_def i (y + 1); year_count_def i (y + 1); year_plain i (y + 1) i.k;
  let ok = ((in_year i.season) i.ndvi) (y + 1) in let sum = add ok (item i.ndvi) 0 i.k in let count = number ok 0 i.k in
  is_quotient_def 1Z sum count count i.dates (Bigint.of_int v); Rounded.small 1Z sum (year_sum i (y + 1)) (year_count i (y + 1)) v
