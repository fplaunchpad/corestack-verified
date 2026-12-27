(* What follows from the definition: there is one report for each input, and S and V do not overflow. *)
open Values
open Tools
open Sorted
open Sorted.Tests
open Report_spec
open Bounds

(* {1 Trend} *)

let rec (steps_range @ total) (r : range) (a : int iarray) (j : int) (i : {i : int | 0 <= i && i <= 260}) :
    {u : unit | -i <= steps_to r a j i && steps_to r a j i <= i} =
  steps_to_def r a j i;
  if i = 0 then () else begin steps_range r a j (i - 1); step_def r a (i - 1) j end
[@@decreases let i : int = i in i]

(* S is at most 67_600 on either side, so its sum is exact. V is a number without a bound. *)
let rec (s_range @ total) (r : range) (a : int iarray) (n : {n : int | 0 <= n && n <= 260}) :
    {u : unit | -260 * n <= s r a n && s r a n <= 260 * n} =
  s_def r a n;
  if n = 0 then () else begin s_range r a (n - 1); steps_range r a (n - 1) (n - 1) end
[@@decreases let n : int = n in n]

(* {1 One answer} *)

(* A list of good quotients has one middle. *)
module Unique = struct
  open Bigint

  let (nth_good @ total) (top : int) (l : {l : quotient list | many (bad top) l = of_int 0}) (k : t) :
      {u : unit | match nth (sort l) k with Some z -> of_int 0 < of_int z.steps | None -> true} =
    sort_many (bad top) l;
    match nth (sort l) k with
    | None -> ()
    | Some z -> bad_def top z; if (bad top) z then nth_counts (bad top) (sort l) k z else ()

  let (middle @ total) (top : int) (l : {l : quotient list | many (bad top) l = of_int 0}) (q : {q : int | Middle.is_middle l q}) (p : {p : int | Middle.is_middle l p}) :
      {u : unit | of_int q = of_int p} =
    Middle.is_middle_def l q; Middle.is_middle_def l p;
    let m = size l in
    let lower = m / of_int 2 - of_int 1 in let upper = m / of_int 2 in let mid = (m - of_int 1) / of_int 2 in
    nth_good top l lower; nth_good top l upper; nth_good top l mid;
    if m = of_int 0 then ()
    else if m mod of_int 2 = of_int 1 then
      (match nth (sort l) mid with
       | Some x -> Exact.unique (of_int 100 * of_int x.rise) (of_int x.steps) (of_int q) (of_int p)
       | None -> ())
    else
      (match nth (sort l) lower, nth (sort l) upper with
       | Some x, Some y ->
         Order.times (of_int 0) (of_int x.steps) (of_int y.steps);
         Exact.unique (of_int 100 * (of_int x.rise * of_int y.steps + of_int y.rise * of_int x.steps)) (of_int 2 * (of_int x.steps * of_int y.steps)) (of_int q) (of_int p)
       | _ -> ())

  let (share @ total) (sum : int) (count : {c : int | of_int 0 < of_int c}) (farmland : {f : int | of_int 0 < of_int f}) (q : {q : t | Land.of_farmland sum count farmland q})
      (p : {p : t | Land.of_farmland sum count farmland p}) : {u : unit | q = p} =
    Land.of_farmland_def sum count farmland q; Land.of_farmland_def sum count farmland p; Order.times (of_int 0) (of_int count) (of_int farmland);
    Exact.unique (of_int 1_000_000 * of_int sum) (of_int count * of_int farmland) q p
end

let (slope_unique @ total) (top : Slope.top) (r : {r : range | -top <= r.low && r.high <= top}) (a : int iarray) (n : Slope.length)
    (q : {q : int | is_slope r a n q}) (p : {p : int | is_slope r a n p}) : {u : unit | q = p} =
  is_slope_def r a n q; is_slope_def r a n p; Slope.all_good top r a n; Unique.middle top (quotients r a n) q p

let (land_unique @ total) (a : int iarray) (n : years) (farmland : {f : int | f = missing || 0 <= f}) (least : {l : int | 1 <= l})
    (q : {q : Bigint.t | is_land_share a n farmland least q}) (p : {p : Bigint.t | is_land_share a n farmland least p}) : {u : unit | Bigint.equal q p} =
  is_land_share_def a n farmland least q; is_land_share_def a n farmland least p;
  if Means.count area a 0 n < least || farmland = missing || farmland = 0 then ()
  else Unique.share (Means.sum area a 0 n) (Means.count area a 0 n) farmland q p

let (kharif_unique @ total) (kharif : int iarray) (rain : int iarray) (n : years) (least : int)
    (q : {q : int | is_kharif_share kharif rain n least q}) (p : {p : int | is_kharif_share kharif rain n least p}) : {u : unit | q = p} =
  is_kharif_share_def kharif rain n least q; is_kharif_share_def kharif rain n least p;
  if how_many ((both_present kharif) rain) n < least then () else begin
    let near = Rounding.Nearest in let unit = Shares.Per_ten_thousand in
    Ratios.is_share_def near unit rains kharif rain 0 n missing q; Ratios.is_share_def near unit rains kharif rain 0 n missing p;
    Rounding.Exact.covers_def rains.top.high n (Shares.most unit); Ratios.top_at_most rains kharif rain 0 n (Shares.most unit);
    Shares.share_unique near unit (Ratios.sum rains kharif rain kharif 0 n) (Ratios.sum rains kharif rain rain 0 n) missing q p
  end

let (spell_unique @ total) (a : int iarray) (n : years) (least : {l : int | 1 <= l}) (q : {q : int | is_spell_mean a n least q}) (p : {p : int | is_spell_mean a n least p}) :
    {u : unit | q = p} =
  is_spell_mean_def a n least q; is_spell_mean_def a n least p;
  if Means.count spells a 0 n < least then () else Rounding.unique Rounding.Nearest (10_000 * Means.sum spells a 0 n) (Means.count spells a 0 n) q p

(* Two lists of which every place is fixed by the same fact are one. *)
let (same_list @ total) (is : (int -> int -> bool) @ total stateless) (n : {n : int | 0 <= n})
    (one : ((y : {y : int | 0 <= y && y < n}) -> (v : {v : int | is y v}) -> (w : {w : int | is y w}) -> {u : unit | v = w}) @ total)
    (a : {a : int iarray | Iarray.length a = n && Fill.every is a 0 n}) (b : {b : int iarray | Iarray.length b = n && Fill.every is b 0 n}) : {u : unit | a === b} =
  Vox_iarray.extensional a b (fun y ->
    Vox_iarray.at_outside a y; Vox_iarray.at_outside b y;
    if 0 <= y && y < n then begin
      Fill.every_at is a y 0 n; Fill.every_at is b y 0 n; Vox_iarray.at_get a y; Vox_iarray.at_get b y;
      one y (Iarray.Refined.get a y) (Iarray.Refined.get b y)
    end else ())

let (year_unique @ total) (i : input) (y : int) (v : {v : int | (is_year_mean i) y v}) (w : {w : int | (is_year_mean i) y w}) : {u : unit | v = w} =
  is_year_mean_def i y v; is_year_mean_def i y w;
  if 0 < year_count i (y + 1) && i.dates <= year_count i (y + 1) then Rounding.unique Rounding.Nearest (year_sum i (y + 1)) (year_count i (y + 1)) v w else ()

(* An input that is not refused has one report: the contract of [Report.report] leaves no choice. *)
let (one_report @ total) (i : {i : input | valid i}) (r : {r : report | right i r}) (t : {t : report | right i t}) : {u : unit | r === t} =
  valid_def i; between_def 1 100 i.n; between_def 0 260 i.k; good_arguments_def i; between_def 1 100 i.least; between_def 0 99 i.drop; present_def area i.farmland;
  right_def i r; right_means_def i r; right_trends_def i r; right_ndvi_def i r; right_shares_def i r; right_season_def i r;
  right_def i t; right_means_def i t; right_trends_def i t; right_ndvi_def i t; right_shares_def i t; right_season_def i t;
  let near = Rounding.Nearest in
  Means.mean_unique near water i.rain 0 i.n i.least missing r.rain_mean t.rain_mean;
  Means.mean_unique near water i.runoff 0 i.n i.least missing r.runoff_mean t.runoff_mean;
  Means.mean_unique near change i.storage 0 i.n i.least missing r.storage_mean t.storage_mean;
  Means.mean_unique near crops i.intensity 0 i.n i.least missing r.intensity_mean t.intensity_mean;
  Means.mean_unique near green i.ndvi 0 i.k 1 missing r.ndvi_mean t.ndvi_mean;
  if i.n <= i.drop then () else slope_unique 30_000 crops i.intensity (i.n - i.drop) r.intensity_slope t.intensity_slope;
  same_list (is_total i.storage) i.n (fun y v w -> is_total_def i.storage y v; is_total_def i.storage y w) r.running t.running;
  same_list (is_year_mean i) i.n (fun y v w -> year_unique i y v w) r.yearly t.yearly;
  if i.by = 0 then slope_unique 1_000_000 green i.ndvi i.k r.ndvi_slope t.ndvi_slope
  else slope_unique 1_000_000 green r.yearly i.n r.ndvi_slope t.ndvi_slope;
  kharif_unique i.kharif i.rain i.n i.least r.kharif_share t.kharif_share;
  land_unique i.one i.n i.farmland i.least r.one_share t.one_share; land_unique i.two i.n i.farmland i.least r.two_share t.two_share;
  land_unique i.three i.n i.farmland i.least r.three_share t.three_share;
  spell_unique i.spell i.n i.least r.spell_mean t.spell_mean
