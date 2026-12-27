(* Facts about the definitions in [Indices_spec], and what the drought stage makes of the
   numbers. *)
open Values
open Rounding
open Indices_spec
open Indices_green
open Indices_water

let big = Bigint.of_int

type leap01 = {l : int | 0 <= l && l <= 1}
type window = {s : int | 19 <= s && s <= 40}

(* {1 Time} *)

(* The days of a window in the composites from 15 up to and without [k]. *)
let[@def] rec covered (l : int) (s : int) (k : int) =
  if 15 < k then covered l s (k - 1) + overlap l s (k - 1) else 0
[@@decreases let k : int = k in if 15 < k then k - 15 else 0]

let rec (covered_to @ total) (l : leap01) (s : window) (k : {k : int | 15 <= k && k <= 38}) :
    {u : unit | covered l s k = (if 8 * k + 1 <= week_start l s then 0
       else if week_start l (s + 4) <= 8 * k + 1 then 28 else 8 * k + 1 - week_start l s)} =
  covered_def l s k; week_start_def l s; week_start_def l (s + 4);
  if k = 15 then () else begin
    covered_to l s (k - 1); overlap_def l s (k - 1);
    larger_def (8 * (k - 1) + 1) (week_start l s); smaller_def (8 * (k - 1) + 9) (week_start l (s + 4))
  end
[@@decreases let k : int = k in k]

(* Every window has 28 days, and the composites of a record hold each of them once. *)
let (window_is_covered @ total) (l : leap01) (s : window) :
    {u : unit | week_start l (s + 4) - week_start l s = 28 && covered l s 38 = 28} =
  covered_to l s 38; week_start_def l s; week_start_def l (s + 4)

(* A composite that [over_days] reads for a day of the window has that day in it. *)
let (day_in_composite @ total) (l : leap01) (s : window) (n : {n : int | 0 <= n && n < 28}) :
    {u : unit | (let k : int = composite (week_start l s + n) in
      15 <= k && k <= 37 && 8 * k + 1 <= week_start l s + n && week_start l s + n <= 8 * k + 8)} =
  week_start_def l s; composite_def (week_start l s + n)

(* {1 VCI} *)

let rec (small @ total) (r : season_view) (x : images) (p : int) (n : {n : int | 0 <= n && n <= 201}) :
    {u : unit | fine (best r x r.season p)
      && -1_000_000 <= low r x p n && low r x p n <= 1_000_000 && -1_000_000 <= high r x p n && high r x p n <= 1_000_000} =
  let one (j : int) : {u : unit | fine (best r x j p)} =
    let v = values r x j p in
    best_def r x j p; fine_def v.#clear; fine_def v.#any; fine_def (best r x j p) in
  low_def r x p n; high_def r x p n; one r.season; fine_def (best r x r.season p);
  if n = 0 then () else begin
    small r x p (n - 1); one (n - 1); fine_def (best r x (n - 1) p);
    let c = if counts r x (n - 1) p then best r x (n - 1) p else 1_000_000 in
    let d = if counts r x (n - 1) p then best r x (n - 1) p else -1_000_000 in
    smaller_def (low r x p (n - 1)) c; larger_def (high r x p (n - 1)) d
  end
[@@decreases let n : int = n in n]

(* When cloudy years count, the season is in its own range. So nothing is cut off. *)
let rec (in_range @ total) (r : season_view) (x : images) (p : int) (n : {n : int | 0 <= n && n <= 201})
    (j : {j : int | 0 <= j && j < n && counts r x j p}) :
    {u : unit | low r x p n <= best r x j p && best r x j p <= high r x p n} =
  low_def r x p n; high_def r x p n;
  let a = low r x p (n - 1) in let b = high r x p (n - 1) in
  let c = if counts r x (n - 1) p then best r x (n - 1) p else 1_000_000 in
  let d = if counts r x (n - 1) p then best r x (n - 1) p else -1_000_000 in
  smaller_def a c; larger_def b d;
  if j = n - 1 then () else in_range r x p (n - 1) j
[@@decreases let n : int = n in n]

let (nothing_cut @ total) (r : {r : season_view | r.cloudy_years}) (x : images) (p : int) :
    {u : unit | (condition r x p).bottom = 0
      || (condition r x p).top = best r x r.season p - low r x p (r.season + 1)} =
  condition_def r x p; counts_def r x r.season p; small r x p (r.season + 1); fine_def (best r x r.season p);
  if best r x r.season p <> -1_000_000 then begin
    in_range r x p (r.season + 1) r.season;
    let a = low r x p (r.season + 1) in let b = high r x p (r.season + 1) in
    let v = best r x r.season p in
    smaller_def (b - a) (v - a); larger_def 0 (smaller (b - a) (v - a))
  end else ()

(* The greenest season of its range has the condition 1, and the least green one 0. *)
let (ends @ total) (r : season_view) (x : images) (p : {p : int | 0 < (condition r x p).bottom}) :
    {u : unit | (best r x r.season p <> high r x p (r.season + 1) || (condition r x p).top = (condition r x p).bottom)
      && (best r x r.season p <> low r x p (r.season + 1) || (condition r x p).top = 0)} =
  small r x p (r.season + 1); fine_def (best r x r.season p);
  condition_def r x p;
  let a = low r x p (r.season + 1) in let b = high r x p (r.season + 1) in
  let v = best r x r.season p in
  smaller_def (b - a) (v - a); larger_def 0 (smaller (b - a) (v - a))

(* No range, no condition: also when the lowest and highest value are the same. *)
let (flat_is_missing @ total) (r : season_view) (x : images)
    (p : {p : int | high r x p (r.season + 1) <= low r x p (r.season + 1)}) :
    {u : unit | (condition r x p).bottom = 0} = condition_def r x p

module Share = struct
  open Bigint
  (* the mean is less than c / 10,000 *)
  let[@def] mean_under (s : Whole.sum) (k : int) (c : int) =
    of_int 10_000 * s.num < of_int c * of_int k * s.den
end

(* The number is under a whole limit exactly when the mean itself is. *)
let (under_limit @ total) (s : {s : Whole.sum | Whole.sound s}) (k : {k : int | 0 < k && k <= 100_000})
    (q : {q : int | -1_000_000 <= q && q <= 1_000_000 && Whole.is_mean s k q}) (c : {c : int | 0 <= c && c <= 10_000}) :
    {u : unit | (q < c) = Share.mean_under s k c} =
  Whole.is_mean_def s k q; Share.mean_under_def s k c;
  Order.strict 0Z (big k) s.den;
  let kd = Bigint.mul (big k) s.den in
  if q < c then Order.times (Bigint.add (big q) 1Z) (big c) kd
  else Order.times (big c) (big q) kd

(* So the drought stage gives the level of the exact mean: severe under 40%, moderate under 60%. *)
let (vci_level_is_exact @ total) (s : {s : Whole.sum | Whole.sound s}) (k : {k : int | 0 < k && k <= 100_000})
    (q : {q : int | 0 <= q && q <= 10_000 && Whole.is_mean s k q}) :
    {u : unit | Drought_spec.vci_level q
      = (if Share.mean_under s k 4_000 then 2 else if Share.mean_under s k 6_000 then 1 else 0)} =
  Drought_spec.vci_level_def q; under_limit s k q 4_000; under_limit s k q 6_000

(* {1 MAI} *)

type water_sum = {e : int | 0 <= e && e <= 100_000_000_000}

let rec (water_small @ total) (et : images) (pet : images) (j : int) (d : day) (crop : cropland)
    (n : {n : int | 0 <= n && n <= Iarray.length crop}) :
    {u : unit | 0 <= water et et pet j d crop n && water et et pet j d crop n <= 1_000_000 * n
      && 0 <= water pet et pet j d crop n && water pet et pet j d crop n <= 1_000_000 * n} =
  water_def et et pet j d crop n; water_def pet et pet j d crop n;
  if n = 0 then () else begin
    let p = item crop (n - 1) in
    water_small et pet j d crop (n - 1);
    share_of_def et et pet j d p; share_of_def pet et pet j d p; over_days_def et j d p 0; over_days_def pet j d p 0;
    let s = both et pet j d p 0 0 0 in ignore s.#et
  end
[@@decreases let n : int = n in n]

let (moisture_small @ total) (e : water_sum) (p : {p : water_sum | 0 < p}) (q : {q : int | is_moisture e p q}) :
    {u : unit | 0 <= q && q <= 100_000} =
  is_moisture_def e p q;
  if 10 * p < e then () else begin
    Exact.between_def (-100_000) 0 (- (10_000 * e)) p; rounds_def Down (- (10_000 * e)) p (- q);
    Exact.down_def (- (10_000 * e)) p (- q);
    stays Down (-100_000) 0 (- (10_000 * e)) p (- q)
  end

(* The drought stage gives the level of the exact quotient: severe up to 50%, moderate up to 75%. *)
let (mai_level_is_exact @ total) (e : water_sum) (p : {p : water_sum | 0 < p}) (q : {q : int | is_moisture e p q && -1 <= q && q <= 100_000}) :
    {u : unit | 0 <= q && Drought_spec.mai_level q = (if 2 * e <= p then 2 else if 4 * e <= 3 * p then 1 else 0)} =
  Drought_spec.mai_level_def q; is_moisture_def e p q;
  if 10 * p < e then () else begin
    rounds_def Down (- (10_000 * e)) p (- q); Exact.down_def (- (10_000 * e)) p (- q);
    if q <= 5_000 then Order.times (big q) 5_000Z (big p) else Order.times 5_001Z (big q) (big p);
    if q <= 7_500 then Order.times (big q) 7_500Z (big p) else Order.times 7_501Z (big q) (big p);
    if q < 0 then Order.times (big q) (-1Z) (big p) else ()
  end

(* No more actual than potential evapotranspiration gives at most 100%. *)
let (mai_at_most_whole @ total) (e : water_sum) (p : {p : water_sum | 0 < p && e <= p}) (q : {q : int | is_moisture e p q && -1 <= q && q <= 100_000}) :
    {u : unit | q <= 10_000} =
  is_moisture_def e p q; rounds_def Down (- (10_000 * e)) p (- q); Exact.down_def (- (10_000 * e)) p (- q);
  if q <= 10_000 then () else Order.times 10_001Z (big q) (big p)

(* {1 Rain} *)

module Rains = struct
  open Bigint
  (* Rain [r] over [k] pixels, normal [n] over [y] years of them: 2 r / k < n / (k y). *)
  let[@def] dry (r : int) (n : int) (y : int) = of_int 2 * of_int r * of_int y < of_int n
end

(* Only when twice the rain is within 1 micrometre of the normal can rounding decide
   whether a week is dry. *)
let (dry_is_exact @ total) (r : {r : int | 0 <= r}) (n : {n : int | 0 <= n}) (k : {k : int | 0 < k && k <= 100_000}) (y : {y : int | 0 < y && y <= 200})
    (m : {m : int | 0 < m && Bigint.of_int m = Bigint.mul (Bigint.of_int k) (Bigint.of_int y)})
    (a : {a : int | 0 <= a && a <= 1_000_000_000 && is_quotient r k a})
    (b : {b : int | 0 <= b && b <= 1_000_000_000 && is_quotient n m b && (2 * a < b - 1 || b + 1 < 2 * a)}) :
    {u : unit | (2 * a < b) = Rains.dry r n y} =
  Rains.dry_def r n y; is_quotient_def r k a; is_quotient_def n m b;
  rounds_def Nearest r k a; rounds_def Nearest n m b; Exact.nearest_def r k a; Exact.nearest_def n m b;
  let ak = Bigint.mul (big a) (big k) in
  let two = 2Z in
  if 2 * a < b then begin
    Order.times (Bigint.mul two (big r)) (Bigint.add (Bigint.mul two ak) (big k)) (big y);
    Order.times (Bigint.add (Bigint.mul two (big a)) 2Z) (big b) (big m)
  end else begin
    Order.times (Bigint.mul two ak) (Bigint.add (Bigint.mul two (big r)) (big k)) (big y);
    Order.times (Bigint.add (big b) 2Z) (Bigint.mul two (big a)) (big m)
  end

(* [times] is the product. *)
let rec (times_is_product @ total) (k : {k : int | 0 <= k && k <= 1_000_000_000}) (n : season) :
    {u : unit | Bigint.of_int (times k n) = Bigint.mul (Bigint.of_int k) (Bigint.of_int n) && 0 <= times k n && times k n <= 1_000_000_000 * n} =
  times_def k n;
  if n = 0 then () else times_is_product k (n - 1)
[@@decreases let n : int = n in n]

(* {1 SPI} *)

let rec (times_mono @ total) (a : billionths) (b : {b : billionths | a <= b}) (n : season) :
    {u : unit | 0 <= times a n && times a n <= times b n && times b n <= 1_000_000_000 * n} =
  times_def a n; times_def b n;
  if n = 0 then () else times_mono a b (n - 1)
[@@decreases let n : int = n in n]

let rec (wet_within @ total) (x : images) (first : int) (cells : int iarray) (s : int) (n : season) :
    {u : unit | 0 <= wet x first cells s n && wet x first cells s n <= n} =
  wet_def x first cells s n;
  if n = 0 then () else wet_within x first cells s (n - 1)
[@@decreases let n : int = n in n]

(* The verdict is right for every G between the bounds: [chance] / years is H in billionths,
   and N(-1.5) lies between the two limits. *)
let (verdict_is_right @ total) (x : images) (first : int) (cells : int iarray) (s : int) (season : season)
    (low : billionths) (high : billionths) (g : {g : billionths | low <= g && g <= high}) :
    {u : unit | (let w : int = wet x first cells s season in
      let rain : bool = 0 < fallen x first cells 4 s season in
      let h : int = chance (season - w) w (if rain then g else 0) in
      match verdict x first cells s season low high with
      | Low -> has_spi x first cells s season && h < 66_807_201 * season
      | Not_low -> has_spi x first cells s season && 66_807_202 * season <= h
      | Missing -> not (has_spi x first cells s season)
      | Open -> has_spi x first cells s season)} =
  let w = wet x first cells s season in
  wet_within x first cells s season;
  verdict_def x first cells s season low high;
  chance_def (season - w) w low; chance_def (season - w) w high; chance_def (season - w) w g; chance_def (season - w) w 0;
  times_mono low g w; times_mono g high w

let rec (times_zero @ total) (n : season) : {u : unit | times 0 n = 0} =
  times_def 0 n; if n = 0 then () else times_zero (n - 1)
[@@decreases let n : int = n in n]

(* With no rain, bounds of G are not needed. *)
let (no_rain_is_decided @ total) (x : images) (first : int) (cells : int iarray) (s : int) (season : season)
    (low : billionths) (high : {h : billionths | fallen x first cells 4 s season = 0
      && (66_807_202 * season <= 1_000_000_000 * (season - wet x first cells s season)
          || 1_000_000_000 * (season - wet x first cells s season) < 66_807_201 * season)}) :
    {u : unit | not (verdict x first cells s season low high === Open)} =
  let w = wet x first cells s season in
  wet_within x first cells s season; verdict_def x first cells s season low high;
  chance_def (season - w) w 0; times_mono 0 0 w; times_zero w

(* The drought stage finds an index under -1.5 exactly for [Low], also at the limit itself. *)
let (spi_side @ total) (a : int iarray) (i : {i : int | 0 <= i && i < Iarray.length a})
    (v : {v : verdict | Iarray.Refined.get a i = as_spi v}) :
    {u : unit | Drought_spec.low_spi a i = (match v with Low -> true | Not_low | Missing | Open -> false)
      && (Drought_spec.spi_at a i = -1_000_000) = (match v with Low | Not_low -> false | Missing | Open -> true)} =
  as_spi_def v; Drought_spec.low_spi_def a i; Drought_spec.spi_at_def a i
