(* What the season given to the drought stage holds, by week and window, and that the levels which
   that stage gives are those of the exact numbers. *)
open Values
open Indices_spec
open Indices_green
open Indices_water
open Indices_season

(* {1 What the season holds} *)

let rec (at @ total) (i : input) (of_ : series) (a : int iarray) (n : {n : int | every i of_ a n}) (k : {k : int | 0 <= k
  && k < n}) :
    {u : unit | right i of_ k (item a k)} =
  every_def i of_ a n; if k = n - 1 then () else at i of_ a (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Rain and normal rain of week k, each in its own array, and what passes through. *)
let (season_has @ total) (i : fit) (s : {s : Drought_spec.season | is_season i s}) (k : week) :
    {u : unit | s.onset = i.onset && s.sown = i.sown && s.usual = i.usual
      && Iarray.length s.rain = 25 && Iarray.length s.normal = 25
      && is_rain i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) (item s.rain k)
      && is_normal i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) (item s.normal k)} =
  is_season_def i s; filled_def i Rain s.rain 25; filled_def i Normal s.normal 25;
  at i Rain s.rain 25 k; at i Normal s.normal 25 k; right_def i Rain k (item s.rain k); right_def i Normal k (item s.normal k)

(* {1 The drought stage on these arrays} *)

let big = Bigint.of_int

let (mean_small @ total) (s : Whole.sum) (k : {k : int | 0 < k && k <= 100_000
  && Size.within s k}) (q : {q : int | Whole.is_mean s k q}) :
    {u : unit | 0 <= q && q <= 10_000} =
  Size.within_def s k; Whole.is_mean_def s k q;
  let kd = Bigint.mul (big k) s.den in
  Order.strict 0Z (big k) s.den;
  if q < 0 then Order.times (Bigint.add (big q) 1Z) 0Z kd
  else if q > 10_000 then Order.times 10_001Z (big q) kd else ()

(* The VCI of a window has the level of the exact mean. *)
let (vci_level_of @ total) (i : fit) (s : {s : Drought_spec.season | is_season i s}) (k : window) :
    {u : unit | (let n : int = Iarray.length i.crop in
      let m : int = known_pixels (view_of i k) i.ndvi i.ndwi i.crop n in
      let t : Whole.sum = total (view_of i k) i.ndvi i.ndwi i.crop n in
      Drought_spec.vci_level (Drought_spec.at s.vci 10_000 k)
      = (if m = 0 then 0 else if Indices_laws.Share.mean_under t m 4_000 then 2 else if Indices_laws.Share.mean_under t m 6_000
        then 1 else 0))} =
  is_season_def i s; filled_def i Vci s.vci 22; at i Vci s.vci 22 k; right_def i Vci k (item s.vci k); sizes i; view_of_def i k;
  let r : view = view_of i k in
  let n = Iarray.length i.crop in
  let v = item s.vci k in
  is_vci_def r i.ndvi i.ndwi i.crop v;
  total_size r i.ndvi i.ndwi i.crop n; Size.within_def (total r i.ndvi i.ndwi i.crop n) (known_pixels r i.ndvi i.ndwi i.crop n);
  Drought_spec.at_def s.vci 10_000 k; item_def s.vci k; Drought_spec.vci_level_def v;
  let m = known_pixels r i.ndvi i.ndwi i.crop n in
  if m = 0 then Drought_spec.vci_level_def (-1)
  else begin
    mean_small (total r i.ndvi i.ndwi i.crop n) m v;
    Indices_laws.vci_level_is_exact (total r i.ndvi i.ndwi i.crop n) m v
  end

(* The MAI of a window has the level of the exact quotient. *)
let (mai_level_of @ total) (i : fit) (s : {s : Drought_spec.season | is_season i s}) (k : window) :
    {u : unit | (let n : int = Iarray.length i.crop in
      let j : int = i.year - i.first_water in
      let e : int = water i.et i.et i.pet j (window_day i.year (19 + k)) i.crop n in
      let p : int = water i.pet i.et i.pet j (window_day i.year (19 + k)) i.crop n in
      Drought_spec.mai_level (Drought_spec.at s.mai 100_000 k)
      = (if p = 0 then 0 else if 2 * e <= p then 2 else if 4 * e <= 3 * p then 1 else 0))} =
  is_season_def i s; filled_def i Mai s.mai 22; at i Mai s.mai 22 k; right_def i Mai k (item s.mai k); sizes i;
  let j = i.year - i.first_water in
  let n = Iarray.length i.crop in
  let q = item s.mai k in
  is_mai_def i.et i.pet i.year j (19 + k) i.crop q;
  window_day_def i.year (19 + k); leap_day_def i.year; week_start_def (leap_day i.year) (19 + k);
  Indices_laws.water_small i.et i.pet j (window_day i.year (19 + k)) i.crop n;
  let e = water i.et i.et i.pet j (window_day i.year (19 + k)) i.crop n in
  let p = water i.pet i.et i.pet j (window_day i.year (19 + k)) i.crop n in
  is_moisture_def e p q;
  Drought_spec.at_def s.mai 100_000 k; item_def s.mai k; Drought_spec.mai_level_def q;
  if p = 0 then Drought_spec.mai_level_def (-1) else begin
    Indices_laws.moisture_small e p q; Indices_laws.mai_level_is_exact e p q
  end

(* The drought stage finds an SPI under -1.5 exactly in the windows with the verdict [Low]. *)
let (spi_side_of @ total) (i : fit) (s : {s : Drought_spec.season | is_season i s}) (k : window) :
    {u : unit | Drought_spec.low_spi s.spi k = (match verdict_in i k with Low -> true | Not_low | Missing | Open -> false)} =
  is_season_def i s; filled_def i Spi s.spi 22; at i Spi s.spi 22 k; right_def i Spi k (item s.spi k);
  item_def s.spi k; Indices_laws.spi_side s.spi k (verdict_in i k)

(* What the verdict of a window says: [Handover.supported] is the premise of the theorems about the SPI in Lean. *)
let (spi_is_supported @ total) (i : fit) (k : window) :
    {u : unit | Handover.supported i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) (verdict_in i k)} =
  sizes i; verdict_in_def i k; Handover.side_is_supported i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain)
