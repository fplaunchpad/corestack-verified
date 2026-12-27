(* What each place of the arrays given to the drought stage is, by week and window, and that
   the levels which that stage gives are those of the exact numbers. *)
open Values
open Indices_spec
open Indices_green
open Indices_water
open Indices_season

(* {1 Order} *)

let rec (rain_at @ total) (i : input) (a : int iarray) (l : int list) (w : {w : int | 0 <= w && are_rain i l w && listed a l w})
    (k : {k : int | w <= k && k < 25}) :
    {u : unit | k < Iarray.length a && is_rain i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) (item a k)} =
  are_rain_def i l w; listed_def a l w;
  match l with [] -> () | _ :: rest -> if k = w then () else rain_at i a rest (w + 1) k
[@@decreases let w : int = w in 25 - w]

let rec (normal_at @ total) (i : input) (a : int iarray) (l : int list) (w : {w : int | 0 <= w && are_normal i l w && listed a l w})
    (k : {k : int | w <= k && k < 25}) :
    {u : unit | k < Iarray.length a && is_normal i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) (item a k)} =
  are_normal_def i l w; listed_def a l w;
  match l with [] -> () | _ :: rest -> if k = w then () else normal_at i a rest (w + 1) k
[@@decreases let w : int = w in 25 - w]

let rec (mai_at @ total) (i : input) (a : int iarray) (l : int list) (w : {w : int | 0 <= w && are_mai i l w && listed a l w})
    (k : {k : int | w <= k && k < 22}) :
    {u : unit | k < Iarray.length a && is_mai i.et i.pet i.year (i.year - i.first_water) (19 + k) i.crop (item a k)} =
  are_mai_def i l w; listed_def a l w;
  match l with [] -> () | _ :: rest -> if k = w then () else mai_at i a rest (w + 1) k
[@@decreases let w : int = w in 22 - w]

let rec (spi_of_window @ total) (i : input) (a : int iarray) (l : int list) (w : {w : int | 0 <= w && are_spi i l w && listed a l w})
    (k : {k : int | w <= k && k < 22}) :
    {u : unit | k < Iarray.length a && item a k = as_spi (verdict_in i k)} =
  are_spi_def i l w; listed_def a l w;
  match l with [] -> () | _ :: rest -> if k = w then () else spi_of_window i a rest (w + 1) k
[@@decreases let w : int = w in 22 - w]

(* The flag of window [k]. *)
let[@def] rec flag (l : int list) (k : int) : int =
  match l with [] -> 1 | o :: rest -> if k <= 0 then o else flag rest (k - 1)

let rec (vci_at @ total) (i : input) (a : int iarray) (l : int list) (o : int list)
    (w : {w : int | 0 <= w && are_vci i l o w && listed a l w}) (k : {k : int | w <= k && k < 22}) :
    {u : unit | k < Iarray.length a && is_answer (view_of i k) i.ndvi i.ndwi i.crop { vci = item a k; sure = (flag o (k - w) = 0) }} =
  are_vci_def i l o w; listed_def a l w; flag_def o (k - w);
  match l with
  | [] -> ()
  | _ :: rest -> (match o with [] -> () | _ :: others -> if k = w then () else vci_at i a rest others (w + 1) k)
[@@decreases let w : int = w in 22 - w]

(* {1 The drought stage on these arrays} *)

let big = Bigint.of_int

let (mean_small @ total) (s : Whole.sum) (k : {k : int | 0 < k && k <= 100_000 && Size.within s k}) (q : {q : int | Whole.is_mean s k q}) :
    {u : unit | 0 <= q && q <= 10_000} =
  Size.within_def s k; Whole.is_mean_def s k q;
  let kd = Bigint.mul (big k) s.den in
  Order.strict 0Z (big k) s.den;
  if q < 0 then Order.times (Bigint.add (big q) 1Z) 0Z kd
  else if q > 10_000 then Order.times 10_001Z (big q) kd else ()

(* A window with a VCI that is sure has the level of the exact mean. *)
let (vci_level_of @ total) (i : fit) (l : {l : lists | are_indices i l}) (s : {s : Drought_spec.season | is_season i l s})
    (k : {k : int | 0 <= k && k < 22 && flag l.vci_open k = 0}) :
    {u : unit | (let n : int = Iarray.length i.crop in
      let m : int = known_pixels (view_of i k) i.ndvi i.ndwi i.crop n in
      let t : Whole.sum = total (view_of i k) i.ndvi i.ndwi i.crop n in
      Drought_spec.vci_level (Drought_spec.at s.vci 10_000 k)
      = (if m = 0 then 0 else if Indices_laws.Share.mean_under t m 4_000 then 2 else if Indices_laws.Share.mean_under t m 6_000 then 1 else 0))} =
  are_indices_def i l; is_season_def i l s; vci_at i s.vci l.vcis l.vci_open 0 k; sizes i; view_of_def i k;
  let r : view = view_of i k in
  let n = Iarray.length i.crop in
  let v = item s.vci k in
  is_answer_def r i.ndvi i.ndwi i.crop { vci = v; sure = true }; is_vci_def r i.ndvi i.ndwi i.crop v;
  total_size r i.ndvi i.ndwi i.crop n; Size.within_def (total r i.ndvi i.ndwi i.crop n) (known_pixels r i.ndvi i.ndwi i.crop n);
  Drought_spec.at_def s.vci 10_000 k; item_def s.vci k; Drought_spec.vci_level_def v;
  let m = known_pixels r i.ndvi i.ndwi i.crop n in
  if m = 0 then Drought_spec.vci_level_def (-1)
  else begin
    mean_small (total r i.ndvi i.ndwi i.crop n) m v;
    Indices_laws.vci_level_is_exact (total r i.ndvi i.ndwi i.crop n) m v
  end

(* The MAI of a window has the level of the exact quotient. *)
let (mai_level_of @ total) (i : fit) (l : {l : lists | are_indices i l}) (s : {s : Drought_spec.season | is_season i l s})
    (k : {k : int | 0 <= k && k < 22}) :
    {u : unit | (let n : int = Iarray.length i.crop in
      let j : int = i.year - i.first_water in
      let e : int = water i.et i.et i.pet j (window_day i.year (19 + k)) i.crop n in
      let p : int = water i.pet i.et i.pet j (window_day i.year (19 + k)) i.crop n in
      Drought_spec.mai_level (Drought_spec.at s.mai 100_000 k)
      = (if p = 0 then 0 else if 2 * e <= p then 2 else if 4 * e <= 3 * p then 1 else 0))} =
  are_indices_def i l; is_season_def i l s; mai_at i s.mai l.mais 0 k; sizes i;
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
let (spi_side_of @ total) (i : fit) (l : {l : lists | are_indices i l}) (s : {s : Drought_spec.season | is_season i l s})
    (k : {k : int | 0 <= k && k < 22}) :
    {u : unit | Drought_spec.low_spi s.spi k = (match verdict_in i k with Low -> true | Not_low | Missing | Open -> false)} =
  are_indices_def i l; is_season_def i l s; spi_of_window i s.spi l.spis 0 k;
  item_def s.spi k; Indices_laws.spi_side s.spi k (verdict_in i k)
