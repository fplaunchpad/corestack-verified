(* The drought indices of a watershed. Specification, after rule.md.

   Years have an index from 0 for the first year of a record. An image has a value for each
   pixel or cell. -1,000,000 stands for a value that is not there. *)
open Values
open Rounding

type images = int iarray iarray

(* The value of pixel [p] in image [i]. *)
let[@def] read (m : images) (i : int) (p : int) =
  if 0 <= i && i < Iarray.length m then
    let j : {j : int | 0 <= j && j < Iarray.length m} = i in
    let row : int iarray = Iarray.Refined.get m j in
    if 0 <= p && p < Iarray.length row then item row p else -1_000_000
  else -1_000_000

let[@def] larger (a : int) (b : int) = if a < b then b else a
let[@def] smaller (a : int) (b : int) = if a < b then a else b

(* The sum of two values that are not negative, -1 when one is missing. *)
let[@def] plus (a : int) (b : int) = if a < 0 || b < 0 then -1 else a + b

(* {1 Time}  Days of a year are numbered from 1. *)

let[@def] leap_day (year : int) =
  if Int.Refined.rem year 4 = 0 && (Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)
  then 1 else 0

(* The first day of standard week [w], 1 to 52, in a year with [l] leap days. Week 53 is the
   next 1 January. *)
let[@def] week_start (l : int) (w : int) =
  if w <= 9 then 7 * (w - 1) + 1 else if w <= 52 then 64 + l + 7 * (w - 10) else 366 + l

(* The days that composite [k], days 8k+1 to 8k+8, has in the four weeks from week [s]. *)
let[@def] overlap (l : int) (s : int) (k : int) =
  let a : int = larger (8 * k + 1) (week_start l s) in
  let b : int = smaller (8 * k + 9) (week_start l (s + 4)) in
  if a < b then b - a else 0

(* A record has the composites 15 to 37 of each year. *)
let[@def] place (j : int) (k : int) = 23 * j + (k - 15)

(* {1 Reflectance} *)

let[@def] reflectance (x : int) = 0 <= x && x <= 16_000

(* [q] is 10,000 (n - b) / (n + b), rounded. *)
let[@def] is_index (n : int) (b : int) (q : int) =
  if reflectance n && reflectance b && 0 < n + b then rounds Nearest (10_000 * (n - b)) (n + b) q
  else q = -1_000_000

(* From the state word: cloud state 0 or 3, no shadow, no cloud flag. *)
let[@def] clear_state (q : int) =
  if 0 <= q && q < 65_535 then
    (Int.Refined.rem q 4 = 0 || Int.Refined.rem q 4 = 3)
    && Int.Refined.rem (Int.Refined.div q 4) 2 = 0
    && Int.Refined.rem (Int.Refined.div q 1024) 2 = 0
  else false

(* {1 Vegetation} *)

(* [season] is the number of years before the season. [clear] is 1 for a clear pixel. *)
type view = {
  first : int;
  season : int;
  window : int;
  cloudy_years : bool;
  least : int;
  clear : images;
}

let[@def] green (x : images) (i : int) (p : int) =
  let v : int = read x i p in
  if -10_000 <= v && v <= 10_000 then v else -1_000_000

(* Composite [k] counts for the window in year [j]. *)
let[@def] used (r : view) (only_clear : bool) (j : int) (k : int) (p : int) =
  4 <= overlap (leap_day (r.first + j)) r.window k
  && (only_clear = false || read r.clear (place j k) p = 1)

(* The highest value of the composites from 15 up to and without [k]. *)
let[@def] rec highest (r : view) (x : images) (only_clear : bool) (j : int) (p : int) (k : int) =
  if 15 < k then
    larger (highest r x only_clear j p (k - 1))
      (if used r only_clear j (k - 1) p then green x (place j (k - 1)) p else -1_000_000)
  else -1_000_000
[@@decreases let k : int = k in if 15 < k then k - 15 else 0]

(* The value of year [j]. *)
let[@def] best (r : view) (x : images) (j : int) (p : int) =
  let c : int = highest r x true j p 38 in
  if c <> -1_000_000 then c else highest r x false j p 38

(* Year [j] counts for the range. *)
let[@def] counts (r : view) (x : images) (j : int) (p : int) =
  best r x j p <> -1_000_000 && (r.cloudy_years || highest r x true j p 38 <> -1_000_000)

(* The lowest and the highest value, and the number, of the first [n] years that count. *)
let[@def] rec low (r : view) (x : images) (p : int) (n : int) =
  if 0 < n then smaller (low r x p (n - 1)) (if counts r x (n - 1) p then best r x (n - 1) p else 1_000_000)
  else 1_000_000
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec high (r : view) (x : images) (p : int) (n : int) =
  if 0 < n then larger (high r x p (n - 1)) (if counts r x (n - 1) p then best r x (n - 1) p else -1_000_000)
  else -1_000_000
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec years (r : view) (x : images) (p : int) (n : int) =
  if 0 < n then years r x p (n - 1) + (if counts r x (n - 1) p then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A condition is top / bottom, from 0 to 1. The bottom is 0 when it is missing. *)
type fraction = { top : int; bottom : int }

let[@def] condition (r : view) (x : images) (p : int) =
  let v : int = best r x r.season p in
  let a : int = low r x p (r.season + 1) in
  let b : int = high r x p (r.season + 1) in
  if v <> -1_000_000 && r.least <= years r x p (r.season + 1) && a < b then
    { top = larger 0 (smaller (b - a) (v - a)); bottom = b - a }
  else { top = 0; bottom = 0 }

module Whole = struct
  open Bigint

  let[@def] no_more (a : fraction) (b : fraction) =
    of_int a.top * of_int b.bottom <= of_int b.top * of_int a.bottom

  type sum = { num : Bigint.t; den : Bigint.t }

  let[@def transparent] sound (s : sum) = 0Z < s.den

  let[@def] add (s : sum) (a : fraction) =
    { num = s.num * of_int a.bottom + of_int a.top * s.den; den = s.den * of_int a.bottom }

  (* q <= 10,000 (num / den) / n < q + 1 *)
  let[@def] is_mean (s : sum) (n : int) (q : int) =
    of_int q * of_int n * s.den <= of_int 10_000 * s.num
    && of_int 10_000 * s.num < (of_int q + of_int 1) * of_int n * s.den

  (* 10,000 (num / den) / n is less than 10^-9 under the whole number q *)
  let[@def] just_under (s : sum) (n : int) (q : int) =
    of_int 10_000 * s.num < of_int q * of_int n * s.den
    && of_int q * of_int n * of_int 1_000_000_000 * s.den
       < of_int 10_000_000_000_000 * s.num + of_int n * s.den
end

(* The lower of two conditions, or the one that is there. *)
let[@def] lower (a : fraction) (b : fraction) =
  if a.bottom = 0 then b else if b.bottom = 0 then a else if Whole.no_more a b then a else b

let[@def] pixel (r : view) (ndvi : images) (ndwi : images) (p : int) =
  lower (condition r ndvi p) (condition r ndwi p)

(* The exact sum of the conditions of the first [n] pixels of the cropland, and their number. *)
let[@def] rec total (r : view) (ndvi : images) (ndwi : images) (crop : int iarray) (n : int) =
  if 0 < n then
    let s : Whole.sum = total r ndvi ndwi crop (n - 1) in
    let a : fraction = pixel r ndvi ndwi (item crop (n - 1)) in
    if a.bottom = 0 then s else Whole.add s a
  else { Whole.num = 0Z; den = 1Z }
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec known_pixels (r : view) (ndvi : images) (ndwi : images) (crop : int iarray) (n : int) =
  if 0 < n then
    let a : fraction = pixel r ndvi ndwi (item crop (n - 1)) in
    known_pixels r ndvi ndwi crop (n - 1) + (if a.bottom = 0 then 0 else 1)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [q] is the VCI of the watershed in hundredths of a percent, rounded down. *)
let[@def] is_vci (r : view) (ndvi : images) (ndwi : images) (crop : int iarray) (q : int) =
  let n : int = Iarray.length crop in
  let k : int = known_pixels r ndvi ndwi crop n in
  if k = 0 then q = -1 else Whole.is_mean (total r ndvi ndwi crop n) k q

(* {1 Moisture} *)

let[@def] depth (x : images) (i : int) (p : int) =
  let v : int = read x i p in
  if 0 <= v && v <= 32_700 then v else -1

(* The composite that holds a day. *)
let[@def] composite (d : int) = Int.Refined.div (d - 1) 8

(* Eight times the sum over [n] days from day [d]: each day has an eighth of its composite. *)
let[@def] rec over_days (x : images) (j : int) (d : int) (p : int) (n : int) =
  if 0 < n then
    plus (over_days x j d p (n - 1)) (depth x (place j (composite (d + (n - 1)))) p)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first day of window [s] in year [year]. *)
let[@def] window_day (year : int) (s : int) = week_start (leap_day year) s

(* What pixel [p] gives to the sum of [x]: nothing unless both have all days and there is
   potential evapotranspiration. *)
let[@def] share_of (x : images) (et : images) (pet : images) (j : int) (d : int) (p : int) =
  if 0 <= over_days et j d p 28 && 0 < over_days pet j d p 28 then over_days x j d p 28 else 0

let[@def] rec water (x : images) (et : images) (pet : images) (j : int) (d : int)
    (crop : int iarray) (n : int) =
  if 0 < n then water x et pet j d crop (n - 1) + share_of x et pet j d (item crop (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [q] is 10,000 e / p, rounded up, and at most 100,000. *)
let[@def] is_moisture (e : int) (p : int) (q : int) =
  if p <= 0 then q = -1
  else if 10 * p < e then q = 100_000
  else rounds Down (- (10_000 * e)) p (- q)

let[@def] is_mai (et : images) (pet : images) (year : int) (j : int) (s : int) (crop : int iarray) (q : int) =
  let n : int = Iarray.length crop in
  is_moisture (water et et pet j (window_day year s) crop n) (water pet et pet j (window_day year s) crop n) q

(* {1 Rain}  A record has 366 images for each year, one for each day. *)

let[@def] fall (x : images) (i : int) (c : int) =
  let v : int = read x i c in
  if 0 <= v && v <= 2_000_000 then v else -1

(* The rain of a cell on [n] days from day [d] of year [j]. *)
let[@def] rec days (x : images) (j : int) (d : int) (c : int) (n : int) =
  if 0 < n then plus (days x j d c (n - 1)) (fall x (366 * j + (d - 1) + (n - 1)) c) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The same, added up over the first [n] pixels. [cells] has the rain cell of each. *)
let[@def] rec pixels (x : images) (j : int) (d : int) (m : int) (cells : int iarray) (n : int) =
  if 0 < n then plus (pixels x j d m cells (n - 1)) (days x j d (item cells (n - 1)) m) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The sum over the pixels and days of [m] weeks from week [w] of year [j], when the record
   starts in year [first]. *)
let[@def] fallen (x : images) (first : int) (cells : int iarray) (m : int) (w : int) (j : int) =
  let a : int = week_start (leap_day (first + j)) w in
  let b : int = week_start (leap_day (first + j)) (w + m) in
  pixels x j a (b - a) cells (Iarray.length cells)

(* The sum over the first [n] years, and the number of pixels in all of them. *)
let[@def] rec past (x : images) (first : int) (cells : int iarray) (m : int) (w : int) (n : int) =
  if 0 < n then plus (past x first cells m w (n - 1)) (fallen x first cells m w (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec times (k : int) (n : int) = if 0 < n then times k (n - 1) + k else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] is_quotient (s : int) (k : int) (q : int) =
  if s < 0 || k <= 0 then q = -1 else rounds Nearest s k q

let[@def] is_rain (x : images) (first : int) (cells : int iarray) (w : int) (season : int) (q : int) =
  is_quotient (fallen x first cells 1 w season) (Iarray.length cells) q

let[@def] is_normal (x : images) (first : int) (cells : int iarray) (w : int) (season : int) (q : int) =
  is_quotient (past x first cells 1 w season) (times (Iarray.length cells) season) q

(* {1 SPI}  Only whether it is under -1.5. *)

(* The number of past years whose window has rain. *)
let[@def] rec wet (x : images) (first : int) (cells : int iarray) (s : int) (n : int) =
  if 0 < n then wet x first cells s (n - 1) + (if 0 < fallen x first cells 4 s (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The rain of the wettest and of the driest wet year among the first [n], 0 when there is none. *)
let[@def] rec most (x : images) (first : int) (cells : int iarray) (s : int) (n : int) =
  if 0 < n then larger (most x first cells s (n - 1)) (fallen x first cells 4 s (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec fewest (x : images) (first : int) (cells : int iarray) (s : int) (n : int) =
  if 0 < n then
    let a : int = fewest x first cells s (n - 1) in
    let b : int = fallen x first cells 4 s (n - 1) in
    if b <= 0 then a else if a = 0 || b < a then b else a
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] has_spi (x : images) (first : int) (cells : int iarray) (s : int) (season : int) =
  0 < Iarray.length cells && 0 <= fallen x first cells 4 s season && 0 <= past x first cells 4 s season
  && 3 <= wet x first cells s season
  && fewest x first cells s season < most x first cells s season

(* H in billionths, times the number of past years, when G is [g] billionths: a dry year gives
   10^9 and a wet one gives [g]. With no rain G is 0. *)
let[@def] chance (dry : int) (wet : int) (g : int) = 1_000_000_000 * dry + times g wet

(* N(-1.5) lies between these two numbers of billionths. Proved in lean/Spi.lean. *)

type verdict = Missing | Low | Not_low | Open

(* [low] and [high] are bounds of G in billionths. *)
let[@def] verdict (x : images) (first : int) (cells : int iarray) (s : int) (season : int) (low : int) (high : int) =
  if not (has_spi x first cells s season) then Missing
  else
    let w : int = wet x first cells s season in
    let rain : bool = 0 < fallen x first cells 4 s season in
    if chance (season - w) w (if rain then high else 0) < 66_807_201 * season then Low
    else if 66_807_202 * season <= chance (season - w) w (if rain then low else 0) then Not_low
    else Open

(* What the drought stage reads, in thousandths. Only the side of -1.5 is meant. *)
let[@def] as_spi (v : verdict) =
  match v with Missing | Open -> -1_000_000 | Low -> -1_501 | Not_low -> -1_500
