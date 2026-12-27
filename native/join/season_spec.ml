(* From the areas of the classes of land to crops and drought. Specification.

   [areas] has 14 numbers for each year, in square centimetres: classes 1 to 13 of
   the land cover map, as in [Join_spec.cover], and then the land without data. *)
open Join_spec

(* The area of class [g] in year [j]. *)
let[@def] class_area (areas : int iarray) (j : int) (g : int) =
  if 0 <= j && j < 81 && 1 <= g && g <= 14 then cell areas (14 * j + (g - 1)) else -1

(* All land of year [j] with class [g] or lower. *)
let[@def] rec up_to (areas : int iarray) (j : int) (g : int) =
  if 0 < g then up_to areas j (g - 1) + class_area areas j g else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

let[@def] is_year (y : Crops_spec.year) (areas : int iarray) (j : int) =
  y.kharif = class_area areas j 8 && y.other = class_area areas j 9
  && y.double = class_area areas j 10 && y.triple = class_area areas j 11
  && y.gap = class_area areas j 14 && y.zone = up_to areas j 14

(* The list holds the years from [j] up to and without [m]. *)
let[@def] rec are_years (ys : Crops_spec.good list) (areas : int iarray) (j : int) (m : int) =
  match ys with
  | [] -> m <= j
  | y :: rest -> j < m && is_year y areas j && are_years rest areas (j + 1) m

(* {1 Land sown in kharif, for drought} *)

(* Classes with a crop in kharif, as in [Crops_spec.in_kharif]. -1 when land of the year
   has no data, or there is no land. *)
let[@def] kharif (areas : int iarray) (j : int) =
  if class_area areas j 14 = 0 && 0 < up_to areas j 14 then class_area areas j 8 + class_area areas j 10 + class_area areas j 11 else -1

(* The sum of the first [n] years, missing when one is. *)
let[@def] rec kharif_sum (areas : int iarray) (n : int) =
  if 0 < n then Balance_spec.plus (kharif_sum areas (n - 1)) (kharif areas (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The usual area is the mean of the 8 years from 2017. Sown and usual area are both given
   8 times, so that nothing is rounded. *)
let[@def] sown8 (areas : int iarray) (j : int) =
  if kharif areas j < 0 then -1 else 8 * kharif areas j

(* {1 Weather}  For each year: [rain] and [normal] have the 52 standard weeks, in
   micrometres. [spi], [vci] and [mai] have the 22 windows of four weeks that start in
   weeks 19 to 40. [spi] is in ten-thousandths, [spi_known] is 1 where it is known.
   [onset] is the standard week in which the rains set in. *)
type weather = {
  rain : int iarray;
  normal : int iarray;
  spi : int iarray;
  spi_known : int iarray;
  vci : int iarray;
  mai : int iarray;
  onset : int iarray;
}

(* What the season side takes: whole arrays for [years] years, with -1 for a missing
   value and nothing else out of range. *)
let[@def] good_areas (areas : int iarray) (years : int) =
  1 <= years && years <= 80 && Iarray.length areas = 14 * years && within areas 0 100_000_000_000_000 0

let[@def] good_weather (x : weather) (years : int) =
  8 <= years && years <= 80
  && Iarray.length x.rain = 52 * years && within x.rain (-1) 1_000_000_000 0
  && Iarray.length x.normal = 52 * years && within x.normal (-1) 1_000_000_000 0
  && Iarray.length x.spi = 22 * years && within x.spi (-1_000_000) 1_000_000 0
  && Iarray.length x.spi_known = 22 * years && within x.spi_known 0 1 0
  && Iarray.length x.vci = 22 * years && within x.vci (-1) 10_000 0
  && Iarray.length x.mai = 22 * years && within x.mai (-1) 100_000 0
  && Iarray.length x.onset = years && within x.onset (-1) 53 0

(* Ten-thousandths to thousandths, rounded down. *)
let[@def] milli (x : int) =
  if x < -1_000_000 || x > 1_000_000 then -1_000_000
  else if 0 <= x then Int.Refined.div x 10
  else - (Int.Refined.div (9 - x) 10)

(* Week [w] of a season is standard week 19 + w. The season ends with week 43. *)
let[@def] onset_of (v : int) =
  if v < 0 || 43 < v then -1 else if v < 19 then 0 else v - 19

let[@def] rec weeks (s : int iarray) (all : int iarray) (j : int) (w : int) =
  if 0 < w then
    cell s (w - 1) = cell all (52 * j + 18 + (w - 1)) && weeks s all j (w - 1)
  else true
[@@decreases let w : int = w in if 0 < w then w else 0]

let[@def] rec windows (s : int iarray) (all : int iarray) (j : int) (w : int) =
  if 0 < w then
    cell s (w - 1) = cell all (22 * j + (w - 1)) && windows s all j (w - 1)
  else true
[@@decreases let w : int = w in if 0 < w then w else 0]

let[@def] rec indices (s : int iarray) (x : weather) (j : int) (w : int) =
  if 0 < w then
    cell s (w - 1)
      = (if cell x.spi_known (22 * j + (w - 1)) = 1 then milli (cell x.spi (22 * j + (w - 1))) else -1_000_000)
    && indices s x j (w - 1)
  else true
[@@decreases let w : int = w in if 0 < w then w else 0]

(* The season of year [j], as the drought stage takes it. *)
let[@def] is_season (s : Drought_spec.season) (x : weather) (areas : int iarray) (j : int) =
  s.onset = onset_of (cell x.onset j)
  && Iarray.length s.rain = 25 && Iarray.length s.normal = 25 && Iarray.length s.spi = 22
  && Iarray.length s.vci = 22 && Iarray.length s.mai = 22
  && weeks s.rain x.rain j 25 && weeks s.normal x.normal j 25
  && indices s.spi x j 22 && windows s.vci x.vci j 22 && windows s.mai x.mai j 22
  && s.sown = sown8 areas j && s.usual = kharif_sum areas 8

(* The answers of the drought stage for a season of 25 weeks. *)
let[@def] labels (s : Drought_spec.season) : int list = Drought_spec.labels s 25 0
let[@def] classes (s : Drought_spec.season) : int list = Drought_spec.windows s 25 0
let[@def] spell (s : Drought_spec.season) = Drought_spec.dry_spell s 25
