(* From the pixels of a watershed to the figures of its crop years and to the land that
   the drought stage takes. Specification.

   [maps] has the pixels of the watershed for each year from 2017, as [Zone.rows]: the
   codes 1 to 13 are classes of land, 14 is land without data and 15 is outside. [ground]
   has the area of a pixel of each row, the same in all years. *)
open Stages
open Join_spec

type maps = Zone.rows iarray

(* {1 Areas} *)

(* The area of all pixels of code [g] in year [j]. *)
let[@def] land_of (maps : maps) (ground : Zone.areas) (j : int) (g : int) =
  if 0 <= j && j < Iarray.length maps then
    let i : {i : int | 0 <= i && i < Iarray.length maps} = j in
    let z : Zone.rows = Iarray.Refined.get maps i in
    Zone.area z ground g (Iarray.length z)
  else -1

(* The area of all pixels inside the watershed in year [j]. *)
let[@def] inside (maps : maps) (ground : Zone.areas) (j : int) =
  if 0 <= j && j < Iarray.length maps then
    let i : {i : int | 0 <= i && i < Iarray.length maps} = j in
    let z : Zone.rows = Iarray.Refined.get maps i in
    Zone_laws.below z ground 15 (Iarray.length z)
  else -1

(* {1 Crops} *)

let[@def] is_year (y : Crops_spec.year) (maps : maps) (ground : Zone.areas) (j : int) =
  y.kharif = land_of maps ground j 8 && y.other = land_of maps ground j 9
  && y.double = land_of maps ground j 10 && y.triple = land_of maps ground j 11
  && y.gap = land_of maps ground j 14 && y.zone = inside maps ground j

(* The list holds the years from [j] up to and without [m]. *)
let[@def] rec are_years (ys : Crops_spec.good list) (maps : maps) (ground : Zone.areas) (j : int) (m : int) =
  match ys with
  | [] -> m <= j
  | y :: rest -> j < m && is_year y maps ground j && are_years rest maps ground (j + 1) m

(* {1 Drought} *)

(* Land with a crop in kharif. -1 when a pixel of the year has no data, or there is no
   pixel. *)
let[@def] kharif (maps : maps) (ground : Zone.areas) (j : int) =
  if land_of maps ground j 14 = 0 && 0 < inside maps ground j
  then land_of maps ground j 8 + land_of maps ground j 10 + land_of maps ground j 11 else -1

(* The sum of the first [n] years, missing when one is. *)
let[@def] rec kharif_sum (maps : maps) (ground : Zone.areas) (n : int) =
  if 0 < n then Balance_spec.plus (kharif_sum maps ground (n - 1)) (kharif maps ground (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The season of year [j]: the weather as in [Season_spec.is_season], and the sown and
   usual land from the pixels. Both are given 8 times, because the usual land is the mean
   of 8 years. *)
let[@def] is_season (s : Drought_spec.season) (x : Season_spec.weather) (maps : maps)
    (ground : Zone.areas) (j : int) =
  s.onset = Season_spec.onset_of (cell x.onset j)
  && Iarray.length s.rain = 25 && Iarray.length s.normal = 25 && Iarray.length s.spi = 22
  && Iarray.length s.vci = 22 && Iarray.length s.mai = 22
  && Season_spec.weeks s.rain x.rain j 25 && Season_spec.weeks s.normal x.normal j 25
  && Season_spec.indices s.spi x j 22 && Season_spec.windows s.vci x.vci j 22
  && Season_spec.windows s.mai x.mai j 22
  && s.sown = (if kharif maps ground j < 0 then -1 else 8 * kharif maps ground j)
  && s.usual = kharif_sum maps ground 8

(* {1 Pixels from the published maps}

   [raw] has the values of a year row by row, [width] for each row, with -1 for a pixel
   outside the watershed. *)

(* The first [n] pixels of a row that starts at place [from]. *)
let[@def] rec row_reads (row : Zone.row) (raw : int iarray) (from : int) (n : int) =
  if 0 < n then
    Zone.pixel row (n - 1) = Zone.meaning (0 <= cell raw (from + (n - 1))) (cell raw (from + (n - 1)))
    && row_reads row raw from (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The rows from [r] on, the first of which starts at place [from]. *)
let[@def] rec rows_read (z : Zone.rows) (raw : int iarray) (width : int) (r : int) (from : int) =
  if 0 <= r && r < Iarray.length z then
    let i : {i : int | 0 <= i && i < Iarray.length z} = r in
    let row : Zone.row = Iarray.Refined.get z i in
    Iarray.length row = width && row_reads row raw from width
    && rows_read z raw width (r + 1) (from + width)
  else from = Iarray.length raw
[@@decreases let r : int = r in if 0 <= r && r < Iarray.length z then Iarray.length z - r else 0]

(* The years from [j] on. *)
let[@def] rec maps_read (maps : maps) (raws : int iarray list) (width : int) (j : int) =
  match raws with
  | [] -> j = Iarray.length maps
  | raw :: rest ->
    if 0 <= j && j < Iarray.length maps then
      let i : {i : int | 0 <= i && i < Iarray.length maps} = j in
      let z : Zone.rows = Iarray.Refined.get maps i in
      rows_read z raw width 0 0 && maps_read maps rest width (j + 1)
    else false

(* The areas of the pixels from row [r] on. A pixel has at least 1 cm2, so that land with
   an area of 0 is land without a pixel. *)
let[@def] rec ground_reads (ground : Zone.areas) (given : int iarray) (r : int) =
  if 0 <= r && r < Iarray.length ground then
    Zone.area_at ground r = cell given r && 1 <= cell given r && ground_reads ground given (r + 1)
  else Iarray.length ground = Iarray.length given
[@@decreases let r : int = r in if 0 <= r && r < Iarray.length ground then Iarray.length ground - r else 0]
