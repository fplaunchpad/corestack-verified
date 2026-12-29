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

(* The rule in words, with examples: native/source/AREA_SOWN.md. *)

(* A code of land with data, and one of a class with a crop in kharif, as in [Crops_spec.in_kharif]. *)
let[@def] has_data (code : int) = 1 <= code && code <= 13
let[@def] is_kharif (code : int) = code = 8 || code = 10 || code = 11

let no_row : {r : Zone.row | Iarray.length r = 0} = [: :]
let (no_row_is @ total) (c : int) : {u : unit | Zone.pixel no_row c = 15 && Iarray.length no_row = 0} =
  let _ : {r : Zone.row | Iarray.length r = 0} = no_row in Zone.pixel_def no_row c

(* Row [r] of the map of year [j], without a pixel when there is none. *)
let[@def] line (maps : maps) (j : int) (r : int) : Zone.row =
  if 0 <= j && j < Iarray.length maps then
    let i : {i : int | 0 <= i && i < Iarray.length maps} = j in
    let z : Zone.rows = Iarray.Refined.get maps i in
    if 0 <= r && r < Iarray.length z then
      let k : {k : int | 0 <= k && k < Iarray.length z} = r in Iarray.Refined.get z k
    else no_row
  else no_row

(* The code of the pixel in row [r] and column [c] in year [j], 15 when there is none. *)
let[@def] code_at (maps : maps) (j : int) (r : int) (c : int) = Zone.pixel (line maps j r) c

(* The pixel has data in each of the first [n] years. *)
let[@def] rec data_before (maps : maps) (n : int) (r : int) (c : int) =
  if 0 < n then has_data (code_at maps (n - 1) r c) && data_before maps (n - 1) r c else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The common land of season [j] has the pixels with data in each of the eight years from 2017 and in year [j]. *)
let[@def] is_common (maps : maps) (j : int) (r : int) (c : int) =
  data_before maps 8 r c && has_data (code_at maps j r c)

(* All of the common land, or the pixels of it that have a crop in kharif in a year. *)
type part = Common | Sown of int

let[@def] in_part (maps : maps) (j : int) (q : part) (r : int) (c : int) =
  is_common maps j r c && (match q with Common -> true | Sown k -> is_kharif (code_at maps k r c))

(* The first [n] pixels of row [r], each of area [p]. *)
let[@def] rec row_part (maps : maps) (j : int) (q : part) (r : int) (p : int) (n : int) =
  if 0 < n then row_part maps j q r p (n - 1) + (if in_part maps j q r (n - 1) then p else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] height (maps : maps) (j : int) =
  if 0 <= j && j < Iarray.length maps then
    let i : {i : int | 0 <= i && i < Iarray.length maps} = j in
    let z : Zone.rows = Iarray.Refined.get maps i in
    Iarray.length z
  else 0
(* The first [n] rows. *)
let[@def] rec rows_part (maps : maps) (ground : Zone.areas) (j : int) (q : part) (n : int) =
  if 0 < n then
    rows_part maps ground j q (n - 1) + row_part maps j q (n - 1) (Zone.area_at ground (n - 1)) (Iarray.length (line maps j (n - 1)))
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The area of a part of the common land of season [j]. Every pixel of it is in the map of year [j]. *)
let[@def] part_area (maps : maps) (ground : Zone.areas) (j : int) (q : part) =
  rows_part maps ground j q (height maps j)

(* The areas of the first [n] years with a crop in kharif, on the common land of season [j]. *)
let[@def] rec sown_years (maps : maps) (ground : Zone.areas) (j : int) (n : int) =
  if 0 < n then sown_years maps ground j (n - 1) + part_area maps ground j (Sown (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The area sown and the usual area of season [j]. Both are given 8 times, because the usual area is the mean of 8 years,
   and both are missing, -1, when the common land has no area. *)
let[@def] sown_area (maps : maps) (ground : Zone.areas) (j : int) =
  if part_area maps ground j Common <= 0 then -1 else 8 * part_area maps ground j (Sown j)
let[@def] usual_area (maps : maps) (ground : Zone.areas) (j : int) =
  if part_area maps ground j Common <= 0 then -1 else sown_years maps ground j 8

(* How much was compared: the area of the common land of a season, and that of all land of the watershed in its year. The
   common land is part of that land, and what is sown of it is part of the common land. The numbers of a machine wrap around,
   so that this is said beside the two sums. *)
type compared = { common : int; land_ : int }
let[@def] is_compared (a : compared) (maps : maps) (ground : Zone.areas) (j : int) =
  a.common = part_area maps ground j Common && a.land_ = inside maps ground j && 0 <= a.common && a.common <= a.land_
  && (let sown = part_area maps ground j (Sown j) in 0 <= sown && sown <= a.common)
  && (let eight = sown_years maps ground j 8 in 0 <= eight && eight <= 8 * a.common)

(* The list holds the years from [j] up to and without [m]. *)
let[@def] rec are_compared (l : compared list) (maps : maps) (ground : Zone.areas) (j : int) (m : int) =
  match l with
  | [] -> m <= j
  | a :: rest -> j < m && is_compared a maps ground j && are_compared rest maps ground (j + 1) m

(* The season of year [j]: the weather as in [Season_spec.is_season], and the area sown and the
   usual area from the pixels. *)
let[@def] is_season (s : Drought_spec.season) (x : Season_spec.weather) (maps : maps)
    (ground : Zone.areas) (j : int) =
  s.onset = Season_spec.onset_of (cell x.onset j)
  && Iarray.length s.rain = 25 && Iarray.length s.normal = 25 && Iarray.length s.spi = 22
  && Iarray.length s.vci = 22 && Iarray.length s.mai = 22
  && Season_spec.weeks s.rain x.rain j 25 && Season_spec.weeks s.normal x.normal j 25
  && Season_spec.indices s.spi x j 22 && Season_spec.windows s.vci x.vci j 22
  && Season_spec.windows s.mai x.mai j 22
  && s.sown = sown_area maps ground j && s.usual = usual_area maps ground j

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
