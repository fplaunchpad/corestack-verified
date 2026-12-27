(* The weather of the seasons of a watershed from its images and daily rain. Definition.

   All seasons take their numbers from one record, so that they are of one place. Season [j] is the one of the
   year [j] years after the first, and reads no image of a later year. *)
open Indices_spec
open Cells_spec

(* The year of a season, the bounds of the gamma distribution for each of its windows in billionths, and the
   standard week in which the rains set in, -1 when they did not. *)
type season = { year : int; low : int iarray; high : int iarray; onset : int }

(* Records as in [Indices_season.input]: images from the first year named to the last season. *)
type input = {
  name : string;
  site : site;
  first_green : int; ndvi : images; ndwi : images; clear : images;
  first_water : int; et : images; pet : images;
  first_rain : int; rain : images;
  cloudy_years : bool; least : int;
  seasons : season iarray;
}

let[@def] count (l : season iarray) = Iarray.length l

let[@def] season_at (l : season iarray) (j : int) : season =
  if 0 <= j && j < Iarray.length l then let j : {j : int | 0 <= j && j < Iarray.length l} = j in Iarray.Refined.get l j
  else { year = 0; low = [: :]; high = [: :]; onset = -1 }

let[@def] first (i : input) = (season_at i.seasons 0).year
let[@def] last (i : input) = first i + count i.seasons - 1

(* {1 The numbers} *)

(* The cropland pixels, and the rain cell of every pixel. *)
type lists = { crop : int iarray; cells : int iarray }

let[@def] are_lists (i : input) (l : lists) = holds l.crop (listed i.site Crop) 0 && holds l.cells (listed i.site Every) 0

(* What the rules for the indices read for season [j]. The onset and the land sown are not their affair. *)
let[@def] read_for (i : input) (l : lists) (j : int) : Indices_season.input =
  let s : season = season_at i.seasons j in
  { year = s.year; first_green = i.first_green; ndvi = i.ndvi; ndwi = i.ndwi; clear = i.clear; green_pixels = size i.site.images;
    first_water = i.first_water; et = i.et; pet = i.pet; water_pixels = size i.site.images;
    first_rain = i.first_rain; rain = i.rain; rain_cells = size i.site.rain; crop = l.crop; cells = l.cells;
    g_low = s.low; g_high = s.high; cloudy_years = i.cloudy_years; least = i.least; onset = -1; sown = -1; usual = -1 }

(* The arrays of [Season_spec.weather]. *)
type kind = Week_rain | Week_normal | Index | Index_known | Greenness | Moist | Set_in

(* [q] is number [m] of season [j]. Weeks are the 52 standard weeks, and those outside 19 to 43 are in no season
   and have -1. Window [m] starts in week 19 + m. Of the SPI only its side of -1.5 is known, so it is given as
   -1.501 or -1.5. One that is not decided is not known, and has -100 where a missing one has 0. *)
let[@def] number (i : input) (l : lists) (kind : kind) (j : int) (m : int) (q : int) =
  match kind with
  | Week_rain -> if 18 <= m && m < 43 then Indices_season.right (read_for i l j) Rain (m - 18) q else q = -1
  | Week_normal -> if 18 <= m && m < 43 then Indices_season.right (read_for i l j) Normal (m - 18) q else q = -1
  | Index -> q = (match Indices_season.verdict_in (read_for i l j) m with
    | Low -> -15_010 | Not_low -> -15_000 | Missing -> 0 | Open -> -1_000_000)
  | Index_known -> q = (match Indices_season.verdict_in (read_for i l j) m with Low | Not_low -> 1 | Missing | Open -> 0)
  | Greenness -> Indices_season.right (read_for i l j) Vci m q
  | Moist -> Indices_season.right (read_for i l j) Mai m q
  | Set_in -> q = (season_at i.seasons j).onset

(* The numbers of a year, and those of [j] years. *)
let[@def] wide (kind : kind) = match kind with Week_rain | Week_normal -> 52 | Index | Index_known | Greenness | Moist -> 22
  | Set_in -> 1
let[@def] start (kind : kind) (j : int) =
  match kind with Week_rain | Week_normal -> 52 * j | Index | Index_known | Greenness | Moist -> 22 * j | Set_in -> j

(* The numbers that the later stages take. *)
let[@def] lowest (kind : kind) = match kind with Index -> -1_000_000 | Index_known -> 0 | _ -> -1
let[@def] highest_ (kind : kind) =
  match kind with Week_rain | Week_normal -> 1_000_000_000 | Index -> 1_000_000 | Index_known -> 1 | Greenness -> 10_000
    | Moist -> 100_000 | Set_in -> 53

(* The first [n] numbers of season [j], which begin at place [from]. *)
let[@def] rec year_has (i : input) (l : lists) (kind : kind) (a : int iarray) (from : int) (j : int) (n : int) =
  if 0 < n then
    number i l kind j (n - 1) (Join_spec.cell a (from + (n - 1)))
    && lowest kind <= Join_spec.cell a (from + (n - 1)) && Join_spec.cell a (from + (n - 1)) <= highest_ kind
    && year_has i l kind a from j (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first [j] seasons. *)
let[@def] rec years_have (i : input) (l : lists) (kind : kind) (a : int iarray) (j : int) =
  if 0 < j then year_has i l kind a (start kind (j - 1)) (j - 1) (wide kind) && years_have i l kind a (j - 1) else true
[@@decreases let j : int = j in if 0 < j then j else 0]

let[@def] filled (i : input) (l : lists) (kind : kind) (a : int iarray) (years : int) =
  Iarray.length a = start kind years && years_have i l kind a years

let[@def] is_weather (i : input) (l : lists) (x : Season_spec.weather) =
  filled i l Week_rain x.rain (count i.seasons) && filled i l Week_normal x.normal (count i.seasons)
  && filled i l Index x.spi (count i.seasons) && filled i l Index_known x.spi_known (count i.seasons)
  && filled i l Greenness x.vci (count i.seasons) && filled i l Moist x.mai (count i.seasons)
  && filled i l Set_in x.onset (count i.seasons)

(* {1 What is refused} *)

type condition =
  | Years     (* 8 to 80 seasons, one a year, from 1900 to 2100, and each record begins in time *)
  | Place     (* units and parts of the grids have a size *)
  | Reach     (* the images reach around the outline *)
  | Records   (* each record has all its images, and each of them has a number for each pixel or cell, or none *)
  | Land      (* each pixel of the images is cropland or not *)
  | Bounds    (* there are two bounds for each window, in order, and a week for the onset *)
  | Pixels    (* the watershed has 1 to 100,000 pixels *)
  | Cells     (* the rain record has the cell under each of them *)

(* The first [n] seasons are those of the years from [year] on. *)
let[@def] rec one_a_year (l : season iarray) (year : int) (n : int) =
  if 0 < n then (season_at l (n - 1)).year = year + (n - 1) && one_a_year l year (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] good_season (s : season) =
  Iarray.length s.low = 22 && Iarray.length s.high = 22 && Indices_season.all_in s.low 0 1_000_000_000 22
  && Indices_season.all_in s.high 0 1_000_000_000 22 && Indices_season.ordered s.low s.high 22 && -1 <= s.onset && s.onset <= 53
let[@def] rec good_seasons (l : season iarray) (n : int) =
  if 0 < n then good_season (season_at l (n - 1)) && good_seasons l (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec length (l : int list) : Bigint.t = match l with [] -> 0Z | _ :: rest -> Bigint.( + ) 1Z (length rest)
let[@def] rec none_missing (l : int list) = match l with [] -> true | v :: rest -> 0 <= v && none_missing rest

let[@def] satisfies (i : input) (c : condition) =
  match c with
  | Years -> 8 <= count i.seasons && count i.seasons <= 80 && 1900 <= first i && first i <= 2100 && last i <= 2100
    && one_a_year i.seasons (first i) (count i.seasons)
    && 1900 <= i.first_green && i.first_green <= first i && 1900 <= i.first_water && i.first_water <= first i
    && 1900 <= i.first_rain && i.first_rain < first i
  | Place -> Bigint.( < ) 0Z i.site.degree && good_part i.site.images && good_part i.site.rain
  | Reach -> reached i.site
  | Records -> Indices_season.has_images i.ndvi 23 i.first_green (last i) (size i.site.images)
    && Indices_season.has_images i.ndwi 23 i.first_green (last i) (size i.site.images)
    && Indices_season.has_images i.clear 23 i.first_green (last i) (size i.site.images)
    && Indices_season.has_images i.et 23 i.first_water (last i) (size i.site.images)
    && Indices_season.has_images i.pet 23 i.first_water (last i) (size i.site.images)
    && Indices_season.has_images i.rain 366 i.first_rain (last i) (size i.site.rain)
  | Land -> Iarray.length i.site.cropland = size i.site.images && Indices_season.all_in i.site.cropland 0 1
    (Iarray.length i.site.cropland)
  | Bounds -> 1 <= i.least && good_seasons i.seasons (count i.seasons)
  | Pixels -> Bigint.( <= ) 1Z (length (listed i.site Every)) && Bigint.( <= ) (length (listed i.site Every)) 100_000Z
  | Cells -> none_missing (listed i.site Every)

let[@def] good (i : input) =
  satisfies i Years && satisfies i Place && satisfies i Reach && satisfies i Records && satisfies i Land && satisfies i Bounds
  && satisfies i Pixels && satisfies i Cells

type answer = Refused of condition | Weather of lists * Season_spec.weather

(* A refusal names a condition that does not hold, and carries no numbers. *)
let[@def] right (i : input) (a : answer) =
  match a with
  | Refused c -> not (satisfies i c)
  | Weather (l, x) -> good i && are_lists i l && is_weather i l x && Season_spec.good_weather x (count i.seasons)
