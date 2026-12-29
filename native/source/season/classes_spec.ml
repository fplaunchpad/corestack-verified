(* From an outline, images, daily rain and land cover maps to the drought classes of each year. Definition.

   The land comes from the pixels of the land cover maps as in [Pixel_spec], which native/whole takes: a value for each
   pixel of 10 m, -1 outside the watershed. Which pixels these are is the matter of native/source/whole. *)
open Weather_spec

(* The map of a year, [width] values for each row. *)
type map = { year : int; values : int iarray }

type input = {
  name : string;         (* the watershed of the maps *)
  weather : Weather_spec.input;
  maps : map list;
  width : int;
  ground : int iarray;   (* the area of a pixel of each row in square centimetres *)
}

(* The two names are the same, byte by byte, and not empty. *)
module Text = Areas.Outline_map
let[@def] byte_of (s : string) (i : int) =
  if 0 <= i && i < Text.size s then let i : {i : int | 0 <= i && i < Text.size s} = i in Text.code (Text.byte s i) else -1
let[@def] rec same_bytes (a : string) (b : string) (n : int) =
  if 0 < n then byte_of a (n - 1) = byte_of b (n - 1) && same_bytes a b (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] same_name (a : string) (b : string) = 1 <= Text.size a && Text.size a = Text.size b && same_bytes a b (Text.size a)

let[@def] rec values (l : map list) : int iarray list = match l with [] -> [] | m :: rest -> m.values :: values rest

(* The maps are those of the seasons from [j] on, year by year. *)
let[@def] rec same_years (l : map list) (s : season iarray) (j : int) =
  match l with [] -> j = Iarray.length s | m :: rest -> j < Iarray.length s && m.year = (season_at s j).year && same_years rest s
    (j + 1)

(* {1 What the land stages take} *)

(* Each map has [n] values. *)
let[@def] rec sized (l : map list) (n : int) = match l with [] -> true | m :: rest -> Iarray.length m.values = n && sized rest n
let[@def] good_sizes (i : input) =
  0 <= i.width && i.width <= 40_000 && Iarray.length i.ground <= 40_000
  && Indices_season.all_in i.ground 1 2_000_000_000 (Iarray.length i.ground)
  && sized i.maps (i.width * Iarray.length i.ground)

(* The land of the first [n] pixels of a row that begins at place [from], and of the first [n] rows. A pixel inside has a value of
   at least 0, whatever it says. *)
let[@def] rec row_land (v : int iarray) (from : int) (area : int) (n : int) =
  if 0 < n then row_land v from area (n - 1) + (if 0 <= Join_spec.cell v (from + (n - 1)) then area else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec land_in (v : int iarray) (width : int) (ground : int iarray) (n : int) =
  if 0 < n then land_in v width ground (n - 1) + row_land v (width * (n - 1)) (Values.item ground (n - 1)) width else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec map_at (l : map list) (j : int) : map option =
  match l with [] -> None | m :: rest -> if j = 0 then Some m else map_at rest (j - 1)

type no_land =
  | Sizes         (* a map without a value for each pixel, a row without an area, or more than 40,000 rows or columns *)
  | Large of int  (* the map of this year has more than 10,000 km2 *)

let[@def] lacks (i : input) (l : no_land) =
  match l with
  | Sizes -> good_sizes i = false
  | Large j -> good_sizes i && (match map_at i.maps j with None -> false
      | Some m -> 100_000_000_000_000 < land_in m.values i.width i.ground (Iarray.length i.ground))

(* {1 The answer} *)

(* Year [j]: the numbers of its season are exact, its area sown and its usual area are those of the common land of the season
   by the rule of ../AREA_SOWN.md, both given 8 times,
   and the labels of the weeks, the classes of the windows and the longest dry spell are those of [Drought_spec]. *)
let[@def] is_drought (i : Weather_spec.input) (l : lists) (maps : Pixel_spec.maps) (ground : Stages.Zone.areas)
  (d : Season_join.drought) (j : int) =
  Shared_season.is_exact i l j d.season
  && d.season.sown = Pixel_spec.sown_area maps ground j && d.season.usual = Pixel_spec.usual_area maps ground j
  && Pixel_kernel.same d.labels (Season_spec.labels d.season) && Pixel_kernel.same d.windows (Season_spec.classes d.season)
  && d.dry_spell = Season_spec.spell d.season

(* The list holds the years from [j] up to and without [m]. *)
let[@def] rec are_droughts (i : Weather_spec.input) (l : lists) (maps : Pixel_spec.maps) (ground : Stages.Zone.areas)
    (ds : Season_join.drought list) (j : int) (m : int) =
  match ds with [] -> m <= j | d :: rest -> j < m && is_drought i l maps ground d j && are_droughts i l maps ground rest (j + 1) m

type figures = { lists : lists; weather : Season_spec.weather; pixels : Pixel_kernel.answer }

type answer =
  | No_weather of condition   (* what is wrong with the images, the rain or the place *)
  | Other_name                (* the maps are of another watershed than the images and the onset *)
  | Other_years               (* the maps are not those of the seasons *)
  | No_land of no_land        (* what is wrong with the maps or the areas *)
  | Figures of figures

let[@def] is_answer (i : input) (a : answer) =
  match a with
  | No_weather c -> not (satisfies i.weather c)
  | Other_name -> not (same_name i.name i.weather.name)
  | Other_years -> good i.weather && not (same_years i.maps i.weather.seasons 0)
  | No_land l -> good i.weather && same_years i.maps i.weather.seasons 0 && lacks i l
  | Figures f ->
    same_name i.name i.weather.name && good i.weather && same_years i.maps i.weather.seasons 0
    && are_lists i.weather f.lists && is_weather i.weather f.lists f.weather
    && Pixel_spec.maps_read f.pixels.maps (values i.maps) i.width 0 && Pixel_spec.ground_reads f.pixels.ground i.ground 0
    && f.pixels.crops.accepted && Pixel_spec.are_years f.pixels.crops.of_years f.pixels.maps f.pixels.ground 0
      (count i.weather.seasons)
    && Crops_spec.all_right 0 (Crops_spec.largest 0 f.pixels.crops.of_years) f.pixels.crops.of_years f.pixels.crops.figures
    && are_droughts i.weather f.lists f.pixels.maps f.pixels.ground f.pixels.drought 0 (count i.weather.seasons)
    && Pixel_spec.are_compared f.pixels.compared f.pixels.maps f.pixels.ground 0 (count i.weather.seasons)
