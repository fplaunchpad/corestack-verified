(* From an outline, images, daily rain and land cover maps to the drought classes of each year. Definition.

   The land comes from the pixels of the land cover maps as in [Pixel_spec], which native/whole takes: a value for each
   pixel of 10 m, -1 outside the watershed. Which pixels these are is the matter of native/source/whole. *)
open Weather_spec

(* The map of a year, [width] values for each row. *)
type map = { year : int; values : int iarray }

type input = {
  weather : Weather_spec.input;
  maps : map list;
  width : int;
  ground : int iarray;   (* the area of a pixel of each row in square centimetres *)
}

let[@def] rec values (l : map list) : int iarray list = match l with [] -> [] | m :: rest -> m.values :: values rest

(* The maps are those of the seasons from [j] on, year by year. *)
let[@def] rec same_years (l : map list) (s : season iarray) (j : int) =
  match l with [] -> j = Iarray.length s | m :: rest -> j < Iarray.length s && m.year = (season_at s j).year && same_years rest s
    (j + 1)

(* Year [j]: the numbers of its season are exact, its sown and usual land are those of the pixels, both given 8 times,
   and the labels of the weeks, the classes of the windows and the longest dry spell are those of [Drought_spec]. *)
let[@def] is_drought (i : Weather_spec.input) (l : lists) (maps : Pixel_spec.maps) (ground : Stages.Zone.areas)
  (d : Season_join.drought) (j : int) =
  Shared_season.is_exact i l j d.season
  && d.season.sown = (if Pixel_spec.kharif maps ground j < 0 then -1 else 8 * Pixel_spec.kharif maps ground j)
  && d.season.usual = Pixel_spec.kharif_sum maps ground 8
  && Pixel_kernel.same d.labels (Season_spec.labels d.season) && Pixel_kernel.same d.windows (Season_spec.classes d.season)
  && d.dry_spell = Season_spec.spell d.season

(* The list holds the years from [j] up to and without [m]. *)
let[@def] rec are_droughts (i : Weather_spec.input) (l : lists) (maps : Pixel_spec.maps) (ground : Stages.Zone.areas)
    (ds : Season_join.drought list) (j : int) (m : int) =
  match ds with [] -> m <= j | d :: rest -> j < m && is_drought i l maps ground d j && are_droughts i l maps ground rest (j + 1) m

type figures = { lists : lists; weather : Season_spec.weather; pixels : Pixel_kernel.answer }

type answer =
  | No_weather of condition   (* what is wrong with the images, the rain or the place *)
  | Other_years               (* the maps are not those of the seasons *)
  | No_land                   (* the finished stages found no figures for the maps, for a reason that they do not give *)
  | Figures of figures

let[@def] is_answer (i : input) (a : answer) =
  match a with
  | No_weather c -> not (satisfies i.weather c)
  | Other_years -> good i.weather && not (same_years i.maps i.weather.seasons 0)
  | No_land -> good i.weather && same_years i.maps i.weather.seasons 0
  | Figures f ->
    good i.weather && same_years i.maps i.weather.seasons 0
    && are_lists i.weather f.lists && is_weather i.weather f.lists f.weather
    && Pixel_spec.maps_read f.pixels.maps (values i.maps) i.width 0 && Pixel_spec.ground_reads f.pixels.ground i.ground 0
    && f.pixels.crops.accepted && Pixel_spec.are_years f.pixels.crops.of_years f.pixels.maps f.pixels.ground 0
      (count i.weather.seasons)
    && Crops_spec.all_right 0 (Crops_spec.largest 0 f.pixels.crops.of_years) f.pixels.crops.of_years f.pixels.crops.figures
    && are_droughts i.weather f.lists f.pixels.maps f.pixels.ground f.pixels.drought 0 (count i.weather.seasons)
