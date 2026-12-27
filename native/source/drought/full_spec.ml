(* From the land cover maps, the images and the daily rain to the weekly drought classes and the other figures of a watershed.
   Definition. The cropland pixels and the week of onset are worked out, and not given.

   What a stage of the way says is said by its own definitions: [Cropland_spec], [Onset_spec], [Weather_spec], [Grounded_spec] with
   the ground areas, and [Grounded_season], which joins the last two.
   Here it is said what each of them is asked. Anything that two of them read is given once: the maps, their years,
   the outline, and the grids of the images and of the rain. *)
module C = Cropland_spec
module O = Onset_spec
module W = Weather_spec
module S = Source_spec
module G = Grounded_spec
module J = Grounded_season
module H = Onset_handover
module N = Shared_whole

(* {1 What is given} *)

(* For all watersheds: the maps of 2017, 2018 and so on, the images, the daily rain, and the settings of the indices. *)
type region = {
  covers : S.cover list;
  grid : Cells_spec.Outline_spec.grid;   (* of the images *)
  images : Cells_spec.part;              (* the rows and columns of it that they have *)
  rain_part : Cells_spec.part;           (* those of the rain grid that the rain has *)
  first_green : int; ndvi : Indices_spec.images; ndwi : Indices_spec.images; clear : Indices_spec.images;
  first_water : int; et : Indices_spec.images; pet : Indices_spec.images;
  first_rain : int; rain : Indices_spec.images;
  cloudy_years : bool; least : int;
  days : H.days;                         (* the rain of the days for the onset, with 10 cells more on each side *)
}

(* For one watershed. [rain] and [et] are those of the runoff and the water balance, as in [Source_spec.climate]. *)
type place = {
  name : string;
  outline : S.outline;
  soil : N.sheet;
  slope : N.sheet;
  bins : S.bins;
  climate : string;                      (* the name that [rain] and [et] have *)
  rain : int iarray;
  et : int iarray;
}

(* {1 What the stages are asked} *)

(* The maps for the cropland: the first eight, which are those of 2017 to 2024. A grid in fractions has no such form. *)
let[@def] binary_of (x : N.number) : C.binary = match x with Binary (m, e) -> { m; e } | Fraction _ -> { m = 0; e = 0 }
let[@def] is_binary (x : N.number) = match x with Binary _ -> true | Fraction _ -> false
let[@def] frame_of (f : N.frame) : C.frame =
  { left = binary_of f.left; top = binary_of f.top; wide = binary_of f.wide; high = binary_of f.high }
let[@def] rec first_maps (l : S.cover list) (n : int) : C.cover list =
  match l with
  | [] -> []
  | t :: rest -> if 0 < n then { year = t.year; frame = frame_of t.frame; raster = t.raster } :: first_maps rest (n - 1) else []
let[@def] rec all_binary (l : S.cover list) (n : int) =
  match l with
  | [] -> true
  | t :: rest -> n <= 0 || (is_binary t.frame.left && is_binary t.frame.top && is_binary t.frame.wide && is_binary t.frame.high
      && all_binary rest (n - 1))
let[@def] maps_of (g : region) : C.input = { covers = first_maps g.covers 8; grid = g.grid; images = g.images }

(* The images and the rain, with these flags for the cropland and these seasons. *)
let[@def] sky_of (g : region) (p : place) (flags : int iarray) (seasons : W.season iarray) : W.input =
  { name = p.name; site = { region = S.region_of p.outline; degree = N.Exact.degree (); grid = g.grid; images = g.images;
      rain = g.rain_part; cropland = flags };
    first_green = g.first_green; ndvi = g.ndvi; ndwi = g.ndwi; clear = g.clear; first_water = g.first_water; et = g.et;
        pet = g.pet;
    first_rain = g.first_rain; rain = g.rain; cloudy_years = g.cloudy_years; least = g.least; seasons }

(* The files of the watershed. [G.input] has a place for the weather. It is worked out, so what stands in that place is not read:
   [Grounded_season] puts the weather of the images there, and no refusal of the files depends on it. *)
let[@def] files_of (g : region) (p : place) : G.input =
  let a : int iarray = p.rain in
  { name = p.name; outline = p.outline; covers = g.covers; soil = p.soil; slope = p.slope; bins = p.bins;
    climate = { name = p.climate; rain = p.rain; et = p.et;
      weather = { rain = a; normal = a; spi = a; spi_known = a; vci = a; mai = a; onset = a } } }

let[@def] joined_of (g : region) (p : place) (flags : int iarray) (seasons : W.season iarray) : J.input =
  { files = files_of g p; sky = sky_of g p flags seasons }

(* A season for each map, from 2017 on. *)
let[@def] are_seasons (g : region) (l : W.season iarray) =
  Iarray.length l = S.years_of g.covers && W.one_a_year l 2017 (Iarray.length l) && W.good_seasons l (Iarray.length l)

(* The first [n] seasons have the week of [o] for their year. *)
let[@def] rec weeks_in (o : O.input) (l : W.season iarray) (n : int) =
  if 0 < n then (W.season_at l (n - 1)).onset = (O.season o (36 + (n - 1))).week && weeks_in o l (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 How much data the cropland rests on}

   A pixel of the watershed without a map pixel with data in one of the eight years would be taken as other land, or be judged
   by the other years. So the watershed is refused. How many map pixels a pixel should have is not laid down in rule.md of
   native/cropland, so none is refused for few of them. The least number is in the answer. *)

(* The places in the images of the pixels of the watershed: the pixels for which [Cells_spec] lists a rain cell. [region] is
   projected. *)
let[@def] rec spots_row (s : Cells_spec.site) (region : Cells_spec.Outline_spec.region) (r : int) (c : int) (rest : int list)
    : int list =
  if 0 <= c && c < s.images.across then
    if Cells_spec.Outline_spec.belongs s.grid region (s.images.row + r) (s.images.col + c)
    then Cells_spec.place s.images r c :: spots_row s region r (c + 1) rest else spots_row s region r (c + 1) rest
  else rest
[@@decreases let c : int = c in if 0 <= c && c < s.images.across then s.images.across - c else 0]
let[@def] rec spots_from (s : Cells_spec.site) (region : Cells_spec.Outline_spec.region) (r : int) : int list =
  if 0 <= r && r < s.images.down then spots_row s region r 0 (spots_from s region (r + 1)) else []
[@@decreases let r : int = r in if 0 <= r && r < s.images.down then s.images.down - r else 0]
let[@def] spots (s : Cells_spec.site) : int list = spots_from s (Cells_spec.flat_region s.degree s.region) 0

let[@def] rec all_seen (seen : int iarray) (l : int list) = match l with [] -> true | k :: rest -> Values.item seen k = 8
  && all_seen seen rest
let[@def] rec has (l : int list) (k : int) = match l with [] -> false | v :: rest -> v = k || has rest k

(* [n] is the least number at the places of the list. *)
let[@def] rec none_below (known : int iarray) (l : int list) (n : int) =
  match l with [] -> true | k :: rest -> n <= Values.item known k && none_below known rest n
let[@def] rec one_has (known : int iarray) (l : int list) (n : int) =
  match l with [] -> false | k :: rest -> n = Values.item known k || one_has known rest n
let[@def] is_least (known : int iarray) (l : int list) (n : int) = none_below known l n && one_has known l n

(* {1 The answer} *)

type refusal =
  | Fractions                      (* the grid of one of the first eight maps is given in fractions *)
  | No_cropland of C.condition     (* what is wrong with these maps or with the place of the images *)
  | No_weather of W.condition      (* what is wrong with the images, the rain, the years or the outline *)
  | Not_seen of int                (* the pixel at this place in the images is in the watershed and has data in
      fewer than eight years *)
  | Other_rain                     (* the two records of rain differ, as in [Onset_handover] *)
  | No_onset of O.condition        (* what is wrong with the rain for the onset *)
  | No_files of G.refusal          (* what is wrong with the files of the watershed, or a row of it without a ground area *)

type figures = {
  lists : W.lists;                 (* the cropland pixels and the rain cells *)
  least_known : int;               (* the least number of map pixels with data, over eight years, in a pixel of the watershed *)
  onsets : O.season list;          (* for each year the day and week of onset, with its mark *)
  weather : Season_spec.weather;
  figures : S.figures;             (* the drought classes, crops, runoff and balance *)
}

type answer = Refused of refusal | Figures of figures

(* The answer, with the three numbers of each pixel of the images, the seasons and the rain cells. They are empty when a refusal
   comes before they are known. The seasons of a refusal have no onset yet, and so -1. *)
type result = { pixels : C.figures; seasons : W.season iarray; cells : int iarray; answer : answer }

let[@def] question (g : region) (p : place) (z : result) : O.input =
  H.question (sky_of g p z.pixels.cropland z.seasons) z.cells g.days

let[@def] cells_right (g : region) (p : place) (z : result) =
  let s : Cells_spec.site = (sky_of g p z.pixels.cropland z.seasons).site in
  Cells_spec.holds z.cells (Cells_spec.listed s Every) 0

(* A refusal names something that does not hold. *)
let[@def] refusal_right (g : region) (p : place) (z : result) (f : refusal) =
  let i : W.input = sky_of g p z.pixels.cropland z.seasons in
  match f with
  | Fractions -> not (all_binary g.covers 8)
  | No_cropland c -> not (C.satisfies (maps_of g) c)
  | No_weather c -> C.right (maps_of g) (Pixels z.pixels) && are_seasons g z.seasons && not (W.satisfies i c)
  | Not_seen k -> C.right (maps_of g) (Pixels z.pixels) && has (spots i.site) k && not (Values.item z.pixels.seen k = 8)
  | Other_rain -> are_seasons g z.seasons && cells_right g p z
    && not (H.same_rain i (question g p z) (O.year_count (question g p z)))
  | No_onset c -> are_seasons g z.seasons && cells_right g p z && not (O.satisfies (question g p z) c)
  | No_files f -> G.refusal_right (files_of g p) f

let[@def] figures_right (g : region) (p : place) (z : result) (f : figures) =
  let i : W.input = sky_of g p z.pixels.cropland z.seasons in
  all_binary g.covers 8 && C.right (maps_of g) (Pixels z.pixels) && are_seasons g z.seasons && cells_right g p z
  && all_seen z.pixels.seen (spots i.site) && is_least z.pixels.known (spots i.site) f.least_known
  && H.same_rain i (question g p z) (O.year_count (question g p z)) && O.right (question g p z) (Onsets f.onsets)
  && weeks_in (question g p z) z.seasons (Iarray.length z.seasons)
  && J.is_answer (joined_of g p z.pixels.cropland z.seasons) (Answer (f.lists, f.weather, Figures f.figures))

(* The whole contract. *)
let[@def] right (g : region) (p : place) (z : result) =
  match z.answer with Refused f -> refusal_right g p z f | Figures f -> figures_right g p z f
