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

(* The rules for the indices and for the onset take the range of the greenness from 2000 on and the normal rain from 1981 on. A record
   that begins in another year would give other numbers without a sign of it. The evapotranspiration has no such year: only the
   season itself is read. *)
let[@def] starts (g : region) = g.first_green = 2000 && g.first_rain = 1981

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
(* The first place of the list with data in fewer than eight years, and -1 when there is none. *)
let[@def] rec lacking (seen : int iarray) (l : int list) : int =
  match l with [] -> -1 | k :: rest -> if Values.item seen k = 8 then lacking seen rest else k
let[@def] rec has (l : int list) (k : int) = match l with [] -> false | v :: rest -> v = k || has rest k

(* [n] is the least number at the places of the list. *)
let[@def] rec none_below (known : int iarray) (l : int list) (n : int) =
  match l with [] -> true | k :: rest -> n <= Values.item known k && none_below known rest n
let[@def] rec one_has (known : int iarray) (l : int list) (n : int) =
  match l with [] -> false | k :: rest -> n = Values.item known k || one_has known rest n
let[@def] is_least (known : int iarray) (l : int list) (n : int) = none_below known l n && one_has known l n

(* {1 Certain classes}

   A missing index counts as normal, so a class can stand for "not known". [Certain] has the definition. *)
let[@def] rec same_bools (a : bool list) (b : bool list) =
  match a, b with [], [] -> true | x :: a, y :: b -> x = y && same_bools a b | _ -> false
let[@def] same_marks (a : Certain.marks) (b : Certain.marks) = same_bools a.windows b.windows && same_bools a.weeks b.weeks
let[@def] rec all_marked (ds : Season_join.drought list) (ms : Certain.marks list) =
  match ds, ms with
  | [], [] -> true
  | d :: ds, m :: ms -> same_marks m (Certain.marks d.season) && all_marked ds ms
  | _ -> false
let[@def] marked (f : S.figures) (ms : Certain.marks list) =
  match f.dry with Some d -> all_marked d.drought ms | None -> (match ms with [] -> true | _ :: _ -> false)

(* {1 The answer} *)

type refusal =
  | Fractions                      (* the grid of one of the first eight maps is given in fractions *)
  | Other_start                    (* the greenness does not begin in 2000, or the rain of the indices not in 1981 *)
  | No_cropland of C.condition     (* what is wrong with these maps or with the place of the images *)
  | No_weather of W.condition      (* what is wrong with the images, the rain, the years or the outline *)
  | Not_seen of int                (* the first pixel of the watershed with data in fewer than eight years, by its place in
      the images: from north to south, and from west to east in a row *)
  | Other_rain                     (* the two records of rain differ, as in [Onset_handover] *)
  | No_onset of O.condition        (* what is wrong with the rain for the onset *)
  | No_files of G.refusal          (* what is wrong with the files of the watershed, or a row of it without a ground area *)

type figures = {
  lists : W.lists;                 (* the cropland pixels and the rain cells *)
  least_known : int;               (* the least number of map pixels with data, over eight years, in a pixel of the watershed *)
  onsets : O.season list;          (* for each year the day and week of onset, with its mark *)
  weather : Season_spec.weather;
  figures : S.figures;             (* the drought classes, crops, runoff and balance *)
  certain : Certain.marks list;    (* for each season, which of its classes would be the same whatever the missing indices were *)
}

type answer = Refused of refusal | Figures of figures

(* The answer, with the three numbers of each pixel of the images, the seasons and the rain cells. [beside] says which of them
   stand beside a refusal. *)
type result = { pixels : C.figures; seasons : W.season iarray; cells : int iarray; answer : answer }

let[@def] question (g : region) (p : place) (z : result) : O.input =
  H.question (sky_of g p z.pixels.cropland z.seasons) z.cells g.days

let[@def] cells_right (g : region) (p : place) (z : result) =
  let s : Cells_spec.site = (sky_of g p z.pixels.cropland z.seasons).site in
  Cells_spec.holds z.cells (Cells_spec.listed s Every) 0

(* The first [n] seasons have no onset yet. *)
let[@def] rec undated (l : W.season iarray) (n : int) =
  if 0 < n then (W.season_at l (n - 1)).onset = -1 && undated l (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* What stands beside a refusal: all that is known when it is found. Without cropland it is nothing. Then come the cropland and the
   seasons, which have -1 for the onset until it is worked out, and the rain cells once the outline has given them. *)
let[@def] beside (g : region) (p : place) (z : result) (f : refusal) =
  let n : int = Iarray.length z.seasons in
  let made : bool = C.right (maps_of g) (Pixels z.pixels) && are_seasons g z.seasons in
  let early : bool = Iarray.length z.cells = 0 && undated z.seasons n in
  let late : bool = cells_right g p z && weeks_in (question g p z) z.seasons n in
  match f with
  | Fractions | Other_start | No_cropland _ -> Iarray.length z.pixels.cropland = 0 && Iarray.length z.pixels.seen = 0
    && Iarray.length z.pixels.known = 0 && n = 0 && Iarray.length z.cells = 0
  | No_weather _ -> made && (early || late)
  | Not_seen _ -> made && early
  | No_onset _ -> made && cells_right g p z && undated z.seasons n
  | Other_rain | No_files _ -> made && late

(* A refusal names something that does not hold. When more than one thing does not, it is not said which is named. *)
let[@def] reason (g : region) (p : place) (z : result) (f : refusal) =
  let i : W.input = sky_of g p z.pixels.cropland z.seasons in
  match f with
  | Fractions -> not (all_binary g.covers 8)
  | Other_start -> not (starts g)
  | No_cropland c -> not (C.satisfies (maps_of g) c)
  | No_weather c -> not (W.satisfies i c)
  | Not_seen k -> has (spots i.site) k && not (Values.item z.pixels.seen k = 8) && lacking z.pixels.seen (spots i.site) = k
  | Other_rain -> not (H.same_rain i (question g p z) (O.year_count (question g p z)))
  | No_onset c -> not (O.satisfies (question g p z) c)
  | No_files f -> G.refusal_right (files_of g p) f
let[@def] refusal_right (g : region) (p : place) (z : result) (f : refusal) = beside g p z f && reason g p z f

let[@def] figures_right (g : region) (p : place) (z : result) (f : figures) =
  let i : W.input = sky_of g p z.pixels.cropland z.seasons in
  all_binary g.covers 8 && starts g && C.right (maps_of g) (Pixels z.pixels) && are_seasons g z.seasons && cells_right g p z
  && all_seen z.pixels.seen (spots i.site) && is_least z.pixels.known (spots i.site) f.least_known
  && H.same_rain i (question g p z) (O.year_count (question g p z)) && O.right (question g p z) (Onsets f.onsets)
  && weeks_in (question g p z) z.seasons (Iarray.length z.seasons)
  && J.is_answer (joined_of g p z.pixels.cropland z.seasons) (Answer (f.lists, f.weather, Figures f.figures))
  && marked f.figures f.certain

(* The whole contract. *)
let[@def] right (g : region) (p : place) (z : result) =
  match z.answer with Refused f -> refusal_right g p z f | Figures f -> figures_right g p z f
