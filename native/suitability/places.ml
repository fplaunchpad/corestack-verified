(* The definition in other words: where each number of the result comes from.

   The labels of a pixel come from the numbers at its place in the maps. Its distances come
   from the nearest "yes" pixel. The pixels of a site are counted by columns here, and by
   rows in the definition. *)
open Values
open Spec
open Laws
open Meaning

let constants : {u : unit | no_value = -2_000_000_000 && no_code = -1 && absent = -1 && unlisted = -1 && rain = 0 && temperature = 1 &&
    aridity = 2 && evapotranspiration = 3 && topsoil_ph = 4 && topsoil_carbon = 5 && topsoil_cec = 6 &&
    topsoil_density = 7 && subsoil_ph = 8 && subsoil_carbon = 9 && subsoil_cec = 10 && subsoil_density = 11 &&
    elevation = 12 && slope = 13 && aspect = 14 && ndvi = 15 && road = 16 && stream = 17 && settlement = 18 &&
    topsoil_texture = 0 && subsoil_texture = 1 && drainage = 2 && water = 3 && land_cover = 4 && nowhere =
    4_000_000_000_000} =
  let _no_value = no_value in let _no_code = no_code in let _absent = absent in let _unlisted = unlisted in let
  _rain = rain in let _temperature = temperature in let _aridity = aridity in let _evapotranspiration =
  evapotranspiration in let _topsoil_ph = topsoil_ph in let _topsoil_carbon = topsoil_carbon in let _topsoil_cec
  = topsoil_cec in let _topsoil_density = topsoil_density in let _subsoil_ph = subsoil_ph in let _subsoil_carbon
  = subsoil_carbon in let _subsoil_cec = subsoil_cec in let _subsoil_density = subsoil_density in let _elevation
  = elevation in let _slope = slope in let _aspect = aspect in let _ndvi = ndvi in let _road = road in let
  _stream = stream in let _settlement = settlement in let _topsoil_texture = topsoil_texture in let
  _subsoil_texture = subsoil_texture in let _drainage = drainage in let _water = water in let _land_cover =
  land_cover in let _nowhere = nowhere in ()

(* {1 The maps} *)

(* The number of map [k] at a pixel, 0 outside. *)
let[@def] read (g : grid iarray) (k : int) (x : int) (y : int) =
  match Vox_iarray.at g k with
  | Some m -> (match number_at m x y with Some v -> v | None -> 0)
  | None -> 0

let (measured_from @ total) (i : input) (k : int) (x : int) (y : int) :
    {u : unit | measured_label i k x y = label i.profile i.choices k (Value (read i.measured k x y))} =
  measured_label_def i k x y; layer_reads i.measured k x y; read_def i.measured k x y

let (soil_from @ total) (i : input) (k : int) (x : int) (y : int) :
    {u : unit | soil_label i k x y = label_of_code i.profile i.choices k (read i.codes k x y)} =
  soil_label_def i k x y; layer_reads i.codes k x y; read_def i.codes k x y

(* The class of a pixel of 10 m, from the maps of the first, the second and the third year. *)
let (cover_from @ total) (tie : tie) (years : grid iarray) (a : int) (b : int) :
    {u : unit | cover tie years a b = usual tie (read years 0 a b) (read years 1 a b) (read years 2 a b)} =
  cover_def tie years a b; layer_reads years 0 a b; layer_reads years 1 a b; layer_reads years 2 a b;
  read_def years 0 a b; read_def years 1 a b; read_def years 2 a b

(* The middle one of the nine pixels of 10 m has one before it and one after it. *)
let[@def transparent] middle (x : int) = 3 * x + 1

let (class_range @ total) (tie : tie) (a : int) (b : int) (c : int) :
    {u : unit | 0 <= usual tie a b c && usual tie a b c <= 13} =
  usual_def tie a b c; votes_def a; votes_def b; votes_def c; lower_def a b; lower_def (lower a b) c; votes_def (lower a b)

let (land_from @ total) (i : input) (x : int) (y : int) :
    {u : unit | class_at i x y = usual i.choices.tie (read i.years 0 (middle x) (middle y))
        (read i.years 1 (middle x) (middle y)) (read i.years 2 (middle x) (middle y))
      && 0 <= class_at i x y && class_at i x y <= 13
      && land_label i x y = label_of_code i.profile i.choices 4 (if class_at i x y = 0 then -1 else class_at i x y)} =
  class_at_def i x y; land_label_def i x y; cover_from i.choices.tie i.years (middle x) (middle y);
  class_range i.choices.tie (read i.years 0 (middle x) (middle y)) (read i.years 1 (middle x) (middle y))
    (read i.years 2 (middle x) (middle y))

(* {1 Distances} *)

let[@def] marked (g : grid) (x : int) (y : int) = match number_at g x y with Some v -> v = 1 | None -> false

(* Class 1 is built-up land. *)
let[@def] built_up (i : input) (x : int) (y : int) =
  usual i.choices.tie (read i.years 0 x y) (read i.years 1 x y) (read i.years 2 x y) = 1

let (marked_yes @ total) (g : grid) (x : int) (y : int) : {u : unit | yes (Marked g) x y = marked g x y} =
  yes_def (Marked g) x y; cell_reads g x y; marked_def g x y

let (built_yes @ total) (i : input) (x : int) (y : int) :
    {u : unit | yes (Built_up (i.choices.tie, i.years)) x y = built_up i x y} =
  yes_def (Built_up (i.choices.tie, i.years)) x y; cover_from i.choices.tie i.years x y; built_up_def i x y

type spot = { column : int; line : int; far : quantity }

(* The squared distance in pixels. *)
let[@def transparent] apart_by (x : int) (y : int) (i : int) (j : int) = (x - i) * (x - i) + (y - j) * (y - j)

(* [s] is a place of a "yes" pixel that gives the quantity [far] for the distance, with [area]
   the size of a pixel in the row of [(x, y)]. There is no such place only when [far] is
   [Nowhere]. *)
let (spot_of @ total) (l : layer) (x : {x : int | 0 <= x && x <= 1_000_000}) (y : {y : int | 0 <= y && y <= 1_000_000})
    (h : {h : int | 0 <= h && h <= 1_000_000}) (w : {w : int | 0 <= w && w <= 1_000_000}) (area : int)
    (a : int) (b : int) :
    {s : spot | s.far === distance (smallest l x y h w) area
      && (match s.far with
        | Value _ -> false
        | Nowhere -> not (0 <= a && a < w && 0 <= b && b < h && yes l a b)
        | Distance (n, m) -> m = area && n = apart_by x y s.column s.line
          && 0 <= s.column && s.column < w && 0 <= s.line && s.line < h && yes l s.column s.line
          && (not (0 <= a && a < w && 0 <= b && b < h && yes l a b) || n <= apart_by x y a b))} =
  let n = smallest l x y h w in
  distance_def n area;
  (if 0 <= a && a < w && 0 <= b && b < h && yes l a b then begin
    Near_laws.none_nearer l x y h w a b; Products.exact (x - a); Products.exact (y - b) end else ());
  if n = 4_000_000_000_000 then { column = -1; line = -1; far = Nowhere }
  else begin
    let p = Near_laws.nearest l x y h w in
    { column = p.#column; line = p.#line; far = Distance (n, area) }
  end

(* [s] is the nearest "yes" of a map, as far as [(a, b)] can tell. Since [(a, b)] may be any
   pixel, no other is nearer. *)
let[@def] is_nearest (g : grid) (x : int) (y : int) (area : int) (a : int) (b : int) (s : spot) =
  match s.far with
  | Value _ -> false
  | Nowhere -> not (marked g a b)
  | Distance (n, m) -> m = area && n = apart_by x y s.column s.line && marked g s.column s.line
    && (not (marked g a b) || n <= apart_by x y a b)

type inner = {n : int | 0 <= n}

let (in_map @ total) (i : accepted) (g : {g : grid | yes_no_ok g (width i) (height i)}) (a : int) (b : int) :
    {u : unit | not (marked g a b) || (0 <= a && a < width i && 0 <= b && b < height i)} =
  marked_def g a b; number_at_def g a b; yes_no_ok_def g (width i) (height i);
  Faults.map_right g (width i) (height i) 0 1 0 () b a;
  Vox_iarray.at_outside g b;
  match Vox_iarray.at g b with None -> () | Some r -> Vox_iarray.at_outside r a

let (marked_spot @ total) (i : accepted) (g : {g : grid | yes_no_ok g (width i) (height i)})
    (x : {x : int | 0 <= x && x < width i}) (y : {y : int | 0 <= y && y < height i}) (area : int) (a : int) (b : int) :
    {s : spot | s.far === distance (smallest (Marked g) x y (height i) (width i)) area && is_nearest g x y area a b s} =
  acceptable_def i; width_def i; height_def i; in_map i g a b;
  let s = spot_of (Marked g) x y (height i) (width i) area a b in
  is_nearest_def g x y area a b s; marked_yes g a b; marked_yes g s.column s.line;
  s

let (road_from @ total) (i : accepted) (x : {x : int | 0 <= x && x < width i}) (y : {y : int | 0 <= y && y < height i})
    (a : int) (b : int) :
    {s : spot | road_label i x y = label i.profile i.choices 16 s.far && is_nearest i.roads x y (item i.areas y) a b s} =
  acceptable_def i; road_label_def i x y; marked_spot i i.roads x y (item i.areas y) a b

let (stream_from @ total) (i : accepted) (x : {x : int | 0 <= x && x < width i}) (y : {y : int | 0 <= y && y < height i})
    (a : int) (b : int) :
    {s : spot | stream_label i x y = label i.profile i.choices 17 s.far && is_nearest i.streams x y (item i.areas y) a b s} =
  acceptable_def i; stream_label_def i x y; marked_spot i i.streams x y (item i.areas y) a b

(* The same for built-up land, on the maps of 10 m and from the middle of the pixel. *)
let (settlement_from @ total) (i : accepted) (x : {x : int | 0 <= x && x < width i}) (y : {y : int | 0 <= y && y < height i})
    (a : {a : int | 0 <= a && a < 3 * width i}) (b : {b : int | 0 <= b && b < 3 * height i}) :
    {s : spot | settlement_label i x y = label i.profile i.choices 18 s.far
      && (match s.far with
        | Value _ -> false
        | Nowhere -> not (built_up i a b)
        | Distance (n, m) -> m = item i.small_areas (middle y) && n = apart_by (middle x) (middle y) s.column s.line
          && 0 <= s.column && s.column < 3 * width i && 0 <= s.line && s.line < 3 * height i && built_up i s.column s.line
          && (not (built_up i a b) || n <= apart_by (middle x) (middle y) a b))} =
  acceptable_def i; settlement_label_def i x y; width_def i; height_def i;
  let s = spot_of (Built_up (i.choices.tie, i.years)) (middle x) (middle y) (3 * height i) (3 * width i)
    (item i.small_areas (middle y)) a b in
  built_yes i a b; built_yes i s.column s.line;
  s

(* {1 One pixel} *)

(* Trees, crops, and all other land but water, wetland and built-up land: by the list of codes. *)
let[@def transparent] land_shown (p : profile) (c : int) =
  match p with
  | Default _ -> c = 5 || c = 7 || c = 8 || c = 9 || c = 10 || c = 11 || c = 12 || c = 13
  | Own _ -> c = 5 || c = 6 || c = 7 || c = 8 || c = 9 || c = 10 || c = 11 || c = 12 || c = 13

let[@def transparent] all_absent (f : figures) =
  f.suits = -1 && f.land_class = -1 && f.climate_score = -1 && f.soil_score = -1 && f.topography_score = -1
  && f.ecology_score = -1 && f.distances_score = -1 && f.final_score = -1

let (pixel_state @ total) (i : accepted) (x : int) (y : int) :
    {u : unit | let f = figures i x y in
      if not (marked i.inside x y) then f.state = 1 && all_absent f
      else f.land_class = class_at i x y && f.climate_score = climate_of i x y && f.soil_score = soil_of i x y
        && f.topography_score = topography_of i x y && f.ecology_score = ecology_of i x y
        && f.distances_score = distances_of i x y && f.final_score = final_of i x y
        && (if not (land_shown i.profile f.land_class) then f.state = 2 && f.suits = -1
          else if Scores.unscored i x y then f.state = 3 && f.suits = -1 && f.final_score = -1
          else f.state = 4 && f.final_score <> -1 && f.suits = class_of i.choices.scale f.final_score)} =
  figures_def i x y; state_of_def i x y; shown_def i.profile (class_at i x y); land_from i x y;
  cell_reads i.inside x y; marked_def i.inside x y; Scores.no_score i x y; let _o = outside in ()

(* {1 A site} *)

let[@def] counted_there (i : input) (s : site) (what : counted) (x : int) (y : int) =
  let f = figures i x y in
  marked s.pixels x y && (match what with Every -> true | With_class -> 3 < f.state | Suitable -> f.suits = 1)

let (counted_same @ total) (i : accepted) (s : site) (what : counted) (x : int) (y : int) :
    {u : unit | counts i s what x y = counted_there i s what x y} =
  counts_def i s what x y; counted_there_def i s what x y; marked_def s.pixels x y; cell_reads s.pixels x y; pixel_state i x y

(* The pixels of column [x] in the first [y] rows, and those of the first [x] columns. *)
let[@def] rec column (i : input) (s : site) (what : counted) (x : int) (y : int) =
  if y <= 0 then 0 else one (counted_there i s what x (y - 1)) + column i s what x (y - 1)
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] rec columns (i : input) (s : site) (what : counted) (x : int) (y : int) =
  if x <= 0 then 0 else column i s what (x - 1) y + columns i s what (x - 1) y
[@@decreases let x : int = x in if 0 < x then x else 0]

let rec (one_row_more @ total) (i : accepted) (s : site) (what : counted) (x : {x : int | 0 <= x}) (y : {y : int | 0 < y}) :
    {u : unit | columns i s what x y = columns i s what x (y - 1) + in_row i s what (y - 1) x} =
  columns_def i s what x y; columns_def i s what x (y - 1); in_row_def i s what (y - 1) x;
  if x = 0 then () else begin
    column_def i s what (x - 1) y; counted_same i s what (x - 1) (y - 1); one_row_more i s what (x - 1) y end
[@@decreases let x : int = x in x]

let rec (no_rows @ total) (i : input) (s : site) (what : counted) (x : {x : int | 0 <= x}) : {u : unit | columns i s what x 0 = 0} =
  columns_def i s what x 0; column_def i s what (x - 1) 0; if x = 0 then () else no_rows i s what (x - 1)
[@@decreases let x : int = x in x]

let rec (by_columns @ total) (i : accepted) (s : site) (what : counted) (y : {y : int | 0 <= y}) :
    {u : unit | in_rows i s what y = columns i s what (width i) y} =
  in_rows_def i s what y; width_def i;
  if y = 0 then no_rows i s what (width i) else begin by_columns i s what (y - 1); one_row_more i s what (width i) y end
[@@decreases let y : int = y in y]

(* [n] in ten-thousandths of [d], rounded down. *)
module Part = struct
  open Bigint
  let[@def] rounded_down (n : int) (d : int) (q : int) =
    of_int q * of_int d <= of_int 10_000 * of_int n && of_int 10_000 * of_int n < of_int q * of_int d + of_int d
end

(* The answer for a site, from the counts by columns. *)
let (answer_means @ total) (i : accepted) (s : site) (a : {a : answer | is_answer i s a}) :
    {u : unit | let w = width i in let h = Iarray.length i.inside in
      let good = columns i s Suitable w h in
      let all = (match i.choices.other with Leave -> columns i s With_class w h | Count -> columns i s Every w h) in
      (match i.choices.scale with
        | Five -> a.suitable = -1 && a.confidence = -1
        | Two | Wanted ->
          if all <= 0 then a.suitable = -1 && a.confidence = -1
          else if good < all - good then a.suitable = 0 && Part.rounded_down (all - good) all a.confidence
          else a.suitable = 1 && Part.rounded_down good all a.confidence)} =
  let h = height i in
  acceptable_def i; width_def i; height_def i; is_answer_def i s a; divisor_def i s;
  number_def i s Suitable; number_def i s With_class; number_def i s Every;
  by_columns i s Suitable h; by_columns i s With_class h; by_columns i s Every h; rows_count i s h;
  let good = number i s Suitable in let all = divisor i s in
  is_verdict_def i.choices.scale all good a.suitable a.confidence; binary_def i.choices.scale;
  let part = if good < all - good then all - good else good in
  let how = Rounding.Down in let unit = Shares.Per_ten_thousand in
  Shares.is_share_def how unit part all absent a.confidence; Shares.scaled_def unit part;
  Rounding.rounds_def how (Shares.scaled unit part) all a.confidence;
  Rounding.Exact.down_def (Shares.scaled unit part) all a.confidence;
  Part.rounded_down_def part all a.confidence

let (names_mean @ total) (i : input) (s : site) (a : {a : answer | is_answer i s a}) :
    {u : unit | (let v = s.mean_aridity in
        a.aridity_name = (if v < 0 || 1_000_000_000 < v then -1 else if v < 3_000_000 then 0
          else if v < 20_000_000 then 1 else if v < 50_000_000 then 2 else if v < 65_000_000 then 3 else 4))
      && (let v = s.mean_aspect in let d = a.aspect_name in
        if v < 0 || 3_600_000 < v then d = -1
        else 0 <= d && d <= 7 && ((-225_000 <= v - 450_000 * d && v - 450_000 * d < 225_000)
          || (d = 0 && -225_000 <= v - 3_600_000)))} =
  is_answer_def i s a; aridity_plain s.mean_aridity; direction_plain s.mean_aspect
