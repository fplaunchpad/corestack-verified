(* What an answer says, for any pixel, year and window, in other words than the definition. The program does not use this. *)
open Full_spec
open Full_laws
module M = Season_meaning

(* {1 Lists and arrays} *)

(* The array has the number at place [k] or later. *)
let[@def] rec from_place (a : int iarray) (k : int) (v : int) =
  if 0 <= k && k < Iarray.length a then Values.item a k = v || from_place a (k + 1) v else false
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length a then Iarray.length a - k else 0]

let rec (array_has @ total) (a : int iarray) (l : int list) (k : {k : int | 0 <= k && Cells_spec.holds a l k}) (v : int) :
    {u : unit | from_place a k v = has l v} =
  Cells_spec.holds_def a l k; from_place_def a k v; has_def l v; match l with [] -> () | _ :: rest -> array_has a rest (k + 1) v

let rec (same_numbers @ total) (a : int iarray) (b : int iarray) (l : int list) (k : {k : int | 0 <= k && Cells_spec.holds a l k
    && Cells_spec.holds b l k}) (n : {n : int | k <= n && n < Iarray.length a}) :
    {u : unit | Iarray.length a = Iarray.length b && Values.item a n = Values.item b n} =
  Cells_spec.holds_def a l k; Cells_spec.holds_def b l k;
  match l with [] -> () | _ :: rest -> if n = k then (let rec ends (l : int list) (k : {k : int | 0 <= k && Cells_spec.holds a l k
      && Cells_spec.holds b l k}) : {u : unit | Iarray.length a = Iarray.length b} =
      Cells_spec.holds_def a l k; Cells_spec.holds_def b l k; match l with [] -> () | _ :: rest -> ends rest (k + 1) in
          ends rest (k + 1))
    else same_numbers a b rest (k + 1) n

(* {1 Places in the images} *)

type side = {n : int | 0 <= n && n <= 10_000}

let rec (further @ total) (k : {k : int | 1 <= k && k <= 10_000}) (r : side) (a : {a : side | r < a}) :
    {u : unit | 0 <= Indices_spec.times k r && Indices_spec.times k r + k <= Indices_spec.times k a
        && Indices_spec.times k a <= 100_000_000} =
  Indices_spec.times_def k a; Cells_kernel.times_grow k (a - 1); Cells_kernel.times_grow k r;
      if r = a - 1 then () else further k r (a - 1)
[@@decreases let a : int = a in a]

(* Two pixels have two places. *)
let (one_place @ total) (p : {p : Cells_spec.part | Cells_spec.good_part p}) (r : {r : int | 0 <= r
    && r < p.down}) (c : {c : int | 0 <= c && c < p.across})
    (a : {a : int | 0 <= a && a < p.down}) (b : {b : int | 0 <= b && b < p.across}) :
    {u : unit | (Cells_spec.place p r c = Cells_spec.place p a b) = (r = a && c = b)} =
  Cells_spec.good_part_def p; Cells_spec.place_def p r c; Cells_spec.place_def p a b;
  Cells_kernel.times_grow p.across r; Cells_kernel.times_grow p.across a;
  if r < a then further p.across r a else if a < r then further p.across a r else ()

type images_ok = {s : Cells_spec.site | Cells_spec.good_part s.images}

(* The pixel in row [a] and column [b] of the images is in the outline. *)
let[@def] inside (s : Cells_spec.site) (a : int) (b : int) =
  Cells_spec.Outline_spec.belongs s.grid (Cells_spec.flat_region s.degree s.region) (s.images.row + a) (s.images.col + b)

let rec (row_has @ total) (s : images_ok) (region : {g : Cells_spec.Outline_spec.region | g
    === Cells_spec.flat_region s.degree s.region})
    (r : {r : int | 0 <= r && r < s.images.down}) (c : {c : int | 0 <= c && c <= s.images.across}) (x : int list) (y : int list)
    (a : {a : int | 0 <= a && a < s.images.down}) (b : {b : int | 0 <= b && b < s.images.across}) :
    {u : unit | let v : int = Cells_spec.place s.images a b in
      has (Cells_spec.row s region Crop r c x) v = ((r = a && c <= b && inside s a b && Values.item s.cropland v = 1) || has x v)
      && has (spots_row s region r c y) v = ((r = a && c <= b && inside s a b) || has y v)} =
  let v = Cells_spec.place s.images a b in let k = Cells_spec.place s.images r c in
  Cells_spec.good_part_def s.images; inside_def s a b; Cells_spec.row_def s region Crop r c x; spots_row_def s region r c y;
  if c < s.images.across then begin
    let e = Cells_spec.row s region Crop r (c + 1) x in let f = spots_row s region r (c + 1) y in
    row_has s region r (c + 1) x y a b; one_place s.images r c a b; Cells_spec.put_def s region Crop r c e;
    has_def (k :: e) v; has_def (k :: f) v
  end else ()
[@@decreases let c : int = c in s.images.across - c]

let rec (rows_have @ total) (s : images_ok) (region : {g : Cells_spec.Outline_spec.region | g
    === Cells_spec.flat_region s.degree s.region})
    (r : {r : int | 0 <= r && r <= s.images.down})
    (a : {a : int | 0 <= a && a < s.images.down}) (b : {b : int | 0 <= b && b < s.images.across}) :
    {u : unit | let v : int = Cells_spec.place s.images a b in
      has (Cells_spec.rows s region Crop r) v = (r <= a && inside s a b && Values.item s.cropland v = 1)
      && has (spots_from s region r) v = (r <= a && inside s a b)} =
  let v = Cells_spec.place s.images a b in
  Cells_spec.good_part_def s.images; Cells_spec.rows_def s region Crop r; spots_from_def s region r;
  if r < s.images.down then begin rows_have s region (r + 1) a b;
    row_has s region r 0 (Cells_spec.rows s region Crop (r + 1)) (spots_from s region (r + 1)) a b end
  else begin has_def [] v end
[@@decreases let r : int = r in s.images.down - r]

let (listed_has @ total) (s : images_ok) (a : {a : int | 0 <= a && a < s.images.down}) (b : {b : int | 0 <= b
    && b < s.images.across}) :
    {u : unit | let v : int = Cells_spec.place s.images a b in
      has (Cells_spec.listed s Crop) v = (inside s a b && Values.item s.cropland v = 1) && has (spots s) v = inside s a b} =
  Cells_spec.good_part_def s.images; Cells_spec.listed_def s Crop; spots_def s;
      rows_have s (Cells_spec.flat_region s.degree s.region) 0 a b

let rec (seen_there @ total) (seen : int iarray) (l : {l : int list | all_seen seen l}) (k : {k : int | has l k}) : {u
    : unit | Values.item seen k = 8} =
  all_seen_def seen l; has_def l k; match l with [] -> () | v :: rest -> if v = k then () else seen_there seen rest k
let rec (known_there @ total) (known : int iarray) (l : int list) (n : {n : int | none_below known l n}) (k : {k
    : int | has l k}) :
    {u : unit | n <= Values.item known k} =
  none_below_def known l n; has_def l k; match l with [] -> () | v :: rest -> if v = k then () else known_there known rest n k

(* {1 The cropland} *)

(* An answer with figures. *)
let[@def] answers (g : region) (p : place) (z : result) (f : figures) = right g p { z with answer = Figures f }
let[@def] sky (g : region) (p : place) (z : result) : W.input = sky_of g p z.pixels.cropland z.seasons

let (opened @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) :
    {u : unit | figures_right g p z f && W.good (sky g p z) && W.are_lists (sky g p z) f.lists
        && W.is_weather (sky g p z) f.lists f.weather
      && Cells_spec.good_part g.images && Cells_spec.good_part g.rain_part && 8 <= Iarray.length z.seasons
          && Iarray.length z.seasons <= 80
      && W.one_a_year z.seasons 2017 (Iarray.length z.seasons) && W.first (sky g p z) = 2017
          && W.count z.seasons = Iarray.length z.seasons} =
  let a = { z with answer = Figures f } in let i = sky g p z in
  answers_def g p z f; sky_def g p z; right_def g p a; figures_right_def g p z f; figures_right_def g p a f;
      question_def g p a; question_def g p z;
  cells_right_def g p a; cells_right_def g p z;
  same_sky g p z.pixels.cropland z.seasons; joined_of_def g p z.pixels.cropland z.seasons;
  J.is_answer_def (joined_of g p z.pixels.cropland z.seasons) (Answer (f.lists, f.weather, Figures f.figures));
  sky_of_def g p z.pixels.cropland z.seasons; W.good_def i; W.satisfies_def i Place; W.satisfies_def i Years;
      are_seasons_def g z.seasons;
  W.count_def z.seasons; W.first_def i; one_year z.seasons (Iarray.length z.seasons) 0

(* The indices are means over the pixel in row [r] and column [c] of the images just when its centre is in the outline and no
   other
   land is ahead of the land with a crop in the rains, over the maps of 2017 to 2024. The counts of [Cropland_spec.tallies] are of
   the map pixels whose centre is in this pixel. And no pixel of the outline is without data in one of these years. *)
let (cropland_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (r : {r : int | 0 <= r && r < g.images.down}) (c : {c : int | 0 <= c && c < g.images.across}) :
    {u : unit | let l : C.tally list = C.tallies g.grid (first_maps g.covers 8) (g.images.row + r) (g.images.col + c) in
      let here : bool = inside (sky g p z).site r c in
      from_place f.lists.crop 0 (Cells_spec.place g.images r c) = (here && Cropland_meaning.rains_lead l)
      && (not here || (C.years l = 8 && f.least_known <= C.pixels l))} =
  let i = sky g p z in let k = Cells_spec.place g.images r c in
  opened g p z f; figures_right_def g p z f; maps_of_def g; Cropland_meaning.each_pixel (maps_of g) z.pixels r c;
  sky_def g p z; sky_of_def g p z.pixels.cropland z.seasons; W.are_lists_def i f.lists; listed_has i.site r c;
  array_has f.lists.crop (Cells_spec.listed i.site Crop) 0 k;
  is_least_def z.pixels.known (spots i.site) f.least_known;
  if inside i.site r c then begin seen_there z.pixels.seen (spots i.site) k; known_there z.pixels.known (spots i.site)
     f.least_known k end else ()

(* The least number of map pixels is that of a pixel of the watershed. *)
let rec (place_with @ total) (known : int iarray) (l : int list) (n : {n : int | one_has known l n}) :
    {k : int | has l k && Values.item known k = n} =
  one_has_def known l n;
  match l with [] -> 0 | v :: rest ->
    if n = Values.item known v then begin has_def l v; v end else begin let k = place_with known rest n in has_def l k; k end
let (least_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) :
    {k : int | has (spots (sky g p z).site) k && Values.item z.pixels.known k = f.least_known} =
  opened g p z f; figures_right_def g p z f; sky_def g p z; let s = (sky g p z).site in
  is_least_def z.pixels.known (spots s) f.least_known; place_with z.pixels.known (spots s) f.least_known

(* {1 One set of maps} *)

module Unit = struct
  open Bigint
  let (nine @ total) (v : Bigint.t) (q : Bigint.t) (m : Bigint.t) (d : Bigint.t) (h : {h : Bigint.t | v * q = m * d && h = 9Z *
     d}) :
      {u : unit | (9Z * v) * q = m * h} =
    let share (v : Bigint.t) (q : Bigint.t) (m : Bigint.t) (d : Bigint.t) : {u : unit | (9Z * v) * q = 9Z * (v * q) && m * (9Z
       * d) = 9Z * (m * d)} = () in
    share v q m d
  let (on @ total) (k : Bigint.t) (b : Bigint.t) (h : {h : Bigint.t | h = 9Z * b}) : {u : unit | k * h = 9Z * (k * b)} =
    let share (k : Bigint.t) (b : Bigint.t) : {u : unit | k * (9Z * b) = 9Z * (k * b)} = () in share k b
end

(* The number of a grid is one place for the cropland and for the pixels of the watershed: [Shared_whole] has nine units where
   [Cropland_spec] has one. *)
let (one_unit @ total) (x : {x : N.number | is_binary x && C.exact (binary_of x)}) :
    {u : unit | N.Exact.units x = Bigint.mul 9Z (C.units (binary_of x)) && N.Exact.exact x} =
  let b = binary_of x in
  binary_of_def x; is_binary_def x; C.exact_def b; Cropland_meaning.in_units b; Areas.Outline_exact.is_binary_def b.m b.e
     (C.units b);
  match x with
  | Fraction _ -> ()
  | Binary (m, e) ->
    N.Number.binary_taken m e; N.Exact.below_def x; N.Exact.above_def x; N.Exact.degree_def ();
    let v = C.units b in let d = Areas.Outline_exact.degree () in
    if Bigint.( <= ) 0Z (Bigint.of_int e) then begin
      let q = Areas.Outline_exact.power 2Z e in
      Unit.nine v 1Z (Bigint.mul (Bigint.of_int m) q) d (N.Exact.degree ()) end
    else Unit.nine v (Areas.Outline_exact.power 2Z (- e)) (Bigint.of_int m) d (N.Exact.degree ());
    N.Number.units_are x (Bigint.mul 9Z v)

let rec (map_there @ total) (l : S.cover list) (n : {n : int | 0 <= n && n <= 8}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | match Cropland_meaning.map_of (first_maps l n) j, S.cover_of l j with
      | Some u, Some t -> u.year = t.year && u.raster === t.raster && u.frame === frame_of t.frame
      | None, None -> true
      | _ -> false} =
  let m = first_maps l n in
  first_maps_def l n; Cropland_meaning.map_of_def m j; S.cover_of_def l j;
  match l with [] -> () | t :: rest ->
    if j = 0 then () else map_there rest (n - 1) (j - 1)

let rec (binary_there @ total) (l : S.cover list) (n : {n : int | n <= 8 && all_binary l n}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | match S.cover_of l j with None -> true
      | Some t -> is_binary t.frame.left && is_binary t.frame.top && is_binary t.frame.wide && is_binary t.frame.high} =
  all_binary_def l n; S.cover_of_def l j; match l with [] -> () | _ :: rest -> if j = 0 then () else binary_there rest (n - 1)
     (j - 1)

let rec (frame_there @ total) (l : S.cover list) (f : N.frame) (across : int) (down : {d : int | S.one_frame l f across d})
    (j : {j : int | 0 <= j && j <= 100}) : {u : unit | match S.cover_of l j with None -> true | Some t -> S.same_frame t.frame
       f} =
  S.one_frame_def l f across down; S.cover_of_def l j; match l with [] -> () | _ :: rest -> if j = 0 then () else frame_there
     rest f across down (j - 1)

(* The ground areas and the pixels of the watershed are for the grid of the first map, and each map has it. *)
let (on_ground @ total) (g : region) (p : {p : place | S.good (bare_of g p)}) (j : {j : int | 0 <= j && j <= 100}) :
    {u : unit | let e : N.frame = G.frame_of g.covers in (bare_of g p).ground.frame === e && N.halves e
      && (match S.cover_of g.covers j with None -> true | Some t -> S.same_frame t.frame e)} =
  let i = bare_of g p in let e = G.frame_of g.covers in
  bare_is g p; S.good_def i; S.holds_def Frames i; S.holds_def Numbers i; S.cover_of_def g.covers j;
  match g.covers with [] -> () | t :: _ -> frame_there g.covers e t.raster.across t.raster.down j

(* The files of the watershed with the weather that is worked out. The ground areas are those of [Grounded_spec]. *)
let[@def] filled (g : region) (p : place) (z : result) (x : Season_spec.weather) : G.input =
  J.files_of (joined_of g p z.pixels.cropland z.seasons) x

let (files_good @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) :
    {u : unit | let a : G.input = filled g p z f.weather in
      S.good (bare_of g p) && G.right a (Figures f.figures) && a.climate.weather === f.weather && a.covers === g.covers
      && G.scene a === S.scene_of (bare_of g p)} =
  let q = joined_of g p z.pixels.cropland z.seasons in let a = J.files_of q f.weather in
  opened g p z f; figures_right_def g p z f; J.is_answer_def q (Answer (f.lists, f.weather, Figures f.figures));
  filled_def g p z f.weather; let cm2 = Earth.area (G.frame_of a.covers) in Grounded_facts.answer_is a f.figures;
  S.figures_right_def (G.bare a) cm2 f.figures;
  weather_apart g p z.pixels.cropland z.seasons f.weather (Not Names); G.scene_def a;
  joined_of_def g p z.pixels.cropland z.seasons; files_of_def g p; J.files_of_def q f.weather

(* The centre of a pixel is one place on both grids. *)
let (one_centre @ total) (f : {f : N.frame | is_binary f.left && is_binary f.top && is_binary f.wide && is_binary f.high &&
   C.frame_exact (frame_of f)})
    (e : {e : N.frame | S.same_frame f e && N.halves e}) (r : int) (c : int) :
    {u : unit | let q : Cells_spec.Outline_spec.point = C.Centre.degrees (frame_of f) r c in let g :
       Cells_spec.Outline_spec.grid = N.grid_of e in
      Cells_spec.Outline_spec.centre_x g c = Bigint.mul 9Z q.x && Cells_spec.Outline_spec.centre_y g r = Bigint.mul 9Z q.y} =
  let b = frame_of f in let g = N.grid_of e in
  frame_of_def f; C.frame_exact_def b; S.same_frame_def f e; N.halves_def e; N.grid_of_def e;
  one_unit f.left; one_unit f.top; one_unit f.wide; one_unit f.high;
  Cropland_meaning.in_units b.wide; Cropland_meaning.in_units b.high; C.Centre.degrees_def b r c;
  Cells_spec.Outline_spec.centre_x_def g c; Cells_spec.Outline_spec.centre_y_def g r;
  let east = C.units (C.half b.wide) in let south = C.units (C.half b.high) in
  let wide : {h : Bigint.t | h = Bigint.mul 9Z east} = g.half_width in let high : {h : Bigint.t | h = Bigint.mul 9Z south} =
     g.half_height in
  Unit.on (Bigint.add (Bigint.mul 2Z (Bigint.of_int c)) 1Z) east wide; Unit.on (Bigint.add (Bigint.mul 2Z (Bigint.of_int r))
     1Z) south high

(* Map [j] of the eight is map [j] of the files, with the same bytes and the year 2017 + j. The centre of the pixel in its row [r]
   and column [c] is one place on the earth: the one that is projected to find the pixel of the images it is in, and the one
       that the
   outline has or has not. *)
let (maps_say @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j
   < 8})
    (r : int) (c : int) :
    {u : unit | match Cropland_meaning.map_of (first_maps g.covers 8) j, S.cover_of g.covers j with
      | Some u, Some t -> u.year = 2017 + j && t.year = 2017 + j && u.raster === t.raster
        && (let q : Cells_spec.Outline_spec.point = C.Centre.degrees u.frame r c in let s : S.scene = S.scene_of (bare_of g p) in
          Cells_spec.Outline_spec.centre_x s.grid c = Bigint.mul 9Z q.x && Cells_spec.Outline_spec.centre_y s.grid r =
             Bigint.mul 9Z q.y)
      | _ -> false} =
  let i = bare_of g p in let m = maps_of g in
  opened g p z f; files_good g p z f; figures_right_def g p z f; maps_of_def g; bare_is g p;
  map_there g.covers 8 j; binary_there g.covers 8 j; C.right_def m (Pixels z.pixels); C.good_def m;
  C.satisfies_def m Years; C.satisfies_def m Numbers; C.satisfies_def m Frames; C.one_a_year_def m.covers 2017;
  Cropland_meaning.its_year m.covers 2017 j;
  (match m.covers with [] -> () | t :: _ -> Cropland_meaning.its_grid m.covers t.frame t.raster.across t.raster.down j);
  on_ground g p j;
  match Cropland_meaning.map_of (first_maps g.covers 8) j, S.cover_of g.covers j with
  | Some u, Some t ->
    S.scene_of_def i; one_centre t.frame (G.frame_of g.covers) r c
  | _ -> ()

(* {1 The ground areas}  Each map pixel of the outline weighs the area that native/ground works out for its row from the grid of the
   maps, in whole square centimetres. That is the number that Lean speaks of. Every map has that grid. *)
let (ground_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (r : int) (c : int) :
    {u : unit | let e : N.frame = G.frame_of g.covers in let s : S.scene = S.scene_of (bare_of g p) in
      let a = Earth.area e in a r = Earth.cm2 e r && (not (Cells_spec.Outline_spec.belongs s.grid s.region r c)
        || (1 <= Earth.cm2 e r && Earth.cm2 e r <= 2_000_000_000
          && Bigint.( = ) (Bigint.of_int (Earth.cm2 e r)) (Ground_answer.Row.area e r)))
      && (match g.covers with [] -> false | t :: _ -> S.one_frame g.covers e t.raster.across t.raster.down)} =
  files_good g p z f; Grounded_facts.pixel_figure (filled g p z f.weather) f.figures r c

(* {1 The onset} *)

let rec (week_there @ total) (o : O.input) (l : W.season iarray) (n : {n : int | 0 <= n && weeks_in o l n}) (j : {j
   : int | 0 <= j && j < n}) :
    {u : unit | (W.season_at l j).onset = (O.season o (36 + j)).week} =
  weeks_in_def o l n; if j = n - 1 then () else week_there o l (n - 1) j
[@@decreases let n : int = n in n]

let[@def] rec onset_at (l : O.season list) (j : int) : O.season option =
  match l with [] -> None | s :: rest -> if j = 0 then Some s else onset_at rest (j - 1)
let rec (onset_there @ total) (o : O.input) (y : {y : int | 0 <= y && y <= 200}) (l : {l : O.season list | O.seasons o y l})
    (j : {j : int | 0 <= j && j <= 200 && y + j <= 200 && y + j < O.year_count o}) :
    {u : unit | match onset_at l j with None -> false | Some s -> O.same s (O.season o (y + j))} =
  O.seasons_def o y l; onset_at_def l j; match l with [] -> () | _ :: rest -> if j = 0 then () else onset_there o (y + 1) rest
     (j - 1)

let rec (exact_there @ total) (i : W.input) (l : W.lists) (ds : Season_join.drought list) (j : {j : int | 0 <= j && j <= 80})
    (m : {m : int | m <= 80 && Joined.all_exact i l ds j m}) (k : {k : int | j <= k && k < m}) :
    {u : unit | match M.year_at_ ds (k - j) with None -> false | Some d -> Shared_season.is_exact i l k d.season} =
  Joined.all_exact_def i l ds j m; M.year_at__def ds (k - j);
  match ds with [] -> () | _ :: rest -> if k = j then () else exact_there i l rest (j + 1) m k

let rec (labelled_there @ total) (ds : Season_join.drought list) (x : Season_spec.weather) (s : S.scene)
    (cm2 : (int -> int) @ total)
    (j : {j : int | 0 <= j && j <= 80})
    (m : {m : int | m <= 80 && S.are_droughts ds x s cm2 j m}) (k : {k : int | j <= k && k < m}) :
    {u : unit | match M.year_at_ ds (k - j) with None -> false | Some d -> S.is_drought d x s cm2 k} =
  S.are_droughts_def ds x s cm2 j m; M.year_at__def ds (k - j);
  match ds with [] -> () | _ :: rest -> if k = j then () else labelled_there rest x s cm2 (j + 1) m k

(* The drought of the year 2017 + j is that of the scene of these files and of the areas on the ground. *)
let (drought_there @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (j : {j : int | 0 <= j && j < 80 && j < Iarray.length z.seasons}) :
    {u : unit | match f.figures.dry with None -> true
      | Some d -> (match M.year_at_ d.drought j with None -> false
        | Some y -> let s = S.scene_of (bare_of g p) in let cm2 = Earth.area (G.frame_of g.covers) in
            S.is_drought y f.weather s cm2 j)} =
  let a = filled g p z f.weather in let b = G.bare a in let e = G.frame_of g.covers in let cm2 = Earth.area e in
  files_good g p z f; opened g p z f; are_seasons_def g z.seasons; figures_right_def g p z f;
  G.scene_def a; Grounded_facts.answer_is a f.figures; S.figures_right_def b cm2 f.figures;
  match f.figures.dry with
  | None -> ()
  | Some d ->
    S.dry_right_def b cm2 d; G.bare_def a; G.with_ground_def a { frame = e; first = 0; cm2 = G.no_area };
    labelled_there d.drought f.weather (S.scene_of b) cm2 0 (Iarray.length z.seasons) j

(* The onset of the year 2017 + j in the drought classes is the one that the rule of the onset gives for the rain cells under
   the pixels
   of the outline, and beside it stand its day, its mark and its numbers of pixels. Window 0 begins in week 19. *)
let (onset_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (j : {j : int | 0 <= j && j < 80 && j < Iarray.length z.seasons}) :
    {u : unit | let s : O.season = O.season (question g p z) (36 + j) in
      s.year = 2017 + j && 21 <= s.week && s.week <= 35 && (W.season_at z.seasons j).year = s.year && (W.season_at z.seasons
         j).onset = s.week
      && (match onset_at f.onsets j with None -> false | Some t -> O.same t s)
      && (match f.figures.dry with None -> true
        | Some d -> (match M.year_at_ d.drought j with None -> false | Some y -> y.season.onset = s.week - 19))} =
  let o = question g p z in let i = sky g p z in let n = Iarray.length z.seasons in
  opened g p z f; figures_right_def g p z f; sky_def g p z; question_def g p z;
  same_question g p z.pixels.cropland z.seasons z.seasons z.cells n;
  O.right_def o (Onsets f.onsets); O.good_def o; O.satisfies_def o Years; O.year_count_def o;
  Onset_laws.season_means o (36 + j); O.season_def o (36 + j); one_year z.seasons n j; week_there o z.seasons n j; onset_there
     o 36 f.onsets j;
  J.is_answer_def (joined_of g p z.pixels.cropland z.seasons) (Answer (f.lists, f.weather, Figures f.figures));
  Joined.exact_figures_def (Joined.sky_of (J.join_of (joined_of g p z.pixels.cropland z.seasons))) f.lists f.figures;
  same_sky g p z.pixels.cropland z.seasons; joined_of_def g p z.pixels.cropland z.seasons; sky_of_def g p z.pixels.cropland
     z.seasons;
  match f.figures.dry with
  | None -> ()
  | Some d ->
    exact_there i f.lists d.drought 0 n j;
    (match M.year_at_ d.drought j with None -> () | Some y -> Shared_season.is_exact_def i f.lists j y.season;
       Season_spec.onset_of_def (W.season_at i.seasons j).onset)

(* The rain cells of the onset are those of the indices, in the same order. *)
let (cells_say @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (n : {n : int | 0 <= n && n
   < Iarray.length z.cells}) :
    {u : unit | (question g p z).cells === z.cells && Iarray.length z.cells = Iarray.length f.lists.cells && Values.item
       z.cells n = Values.item f.lists.cells n} =
  let i = sky g p z in
  opened g p z f; figures_right_def g p z f; sky_def g p z; cells_right_def g p z; question_def g p z; H.question_def i z.cells
     g.days;
  W.are_lists_def i f.lists; same_numbers z.cells f.lists.cells (Cells_spec.listed i.site Every) 0 n

(* Both records have the same rain: in each year from 1981 that the indices read, on each day from 7 May to 26 August, in each
   cell. *)
let (rain_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (y : {y : int | 1981 <= y && g.first_rain <= y && y < 2017 + Iarray.length z.seasons}) (d : {d : int | 0 <= d && d < 112})
    (k : {k : int | 0 <= k && k < Cells_spec.size g.rain_part}) :
    {u : unit | let across : int = g.rain_part.across in let days : H.days = g.days in
      Indices_spec.read g.rain (366 * (y - g.first_rain) + 126 + Indices_spec.leap_day y + d) k
      = Indices_spec.read days.rain (117 * (y - 1981) + d) ((across + 20) * (10 + O.row_in across k) + 10 + O.col_in across k)} =
  let i = sky g p z in let o = question g p z in
  opened g p z f; figures_right_def g p z f; sky_def g p z; sky_of_def g p z.pixels.cropland z.seasons; question_def g p z;
  same_question g p z.pixels.cropland z.seasons z.seasons z.cells (Iarray.length z.seasons); O.year_count_def o;
  H.both_say i z.cells g.days (O.year_count o) (y - 1981) d k

(* {1 The classes} *)

(* The class of the window that begins in week 19 + k of the year 2017 + j, in the list that is given out, is the one of the
   exact indices
   over the cropland pixels of [cropland_says]. Before the onset it is 0. *)
let (class_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (j : {j : int | 0 <= j && j < 80 && j < Iarray.length z.seasons}) (k : Shared_season.window) :
    {u : unit | match f.figures.dry with None -> true
      | Some d -> (match M.year_at_ d.drought j with None -> false
        | Some y -> M.number_at y.windows k = Shared_season.class_of_window (W.read_for (sky g p z) f.lists j) y.season k
          && (M.number_at y.windows k = 0 || (O.season (question g p z) (36 + j)).week <= 19 + k))} =
  let i = sky g p z in let n = Iarray.length z.seasons in let q = joined_of g p z.pixels.cropland z.seasons in
  let l = S.scene_of (bare_of g p) in let cm2 = Earth.area (G.frame_of g.covers) in
  opened g p z f; drought_there g p z f j; onset_says g p z f j; figures_right_def g p z f; are_seasons_def g z.seasons;
  J.is_answer_def q (Answer (f.lists, f.weather, Figures f.figures));
  Joined.exact_figures_def (Joined.sky_of (J.join_of (joined_of g p z.pixels.cropland z.seasons))) f.lists f.figures;
  same_sky g p z.pixels.cropland z.seasons; joined_of_def g p z.pixels.cropland z.seasons;
  sky_of_def g p z.pixels.cropland z.seasons; sky_def g p z;
  match f.figures.dry with
  | None -> ()
  | Some d ->
    exact_there i f.lists d.drought 0 n j;
    (match M.year_at_ d.drought j with None -> () | Some y ->
      S.is_drought_def y f.weather l cm2 j; let s = y.season in
      M.exact_window i f.lists j s k; M.same_number y.windows (Season_spec.classes s) k; Season_spec.classes_def s;
      M.windows_from_def s 0; M.window_listed s 0 k; if s.onset < 0 || k < s.onset then Drought_laws.none_before_onset s k else
         ())

(* The label of week 19 + w of that year is that of the worst window that has the week. *)
let (label_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (j : {j : int | 0 <= j && j < 80 && j < Iarray.length z.seasons}) (w : {w : Drought_spec.weeks | w < 25}) :
    {u : unit | match f.figures.dry with None -> true
      | Some d -> (match M.year_at_ d.drought j with None -> false | Some y -> M.says_label y w)} =
  let l = S.scene_of (bare_of g p) in let cm2 = Earth.area (G.frame_of g.covers) in drought_there g p z f j;
  match f.figures.dry with
  | None -> ()
  | Some d ->
    (match M.year_at_ d.drought j with None -> () | Some y ->
      let s = y.season in
      S.is_drought_def y f.weather l cm2 j; M.says_label_def y w;
      M.same_number y.labels (Season_spec.labels s) w; Season_spec.labels_def s; M.labels_from_def s 0; M.label_listed s 0 w;
      M.label_of_def s w; Drought_spec.label_def s 25 w;
      let (at @ total) (k : {k : int | -3 <= k && k < 25}) : {u : unit | M.class_at y k = M.class_of_start s k} =
        M.class_of_start_def s k; M.class_at_def y k; Drought_spec.in_season_def s 25 k;
        if 0 <= k && k < 22 then begin M.same_number y.windows (Season_spec.classes s) k; Season_spec.classes_def s;
          M.windows_from_def s 0; M.window_listed s 0 k end else () in
      at (w - 3); at (w - 2); at (w - 1); at w;
      M.class_of_start_def s (w - 3); M.class_of_start_def s (w - 2); M.class_of_start_def s (w - 1); M.class_of_start_def s w;
      let a = Drought_spec.in_season s 25 (w - 3) in let b = Drought_spec.in_season s 25 (w - 2) in
      let c = Drought_spec.in_season s 25 (w - 1) in let e = Drought_spec.in_season s 25 w in
      Drought_spec.larger_def a b; Drought_spec.larger_def (Drought_spec.larger a b) c;
      Drought_spec.larger_def (Drought_spec.larger (Drought_spec.larger a b) c) e)

(* The area sown that a class is judged by and the usual area beside it are areas on the ground of the same places: those of
   the outline with a class in the maps of 2017 to 2024 and in that of the year 2017 + j. Of these, the area sown has the places
   with single, double or triple crops with one in the rains in that year, and the usual area those of each of the eight
   years. The areas of all these places and of all land stand beside the season. *)
let (sown_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (j : {j : int | 0 <= j && j < 80 && j < Iarray.length z.seasons}) :
    {u : unit | match f.figures.dry with None -> true
      | Some d -> (match M.year_at_ d.drought j, Source_facts.compared_at d.compared j with
        | Some y, Some a -> let s = S.scene_of (bare_of g p) in let cm2 = Earth.area (G.frame_of g.covers) in
          let sown k = (let at = Sown_meaning.sown_places s j k in Shared_sums.sum S.times at cm2) in
          (let at = Sown_meaning.all_places s j in a.common = Shared_sums.sum S.times at cm2) && a.land_ = S.zone_of s cm2 j
          && 0 <= a.common && a.common <= a.land_ && 0 <= sown j && sown j <= a.common
          && y.season.sown = (if a.common = 0 then -1 else 8 * sown j)
          && y.season.usual = (if a.common = 0 then -1 else sown 0 + sown 1 + sown 2 + sown 3 + sown 4 + sown 5 + sown 6 + sown 7)
        | _ -> false)} =
  let a = filled g p z f.weather in let b = G.bare a in let e = G.frame_of g.covers in
  let s = S.scene_of (bare_of g p) in let cm2 = Earth.area e in drought_there g p z f j;
  files_good g p z f; opened g p z f; are_seasons_def g z.seasons; figures_right_def g p z f;
  G.scene_def a; Grounded_facts.answer_is a f.figures; S.figures_right_def b cm2 f.figures;
  match f.figures.dry with
  | None -> ()
  | Some d ->
    S.dry_right_def b cm2 d; G.bare_def a; G.with_ground_def a { frame = e; first = 0; cm2 = G.no_area };
    Source_facts.compared_in d.compared (S.scene_of b) cm2 0 (Iarray.length z.seasons) j;
    Sown_meaning.common_area s cm2 j; Sown_meaning.eight_years s cm2 j; Sown_meaning.sown_of s cm2 j j;
    Sown_meaning.sown_of s cm2 j 0; Sown_meaning.sown_of s cm2 j 1; Sown_meaning.sown_of s cm2 j 2; Sown_meaning.sown_of s cm2 j 3;
    Sown_meaning.sown_of s cm2 j 4; Sown_meaning.sown_of s cm2 j 5; Sown_meaning.sown_of s cm2 j 6; Sown_meaning.sown_of s cm2 j 7;
    S.sown_area_def s cm2 j; S.usual_area_def s cm2 j;
    (match M.year_at_ d.drought j, Source_facts.compared_at d.compared j with
     | Some y, Some a -> S.is_drought_def y f.weather s cm2 j; S.is_season_def y.season f.weather s cm2 j; S.is_compared_def a s cm2 j
     | _ -> ())

(* {1 Certain classes} *)

let rec (bool_same @ total) (a : bool list) (b : {b : bool list | same_bools a b}) (n : int) :
    {u : unit | Certain.mark_at a n = Certain.mark_at b n} =
  same_bools_def a b; Certain.mark_at_def a n; Certain.mark_at_def b n;
  match a with [] -> () | _ :: a -> (match b with [] -> () | _ :: b -> if n = 0 then () else bool_same a b (n - 1))

let[@def] rec marks_at (l : Certain.marks list) (j : int) : Certain.marks option =
  match l with [] -> None | m :: rest -> if j = 0 then Some m else marks_at rest (j - 1)
let rec (marks_there @ total) (ds : Season_join.drought list) (ms : {ms : Certain.marks list | all_marked ds ms}) (j : int) :
    {u : unit | match M.year_at_ ds j, marks_at ms j with
      | Some y, Some m -> same_marks m (Certain.marks y.season) | None, None -> true | _ -> false} =
  all_marked_def ds ms; M.year_at__def ds j; marks_at_def ms j;
  match ds with [] -> () | _ :: ds -> (match ms with [] -> () | _ :: ms -> if j = 0 then () else marks_there ds ms (j - 1))

(* The season of the year 2017 + j as the classes read it, with a negative number where an index is missing. *)
let[@def] season_of (f : figures) (j : int) : Drought_spec.season option =
  match f.figures.dry with None -> None
  | Some d -> (match M.year_at_ d.drought j with None -> None | Some y -> Some y.season)
let[@def] class_given (f : figures) (j : int) (k : int) =
  match f.figures.dry with None -> -1 | Some d -> (match M.year_at_ d.drought j with None -> -1 | Some y -> M.number_at y.windows k)
let[@def] label_given (f : figures) (j : int) (w : int) =
  match f.figures.dry with None -> -1 | Some d -> (match M.year_at_ d.drought j with None -> -1 | Some y -> M.number_at y.labels w)
let[@def] class_certain (f : figures) (j : int) (k : int) =
  match marks_at f.certain j with None -> false | Some m -> Certain.mark_at m.windows k
let[@def] label_certain (f : figures) (j : int) (w : int) =
  match marks_at f.certain j with None -> false | Some m -> Certain.mark_at m.weeks w

(* The classes and labels that are given out are those of [season_of], and the marks beside them are those of [Certain]. *)
let (marks_say @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (j : {j : int | 0 <= j && j < 80 && j < Iarray.length z.seasons}) (k : Certain.window_number) (w : Certain.week_number) :
    {u : unit | match season_of f j with None -> f.figures.dry === None
      | Some s -> Certain.whole s && class_given f j k = Drought_spec.window s k && label_given f j w = Drought_spec.label s 25 w
        && class_certain f j k = Certain.window_certain s k && label_certain f j w = Certain.week_certain s w} =
  let l = S.scene_of (bare_of g p) in let cm2 = Earth.area (G.frame_of g.covers) in
  opened g p z f; drought_there g p z f j; figures_right_def g p z f;
  season_of_def f j; class_given_def f j k; label_given_def f j w; class_certain_def f j k; label_certain_def f j w;
  marked_def f.figures f.certain;
  match f.figures.dry with
  | None -> ()
  | Some d ->
    marks_there d.drought f.certain j;
    (match M.year_at_ d.drought j with None -> () | Some y ->
      let s = y.season in
      S.is_drought_def y f.weather l cm2 j; S.is_season_def s f.weather l cm2 j; Certain.whole_def s;
      M.same_number y.windows (Season_spec.classes s) k; Season_spec.classes_def s; M.windows_from_def s 0; M.window_listed s 0 k;
      M.same_number y.labels (Season_spec.labels s) w; Season_spec.labels_def s; M.labels_from_def s 0; M.label_listed s 0 w;
      M.label_of_def s w;
      match marks_at f.certain j with None -> () | Some m ->
        same_marks_def m (Certain.marks s); Certain.marks_def s; bool_same m.windows (Certain.windows_from s 0) k;
        bool_same m.weeks (Certain.weeks_from s 0) w; Certain.window_mark s 0 k; Certain.week_mark s 0 w)

(* A class or label with the mark is the same for every season [y] that has the numbers that are known, whatever stands for the
   missing ones. For one without the mark there is such a season with another class or label. *)
let (certain_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (j : {j : int | 0 <= j && j < 80 && j < Iarray.length z.seasons}) (k : Certain.window_number) (w : Certain.week_number)
    (y : Drought_spec.season) :
    {u : unit | match season_of f j with None -> true
      | Some s -> (not (class_certain f j k && Certain.fills s y k) || Drought_spec.window y k = class_given f j k)
        && (not (label_certain f j w && Certain.fills_week s y w) || Drought_spec.label y 25 w = label_given f j w)} =
  marks_say g p z f j k w;
  match season_of f j with None -> () | Some s ->
    if class_certain f j k && Certain.fills s y k then Certain.window_same s k y else ();
    if label_certain f j w && Certain.fills_week s y w then Certain.week_same s w y else ()
let (not_certain_class @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (j : {j : int | 0 <= j && j < 80 && j < Iarray.length z.seasons}) (k : {k : Certain.window_number | not (class_certain f j k)}) :
    {y : Drought_spec.season option | match season_of f j, y with None, _ -> true | _, None -> false
      | Some s, Some y -> Certain.fills s y k && not (Drought_spec.window y k = class_given f j k)} =
  marks_say g p z f j k 0; match season_of f j with None -> None | Some s -> Some (Certain.window_other s k)
let (not_certain_label @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (j : {j : int | 0 <= j && j < 80 && j < Iarray.length z.seasons}) (w : {w : Certain.week_number | not (label_certain f j w)}) :
    {y : Drought_spec.season option | match season_of f j, y with None, _ -> true | _, None -> false
      | Some s, Some y -> Certain.fills_week s y w && not (Drought_spec.label y 25 w = label_given f j w)} =
  marks_say g p z f j 0 w; match season_of f j with None -> None | Some s -> Some (Certain.week_other s w)

(* {1 What goes where}  Which image, year and setting each argument is, said once more at the two ends: what the indices of a season
   are asked, and what the figures of the files read. *)
let (indices_read @ total) (g : region) (p : place) (z : result) (l : W.lists) (j : int) :
    {u : unit | let t : Indices_season.input = W.read_for (sky g p z) l j in
      t.ndvi === g.ndvi && t.ndwi === g.ndwi && t.clear === g.clear && t.first_green = g.first_green
      && t.et === g.et && t.pet === g.pet && t.first_water = g.first_water
      && t.rain === g.rain && t.first_rain = g.first_rain && t.cloudy_years = g.cloudy_years && t.least = g.least
      && t.crop === l.crop && t.cells === l.cells && t.year = (W.season_at z.seasons j).year} =
  sky_def g p z; sky_of_def g p z.pixels.cropland z.seasons; W.read_for_def (sky g p z) l j
(* The outline is laid on the grid that the maps and the images have, and the images and the rain begin in the row and column that
   the region says. *)
let (place_says @ total) (g : region) (p : place) (z : result) :
    {u : unit | let s : Cells_spec.site = (sky g p z).site in let m : C.input = maps_of g in
      s.grid === g.grid && s.images === g.images && s.rain === g.rain_part && m.grid === g.grid && m.images === g.images
      && s.region === S.region_of p.outline && s.degree === N.Exact.degree () && s.cropland === z.pixels.cropland} =
  sky_def g p z; sky_of_def g p z.pixels.cropland z.seasons; maps_of_def g
(* Figures are only for greenness from 2000 on and rain from 1981 on. *)
let (first_years @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) :
    {u : unit | g.first_green = 2000 && g.first_rain = 1981} = opened g p z f; figures_right_def g p z f; starts_def g
let (onset_reads @ total) (g : region) (p : place) (z : result) :
    {u : unit | let o : O.input = question g p z in let e : H.days = g.days in
      o.rain === e.rain && o.stations === e.stations && o.rain_days === e.rain_days && o.station_days === e.station_days
      && o.row = g.rain_part.row && o.col = g.rain_part.col && o.down = g.rain_part.down && o.across = g.rain_part.across} =
  let i = sky g p z in sky_def g p z; sky_of_def g p z.pixels.cropland z.seasons; question_def g p z;
  H.question_def i z.cells g.days
let (files_read @ total) (g : region) (p : place) (z : result) (x : Season_spec.weather) :
    {u : unit | let a : G.input = filled g p z x in
      a.name === p.name && a.outline === p.outline && a.covers === g.covers && a.soil === p.soil && a.slope === p.slope
      && a.bins === p.bins && a.climate.name === p.climate && a.climate.rain === p.rain && a.climate.et === p.et
      && a.climate.weather === x} =
  filled_def g p z x; joined_of_def g p z.pixels.cropland z.seasons; files_of_def g p;
  J.files_of_def (joined_of g p z.pixels.cropland z.seasons) x

(* {1 What a refusal says}  Said once more, so that a watershed is refused for nothing else. A few map pixels with data are enough:
   the reason [Not_seen] speaks of the years alone. *)
let[@def] in_fractions (f : N.frame) =
  match f.left, f.top, f.wide, f.high with Binary _, Binary _, Binary _, Binary _ -> false | _ -> true
let[@def] rec one_in_fractions (l : S.cover list) (n : int) =
  match l with [] -> false | t :: rest -> 0 < n && (in_fractions t.frame || one_in_fractions rest (n - 1))
let rec (fractions_there @ total) (l : S.cover list) (n : int) : {u : unit | all_binary l n = not (one_in_fractions l n)} =
  all_binary_def l n; one_in_fractions_def l n;
  match l with [] -> () | t :: rest ->
    in_fractions_def t.frame; is_binary_def t.frame.left; is_binary_def t.frame.top; is_binary_def t.frame.wide;
    is_binary_def t.frame.high; fractions_there rest (n - 1)

(* No pixel of the list before place [k] of the images has data in fewer than eight years. *)
let[@def] rec first_without (seen : int iarray) (l : int list) (k : int) =
  match l with [] -> false | v :: rest -> if v = k then not (Values.item seen v = 8)
    else Values.item seen v = 8 && first_without seen rest k
let rec (lacking_is @ total) (seen : int iarray) (l : int list)
    (k : {k : int | has l k && not (Values.item seen k = 8) && lacking seen l = k}) :
    {u : unit | first_without seen l k} =
  lacking_def seen l; has_def l k; first_without_def seen l k;
  match l with [] -> () | v :: rest -> if v = k then () else lacking_is seen rest k

let (refusal_says @ total) (g : region) (p : place) (z : result) (r : {r : refusal | refusal_right g p z r}) :
    {u : unit | match r with
      | Fractions -> one_in_fractions g.covers 8
      | Other_start -> not (g.first_green = 2000) || not (g.first_rain = 1981)
      | No_cropland c -> not (C.satisfies (maps_of g) c)
      | No_weather c -> not (W.satisfies (sky g p z) c)
      | Not_seen k -> has (spots (sky g p z).site) k && not (Values.item z.pixels.seen k = 8)
        && first_without z.pixels.seen (spots (sky g p z).site) k
      | Other_rain -> not (H.same_rain (sky g p z) (question g p z) (O.year_count (question g p z)))
      | No_onset c -> not (O.satisfies (question g p z) c)
      | No_files (Not c) -> not (S.holds c (bare_of g p))
      | No_files (No_window a) -> let s : S.scene = S.scene_of (bare_of g p) in
        Areas.Outline_answer.right s.grid s.region a && (match a with Outline _ -> false | _ -> true)
      | No_files (No_area (w, l)) -> let s : S.scene = S.scene_of (bare_of g p) in
        S.good (bare_of g p) && Areas.Outline_answer.window_right s.grid s.region w
        && Earth.because (G.frame_of g.covers) w.row w.height l} =
  let i = files_of g p in
  refusal_right_def g p z r; reason_def g p z r; sky_def g p z; fractions_there g.covers 8; starts_def g; bare_is g p; G.scene_def i;
  match r with
  | Not_seen k -> lacking_is z.pixels.seen (spots (sky g p z).site) k
  | No_files e -> G.right_def i (Refused e); Grounded_facts.reasons_hold i e; files_of_def g p
  | _ -> ()

(* What stands beside a refusal belongs to these maps and this outline, as far as it is known. Nothing is without cropland. The
   seasons are those of the maps, with the weeks that the onset gives or with -1. *)
let rec (undated_there @ total) (l : W.season iarray) (n : {n : int | 0 <= n && undated l n}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | (W.season_at l j).onset = -1} = undated_def l n; if j = n - 1 then () else undated_there l (n - 1) j
[@@decreases let n : int = n in n]
let (beside_says @ total) (g : region) (p : place) (z : result) (r : {r : refusal | refusal_right g p z r})
    (j : {j : int | 0 <= j && j < 80}) :
    {u : unit | match r with
      | Fractions | Other_start | No_cropland _ ->
        Iarray.length z.pixels.cropland = 0 && Iarray.length z.seasons = 0 && Iarray.length z.cells = 0
      | _ -> let week : int = (W.season_at z.seasons j).onset in let found : int = (O.season (question g p z) (36 + j)).week in
        C.right (maps_of g) (Pixels z.pixels) && Iarray.length z.seasons = S.years_of g.covers
        && (match r with
            | Not_seen _ -> Iarray.length z.cells = 0 | No_weather _ -> Iarray.length z.cells = 0 || cells_right g p z
            | _ -> cells_right g p z)
        && (Iarray.length z.seasons <= j || (W.season_at z.seasons j).year = 2017 + j
          && (match r with Not_seen _ | No_onset _ -> week = -1 | No_weather _ -> week = -1 || week = found | _ -> week = found))} =
  let n = Iarray.length z.seasons in let o = question g p z in
  refusal_right_def g p z r; beside_def g p z r; are_seasons_def g z.seasons;
  if j < n && are_seasons g z.seasons then begin
    one_year z.seasons n j;
    if undated z.seasons n then undated_there z.seasons n j else ();
    if weeks_in o z.seasons n then week_there o z.seasons n j else ()
  end else ()

(* {1 Refusals}  Where figures are right no refusal is, but for the one that names a corner of the watershed: that one is
   not shown to exclude figures here. *)
let (not_both @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f})
    (r : {r : refusal | refusal_right g p z r}) : {u : unit | match r with No_files (No_window _) -> true | _ -> false} =
  opened g p z f; files_good g p z f; figures_right_def g p z f; refusal_right_def g p z r; reason_def g p z r; sky_def g p z;
  let i = sky g p z in let m = maps_of g in let o = question g p z in let a = filled g p z f.weather in
  match r with
  | Fractions | Other_start | Other_rain -> ()
  | No_cropland _ -> C.right_def m (Pixels z.pixels); C.good_def m
  | No_weather _ -> W.good_def i
  | Not_seen k -> seen_there z.pixels.seen (spots i.site) k
  | No_onset _ -> O.right_def o (Onsets f.onsets); O.good_def o
  | No_files (No_window _) -> ()
  | No_files e ->
    filled_def g p z f.weather; weather_apart g p z.pixels.cropland z.seasons f.weather e; G.right_def a (Refused e);
    Grounded_facts.one_answer a f.figures e
