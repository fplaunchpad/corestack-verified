#!/bin/bash
# Checks the way from the land cover maps, the images and the daily rain to the drought classes and the other figures of a
# watershed, and links its runner to build/source_drought/run, or to the folder given. The finished stages are copied there
# unchanged. The modules of ../whole are built first, then those of ground/, ../grounded, indices/, gamma/, ../season with certain.ml,
# onset/ and cropland/.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}; out=${1:-$native/build/source_drought}
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
VOXLIB=${VOXLIB:-$native/../.tools/vox/verification/library}
bash "$here/../whole/build.sh" "$out"; out=$(cd "$out" && pwd); whole=($(cat "$out/names"))
lib=(vox_sequence vox_int_sequence vox_iarray borrow_iarray)
old=($(for m in $(cat "$native/ground/order.txt"); do echo ground/$m; done)
  $(for m in $(cat "$here/../grounded/order.txt"); do echo source/grounded/$m; done) library/values library/rounding $(tr ' ' '\n' < "$native/indices/order.txt" | grep '^\(indices\|gamma\)/')
  $(for m in $(cat "$here/../season/order.txt") read joined; do echo source/season/$m; done)
  source/season/certain source/grounded/grounded_season onset/{listed,onset_spec,onset_laws,onset_kernel,onset_handover,onset_meaning}
  $(for m in $(cat "$native/cropland/order.txt"); do echo cropland/$m; done))
new=($(cat "$here/order.txt"))
for m in "${lib[@]}"; do cp "$VOXLIB/$m.ml" "$VOXLIB/$m.mli" "$out/"; done
for m in "${old[@]}"; do cp "$native/$m.ml" "$out/"; done; for m in "${new[@]}" through; do cp "$here/$m.ml" "$out/"; done
cd "$out"; for m in "${lib[@]}"; do "$vox" -w -228 -O3 -c $m.mli $m.ml; done
for m in "${old[@]##*/}"; do "$vox" -w -228 -O3 -c $m.ml; done; echo "${old[@]##*/}" > old      # for breaks.py
[ "$2" = base ] && exit; for m in "${new[@]}" through; do "$vox" -O3 -c $m.ml; done
# What has to be proved, written out here, so that a law that says less, or nothing, does not pass the build.
cat > drought_contract.ml <<'END'
module Full_meaning_says = struct
open Full_spec
open Full_laws
module M = Season_meaning
open Full_meaning
let (cropland_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (r : {r : int | 0 <= r && r < g.images.down})
  (c : {c : int | 0 <= c && c < g.images.across}) :
    {u : unit | let l : C.tally list = C.tallies g.grid (first_maps g.covers 8) (g.images.row + r) (g.images.col + c) in let here : bool = inside (sky
      g p z).site r c in from_place f.lists.crop 0 (Cells_spec.place g.images r c) = (here && Cropland_meaning.rains_lead l) && (not here || (C.years
      l = 8 && f.least_known <= C.pixels l))} =
  Full_meaning.cropland_says g p z f r c
let (least_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) :
    {k : int | has (spots (sky g p z).site) k && Values.item z.pixels.known k = f.least_known} =
  Full_meaning.least_says g p z f
let (maps_say @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j < 8}) (r : int) (c :
  int) :
    {u : unit | match Cropland_meaning.map_of (first_maps g.covers 8) j, S.cover_of g.covers j with | Some u, Some t -> u.year = 2017 + j && t.year =
      2017 + j && u.raster === t.raster && (let q : Cells_spec.Outline_spec.point = C.Centre.degrees u.frame r c in let s : S.scene = S.scene_of
      (bare_of g p) in Cells_spec.Outline_spec.centre_x s.grid c = Bigint.mul 9Z q.x && Cells_spec.Outline_spec.centre_y s.grid r = Bigint.mul 9Z q.y)
      | _ -> false} =
  Full_meaning.maps_say g p z f j r c
let (ground_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (r : int) (c : int) :
    {u : unit | let e : N.frame = G.frame_of g.covers in let s : S.scene = S.scene_of (bare_of g p) in let a = Earth.area e in a r = Earth.cm2 e r &&
      (not (Cells_spec.Outline_spec.belongs s.grid s.region r c) || (1 <= Earth.cm2 e r && Earth.cm2 e r <= 2_000_000_000 && Bigint.( = )
      (Bigint.of_int (Earth.cm2 e r)) (Ground_answer.Row.area e r))) && (match g.covers with [] -> false | t :: _ -> S.one_frame g.covers e
      t.raster.across t.raster.down)} =
  Full_meaning.ground_says g p z f r c
let (sown_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j < 80 && j <
  Iarray.length z.seasons}) :
    {u : unit | match f.figures.dry with None -> true | Some d -> (match M.year_at_ d.drought j, Source_facts.compared_at d.compared j with | Some y,
      Some a -> let s = S.scene_of (bare_of g p) in let cm2 = Earth.area (G.frame_of g.covers) in let sown k = (let at = Sown_meaning.sown_places s j
      k in Shared_sums.sum S.times at cm2) in (let at = Sown_meaning.all_places s j in a.common = Shared_sums.sum S.times at cm2) && a.land_ =
      S.zone_of s cm2 j && 0 <= a.common && a.common <= a.land_ && 0 <= sown j && sown j <= a.common && y.season.sown = (if a.common = 0 then -1 else
      8 * sown j) && y.season.usual = (if a.common = 0 then -1 else sown 0 + sown 1 + sown 2 + sown 3 + sown 4 + sown 5 + sown 6 + sown 7) | _ ->
      false)} =
  Full_meaning.sown_says g p z f j
let (onset_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j < 80 && j <
  Iarray.length z.seasons}) :
    {u : unit | let s : O.season = O.season (question g p z) (36 + j) in s.year = 2017 + j && 21 <= s.week && s.week <= 35 && (W.season_at z.seasons
      j).year = s.year && (W.season_at z.seasons j).onset = s.week && (match onset_at f.onsets j with None -> false | Some t -> O.same t s) && (match
      f.figures.dry with None -> true | Some d -> (match M.year_at_ d.drought j with None -> false | Some y -> y.season.onset = s.week - 19))} =
  Full_meaning.onset_says g p z f j
let (cells_say @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (n : {n : int | 0 <= n && n < Iarray.length
  z.cells}) :
    {u : unit | (question g p z).cells === z.cells && Iarray.length z.cells = Iarray.length f.lists.cells && Values.item z.cells n = Values.item
      f.lists.cells n} =
  Full_meaning.cells_say g p z f n
let (rain_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (y : {y : int | 1981 <= y && g.first_rain <= y &&
  y < 2017 + Iarray.length z.seasons}) (d : {d : int | 0 <= d && d < 112}) (k : {k : int | 0 <= k && k < Cells_spec.size g.rain_part}) :
    {u : unit | let across : int = g.rain_part.across in let days : H.days = g.days in Indices_spec.read g.rain (366 * (y - g.first_rain) + 126 +
      Indices_spec.leap_day y + d) k = Indices_spec.read days.rain (117 * (y - 1981) + d) ((across + 20) * (10 + O.row_in across k) + 10 + O.col_in
      across k)} =
  Full_meaning.rain_says g p z f y d k
let (marks_say @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j < 80 && j <
  Iarray.length z.seasons}) (k : Certain.window_number) (w : Certain.week_number) :
    {u : unit | match season_of f j with None -> f.figures.dry === None | Some s -> Certain.whole s && class_given f j k = Drought_spec.window s k &&
      label_given f j w = Drought_spec.label s 25 w && class_certain f j k = Certain.window_certain s k && label_certain f j w = Certain.week_certain
      s w} =
  Full_meaning.marks_say g p z f j k w
let (certain_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j < 80 && j <
  Iarray.length z.seasons}) (k : Certain.window_number) (w : Certain.week_number) (y : Drought_spec.season) :
    {u : unit | match season_of f j with None -> true | Some s -> (not (class_certain f j k && Certain.fills s y k) || Drought_spec.window y k =
      class_given f j k) && (not (label_certain f j w && Certain.fills_week s y w) || Drought_spec.label y 25 w = label_given f j w)} =
  Full_meaning.certain_says g p z f j k w y
let (not_certain_class @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j < 80 && j <
  Iarray.length z.seasons}) (k : {k : Certain.window_number | not (class_certain f j k)}) :
    {y : Drought_spec.season option | match season_of f j, y with None, _ -> true | _, None -> false | Some s, Some y -> Certain.fills s y k && not
      (Drought_spec.window y k = class_given f j k)} =
  Full_meaning.not_certain_class g p z f j k
let (not_certain_label @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j < 80 && j <
  Iarray.length z.seasons}) (w : {w : Certain.week_number | not (label_certain f j w)}) :
    {y : Drought_spec.season option | match season_of f j, y with None, _ -> true | _, None -> false | Some s, Some y -> Certain.fills_week s y w &&
      not (Drought_spec.label y 25 w = label_given f j w)} =
  Full_meaning.not_certain_label g p z f j w
let (class_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j < 80 && j <
  Iarray.length z.seasons}) (k : Shared_season.window) :
    {u : unit | match f.figures.dry with None -> true | Some d -> (match M.year_at_ d.drought j with None -> false | Some y -> M.number_at y.windows k
      = Shared_season.class_of_window (W.read_for (sky g p z) f.lists j) y.season k && (M.number_at y.windows k = 0 || (O.season (question g p z) (36
      + j)).week <= 19 + k))} =
  Full_meaning.class_says g p z f j k
let (label_says @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (j : {j : int | 0 <= j && j < 80 && j <
  Iarray.length z.seasons}) (w : {w : Drought_spec.weeks | w < 25}) :
    {u : unit | match f.figures.dry with None -> true | Some d -> (match M.year_at_ d.drought j with None -> false | Some y -> M.says_label y w)} =
  Full_meaning.label_says g p z f j w
let (indices_read @ total) (g : region) (p : place) (z : result) (l : W.lists) (j : int) :
    {u : unit | let t : Indices_season.input = W.read_for (sky g p z) l j in t.ndvi === g.ndvi && t.ndwi === g.ndwi && t.clear === g.clear &&
      t.first_green = g.first_green && t.et === g.et && t.pet === g.pet && t.first_water = g.first_water && t.rain === g.rain && t.first_rain =
      g.first_rain && t.cloudy_years = g.cloudy_years && t.least = g.least && t.crop === l.crop && t.cells === l.cells && t.year = (W.season_at
      z.seasons j).year} =
  Full_meaning.indices_read g p z l j
let (onset_reads @ total) (g : region) (p : place) (z : result) :
    {u : unit | let o : O.input = question g p z in let e : H.days = g.days in o.rain === e.rain && o.stations === e.stations && o.rain_days ===
      e.rain_days && o.station_days === e.station_days && o.row = g.rain_part.row && o.col = g.rain_part.col && o.down = g.rain_part.down && o.across
      = g.rain_part.across} =
  Full_meaning.onset_reads g p z
let (files_read @ total) (g : region) (p : place) (z : result) (x : Season_spec.weather) :
    {u : unit | let a : G.input = filled g p z x in a.name === p.name && a.outline === p.outline && a.covers === g.covers && a.soil === p.soil &&
      a.slope === p.slope && a.bins === p.bins && a.climate.name === p.climate && a.climate.rain === p.rain && a.climate.et === p.et &&
      a.climate.weather === x} =
  Full_meaning.files_read g p z x
let (place_says @ total) (g : region) (p : place) (z : result) :
    {u : unit | let s : Cells_spec.site = (sky g p z).site in let m : C.input = maps_of g in s.grid === g.grid && s.images === g.images && s.rain ===
      g.rain_part && m.grid === g.grid && m.images === g.images && s.region === S.region_of p.outline && s.degree === N.Exact.degree () && s.cropland
      === z.pixels.cropland} =
  Full_meaning.place_says g p z
let (first_years @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) :
    {u : unit | g.first_green = 2000 && g.first_rain = 1981} =
  Full_meaning.first_years g p z f
let (not_both @ total) (g : region) (p : place) (z : result) (f : {f : figures | answers g p z f}) (r : {r : refusal | refusal_right g p z r}) :
    {u : unit | match r with No_files (No_window _) -> true | _ -> false} =
  Full_meaning.not_both g p z f r
let (refusal_says @ total) (g : region) (p : place) (z : result) (r : {r : refusal | refusal_right g p z r}) :
    {u : unit | match r with | Fractions -> one_in_fractions g.covers 8 | Other_start -> not (g.first_green = 2000) || not (g.first_rain = 1981) |
      No_cropland c -> not (C.satisfies (maps_of g) c) | No_weather c -> not (W.satisfies (sky g p z) c) | Not_seen k -> has (spots (sky g p z).site)
      k && not (Values.item z.pixels.seen k = 8) && first_without z.pixels.seen (spots (sky g p z).site) k | Other_rain -> not (H.same_rain (sky g p
      z) (question g p z) (O.year_count (question g p z))) | No_onset c -> not (O.satisfies (question g p z) c) | No_files (Not c) -> not (S.holds c
      (bare_of g p)) | No_files (No_window a) -> let s : S.scene = S.scene_of (bare_of g p) in Areas.Outline_answer.right s.grid s.region a && (match
      a with Outline _ -> false | _ -> true) | No_files (No_area (w, l)) -> let s : S.scene = S.scene_of (bare_of g p) in S.good (bare_of g p) &&
      Areas.Outline_answer.window_right s.grid s.region w && Earth.because (G.frame_of g.covers) w.row w.height l} =
  Full_meaning.refusal_says g p z r
let (beside_says @ total) (g : region) (p : place) (z : result) (r : {r : refusal | refusal_right g p z r}) (j : {j : int | 0 <= j && j < 80}) :
    {u : unit | match r with | Fractions | Other_start | No_cropland _ -> Iarray.length z.pixels.cropland = 0 && Iarray.length z.seasons = 0 &&
      Iarray.length z.cells = 0 | _ -> let week : int = (W.season_at z.seasons j).onset in let found : int = (O.season (question g p z) (36 + j)).week
      in C.right (maps_of g) (Pixels z.pixels) && Iarray.length z.seasons = S.years_of g.covers && (match r with | Not_seen _ -> Iarray.length z.cells
      = 0 | No_weather _ -> Iarray.length z.cells = 0 || cells_right g p z | _ -> cells_right g p z) && (Iarray.length z.seasons <= j || (W.season_at
      z.seasons j).year = 2017 + j && (match r with Not_seen _ | No_onset _ -> week = -1 | No_weather _ -> week = -1 || week = found | _ -> week =
      found))} =
  Full_meaning.beside_says g p z r j
end
END
"$vox" -w -228 -O3 -c drought_contract.ml
# The runner is the one of ../whole with another program behind it, and without its ground areas.
r="$here/../whole/run.ml"; areas='cm2 = ints g.h (ground_of g)'; [ "$(grep -c 'print (Source_kernel.run' "$r")" = 2 ]
[ "$(grep -cF "$areas" "$r")" = 1 ]
sed "s/print (Source_kernel\.run/Through.show print (/; s/$areas/cm2 = ints 0 (fun _ -> 0)/" "$r" > run.ml
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson)
all=(areas "${vendor[@]/#/vendor/}" "${whole[@]}" "${lib[@]}" "${old[@]##*/}" "${new[@]}" through bounds geo raster export shape wcs)
echo -I vendor -I +unix unix.cmxa inflate.o -cclib -lz "${all[@]/%/.cmx}" run.ml -o run > link      # for breaks.py
"$vox" -O3 $(cat link)
