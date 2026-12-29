#!/bin/bash
# Checks the layer that works out the ground areas, on top of native/source/whole and of native/source/season/joined.ml as
# they are. Links to build/source_grounded: run and run_season, which are given no ground area; run_whole and run_joined,
# the same programs without this layer, which are; and edges.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}; source=$native/source
out=$native/build/source_grounded; mkdir -p "$out"; export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
bash "$source/whole/build.sh" "$out"; mv "$out/run" "$out/run_whole"; whole=($(cat "$out/names"))
ground=($(cat "$native/ground/order.txt")); new=($(cat "$here/order.txt"))
indices=(library/values library/rounding $(tr ' ' '\n' < "$native/indices/order.txt" | grep '^\(indices\|gamma\)/'))
season=($(cat "$source/season/order.txt") read joined)
for m in "${ground[@]}"; do cp "$native/ground/$m.ml" "$out/"; done
for m in "${new[@]}" grounded_season without without_season edges; do cp "$here/$m.ml" "$out/"; done
for m in "${indices[@]}"; do cp "$native/$m.ml" "$out/"; done; for m in "${season[@]}" through; do cp "$source/season/$m.ml" "$out/"; done
# The runner of native/source/whole with another kernel, and for the first two without its areas and with their own words.
areas='cm2 = ints g.h (ground_of g)'; kernel='print (Source_kernel\.run'; r="$source/whole/run.ml"
[ "$(grep -cF "$areas" "$r")" = 1 ] && [ "$(grep -c "$kernel" "$r")" = 2 ]
sed "s/$kernel/Without.show print (/; s/$areas/cm2 = ints 0 (fun _ -> 0)/" "$r" > "$out/run.ml"
sed "s/$kernel/Without_season.show print (/; s/$areas/cm2 = ints 0 (fun _ -> 0)/" "$r" > "$out/run_season.ml"
sed "s/$kernel/print (Through.run/" "$r" > "$out/run_joined.ml"
cd "$out"; I="-I vendor -I +unix"; proved=("${ground[@]}" "${new[@]}"); more=("${indices[@]##*/}" "${season[@]##*/}")
for m in "${proved[@]}" "${more[@]}" grounded_season; do "$vox" -w -228 -O3 -c $m.ml; done
# What has to be proved, written out here, so that a law that says less, or nothing, does not pass the build.
cat > grounded_contract.ml <<'END'
module Earth_says = struct
open Shared_whole
module A = Ground_answer
open Earth
let (limits @ total) (f : {f : frame | frame_exact f}) (r : int) :
    {u : unit | A.Row.fits f r = Limit.on_earth f r && A.Row.has_area f r = Limit.in_range f r && has f r = (Limit.on_earth f r && Limit.in_range f
      r)} =
  Earth.limits f r
end
module Grounded_facts_says = struct
open Stages
open Parts
open Shared_whole
open Grounded_spec
module S = Source_spec
open Grounded_facts
let (answer_is @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) :
    {u : unit | let cm2 = Earth.area (frame_of i.covers) in S.figures_right (bare i) cm2 f && S.scene_of (bare i) === scene i && (bare i).covers ===
      i.covers && (bare i).climate === i.climate} =
  Grounded_facts.answer_is i f
let (input_is @ total) (i : input) (g : S.ground) :
    {u : unit | let s = with_ground i g in s.name === i.name && s.outline === i.outline && s.covers === i.covers && s.soil === i.soil && s.slope ===
      i.slope && s.bins === i.bins && s.climate === i.climate && s.ground === g && bare i === with_ground i { frame = frame_of i.covers; first = 0;
      cm2 = no_area } && scene i === S.scene_of (bare i)} =
  Grounded_facts.input_is i g
let (reasons_hold @ total) (i : input) (r : {r : refusal | right i (Refused r)}) :
    {u : unit | match r with | Not c -> not (S.holds c (bare i)) | No_window a -> Outline_answer.right (scene i).grid (scene i).region a && (match a
      with Outline _ -> false | _ -> true) | No_area (w, l) -> S.good (bare i) && Outline_answer.window_right (scene i).grid (scene i).region w &&
      Outline_answer.smallest (scene i).grid (scene i).region w && Earth.because (frame_of i.covers) w.row w.height l} =
  Grounded_facts.reasons_hold i r
end
module Grounded_season_says = struct
open Parts
open Weather_spec
module G = Grounded_spec
module S = Source_spec
open Grounded_season
let (weather_apart @ total) (i : input) (x : Season_spec.weather) :
    {u : unit | let a = G.bare i.files in let b = G.bare (files_of i x) in Joined.files_of (join_of i) x === b && S.scene_of b === S.scene_of a &&
      S.good b = S.good a && b.covers === a.covers} =
  Grounded_season.weather_apart i x
let (says @ total) (i : input) (a : {a : answer | is_answer i a}) :
    {u : unit | let j : Joined.input = { files = G.bare i.files; sky = i.sky } in let sky = Joined.sky_of j in match a with | No_weather c -> not
      (satisfies sky c) | Other_name -> not (S.same_name i.files.name i.sky.name) | Other_years -> not (Joined.same_years j) | Not_ready f -> G.right
      i.files (Refused f) | Answer (l, x, r) -> good sky && Joined.same_years j && S.same_name i.files.name i.sky.name && are_lists sky l &&
      is_weather sky l x && G.right (files_of i x) r && (match r with Figures { dry = Some d; _ } -> Joined.all_exact sky l d.drought 0 (count
      i.sky.seasons) | _ -> true)} =
  Grounded_season.says i a
let (files_are @ total) (i : input) (x : Season_spec.weather) :
    {u : unit | let f = files_of i x in f.name === i.files.name && f.outline === i.files.outline && f.covers === i.files.covers && f.soil ===
      i.files.soil && f.slope === i.files.slope && f.bins === i.files.bins && (let c : S.climate = f.climate in let d : S.climate = i.files.climate in
      c.name === d.name && c.rain === d.rain && c.et === d.et && c.weather === x)} =
  Grounded_season.files_are i x
end
END
"$vox" -w -228 -O3 -c grounded_contract.ml
for m in without without_season through; do "$vox" $I -w -228 -O3 -c $m.ml; done
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson)
files=(bounds geo raster export shape wcs); objects=(areas "${vendor[@]/#/vendor/}" "${whole[@]}" "${proved[@]}" "${files[@]}")
link() { "$vox" $I -O3 unix.cmxa inflate.o -cclib -lz "${@/%/.cmx}" $p.ml -o $p; }
p=run; link "${objects[@]}" without
p=run_season; link "${objects[@]}" "${more[@]}" without grounded_season without_season
p=run_joined; link "${objects[@]}" "${more[@]}" through
echo areas "${whole[@]}" "${proved[@]}" > objects           # for breaks.py
"$vox" -O3 areas.cmx $(for m in "${whole[@]}" "${proved[@]}"; do echo $m.cmx; done) edges.ml -o edges
