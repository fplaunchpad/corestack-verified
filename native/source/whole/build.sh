#!/bin/bash
# Checks the way from files to figures and links the runner to build/source_whole/run, or to the
# folder given. The outline and the moving of maps speak of the modules of areas/, and runoff/ has
# modules with the same names. So all three are packed into the module Areas.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}
out=${1:-$native/build/source_whole}; mkdir -p "$out/areas" "$out/vendor"; out=$(cd "$out" && pwd)
rm -f "$out"/*.{ml,mli,cmi,cmx,o} "$out"/areas/*
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson); readers=(geo raster export shape wcs)
packed=(areas/{zone,laws,kernel,table,input} $(sed 's|^|outline/|' "$native/outline/order.txt") library/values
  regrid/{grid_spec,grid_laws,place,regrid})
rest=($(cat "$native/join/order.txt") $(for m in $(cat "$native/whole/order.txt"); do [ $m = whole ] || echo whole/$m; done))
new=($(cat "$here/order.txt"))   # shared_whole is one folder up
cd "$native"; cp "${packed[@]/%/.ml}" areas/table.mli "$out/areas/"
cp "${rest[@]/%/.ml}" "${readers[@]/%/.ml}" bounds.ml inflate.c "$out/"
cp vendor/*.ml vendor/*.mli "$out/vendor/"; for m in "${new[@]}" run edges; do
  if [ -f "$here/$m.ml" ]; then cp "$here/$m.ml" "$out/"; else cp "$here/../$m.ml" "$out/"; fi; done
cd "$out/areas"; names=("${packed[@]##*/}")
for m in "${names[@]}"; do [ $m = table ] && "$vox" -O3 -for-pack Areas -c table.mli
  "$vox" -w -228 -O3 -for-pack Areas -c $m.ml
done
"$vox" -O3 -pack -o ../areas.cmx "${names[@]/%/.cmx}"
cd ..; all=("${rest[@]##*/}" "${new[@]}"); echo "${all[@]}" > names      # for breaks.py
for m in "${all[@]}"; do [ "$2" = base ] && [ $m = parts ] && exit; "$vox" -w -228 -O3 -c $m.ml; done
# What has to be proved, written out here, so that a law that says less, or nothing, does not pass the build.
cat > source_contract.ml <<'END'
module Shared_whole_says = struct
open Parts
open Shared_whole
open Exact
let (cell_under @ total) (s : {s : sheet | frame_exact s.frame && sized s}) (g : Outline_spec.grid) (r : int) (c : int) :
    {o : int * int | let (i, k) = o in let x = Outline_spec.centre_x g c in let y = Outline_spec.centre_y g r in let down = Iarray.length s.cells in
      under (layer_of s) g r c = Regrid.cell (-1) s.cells i k && (if i = -1 then Bigint.( < ) (Side.north s 0) y || Bigint.( <= ) y (Side.north s
      down) else 0 <= i && i < down && Bigint.( <= ) y (Side.north s i) && Bigint.( < ) (Side.north s (i + 1)) y) && (if k = -1 then Bigint.( < ) x
      (Side.west s 0) || Bigint.( <= ) (Side.west s s.across) x else 0 <= k && k < s.across && Bigint.( <= ) (Side.west s k) x && Bigint.( < ) x
      (Side.west s (k + 1)))} =
  Shared_whole.cell_under s g r c
end
module Source_laws_says = struct
open Stages
open Parts
open Shared_whole
open Source_spec
open Source_laws
let (all_counted @ total) (i : input) (e : {e : extent | extent_right i e}) (r : int) (c : {c : int | r < e.row || e.row + e.height <= r || c < e.col
  || e.col + e.width <= c}) :
    {u : unit | Outline_spec.belongs (scene_of i).grid (scene_of i).region r c = false} =
  Source_laws.all_counted i e r c
end
module Sown_meaning_says = struct
open Stages
open Parts
open Shared_whole
open Source_spec
open Sown_meaning
let (missing_together @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int) (a : {a : Pixel_spec.compared | is_compared a s cm2 j && a.common <=
  1_000_000_000_000_000}) :
    {u : unit | (sown_area s cm2 j = -1) = (a.common = 0) && (usual_area s cm2 j = -1) = (a.common = 0) && sown_area s cm2 j <= 8 * a.common &&
      usual_area s cm2 j <= 8 * a.common} =
  Sown_meaning.missing_together s cm2 j a
let (only_common @ total) (s : scene) (t : scene) (cm2 : (int -> int) @ total) (j : int) (same : ((k : {k : int | (0 <= k && k < 8) || k = j}) -> (r :
  int) -> (c : int) -> {u : unit | same_use s t j k r c}) @ total) :
    {u : unit | sown_area s cm2 j = sown_area t cm2 j && usual_area s cm2 j = usual_area t cm2 j && part_area s cm2 j Common = part_area t cm2 j
      Common} =
  Sown_meaning.only_common s t cm2 j same
let (other_season @ total) (s : scene) (t : scene) (cm2 : (int -> int) @ total) (i : int) (same : ((k : {k : int | (0 <= k && k < 8) || k = i}) -> (r
  : int) -> (c : int) -> {u : unit | code s k r c = code t k r c}) @ total) :
    {u : unit | sown_area s cm2 i = sown_area t cm2 i && usual_area s cm2 i = usual_area t cm2 i && part_area s cm2 i Common = part_area t cm2 i
      Common} =
  Sown_meaning.other_season s t cm2 i same
let (without_gap @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int) (full : ((r : int) -> (c : int) -> {u : unit | is_common s j r c ||
  inside s r c = false}) @ total) :
    {u : unit | part_area s cm2 j Common = zone_of s cm2 j && sown_area s cm2 j = (if zone_of s cm2 j <= 0 then -1 else 8 * kharif_classes s cm2 j) &&
      usual_area s cm2 j = (if zone_of s cm2 j <= 0 then -1 else whole_years s cm2 8)} =
  Sown_meaning.without_gap s cm2 j full
end
module Source_facts_says = struct
open Stages
open Parts
open Shared_whole
open Source_spec
open Source_facts
let (compared_figure @ total) (i : input) (cm2 : (int -> int) @ total) (f : figures) (d : dry) (j : {j : int | 0 <= j && j < years_of i.covers &&
  figures_right i cm2 f && f.dry === Some d}) :
    {u : unit | let s = scene_of i in match drought_at d.drought j, compared_at d.compared j with | Some x, Some a -> let z : Drought_spec.season =
      x.season in let sown k = (let at = Sown_meaning.sown_places s j k in Shared_sums.sum times at cm2) in (let at = Sown_meaning.all_places s j in
      a.common = Shared_sums.sum times at cm2) && a.land_ = zone_of s cm2 j && 0 <= a.common && a.common <= a.land_ && 0 <= sown j && sown j <=
      a.common && z.sown = (if a.common = 0 then -1 else 8 * sown j) && z.usual = (if a.common = 0 then -1 else sown 0 + sown 1 + sown 2 + sown 3 +
      sown 4 + sown 5 + sown 6 + sown 7) | _ -> false} =
  Source_facts.compared_figure i cm2 f d j
let (season_figure @ total) (i : input) (cm2 : (int -> int) @ total) (f : figures) (d : dry)
    (j : {j : int | 0 <= j && j < years_of i.covers
      && figures_right i cm2 f && f.dry === Some d}) (w : {w : int | 0 <= w && w < 25}) :
    {u : unit | let x = i.climate.weather in let s = scene_of i in
      match drought_at d.drought j with
      | None -> false
      | Some d ->
        let z : Drought_spec.season = d.season in
        d.ok && z.onset = Season_spec.onset_of (Join_spec.cell x.onset j)
        && Join_spec.cell z.rain w = Join_spec.cell x.rain (52 * j + 18 + w)
          && Join_spec.cell z.normal w = Join_spec.cell x.normal (52 * j + 18 + w)
        && (22 <= w || (Join_spec.cell z.vci w = Join_spec.cell x.vci (22 * j + w)
          && Join_spec.cell z.mai w = Join_spec.cell x.mai (22 * j + w)
          && Join_spec.cell z.spi w = (if Join_spec.cell x.spi_known (22 * j + w) = 1
            then Season_spec.milli (Join_spec.cell x.spi (22 * j + w))
             else -1_000_000)))
        && z.sown = sown_area s cm2 j && z.usual = usual_area s cm2 j && 8 <= years_of i.covers} =
  Source_facts.season_figure i cm2 f d j w
end
module Source_meaning_says = struct
let (drought_levels @ total) (x : {x : int | 0 <= x && x <= 10_000}) (sown : {a : int | 0 <= a && a <= 100_000_000_000_000_000}) (usual : {a : int | 0 < a
  && a <= 100_000_000_000_000_000}) :
    {u : unit | (Drought_spec.vci_level x = 2) = (x < 4_000) && (1 <= Drought_spec.vci_level x) = (x < 6_000) && (Drought_spec.mai_level x = 2) = (x <= 5_000)
      && (1 <= Drought_spec.mai_level x) = (x <= 7_500) && (Drought_spec.sown_level sown usual = 2) = (4 * sown <= 3 * usual)
      && (1 <= Drought_spec.sown_level sown usual) = (4 * sown <= 3 * usual || 20 * sown < 17 * usual)} =
  Source_meaning.drought_levels x sown usual
end
END
"$vox" -w -228 -O3 -c source_contract.ml
I="-I vendor -I +unix"
$VOX $I -c inflate.c $(for m in "${vendor[@]}"; do [ -f vendor/$m.mli ] && echo vendor/$m.mli; echo vendor/$m.ml; done)
"$vox" -O3 -c bounds.ml; $VOX $I -O3 -c "${readers[@]/%/.ml}"
objects=(areas "${vendor[@]/#/vendor/}" "${all[@]}" bounds "${readers[@]}")
"$vox" $I -O3 unix.cmxa inflate.o -cclib -lz "${objects[@]/%/.cmx}" run.ml -o run
"$vox" $I -O3 areas.cmx "${all[@]/%/.cmx}" edges.ml -o edges
