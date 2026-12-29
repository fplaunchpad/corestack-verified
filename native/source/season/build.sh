#!/bin/bash
# Checks the way from an outline, images and daily rain to the drought classes, and links the runner and the known
# answers to build/source_season, or to the folder given. The finished stages are copied there unchanged. The files of
# areas/ and outline/ are packed into the module Areas, because runoff/ has modules with the same names.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}
out=${1:-$native/build/source_season}; mkdir -p "$out/areas"; out=$(cd "$out" && pwd)
rm -f "$out"/*.{ml,mli,cmi,cmx,o} "$out"/areas/*; export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
packed=(areas/{zone,laws,kernel,table,input} $(sed 's|^|outline/|' "$native/outline/order.txt"))
rest=(library/values library/rounding $(cat "$native/join/order.txt") $(for m in $(cat "$native/whole/order.txt"); do [ $m = whole ] || echo whole/$m; done)
  $(tr ' ' '\n' < "$native/indices/order.txt" | grep '^\(indices\|gamma\)/'))
new=($(cat "$here/order.txt"))
cd "$native"; cp "${packed[@]/%/.ml}" areas/table.mli "$out/areas/"; cp "${rest[@]/%/.ml}" "$out/"
for m in "${new[@]}" read run edges; do cp "$here/$m.ml" "$out/"; done
cd "$out/areas"; names=("${packed[@]##*/}")
for m in "${names[@]}"; do [ $m = table ] && "$vox" -O3 -for-pack Areas -c table.mli; "$vox" -w -228 -O3 -for-pack Areas -c $m.ml; done
"$vox" -O3 -pack -o ../areas.cmx "${names[@]/%/.cmx}"
cd ..; old=("${rest[@]##*/}"); added=("${new[@]##*/}"); echo "${added[@]}" > names      # for breaks.py
for m in "${old[@]}"; do "$vox" -w -228 -O3 -c $m.ml; done
[ "$2" = base ] && exit; for m in "${added[@]}" read; do "$vox" -O3 -c $m.ml; done
# What has to be proved, written out here, so that a law that says less, or nothing, does not pass the build.
cat > season_contract.ml <<'END'
module Shared_season_says = struct
open Indices_spec
open Weather_spec
open Weather_laws
open Shared_season
let (spi_is_supported @ total) (i : fit) (l : {l : lists | are_lists i l}) (j : {j : season_number | j < count i.seasons}) (k : window) :
    {u : unit | (let t : Indices_season.input = read_for i l j in Handover.supported t.rain t.first_rain t.cells (19 + k) (t.year - t.first_rain)
      (Indices_season.verdict_in t k))} =
  Shared_season.spi_is_supported i l j k
end
module Season_meaning_says = struct
open Areas.Outline_spec
open Indices_spec
open Cells_spec
open Weather_spec
open Weather_laws
open Shared_season
open Season_meaning
open Cell
let (sown_and_compared @ total) (i : Classes_spec.input) (f : {f : Classes_spec.figures | Classes_spec.is_answer i (Figures f)}) (j : {j :
  season_number | j < count i.weather.seasons}) :
    {u : unit | let maps = f.pixels.maps in let ground = f.pixels.ground in match year_at_ f.pixels.drought j, compared_at f.pixels.compared j with |
      Some d, Some a -> let sown k = Pixel_spec.part_area maps ground j (Sown k) in a.common = Pixel_spec.part_area maps ground j Common && a.land_ =
      Pixel_spec.inside maps ground j && 0 <= a.common && a.common <= a.land_ && 0 <= sown j && sown j <= a.common && d.season.sown = (if a.common = 0
      then -1 else 8 * sown j) && d.season.usual = (if a.common = 0 then -1 else sown 0 + sown 1 + sown 2 + sown 3 + sown 4 + sown 5 + sown 6 + sown
      7) | _ -> false} =
  Season_meaning.sown_and_compared i f j
let (land_limits @ total) (sown : Drought_spec.extent) (usual : Drought_spec.extent) :
    {u : unit | let m : int = Drought_spec.sown_level sown usual in let a : Bigint.t = Bigint.mul 100Z (Bigint.of_int sown) in
      (m = 2) = (0 <= sown && 0 < usual && Bigint.( <= ) a (Bigint.mul 75Z (Bigint.of_int usual)))
      && (1 <= m) = (0 <= sown && 0 < usual && Bigint.( < ) a (Bigint.mul 85Z (Bigint.of_int usual))) && 0 <= m && m <= 2} =
  Season_meaning.land_limits sown usual
end
END
"$vox" -w -228 -O3 -c season_contract.ml
all=("${old[@]}" "${added[@]}")
"$vox" -O3 -I +unix unix.cmxa areas.cmx "${all[@]/%/.cmx}" read.cmx run.ml -o run
"$vox" -O3 areas.cmx "${all[@]/%/.cmx}" edges.ml -o edges
