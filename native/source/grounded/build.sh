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
for m in without without_season through; do "$vox" $I -w -228 -O3 -c $m.ml; done
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson)
files=(bounds geo raster export shape wcs); objects=(areas "${vendor[@]/#/vendor/}" "${whole[@]}" "${proved[@]}" "${files[@]}")
link() { "$vox" $I -O3 unix.cmxa inflate.o -cclib -lz "${@/%/.cmx}" $p.ml -o $p; }
p=run; link "${objects[@]}" without
p=run_season; link "${objects[@]}" "${more[@]}" without grounded_season without_season
p=run_joined; link "${objects[@]}" "${more[@]}" through
echo areas "${whole[@]}" "${proved[@]}" > objects           # for breaks.py
"$vox" -O3 areas.cmx $(for m in "${whole[@]}" "${proved[@]}"; do echo $m.cmx; done) edges.ml -o edges
