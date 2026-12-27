#!/bin/bash
# Checks the layer that works out the ground areas, on top of native/source/terrain and relief as they are. Links to
# build/source_grounded/relief: run_terrain and run_relief, which are given no ground area, and given_terrain and given_relief,
# the same programs without this layer, which are.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}; source=$native/source
out=$native/build/source_grounded/relief; mkdir -p "$out"; export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
bash "$source/relief/build.sh" "$out"; mv "$out/run" "$out/given_relief"
under=(regrid/regrid source/whole/parts source/shared_whole ground/ground_{spec,answer,kernel,facts}); new=($(cat "$here/order_relief.txt"))
for m in "${under[@]}"; do cp "$native/$m.ml" "$out/"; done
for m in areas "${new[@]}" without_relief; do cp "$here/$m.ml" "$out/"; done
# The runners with this layer in the place of the programs, without their areas and with a word more for a missing area. All are
# counted, so that none is left over.
swap() {      # RUNNER PROGRAM NAME AREAS TIMES WORDS
  local r="$source/$1/run.ml"; [ "$(grep -c "$2" "$r")" = 2 ] && [ "$(grep -cE "$4" "$r")" = "$5" ]
  [ "$(grep -cE '(\^ |\()reason r' "$r")" = 2 ]
  sed -E "s/(\\^ |\\()reason r/\\1$6 r/; s/\\(cover r/(Without_relief.terrain_words cover r/; s/$2/Without_relief.$3/; \
 s/$4/Plane.nothing ()/; s/Terrain_join\.labels/Without_relief.terrain/" "$r" > "$out/run_$1.ml"
}
swap terrain 'Terrain_join\.labels' terrain 'Shared_files\.ground Shared_files\.ellipsoid (own\.)?grid region' 2 'Without_relief.terrain_words reason'
swap relief 'Relief_join\.labels' relief 'Shared_files\.ground Shared_files\.ellipsoid g region' 1 'Without_relief.relief_words reason cover'
cp "$source/terrain/run.ml" "$out/given_terrain.ml"
cd "$out"; after=("${under[@]##*/}" "${new[@]}"); vox=$native/areas/voxc; I="-I vendor -I +unix"
"$vox" -w -228 -O3 -c regrid.ml; "$vox" -w -a -O3 -no-alias-deps -c areas.ml                  # names only
for m in "${after[@]:1}"; do "$vox" -w -228 -O3 -c $m.ml; done
objects=($(cat objects) regrid areas "${after[@]:1}"); echo "${objects[@]}" > objects_relief      # for breaks.py
"$vox" -w -228 -O3 -c without_relief.ml
for p in run_terrain run_relief given_terrain; do
  "$vox" $I -w -26 -O3 unix.cmxa inflate.o -cclib -lz "${objects[@]/%/.cmx}" shared_files.cmx without_relief.cmx $p.ml -o $p
done
