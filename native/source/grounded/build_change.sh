#!/bin/bash
# Checks the layer that works out the ground areas, on top of native/source/change as it is. Links to
# build/source_grounded/change: run_change, which is given no ground area, and given_change, the same program without this
# layer, which is.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}; source=$native/source
out=$native/build/source_grounded/change; mkdir -p "$out"; export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
bash "$source/change/build.sh" "$out"; mv "$out/run" "$out/given_change"
more=(library/values regrid/{grid_spec,grid_laws,place,regrid})
ground=(source/whole/parts source/shared_whole ground/ground_{spec,answer,kernel,facts}); new=($(cat "$here/order_change.txt"))
for m in "${more[@]}" "${ground[@]}"; do cp "$native/$m.ml" "$out/"; done
for m in areas "${new[@]}" without_change; do cp "$here/$m.ml" "$out/"; done
# The runner with this layer in the place of the program, without its areas and with a word more for a missing area. All are
# counted, so that none is left over.
r="$source/change/run.ml"; program='Change_join\.change'; areas='Shared_files\.ground earth first\.grid region'
[ "$(grep -c "$program" "$r")" = 2 ] && [ "$(grep -cE '\^ (reason|refusal) r' "$r")" = 2 ] && [ "$(grep -c "$areas" "$r")" = 1 ]
sed -E "s/$program/Without_change.change/; s/$areas/Plane.nothing ()/; s/\^ (reason|refusal) r/^ Without_change.words \1 r/" "$r" > "$out/run_change.ml"
cd "$out"; proved=("${more[@]##*/}"); after=("${ground[@]##*/}" "${new[@]}"); vox=$native/areas/voxc; I="-I vendor -I +unix"
for m in "${proved[@]}"; do "$vox" -w -228 -O3 -c $m.ml; done
"$vox" -w -a -O3 -no-alias-deps -c areas.ml                  # names only
for m in "${after[@]}"; do "$vox" -w -228 -O3 -c $m.ml; done
objects=($(cat objects) "${proved[@]}" areas "${after[@]}"); echo "${objects[@]}" > objects_change      # for breaks.py
"$vox" -w -228 -O3 -c without_change.ml
"$vox" $I -w -26 -O3 unix.cmxa inflate.o -cclib -lz "${objects[@]/%/.cmx}" shared_files.cmx without_change.cmx run_change.ml -o run_change
