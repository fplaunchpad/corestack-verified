#!/bin/bash
# Checks the way from land cover maps to the cropland pixels of the 500 m images, and links the runner and the known
# answers to build/cropland, or to the folder given. The files of the finished stages are copied there unchanged. Those of
# areas/ and outline/ are packed into the module Areas, as in source/season. It removes nothing.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/.." && pwd)}
out=${1:-$native/build/cropland}; mkdir -p "$out/areas"; out=$(cd "$out" && pwd)
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
VOXLIB=${VOXLIB:-$native/../.tools/vox/verification/library}
# Warning 228 names each primitive of the Vox library that is trusted.
lib=(vox_sequence vox_int_sequence vox_iarray borrow_iarray)
packed=(areas/{zone,laws,kernel,table,input} outline/outline_{spec,laws,index,answer,window,exact,kernel,map})
rest=(library/values library/rounding indices/indices_spec source/season/cells_spec)
new=($(cat "$here/order.txt")); cd "$native"
cp "${packed[@]/%/.ml}" areas/table.mli "$out/areas/"; cp "${rest[@]/%/.ml}" "$out/"
for m in "${lib[@]}"; do cp "$VOXLIB/$m.ml" "$VOXLIB/$m.mli" "$out/"; done
for m in "${new[@]}" run edges; do cp "$here/$m.ml" "$out/"; done
cd "$out/areas"; names=("${packed[@]##*/}")
for m in "${names[@]}"; do [ $m = table ] && "$vox" -O3 -for-pack Areas -c table.mli; "$vox" -w -228 -O3 -for-pack Areas -c $m.ml; done
"$vox" -O3 -pack -o ../areas.cmx "${names[@]/%/.cmx}"
cd ..; for m in "${lib[@]}"; do "$vox" -w -228 -O3 -c $m.mli $m.ml; done
old=("${rest[@]##*/}"); for m in "${old[@]}"; do "$vox" -w -228 -O3 -c $m.ml; done
[ "$2" = base ] && exit; for m in "${new[@]}"; do "$vox" -O3 -c $m.ml; done
all=("${lib[@]}" "${old[@]}" "${new[@]}"); for m in run edges; do "$vox" -O3 areas.cmx "${all[@]/%/.cmx}" $m.ml -o $m; done
