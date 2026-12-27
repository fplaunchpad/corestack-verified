#!/bin/bash
# Checks the way from land cover maps to the cropland pixels of the 500 m images, and links the runner and the known
# answers to build/cropland, or to the folder given. The files of the finished stages are copied there unchanged. Those of
# areas/ and outline/ are packed into the module Areas, as in source/season. It removes nothing.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/.." && pwd)}
out=${1:-$native/build/cropland}; mkdir -p "$out/areas"; out=$(cd "$out" && pwd)
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
packed=(areas/{zone,laws,kernel,table,input} outline/outline_{spec,laws,index,answer,window,exact,kernel,map})
rest=(library/values library/rounding indices/indices_spec source/season/cells_spec)
new=($(cat "$here/order.txt")); cd "$native"
cp "${packed[@]/%/.ml}" areas/table.mli "$out/areas/"; cp "${rest[@]/%/.ml}" "$out/"
for m in "${new[@]}" run edges; do cp "$here/$m.ml" "$out/"; done
cd "$out/areas"; names=("${packed[@]##*/}")
for m in "${names[@]}"; do [ $m = table ] && "$vox" -O3 -for-pack Areas -c table.mli; "$vox" -w -228 -O3 -for-pack Areas -c $m.ml; done
"$vox" -O3 -pack -o ../areas.cmx "${names[@]/%/.cmx}"
cd ..; old=("${rest[@]##*/}"); for m in "${old[@]}"; do "$vox" -w -228 -O3 -c $m.ml; done
[ "$2" = base ] && exit; for m in "${new[@]}"; do "$vox" -O3 -c $m.ml; done
all=("${old[@]}" "${new[@]}"); for m in run edges; do "$vox" -O3 areas.cmx "${all[@]/%/.cmx}" $m.ml -o $m; done
