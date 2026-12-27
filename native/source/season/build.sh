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
all=("${old[@]}" "${added[@]}")
"$vox" -O3 -I +unix unix.cmxa areas.cmx "${all[@]/%/.cmx}" read.cmx run.ml -o run
"$vox" -O3 areas.cmx "${all[@]/%/.cmx}" edges.ml -o edges
