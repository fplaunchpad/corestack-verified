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
I="-I vendor -I +unix"
$VOX $I -c inflate.c $(for m in "${vendor[@]}"; do [ -f vendor/$m.mli ] && echo vendor/$m.mli; echo vendor/$m.ml; done)
"$vox" -O3 -c bounds.ml; $VOX $I -O3 -c "${readers[@]/%/.ml}"
objects=(areas "${vendor[@]/#/vendor/}" "${all[@]}" bounds "${readers[@]}")
"$vox" $I -O3 unix.cmxa inflate.o -cclib -lz "${objects[@]/%/.cmx}" run.ml -o run
"$vox" $I -O3 areas.cmx "${all[@]/%/.cmx}" edges.ml -o edges
