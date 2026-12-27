#!/bin/bash
# Checks the way from the land cover maps, the images and the daily rain to the drought classes and the other figures of a
# watershed, and links its runner to build/source_drought/run, or to the folder given. The finished stages are copied there
# unchanged. The modules of ../whole are built first, then those of ground/, ../grounded, indices/, gamma/, ../season with certain.ml,
# onset/ and cropland/.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}; out=${1:-$native/build/source_drought}
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
VOXLIB=${VOXLIB:-$native/../.tools/vox/verification/library}
bash "$here/../whole/build.sh" "$out"; out=$(cd "$out" && pwd); whole=($(cat "$out/names"))
lib=(vox_sequence vox_int_sequence vox_iarray borrow_iarray)
old=($(for m in $(cat "$native/ground/order.txt"); do echo ground/$m; done)
  $(for m in $(cat "$here/../grounded/order.txt"); do echo source/grounded/$m; done) library/values library/rounding $(tr ' ' '\n' < "$native/indices/order.txt" | grep '^\(indices\|gamma\)/')
  $(for m in $(cat "$here/../season/order.txt") read joined; do echo source/season/$m; done)
  source/season/certain source/grounded/grounded_season onset/{listed,onset_spec,onset_laws,onset_kernel,onset_handover,onset_meaning}
  $(for m in $(cat "$native/cropland/order.txt"); do echo cropland/$m; done))
new=($(cat "$here/order.txt"))
for m in "${lib[@]}"; do cp "$VOXLIB/$m.ml" "$VOXLIB/$m.mli" "$out/"; done
for m in "${old[@]}"; do cp "$native/$m.ml" "$out/"; done; for m in "${new[@]}" through; do cp "$here/$m.ml" "$out/"; done
cd "$out"; for m in "${lib[@]}"; do "$vox" -w -228 -O3 -c $m.mli $m.ml; done
for m in "${old[@]##*/}"; do "$vox" -w -228 -O3 -c $m.ml; done; echo "${old[@]##*/}" > old      # for breaks.py
[ "$2" = base ] && exit; for m in "${new[@]}" through; do "$vox" -O3 -c $m.ml; done
# The runner is the one of ../whole with another program behind it, and without its ground areas.
r="$here/../whole/run.ml"; areas='cm2 = ints g.h (ground_of g)'; [ "$(grep -c 'print (Source_kernel.run' "$r")" = 2 ]
[ "$(grep -cF "$areas" "$r")" = 1 ]
sed "s/print (Source_kernel\.run/Through.show print (/; s/$areas/cm2 = ints 0 (fun _ -> 0)/" "$r" > run.ml
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson)
all=(areas "${vendor[@]/#/vendor/}" "${whole[@]}" "${lib[@]}" "${old[@]##*/}" "${new[@]}" through bounds geo raster export shape wcs)
echo -I vendor -I +unix unix.cmxa inflate.o -cclib -lz "${all[@]/%/.cmx}" run.ml -o run > link      # for breaks.py
"$vox" -O3 $(cat link)
