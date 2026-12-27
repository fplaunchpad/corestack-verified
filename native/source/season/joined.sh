#!/bin/bash
# Checks joined.ml on top of native/source/whole as it is, and links its runner to build/source_joined/run.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}; out=$native/build/source_joined
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
bash "$here/../whole/build.sh" "$out"; whole=($(cat "$out/names"))
old=(library/values library/rounding $(tr ' ' '\n' < "$native/indices/order.txt" | grep '^\(indices\|gamma\)/')); new=($(cat "$here/order.txt") read joined through)
for m in "${old[@]}"; do cp "$native/$m.ml" "$out/"; done; for m in "${new[@]}"; do cp "$here/$m.ml" "$out/"; done
grep -q Source_kernel.run "$here/../whole/run.ml"; sed 's/Source_kernel\.run/Through.run/' "$here/../whole/run.ml" > "$out/run.ml"
cd "$out"; I="-I vendor -I +unix"; for m in "${old[@]##*/}"; do "$vox" -w -228 -O3 -c $m.ml; done; for m in "${new[@]##*/}"; do "$vox" -O3 -c $m.ml; done
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson); all=(areas "${vendor[@]/#/vendor/}" "${whole[@]}" "${old[@]##*/}" "${new[@]##*/}" bounds geo raster export shape wcs)
echo $I unix.cmxa inflate.o -cclib -lz "${all[@]/%/.cmx}" run.ml -o run > link      # for breaks.py
"$vox" -O3 $(cat link)
