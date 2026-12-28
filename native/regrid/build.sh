#!/bin/bash
# Checks the moving of maps to other grids, and links the runner and the edge cases to
# build/regrid, or to the folder given. It removes nothing: each file it needs is written again.
set -e; here=$(cd "$(dirname "$0")" && pwd); cd "${NATIVE:-$here/..}"; out=${1:-build/regrid}; mkdir -p "$out/vendor"
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
vendor=(common lexer_utils codec basic safe raw yojson)
proved=(areas/{zone,laws,kernel,table,input} library/{values,rounding,codes,best,mode,shares} runoff/arith
  terrain/terrain_{spec,laws,zone,labels} "$here"/{grid_spec,grid_laws,place,regrid,most,triple,terrain_from})
cp areas/table.mli areas/voxc "$here"/{run,edges}.ml "${proved[@]/%/.ml}" "$out/"
for m in "${vendor[@]}"; do cp vendor/$m.ml "$out/vendor/"; done
cd "$out"; names=("${proved[@]##*/}"); echo "${vendor[@]/#/vendor/}" "${names[@]}" > names      # for breaks.py
for m in "${names[@]}"; do [ $m = table ] && ./voxc -O3 -c table.mli; ./voxc -O3 -c $m.ml; done
$VOX -I vendor -c $(for m in "${vendor[@]}"; do echo vendor/$m.ml; done)
./voxc -O3 "${names[@]/%/.cmx}" edges.ml -o edges
$VOX -extension refinement_types -I vendor -O3 $(for m in "${vendor[@]}"; do echo vendor/$m.cmx; done) "${names[@]/%/.cmx}" run.ml -o run
