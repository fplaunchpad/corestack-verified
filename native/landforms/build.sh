#!/bin/bash
# Checks the landforms, and links the runner and the edge cases to build/landforms, or to the folder given.
set -e; here=$(cd "$(dirname "$0")" && pwd); cd "$here/.."; out=${1:-build/landforms}; mkdir -p "$out"
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
proved=(areas/{zone,laws,kernel,table,input} library/{values,rounding,codes,best,mode,shares} runoff/arith
  terrain/terrain_{spec,laws,zone} landforms/{filled,landforms_spec,ring,measure,limits,landforms,landforms_laws,reach,handover})
python3 landforms/lean/same.py
rm -f "$out"/*.{ml,mli,cm*,o}
cp areas/table.mli areas/voxc landforms/{run,edges}.ml "${proved[@]/%/.ml}" "$out"/
cd "$out"; names=("${proved[@]##*/}"); echo "${names[@]}" > names      # for breaks.py
for m in "${names[@]}"; do [ $m = table ] && ./voxc -O3 -c table.mli; ./voxc -O3 -c $m.ml; done
./voxc -O3 "${names[@]/%/.cmx}" run.ml -o run
./voxc -O3 "${names[@]/%/.cmx}" edges.ml -o edges
