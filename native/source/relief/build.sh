#!/bin/bash
# Checks the join from heights to the labels and links the runner to build/source-relief, or to the folder given.
# It removes nothing: each file that it needs is written again.
set -e; here=$(cd "$(dirname "$0")" && pwd); cd "$here/../.."; out=${1:-build/source-relief}; mkdir -p "$out/vendor"
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson); readers=(geo raster export shape wcs)
python3 landforms/lean/same.py                           # the squared tangents of 5, 6 and 20 degrees are those of the theorems
proved=(areas/{zone,laws,kernel,table,input} outline/outline_{spec,laws,index,answer,window,exact,kernel,map}
  source/shared_{sums,terrain,meaning} library/{values,rounding,codes,best,mode,shares} runoff/arith terrain/terrain_{spec,laws,zone,labels}
  regrid/{grid_spec,grid_laws,place} source/terrain/terrain_{source,meaning,join}
  landforms/{filled,landforms_spec,ring,measure,limits,landforms,landforms_laws,reach,handover}
  source/relief/relief_{spec,laws,source,meaning,join})
cp vendor/*.ml vendor/*.mli "$out/vendor/"; cp inflate.c bounds.ml "${readers[@]/%/.ml}" areas/voxc areas/table.mli "${proved[@]/%/.ml}" \
  source/shared_files.ml "$here"/run.ml "$out/"
cd "$out"; I="-I vendor -I +unix"; names=("${proved[@]##*/}")
$VOX $I -c inflate.c $(for m in "${vendor[@]}"; do [ -f vendor/$m.mli ] && echo vendor/$m.mli; echo vendor/$m.ml; done)
for m in "${names[@]}" bounds; do [ $m = table ] && ./voxc -O3 -c table.mli; ./voxc -w -228 -O3 -c $m.ml; done
$VOX $I -O3 -c "${readers[@]/%/.ml}"
objects=("${vendor[@]/#/vendor/}" "${names[@]}" bounds "${readers[@]}")
echo "${objects[@]}" > objects                            # for breaks.py
./voxc $I -O3 unix.cmxa inflate.o -cclib -lz "${objects[@]/%/.cmx}" shared_files.ml run.ml -o run
