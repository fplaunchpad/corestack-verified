#!/bin/bash
# Checks the areas of change and links the runner to build/change/run.
set -e; cd "$(dirname "$0")/.."; out=build/change; rm -rf $out; mkdir -p $out/vendor
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson)
library=(zone laws kernel table input); new=(change_spec change_laws change_kernel change_table)
readers=(geo raster export shape wcs)
cp vendor/*.ml vendor/*.mli $out/vendor/; cp inflate.c bounds.ml areas/voxc areas/table.mli change/window.ml change/run.ml $out/
for m in "${library[@]}"; do cp areas/$m.ml $out/; done
for m in "${new[@]}"; do cp change/$m.ml $out/; done
for m in "${readers[@]}"; do cp $m.ml $out/; done
cd $out; I="-I vendor -I +unix"
$VOX $I -c inflate.c $(for m in "${vendor[@]}"; do [ -f vendor/$m.mli ] && echo vendor/$m.mli; echo vendor/$m.ml; done)
for f in zone.ml laws.ml kernel.ml table.mli table.ml input.ml "${new[@]/%/.ml}" bounds.ml; do ./voxc -O3 -c $f; done
$VOX $I -O3 -c "${readers[@]/%/.ml}"
objects=("${vendor[@]/#/vendor/}" "${library[@]}" "${new[@]}" bounds "${readers[@]}")
$VOX $I -extension refinement_types -O3 unix.cmxa inflate.o -cclib -lz "${objects[@]/%/.cmx}" window.ml run.ml -o run
