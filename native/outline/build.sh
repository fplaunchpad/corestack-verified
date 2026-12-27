#!/bin/bash
# Checks the outlines and links the runner to build/outline/run. The files of areas/ and
# the readers are copied there unchanged.
set -e; cd "$(dirname "$0")/.."; out=build/outline; rm -rf $out; mkdir -p $out/vendor
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
vendor=(common lexer_utils codec basic safe raw yojson optics geojson_intf geojson)
library=(zone laws kernel table input); new=($(cat outline/order.txt)); readers=(geo raster export shape wcs)
cp vendor/*.ml vendor/*.mli $out/vendor/; cp inflate.c bounds.ml areas/voxc areas/table.mli outline/run.ml $out/
for m in "${library[@]}"; do cp areas/$m.ml $out/; done
for m in "${new[@]}"; do cp outline/$m.ml $out/; done
for m in "${readers[@]}"; do cp $m.ml $out/; done
[ -f outline/edges.ml ] && cp outline/edges.ml $out/
cd $out; I="-I vendor -I +unix"
$VOX $I -c inflate.c $(for m in "${vendor[@]}"; do [ -f vendor/$m.mli ] && echo vendor/$m.mli; echo vendor/$m.ml; done)
for f in zone.ml laws.ml kernel.ml table.mli table.ml input.ml "${new[@]/%/.ml}" bounds.ml; do ./voxc -w -228 -O3 -c $f; done
$VOX $I -O3 -c "${readers[@]/%/.ml}"
objects=("${vendor[@]/#/vendor/}" "${library[@]}" "${new[@]}" bounds "${readers[@]}")
./voxc $I -O3 unix.cmxa inflate.o -cclib -lz "${objects[@]/%/.cmx}" run.ml -o run
[ ! -f edges.ml ] || ./voxc -O3 zone.cmx kernel.cmx "${new[@]/%/.cmx}" edges.ml -o edges
