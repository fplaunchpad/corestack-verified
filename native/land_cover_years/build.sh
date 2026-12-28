#!/bin/bash
# Checks everything and links the runner to build/land_cover_years/run. The first four files are the array
# library of Vox: warning 228 names each of its primitives that is trusted.
set -e; cd "$(dirname "$0")/.."; out=build/land_cover_years; mkdir -p $out
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
voxc=$PWD/areas/voxc; trusted=(); files=(); cmx=()
for m in $(cat land_cover_years/order.txt); do
  b=$(basename $m); cmp -s $m.ml $out/$b.ml || cp $m.ml $out/; cmx+=($b.cmx)
  case $m in ../.tools/*) cp $m.mli $out/; trusted+=($b.mli $b.ml) ;; *) files+=($b.ml) ;; esac
done
cp land_cover_years/run.ml $out/; cd $out
$voxc -O3 -w -228 -c "${trusted[@]}"
$voxc -O3 -c "${files[@]}"
$voxc -O3 "${cmx[@]}" run.ml -o run
