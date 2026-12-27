#!/bin/bash
# Checks the pipeline and the library files that it uses, and links the runner and the examples to
# build/indicators. The first four files are the array library of Vox: warning 228 names each of its
# primitives that is trusted.
set -e; cd "$(dirname "$0")/.."; out=build/indicators; rm -rf $out; mkdir -p $out
trusted=(); files=(); cmx=()
for m in $(cat indicators/order.txt); do
  cp $m.ml $out/; cmx+=($(basename $m).cmx)
  case $m in
    ../.tools/*) cp $m.mli $out/; trusted+=($(basename $m).mli $(basename $m).ml) ;;
    *) files+=($(basename $m).ml) ;;
  esac
done
cp indicators/{run,edges}.ml $out/; voxc=$PWD/areas/voxc
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; cd $out
$voxc -O3 -w -228 -c "${trusted[@]}"
$voxc -O3 -c "${files[@]}"
$voxc -O3 "${cmx[@]}" run.ml -o run
$voxc -O3 "${cmx[@]}" edges.ml -o edges
./edges
