#!/bin/bash
# Checks the blocks, their examples and instances, and the twelve uses, and links the two
# runners and the timer to build/library. The definitions of the project are copied there
# unchanged. The first four files are the array library of Vox: warning 228 names each of its
# primitives that is trusted.
set -e; cd "$(dirname "$0")/.."; out=build/library; rm -rf $out; mkdir -p $out
trusted=(); files=(); cmx=()
for m in $(cat library/order.txt); do
  cp $m.ml $out/; cmx+=($(basename $m).cmx)
  case $m in
    ../.tools/*) cp $m.mli $out/; trusted+=($(basename $m).mli $(basename $m).ml) ;;
    *) files+=($(basename $m).ml) ;;
  esac
done
cp library/{run,speed}.ml library/uses/run_uses.ml $out/; voxc=$PWD/areas/voxc
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; cd $out
$voxc -O3 -w -228 -c "${trusted[@]}"
$voxc -O3 -c "${files[@]}"
$voxc -O3 "${cmx[@]}" run.ml -o run
$voxc -O3 "${cmx[@]}" run_uses.ml -o run_uses
$voxc -O3 -I +unix unix.cmxa "${cmx[@]}" speed.ml -o speed
