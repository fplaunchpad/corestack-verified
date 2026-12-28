#!/bin/bash
# Checks the program, its laws and its examples, and links the runner to build/wells/run. The first four
# files are the array library of Vox. The files of the library are copied unchanged. The order is that of
# order.txt. Warning 228 names what is trusted and not proved: it is off for the array library, an error
# for the files that are proved, and it lists the four promises of run.ml.
set -e; cd "$(dirname "$0")/.."; out=build/wells; rm -rf $out; mkdir -p $out
trusted=(); files=(); cmx=()
for m in $(cat wells/order.txt); do
  cp $m.ml $out/; cmx+=($(basename $m).cmx)
  case $m in
    ../.tools/*) cp $m.mli $out/; trusted+=($(basename $m).mli $(basename $m).ml) ;;
    *) files+=($(basename $m).ml) ;;
  esac
done
cp wells/run.ml $out/; voxc=$PWD/areas/voxc
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; cd $out
$voxc -O3 -w -228 -c "${trusted[@]}"
$voxc -O3 -w @228 -c "${files[@]}"
$voxc -O3 "${cmx[@]}" run.ml -o run
