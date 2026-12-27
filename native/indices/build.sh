#!/bin/bash
# Checks the proofs and links the runner and the known answers to build/indices.
set -e; cd "$(dirname "$0")/.."; out=build/indices; mkdir -p $out
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
files=(); for m in $(cat indices/order.txt); do cp $m.ml $out/; files+=($(basename $m).ml); done
cp indices/run.ml indices/edges.ml $out/; cd $out
../../areas/voxc -O3 "${files[@]}" run.ml -o run
../../areas/voxc -O3 "${files[@]/%.ml/.cmx}" edges.ml -o edges
