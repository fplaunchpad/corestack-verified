#!/bin/bash
# Checks the blocks, their examples and instances, and the twelve uses, and links the two
# runners and the timer to build/library. The definitions of the project are copied there
# unchanged.
set -e; cd "$(dirname "$0")/.."; out=build/library; rm -rf $out; mkdir -p $out
files=(); for m in $(cat library/order.txt); do cp $m.ml $out/; files+=($(basename $m).ml); done
cp library/{run,speed}.ml library/uses/run_uses.ml $out/; voxc=$PWD/areas/voxc
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; cd $out
$voxc -O3 "${files[@]}" run.ml -o run
$voxc -O3 "${files[@]/%.ml/.cmx}" run_uses.ml -o run_uses
$voxc -O3 -I +unix unix.cmxa "${files[@]/%.ml/.cmx}" speed.ml -o speed
