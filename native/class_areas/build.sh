#!/bin/bash
# Checks every proof and links the runner to build/class_areas_proof/run. The first four files are the
# array library of Vox: warning 228 names each of its primitives that is trusted.
set -e; cd "$(dirname "$0")/.."; out=build/class_areas_proof; mkdir -p $out
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; voxc=$PWD/areas/voxc
v=../.tools/vox/verification/library
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray"
for m in $trusted; do cp $v/$m.ml $v/$m.mli $out/; done
cp library/{values,rounding,shares,fill}.ml $out/
for m in $(cat class_areas/order.txt); do cp class_areas/$m.ml $out/; done
cp class_areas/run.ml $out/; cd $out; rm -f run
files=(); for m in $trusted; do files+=($m.mli $m.ml); done
$voxc -O3 -w -228 -c "${files[@]}"
cmx=(); for m in $trusted; do cmx+=($m.cmx); done
for m in values rounding shares fill $(cat ../../class_areas/order.txt); do $voxc -O3 -c $m.ml; cmx+=($m.cmx); done
$voxc -O3 "${cmx[@]}" run.ml -o run
cp ../../class_areas/edges.ml .; $voxc -O3 "${cmx[@]}" edges.ml -o edges
./edges
python3 ../../class_areas/runner_test.py
