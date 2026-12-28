#!/bin/bash
# Checks the proofs of the files here and of the library that they use, and links the runner to build/class_areas_proof/run. The first four files are the
# array library of Vox: warning 228 names each of its primitives that is trusted.
set -e; cd "$(dirname "$0")/.."; out=build/class_areas_proof; mkdir -p $out
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; voxc=$PWD/areas/voxc
v=../.tools/vox/verification/library
# Warning 228 names each step that Vox takes without a proof. It is an error in all files but those four.
bash class_areas/text_check.sh class_areas; checked="-w +228 -warn-error +228"
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray"
for m in $trusted; do cp $v/$m.ml $v/$m.mli $out/; done
cp library/{values,rounding,shares,fill}.ml $out/
for m in $(cat class_areas/order.txt); do cp class_areas/$m.ml $out/; done
cp class_areas/run.ml $out/; cd $out; rm -f run
files=(); for m in $trusted; do files+=($m.mli $m.ml); done
$voxc -O3 -w -228 -c "${files[@]}"
cmx=(); for m in $trusted; do cmx+=($m.cmx); done
for m in values rounding shares fill $(cat ../../class_areas/order.txt); do $voxc $checked -O3 -c $m.ml; cmx+=($m.cmx); done
$voxc $checked -O3 "${cmx[@]}" run.ml -o run
cp ../../class_areas/edges.ml .; $voxc $checked -O3 "${cmx[@]}" edges.ml -o edges
./edges
python3 ../../class_areas/runner_test.py
