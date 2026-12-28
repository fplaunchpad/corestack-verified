#!/bin/bash
# Checks the proofs, links the runner and the examples to build/deforestation, and runs both. Needs the Vox
# compiler in .tools/vox and z3. The first files are the array and number libraries of Vox:
# warning 228 names each of their primitives that is trusted.
set -e; cd "$(dirname "$0")/.."; out=build/deforestation; rm -rf $out; mkdir -p $out
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; voxc=$PWD/areas/voxc
vox=../.tools/vox/verification/library
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_real"
library="values fill by_key"
own="risk_spec spreading lines threshold classes tables stage risk laws meaning plain says reading format program told"
files=(); cmx=()
for m in $trusted; do cp $vox/$m.ml $vox/$m.mli $out/; files+=($m.mli $m.ml); cmx+=($m.cmx); done
for m in $library; do cp library/$m.ml $out/; done
for m in $own run edges; do cp deforestation/$m.ml $out/; done
for m in $library $own; do cmx+=($m.cmx); done
cd $out
$voxc -O3 -w -228 -c "${files[@]}"
for m in $library $own; do $voxc -O3 -c $m.ml; done
$voxc -O3 "${cmx[@]}" run.ml -o run
$voxc -O3 "${cmx[@]}" edges.ml -o edges
./edges
python3 ../../deforestation/runner.py
