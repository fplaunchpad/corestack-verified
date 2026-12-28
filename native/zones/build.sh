#!/bin/bash
# Proves the program with Vox, builds it and runs the examples. "build.sh lean" also proves the numbers of real_spec.ml in Lean, for
# which 3 GB are unpacked and removed again. Everything goes to native/build/zones_proof.
#   SOURCE  another folder with the files (for breaks.py)   OUT  another folder to build in   ONLY=proof  no program
set -e
here=$(cd "$(dirname "$0")" && pwd); native=$(dirname "$here"); vox=$native/../.tools/vox/verification/library
source=${SOURCE:-$here}; out=${OUT:-$native/build/zones_proof/build}
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view"
code="real_spec walk_spec maps_spec forest trees bodies_spec bodies zone_spec zone outline_spec outline window_spec decimal format_ program_spec program"
laws="body_laws map_laws figure_laws zone_laws algebra outline_laws refusal_laws window_laws decimal_laws laws"
mkdir -p "$out"; cp "$native"/library/{values,fill}.ml "$out"/
for m in $trusted; do cp "$vox/$m.ml" "$vox/$m.mli" "$out"/; done
for m in $code $laws run edges; do cp "$source/$m.ml" "$out"/; done
cd "$out"; voxc=$native/areas/voxc
for m in $trusted; do $voxc -O3 -w -228 -c $m.mli $m.ml; done
$voxc -O3 -c values.ml fill.ml
# 228: the one external of maps_spec.ml. 222: slow steps in algebra.ml.
for m in $code $laws; do echo "$m"; $voxc -O3 -w -222-228 -c $m.ml; done
[ "$ONLY" = proof ] && exit
objects=$(for m in $trusted values fill $code; do echo $m.cmx; done)
$voxc -O3 $objects run.ml -o zones
$voxc -O3 $objects edges.ml -o edges
./edges
if [ "$1" = lean ]; then python3 -I "$here/lean/check.py"; fi
