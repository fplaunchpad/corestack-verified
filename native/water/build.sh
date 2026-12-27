#!/bin/bash
# Checks the proofs and links the runner and the worked examples to build/water.
# Needs the Vox compiler in .tools/vox and z3.
set -e; cd "$(dirname "$0")/.."; out=build/water; mkdir -p $out/obj
for f in library/{values,rounding,lists,groups}.ml water/{water_spec,water_valid,water_laws,water_accept,water_second,water_refused,water_figures,water_whole,water_text,water_kernel,run,edges}.ml; do cp $f $out/obj/; done
voxc=$PWD/areas/voxc; export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; cd $out/obj
proved=(values.ml rounding.ml lists.ml groups.ml water_spec.ml water_valid.ml water_laws.ml water_accept.ml water_second.ml water_refused.ml water_figures.ml water_whole.ml water_text.ml water_kernel.ml)
$voxc -O3 "${proved[@]}" run.ml -o ../water
$voxc -O3 "${proved[@]/%.ml/.cmx}" edges.ml -o ../edges
