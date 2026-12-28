#!/bin/bash
# Checks the definition, the code and the laws, links the runner to build/villages/villages, and
# runs the examples, on tables and through the runner. The first four files are the array library of Vox:
# warning 228 names each of its primitives that is trusted.
set -e; cd "$(dirname "$0")/.."; out=build/villages; mkdir -p $out
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
vox=../.tools/vox/verification/library
files=(values rounding shares best fill by_key); own=(keyed tables figures results columns bounds people carry works water whole format reading writing answer totals people_laws works_laws again people_meaning works_meaning water_meaning status_meaning witness format_meaning one_outcome shares_range)
cp $vox/{vox_sequence,vox_int_sequence,vox_iarray,borrow_iarray}.ml{,i} $out/
for m in "${files[@]}"; do cp library/$m.ml $out/; done
for m in "${own[@]}" run edges; do cp villages/$m.ml $out/; done
voxc=$PWD/areas/voxc; export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; cd $out
$voxc -O3 -w -228 -c vox_{sequence,int_sequence}.mli vox_{sequence,int_sequence}.ml vox_iarray.mli vox_iarray.ml borrow_iarray.mli borrow_iarray.ml
$voxc -O3 -c "${files[@]/%/.ml}" "${own[@]/%/.ml}"
cmx=(vox_sequence.cmx vox_int_sequence.cmx vox_iarray.cmx borrow_iarray.cmx "${files[@]/%/.cmx}" "${own[@]/%/.cmx}")
$voxc -O3 "${cmx[@]}" run.ml -o villages
$voxc -O3 "${cmx[@]}" edges.ml -o edges
./edges
python3 -B ../../villages/examples.py "$PWD/villages"
