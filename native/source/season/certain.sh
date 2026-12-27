#!/bin/bash
# Checks certain.ml with its laws, and compares it with every filling of the gaps in made-up seasons: build/source_certain/test.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/../.." && pwd)}; out=${1:-$native/build/source_certain}; mkdir -p "$out"
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; VOXLIB=${VOXLIB:-$native/../.tools/vox/verification/library}; vox="$native/areas/voxc"
lib=(vox_sequence vox_int_sequence vox_iarray); for m in "${lib[@]}"; do cp "$VOXLIB/$m.ml" "$VOXLIB/$m.mli" "$out/"; done
cp "$native"/drought/drought_{spec,laws}.ml "$here"/certain.ml "$here"/certain_test.ml "$out/"; cd "$out"
for m in "${lib[@]}"; do "$vox" -w -228 -O3 -c $m.mli $m.ml; done; for m in drought_spec drought_laws certain; do "$vox" -O3 -c $m.ml; done
"$vox" -O3 vox_sequence.cmx vox_int_sequence.cmx vox_iarray.cmx drought_spec.cmx drought_laws.cmx certain.cmx certain_test.ml -o test; ./test
