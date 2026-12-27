#!/bin/bash
# Checks the onset, and links the runner to build/onset, or to the folder given.
set -e; here=$(cd "$(dirname "$0")" && pwd); cd "$here/.."; out=${1:-build/onset}; mkdir -p "$out"
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
proved=(library/{values,rounding} indices/indices_spec onset/listed onset/onset_{spec,laws,meaning,kernel})
cp "${proved[@]/%/.ml}" onset/run.ml areas/voxc "$out"/; cd "$out"; names=("${proved[@]##*/}")
for m in "${names[@]}"; do ./voxc -O3 -c $m.ml; done
./voxc -O3 "${names[@]/%/.cmx}" run.ml -o run
