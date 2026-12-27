#!/bin/bash
# Checks the bounds of the gamma distribution and their hand-over to the drought indices, and links the runner to
# build/gamma, or to the folder given. native/indices is read as it is.
set -e; here=$(cd "$(dirname "$0")" && pwd); cd "$here/.."; out=${1:-build/gamma}; mkdir -p "$out"
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
python3 gamma/lean/same.py
proved=(library/{values,rounding} drought/drought_{spec,kernel} indices/indices_{spec,green,water} gamma/{gamma_spec,gamma,handover})
cp "${proved[@]/%/.ml}" gamma/run.ml areas/voxc "$out"/; cd "$out"
for m in "${proved[@]##*/}"; do ./voxc -O3 -c $m.ml; done
./voxc -O3 values.cmx gamma_spec.cmx gamma.cmx run.ml -o run
