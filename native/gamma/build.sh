#!/bin/bash
# Checks the bounds of the gamma distribution and their hand-over to the drought indices, and links the runner to
# build/gamma, or to the folder given. The definitions of native/indices are read as they are.
set -e; here=$(cd "$(dirname "$0")" && pwd); cd "$here/.."; out=${1:-build/gamma}; mkdir -p "$out"
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
proved=(library/{values,rounding} drought/drought_{spec,kernel} indices/indices_{spec,green,water} gamma/{gamma_spec,gamma,handover})
cp "${proved[@]/%/.ml}" gamma/run.ml areas/voxc "$out"/; cd "$out"
for m in "${proved[@]##*/}"; do ./voxc -O3 -c $m.ml; done
./voxc -O3 values.cmx gamma_spec.cmx gamma.cmx run.ml -o run
