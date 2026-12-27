#!/bin/bash
# Compares the definitions of terrain_spec.ml and terrain_labels.ml with those of spec/Envspec/Terrain.lean
# on many pixels and watersheds. Works on a copy of the Vox files, which it checks and compiles
# again when one has changed, in native/build/terrain-lean/vox. A test, not a proof.
# usage: compare.sh [WATERSHEDS]
set -e; here=$(cd "$(dirname "$0")" && pwd); native=$(cd "$here/../.." && pwd); out=$native/build/terrain-lean/vox; mkdir -p "$out"
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
files=(areas/{zone,laws,kernel,table,input} library/{values,rounding,codes,best,mode,shares} runoff/arith terrain/terrain_{spec,laws,zone,labels})
stamp=$(cd "$native" && cat "${files[@]/%/.ml}" areas/table.mli "$here/figures.ml" | shasum)
if [ "$(cat "$out/stamp" 2>/dev/null)" != "$stamp" ]; then
  (cd "$native" && cp areas/table.mli areas/voxc "${files[@]/%/.ml}" "$here/figures.ml" "$out/"); cd "$out"; names=("${files[@]##*/}")
  for m in "${names[@]}"; do [ $m = table ] && ./voxc -O3 -c table.mli; ./voxc -O3 -c $m.ml; done
  ./voxc -O3 "${names[@]/%/.cmx}" figures.ml -o figures; echo "$stamp" > stamp
fi
(cd "$native/../spec" && ~/.elan/bin/lake build Envspec.Terrain > /dev/null)
exec python3 "$here/compare.py" "$out/figures" "$native/../spec" "$@"
