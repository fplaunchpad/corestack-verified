#!/bin/bash
# Checks the ground area of a pixel and links the runner to build/ground/vox/run, or to the folder given.
# Numbers and grids are those of ../source/shared_whole.ml, so what that file needs is built first, by the
# script of ../source/whole. lean/check.py checks the other half.
set -e; here=$(cd "$(dirname "$0")" && pwd); native=${NATIVE:-$(cd "$here/.." && pwd)}
out=${1:-$native/build/ground/vox}; mkdir -p "$out"; out=$(cd "$out" && pwd)
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
bash "$native/source/whole/build.sh" "$out" base
cd "$out"; names=(parts shared_whole $(cat "$here/order.txt")); cp "$native/source/whole/parts.ml" "$native/source/shared_whole.ml" .
cp "$here"/*.ml .
for m in "${names[@]}" run edges; do "$native/areas/voxc" -w -228 -O3 -c $m.ml; done
for p in run edges; do "$native/areas/voxc" -O3 areas.cmx "${names[@]/%/.cmx}" $p.cmx -o $p; done
