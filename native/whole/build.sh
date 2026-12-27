#!/bin/bash
# Checks the stages, their joins and the way from the pixels, and links the runner to
# build/whole/run. areas/ is packed into one module, Areas, because runoff/ has modules
# with the same names.
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=${1:-build/whole}
mkdir -p "$out/areas"; out=$(cd "$out" && pwd)
rm -f "$out"/*.{ml,cmi,cmx,o} "$out"/areas/*
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
cp areas/{zone,laws,kernel,table,input}.ml areas/table.mli "$out/areas/"
files=(); for m in $(cat join/order.txt) $(for m in $(cat whole/order.txt); do echo whole/$m; done); do cp $m.ml "$out/"; files+=($(basename $m).ml); done
cp whole/run.ml whole/edges.ml "$out/"
cd "$out/areas"
for f in zone.ml laws.ml kernel.ml table.mli table.ml input.ml; do "$vox" -O3 -for-pack Areas -c $f; done
"$vox" -O3 -pack -o ../areas.cmx zone.cmx laws.cmx kernel.cmx table.cmx input.cmx
cd ..; "$vox" -O3 -I +unix unix.cmxa areas.cmx "${files[@]}" run.ml -o run
"$vox" -O3 -I +unix unix.cmxa areas.cmx $(printf "%s\n" "${files[@]}" | sed "s/ml\$/cmx/") edges.ml -o edges
