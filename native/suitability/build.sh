#!/bin/bash
# Checks the proofs, links the runner and the examples to build/suitability, and runs the
# examples. Needs the Vox compiler in .tools/vox and z3.
set -e; root=$(cd "$(dirname "$0")/../.." && pwd); cd "$root"
out=native/build/suitability; objects=$out/objects; rm -rf $objects; mkdir -p $objects
export VOX=${VOX:-$root/.tools/vox/_install/bin/ocamlopt}; voxc=$root/native/areas/voxc
trusted=(); own=(); cmx=()
for m in $(cat native/suitability/order.txt); do
  cp $m.ml $objects/; cmx+=($(basename $m).cmx)
  case $m in
    .tools/*) cp $m.mli $objects/; trusted+=($(basename $m).mli $(basename $m).ml) ;;
    *) own+=($(basename $m).ml) ;;
  esac
done
cp native/suitability/{words,run,edges}.ml $objects/; cd $objects
# Warning 228 names each primitive of the Vox library that is trusted.
$voxc -O3 -w -228 -c "${trusted[@]}"
$voxc -O3 -c "${own[@]}"
$voxc -O3 -c words.ml; cmx+=(words.cmx)
$voxc -O3 -I +unix unix.cmxa "${cmx[@]}" run.ml -o ../run
$voxc -O3 "${cmx[@]}" edges.ml -o ../edges
../edges
