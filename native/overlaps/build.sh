#!/bin/bash
# Checks the proofs in Vox, links the runner and the examples to build/overlaps_proof, runs both, and compares 40 cases of
# each kind with reference/overlaps. Needs the Vox compiler in .tools/vox and z3. The proofs in Lean are checked by
# lean/check.py. ground_spec.ml is that of native/ground.
set -e; cd "$(dirname "$0")/.."
all=$(python3 trusted.py || true); [[ $all == *' not allowed' ]] || { echo 'trusted.py did not finish'; exit 1; }
found=$(grep -E '^native/(overlaps|ground|areas)/' <<< "$all" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
out=build/overlaps_proof/vox; rm -rf $out; mkdir -p $out
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}; voxc=$PWD/areas/voxc
order=$(cat overlaps/order.txt); cp ground/ground_spec.ml $out/
for m in $order run edges; do [ $m = ground_spec ] || cp overlaps/$m.ml $out/; done
cd $out; cmx=()
for m in $order; do $voxc -O3 -w -222 -smt-timeout 20000 -c $m.ml; cmx+=($m.cmx); done
$voxc -O3 "${cmx[@]}" run.ml -o ../run
$voxc -O3 "${cmx[@]}" edges.ml -o ../edges
../edges
bash ../../../overlaps/runner.sh ../run
python3 ../../../overlaps/against_reference.py 1 40
