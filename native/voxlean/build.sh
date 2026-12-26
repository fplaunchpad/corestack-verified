#!/bin/sh
# Usage: build.sh DIR. DIR has Runoff.lean, Contracts.lean, VoxContract.lean and main.ml.
# Checks the proofs, writes the contracts from them, and compiles all to one program.
set -e
cd "$1"
rm -rf contract.ml contract.mli statements.txt export.txt trial ol *.cm* *.o; mkdir ol
quiet() { "$@" > log.txt 2>&1 < /dev/null || { cat log.txt; exit 1; }; }
quiet lean -o ol/VoxContract.olean VoxContract.lean
quiet lean -o ol/Runoff.olean Runoff.lean
export LEAN_PATH=ol
quiet lean -o ol/Contracts.olean Contracts.lean
# Contracts.lean writes contract.ml and prints nothing.
[ ! -s log.txt ] || { echo "error: output from Contracts.lean"; cat log.txt; exit 1; }
# A second process checks the proofs again, from the axioms up.
leanexport Contracts -- $(cat statements.txt) > export.txt
quiet leanchecker --from-export export.txt
quiet "$OCAMLOPT" -extension refinement_types -warn-error +228 -O3 Runoff.lean contract.mli contract.ml main.ml -o trial
./trial
