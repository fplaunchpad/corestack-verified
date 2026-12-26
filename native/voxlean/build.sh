#!/bin/sh
# Usage: build.sh DIR. DIR has Runoff.lean, Contracts.lean, VoxContract.lean and main.ml.
# Checks the proofs, writes the contracts from them, and compiles all to one program.
set -e
cd "$1"; mkdir -p ol
lean -o ol/VoxContract.olean VoxContract.lean
lean -o ol/Runoff.olean Runoff.lean > lean.txt || { cat lean.txt; exit 1; }
LEAN_PATH=ol lean Contracts.lean > contract.ml || { cat contract.ml; exit 1; }
"$OCAMLOPT" -extension refinement_types -w -228 -O3 Runoff.lean contract.ml main.ml -o trial < /dev/null 2>&1 | grep -v deprecated
./trial
