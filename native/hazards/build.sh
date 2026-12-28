#!/bin/bash
# Checks everything, links the runner to build/hazards/run, and tests the runner. The first files are the array library of Vox:
# warning 228 names each of its primitives that is trusted. In the files of this folder a trusted primitive is an error.
set -e; cd "$(dirname "$0")/.."; out=build/hazards; mkdir -p $out
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Steps that the proofs would take on trust: none may be in this folder.
found=$(python3 trusted.py | grep '^native/hazards/' || true); [ -z "$found" ] || { echo "$found"; exit 1; }
voxc=$PWD/areas/voxc; trusted=(); shared=(); files=(); cmx=()
for m in $(cat hazards/order.txt); do
  b=$(basename $m)
  case $m in
    ../.tools/*) cp $m.ml $m.mli $out/; trusted+=($b.mli $b.ml) ;;
    library/*) cp $m.ml $out/; shared+=($b.ml) ;;
    *) cp hazards/$m.ml $out/; files+=($b.ml) ;;
  esac
  cmx+=($b.cmx)
done
cp hazards/run.ml $out/; cd $out
$voxc -O3 -w -228 -c "${trusted[@]}"
$voxc -O3 -c "${shared[@]}"
$voxc -O3 -w +228 -warn-error +228 -c "${files[@]}"
$voxc -O3 "${cmx[@]}" run.ml -o run
python3 ../../hazards/runner_test.py
