#!/bin/bash
# Checks everything and links the runner to build/land_cover_years/run. The first four files are the array
# library of Vox: warning 228 names each of its primitives that is trusted.
set -e; cd "$(dirname "$0")/.."; out=build/land_cover_years; mkdir -p $out
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt}
# Steps that the proofs would take on trust: only those that trusted.py allows may be here or in the shared files.
# The last line of trusted.py shows that it looked at every file.
all=$(python3 trusted.py || true); [[ $all == *' not allowed' ]] || { echo 'trusted.py did not finish'; exit 1; }
found=$(grep -E '^native/(land_cover_years|library|areas)/' <<< "$all" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
voxc=$PWD/areas/voxc; trusted=(); files=(); cmx=()
for m in $(cat land_cover_years/order.txt); do
  b=$(basename $m); cmp -s $m.ml $out/$b.ml || cp $m.ml $out/; cmx+=($b.cmx)
  case $m in ../.tools/*) cp $m.mli $out/; trusted+=($b.mli $b.ml) ;; *) files+=($b.ml) ;; esac
done
cp land_cover_years/run.ml $out/; cd $out
$voxc -O3 -w -228 -c "${trusted[@]}"
$voxc -O3 -c "${files[@]}"
$voxc -O3 "${cmx[@]}" run.ml -o run
