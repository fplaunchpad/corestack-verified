#!/bin/bash
# Checks everything, links the runner to build/hazards/run, and tests the runner. The first files are the array library of Vox:
# warning 228 names each of its primitives that is trusted. In all other files a trusted primitive is an error, but for the line in text_spec.ml that switches this off.
set -e; cd "$(dirname "$0")/.."; out=build/hazards; mkdir -p $out
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$(python3 trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/hazards/'; grep '^library/' hazards/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of the ten files that this folder was built with; any other text ends the build.
arrays=$(for m in $(grep '^\.\./\.tools/' hazards/order.txt); do cat $m.mli $m.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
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
$voxc -O3 -w +228 -warn-error +228 -c "${shared[@]}"
$voxc -O3 -w +228 -warn-error +228 -c "${files[@]}"
$voxc -O3 "${cmx[@]}" run.ml -o run
python3 ../../hazards/runner_test.py
