#!/bin/bash
# Checks everything, links the runner to build/dry_weeks/dry_weeks, and tests it. The first files of order.txt are the array library of Vox:
# warning 228 names each of its primitives that is trusted. In this folder a trusted primitive is an error.
#   ONLY=proof   no program and no tests
set -e; cd "$(dirname "$0")/.."; out=build/dry_weeks; mkdir -p $out
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$(python3 -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/dry_weeks/'; grep '^zones/' dry_weeks/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^\.\./\.tools/' dry_weeks/order.txt); do cat $m.mli $m.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
voxc=$PWD/areas/voxc; cmx=(); own=(); shared=()
# Slow calls of ghost functions (222) are no mistake.
for m in $(cat dry_weeks/order.txt); do
  b=$(basename $m); cmx+=($b.cmx)
  case $m in
    ../.tools/*) cp $m.ml $m.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp dry_weeks/$m.ml $out/; own+=($b.ml); (cd $out; $voxc -O3 -w +228-222 -warn-error +228 -c $b.ml) ;;
  esac
done
cp dry_weeks/run.ml $out/; cd $out
# Every function is total, also one that nothing uses.
python3 -I ../../dry_weeks/marks.py "${own[@]}" -- "${shared[@]}"
[ "$ONLY" != proof ] || exit 0
$voxc -O3 -w +228-222 -warn-error +228 "${cmx[@]}" run.ml -o dry_weeks
for t in examples effects runner_test; do python3 ../../dry_weeks/$t.py $PWD/dry_weeks; done
