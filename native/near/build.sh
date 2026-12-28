#!/bin/bash
# Checks everything, links the runner to build/near/near, and tests it. "build.sh lean" also proves the numbers of number_spec.ml in
# Lean, for which 3 GB are unpacked and removed again. The first files of order.txt are the array library of Vox: warning 228 names
# each of its primitives that is trusted. In this folder a trusted primitive is an error.
set -e; cd "$(dirname "$0")/.."; out=build/near; mkdir -p $out
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$(python3 trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/near/'; grep '^zones/' near/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^\.\./\.tools/' near/order.txt); do cat $m.mli $m.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# A function that is not total may raise or never end, and what is proved of it says nothing then. The two that the runner calls have to be
# total: these lines have to be there as they are. trusted.py looks for the same in the files of laws.
total() { grep -qxF -e "$2" near/$1.ml || { echo "$1.ml: this line is missing: $2"; exit 1; }; }
total program 'let (first @ total) (s : string) : {p : place | is_place (View.contents s) p.from && answers (lines_from (View.contents s) p.from) === output (View.contents s)} @ unique ='
total program 'let (next @ total) (s : string) (p : {p : place | is_place (View.contents s) p.from} @ unique) :'
voxc=$PWD/areas/voxc; cmx=()
# Slow calls of ghost functions (222) are no mistake.
for m in $(cat near/order.txt); do
  b=$(basename $m); cmx+=($b.cmx)
  case $m in
    ../.tools/*) cp $m.ml $m.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp near/$m.ml $out/; (cd $out; $voxc -O3 -w +228-222 -warn-error +228 -c $b.ml) ;;
  esac
done
cp near/run.ml near/edges.ml $out/; cd $out
$voxc -O3 "${cmx[@]}" run.ml -o near
$voxc -O3 "${cmx[@]}" edges.ml -o edges
./edges
python3 ../../near/runner_test.py
[ "$1" != lean ] || python3 -I ../../near/lean/check.py
