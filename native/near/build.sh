#!/bin/bash
# Checks everything, links the runner to build/near/near, and tests it. "build.sh lean" also proves the numbers of number_spec.ml in
# Lean, for which 3 GB are unpacked and removed again. The first files of order.txt are the array library of Vox: warning 228 names
# each of its primitives that is trusted. In this folder a trusted primitive is an error.
set -e; cd "$(dirname "$0")/.."; out=build/near; mkdir -p $out
# The compiler gives no answers from an earlier run, takes no flags from outside, and it and its solver are the known ones; OTHER_TOOLS=1 allows others.
unset VOX_VERIFY_CACHE OCAMLPARAM
export VOX=${VOX:-$PWD/../.tools/vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
known() { local at sum; at=$(command -v "$2") || { echo "$1 is missing: $2"; exit 1; }; sum=$(shasum -a 256 "$at"); echo "$1: $at ${sum%% *}"
  [ "${sum%% *}" = $3 ] || [ -n "$OTHER_TOOLS" ] || { echo "this is not the known $1; OTHER_TOOLS=1 allows it"; exit 1; }; }
known compiler "$VOX" 9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0
known z3 z3 537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7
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
# The last theorem is said of the program that is linked: its file is the last, and each file of this folder but the runner and the examples is built.
total whole_laws 'let (output_told @ total) (b : characters) (i : Big.t) (n : numbers) (x : line_others @ ghost) : {r : found_line | program_says b (output b) (lines_from b 0) i n r x} @ real ='
[ "$(tail -n 1 near/order.txt)" = whole_laws ] || { echo "order.txt does not end with whole_laws"; exit 1; }
for f in near/*.ml; do m=$(basename $f .ml); case $m in run|edges) ;; *) grep -qxF $m near/order.txt || { echo "order.txt does not name $m"; exit 1; } ;; esac; done
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
voxc=$PWD/areas/voxc; cmx=()
# Slow calls of ghost functions (222) are no mistake. A result that is ghost without saying so (223) is one: it could depend on the reader's places.
for m in $(cat near/order.txt); do
  b=$(basename $m); cmx+=($b.cmx)
  case $m in
    ../.tools/*) cp $m.ml $m.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp near/$m.ml $out/; (cd $out; $voxc -O3 -w +223+228-222 -warn-error +223+228 -c $b.ml) ;;
  esac
done
cp near/run.ml near/edges.ml $out/; cd $out
$voxc -O3 "${cmx[@]}" run.ml -o near
$voxc -O3 "${cmx[@]}" edges.ml -o edges
./edges
python3 ../../near/runner_test.py
[ "$1" != lean ] || python3 -I ../../near/lean/check.py
