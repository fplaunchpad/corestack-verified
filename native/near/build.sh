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
# These are not proved, and most of them end without an error when they are empty. Each has the checksum of the text that was read: what starts the compiler, what looks at
# the proofs, run.ml, which no proof speaks of, the tests, and what looks at the proofs of Lean. So a changed one has to be read, and its new checksum stands here.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file has changed: $sum"; exit 1; }; done <<END
3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f areas/voxc
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
63381d2231e9ce164bbe4b1d5253c366e2fecd8f6e60c018905ccdbced79a369 said.py
9cb9c52d3459b3d25c34934e3bf12cf99e79e137c70908c2440e91b493e3580f near/run.ml
a7d06fec7102edaec81ebdff8863bccde28e5f686a23a785eca1d1911a54a5f6 near/edges.ml
2837ad5f631fcab0f77b1cbff6f4971c8f87c10d1ebb4ebc8c53a5ebd195a008 near/runner_test.py
bfb22691dcf7286c4eb59d86897a6aae0b0186734309ed88ad81d260fa27b898 near/effects.py
760be00a07d880ce97af7aa6e5207455482a45fb107bcbcc15ce03b7a6643a23 near/made.py
1435180db5b9c3f1389ccbe2da0824f205a9d0b893bb69536d9040b10a68805c near/second.py
c1f2fd7e8cac9cb9d3d00b9e9c40db55e1c8073f5c4a4d56e5a6758c46f05558 near/lean/check.py
be57340803a9638287572715381f6d4398b5c4096b4080c5a859390083b57411 lean/look.py
a4f1fd9a12ea1cb9c8664832158c128e326da6613407a404b391c5b953c877fc lean/Look.lean
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$(python3 trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/near/'; grep '^zones/' near/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^\.\./\.tools/' near/order.txt); do cat $m.mli $m.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The files and their order. A file more, with the name of a module of OCaml or of Vox, one less, or another order could change what the others say.
files="../.tools/vox/verification/library/vox_sequence ../.tools/vox/verification/library/vox_int_sequence ../.tools/vox/verification/library/vox_iarray ../.tools/vox/verification/library/vox_string_view ../.tools/vox/verification/library/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec zones/algebra number_spec shape_spec rule_spec question_spec text_spec scan quick program text_laws plain_shapes plain_places place_laws shape_laws plain_bodies body_laws touching_laws plain_rules rule_laws best_laws map_laws plain_answers told whole_laws"
[ "$(tr '\n' ' ' < near/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
for f in near/*.ml; do m=$(basename $f .ml); case $m in run|edges) ;; *) grep -qxF -e "$m" near/order.txt || { echo "order.txt does not name $m"; exit 1; } ;; esac; done
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
native=$PWD; voxc=$native/areas/voxc; cmx=()
# Slow calls of ghost functions (222) are no mistake. A result that is ghost without saying so (223) is one: it could depend on the reader's places.
for m in $files; do
  b=$(basename $m); cmx+=($b.cmx)
  case $m in
    ../.tools/*) cp $m.ml $m.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp near/$m.ml $out/; (cd $out; $voxc -O3 -w +223+228-222 -warn-error +223+228 -c $b.ml) ;;
  esac
done
cd $out
# No code of this folder has run so far: a program could write what is looked at here. What said.py does not see is looked for in the syntax tree of the compiler.
# No file gives a sign a meaning of its own, also not one that is a word, such as `mod`: in the laws of this file the compiler prints it like the sign of the library.
# No file gives a module the name of a file or of a module of the library: the compiler prints both alike. A file of this folder has no module at all, but
# for two short names of modules of the library; it includes nothing and has no functor.
library=$("$VOX" -where)
look() { local m=$1 tree found name
  tree=$("$voxc" -stop-after parsing -dparsetree -c $m.ml 2>&1 | sed 's/^ *//'); grep -q '^structure_item ' <<< "$tree" || { echo "$m.ml has no syntax tree that can be read"; exit 1; }
  found=$(grep -E '^Ppat_(var|alias) "([^a-z_]|(mod|land|lor|lxor|lsl|lsr|asr)")' <<< "$tree" || true); [ -z "$found" ] || { echo "$m.ml gives a meaning to a sign: $found"; exit 1; }
  # The name of a module stands behind one of three words, or on a line of its own after Pstr_module or before a module_expr. Other names there are constructors.
  for name in $(awk '/^(Pexp_letmodule|Pmod_functor|Ppat_unpack) "/ || (/^"/ && last == "Pstr_module") { split($0, x, "\""); print x[2] }
      /^(module_expr|attribute) / && last ~ /^"/ { split(last, x, "\""); print x[2] } { last = $0 }' <<< "$tree" | sort -u); do
    case " $names " in *" $name "*) echo "$m.ml has a module with the name of a file: $name"; exit 1 ;; esac
    [ -z "$(find "$library" -maxdepth 1 \( -iname "$name.cmi" -o -iname "stdlib__$name.cmi" \))" ] || { echo "$m.ml has a module with the name of one of the library: $name"; exit 1; }; done
  [ "$2" != own ] || { found=$(awk '/^Pstr_module/ { getline a; getline; getline b; split(a, x, "\""); split(b, y, "\""); print x[2] " = " y[2] }
      /^(Pmod_|Pmty_|Pstr_recmodule|Pstr_include|Pstr_modtype|Pexp_letmodule|Pexp_pack|Ppat_unpack)/ && !/^Pmod_ident/' <<< "$tree" | grep -v -x -e 'View = Vox_string_view' -e 'Big = Bigint' || true)
    [ -z "$found" ] || { echo "$m.ml has a module of its own: $found"; exit 1; }; }; }
names=$(for m in $files run edges; do b=${m##*/}; echo "$(tr a-z A-Z <<< ${b:0:1})${b:1}"; done | tr '\n' ' ')
for m in $files; do case $m in ../*) ;; zones/*) look ${m##*/} ;; *) look $m own ;; esac; done
# What is proved: the laws of touching_laws.ml, the last theorem in whole_laws.ml, and the types of `first` and `next` in program.ml, which run.ml calls. said.txt is what
# the compiler reads in them, each whole and with its `total`, and in every type and word that they reach. It was read, and has to stay as it is.
python3 -I -B "$native/said.py" "$native/near/said.txt" $(for m in $files; do case $m in (../*) ;; (*) echo ${m##*/}.ml ;; esac; done) -- touching_laws.ml whole_laws.ml program.ml -- -- -- Bigint Iarray Iarray.Refined Int.Refined Vox_iarray Vox_string_view -- touching_laws.ml whole_laws.ml program.ml
# Now the program and the tests.
cp $native/near/run.ml $native/near/edges.ml .
$voxc -O3 "${cmx[@]}" run.ml -o near
$voxc -O3 "${cmx[@]}" edges.ml -o edges
./edges
python3 ../../near/runner_test.py
if [ "$1" = lean ]; then python3 -I "$native/near/lean/check.py"; else
  echo "NOT CHECKED: what the numbers of number_spec.ml are in the plane and on the ellipsoid, and that the scales are above 0, which the laws of"
  echo "touching_laws.ml ask for. This is proved in Lean, by build.sh lean only."; fi
