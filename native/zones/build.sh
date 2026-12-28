#!/bin/bash
# Proves the program with Vox, builds it and runs the examples. "build.sh lean" also proves the numbers of real_spec.ml in Lean, for
# which 3 GB are unpacked and removed again. Everything goes to native/build/zones_proof.
#   SOURCE  another folder with the files, those of Lean in its folder lean (for breaks.py)   OUT  another folder to build in
#   ONLY=proof  no program
set -e
here=$(cd "$(dirname "$0")" && pwd); native=$(dirname "$here"); vox=$native/../.tools/vox/verification/library
source=${SOURCE:-$here}; out=${OUT:-$native/build/zones_proof/build}
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view"
code="real_spec walk_spec maps_spec forest trees bodies_spec bodies zone_spec zone outline_spec outline window_spec decimal words format_ print program_spec program"
laws="body_laws map_laws figure_laws zone_laws algebra outline_laws refusal_laws window_laws decimal_laws print_laws reading_laws laws"
# Steps that the proofs would take on trust: only those that trusted.py allows may be here or in the shared files.
# Its last line ends with "not allowed" only when it has looked at every file. It also fails for files of other folders, which do not matter here.
steps=$(python3 -I "$native/trusted.py" || true)
case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1;; esac
found=$(grep -E '^native/(zones|library|areas)/' <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
mkdir -p "$out"; cp "$native"/library/{values,fill}.ml "$out"/
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
for m in $trusted; do cp "$vox/$m.ml" "$vox/$m.mli" "$out"/; done
for m in $code $laws run edges; do cp "$source/$m.ml" "$out"/; done
python3 -I "$here/lean/translate.py" "$source/real_spec.ml" > "$out/Defs.lean"
cd "$out"; voxc=$native/areas/voxc
for m in $trusted; do $voxc -O3 -w -228 -c $m.mli $m.ml; done
$voxc -O3 -c values.ml fill.ml
# 228: the one external of maps_spec.ml. 222: slow steps in algebra.ml.
for m in $code $laws; do echo "$m"; $voxc -O3 -w -222-228 -c $m.ml; done
[ "$ONLY" = proof ] && exit
objects=$(for m in $trusted values fill $code; do echo $m.cmx; done)
$voxc -O3 $objects run.ml -o zones
$voxc -O3 $objects edges.ml -o edges
./edges
python3 -I "$source/runner_test.py" "$out/zones"
if [ "$1" = lean ]; then
  files=(real_spec.ml="$source/real_spec.ml" out="$out/lean")
  for f in Functions Real Results; do if [ -f "$source/lean/$f.lean" ]; then files+=("$f.lean=$source/lean/$f.lean"); fi; done
  python3 -I "$here/lean/check.py" "${files[@]}"
fi
