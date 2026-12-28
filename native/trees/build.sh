#!/bin/bash
# Proves the program with Vox, builds it and runs the examples and the tests of the runner. Everything goes to native/build/trees_proof.
#   OUT  another folder to build in   ONLY=proof  no program
set -e
here=$(cd "$(dirname "$0")" && pwd); native=$(dirname "$here"); vox=$native/../.tools/vox/verification/library
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
out=${OUT:-$native/build/trees_proof}
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view"
library="values fill best mode"
years="years_spec rounds corrected digits merge_spec three_spec words map_spec"
zones="walk_spec forest trees"
code="window_spec rule_spec file_spec answer_spec window around_spec file made tally patch around alone program"
laws="read_laws pixel_laws grid_laws patch_laws window_laws ring_laws circle_laws refusal_laws output_laws whole_laws"
# Steps that the proofs would take on trust: in all files that are compiled only those that trusted.py allows.
looked=$(python3 -I "$native/trusted.py" || true)
# Only a search that has seen every file ends with this line.
case "$(printf '%s\n' "$looked" | tail -n 1)" in *" not allowed") ;; *) echo "trusted.py did not finish"; exit 1;; esac
compiled="native/trees/"
for m in $library; do compiled="$compiled|native/library/$m[.]ml:"; done; for m in $years; do compiled="$compiled|native/land_cover_years/$m[.]ml:"; done; for m in $zones; do compiled="$compiled|native/zones/$m[.]ml:"; done
found=$(printf '%s\n' "$looked" | grep -E "^($compiled)" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which has trusted steps of its own. This is the checksum of the ten files that the proofs were
# made with; any other text ends the build.
arrays=$(for m in $trusted; do cat "$vox/$m.mli" "$vox/$m.ml"; done | shasum -a 256)
[ "${arrays%% *}" = 48644ef30dbbd35987773428ea687b7605cba490c783b18228ad5e1c47a2417a ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
mkdir -p "$out"
find "$out" -type f \( -name '*.cm*' -o -name '*.o' \) -delete   # a file that is gone must not serve on in its compiled form
for m in $trusted; do cp "$vox/$m.ml" "$vox/$m.mli" "$out"/; done
for m in $library; do cp "$native/library/$m.ml" "$out"/; done
for m in $years; do cp "$native/land_cover_years/$m.ml" "$out"/; done
for m in walk_spec trees; do cp "$native/zones/$m.ml" "$out"/; done
# The patches are found by the proof for the water bodies, for maps of any width: one number of it is changed.
[ "$(grep -c 'w <= 50_000}' "$native/zones/forest.ml")" = 1 ] || { echo "forest.ml: the width is not where it was"; exit 1; }
sed 's/w <= 50_000}/w <= 1_000_000_000}/' "$native/zones/forest.ml" > "$out/forest.ml"
for m in $code $laws run; do cp "$here/$m.ml" "$out"/; done
cd "$out"; voxc=$native/areas/voxc
for m in $trusted; do $voxc -O3 -w -228 -c $m.mli $m.ml; done
# Warning 228 names a trusted step: in these files it is an error. The one in map_spec.ml switches it off, and trusted.py allows that line.
strict="-O3 -w +228 -warn-error +228"
$voxc $strict -c $(for m in $library $years $zones; do echo $m.ml; done)
for m in $code $laws; do echo "$m"; $voxc $strict -c $m.ml; done
[ "$ONLY" = proof ] && exit
objects=$(for m in $trusted $library $years $zones $code; do echo $m.cmx; done)
$voxc $strict $objects run.ml -o trees
python3 -I "$here/examples.py" "$out/trees"
python3 -I "$here/compare.py" "$out/trees" 1500
python3 -I "$here/runner_test.py" "$out/trees"
