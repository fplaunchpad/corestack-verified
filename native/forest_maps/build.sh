#!/bin/bash
# Proves the three programs with Vox, builds them and runs the examples and the tests. Everything goes to native/build/forest_maps_proof.
#   OUT  another folder to build in   ONLY=proof  no program   ONLY=program  no tests
#   build.sh lean  then also checks the bounds in Lean, with lean/check.py
set -e
here=$(cd "$(dirname "$0")" && pwd); native=$(dirname "$here"); vox=$native/../.tools/vox/verification/library
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
out=${OUT:-$native/build/forest_maps_proof}
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view"
library="values fill best mode"
years="years_spec rounds corrected digits merge_spec three_spec words map_spec"
others="zones/walk_spec ground/ground_spec hazards/product trees/made"
near="products near_laws near"
shared="near_spec $near near_all bytes_spec bytes_read bounds_spec"
code="axis_spec axis maps_spec maps_read whole_root maps threshold maps_program classes_spec classes classes_program slope_spec slope slope_program"
laws="bytes_laws lists maps_numbers maps_refusals maps_laws distance_laws threshold_laws maps_output maps_page classes_laws classes_refusals classes_page slope_laws slope_refusals slope_page"
# Steps that the proofs would take on trust: in all files that are compiled only those that trusted.py allows.
looked=$(python3 -I "$native/trusted.py" || true)
# Only a search that has seen every file ends with this line.
case "$(printf '%s\n' "$looked" | tail -n 1)" in *" not allowed") ;; *) echo "trusted.py did not finish"; exit 1;; esac
compiled="native/forest_maps/"
for m in $library; do compiled="$compiled|native/library/$m[.]ml:"; done; for m in $years; do compiled="$compiled|native/land_cover_years/$m[.]ml:"; done
for m in $others; do compiled="$compiled|native/$m[.]ml:"; done; for m in $near; do compiled="$compiled|native/suitability/$m[.]ml:"; done
found=$(printf '%s\n' "$looked" | grep -E "^($compiled)" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which has trusted steps of its own. This is the checksum of the ten files that the proofs were
# made with; any other text ends the build.
arrays=$(for m in $trusted; do cat "$vox/$m.mli" "$vox/$m.ml"; done | shasum -a 256)
[ "${arrays%% *}" = 48644ef30dbbd35987773428ea687b7605cba490c783b18228ad5e1c47a2417a ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
mkdir -p "$out"
for m in $trusted; do cp "$vox/$m.ml" "$vox/$m.mli" "$out"/; done
for m in $library; do cp "$native/library/$m.ml" "$out"/; done
for m in $years; do cp "$native/land_cover_years/$m.ml" "$out"/; done
for m in $others; do cp "$native/$m.ml" "$out"/; done
# The distance map is the one of the suitability maps, for grids of any shape up to 16,777,216 pixels: the limits of the three files are changed,
# in 4, 5 and 3 lines.
for m in $near; do
  sed -E -e 's/^open Spec$/open Near_spec/' -e 's/4_000_000_000_000/1_125_899_906_842_624/g' -e 's/1_000_000_000_000/281_474_976_710_656/g' \
    -e '/^type (natural|place|step)|-1 <= y && y < 1_000_000}/s/1_000_000/16_777_216/g' "$native/suitability/$m.ml" > "$out/$m.ml"
  lines=$(diff "$native/suitability/$m.ml" "$out/$m.ml" | grep -c '^>' || true)
  case $m:$lines in products:4|near_laws:5|near:3) ;; *) echo "$m.ml of the suitability maps is not what it was: $lines lines change"; exit 1;; esac
done
for m in $shared $code $laws run; do [ -e "$here/$m.ml" ] && cp "$here/$m.ml" "$out"/; done
cd "$out"; voxc=$native/areas/voxc
for m in $trusted; do $voxc -O3 -w -228 -c $m.mli $m.ml; done
# Warning 228 names a trusted step: in these files it is an error. The one in map_spec.ml switches it off, and trusted.py allows that line.
strict="-O3 -w +228 -warn-error +228"
objects=""
for m in $library $years $others $shared $code; do m=${m##*/}; objects="$objects $m.cmx"; done
for m in $library $years $others; do $voxc $strict -c ${m##*/}.ml; done
for m in $shared $code $laws; do echo "$m"; $voxc $strict -c $m.ml; done
[ "$ONLY" = proof ] && exit
$voxc $strict $(for m in $trusted; do echo $m.cmx; done) $objects run.ml -o forest_maps
[ "$ONLY" = program ] && exit
for t in examples compare effects runner_test; do python3 -I "$here/$t.py" "$out/forest_maps"; done
if [ "$1" = lean ]; then python3 -I "$here/lean/check.py"; fi
