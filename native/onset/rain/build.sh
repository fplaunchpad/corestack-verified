#!/bin/bash
# Proves the program with Vox, builds it and runs the examples and tests. Everything goes to native/build/onset_rain.
#   OUT  another folder to build in   ONLY=proof  no program
set -e
here=$(cd "$(dirname "$0")" && pwd); native=$(cd "$here/../.." && pwd); vox=$native/../.tools/vox/verification/library
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
out=${OUT:-$native/build/onset_rain}
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view"
library="values rounding fill best mode"
years="years_spec rounds corrected digits merge_spec three_spec words map_spec"
hazards="product"
ground="ground_spec"
overlaps="area_spec"
outline="outline_spec outline_laws outline_index outline_answer outline_window outline_kernel"
code="numbers sums common_spec onset_spec common arrays place onset_code deviation_spec deviation_code region_spec region_read region_own signs region_near region_code older_spec older_code zone_area zone_spec zone_code text_spec writing program"
laws="numbers_told common_told text_told deviation_told onset_told older_told region_told deviation_faults_told older_faults_told onset_faults_told region_faults_told fraction_told zone_told zone_faults_told program_told"
# Steps that the proofs would take on trust: in all files that are compiled only those that trusted.py allows.
looked=$(python3 -I "$native/trusted.py" || true)
# Only a search that has seen every file ends with this line.
case "$(printf '%s\n' "$looked" | tail -n 1)" in *" not allowed") ;; *) echo "trusted.py did not finish"; exit 1;; esac
compiled="native/onset/rain/"
add() { for m in $2; do compiled="$compiled|native/$1/$m[.]ml:"; done; }
add library "$library"; add land_cover_years "$years"; add hazards "$hazards"; add outline "$outline"; add ground "$ground"; add overlaps "$overlaps"
found=$(printf '%s\n' "$looked" | grep -E "^($compiled)" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which has trusted steps of its own. This is the checksum of the ten files that the proofs were
# made with; any other text ends the build.
arrays=$(for m in $trusted; do cat "$vox/$m.mli" "$vox/$m.ml"; done | shasum -a 256)
[ "${arrays%% *}" = 48644ef30dbbd35987773428ea687b7605cba490c783b18228ad5e1c47a2417a ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
mkdir -p "$out"
for m in $trusted; do cp "$vox/$m.ml" "$vox/$m.mli" "$out"/; done
for m in $library; do cp "$native/library/$m.ml" "$out"/; done
for m in $years; do cp "$native/land_cover_years/$m.ml" "$out"/; done
for m in $hazards; do cp "$native/hazards/$m.ml" "$out"/; done
for m in $outline; do cp "$native/outline/$m.ml" "$out"/; done
for m in $ground; do cp "$native/ground/$m.ml" "$out"/; done
for m in $overlaps; do cp "$native/overlaps/$m.ml" "$out"/; done
for m in $code $laws run; do cp "$here/$m.ml" "$out"/; done
cd "$out"; voxc=$native/areas/voxc
for m in $trusted; do $voxc -O3 -w -228 -c $m.mli $m.ml; done
# Warning 228 names a trusted step: in these files it is an error. The one in map_spec.ml switches it off, and trusted.py allows that line.
strict="-O3 -w +228 -warn-error +228"
$voxc $strict -c $(for m in $library $years $hazards $outline $ground $overlaps; do echo $m.ml; done)
for m in $code $laws; do echo "$m"; $voxc $strict -c $m.ml; done
[ "$ONLY" = proof ] && exit
objects=$(for m in $trusted $library $years $hazards $outline $ground $overlaps $code; do echo $m.cmx; done)
$voxc $strict $objects run.ml -o onset
for test in examples runner_test effects; do python3 "$here/$test.py" "$out/onset"; done
