#!/bin/bash
# Proves the program with Vox, builds it and runs the examples and tests. Everything goes to native/build/onset_rain.
#   build.sh         what the area of a zone is stays unchecked, and the last line says so
#   build.sh lean    also checks that, in Lean: 2 minutes more, for which 3 GB are unpacked and removed again
#   OUT  another folder to build in   ONLY=proof  no program   OTHER_TOOLS=1  another compiler or solver is meant
set -e
case "$*" in ""|lean) ;; *) echo "build.sh [lean]"; exit 1;; esac
here=$(cd "$(dirname "$0")" && pwd); native=$(cd "$here/../.." && pwd); vox=$native/../.tools/vox/verification/library
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# The compiler gives no answers of an earlier run and takes no flags or libraries from outside, Python leaves no test out, and it and its solver are those that the proofs were made with.
unset VOX_VERIFY_CACHE OCAMLPARAM OCAMLRUNPARAM OCAMLLIB CAMLLIB PYTHONOPTIMIZE PYTHONPATH PYTHONHOME
known() {
  local at sum; at=$(command -v "$2") || { echo "$1 is missing: $2"; exit 1; }; sum=$(shasum -a 256 "$at"); echo "$1: $at ${sum%% *}"
  [ "${sum%% *}" = "$3" ] || [ -n "$OTHER_TOOLS" ] || { echo "this is not the known $1: OTHER_TOOLS=1 allows it"; exit 1; }
}
known compiler "$VOX" 9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0
known solver z3 537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7
# Two files of other folders that no proof looks into: the script that calls the compiler, and the one with the step that makes arrays.
same() { local sum; sum=$(shasum -a 256 "$native/$1"); [ "${sum%% *}" = "$2" ] || { echo "native/$1 is another one"; exit 1; }; }
same areas/voxc 3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f
same library/fill.ml c73b2b132f5fcd2016d574cb25d6226420f9040c6186db63bfee6fb35b42d638
out=${OUT:-$native/build/onset_rain}
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view"
library="values rounding fill best mode"
years="years_spec rounds corrected digits merge_spec three_spec words map_spec"
hazards="product"
ground="ground_spec"
overlaps="area_spec"
outline="outline_spec outline_laws outline_index outline_answer outline_window outline_kernel"
code="numbers sums common_spec onset_spec common arrays place onset_code deviation_spec deviation_code region_spec region_read region_own signs region_near region_code older_spec older_code zone_area zone_spec zone_code text_spec writing program"
laws="shared_told numbers_told common_told text_told deviation_told onset_told older_told region_told deviation_faults_told older_faults_told onset_faults_told region_faults_told fraction_told zone_told zone_faults_told program_told unique_told"
# Every file of this folder is compiled.
for f in "$here"/*.ml; do m=$(basename "$f" .ml); case " $code $laws run " in *" $m "*) ;; *) echo "$m is not compiled"; exit 1;; esac; done
mkdir -p "$out"
# The last theorems are those of last_theorems.txt, word for word. last.ml names each of them, and is compiled behind their files.
python3 -I "$here/last.py" "$out/last.ml" $laws || exit 1
# The one step of the program that is not total, word for word.
[ "$(grep -A 3 '^let space ' "$here/program.ml")" = 'let space (p : {p : plan | can_be_had p}) : {r : Onset_code.rooms | room_for p r} =
  let w = sizes p in let no_numbers : int iarray = [: :] in let no_rows : int iarray iarray = [: :] in
  rooms_of (ghost_ p) w (Fill.blank w.Onset_code.columns 0) (Fill.blank w.Onset_code.rows_ no_numbers) (Fill.blank w.Onset_code.pictures no_rows)' ] || { echo "program.ml: space is another one"; exit 1; }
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
find "$out" -type f \( -name '*.cm*' -o -name '*.o' -o -name onset \) -delete   # a file that is gone must not serve on in its compiled form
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
for m in $code $laws last; do echo "$m"; $voxc $strict -c $m.ml; done
area="NOT CHECKED: what the area of a zone is. Only Lean proves that: build.sh lean"
[ "$ONLY" = proof ] && { echo "$area"; exit; }
objects=$(for m in $trusted $library $years $hazards $outline $ground $overlaps $code; do echo $m.cmx; done)
$voxc $strict $objects run.ml -o onset
for test in examples runner_test effects; do python3 "$here/$test.py" "$out/onset"; done
if [ "$1" = lean ]; then python3 "$here/lean/check.py"; else echo "$area"; fi
