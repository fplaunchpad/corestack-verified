#!/bin/bash
# Proves the program with Vox, builds it and runs the examples and the tests of the runner. Everything goes to native/build/judged_proof.
#   OUT  another folder to build in   ONLY=proof  no program
#   VOX  another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
set -e
here=$(cd "$(dirname "$0")" && pwd); native=$(dirname "$here"); vox=$native/../.tools/vox/verification/library
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
out=${OUT:-$native/build/judged_proof}
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls it
# with the two extensions, and the solver, which the compiler looks for by its name.
unset OCAMLPARAM
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX")
other=
while IFS= read -r line; do known=${line%% *}; file=${line#* }
  sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); echo "$file $sum"; [ "$sum" = "$known" ] || other="$other $file $sum"
done <<END
9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0 $VOX
3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f $native/areas/voxc
537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7 $(command -v z3 || echo z3)
END
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler or solver:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler or solver than the known one:$other"; exit 0; }
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view"
library="values fill best mode"
years="years_spec rounds corrected digits merge_spec three_spec words map_spec"
zones="walk_spec"
trees="made"
code="place input_spec rule_spec output_spec input cells sums keep program"
laws="texts read_laws refusal_laws point_laws figure_laws cell_laws district_laws line_laws page_laws whole_laws"
# Steps that the proofs would take on trust: in all files that are compiled only those that trusted.py allows.
looked=$(python3 -I "$native/trusted.py" || true)
# Only a search that has seen every file ends with this line.
case "$(printf '%s\n' "$looked" | tail -n 1)" in *" not allowed") ;; *) echo "trusted.py did not finish"; exit 1;; esac
compiled="native/judged/"
for m in $library; do compiled="$compiled|native/library/$m[.]ml:"; done; for m in $years; do compiled="$compiled|native/land_cover_years/$m[.]ml:"; done
for m in $zones; do compiled="$compiled|native/zones/$m[.]ml:"; done; for m in $trees; do compiled="$compiled|native/trees/$m[.]ml:"; done
found=$(printf '%s\n' "$looked" | grep -E "^($compiled)" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which has trusted steps of its own. This is the checksum of the ten files that the proofs were
# made with; any other text ends the build.
arrays=$(for m in $trusted; do cat "$vox/$m.mli" "$vox/$m.ml"; done | shasum -a 256)
[ "${arrays%% *}" = 48644ef30dbbd35987773428ea687b7605cba490c783b18228ad5e1c47a2417a ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
mkdir -p "$out"; out=$(cd "$out" && pwd)
# A compiled file from another build could stand for one that is gone.
rm -f -- "$out"/*.cm* "$out"/*.o "$out/judged"
for m in $trusted; do cp "$vox/$m.ml" "$vox/$m.mli" "$out"/; done
for m in $library; do cp "$native/library/$m.ml" "$out"/; done
for m in $years; do cp "$native/land_cover_years/$m.ml" "$out"/; done
for m in $zones; do cp "$native/zones/$m.ml" "$out"/; done
for m in $trees; do cp "$native/trees/$m.ml" "$out"/; done
for m in $code $laws run; do cp "$here/$m.ml" "$out"/; done
cd "$out"; voxc=$native/areas/voxc
for m in $trusted; do $voxc -O3 -w -228 -c $m.mli $m.ml; done
# Warning 228 names a trusted step: in these files it is an error. The one in map_spec.ml switches it off, and trusted.py allows that line.
strict="-O3 -w +228 -warn-error +228"
$voxc $strict -c $(for m in $library $years $zones $trees; do echo $m.ml; done)
for m in $code $laws; do echo "$m"; $voxc $strict -c $m.ml; done
# Every function is total, also one that nothing uses, but for [Fill.blank], which has to be as expected.
python3 -I "$here/marks.py" $(for m in $code $laws; do echo $m.ml; done) -- $(for m in $library $years $zones $trees; do echo $m.ml; done)
[ "$ONLY" = proof ] && finish
$voxc $strict $(for m in $trusted $library $years $zones $trees $code; do echo $m.cmx; done) run.ml -o judged
python3 -I "$here/examples.py" "$out/judged"
python3 -I "$here/effects.py" "$out/judged"
python3 -I "$here/runner_test.py" "$out/judged"
finish
