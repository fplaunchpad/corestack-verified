#!/bin/bash
# Proves the three programs with Vox, builds them and runs the examples and the tests. Everything goes to native/build/forest_maps_proof.
#   OUT  another folder to build in   ONLY=proof  no program   ONLY=program  no tests
#   VOX  another compiler, which needs OTHER_VOX=1 when its checksum is not the known one, as z3 does. The last line then says so
#   build.sh lean  then also checks the bounds in Lean, with lean/check.py
set -e
here=$(cd "$(dirname "$0")" && pwd); native=$(dirname "$here"); vox=$native/../.tools/vox/verification/library
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
out=${OUT:-$native/build/forest_maps_proof}
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls it
# with the two extensions, and the solver, which the compiler looks for by its name. Nothing is taken from a store of earlier proofs.
unset OCAMLPARAM VOX_VERIFY_CACHE
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX")
other=
while read -r known file; do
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
others="zones/walk_spec ground/ground_spec hazards/product trees/made"
near="products near_laws near"
shared="near_spec $near near_all bytes_spec bytes_read bounds_spec"
code="axis_spec axis maps_spec maps_read whole_root maps threshold maps_program classes_spec classes classes_program slope_spec slope slope_program"
laws="bytes_laws lists maps_numbers maps_refusals maps_laws distance_laws threshold_laws maps_output maps_page classes_laws classes_refusals classes_page slope_laws slope_refusals slope_page"
# The last theorems, which nothing uses: of each file the ones that the README speaks of. They have to be there, total, and their files compiled.
theorems="maps_numbers:sides_told,pixel_laid,is_laid maps_refusals:nothing_wrong,something_wrong,first_told
  maps_laws:sides_told,source_told,metres_told,metres_sure,sure_told,unsure_told,taken_told,state_told,change_told,no_gain
  distance_laws:at_edge,not_known,no_edge,none_nearer,one_near
  threshold_laws:no_loss_told,no_edge_told,threshold_told,first_bin_told,smallest_told,least_told
  maps_output:all_asked,size_told,row_at,column_at,pixel_at maps_page:refusal_told,made_page_told,names_a_map
  classes_laws:given_top,own_top,no_top,some_top,zero_first,result_told,only_class,class_grows classes_refusals:nothing_wrong,something_wrong,first_told
  classes_page:all_asked,byte_told,refusal_told,made_page_told slope_laws:sides_told,height_is,result_is slope_refusals:nothing_wrong,something_wrong,first_told
  slope_page:all_asked,pixel_at,refusal_told,made_page_told lists:read_first,digits_are,written_are near_all:nearest_rows bytes_laws:first_is,four_told,one_told"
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
find "$out" -type f \( -name "*.cm*" -o -name "*.o" -o -name forest_maps \) -delete   # a file that is gone must not serve on in its compiled form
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
for f in $theorems; do m=${f%%:*}
  [ -e "$m.cmx" ] || { echo "$m.ml is not compiled"; exit 1; }
  for t in $(echo "${f#*:}" | tr , ' '); do grep -qE "^let (rec )?\($t @ total\)" "$m.ml" || { echo "$m.ml: no total theorem $t"; exit 1; }; done
done
# In a file of laws all functions are total, as one that is not says nothing. Definitions with [@def] have to be total for Vox.
for m in $laws near_all; do found=$(grep -nE '^ *(let|and) +(rec +)?[a-z(]' "$m.ml" | grep -E '^[0-9]+:(let|and|  let (rec )?\()' | grep -v '@ total' || true); [ -z "$found" ] || { echo "$m.ml: not total: $found"; exit 1; }; done
[ "$ONLY" = proof ] && finish
$voxc $strict $(for m in $trusted; do echo $m.cmx; done) $objects run.ml -o forest_maps
[ "$ONLY" = program ] && finish
for t in examples step_test compare effects runner_test; do python3 -I "$here/$t.py" "$out/forest_maps"; done
if [ "$1" = lean ]; then python3 -I "$here/lean/check.py"; fi
finish
