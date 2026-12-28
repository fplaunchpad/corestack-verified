#!/bin/bash -p
# Checks everything, links the runner to native/build/sites/sites, and tests it. order.txt has the files in their order: vox/ is the array library of
# Vox, library/, zones/ and ground/ are folders of native, and the others are in this folder.
#   build.sh lean   checks the bounds of the aspect in Lean too, with lean/check.py, which unpacks about 3 GB and removes them
#   ONLY=proof      no program and no tests
#   VOX             another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON          another interpreter, which needs OTHER_VOX=1 too
# It runs itself again with nothing of the caller's settings but these, HOME and TMPDIR, whenever there is another setting. PATH is always the one below,
# where z3 is in the last folder. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings.
PATH=/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin; export PATH
[ $# = 0 ] || [ "$*" = lean ] || { echo "build.sh, or build.sh lean"; exit 1; }
case "$HOME$TMPDIR$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of two lines"; exit 1 ;; esac
more=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -vxE 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|SHLVL|_' || true)
if [ -n "$more" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH="$PATH" VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0" "$@"
fi
lean=$1; set -e; cd "$(dirname "$0")/.."; mkdir -p build/sites; native=$PWD; out=$native/build/sites; vox=$native/../.tools/vox
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
while IFS= read -r line; do
  known=${line%% *}; file=${line#* }  # a blank or a backslash in the name belongs to it
  sum=$(shasum -a 256 < "$file" | cut -d ' ' -f 1); echo "$file $sum"; [ "$sum" = "$known" ] || other="$other $file $sum"
done <<END
9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0 $VOX
3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f $native/areas/voxc
537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7 $(command -v z3 || echo z3)
END
# The interpreter of trusted.py, marks.py and the tests is the one at this place. It has no checksum, as it is made of many files.
python=/opt/homebrew/bin/python3; [ -z "$PYTHON" ] || [ "$PYTHON" = $python ] || { python=$PYTHON; other="$other python $PYTHON"; }
echo "$python $("$python" -I --version)"
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler, solver or interpreter:$other"; exit 1; }
finish() {
  if [ -n "$lean" ]; then "$python" -I $native/sites/lean/check.py || exit 1; else
    echo "the bounds of the aspect were not checked in Lean: build.sh lean does that. Without it only the tests say that bounds_spec.ml speaks of the angle"
    echo "itself: that the error of the sine is wide enough and not too wide, and that one aspect is right for a direction. A wrong bound can pass them."; fi
  [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0
}
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray library/fill zones/real_spec zones/walk_spec zones/maps_spec ground/ground_spec number_spec pixel_spec names_spec question_spec codes_spec answer_spec bounds_spec aspect_spec pixel_code order_code percent_code class_code question_code answer_code quarter_code aspect_code program names_plain plain codes_plain text_plain aspect_plain number_laws layout_laws sum_laws rank_laws winner_laws pixel_laws refusal_laws names_laws codes_laws one_laws text_laws aspect_laws whole_laws"
[ "$(tr '\n' ' ' < sites/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/sites/'; grep -E '^(library|zones|ground)/' sites/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' sites/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The step that makes an array is in this file, and its type is taken from the library of OCaml.
made=$(shasum -a 256 < library/fill.ml); [ "${made%% *}" = c73b2b132f5fcd2016d574cb25d6226420f9040c6186db63bfee6fb35b42d638 ] || { echo "library/fill.ml has changed: $made"; exit 1; }
# A compiled file from another build could stand for one that is gone.
rm -f build/sites/*.ml build/sites/*.mli build/sites/*.cm* build/sites/*.o build/sites/sites
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. [text_as_defined] and [map_as_defined]: what the
# program gives is what the definition says. [everything]: all bytes that run.ml writes are right by the second statement for the bytes of IN, where
# [asked] is the loop of run.ml, written a second time. [no_other]: two outputs that are right for one IN are the same. It takes the theorem [aspect_one]
# of lean/Results.lean as an argument. [right] is the second statement, and the laws in front say what its words mean: the names, the tables, the limits,
# the order of the reasons, the halves and ties, and the two falls of a pixel. A change in them that is made alike in the definition, the code and the
# second statement does not fit here. Nothing is opened and each name is in full, so that nothing in the other files can stand for something else here.
cat > build/sites/contract.ml <<'END'
let (topsoil_names @ total) (u : unit) : {u : unit |
    Names_plain.code_name 1 1Z === [ 67; 111; 97; 114; 115; 101 ] (* Coarse *)
    && Names_plain.code_name 1 2Z === [ 77; 101; 100; 105; 117; 109 ] (* Medium *)
    && Names_plain.code_name 1 3Z === [ 70; 105; 110; 101 ] (* Fine *)} =
  Names_plain.code_name_def 1 1Z; Names_plain.coarse_to_fine_def 1Z; Names_plain.code_name_def 1 2Z; Names_plain.coarse_to_fine_def 2Z; Names_plain.code_name_def 1 3Z; Names_plain.coarse_to_fine_def 3Z
let (subsoil_names_0 @ total) (u : unit) : {u : unit |
    Names_plain.code_name 2 1Z === [ 67; 108; 97; 121; 32; 40; 104; 101; 97; 118; 121; 41 ] (* Clay (heavy) *)
    && Names_plain.code_name 2 2Z === [ 83; 105; 108; 116; 121; 32; 99; 108; 97; 121 ] (* Silty clay *)
    && Names_plain.code_name 2 3Z === [ 67; 108; 97; 121 ] (* Clay *)
    && Names_plain.code_name 2 4Z === [ 83; 105; 108; 116; 121; 32; 99; 108; 97; 121; 32; 108; 111; 97; 109 ] (* Silty clay loam *)
    && Names_plain.code_name 2 5Z === [ 67; 108; 97; 121; 32; 108; 111; 97; 109 ] (* Clay loam *)
    && Names_plain.code_name 2 6Z === [ 83; 105; 108; 116 ] (* Silt *)
    && Names_plain.code_name 2 7Z === [ 83; 105; 108; 116; 32; 108; 111; 97; 109 ] (* Silt loam *)} =
  Names_plain.code_name_def 2 1Z; Names_plain.clay_to_sand_def 1Z; Names_plain.code_name_def 2 2Z; Names_plain.clay_to_sand_def 2Z; Names_plain.code_name_def 2 3Z; Names_plain.clay_to_sand_def 3Z; Names_plain.code_name_def 2 4Z; Names_plain.clay_to_sand_def 4Z; Names_plain.code_name_def 2 5Z; Names_plain.clay_to_sand_def 5Z; Names_plain.code_name_def 2 6Z; Names_plain.clay_to_sand_def 6Z; Names_plain.code_name_def 2 7Z; Names_plain.clay_to_sand_def 7Z
let (subsoil_names_1 @ total) (u : unit) : {u : unit |
    Names_plain.code_name 2 8Z === [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121 ] (* Sandy clay *)
    && Names_plain.code_name 2 9Z === [ 76; 111; 97; 109 ] (* Loam *)
    && Names_plain.code_name 2 10Z === [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121; 32; 108; 111; 97; 109 ] (* Sandy clay loam *)
    && Names_plain.code_name 2 11Z === [ 83; 97; 110; 100; 121; 32; 108; 111; 97; 109 ] (* Sandy loam *)
    && Names_plain.code_name 2 12Z === [ 76; 111; 97; 109; 121; 32; 115; 97; 110; 100 ] (* Loamy sand *)
    && Names_plain.code_name 2 13Z === [ 83; 97; 110; 100 ] (* Sand *)} =
  Names_plain.code_name_def 2 8Z; Names_plain.clay_to_sand_def 8Z; Names_plain.code_name_def 2 9Z; Names_plain.clay_to_sand_def 9Z; Names_plain.code_name_def 2 10Z; Names_plain.clay_to_sand_def 10Z; Names_plain.code_name_def 2 11Z; Names_plain.clay_to_sand_def 11Z; Names_plain.code_name_def 2 12Z; Names_plain.clay_to_sand_def 12Z; Names_plain.code_name_def 2 13Z; Names_plain.clay_to_sand_def 13Z
let (water_names @ total) (u : unit) : {u : unit |
    Names_plain.code_name 3 1Z === [ 49; 53; 48 ] (* 150 *)
    && Names_plain.code_name 3 2Z === [ 49; 50; 53 ] (* 125 *)
    && Names_plain.code_name 3 3Z === [ 49; 48; 48 ] (* 100 *)
    && Names_plain.code_name 3 4Z === [ 55; 53 ] (* 75 *)
    && Names_plain.code_name 3 5Z === [ 53; 48 ] (* 50 *)
    && Names_plain.code_name 3 6Z === [ 49; 53 ] (* 15 *)
    && Names_plain.code_name 3 7Z === [ 48 ] (* 0 *)} =
  Names_plain.code_name_def 3 1Z; Names_plain.moisture_def 1Z; Names_plain.code_name_def 3 2Z; Names_plain.moisture_def 2Z; Names_plain.code_name_def 3 3Z; Names_plain.moisture_def 3Z; Names_plain.code_name_def 3 4Z; Names_plain.moisture_def 4Z; Names_plain.code_name_def 3 5Z; Names_plain.moisture_def 5Z; Names_plain.code_name_def 3 6Z; Names_plain.moisture_def 6Z; Names_plain.code_name_def 3 7Z; Names_plain.moisture_def 7Z
let (drainage_from0 @ total) (u : unit) : {u : unit |
    Names_plain.code_name 4 0Z === [ 69; 120; 99; 101; 115; 115; 105; 118; 101; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Excessively drained *)
    && Names_plain.code_name 4 1Z === [ 83; 111; 109; 101; 119; 104; 97; 116; 32; 101; 120; 99; 101; 115; 115; 105; 118; 101; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Somewhat excessively drained *)
    && Names_plain.code_name 4 2Z === [ 87; 101; 108; 108; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Well drained *)
    && Names_plain.code_name 4 3Z === [ 77; 111; 100; 101; 114; 97; 116; 101; 108; 121; 32; 119; 101; 108; 108; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Moderately well drained *)
    && Names_plain.code_name 4 4Z === [ 73; 109; 112; 101; 114; 102; 101; 99; 116; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Imperfectly drained *)
    && Names_plain.code_name 4 5Z === [ 80; 111; 111; 114; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Poorly drained *)
    && Names_plain.code_name 4 6Z === [ 86; 101; 114; 121; 32; 112; 111; 111; 114; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Very poorly drained *)} =
  Names_plain.code_name_def 4 0Z; Names_plain.dry_to_wet_def 1Z; Names_plain.code_name_def 4 1Z; Names_plain.dry_to_wet_def 2Z; Names_plain.code_name_def 4 2Z; Names_plain.dry_to_wet_def 3Z; Names_plain.code_name_def 4 3Z; Names_plain.dry_to_wet_def 4Z; Names_plain.code_name_def 4 4Z; Names_plain.dry_to_wet_def 5Z; Names_plain.code_name_def 4 5Z; Names_plain.dry_to_wet_def 6Z; Names_plain.code_name_def 4 6Z; Names_plain.dry_to_wet_def 7Z
let (drainage_from1 @ total) (u : unit) : {u : unit |
    Names_plain.code_name 5 1Z === [ 69; 120; 99; 101; 115; 115; 105; 118; 101; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Excessively drained *)
    && Names_plain.code_name 5 2Z === [ 83; 111; 109; 101; 119; 104; 97; 116; 32; 101; 120; 99; 101; 115; 115; 105; 118; 101; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Somewhat excessively drained *)
    && Names_plain.code_name 5 3Z === [ 87; 101; 108; 108; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Well drained *)
    && Names_plain.code_name 5 4Z === [ 77; 111; 100; 101; 114; 97; 116; 101; 108; 121; 32; 119; 101; 108; 108; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Moderately well drained *)
    && Names_plain.code_name 5 5Z === [ 73; 109; 112; 101; 114; 102; 101; 99; 116; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Imperfectly drained *)
    && Names_plain.code_name 5 6Z === [ 80; 111; 111; 114; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Poorly drained *)
    && Names_plain.code_name 5 7Z === [ 86; 101; 114; 121; 32; 112; 111; 111; 114; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Very poorly drained *)} =
  Names_plain.code_name_def 5 1Z; Names_plain.dry_to_wet_def 1Z; Names_plain.code_name_def 5 2Z; Names_plain.dry_to_wet_def 2Z; Names_plain.code_name_def 5 3Z; Names_plain.dry_to_wet_def 3Z; Names_plain.code_name_def 5 4Z; Names_plain.dry_to_wet_def 4Z; Names_plain.code_name_def 5 5Z; Names_plain.dry_to_wet_def 5Z; Names_plain.code_name_def 5 6Z; Names_plain.dry_to_wet_def 6Z; Names_plain.code_name_def 5 7Z; Names_plain.dry_to_wet_def 7Z
let (drainage_turned @ total) (u : unit) : {u : unit |
    Names_plain.code_name 6 1Z === [ 86; 101; 114; 121; 32; 112; 111; 111; 114; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Very poorly drained *)
    && Names_plain.code_name 6 2Z === [ 80; 111; 111; 114; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Poorly drained *)
    && Names_plain.code_name 6 3Z === [ 73; 109; 112; 101; 114; 102; 101; 99; 116; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Imperfectly drained *)
    && Names_plain.code_name 6 4Z === [ 77; 111; 100; 101; 114; 97; 116; 101; 108; 121; 32; 119; 101; 108; 108; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Moderately well drained *)
    && Names_plain.code_name 6 5Z === [ 87; 101; 108; 108; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Well drained *)
    && Names_plain.code_name 6 6Z === [ 83; 111; 109; 101; 119; 104; 97; 116; 32; 101; 120; 99; 101; 115; 115; 105; 118; 101; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Somewhat excessively drained *)
    && Names_plain.code_name 6 7Z === [ 69; 120; 99; 101; 115; 115; 105; 118; 101; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Excessively drained *)} =
  Names_plain.code_name_def 6 1Z; Names_plain.dry_to_wet_def 7Z; Names_plain.code_name_def 6 2Z; Names_plain.dry_to_wet_def 6Z; Names_plain.code_name_def 6 3Z; Names_plain.dry_to_wet_def 5Z; Names_plain.code_name_def 6 4Z; Names_plain.dry_to_wet_def 4Z; Names_plain.code_name_def 6 5Z; Names_plain.dry_to_wet_def 3Z; Names_plain.code_name_def 6 6Z; Names_plain.dry_to_wet_def 2Z; Names_plain.code_name_def 6 7Z; Names_plain.dry_to_wet_def 1Z
let (direction_names @ total) (u : unit) : {u : unit |
    Names_plain.code_name 7 0Z === [ 78; 111; 114; 116; 104 ] (* North *)
    && Names_plain.code_name 7 1Z === [ 78; 111; 114; 116; 104; 101; 97; 115; 116 ] (* Northeast *)
    && Names_plain.code_name 7 2Z === [ 69; 97; 115; 116 ] (* East *)
    && Names_plain.code_name 7 3Z === [ 83; 111; 117; 116; 104; 101; 97; 115; 116 ] (* Southeast *)
    && Names_plain.code_name 7 4Z === [ 83; 111; 117; 116; 104 ] (* South *)
    && Names_plain.code_name 7 5Z === [ 83; 111; 117; 116; 104; 119; 101; 115; 116 ] (* Southwest *)
    && Names_plain.code_name 7 6Z === [ 87; 101; 115; 116 ] (* West *)
    && Names_plain.code_name 7 7Z === [ 78; 111; 114; 116; 104; 119; 101; 115; 116 ] (* Northwest *)} =
  Names_plain.code_name_def 7 0Z; Names_plain.compass_def 0Z; Names_plain.code_name_def 7 1Z; Names_plain.compass_def 1Z; Names_plain.code_name_def 7 2Z; Names_plain.compass_def 2Z; Names_plain.code_name_def 7 3Z; Names_plain.compass_def 3Z; Names_plain.code_name_def 7 4Z; Names_plain.compass_def 4Z; Names_plain.code_name_def 7 5Z; Names_plain.compass_def 5Z; Names_plain.code_name_def 7 6Z; Names_plain.compass_def 6Z; Names_plain.code_name_def 7 7Z; Names_plain.compass_def 7Z
let (land_names @ total) (u : unit) : {u : unit |
    Names_plain.land_name 1Z === [ 70; 111; 114; 101; 115; 116 ] (* Forest *)
    && Names_plain.land_name 2Z === [ 71; 114; 97; 115; 115; 108; 97; 110; 100 ] (* Grassland *)
    && Names_plain.land_name 3Z === [ 70; 108; 111; 111; 100; 101; 100; 32; 118; 101; 103; 101; 116; 97; 116; 105; 111; 110 ] (* Flooded vegetation *)
    && Names_plain.land_name 4Z === [ 67; 114; 111; 112; 108; 97; 110; 100 ] (* Cropland *)
    && Names_plain.land_name 5Z === [ 83; 104; 114; 117; 98; 32; 97; 110; 100; 32; 115; 99; 114; 117; 98 ] (* Shrub and scrub *)
    && Names_plain.land_name 6Z === [ 66; 97; 114; 101; 32; 103; 114; 111; 117; 110; 100 ] (* Bare ground *)
    && Names_plain.land_name 7Z === [ 83; 110; 111; 119; 32; 97; 110; 100; 32; 105; 99; 101 ] (* Snow and ice *)} =
  Names_plain.land_name_def 1Z; Names_plain.land_name_def 2Z; Names_plain.land_name_def 3Z; Names_plain.land_name_def 4Z; Names_plain.land_name_def 5Z; Names_plain.land_name_def 6Z; Names_plain.land_name_def 7Z
let (single_words @ total) (u : unit) : {u : unit |
    Names_plain.topsoil_word () === [ 116; 111; 112; 115; 111; 105; 108 ] (* topsoil *)
    && Names_plain.subsoil_word () === [ 115; 117; 98; 115; 111; 105; 108 ] (* subsoil *)
    && Names_plain.water_word () === [ 119; 97; 116; 101; 114 ] (* water *)
    && Names_plain.drainage_word () === [ 100; 114; 97; 105; 110; 97; 103; 101 ] (* drainage *)
    && Names_plain.aspect_word () === [ 97; 115; 112; 101; 99; 116 ] (* aspect *)
    && Names_plain.land_word () === [ 108; 97; 110; 100 ] (* land *)
    && Names_plain.flat_word () === [ 102; 108; 97; 116 ] (* flat *)} =
  Names_plain.topsoil_word_def (); Names_plain.subsoil_word_def (); Names_plain.water_word_def (); Names_plain.drainage_word_def (); Names_plain.aspect_word_def (); Names_plain.land_word_def (); Names_plain.flat_word_def ()
let (classes_of_tables @ total) (c : Bigint.t) : {u : unit |
    Names_plain.has_code 1 c = (Bigint.( <= ) 1Z c && Bigint.( <= ) c 3Z) && Names_plain.has_code 2 c = (Bigint.( <= ) 1Z c && Bigint.( <= ) c 13Z) && Names_plain.has_code 3 c = (Bigint.( <= ) 1Z c && Bigint.( <= ) c 7Z)
    && Names_plain.has_code 4 c = (Bigint.( <= ) 0Z c && Bigint.( <= ) c 6Z) && Names_plain.has_code 5 c = (Bigint.( <= ) 1Z c && Bigint.( <= ) c 7Z) && Names_plain.has_code 6 c = (Bigint.( <= ) 1Z c && Bigint.( <= ) c 7Z)
    && Names_plain.has_code 7 c = (Bigint.( <= ) 0Z c && Bigint.( <= ) c 7Z) && Names_plain.has_code 8 c = (Bigint.( <= ) 5Z c && Bigint.( <= ) c 12Z)} =
  Names_plain.has_code_def 1 c; Names_plain.has_code_def 2 c; Names_plain.has_code_def 3 c; Names_plain.has_code_def 4 c; Names_plain.has_code_def 5 c; Names_plain.has_code_def 6 c; Names_plain.has_code_def 7 c; Names_plain.has_code_def 8 c
let (water_in_mm @ total) (u : unit) : {u : unit | Names_plain.water_of 1Z = 150Z && Names_plain.water_of 2Z = 125Z && Names_plain.water_of 3Z = 100Z && Names_plain.water_of 4Z = 75Z && Names_plain.water_of 5Z = 50Z && Names_plain.water_of 6Z = 15Z && Names_plain.water_of 7Z = 0Z} =
  Names_plain.water_of_def 1Z; Names_plain.water_of_def 2Z; Names_plain.water_of_def 3Z; Names_plain.water_of_def 4Z; Names_plain.water_of_def 5Z; Names_plain.water_of_def 6Z; Names_plain.water_of_def 7Z
(* The names of the land cover are numbered as in [land_names]: 6 is Forest and Flooded vegetation, 12 Grassland and Shrub and scrub, 7 Bare ground, and
   5, 8, 9, 10 and 11 are Cropland. No code is Snow and ice. *)
let (land_codes @ total) (j : Bigint.t) (c : {c : Bigint.t | Bigint.( <= ) 5Z c && Bigint.( <= ) c 12Z}) : {u : unit | Names_plain.land_code j c =
    ((j = 1Z && c = 6Z) || (j = 2Z && c = 12Z) || (j = 3Z && c = 6Z) || (j = 4Z && (c = 5Z || (Bigint.( <= ) 8Z c && Bigint.( <= ) c 11Z))) || (j = 5Z && c = 12Z) || (j = 6Z && c = 7Z))} = Names_plain.land_code_def j c
(* The table of each map of questions 3 and 5, as numbered in [classes_of_tables]: 4, 5 and 6 are the drainage by [from0], [from1] and [turned], which are
   0, 1 and 2 in IN. In question 1 and 4 all maps have values. A 0 is missing for the soil, but not for a drainage by [from0]. *)
let (maps_of_soil @ total) (b : {b : char iarray | Plain.asks b 3Z}) (k : {k : int | 0 <= k && k < 12}) : {u : unit |
    Plain.table_at b k = (if k < 8 then 0 else if k = 8 then 1 else if k = 9 then 2 else if k = 10 then 3 else 4 + Plain.as_int (Plain.whole b 1)) && Plain.zero_counts b k = (k = 11 && Plain.whole b 1 = 0Z)
    && Plain.only_listed b = (Plain.whole b 2 = 0Z)} =
  Plain.asks_def b 1Z; Plain.asks_def b 2Z; Plain.asks_def b 3Z; Plain.asks_def b 5Z; Plain.table_at_def b k; Plain.zero_counts_def b k; Plain.only_listed_def b
let (maps_of_a_site @ total) (b : {b : char iarray | Plain.asks b 5Z}) (k : {k : int | 0 <= k && k < 22}) : {u : unit |
    Plain.table_at b k = (if k = 14 then 1 else if k = 15 then 2 else if k = 16 then 4 + Plain.as_int (Plain.whole b 1) else if k = 17 then 3 else if k = 18 then 7 else 0)
    && Plain.zero_counts b k = (if k <= 5 then true else if k <= 17 then k = 16 && Plain.whole b 1 = 0Z else true) && Plain.only_listed b} =
  Plain.asks_def b 1Z; Plain.asks_def b 2Z; Plain.asks_def b 3Z; Plain.asks_def b 5Z; Plain.table_at_def b k; Plain.zero_counts_def b k; Plain.only_listed_def b
(* The limits of a pixel, of a size and of the percent. A missing value is -10^18, and a flat direction 10^18. *)
let (limits_of_pixels @ total) (b : char iarray) (k : int) (i : {i : int | 0 < i}) : {u : unit | let v = Plain.value_at b k (i - 1) in let w = Plain.weight_at b k (i - 1) in
    Plain.some_wrong b k true i = (Bigint.( < ) w 1Z || Bigint.( < ) 1_000_000_000_000Z w || Plain.some_wrong b k true (i - 1))
    && Plain.some_wrong b k false i = ((v <> -1_000_000_000_000_000_000Z && (if Plain.table_at b k = 0 then Bigint.( < ) v (-10_000_000_000_000Z) || Bigint.( < ) 10_000_000_000_000Z v
        else if Plain.table_at b k = 7 then v <> 1_000_000_000_000_000_000Z && (Bigint.( < ) v 0Z || Bigint.( < ) 7Z v) else Bigint.( < ) v (-1_000_000Z) || Bigint.( < ) 1_000_000Z v)) || Plain.some_wrong b k false (i - 1))} =
  Plain.some_wrong_def b k true i; Plain.some_wrong_def b k false i; Plain.bad_value_def b k (Plain.value_at b k (i - 1)); Plain.no_value_def (); Plain.flat_mark_def ()
let (limits_of_sizes @ total) (b : char iarray) (k : {k : int | 0 < k}) : {u : unit | Plain.some_large b k = (Bigint.( < ) 1_000_000_000Z (Plain.size_at b (k - 1)) || Plain.some_large b (k - 1))
    && Plain.some_negative b k = (Bigint.( < ) (Plain.size_at b (k - 1)) 0Z || Plain.some_negative b (k - 1))} = Plain.some_large_def b k; Plain.some_negative_def b k
let (limits_of_the_percent @ total) (p : Bigint.t) : {u : unit | Plain.is_percent (Bigint.mul 1_000_000Z p) = (Bigint.( <= ) 0Z p && Bigint.( <= ) p 100Z)} = Plain.is_percent_def (Bigint.mul 1_000_000Z p)
let (only_whole_percents @ total) (p : Bigint.t) (r : {r : Bigint.t | Bigint.( < ) 0Z r && Bigint.( < ) r 1_000_000Z}) : {u : unit | not (Plain.is_percent (Bigint.add (Bigint.mul 1_000_000Z p) r))} = Plain.is_percent_def (Bigint.add (Bigint.mul 1_000_000Z p) r)
(* The order of the reasons, for each of the three kinds of questions. *)
let (order_of_pixels @ total) (b : char iarray) : {u : unit | let last = Plain.how_many b in Plain.reason b =
    (if Plain.unread b then 1Z else if Plain.some_large b last then 10Z
     else if Bigint.of_int (Iarray.length b) <> Bigint.mul 8Z (Bigint.add (Bigint.of_int (1 + Plain.choices b + last)) (Plain.behind b 0)) then 2Z
     else if Plain.some_map b true last then 11Z else if Plain.some_map b false last then 12Z else if Plain.asks b 1Z && not (Plain.is_percent (Plain.whole b 2)) then 13Z else 0Z)} = Plain.reason_def b
let (order_of_codes @ total) (b : char iarray) (a : {a : Pixel_spec.field list | Codes_plain.codes_say b a}) : {u : unit | let drains = Plain.whole b 1 in let m = Plain.whole b 2 in let n = Plain.whole b 3 in
    match a with
    | Pixel_spec.Number r :: later -> r = (if Number_spec.count b < 4 || Bigint.( < ) drains 0Z || Bigint.( < ) 2Z drains || Bigint.( < ) m 0Z || Bigint.( < ) n 0Z then 1Z else if Bigint.( < ) 10_000Z n then 30Z
        else if Bigint.of_int (Iarray.length b) <> Bigint.mul 8Z (Bigint.add 4Z (Bigint.add m n)) then 2Z else if Codes_plain.its_table b = 0 then 31Z else if Codes_plain.no_name b 0 then 32Z else 0Z)
      && (r <> 0Z || Codes_plain.stranger b (Codes_plain.its_table b) 0 0Z = 0Z)
    | Pixel_spec.Pair (r, k) :: later -> r = 33Z && k = Codes_plain.stranger b (Codes_plain.its_table b) 0 0Z && k <> 0Z && Codes_plain.its_table b <> 0 && not (Codes_plain.no_name b 0) && Bigint.( <= ) n 10_000Z
    | _ -> false} =
  Codes_plain.codes_say_def b a; Codes_plain.alone_def a 1Z; Codes_plain.alone_def a 30Z; Codes_plain.alone_def a 2Z; Codes_plain.alone_def a 31Z; Codes_plain.alone_def a 32Z
let (order_of_directions @ total) (b : char iarray) : {u : unit | let h = Plain.whole b 1 in let w = Plain.whole b 2 in let lists = Bigint.add 7Z (Bigint.mul 2Z h) in Aspect_plain.map_reason b =
    (if Number_spec.count b < 7 then 1Z else if Bigint.( < ) h 1Z || Bigint.( < ) 40_000Z h || Bigint.( < ) w 1Z || Bigint.( < ) 40_000Z w then 20Z else if Plain.whole b 3 <> h || Plain.whole b 4 <> h then 21Z
     else if Bigint.( < ) (Bigint.of_int (Number_spec.count b)) lists then 2Z else if Aspect_plain.some_beyond b 7 1_000Z 1_000_000Z false (2 * Plain.as_int h) then 22Z else if Plain.whole b 5 <> h || Plain.whole b 6 <> w then 23Z
     else if Bigint.of_int (Iarray.length b) <> Bigint.mul 8Z (Bigint.add lists (Bigint.mul h w)) then 2Z else if Aspect_plain.some_beyond b (7 + 2 * Plain.as_int h) (-100_000Z) 1_000_000Z true (Plain.as_int (Bigint.mul h w)) then 24Z else 0Z)} =
  Aspect_plain.map_reason_def b; Aspect_plain.high_def b; Aspect_plain.wide_def b; Aspect_plain.area_def b
let (limits_of_heights @ total) (b : char iarray) (at : int) (low : Bigint.t) (high : Bigint.t) (gaps : bool) (n : {n : int | 0 < n}) : {u : unit | let v = Plain.whole b (at + n - 1) in Aspect_plain.some_beyond b at low high gaps n =
    (((Bigint.( < ) v low || Bigint.( < ) high v) && not (gaps && v = -1_000_000_000_000_000_000Z)) || Aspect_plain.some_beyond b at low high gaps (n - 1))} = Aspect_plain.some_beyond_def b at low high gaps n; Plain.no_value_def ()
(* The signs of section 7: a comma cuts, and no other sign than a blank is one. *)
let (commas_and_blanks @ total) (b : char iarray) (i : int) : {u : unit | let c = Codes_plain.letter b i in Codes_plain.is_comma b i = (c = 44Z) && Codes_plain.is_blank b i = (c = 32Z)} = Codes_plain.is_comma_def b i; Codes_plain.is_blank_def b i
(* A half goes up, also below 0. *)
let (halves_go_up @ total) (m : Bigint.t) (v : Bigint.t) : {u : unit | Plain.is_nearest (Bigint.sub (Bigint.mul 2Z m) 1Z) 2Z v = (v = m)} = Plain.is_nearest_def (Bigint.sub (Bigint.mul 2Z m) 1Z) 2Z v
(* The class that wins, against each pixel that counts: the larger weight, and among equal ones the lower code. *)
let rec (the_first_of_the_heaviest @ total) (b : char iarray) (k : int) (n : int) (i : {i : int | 0 <= i && i < n && Plain.counts b k i}) : {u : unit | let v = Plain.value_at b k i in
    match Plain.leading b k n with None -> false | Some c -> Bigint.( < ) (Plain.of_map b k (Plain.With v)) (Plain.of_map b k (Plain.With c)) || (Plain.of_map b k (Plain.With v) = Plain.of_map b k (Plain.With c) && Bigint.( <= ) c v)} =
  Plain.leading_def b k n; if i < n - 1 then the_first_of_the_heaviest b k (n - 1) i else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
(* The two falls of a pixel in row [r] and column [c]. Row 0 is the north, and column 0 the west. [east] and [south] are in the file from number 7 on.
   With all four neighbours each fall runs over two pixels. A missing neighbour, or one beside the map, is replaced by the pixel, and the fall runs over
   one. No direction where both of a pair are missing. *)
let (the_falls @ total) (b : char iarray) (r : int) (c : int) : {u : unit |
    let h = Aspect_plain.level b in let there = Aspect_plain.stands b in let side = Plain.whole b (7 + r) in let down = Plain.whole b (7 + Plain.as_int (Plain.whole b 1) + r) in
    let w = there r (c - 1) in let e = there r (c + 1) in let n = there (r - 1) c in let s = there (r + 1) c in
    Aspect_plain.no_way b r c = (not (there r c) || not (w || e) || not (n || s))
    && Aspect_plain.fall_east b r c = Bigint.sub (if w then h r (c - 1) else h r c) (if e then h r (c + 1) else h r c) && Aspect_plain.fall_north b r c = Bigint.sub (if s then h (r + 1) c else h r c) (if n then h (r - 1) c else h r c)
    && Aspect_plain.way_east b r c = (if w && e then Bigint.mul 2Z side else if w || e then side else 0Z) && Aspect_plain.way_north b r c = (if n && s then Bigint.mul 2Z down else if n || s then down else 0Z)} =
  Aspect_plain.no_way_def b r c; Aspect_plain.fall_east_def b r c; Aspect_plain.fall_north_def b r c; Aspect_plain.way_east_def b r c; Aspect_plain.way_north_def b r c; Aspect_plain.high_def b;
  Aspect_plain.west_def b r c; Aspect_plain.east_def b r c; Aspect_plain.north_def b r c; Aspect_plain.south_def b r c
(* The eight directions, to the east and to the north. *)
let (the_sectors @ total) (u : unit) : {u : unit | Aspect_plain.in_sector 0 0Z 1Z && Aspect_plain.in_sector 1 1Z 1Z && Aspect_plain.in_sector 2 1Z 0Z && Aspect_plain.in_sector 3 1Z (-1Z) && Aspect_plain.in_sector 4 0Z (-1Z)
    && Aspect_plain.in_sector 5 (-1Z) (-1Z) && Aspect_plain.in_sector 6 (-1Z) 0Z && Aspect_plain.in_sector 7 (-1Z) 1Z} =
  Aspect_plain.in_sector_def 0 0Z 1Z; Aspect_plain.east_of_def 0; Aspect_plain.north_of_def 0; Aspect_plain.near_middle_def 1Z 0Z; Aspect_plain.in_sector_def 1 1Z 1Z; Aspect_plain.east_of_def 1; Aspect_plain.north_of_def 1; Aspect_plain.near_middle_def 2Z 0Z; Aspect_plain.in_sector_def 2 1Z 0Z; Aspect_plain.east_of_def 2; Aspect_plain.north_of_def 2; Aspect_plain.near_middle_def 1Z 0Z; Aspect_plain.in_sector_def 3 1Z (-1Z); Aspect_plain.east_of_def 3; Aspect_plain.north_of_def 3; Aspect_plain.near_middle_def 2Z 0Z; Aspect_plain.in_sector_def 4 0Z (-1Z); Aspect_plain.east_of_def 4; Aspect_plain.north_of_def 4; Aspect_plain.near_middle_def 1Z 0Z; Aspect_plain.in_sector_def 5 (-1Z) (-1Z); Aspect_plain.east_of_def 5; Aspect_plain.north_of_def 5; Aspect_plain.near_middle_def 2Z 0Z; Aspect_plain.in_sector_def 6 (-1Z) 0Z; Aspect_plain.east_of_def 6; Aspect_plain.north_of_def 6; Aspect_plain.near_middle_def 1Z 0Z; Aspect_plain.in_sector_def 7 (-1Z) 1Z; Aspect_plain.east_of_def 7; Aspect_plain.north_of_def 7; Aspect_plain.near_middle_def 2Z 0Z
(* The share is that of the weights and in millionths, the mean is by weight and in ten-thousandths of the unit. *)
let (weights_in_the_figures @ total) (b : char iarray) (k : int) (i : int) (f : Pixel_spec.field) : {u : unit | let w = Plain.weight_at b k i in let v = Plain.value_at b k i in let on = Plain.counts b k i in
    Plain.adds b k Plain.Everything i = w && Plain.adds b k Plain.Counted i = (if on then w else 0Z) && Plain.adds b k Plain.Product i = (if on then Bigint.mul v w else 0Z) && Plain.adds b k Plain.Tally i = (if on then 1Z else 0Z)
    && (match f with Pixel_spec.Number m ->
          Plain.share_says b k f = (Plain.pixels b k <> 0 && Plain.is_nearest (Bigint.mul (Plain.of_map b k Plain.Counted) 1_000_000Z) (Plain.of_map b k Plain.Everything) m)
          && Plain.mean_says b k f = (Plain.of_map b k Plain.Tally <> 0Z && Plain.is_nearest (Plain.of_map b k Plain.Product) (Bigint.mul (Plain.of_map b k Plain.Counted) 100Z) m)
        | _ -> true)} =
  Plain.adds_def b k Plain.Everything i; Plain.adds_def b k Plain.Counted i; Plain.adds_def b k Plain.Product i; Plain.adds_def b k Plain.Tally i; Plain.share_says_def b k f; Plain.mean_says_def b k f;
  Plain.is_nothing_def f; Plain.rounded_def f (Bigint.mul (Plain.of_map b k Plain.Counted) 1_000_000Z) (Plain.of_map b k Plain.Everything); Plain.rounded_def f (Plain.of_map b k Plain.Product) (Bigint.mul (Plain.of_map b k Plain.Counted) 100Z)
(* The fields of questions 1 and 4 in their order, with the eleven percentiles of question 4. *)
let (fields_in_order @ total) (b : char iarray) (k : int) (a : Pixel_spec.field list) : {u : unit | match a with
    | n :: s :: m :: v :: p :: rest when Plain.asks b 1Z -> Plain.map_says b k a === (if Plain.is_number n (Plain.of_map b k Plain.Tally) && Plain.share_says b k s && Plain.mean_says b k m && Plain.smallest_says b k 1Z v
        && Plain.percent_says b k (Bigint.div (Plain.whole b 2) 1_000_000Z) p then Some rest else None)
    | n :: s :: m :: rest when Plain.asks b 4Z -> Plain.map_says b k a === (if Plain.is_number n (Plain.of_map b k Plain.Tally) && Plain.share_says b k s && Plain.mean_says b k m
        then Plain.percents_say b k [ 5Z; 10Z; 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ] rest else None)
    | _ -> true} = Plain.map_says_def b k a; Plain.asks_def b 1Z; Plain.asks_def b 4Z
(* A pixel without a direction is 9, and a level one 8, both with 2 for sure and 255 four times. *)
let (pixels_without_a_direction @ total) (b : char iarray) (r : int) (c : int) (k : int) (e : int) (a0 : int) (a1 : int) (a2 : int) (a3 : int) : {u : unit | let none = e = 2 && a0 = 255 && a1 = 255 && a2 = 255 && a3 = 255 in
    if Aspect_plain.no_way b r c then Aspect_plain.pixel_says b r c k e a0 a1 a2 a3 = (k = 9 && none)
    else if Bigint.equal (Aspect_plain.fall_east b r c) 0Z && Bigint.equal (Aspect_plain.fall_north b r c) 0Z then Aspect_plain.pixel_says b r c k e a0 a1 a2 a3 = (k = 8 && none)
    else not (Aspect_plain.pixel_says b r c k e a0 a1 a2 a3) || (0 <= k && k <= 7 && (e = 0 || e = 1))} =
  Aspect_plain.pixel_says_def b r c k e a0 a1 a2 a3; Aspect_plain.level_ground_def b r c; Aspect_plain.in_sector_def k (Aspect_plain.to_east b r c) (Aspect_plain.to_north b r c)
(* One pixel with a direction is enough for a direction of the site: flat pixels do not count against it. *)
let (one_direction_is_enough @ total) (b : char iarray) (k : int) (i : {i : int | 0 <= i && i < Plain.pixels b k && Plain.counts b k i}) (f : {f : Pixel_spec.field | Plain.way_says b k f}) : {u : unit | match f with Pixel_spec.Number _ -> true | _ -> false} =
  the_first_of_the_heaviest b k (Plain.pixels b k) i; Plain.way_says_def b k f; (match Plain.leading b k (Plain.pixels b k) with Some c -> Plain.is_number_def f c | None -> ())
let (text_as_defined @ total) (s : string) : {u : unit | match Program.plan s with
    | Program.Text o -> o === (if Number_spec.number (Vox_string_view.contents s) 0 = 7 then Answer_spec.lines [ Pixel_spec.Number (Bigint.of_int (Aspect_spec.refusal (Vox_string_view.contents s))) ] else Answer_spec.lines (Answer_spec.fields (Vox_string_view.contents s)))
    | Program.Map j -> Number_spec.number (Vox_string_view.contents s) 0 = 7 && Aspect_spec.refusal (Vox_string_view.contents s) = 0 && Aspect_code.is_job (Vox_string_view.contents s) j} =
  ghost_ (let b = Vox_string_view.contents s in match Program.plan s with Program.Text o -> Program.text_right_def b o | Program.Map j -> Aspect_code.is_job_def b j)
let rec (map_as_defined @ total) (s : string) (j : {j : Aspect_code.job | Aspect_code.is_job (Vox_string_view.contents s) j}) (t : {t : Quarter_code.tables | Quarter_code.tables_right t})
    (q : {q : Aspect_code.place | Aspect_code.is_place j q}) (r : {r : int | q.Aspect_code.r <= r && r < Aspect_spec.rows (Vox_string_view.contents s)})
    (c : {c : int | 0 <= c && c < Aspect_spec.cols (Vox_string_view.contents s) && (q.Aspect_code.r < r || q.Aspect_code.c <= c)}) : {f : Aspect_spec.facing | Aspect_spec.faces_so (Vox_string_view.contents s) r c f} =
  ghost_ (let b = Vox_string_view.contents s in Aspect_code.is_job_def b j; Aspect_code.is_place_def j q; Aspect_code.on_map_def j q.Aspect_code.r q.Aspect_code.c q.Aspect_code.p; Aspect_code.after_def j q; Aspect_code.accepted b; if q.Aspect_code.r < j.Aspect_code.h then Aspect_code.spot_before j.Aspect_code.w q.Aspect_code.r q.Aspect_code.c j.Aspect_code.h else ());
  match Aspect_code.next s j t q with
  | Aspect_code.Done -> Aspect_spec.Unknown
  | Aspect_code.Bytes (f, later) -> if q.Aspect_code.r = r && q.Aspect_code.c = c then f else begin ghost_ (Aspect_code.is_place_def j later; Aspect_code.on_map_def j later.Aspect_code.r later.Aspect_code.c later.Aspect_code.p); map_as_defined s j t later r c end
[@@decreases let p : int = q.Aspect_code.p in let n : int = j.Aspect_code.n in if 0 <= p && p < n then n - p else 0]
let rec (asked @ total) (s : string) (j : {j : Aspect_code.job | Aspect_code.is_job (Vox_string_view.contents s) j}) (t : {t : Quarter_code.tables | Quarter_code.tables_right t})
    (q : {q : Aspect_code.place | Aspect_code.is_place j q}) : {o : int list | Aspect_plain.rows_say (Vox_string_view.contents s) q.Aspect_code.r q.Aspect_code.c o} =
  ghost_ (let b = Vox_string_view.contents s in Aspect_code.is_job_def b j; Aspect_code.accepted b; Aspect_laws.sides_told b; Aspect_code.is_place_def j q; Aspect_plain.rows_say_def b q.Aspect_code.r q.Aspect_code.c []);
  match Aspect_code.next s j t q with
  | Aspect_code.Done -> []
  | Aspect_code.Bytes (f, later) ->
    ghost_ (Aspect_code.on_map_def j q.Aspect_code.r q.Aspect_code.c q.Aspect_code.p; Aspect_code.spot_before j.Aspect_code.w q.Aspect_code.r q.Aspect_code.c j.Aspect_code.h; Aspect_code.after_told (Vox_string_view.contents s) j q; Aspect_code.after_def j q; Aspect_code.is_place_def j later);
    let more = asked s j t later in let o = Answer_spec.append (Program.bytes_of f) more in
    ghost_ (let b = Vox_string_view.contents s in let r = q.Aspect_code.r in let c = q.Aspect_code.c in Aspect_laws.six_before f more; Aspect_laws.on_it_def b r c; Aspect_laws.pixel_told b r c f more; Aspect_laws.six_say_def b r c o more; Aspect_plain.rows_say_def b r c o); o
[@@decreases let p : int = q.Aspect_code.p in let n : int = j.Aspect_code.n in if 0 <= p && p < n then n - p else 0]
(* The bytes [o] of OUT are right for the bytes [b] of IN. [a] are the fields that a text shows, and says nothing when the question is that of the directions. *)
let[@def] right (b : char iarray) (a : Pixel_spec.field list) (o : int list) : bool =
  if Plain.asks b 7Z then Aspect_plain.aspect_says b o
  else Text_plain.shows a o && (if Plain.asks b 6Z then Codes_plain.codes_say b a else Plain.pixels_say b a)
let (same_right @ total) (b : char iarray) (a : Pixel_spec.field list) (o : int list) : {u : unit | Whole_laws.right b a o = right b a o} = Whole_laws.right_def b a o; right_def b a o
let (everything @ total) (s : string) (one : {a : int iarray | Iarray.length a = 45_002}) (two : {a : int iarray | Iarray.length a = 65_538}) :
    {o : int list | right (Vox_string_view.contents s) (Answer_spec.fields (Vox_string_view.contents s)) o} =
  ghost_ (Whole_laws.fields_for_def (Vox_string_view.contents s));
  match Program.plan s with
  | Program.Text o -> ghost_ (Whole_laws.text_told (Vox_string_view.contents s) o; same_right (Vox_string_view.contents s) (Answer_spec.fields (Vox_string_view.contents s)) o); o
  | Program.Map j -> let rest = asked s j (Aspect_code.tables_for j one two) (Aspect_code.first s j) in let o = Answer_spec.append (Program.front ()) rest in ghost_ (Whole_laws.map_told (Vox_string_view.contents s) j rest o; same_right (Vox_string_view.contents s) (Answer_spec.fields (Vox_string_view.contents s)) o); o
let (no_other @ total) (aspect_one : ((x : Bigint.t) -> (y : Bigint.t) -> (a : {a : Bigint.t | Bounds_spec.aspect_is a x y}) -> (c : {c : Bigint.t | Bounds_spec.aspect_is c x y}) -> {u : unit | a = c}) @ total)
    (b : char iarray) (a : Pixel_spec.field list) (o : {o : int list | right b a o}) (c : Pixel_spec.field list) (z : {z : int list | right b c z}) : {u : unit | o === z} = same_right b a o; same_right b c z; Whole_laws.only_one aspect_one b a o c z
END
voxc=$native/areas/voxc; cmx=(); own=(); shared=(); strict="-O3 -w +228-222-226 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) and names that only a proof uses (226) are no mistake.
for m in $(cat sites/order.txt); do
  b=${m##*/}; cmx+=($b.cmx)
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    */*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp sites/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
# The second statement has to compile where the definition is not: here number_spec.ml has the byte at a place and the count alone, pixel_spec.ml the type
# of a field alone, and of the other files there are the array library, code_of and the bounds.
alone=$out/alone; rm -rf "$alone"; mkdir "$alone"
for m in vox_sequence vox_int_sequence vox_iarray vox_string_view borrow_iarray real_spec walk_spec maps_spec ground_spec bounds_spec; do cp $out/$m.cmi $out/$m.cmx $out/$m.o "$alone/"; done
grep -E '^(type bytes|let\[@def\] (at|count)) ' sites/number_spec.ml > "$alone/number_spec.ml"; grep '^type field ' sites/pixel_spec.ml > "$alone/pixel_spec.ml"
cat "$alone/number_spec.ml" "$alone/pixel_spec.ml"
(cd "$alone"; $voxc $strict -c number_spec.ml; $voxc $strict -c pixel_spec.ml
 for m in names_plain plain codes_plain text_plain aspect_plain; do cp $out/$m.ml .; $voxc $strict -c $m.ml || { echo "the second statement uses more than it may: $m.ml"; exit 1; }; done)
rm -rf "$alone"
cp sites/run.ml $out/; cd $out; $voxc $strict -c contract.ml
# Every function is total, also one that nothing uses, and no module has the name of a file.
"$python" -I $native/sites/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and the tests did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o sites
for t in examples effects runner_test; do "$python" -I $native/sites/$t.py $out/sites; done
finish
