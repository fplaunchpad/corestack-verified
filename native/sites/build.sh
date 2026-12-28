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
# The standard library and the runtime that the compiler reads and links: one sum for the names and bytes of the compiled files.
where=$("$VOX" -where || true); sum=$(LC_ALL=C; cd "$where" 2>/dev/null && shasum -a 256 *.cmi *.cmx *.cmxa *.a *.o | shasum -a 256 | cut -d ' ' -f 1 || true); echo "$where $sum"
[ "$sum" = c38632be59af847452c7c7cedf23eb3e6e29a91e0ffbed0e797a81aa543699bd ] || other="$other $where $sum"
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
# of Lean, a statement of lean/Asked.lean, as an argument. [right] is the second statement, and the laws in front say what its words mean: the names, the tables, the limits,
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
(* {1 The other words of the second statement}  Each equation has full names, so it also says of which function a word speaks in its own file. *)
(* A byte is that of the file, and a number is its eight bytes, the lowest first and with the sign in the last. *)
let (each_byte @ total) (b : char iarray) (i : {i : int | 0 <= i && i < Iarray.length b}) : {u : unit | Number_spec.at b i = (let v = Maps_spec.code_of (Iarray.Refined.get b i) in if 0 <= v && v < 256 then v else 0)} = Number_spec.at_def b i; Vox_iarray.at_get b i
let (no_byte @ total) (b : char iarray) (i : {i : int | i < 0 || Iarray.length b <= i}) : {u : unit | Number_spec.at b i = -1} = Number_spec.at_def b i; Vox_iarray.at_outside b i
let (how_many_numbers @ total) (b : char iarray) : {u : unit | let n = Number_spec.count b in 8 * n <= Iarray.length b && Iarray.length b <= 8 * n + 7} = Number_spec.count_def b
let (eight_bytes @ total) (a7 : Bigint.t) (a6 : int) (a5 : int) (a4 : int) (a3 : int) (a2 : int) (a1 : int) (a0 : int) : {u : unit |
    Plain.longer (Plain.longer (Plain.longer (Plain.longer (Plain.longer (Plain.longer (Plain.longer a7 a6) a5) a4) a3) a2) a1) a0 =
    Bigint.add (Bigint.mul 72_057_594_037_927_936Z a7) (Bigint.add (Bigint.mul 281_474_976_710_656Z (Bigint.of_int a6)) (Bigint.add (Bigint.mul 1_099_511_627_776Z (Bigint.of_int a5)) (Bigint.add (Bigint.mul 4_294_967_296Z (Bigint.of_int a4))
      (Bigint.add (Bigint.mul 16_777_216Z (Bigint.of_int a3)) (Bigint.add (Bigint.mul 65_536Z (Bigint.of_int a2)) (Bigint.add (Bigint.mul 256Z (Bigint.of_int a1)) (Bigint.of_int a0)))))))} =
  let v6 = Plain.longer a7 a6 in let v5 = Plain.longer v6 a5 in let v4 = Plain.longer v5 a4 in let v3 = Plain.longer v4 a3 in let v2 = Plain.longer v3 a2 in let v1 = Plain.longer v2 a1 in
  Plain.longer_def a7 a6; Plain.longer_def v6 a5; Plain.longer_def v5 a4; Plain.longer_def v4 a3; Plain.longer_def v3 a2; Plain.longer_def v2 a1; Plain.longer_def v1 a0
let (the_numbers @ total) (b : char iarray) (k : int) : {u : unit | let at (i : int) = Number_spec.at b (8 * k + i) in Plain.whole b k = Plain.longer (Plain.longer (Plain.longer (Plain.longer (Plain.longer (Plain.longer (Plain.longer
    (Bigint.of_int (if at 7 <= 127 then at 7 else at 7 - 256)) (at 6)) (at 5)) (at 4)) (at 3)) (at 2)) (at 1)) (at 0)} = Plain.whole_def b k
let (small_numbers @ total) (n : int) : {u : unit | Plain.as_int (Bigint.of_int n) = n} = Plain.as_int_def (Bigint.of_int n)
let (large_numbers @ total) (v : Bigint.t) : {u : unit | Plain.as_int v = (match Bigint.to_int_opt v with Some n -> n | None -> 0)} = Plain.as_int_def v
(* Where the maps stand: behind the question, its choices and the sizes, one behind the other up to the end, each with its values and then its weights. *)
let (the_question @ total) (b : char iarray) (n : Bigint.t) : {u : unit | Plain.asks b n = (1 <= Number_spec.count b && Plain.whole b 0 = n)} = Plain.asks_def b n
let (choices_and_maps @ total) (b : char iarray) : {u : unit | let q = Plain.asks b in Plain.choices b = (if q 1Z then 2 else if q 2Z then 3 else if q 3Z then 2 else if q 5Z then 1 else 0)
    && Plain.how_many b = (if q 3Z then 12 else if q 4Z then 5 else if q 5Z then 22 else 1) && Plain.has_weights b = (not (q 3Z) && not (q 4Z))} = Plain.choices_def b; Plain.how_many_def b; Plain.has_weights_def b
let (places_of_maps @ total) (b : char iarray) (k : int) (i : int) : {u : unit | let start = Plain.begins b k in Plain.size_at b k = Plain.whole b (1 + Plain.choices b + k) && Plain.pixels b k = Plain.as_int (Plain.size_at b k)
    && start = Plain.as_int (Bigint.sub (Bigint.of_int (Number_spec.count b)) (Plain.behind b k)) && Plain.value_at b k i = Plain.whole b (start + i)
    && Plain.weight_at b k i = (if Plain.has_weights b then Plain.whole b (start + Plain.pixels b k + i) else 1Z)} =
  Plain.size_at_def b k; Plain.pixels_def b k; Plain.begins_def b k; Plain.value_at_def b k i; Plain.weight_at_def b k i
let (numbers_behind @ total) (b : char iarray) (k : int) : {u : unit | Plain.behind b k = (if k < 0 || Plain.how_many b <= k then 0Z else Bigint.add (Bigint.mul (if Plain.has_weights b then 2Z else 1Z) (Plain.size_at b k)) (Plain.behind b (k + 1)))} = Plain.behind_def b k
(* A pixel counts unless it has the missing mark, or a 0 where that says that there is none, or a code outside a table that has to have it. *)
let (which_pixels_count @ total) (b : char iarray) (k : int) (i : int) : {u : unit | let v = Plain.value_at b k i in Plain.counts b k i =
    (v <> -1_000_000_000_000_000_000Z && (Plain.zero_counts b k || v <> 0Z) && (Plain.table_at b k = 0 || not (Plain.only_listed b) || Names_plain.has_code (Plain.table_at b k) v))} = Plain.counts_def b k i; Plain.no_value_def ()
let (choices_of_one_map @ total) (b : {b : char iarray | Plain.asks b 1Z || Plain.asks b 2Z || Plain.asks b 4Z}) (k : int) : {u : unit | Plain.table_at b k = (if Plain.asks b 2Z then Plain.as_int (Plain.whole b 2) else 0)
    && Plain.zero_counts b k = (Plain.asks b 4Z || Plain.whole b 1 = 0Z) && Plain.only_listed b = (not (Plain.asks b 2Z) || Plain.whole b 3 = 0Z)} =
  Plain.asks_def b 1Z; Plain.asks_def b 2Z; Plain.asks_def b 3Z; Plain.asks_def b 4Z; Plain.asks_def b 5Z; Plain.table_at_def b k; Plain.zero_counts_def b k; Plain.only_listed_def b
let (sums @ total) (b : char iarray) (k : int) (p : Plain.part) (i : int) : {u : unit | Plain.of_map b k p = Plain.total b k p (Plain.pixels b k) && Plain.total b k p i = (if i <= 0 then 0Z else Bigint.add (Plain.adds b k p (i - 1)) (Plain.total b k p (i - 1)))} =
  Plain.of_map_def b k p; Plain.total_def b k p i
let (compared @ total) (b : char iarray) (k : int) (i : int) (u : Bigint.t) : {u_ : unit | let v = Plain.value_at b k i in let on = Plain.counts b k i in Plain.adds b k (Plain.Below u) i = (if on && Bigint.( < ) v u then 1Z else 0Z)
    && Plain.adds b k (Plain.Up_to u) i = (if on && Bigint.( <= ) v u then 1Z else 0Z) && Plain.adds b k (Plain.With u) i = (if on && v = u then Plain.weight_at b k i else 0Z)} =
  Plain.adds_def b k (Plain.Below u) i; Plain.adds_def b k (Plain.Up_to u) i; Plain.adds_def b k (Plain.With u) i
(* The figures. Of the pixels with more than [q] values at most as large as theirs, [ranked] is the smallest value. *)
let (ranked_from @ total) (b : char iarray) (k : int) (q : Bigint.t) (i : int) : {u : unit | Plain.ranked b k q i === (if i <= 0 then None else
    let v = Plain.value_at b k (i - 1) in if not (Plain.counts b k (i - 1) && Bigint.( < ) q (Plain.of_map b k (Plain.Up_to v))) then Plain.ranked b k q (i - 1)
      else match Plain.ranked b k q (i - 1) with None -> Some v | Some u -> Some (if Bigint.( < ) v u then v else u))} = Plain.ranked_def b k q i
let (without_a_figure @ total) (b : char iarray) (k : int) (f : Pixel_spec.field) (v : Bigint.t) : {u : unit | Plain.is_nothing f = (f === Pixel_spec.Nothing) && Plain.is_number f v = (f === Pixel_spec.Number v)
    && (Plain.pixels b k <> 0 || Plain.share_says b k f = (f === Pixel_spec.Nothing)) && (Plain.of_map b k Plain.Tally <> 0Z || Plain.mean_says b k f = (f === Pixel_spec.Nothing))} =
  Plain.is_nothing_def f; Plain.is_number_def f v; Plain.share_says_def b k f; Plain.mean_says_def b k f
let (a_rounded_field @ total) (f : Pixel_spec.field) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain.rounded f x y = (match f with Pixel_spec.Number m -> Plain.is_nearest x y m | _ -> false)} = Plain.rounded_def f x y
let (smallest_and_percentile @ total) (b : char iarray) (k : int) (d : Bigint.t) (p : Bigint.t) (f : Pixel_spec.field) : {u : unit |
    Plain.smallest_says b k d f = (match Plain.ranked b k 0Z (Plain.pixels b k) with None -> Plain.is_nothing f | Some v -> Plain.rounded f v d)
    && Plain.percent_says b k p f = (let m = Plain.of_map b k Plain.Tally in if m = 0Z then Plain.is_nothing f else
      let place = Bigint.mul p (Bigint.sub m 1Z) in let q = Bigint.div place 100Z in let r = Bigint.sub place (Bigint.mul 100Z q) in
      match Plain.ranked b k q (Plain.pixels b k), Plain.ranked b k (if r = 0Z then q else Bigint.add q 1Z) (Plain.pixels b k) with
      | Some v, Some w -> Plain.rounded f (Bigint.add (Bigint.mul (Bigint.sub 100Z r) v) (Bigint.mul r w)) 10_000Z | _ -> false)} = Plain.smallest_says_def b k d f; Plain.percent_says_def b k p f
let (what_the_class_says @ total) (b : char iarray) (k : int) (how : Plain.spoken) (f : Pixel_spec.field) (i : int) : {u : unit |
    Plain.class_says b k how f = (match Plain.leading b k (Plain.pixels b k) with None -> Plain.is_nothing f | Some c -> let t = Plain.table_at b k in if not (Names_plain.has_code t c) then Plain.is_nothing f else
      match how with Plain.As_code -> Plain.is_number f c | Plain.As_water -> Plain.is_number f (Names_plain.water_of c) | Plain.As_name -> (match f with Pixel_spec.Word w -> Names_plain.same_text w (Names_plain.code_name t c) | _ -> false))
    && Plain.way_says b k f = (match Plain.leading b k (Plain.pixels b k) with Some c -> Plain.is_number f c | None -> if not (Plain.some_flat b k (Plain.pixels b k)) then Plain.is_nothing f else
      match f with Pixel_spec.Word w -> Names_plain.same_text w (Names_plain.flat_word ()) | _ -> false)
    && Plain.some_flat b k i = (0 < i && (Plain.value_at b k (i - 1) = 1_000_000_000_000_000_000Z || Plain.some_flat b k (i - 1)))} =
  Plain.class_says_def b k how f; Plain.way_says_def b k f; Plain.some_flat_def b k i; Plain.flat_mark_def ()
let rec (texts_are_the_same @ total) (v : int list) (w : int list) : {u : unit | Names_plain.same_text v w = (v === w)} = Names_plain.same_text_def v w; match v with [] -> () | _ :: v -> (match w with [] -> () | _ :: w -> texts_are_the_same v w)
(* The fields behind the 0, map after map, and nothing behind the last. *)
let (list_of_percentiles @ total) (b : char iarray) (k : int) (l : Bigint.t list) (a : Pixel_spec.field list) : {u : unit | Plain.percents_say b k l a ===
    (match l with [] -> Some a | p :: l -> (match a with [] -> None | f :: a -> if Plain.percent_says b k p f then Plain.percents_say b k l a else None))} = Plain.percents_say_def b k l a
let (fields_of_the_others @ total) (b : {b : char iarray | not (Plain.asks b 1Z || Plain.asks b 4Z)}) (k : int) (f : Pixel_spec.field) (rest : Pixel_spec.field list) : {u : unit | let t = Plain.table_at b k in Plain.map_says b k (f :: rest) ===
    (if Plain.asks b 2Z then (if Plain.class_says b k Plain.As_code f then Some rest else None) else if t = 7 then (if Plain.way_says b k f then Some rest else None) else if t = 3 then (if Plain.class_says b k Plain.As_water f then Some rest else None)
     else if t <> 0 then (if Plain.class_says b k Plain.As_name f then Some rest else None) else if Plain.asks b 3Z then (if Plain.mean_says b k f then Some rest else None)
     else if 19 <= k then (if Plain.smallest_says b k 1_000Z f then Some rest else None) else match rest with s :: rest when Plain.mean_says b k f && Plain.share_says b k s -> Some rest | _ -> None)} = Plain.map_says_def b k (f :: rest)
let (the_maps_in_turn @ total) (b : char iarray) (k : int) (a : Pixel_spec.field list) : {u : unit | Plain.maps_say b k a =
    (if k < 0 || Plain.how_many b <= k then a === [] else match Plain.map_says b k a with Some rest -> Plain.maps_say b (k + 1) rest | None -> false)} = Plain.maps_say_def b k a
let (the_first_field @ total) (b : char iarray) (f : Pixel_spec.field) (rest : Pixel_spec.field list) : {u : unit | not (Plain.pixels_say b []) && Plain.pixels_say b (f :: rest) =
    (f === Pixel_spec.Number (Plain.reason b) && (if Plain.reason b = 0Z then Plain.maps_say b 0 rest else rest === []))} = Plain.pixels_say_def b []; Plain.pixels_say_def b (f :: rest); Plain.is_number_def f (Plain.reason b)
(* Reason 1, and that a reason is looked for in all maps. *)
let (limits_of_choices @ total) (b : char iarray) : {u : unit | let c k n = Bigint.( <= ) 0Z (Plain.whole b k) && Bigint.( <= ) (Plain.whole b k) n in
    Plain.bad_choice b = (if Plain.asks b 1Z then not (c 1 1Z) else if Plain.asks b 2Z then not (c 1 1Z && c 2 6Z && c 3 1Z && Plain.whole b 2 <> 0Z) else if Plain.asks b 3Z then not (c 1 2Z && c 2 1Z) else Plain.asks b 5Z && not (c 1 2Z))
    && Plain.unread b = (Number_spec.count b < 1 || Bigint.( < ) (Plain.whole b 0) 1Z || Bigint.( < ) 5Z (Plain.whole b 0) || Number_spec.count b < 1 + Plain.choices b + Plain.how_many b || Plain.bad_choice b || Plain.some_negative b (Plain.how_many b))} =
  Plain.bad_choice_def b; Plain.unread_def b
let (every_map @ total) (b : char iarray) (w : bool) (k : int) : {u : unit | Plain.some_map b w k = (0 < k && (Plain.some_wrong b (k - 1) w (Plain.pixels b (k - 1)) || Plain.some_map b w (k - 1)))} = Plain.some_map_def b w k
(* Section 7. The text has [letters b] characters behind the [spelled b] of the variable. A name begins at a character that is no comma and no blank, with
   only blanks between it and the comma before it or the front, and ends where only blanks are left before the next comma or the end. *)
let (places_in_the_text @ total) (b : char iarray) (i : int) : {u : unit | Codes_plain.spelled b = Plain.as_int (Plain.whole b 2) && Codes_plain.letters b = Plain.as_int (Plain.whole b 3) && Codes_plain.letter b i = Plain.whole b (4 + Codes_plain.spelled b + i)} =
  Codes_plain.spelled_def b; Codes_plain.letters_def b; Codes_plain.letter_def b i
let (where_names_stand @ total) (b : char iarray) (i : int) : {u : unit |
    Codes_plain.fresh b i = (i <= 0 || Codes_plain.is_comma b (i - 1) || (Codes_plain.is_blank b (i - 1) && Codes_plain.fresh b (i - 1)))
    && Codes_plain.over b i = (i < 0 || Codes_plain.letters b <= i || Codes_plain.is_comma b i || (Codes_plain.is_blank b i && Codes_plain.over b (i + 1)))
    && Codes_plain.a_name b i = (not (Codes_plain.is_comma b i || Codes_plain.is_blank b i) && Codes_plain.fresh b i)
    && Codes_plain.no_name b i = (i < 0 || Codes_plain.letters b <= i || (not (Codes_plain.a_name b i) && Codes_plain.no_name b (i + 1)))} =
  Codes_plain.fresh_def b i; Codes_plain.over_def b i; Codes_plain.a_name_def b i; Codes_plain.no_name_def b i
let (which_name_stands @ total) (b : char iarray) (i : int) (c : int) (w : int list) (t : int) (v : Bigint.t) (j : int) : {u : unit |
    Codes_plain.word_at b i [] = Codes_plain.over b i && Codes_plain.word_at b i (c :: w) = (i < Codes_plain.letters b && Codes_plain.letter b i = Bigint.of_int c && Codes_plain.word_at b (i + 1) w)
    && Codes_plain.code_at b t i v = (Names_plain.has_code t v && (if t = 8 then Codes_plain.land_at b i v 1 else Codes_plain.word_at b i (Names_plain.code_name t v)))
    && Codes_plain.land_at b i v j = (1 <= j && j <= 7 && ((Names_plain.land_code (Bigint.of_int j) v && Codes_plain.word_at b i (Names_plain.land_name (Bigint.of_int j))) || Codes_plain.land_at b i v (j + 1)))
    && Codes_plain.known_at b t i j = (0 <= j && j <= 13 && (Codes_plain.known_at b t i (j + 1) || (if t = 8 then 1 <= j && j <= 7 && Codes_plain.word_at b i (Names_plain.land_name (Bigint.of_int j))
      else Names_plain.has_code t (Bigint.of_int j) && Codes_plain.word_at b i (Names_plain.code_name t (Bigint.of_int j)))))} =
  Codes_plain.word_at_def b i []; Codes_plain.word_at_def b i (c :: w); Codes_plain.code_at_def b t i v; Codes_plain.land_at_def b i v j; Codes_plain.known_at_def b t i j
let (names_from_here_on @ total) (b : char iarray) (t : int) (i : {i : int | 0 <= i}) (k : Bigint.t) (v : Bigint.t) : {u : unit | let on = i < Codes_plain.letters b in let name = Codes_plain.a_name b i in
    Codes_plain.stranger b t i k = (if not on then 0Z else if name && not (Codes_plain.known_at b t i 0) then Bigint.add k 1Z else Codes_plain.stranger b t (i + 1) (if name then Bigint.add k 1Z else k))
    && Codes_plain.has_mark b t i v = (on && ((name && Codes_plain.code_at b t i v) || Codes_plain.has_mark b t (i + 1) v))} = Codes_plain.stranger_def b t i k; Codes_plain.has_mark_def b t i v
let (which_variable @ total) (b : char iarray) (i : int) (w : int list) (c : int) : {u : unit | let is w = Codes_plain.variable_from b 0 w in
    Codes_plain.variable_from b i [] = (i = Codes_plain.spelled b) && Codes_plain.variable_from b i (c :: w) = (i < Codes_plain.spelled b && Plain.whole b (4 + i) = Bigint.of_int c && Codes_plain.variable_from b (i + 1) w)
    && Codes_plain.its_table b = (if is (Names_plain.topsoil_word ()) then 1 else if is (Names_plain.subsoil_word ()) then 2 else if is (Names_plain.water_word ()) then 3 else if is (Names_plain.drainage_word ()) then 4 + Plain.as_int (Plain.whole b 1)
      else if is (Names_plain.aspect_word ()) then 7 else if is (Names_plain.land_word ()) then 8 else 0)} = Codes_plain.variable_from_def b i []; Codes_plain.variable_from_def b i (c :: w); Codes_plain.its_table_def b
let (the_marks @ total) (b : char iarray) (t : int) (c : {c : int | 0 <= c && c <= 14}) (a : Pixel_spec.field list) : {u : unit | let v = Bigint.of_int c in Codes_plain.flags_say b t c a = (if c = 14 then a === [] else if not (Names_plain.has_code t v) then Codes_plain.flags_say b t (c + 1) a
    else match a with Pixel_spec.Pair (x, y) :: later -> x = v && y = (if Codes_plain.has_mark b t 0 v then 1Z else 0Z) && Codes_plain.flags_say b t (c + 1) later | _ -> false)} = Codes_plain.flags_say_def b t c a
let (marks_behind_the_0 @ total) (b : char iarray) (later : {l : Pixel_spec.field list | Codes_plain.codes_say b (Pixel_spec.Number 0Z :: l)}) : {u : unit | Codes_plain.flags_say b (Codes_plain.its_table b) 0 later} =
  let a = Pixel_spec.Number 0Z :: later in Codes_plain.codes_say_def b a; Codes_plain.alone_def a 1Z; Codes_plain.alone_def a 30Z; Codes_plain.alone_def a 2Z; Codes_plain.alone_def a 31Z; Codes_plain.alone_def a 32Z
(* The text of an answer, in the digits 48 to 57: a line for each field, with 10 at its end. 45 is the minus, and 32 the blank between two numbers. *)
let (reading_digits @ total) (v : Bigint.t) (sofar : Bigint.t) (c : int) (o : int list) : {u : unit | let digit = 48 <= c && c <= 57 in Text_plain.is_digit c = digit && Text_plain.eats v sofar [] === (if sofar = v then Some [] else None)
    && Text_plain.eats v sofar (c :: o) === (if digit then Text_plain.eats v (Bigint.add (Bigint.mul 10Z sofar) (Bigint.of_int (c - 48))) o else if sofar = v then Some (c :: o) else None)
    && Text_plain.unsigned v [] === None && Text_plain.unsigned v (c :: o) === (if c = 48 then (if v = 0Z then Some o else None) else if digit then Text_plain.eats v (Bigint.of_int (c - 48)) o else None)
    && Text_plain.signed v [] === None && Text_plain.signed v (c :: o) === (if Bigint.( < ) v 0Z then (if c = 45 then Text_plain.unsigned (Bigint.neg v) o else None) else if c = 45 then None else Text_plain.unsigned v (c :: o))} =
  Text_plain.is_digit_def c; Text_plain.is_digit_def 48; Text_plain.eats_def v sofar []; Text_plain.eats_def v sofar (c :: o); Text_plain.unsigned_def v []; Text_plain.unsigned_def v (c :: o); Text_plain.signed_def v []; Text_plain.signed_def v (c :: o)
let (reading_a_sign @ total) (c : int) (d : int) (w : int list) (o : int list) : {u : unit | Text_plain.behind c None === None && Text_plain.behind c (Some []) === None && Text_plain.behind c (Some (d :: o)) === (if d = c then Some o else None)
    && Text_plain.spelled [] o === Some o && Text_plain.spelled (c :: w) [] === None && Text_plain.spelled (c :: w) (d :: o) === (if d = c then Text_plain.spelled w o else None)} =
  Text_plain.behind_def c None; Text_plain.behind_def c (Some []); Text_plain.behind_def c (Some (d :: o)); Text_plain.spelled_def [] o; Text_plain.spelled_def (c :: w) []; Text_plain.spelled_def (c :: w) (d :: o)
let (reading_a_line @ total) (v : Bigint.t) (x : Bigint.t) (w : int list) (o : int list) : {u : unit | Text_plain.line_of (Pixel_spec.Number v) o === Text_plain.behind 10 (Text_plain.signed v o) && Text_plain.line_of (Pixel_spec.Word w) o === Text_plain.behind 10 (Text_plain.spelled w o)
    && Text_plain.line_of Pixel_spec.Nothing o === Text_plain.behind 10 (Text_plain.behind 45 (Some o))
    && Text_plain.line_of (Pixel_spec.Pair (v, x)) o === Text_plain.behind 10 (match Text_plain.behind 32 (Text_plain.signed v o) with None -> None | Some o -> Text_plain.signed x o)} =
  Text_plain.line_of_def (Pixel_spec.Number v) o; Text_plain.line_of_def (Pixel_spec.Word w) o; Text_plain.line_of_def Pixel_spec.Nothing o; Text_plain.line_of_def (Pixel_spec.Pair (v, x)) o
let (reading_all_lines @ total) (f : Pixel_spec.field) (a : Pixel_spec.field list) (o : int list) : {u : unit | Text_plain.shows [] o = (o === []) && Text_plain.shows (f :: a) o = (match Text_plain.line_of f o with None -> false | Some later -> Text_plain.shows a later)} =
  Text_plain.shows_def [] o; Text_plain.shows_def (f :: a) o
(* Section 2. The heights are the last numbers of the file, row after row. *)
let (places_of_heights @ total) (b : char iarray) (r : int) (c : int) : {u : unit | let h = Plain.whole b 1 in let w = Plain.whole b 2 in
    Aspect_plain.level b r c = Plain.whole b (Plain.as_int (Bigint.add (Bigint.sub (Bigint.of_int (Number_spec.count b)) (Bigint.mul (Bigint.sub h (Bigint.of_int r)) w)) (Bigint.of_int c)))
    && Aspect_plain.stands b r c = (0 <= r && 0 <= c && Bigint.( < ) (Bigint.of_int r) h && Bigint.( < ) (Bigint.of_int c) w && Aspect_plain.level b r c <> -1_000_000_000_000_000_000Z)} =
  Aspect_plain.level_def b r c; Aspect_plain.stands_def b r c; Aspect_plain.high_def b; Aspect_plain.wide_def b; Plain.no_value_def ()
(* The two falls for the same distance, by which the sector and the aspect are looked for, and the bytes of the aspect. *)
let (a_pixel_with_a_direction @ total) (b : char iarray) (r : int) (c : {c : int | not (Aspect_plain.no_way b r c) && not (Bigint.equal (Aspect_plain.fall_east b r c) 0Z && Bigint.equal (Aspect_plain.fall_north b r c) 0Z)})
    (k : int) (e : int) (a0 : int) (a1 : int) (a2 : int) (a3 : int) : {u : unit | let x = Aspect_plain.to_east b r c in let y = Aspect_plain.to_north b r c in let byte v = 0 <= v && v <= 255 in
    let a = Bigint.add (Bigint.of_int a0) (Bigint.add (Bigint.mul 256Z (Bigint.of_int a1)) (Bigint.add (Bigint.mul 65_536Z (Bigint.of_int a2)) (Bigint.mul 16_777_216Z (Bigint.of_int a3)))) in
    x = Bigint.mul (Aspect_plain.fall_east b r c) (Aspect_plain.way_north b r c) && y = Bigint.mul (Aspect_plain.fall_north b r c) (Aspect_plain.way_east b r c)
    && Aspect_plain.pixel_says b r c k e a0 a1 a2 a3 = (byte a0 && byte a1 && byte a2 && byte a3 && Aspect_plain.in_sector k x y && Bounds_spec.aspect_is a x y && e = (if Bounds_spec.aspect_sure a x y then 1 else 0))} =
  Aspect_plain.pixel_says_def b r c k e a0 a1 a2 a3; Aspect_plain.level_ground_def b r c; Aspect_plain.to_east_def b r c; Aspect_plain.to_north_def b r c; Aspect_plain.four_bytes_def a0 a1 a2 a3;
  Aspect_plain.is_byte_def a0; Aspect_plain.is_byte_def a1; Aspect_plain.is_byte_def a2; Aspect_plain.is_byte_def a3
(* [k] is a sector for each direction less than 22.5 degrees from its middle: go is the part of the direction along the middle, and off the part beside it. *)
let (width_of_a_sector @ total) (go : Bigint.t) (off : Bigint.t) : {u : unit | Aspect_plain.near_middle go off = (Bigint.( < ) 0Z go && Bigint.( < ) (Bigint.mul (Bigint.add go off) (Bigint.add go off)) (Bigint.mul 2Z (Bigint.mul go go)))} = Aspect_plain.near_middle_def go off
let (middle_of_a_sector @ total) (k : {k : int | 0 <= k && k <= 7}) (x : Bigint.t) (y : Bigint.t) : {u : unit |
    let e = (if k = 0 || k = 4 then 0Z else if k <= 3 then 1Z else -1Z) in let n = (if k = 2 || k = 6 then 0Z else if k <= 1 || k = 7 then 1Z else -1Z) in
    let off = Bigint.sub (Bigint.mul n x) (Bigint.mul e y) in Aspect_plain.in_sector k x y = Aspect_plain.near_middle (Bigint.add (Bigint.mul e x) (Bigint.mul n y)) (if Bigint.( < ) off 0Z then Bigint.neg off else off)} =
  Aspect_plain.in_sector_def k x y; Aspect_plain.east_of_def k; Aspect_plain.north_of_def k
let (pixels_in_turn @ total) (b : char iarray) (r : int) (c : int) (k : int) (e : int) (a0 : int) (a1 : int) (a2 : int) (a3 : int) (later : int list) : {u : unit | let h = Plain.whole b 1 in
    Aspect_plain.rows_say b r c [] = (Bigint.of_int r = h && c = 0)
    && Aspect_plain.rows_say b r c (k :: e :: a0 :: a1 :: a2 :: a3 :: later) = (0 <= r && Bigint.( < ) (Bigint.of_int r) h && Aspect_plain.pixel_says b r c k e a0 a1 a2 a3
      && (if Bigint.of_int (c + 1) = Plain.whole b 2 then Aspect_plain.rows_say b (r + 1) 0 later else Aspect_plain.rows_say b r (c + 1) later))} =
  Aspect_plain.rows_say_def b r c []; Aspect_plain.rows_say_def b r c (k :: e :: a0 :: a1 :: a2 :: a3 :: later); Aspect_plain.high_def b; Aspect_plain.wide_def b
let (the_map_or_a_reason @ total) (b : char iarray) (o : int list) : {u : unit | let why = Aspect_plain.map_reason b in Aspect_plain.aspect_says b o =
    (if why <> 0Z then Text_plain.shows [ Pixel_spec.Number why ] o else match o with 48 :: 10 :: later -> Aspect_plain.rows_say b 0 0 later | _ -> false)} = Aspect_plain.aspect_says_def b o
(* A type could carry a condition too, and then a statement would be about the few values that it leaves. Each type of the second statement can be made from
   any parts, and has no other forms than these. *)
let (any_file @ total) (b : char iarray) : Number_spec.bytes = b
let (any_fields @ total) (v : Bigint.t) (x : Bigint.t) (w : int list) : Pixel_spec.field list = [ Pixel_spec.Nothing; Pixel_spec.Number v; Pixel_spec.Word w; Pixel_spec.Pair (v, x) ]
let (forms_of_fields @ total) (f : Pixel_spec.field) : int = match f with Pixel_spec.Nothing -> 0 | Pixel_spec.Number _ -> 1 | Pixel_spec.Word _ -> 2 | Pixel_spec.Pair (_, _) -> 3
let (any_parts @ total) (v : Bigint.t) : Plain.part list = [ Plain.Tally; Plain.Everything; Plain.Counted; Plain.Product; Plain.Below v; Plain.Up_to v; Plain.With v ]
let (forms_of_parts @ total) (p : Plain.part) : int = match p with Plain.Tally -> 0 | Plain.Everything -> 1 | Plain.Counted -> 2 | Plain.Product -> 3 | Plain.Below _ -> 4 | Plain.Up_to _ -> 5 | Plain.With _ -> 6
let (forms_of_speaking @ total) (h : Plain.spoken) : int = match h with Plain.As_code -> 0 | Plain.As_name -> 1 | Plain.As_water -> 2
(* {1 The program} *)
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
# Each word of the second statement has its equation in the contract, in front of the theorems about the program: a word without one could change unseen.
for m in names_plain plain codes_plain text_plain aspect_plain; do for w in $(sed -nE 's/^let\[@def\] (rec )?([a-z_0-9]+) .*/\2/p' $m.ml); do
  sed '/{1 The program}/,$d' contract.ml | grep -qE "[^A-Za-z_]$(tr a-z A-Z <<< ${m:0:1})${m:1}\.${w}_def " || { echo "no equation in the contract for $m.$w"; exit 1; }; done; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no name of the second statement has two meanings.
"$python" -I $native/sites/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and the tests did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o sites
for t in examples effects runner_test; do "$python" -I $native/sites/$t.py $out/sites; done
finish
