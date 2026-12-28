#!/bin/bash -p
# Checks everything, links the runner to native/build/farm_water/farm_water, and tests it. order.txt has the files in their order: vox/ is the array
# library of Vox, zones/ is native/zones, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no words. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. Its PATH has the folders of the system and, as the last, that of z3. [-p] keeps bash from reading BASH_ENV and from taking functions out of the
# settings.
[ $# = 0 ] || { echo "build.sh takes no words"; exit 1; }
case "$HOME$TMPDIR$PATH$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
z3=$(command -v z3 || echo /usr/bin/z3); path="/usr/bin:/bin:/usr/sbin:/sbin:$(/usr/bin/dirname "$z3")"
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ "$PATH" != "$path" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH="$path" VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0"
fi
set -e; cd "$(dirname "$0")/.."; mkdir -p build/farm_water; native=$PWD; out=$native/build/farm_water; vox=$native/../.tools/vox
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
while IFS= read -r line; do known=${line%% *}; file=${line#* }
  sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); echo "$file $sum"; [ "$sum" = "$known" ] || other="$other $file $sum"
done <<END
9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0 $VOX
3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f $native/areas/voxc
537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7 $(command -v z3 || echo z3)
END
# The interpreter of trusted.py, marks.py and the tests is the one at this place. It has no checksum, as it is made of many files.
python=/opt/homebrew/bin/python3; [ -z "$PYTHON" ] || [ "$PYTHON" = $python ] || { python=$PYTHON; other="$other python $PYTHON"; }
echo "$python $("$python" -I --version)"
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler, solver or interpreter:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0; }
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec rule_spec question_spec text_spec scan program text_laws plain place_laws refusal_laws month_laws index_laws drought_laws whole_laws unique_laws same_laws order_laws mosaic_spec mosaic mosaic_plain mosaic_laws mosaic_unique"
[ "$(tr '\n' ' ' < farm_water/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/farm_water/'; grep '^zones/' farm_water/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' farm_water/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# A compiled file from another build could stand for one that is gone.
rm -f build/farm_water/*.ml build/farm_water/*.mli build/farm_water/*.cm* build/farm_water/*.o build/farm_water/farm_water
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every file of questions the lines that the
# program gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the
# input in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. For every file of maps the
# program gives the reason or the records of the definition, this is right by the second statement for the bytes of the file, and nothing else is.
# The answer is the same for two lines that differ only in the order of their years, and the types of section 6 with [worst] add up to section 5.
# Nothing is opened and each name is in full, so that nothing in the other files can stand for something else here.
cat > build/farm_water/contract.ml <<'END'
let rec (given @ total) (s : string) (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p.Program.from} @ unique) :
    {r : Text_spec.text list | r === Text_spec.answers (Text_spec.lines_from (Vox_string_view.contents s) p.Program.from)} =
  match Program.next s p with Program.Done -> [] | Program.Line (t, later) -> let more = given s later in t :: more
[@@decreases Stdlib.( - ) (Vox_string_view.length s) p.Program.from]
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in r === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l r} =
  let r = given s (Program.first s) in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Whole_laws.all_says_def b (Text_spec.lines_from b 0) e; Text_spec.output_def b); r
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) : {u : unit | x === y} = Same_laws.only_one l x y
let (no_other_lines @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Same_laws.one_cutting b l m)
let (no_other_words @ total) (t : Text_spec.text) (a : {a : Text_spec.text list | Text_laws.is_cut t a}) (b : {b : Text_spec.text list | Text_laws.is_cut t b}) : {u : unit | a === b} = Same_laws.one_cut t a b
let (words_of_a_line @ total) (t : Text_spec.text) (x : {x : Text_spec.text | Whole_laws.line_right t x}) :
    {u : unit | Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare x) (Text_spec.cut (Text_laws.bare x))} = Whole_laws.line_right_def t x
let (order_of_years @ total) (places : Bigint.t list) (l : Bigint.t list) (t : {t : Text_spec.text | Text_spec.numbers_of (Text_spec.cut t) === Some l}) (u : {u : Text_spec.text | Text_spec.numbers_of (Text_spec.cut u) === Some (Order_laws.reordered places l)}) :
    {u' : unit | Text_spec.answer_line u === Text_spec.answer_line t} = Order_laws.order_of_years places l t u
let (sections_agree @ total) (need : Bigint.t) (n : Bigint.t) (years : Bigint.t list) :
    {u : unit | let five = Question_spec.reply (Some (5Z :: need :: 1Z :: n :: years)) in let six = Question_spec.reply (Some (6Z :: need :: 1Z :: n :: years)) in
      if Plain.number_at five 0Z = 0Z then Plain.number_at six 0Z = 0Z && Plain.number_at six 2Z = Plain.number_at five 2Z && Plain.number_at six 7Z = Plain.number_at five 2Z && Bigint.add (Plain.number_at six 3Z) (Plain.number_at six 8Z) = Plain.number_at five 3Z
      else Plain.number_at six 0Z <> 0Z} = Order_laws.sections_agree need n years
let (means_add_up @ total) (need : {n : Bigint.t | Bigint.( <= ) 1Z n}) (l : Bigint.t list) :
    {u : unit | let s (d : Rule_spec.drought) = (Rule_spec.totals_of need d l).Rule_spec.twelfths in Bigint.add (s (Rule_spec.Typed (Rule_spec.Worst, 1Z))) (s (Rule_spec.Typed (Rule_spec.Worst, 2Z))) = s (Rule_spec.Dry_months 1Z)} = Drought_laws.types_add_up need l
let rec (records @ total) (s : string) (j : {j : Mosaic.job | Mosaic.is_job (Vox_string_view.contents s) j}) (q : {q : Mosaic.spot | Mosaic.is_spot (Vox_string_view.contents s) q.Mosaic.p q.Mosaic.i} @ unique) :
    {r : Text_spec.text list | r === Mosaic_spec.records (Vox_string_view.contents s) q.Mosaic.p q.Mosaic.i} =
  ghost_ (Mosaic.is_job_def (Vox_string_view.contents s) j; Mosaic.fits_in_def (Vox_string_view.contents s) j.Mosaic.z);
  match Mosaic.next s j q with Mosaic.Done -> [] | Mosaic.Nine (t, later) -> let more = records s j later in t :: more
[@@decreases Stdlib.( - ) 10_000_000_000 q.Mosaic.i]
let (maps @ total) (s : string) : {r : Mosaic_plain.told | Mosaic_plain.right (Vox_string_view.contents s) r && r === Mosaic_laws.told_of (Mosaic_spec.result (Vox_string_view.contents s))} =
  ghost_ (let b = Vox_string_view.contents s in let _e = Mosaic_laws.everything s in Mosaic_spec.result_def b; Mosaic_laws.told_of_def (Mosaic_spec.result b); Mosaic_laws.result_told b);
  match Mosaic.judge s with
  | Mosaic.Bad why -> Mosaic_plain.No why
  | Mosaic.Good z -> let j = Mosaic.job_of s z in Mosaic_plain.Yes (records s j (Mosaic.origin s j))
let (no_other_maps @ total) (b : Mosaic_plain.file) (x : {x : Mosaic_plain.told | Mosaic_plain.right b x}) (y : {y : Mosaic_plain.told | Mosaic_plain.right b y}) : {u : unit | x === y} = Mosaic_unique.only_one b x y
END
voxc=$native/areas/voxc; cmx=(); own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat farm_water/order.txt); do
  b=${m##*/}; cmx+=($b.cmx)
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp farm_water/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp farm_water/run.ml $out/; cd $out; $voxc $strict -c contract.ml
# Every function is total, also one that nothing uses, and no module has the name of a file.
"$python" -I $native/farm_water/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o farm_water
for t in examples effects runner_test; do "$python" -I $native/farm_water/$t.py $out/farm_water; done
finish
