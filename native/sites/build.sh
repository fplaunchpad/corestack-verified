#!/bin/bash -p
# Checks everything, links the runner to native/build/sites/sites, and tests it. order.txt has the files in their order: vox/ is the array library of
# Vox, library/, zones/ and ground/ are folders of native, and the others are in this folder.
#   build.sh lean   checks the bounds of the aspect in Lean too, with lean/check.py, which unpacks about 3 GB and removes them
#   ONLY=proof      no program and no tests
#   VOX             another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON          another interpreter, which needs OTHER_VOX=1 too
# It runs itself again with nothing of the caller's settings but these, HOME, TMPDIR and the folder of z3, which comes last in PATH, whenever there is
# another setting. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings.
[ $# = 0 ] || [ "$*" = lean ] || { echo "build.sh, or build.sh lean"; exit 1; }
case "$HOME$TMPDIR$PATH$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of two lines"; exit 1 ;; esac
paths=/usr/bin:/bin:/usr/sbin:/sbin; more=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -vxE 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|SHLVL|_' || true)
if [ -n "$more" ] || [ "${PATH#$paths:/}" = "$PATH" ]; then
  z3=$(command -v z3 || echo /usr/bin/z3)
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH="$paths:$(/usr/bin/dirname "$z3")" VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0" "$@"
fi
lean=$1; set -e; cd "$(dirname "$0")/.."; mkdir -p build/sites; native=$PWD; out=$native/build/sites; vox=$native/../.tools/vox
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
while read -r known file; do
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
finish() {
  if [ -n "$lean" ]; then "$python" -I $native/sites/lean/check.py; else echo "the bounds of the aspect were not checked in Lean: build.sh lean does that"; fi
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
# [asked] is the loop of run.ml. [no_other]: two outputs that are right for one IN are the same. It takes the theorem [aspect_one] of lean/Results.lean
# as an argument. Nothing is opened and each name is in full, so that nothing in the other files can stand for something else here.
cat > build/sites/contract.ml <<'END'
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
let (everything @ total) (s : string) (one : {a : int iarray | Iarray.length a = 45_002}) (two : {a : int iarray | Iarray.length a = 65_538}) :
    {o : int list | Whole_laws.right (Vox_string_view.contents s) (Answer_spec.fields (Vox_string_view.contents s)) o} =
  ghost_ (Whole_laws.fields_for_def (Vox_string_view.contents s));
  match Program.plan s with
  | Program.Text o -> ghost_ (Whole_laws.text_told (Vox_string_view.contents s) o); o
  | Program.Map j -> let rest = asked s j (Aspect_code.tables_for j one two) (Aspect_code.first s j) in let o = Answer_spec.append (Program.front ()) rest in ghost_ (Whole_laws.map_told (Vox_string_view.contents s) j rest o); o
let (no_other @ total) (aspect_one : ((x : Bigint.t) -> (y : Bigint.t) -> (a : {a : Bigint.t | Bounds_spec.aspect_is a x y}) -> (c : {c : Bigint.t | Bounds_spec.aspect_is c x y}) -> {u : unit | a = c}) @ total)
    (b : char iarray) (a : Pixel_spec.field list) (o : {o : int list | Whole_laws.right b a o}) (c : Pixel_spec.field list) (z : {z : int list | Whole_laws.right b c z}) : {u : unit | o === z} = Whole_laws.only_one aspect_one b a o c z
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
cp sites/run.ml $out/; cd $out; $voxc $strict -c contract.ml
# Every function is total, also one that nothing uses, and no module has the name of a file.
"$python" -I $native/sites/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and the tests did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o sites
for t in examples effects runner_test; do "$python" -I $native/sites/$t.py $out/sites; done
finish
