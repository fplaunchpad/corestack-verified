#!/bin/bash
# Checks everything, links the runner to native/build/dry_weeks/dry_weeks, and tests it. order.txt has the files in their order: vox/ is the array
# library of Vox, zones/ is native/zones, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
set -e; cd "$(dirname "$0")/.."; mkdir -p build/dry_weeks; native=$PWD; out=$native/build/dry_weeks; vox=$native/../.tools/vox
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Settings that change what the compiler does, or let it take an answer from an earlier run.
unset OCAMLPARAM VOX_VERIFY_CACHE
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
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler or solver:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler or solver than the known one:$other"; exit 0; }
# No name in order.txt leads to another folder, and all files with a statement are there.
if grep -vE '^((vox|zones)/)?[a-z_]+$' dry_weeks/order.txt; then echo "order.txt has a name that is not allowed"; exit 1; fi
for m in rule_spec question_spec text_spec scan program plain text_laws place_laws week_laws word_laws window_laws order_laws reply_laws whole_laws unique_laws same_laws; do
  grep -qx $m dry_weeks/order.txt || { echo "$m is not in order.txt"; exit 1; }
done
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$(python3 -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/dry_weeks/'; grep '^zones/' dry_weeks/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' dry_weeks/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# A compiled file from another build could stand for one that is gone.
rm -f build/dry_weeks/*.cm* build/dry_weeks/*.o build/dry_weeks/dry_weeks
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; and no other lines are.
cat > build/dry_weeks/contract.ml <<'END'
open Question_spec
open Text_spec
module View = Vox_string_view
let rec (given @ total) (s : string) (p : {p : Program.place | Program.is_place (View.contents s) p.Program.from} @ unique) : {r : text list | r === answers (lines_from (View.contents s) p.Program.from)} =
  match Program.next s p with Program.Done -> [] | Program.Line (t, later) -> let more = given s later in t :: more
[@@decreases Stdlib.( - ) (View.length s) p.Program.from]
let (contract @ total) (s : string) :
    {r : text list | let b = View.contents s in let l = lines_from b 0 in r === output b && Text_laws.cut_into b l && Whole_laws.all_right l r} =
  let r = given s (Program.first s) in
  ghost_ (let e = Whole_laws.everything s in let b = View.contents s in Whole_laws.all_says_def b (lines_from b 0) e; output_def b); r
let (no_other @ total) (l : text list) (x : {x : text list | Whole_laws.all_right l x}) (y : {y : text list | Whole_laws.all_right l y}) : {u : unit | x === y} = Same_laws.only_one l x y
END
voxc=$native/areas/voxc; cmx=(); own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat dry_weeks/order.txt); do
  b=${m##*/}; cmx+=($b.cmx)
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp dry_weeks/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp dry_weeks/run.ml $out/; cd $out; $voxc $strict -c contract.ml
# Every function is total, also one that nothing uses.
python3 -I $native/dry_weeks/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || finish
$voxc $strict "${cmx[@]}" run.ml -o dry_weeks
for t in examples effects runner_test; do python3 $native/dry_weeks/$t.py $out/dry_weeks; done
finish
