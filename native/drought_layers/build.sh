#!/bin/bash -p
# Checks everything, links the runner to native/build/drought_layers/drought_layers, and tests it. order.txt has the files in their order: vox/ is the
# array library of Vox, zones/, ground/ and overlaps/ are those folders of native, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no words. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. No tool is looked for in a folder that the caller names. [-p] keeps bash from reading BASH_ENV and from taking functions out of the
# settings.
[ $# = 0 ] || { echo "build.sh takes no words"; exit 1; }
case "$HOME$TMPDIR$PATH$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
path=/opt/homebrew/bin:/usr/bin:/bin
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ "$PATH" != "$path" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH="$path" VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0"
fi
set -e; cd "$(dirname "$0")/.."; mkdir -p build/drought_layers; native=$PWD; out=$native/build/drought_layers; vox=$native/../.tools/vox; here=drought_layers
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
while IFS= read -r line; do
  known=${line%% *}; file=${line#* }  # with a blank at the end of the name, if there is one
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
# No name in order.txt leads to another folder, and all files with a statement are there.
if grep -vE '^((vox|zones|ground|overlaps)/)?[a-z_]+$' $here/order.txt; then echo "order.txt has a name that is not allowed"; exit 1; fi
# A name of a module means one file only: no two files have the same name, none has that of a module of the compiler, and no file of this folder holds a
# module, but for the short name View. Else a module in an opened file could stand in front of the program that the contract speaks of.
twice=$(sed 's#.*/##' $here/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat $here/order.txt) run words contract; do
  b=${m##*/}; { [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ]; } || { echo "$b has the name of a module of the compiler"; exit 1; }
  case $m in */* | contract) ;; *) if grep -HnE '\<(module|include|functor)\>' $here/$m.ml | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi ;; esac
done
if grep -qxE 'run|words|contract' $here/order.txt; then echo "run, words or contract is in order.txt"; exit 1; fi
for m in figure_spec geometry_spec map_spec question_spec text_spec program plain plain_figures plain_maps text_laws figure_laws answer_laws tile_laws sense_laws unique_laws whole_laws same_laws; do
  grep -qx $m $here/order.txt || { echo "$m is not in order.txt"; exit 1; }
done
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
common=$(grep -E '^(zones|ground|overlaps)/' $here/order.txt)
compiled=$(echo "^native/$here/"; sed 's#.*#^native/&\\.ml:#' <<< "$common")
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' $here/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The five shared files. area_spec.ml is what the theorems of native/overlaps/lean speak of, and both statements of this folder take the area from it.
shared_sum=$(for m in $common; do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 143f3e38fa2e77b0ac52e2552fd60cdf12dc1d3656a80c0504cc73d8ad368cf2 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# What the words of the second statement mean. This is a part of the contract below, in a file of its own because of its length.
words=$(shasum -a 256 $here/words.ml); [ "${words%% *}" = 04965627ea14cdfdcf5d6e6dd2dff76494a2f3ca3787d3c0dc129e370ef9cc73 ] || { echo "words.ml has changed: $words"; exit 1; }
# A compiled file from another build could stand for one that is gone.
rm -f $out/*.cm* $out/*.o $out/$here
cat > $out/contract.ml <<'END'
(* What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. All names are full and nothing is opened: a module
   inside a file of the proof could otherwise stand in front of the program. *)
(* For every input the pieces that the program gives, one after the other until there is none, make up the lines of the definition; each of these is right
   by the second statement for the line of the input in its place; *)
let rec (given @ total) (s : string) (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p}) :
    {r : Text_spec.text list | Text_spec.together r === Program.to_come (Vox_string_view.contents s) p} =
  ghost_ (Read_laws.amount_up p.Program.todo; Plain.amount_def p.Program.todo; Text_spec.together_def []);
  match Program.next s p with
  | Program.Done -> []
  | Program.Piece (t, later) -> ghost_ (Read_laws.amount_up later.Program.todo); let more = given s later in ghost_ (Text_spec.together_def (t :: more)); t :: more
[@@decreases (Stdlib.( - ) (Vox_string_view.length s) p.Program.from), (Plain.amount p.Program.todo)]
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in
      Text_spec.together r === Text_spec.together (Text_spec.output b) && Text_laws.cut_into b l && Whole_laws.all_right l (Text_spec.output b)} =
  let p = Program.first s in let r = given s p in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Program.to_come_def b p; Whole_laws.all_says_def b e; Text_spec.output_def b); r
(* and no other lines are. *)
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) :
    {u : unit | x === y} = Same_laws.only_one l x y

(* What both statements share, fixed by what it does. Texts are put together, and numbers divided. *)
let (together_is @ total) (c : int) (a : Text_spec.text) (b : Text_spec.text) (l : Text_spec.text list) :
    {u : unit | Text_spec.append [] b === b && Text_spec.append (c :: a) b === c :: Text_spec.append a b && Text_spec.together [] === []
      && Text_spec.together (a :: l) === Text_spec.append a (Text_spec.together l)} =
  Text_spec.append_def [] b; Text_spec.append_def (c :: a) b; Text_spec.together_def []; Text_spec.together_def (a :: l)
let (divided @ total) (x : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s}) (q : Bigint.t) :
    {u : unit | (Bigint.( / ) x s = q) === (Bigint.( <= ) (Bigint.( * ) q s) x && Bigint.( < ) x (Bigint.( + ) (Bigint.( * ) q s) s))
      && Bigint.( mod ) x s = Bigint.( - ) x (Bigint.( * ) (Bigint.( / ) x s) s)} = Tile_laws.between x s q
(* A pixel is touched exactly when its centre is in the outline or a point of a side is strictly within its square. *)
let (touched @ total) (l : Sense_laws.fine) (o : Geometry_spec.outline) (p : Bigint.t)
    (w : {w : Sense_laws.point | Sense_laws.on_side o w.side w.k w.n w.x w.y && Sense_laws.strictly_within l p w.n w.x w.y}) : {u : unit | Plain_maps.is_touched l o p} = Sense_laws.touched_so l o p w
let (touched_there @ total) (l : Sense_laws.fine) (o : Geometry_spec.outline) (p : {p : Bigint.t | Plain_maps.is_touched l o p}) :
    {r : Sense_laws.point option | match r with None -> Plain_maps.centre_is_in l o p | Some w -> Sense_laws.on_side o w.side w.k w.n w.x w.y && Sense_laws.strictly_within l p w.n w.x w.y} =
  if Plain_maps.centre_is_in l o p then None else Some (Sense_laws.touched_by l o p)
let (touched_centre @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (p : {p : Bigint.t | Plain_maps.centre_is_in l o p}) : {u : unit | Plain_maps.is_touched l o p} = Plain_maps.is_touched_def l o p
(* A pixel is in the mask exactly when a point of the outline and one of its square are at most the reach apart. *)
let (masked @ total) (l : Sense_laws.wide) (o : Geometry_spec.outline) (r : Bigint.t) (c : Bigint.t) (w : {w : Sense_laws.close | Sense_laws.is_close l o r c w}) :
    {u : unit | Plain_maps.near_enough l o r c} = Sense_laws.near_so l o r c w
let (masked_there @ total) (l : Sense_laws.wide) (o : Geometry_spec.outline) (r : Bigint.t) (c : {c : Bigint.t | Plain_maps.near_enough l o r c}) :
    {w : Sense_laws.close | Sense_laws.is_close l o r c w} = Sense_laws.near_by l o r c
(* Between a point in an outline and one that is not in it is always a point of a side. [way m a b k] / m is the number k / m of the way from a to b. *)
let[@def transparent] way (m : Bigint.t) (a : Bigint.t) (b : Bigint.t) (k : Bigint.t) : Bigint.t = Bigint.( + ) (Bigint.( * ) m a) (Bigint.( * ) k (Bigint.( - ) b a))
let (parted_there @ total) (o : Geometry_spec.outline) (n : Bigint.t) (p : Geometry_spec.corner)
    (q : {q : Geometry_spec.corner | not (Plain_maps.is_in (Plain_maps.outline_times n o) p.Area_spec.x p.Area_spec.y === Plain_maps.is_in (Plain_maps.outline_times n o) q.Area_spec.x q.Area_spec.y)}) :
    {w : Sense_laws.passage | Plain_maps.is_side o w.through && Bigint.( < ) 0Z w.m && Bigint.( <= ) 0Z w.at && Bigint.( <= ) w.at w.m && Bigint.( <= ) 0Z w.of_way && Bigint.( <= ) w.of_way w.m
      && way w.m p.Area_spec.x q.Area_spec.x w.of_way = Bigint.( * ) n (way w.m w.through.a.x w.through.b.x w.at)
      && way w.m p.Area_spec.y q.Area_spec.y w.of_way = Bigint.( * ) n (way w.m w.through.a.y w.through.b.y w.at)} = Sense_laws.parted o n p q
(* What is read back: missing only for a missing value, and for a number that was kept at most 1 / (2 scale) from p / q. *)
let[@def transparent] off (k : Bigint.t) (q : Bigint.t) (p : Bigint.t) (scale : Bigint.t) : Bigint.t = Bigint.( - ) (Bigint.( * ) 2Z (Bigint.( * ) k q)) (Bigint.( * ) 2Z (Bigint.( * ) p scale))
let (read_again @ total) (half : Figure_spec.half) (kind : Figure_spec.kind) (scale : {s : Bigint.t | Bigint.( < ) 0Z s}) (limit : Figure_spec.limit) (p : Bigint.t) (q : {q : Bigint.t | Bigint.( < ) 0Z q}) :
    {u : unit | let s = Figure_spec.store half kind scale limit (Figure_spec.Over (p, q)) in Figure_spec.read_back kind scale s.number === Figure_spec.Over (s.number, scale)
      && (match s.word with Figure_spec.Kept -> Bigint.( <= ) (Bigint.( - ) 0Z q) (off s.number q p scale) && Bigint.( <= ) (off s.number q p scale) q | _ -> true)} = Figure_laws.back_near half kind scale limit p q
let (missing_again @ total) (half : Figure_spec.half) (kind : Figure_spec.kind) (scale : Bigint.t) (limit : Figure_spec.limit) :
    {u : unit | let s = Figure_spec.store half kind scale limit Figure_spec.No_number in Figure_spec.read_back kind scale s.number === Figure_spec.No_number && not s.moved} = Figure_laws.back_missing half kind scale limit
END
voxc=$native/areas/voxc; cmx=(); own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat $here/order.txt); do
  b=${m##*/}; cmx+=($b.cmx)
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    */*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp $here/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp $here/run.ml $here/words.ml $out/; cd $out; $voxc $strict -c contract.ml words.ml
# Every function is total, also one that nothing uses.
"$python" -I $native/$here/marks.py "${own[@]}" contract.ml -- words.ml "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o $here
for t in examples effects runner_test; do "$python" -I -B $native/$here/$t.py $out/$here; done
finish
