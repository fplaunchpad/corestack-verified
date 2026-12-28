#!/bin/bash -p
# Checks everything, links the runner to native/build/farm_crops/farm_crops, and tests it. order.txt has the files in their order: vox/ is the array
# library of Vox, zones/ is native/zones, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
# It is started again with these settings alone, unless there are no others and bash was told to read none (-p), so that no function of a shell, no file named
# in BASH_ENV, no CDPATH and no setting of the compiler or of Python has a part in it. No setting of its own says that this was done.
# Python is named by its place and trusted, and trusted.py needs 3.11 or later.
others=$(/usr/bin/env -0 | /usr/bin/tr '\n\0' ' \n' | /usr/bin/sed 's/=.*//' | /usr/bin/grep -vxE 'HOME|PATH|TMPDIR|VOX|OTHER_VOX|ONLY|PWD|OLDPWD|SHLVL|_') || :
case "$-:$others" in *p*:) ;; *) exec /usr/bin/env -i HOME="$HOME" PATH="$PATH" TMPDIR="${TMPDIR:-/tmp}" VOX="$VOX" OTHER_VOX="$OTHER_VOX" ONLY="$ONLY" /bin/bash -p "$0";; esac
python=/opt/homebrew/bin/python3; [ -x $python ] || { echo "no $python"; exit 1; }
set -e; unset CDPATH; cd "$(dirname "$0")/.."; mkdir -p build/farm_crops; native=$PWD; out=$native/build/farm_crops; vox=$native/../.tools/vox; here=farm_crops
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Settings that change what the compiler or Python does, or let the compiler take an answer from an earlier run.
unset OCAMLPARAM VOX_VERIFY_CACHE OCAMLLIB CAMLLIB PYTHONOPTIMIZE PYTHONPATH PYTHONHOME OCAMLRUNPARAM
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
# The files and their order. A file more or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec land_spec point_laws parity_laws half_planes squares gap_spec meaning_laws shelves crop_spec division picks seasons question_spec text_spec scan text_laws fit_laws replies program plain plain_answers read_laws refusal_laws land_laws first_laws farm_laws year_laws crop_laws wider_laws unique_laws whole_laws same_laws"
[ "$(tr '\n' ' ' < $here/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# A name of a module means one file only: no two files have the same name, none has that of a module of the compiler, and no file of this folder holds a
# module, but for the short name View. Else a module in an opened file could stand in front of the program that the contract speaks of.
twice=$(sed 's#.*/##' $here/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat $here/order.txt) run contract; do
  b=${m##*/}; { [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ]; } || { echo "$b has the name of a module of the compiler"; exit 1; }
  case $m in */* | contract) ;; *) if grep -HnE '\<(module|include|functor)\>' $here/$m.ml | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi ;; esac
done
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$($python -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
common=$(grep -E '^zones/' $here/order.txt)
compiled=$(echo "^native/$here/"; sed 's#.*#^native/&\\.ml:#' <<< "$common")
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' $here/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The three shared files.
shared_sum=$(for m in $common; do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# A compiled file from another build could stand for one that is gone.
rm -f $out/*.ml $out/*.mli $out/*.cm* $out/*.o $out/$here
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
(* and no other lines are. The input can be cut into lines, and a line into words, in this way only. *)
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) :
    {u : unit | x === y} = Same_laws.only_one l x y

let (no_other_lines @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Same_laws.one_cutting b l m)
let (no_other_words @ total) (t : Text_spec.text) (a : {a : Text_spec.text list | Text_laws.is_cut t a}) (b : {b : Text_spec.text list | Text_laws.is_cut t b}) : {u : unit | a === b} = Same_laws.one_cut t a b

(* What both statements share, fixed by what it does. Texts are put together, and numbers divided. *)
let (together_is @ total) (c : int) (a : Text_spec.text) (b : Text_spec.text) (l : Text_spec.text list) :
    {u : unit | Text_spec.append [] b === b && Text_spec.append (c :: a) b === c :: Text_spec.append a b && Text_spec.together [] === []
      && Text_spec.together (a :: l) === Text_spec.append a (Text_spec.together l)} =
  Text_spec.append_def [] b; Text_spec.append_def (c :: a) b; Text_spec.together_def []; Text_spec.together_def (a :: l)
let (divided @ total) (x : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s}) (q : Bigint.t) :
    {u : unit | (Bigint.( / ) x s = q) === (Bigint.( <= ) (Bigint.( * ) q s) x && Bigint.( < ) x (Bigint.( + ) (Bigint.( * ) q s) s))
      && Bigint.( mod ) x s = Bigint.( - ) x (Bigint.( * ) (Bigint.( / ) x s) s)} = Year_laws.between x s q

(* Section 2 in points of the plane. A point is (x_ / m, y_ / m) for whole numbers and m above 0. [in_it s w z]: the point z is in the square with the side s
   and its south-west corner at (a / n, b / n), or on its border. [on_it l z]: it is on the land l, which is the land of the second statement with x and y
   of each corner m times as large, at (x_, y_). *)
let[@def transparent] in_it (s : Bigint.t) (w : Half_planes.spot) (z : Meaning_laws.point) : bool =
  let ( * ) = Bigint.( * ) in let ( + ) = Bigint.( + ) in let ( <= ) = Bigint.( <= ) in
  Bigint.( < ) 0Z w.n && Bigint.( < ) 0Z z.m && z.m * w.a <= w.n * z.x_ && w.n * z.x_ <= z.m * (w.a + s * w.n) && z.m * w.b <= w.n * z.y_ && w.n * z.y_ <= z.m * (w.b + s * w.n)
let[@def transparent] on_it (l : Land_spec.shed list) (z : Meaning_laws.point) : bool = Plain_answers.land_point (Meaning_laws.land_by z.m l) z.x_ z.y_
let[@def transparent] itself (p : Land_spec.corner) : Meaning_laws.point = { x_ = p.x; y_ = p.y; m = 1Z }
let (land_by_is @ total) (m : Bigint.t) (c : Land_spec.corner) (r : Land_spec.ring) (p : Land_spec.part) (o : Land_spec.shed) (l : Land_spec.shed list) :
    {u : unit | Meaning_laws.land_by m [] === [] && Meaning_laws.land_by m (o :: l) === Meaning_laws.shed_by m o :: Meaning_laws.land_by m l
      && Meaning_laws.shed_by m [] === [] && Meaning_laws.shed_by m (p :: o) === Meaning_laws.part_by m p :: Meaning_laws.shed_by m o
      && Meaning_laws.part_by m [] === [] && Meaning_laws.part_by m (r :: p) === Meaning_laws.ring_by m r :: Meaning_laws.part_by m p
      && Meaning_laws.ring_by m [] === [] && Meaning_laws.ring_by m (c :: r) === { Land_spec.x = Bigint.( * ) m c.x; y = Bigint.( * ) m c.y } :: Meaning_laws.ring_by m r} =
  Meaning_laws.land_by_def m []; Meaning_laws.land_by_def m (o :: l); Meaning_laws.shed_by_def m []; Meaning_laws.shed_by_def m (p :: o); Meaning_laws.part_by_def m []; Meaning_laws.part_by_def m (r :: p);
  Meaning_laws.ring_by_def m []; Meaning_laws.ring_by_def m (c :: r); Meaning_laws.corner_by_def m c
(* When a point is answered with 0, the square that is found has the point and no point of the land. *)
let (free_has_it @ total) (t : {t : Bigint.t | Bigint.( <= ) 0Z t}) (l : Land_spec.shed list) (p : Land_spec.corner) :
    {u : unit | match Gap_spec.free_square t l p with None -> true | Some w -> in_it (Bigint.( * ) 2Z t) w (itself p)} =
  Meaning_laws.it_has_the_point t l p; Meaning_laws.whole_def p; match Gap_spec.free_square t l p with None -> () | Some w -> Meaning_laws.in_square_def (Bigint.( * ) 2Z t) w (Meaning_laws.whole p)
let (free_is_free @ total) (t : {t : Bigint.t | Bigint.( <= ) 0Z t}) (l : Land_spec.shed list) (p : {p : Land_spec.corner | not (Plain_answers.land_point l p.x p.y)})
    (z : {z : Meaning_laws.point | match Gap_spec.free_square t l p with None -> false | Some w -> in_it (Bigint.( * ) 2Z t) w z}) : {u : unit | not (on_it l z)} =
  Land_laws.land_is l p.x p.y; Land_laws.land_is (Meaning_laws.land_by z.m l) z.x_ z.y_; Meaning_laws.has_point_def l z;
  (match Gap_spec.free_square t l p with None -> () | Some w -> Meaning_laws.in_square_def (Bigint.( * ) 2Z t) w z); Meaning_laws.it_is_free t l p z
(* When it is answered with 2, every square that has the point, with its corner at fractions, has a point of the land. *)
let (none_is_free @ total) (t : {t : Bigint.t | Bigint.( <= ) 0Z t}) (l : Land_spec.shed list) (p : {p : Land_spec.corner | match Gap_spec.free_square t l p with None -> true | Some _ -> false})
    (w : {w : Half_planes.spot | in_it (Bigint.( * ) 2Z t) w (itself p)}) : {z : Meaning_laws.point | in_it (Bigint.( * ) 2Z t) w z && on_it l z} =
  ghost_ (Meaning_laws.whole_def p; Meaning_laws.in_square_def (Bigint.( * ) 2Z t) w (Meaning_laws.whole p));
  let z = Meaning_laws.none_is_free t l p w in
  ghost_ (Meaning_laws.in_square_def (Bigint.( * ) 2Z t) w z; Meaning_laws.has_point_def l z; Land_laws.land_is (Meaning_laws.land_by z.m l) z.x_ z.y_); z
(* A larger width never takes a point away. *)
let (wider @ total) (t : {t : Bigint.t | Bigint.( <= ) 0Z t}) (more : {u : Bigint.t | Bigint.( <= ) t u}) (l : Land_spec.shed list) (p : {p : Land_spec.corner | not (Bigint.equal (Gap_spec.kind_of t l p) 0Z)}) :
    {u : unit | Bigint.equal (Gap_spec.kind_of more l p) (Gap_spec.kind_of t l p)} = Wider_laws.wider t more l p
(* The two forms of the calendar: 1 July of a year is 184 days before the next 1 January, that is 31, 31, 30, 31, 30 and 31 days, 1 January 1970 is day 0,
   and a year has 366 days when 4 divides it, but not when 100 does and 400 does not, and else 365. *)
let (calendar @ total) (y : Bigint.t) :
    {u : unit | let year = Bigint.( - ) (Plain_answers.january (Bigint.( + ) y 1Z)) (Plain_answers.january y) in let by (n : Bigint.t) = Bigint.equal (Bigint.( mod ) y n) 0Z in
      Bigint.equal (Plain_answers.january 1970Z) 0Z && Bigint.equal year (if by 400Z || (by 4Z && not (by 100Z)) then 366Z else 365Z)
      && Bigint.equal (Plain_answers.july y) (Bigint.( - ) (Plain_answers.january (Bigint.( + ) y 1Z)) 184Z)} =
  Year_laws.january_is y; Year_laws.january_is (Bigint.( + ) y 1Z); Crop_spec.days_in_def y; Crop_spec.is_leap_def y; Plain_answers.january_def 1970Z; Plain_answers.january_def y; Plain_answers.january_def (Bigint.( + ) y 1Z); Plain_answers.july_def y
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
cp $here/run.ml $out/; cd $out; $voxc $strict -c contract.ml
# Every function is total, also one that nothing uses.
$python -I $native/$here/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || finish
$voxc $strict "${cmx[@]}" run.ml -o $here
for t in examples effects runner_test; do $python -I -B $native/$here/$t.py $out/$here; done
finish
