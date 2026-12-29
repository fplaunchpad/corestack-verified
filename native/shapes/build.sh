#!/bin/bash -p
# Checks everything, links the runner to native/build/shapes/shapes, and tests it. order.txt has the files in their order:
# vox/ is the array library of Vox, zones/ is native/zones, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no words. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings. Called as "bash build.sh" it has read both when it comes
# here. In posix mode [unset] is that of bash all the same, and it takes away the functions that stand for what is used up to [exec].
POSIXLY_CORRECT=1; \unset -f unset set exec exit unalias; unset POSIXLY_CORRECT; set +o posix; unalias -a
unset -f echo command export [ builtin /usr/bin/env /usr/bin/sed /usr/bin/grep; unset CDPATH
path=/opt/homebrew/bin:/usr/bin:/bin; [ "$PATH" = $path ] && same=1 || same=; export PATH=$path
[ $# = 0 ] || { echo "build.sh takes no words"; exit 1; }
case "$HOME$TMPDIR$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ -z "$same" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH=$path VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0"
fi
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/shapes; vox=$native/../.tools/vox; here=shapes
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
# A path with a blank at its end could name another file than the one whose checksum is taken.
for file in "$VOX" "$PYTHON" "$native" "$(command -v z3)"; do case "$file" in *[!A-Za-z0-9_./+@-]*) echo "a path with other signs than letters, digits and _ . / + @ -: '$file'"; exit 1 ;; esac; done
while IFS= read -r line; do
  known=${line%% *}; file=${line#* }  # with a blank at the end of the name, if there is one
  sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); echo "$file $sum"; [ "$sum" = "$known" ] || other="$other $file $sum"
done <<END
9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0 $VOX
3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f $native/areas/voxc
537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7 $(command -v z3 || echo z3)
END
# The standard library and the runtime that the compiler reads and links: one sum for the names and bytes of the compiled files.
where=$("$VOX" -where || true); sum=$(LC_ALL=C; cd "$where" 2>/dev/null && shasum -a 256 *.cmi *.cmx *.cmxa *.a *.o | shasum -a 256 | cut -d ' ' -f 1 || true); echo "$where $sum"
[ "$sum" = c38632be59af847452c7c7cedf23eb3e6e29a91e0ffbed0e797a81aa543699bd ] || other="$other $where $sum"
# The compiler reads settings from this file when it is there, a program among them that puts another text in the place of a source.
[ ! -e "$where/ocaml_compiler_internal_params" ] && [ ! -L "$where/ocaml_compiler_internal_params" ] || { echo "the library of the compiler has a file of settings"; exit 1; }
# The interpreter of trusted.py, marks.py and the tests is the one at this place. It has no checksum, as it is made of many files.
python=/opt/homebrew/bin/python3; [ -z "$PYTHON" ] || [ "$PYTHON" = $python ] || { python=$PYTHON; other="$other python $PYTHON"; }
echo "$python $("$python" -I --version)"
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler, solver or interpreter:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0; }
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec shape_spec cell_spec map_spec text_order meet_spec census_spec question_spec asked_spec reading text_spec scan text_laws point_laws distance_laws parity_laws sort_laws slab_laws row_laws cell_laws side_laws held_laws in_laws good_laws frame_laws area_laws line_laws quick_area quick_meet quick_near quick_pixels group_laws quick_groups quick program touch_laws plain plain_maps plain_lists plain_laws maps_laws lists_laws census_laws groups_laws word_laws asked_laws whole_laws same_laws common_laws area_adds"
[ "$(tr '\n' ' ' < $here/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# The names of the files, letter by letter. A file that is not in this list could stand for another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / $here/order.txt) run words letters; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo __pycache__)
strange=$(ls -A $here | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in $here zones areas trusted.py $(sed '/^vox/d; s/$/.ml/; /^zones/!s#^#'$here'/#' $here/order.txt) $here/{run,words,letters}.ml $here/{marks,model,examples,effects,runner_test,breaks,against_reference}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# A name of a module means one file only: no two files have the same name, none has that of a module of the compiler, and no file of this folder holds a
# module, also one without a name, but for the short name View. Else a module in an opened file could stand in front of the program that the contract
# speaks of. Only files are opened. Attributes are the four in use here, written in one way, and there are no extensions.
twice=$(sed 's#.*/##' $here/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat $here/order.txt) run words letters contract; do
  b=${m##*/}; { [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ]; } || { echo "$b has the name of a module of the compiler"; exit 1; }
  case $m in */* | contract) ;; *) if grep -HnE '\<(module|include|functor|struct|sig|object|class|val)\>' $here/$m.ml | grep -v '^[^:]*:[0-9]*:module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
    if sed 's/^open [A-Z][a-z_]*$//' $here/$m.ml | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
    if sed -E 's/\[@def( transparent)?\]|\[@@decreases |\[@@inductive\]//g' $here/$m.ml | grep -nE '\[[[:space:]]*[@%]|\{%|\[$'; then echo "$m.ml has an attribute or an extension that is not allowed"; exit 1; fi ;; esac
done
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
common=$(grep -E '^zones/' $here/order.txt)
compiled=$(echo "^native/$here/"; sed 's#.*#^native/&\\.ml:#' <<< "$common")
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. So each of its ten files has a checksum here, and each of the three
# shared files too.
while IFS= read -r line; do
  known=${line%% *}; file=${line#* }; case "$file" in vox/*) from=$vox/verification/library/${file#vox/}; what="the array library of Vox" ;; *) from=$file; what="a shared file" ;; esac
  sum=$(shasum -a 256 "$from" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$what has changed: $file $sum"; exit 1; }
done <<END
18630050eed73e512b87943cc8036033fd9e61386641d65c4b200c844433c2dd vox/vox_sequence.mli
13f789a9c0ad5ce8f58ab754f35258eb77174da0c7c7e0f80d5711e4d5ba1129 vox/vox_sequence.ml
5b27ce81f64429c5aa9aa6070dff96f8ef761575c00e86e7c262ccfa05ebbb83 vox/vox_int_sequence.mli
f88b93c7ff6bb51d07cd1143b311315b38faddfe2f53ba37ab5426f1c28f0eef vox/vox_int_sequence.ml
dec275362c71feb58a79a04d45b8d60dd61ef505ee77c8993c94656631e737fb vox/vox_iarray.mli
c00fee0ed7535b757be2f88acffabbd278533572eac1981feb8b6533fbf822d5 vox/vox_iarray.ml
63d11d4dc7483188389da319ea565b0cd297eca72f65bdb09d702f53627abb5e vox/vox_string_view.mli
327e7b7fb88fc3ba2dbd11085c79d15afc1808bc4a0932ba80ad503a1a0752b9 vox/vox_string_view.ml
cf262b7749aea202d98af63905e37b3dbcca699fa5046e55b6f2aba4b55e09cd vox/borrow_iarray.mli
6763dad045f3117ad0364128b4e3cbb6765ea70eb162a4849cf096513e09a620 vox/borrow_iarray.ml
a966c49817f82aeae23810fb1ecff436cff5ca1aa893ca6560c3f2e811d6e4b9 zones/real_spec.ml
29bfe082709f293a0bf68a594a0436fc806f3699bd708444103c2be6e08efbc8 zones/walk_spec.ml
779628b06e36ce5b7384d639de84020a57902c7dea745957d22fd17e4456aa93 zones/maps_spec.ml
END
# run.ml is not proved, so this is the file that runner_test.py was written for.
run_sum=$(shasum -a 256 $here/run.ml); [ "${run_sum%% *}" = 4457958b8942fff00b430b05688077030f1eedcc8e083e1e41f9a34c24b2fd6b ] || { echo "run.ml has changed: $run_sum"; exit 1; }
# What the tests are, how they work out the right answer and what looks at the names: a file that is emptied or tries less ends the build. The last two
# do not run here, and this only says that they are the texts that were run and read.
while IFS= read -r line; do
  known=${line%% *}; file=${line#* }; sum=$(shasum -a 256 "$here/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file has changed: $sum"; exit 1; }
done <<END
afee3c618f2adc12fc949c7330c0da122f328976756dc569aef500410bd27e31 examples.py
5df43d932726219bb5ce618a99890718106740a968350d2a0d4268774c480219 effects.py
b0eb73af09cc3a1631745774359603e3b8efd93974c8bcd0f0c94d2d9cbb6432 runner_test.py
68b52a67996e23a15a86b5c93b399fb0320d4a678e65cbe1bb7e41d65fc87109 model.py
7e03af0c90f715e37de14fa676d163f1826f457ba62a790ac3ef3768292b5201 marks.py
26757a590e4ca12f3ec7904bb84823593afc9489b3d728a92c49d25297f539ad breaks.py
a6758abdd1c3834acc448676ef3275b3c616a9614698532e721d61cb299f64ca against_reference.py
END
# What the words of the contract mean. This is a part of the contract below, in files of their own because of the length.
words=$(shasum -a 256 $here/words.ml); [ "${words%% *}" = 91798bf553e8888f58ccce4e4c4456a01c73e81e8a843e4b52debdf11a8ec393 ] || { echo "words.ml has changed: $words"; exit 1; }
letters=$(shasum -a 256 $here/letters.ml); [ "${letters%% *}" = c4d64229b595efac77dc6bc6e101153748bb8e37f2e8f2c06e2c16e4e7968ca5 ] || { echo "letters.ml has changed: $letters"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
cat > $out/contract.ml <<'END'
(* What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. All names are full and nothing is opened: a module
   inside a file of the proof could otherwise stand in front of the program. What the words mean is in words.ml and letters.ml. *)
(* For every input the pieces that the program gives, one after the other until there is none, make up the lines of the definition; each of these is right
   by the second statement for the line of the input in its place; *)
let rec (given @ total) (s : string) (p : {p : Program.standing | Program.is_place (Vox_string_view.contents s) p}) :
    {r : Text_spec.text list | Text_spec.together r === Program.to_come (Vox_string_view.contents s) p} =
  ghost_ (Whole_laws.amount_0 p.Program.todo; Plain.amount_def p.Program.todo; Text_spec.together_def []);
  match Program.next s p with
  | Program.Done -> []
  | Program.Piece (t, later) -> ghost_ (Whole_laws.amount_0 later.Program.todo); let more = given s later in ghost_ (Text_spec.together_def (t :: more)); t :: more
[@@decreases (Stdlib.( - ) (Vox_string_view.length s) p.Program.from), (Plain.amount p.Program.todo)]
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in
      Text_spec.together r === Text_spec.together (Text_spec.output b) && Text_laws.cut_into b l && Whole_laws.all_right l (Text_spec.output b)} =
  let p = Program.first s in let r = given s p in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Program.to_come_def b p; Whole_laws.all_says_def b e; Text_spec.output_def b); r
(* and no other lines are. *)
let (no_other @ total) (l : int list list) (x : {x : int list list | Whole_laws.all_right l x}) (y : {y : int list list | Whole_laws.all_right l y}) :
    {u : unit | x === y} = Same_laws.only_one l x y

(* The input can be cut into lines, and a line into words, in one way only; so the two words for this leave nothing open. *)
let (no_other_lines @ total) (b : char iarray) (l : {l : int list list | Text_laws.cut_into b l}) (m : {m : int list list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Same_laws.one_cutting b l m)
let (no_other_words @ total) (t : int list) (a : {a : int list list | Text_laws.is_cut t a}) (b : {b : int list list | Text_laws.is_cut t b}) : {u : unit | a === b} = Same_laws.one_cut t a b
let (is_cut_so @ total) (t : int list) : {u : unit | Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_is t

(* {1 Which question a line asks}  The numbers are a question exactly when they are what [asked] writes for one with characters of Unicode only, and then it
   is this one. The first law stands before the others because Vox takes a question that can be missing only after a statement about a question. *)
let (itself @ total) (q : Question_spec.question) : {u : unit | q === q} = ()
let (is_asked @ total) (v : Bigint.t list) :
    {u : unit | match Asked_laws.question_in v with None -> true | Some q -> Asked_spec.asked q === v && Asked_spec.in_unicode q} = Asked_laws.asked_is v
let (only_asked @ total) (q : {q : Question_spec.question | Asked_spec.in_unicode q}) : {u : unit | Asked_laws.question_in (Asked_spec.asked q) === Some q} = Asked_laws.asked_only q
(* No type of a question leaves anything out: each can be made from any parts. *)
let (any_edge @ total) (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by : Bigint.t) : {e : Shape_spec.edge | e.a.x = ax && e.a.y = ay && e.b.x = bx && e.b.y = by} =
  { Shape_spec.a = { Shape_spec.x = ax; y = ay }; b = { Shape_spec.x = bx; y = by } }
let (any_ring @ total) (x : Bigint.t) (y : Bigint.t) (r : Shape_spec.ring) (p : Shape_spec.part) (o : Shape_spec.outline) :
    {l : Shape_spec.outline | l === (({ Shape_spec.x = x; y } :: r) :: p) :: o} = (({ Shape_spec.x = x; y } :: r) :: p) :: o
let (any_repair @ total) (fill : Shape_spec.fill) (kx : Bigint.t) (ky : Bigint.t) (o : Shape_spec.corner list list list) (l : Shape_spec.corner list) :
    {q : Question_spec.question | q === Question_spec.Repair (fill, kx, ky, o, l)} = Question_spec.Repair (fill, kx, ky, o, l)
let (any_remain @ total) (source : Map_spec.source) (least : Bigint.t) (drawn : Bigint.t option) (stored : Bigint.t option) (l : Map_spec.shape list) :
    {q : Question_spec.question | q === Question_spec.Remain (source, least, { Map_spec.drawn = drawn; stored } :: l)} = Question_spec.Remain (source, least, { Map_spec.drawn = drawn; stored } :: l)
let (any_body @ total) (kx : Bigint.t) (ky : Bigint.t) (size : Bigint.t) (grow : Bigint.t) (small : Bigint.t) (take : Map_spec.take) :
    {b : Map_spec.body | b.kx = kx && b.ky = ky && b.size = size && b.grow = grow && b.small = small && b.take === take} = { Map_spec.kx = kx; ky; size; grow; small; take }
let (any_map @ total) (x0 : Bigint.t) (y0 : Bigint.t) (dx : Bigint.t) (dy : Bigint.t) (rows : Bigint.t option list list) :
    {m : Map_spec.map | m.x0 = x0 && m.y0 = y0 && m.dx = dx && m.dy = dy && m.rows === rows} = { Map_spec.x0 = x0; y0; dx; dy; rows }
let (any_pixels @ total) (b : Map_spec.body) (m : Map_spec.map) (n : Map_spec.map) (o : Shape_spec.outline) : {q : Question_spec.question | q === Question_spec.Pixels (b, m, n, o)} = Question_spec.Pixels (b, m, n, o)
let (any_place @ total) (name : Bigint.t list option) (o : Shape_spec.outline) : {p : Meet_spec.place | p.name === name && p.land_ === o} = { Meet_spec.name = name; land_ = o }
let (any_places @ total) (how : Meet_spec.meet) (l : Shape_spec.outline list) (w : Meet_spec.place list) (v : Meet_spec.place list option) :
    {q : Question_spec.question | q === Question_spec.Places (how, l, w, v)} = Question_spec.Places (how, l, w, v)
let (any_water @ total) (o : Shape_spec.outline) (size : Bigint.t) (own : Bigint.t list option list) : {w : Census_spec.water | w.land_ === o && w.size_ = size && w.own === own} = { Census_spec.land_ = o; size_ = size; own }
let (any_point @ total) (x : Bigint.t) (y : Bigint.t) (kx : Bigint.t) (ky : Bigint.t) (size : Bigint.t option) (fields : Bigint.t list option list) :
    {p : Census_spec.point | p.px = x && p.py = y && p.pkx = kx && p.pky = ky && p.psize === size && p.fields === fields} = { Census_spec.px = x; py = y; pkx = kx; pky = ky; psize = size; fields }
let (any_records @ total) (reach : Bigint.t) (noarea : Census_spec.noarea) (keep : Census_spec.keep) (columns : Bigint.t list list) (census_columns : Bigint.t list list) (waters : Census_spec.water list) (points : Census_spec.point list) :
    {q : Question_spec.question | q === Question_spec.Records { Census_spec.reach = reach; noarea; keep; columns; census_columns; waters; points }} = Question_spec.Records { Census_spec.reach = reach; noarea; keep; columns; census_columns; waters; points }
let (any_merge @ total) (how : Meet_spec.meet) (join : Meet_spec.join) (l : Shape_spec.outline list) (k : Shape_spec.outline list) :
    {q : Question_spec.question | q === Question_spec.Merge (how, join, l, k)} = Question_spec.Merge (how, join, l, k)
(* A question without texts has no character that could be wrong, and a text of one letter is good; so both laws above speak of something. *)
let (repair_is_asked @ total) (fill : Shape_spec.fill) (kx : Bigint.t) (ky : Bigint.t) (o : Shape_spec.outline) (l : Shape_spec.corner list) :
    {u : unit | let q = Question_spec.Repair (fill, kx, ky, o, l) in Asked_laws.question_in (Asked_spec.asked q) === Some q} =
  let q = Question_spec.Repair (fill, kx, ky, o, l) in Asked_spec.in_unicode_def q; Asked_laws.asked_only q
let (a_letter @ total) (u : unit) : {w : unit | Asked_spec.all_letters [ 97Z ] && not (Asked_spec.all_letters [ 55_296Z ]) && not (Asked_spec.all_letters [ 1_114_112Z ])} =
  Asked_spec.all_letters_def [ 97Z ]; Asked_spec.all_letters_def [ 55_296Z ]; Asked_spec.all_letters_def [ 1_114_112Z ]; Asked_spec.all_letters_def []; Asked_spec.is_letter_def 97Z; Asked_spec.is_letter_def 55_296Z; Asked_spec.is_letter_def 1_114_112Z

(* {1 What both statements share, fixed by what it does}  The premises are written in numbers. No type or word of the laws stands in front of an input, so
   a law for fewer inputs is seen here. *)
let ( <= ) = Bigint.( <= )
let ( < ) = Bigint.( < )
let ( + ) = Bigint.( + )
let ( - ) = Bigint.( - )
let ( * ) = Bigint.( * )
let[@def transparent] side_from (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by : Bigint.t) : Shape_spec.edge = { Shape_spec.a = { Shape_spec.x = ax; y = ay }; b = { Shape_spec.x = bx; y = by } }

(* {2 Points of an edge}  k / n of the way from (ax, ay) to (bx, by), with 0 <= k <= n. *)
(* (x, y) is on the edge exactly when it is such a point; *)
let (on_edge_if @ total) (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by : Bigint.t) (x : Bigint.t) (y : Bigint.t) (k : Bigint.t)
    (n : {n : Bigint.t | 0Z < n && 0Z <= k && k <= n && n * x = n * ax + k * (bx - ax) && n * y = n * ay + k * (by - ay)}) : {u : unit | Shape_spec.on_edge (side_from ax ay bx by) x y} =
  Touch_laws.on_edge_by (side_from ax ay bx by) x y k n
let (on_edge_then @ total) (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by : Bigint.t) (x : Bigint.t) (y : {y : Bigint.t | Shape_spec.on_edge (side_from ax ay bx by) x y}) :
    {s : Touch_laws.share | 0Z < s.n_ && 0Z <= s.k_ && s.k_ <= s.n_ && s.n_ * x = s.n_ * ax + s.k_ * (bx - ax) && s.n_ * y = s.n_ * ay + s.k_ * (by - ay)} = Touch_laws.point_of_edge (side_from ax ay bx by) x y
(* two edges share a point exactly when there is one, i / n of the way on the one and j / n on the other; *)
let (share_if @ total) (e : Shape_spec.edge) (f : Shape_spec.edge) (i : Bigint.t) (j : Bigint.t)
    (n : {n : Bigint.t | 0Z < n && 0Z <= i && i <= n && 0Z <= j && j <= n && n * e.a.x + i * (e.b.x - e.a.x) = n * f.a.x + j * (f.b.x - f.a.x) && n * e.a.y + i * (e.b.y - e.a.y) = n * f.a.y + j * (f.b.y - f.a.y)}) :
    {u : unit | Shape_spec.share_point e f} =
  let m = { Parity_laws.on_g = i; on_e = j; over = n } in Parity_laws.is_meeting_def e f m; Touch_laws.share_by e f m
let (share_then @ total) (e : Shape_spec.edge) (f : {f : Shape_spec.edge | Shape_spec.share_point e f}) :
    {m : Parity_laws.meeting | 0Z < m.over && 0Z <= m.on_g && m.on_g <= m.over && 0Z <= m.on_e && m.on_e <= m.over
      && m.over * e.a.x + m.on_g * (e.b.x - e.a.x) = m.over * f.a.x + m.on_e * (f.b.x - f.a.x) && m.over * e.a.y + m.on_g * (e.b.y - e.a.y) = m.over * f.a.y + m.on_e * (f.b.y - f.a.y)} =
  let m = Touch_laws.shared_point e f in ghost_ (Parity_laws.is_meeting_def e f m); m
(* an edge enters a square exactly when a point of it is strictly within; *)
let[@def transparent] square_from (west : Bigint.t) (south : Bigint.t) (dx : Bigint.t) (dy : Bigint.t) : Shape_spec.box = { Shape_spec.west = west; east = west + dx; south; north = south + dy }
let[@def transparent] is_within (e : Shape_spec.edge) (west : Bigint.t) (south : Bigint.t) (dx : Bigint.t) (dy : Bigint.t) (k : Bigint.t) (n : Bigint.t) : bool =
  let x = n * e.a.x + k * (e.b.x - e.a.x) in let y = n * e.a.y + k * (e.b.y - e.a.y) in n * west < x && x < n * (west + dx) && n * south < y && y < n * (south + dy)
let (enters_if @ total) (e : Shape_spec.edge) (west : Bigint.t) (south : Bigint.t) (dx : Bigint.t) (dy : Bigint.t) (k : Bigint.t) (n : {n : Bigint.t | 0Z < n && 0Z <= k && k <= n && is_within e west south dx dy k n}) :
    {u : unit | Shape_spec.enters e (square_from west south dx dy)} =
  let q = square_from west south dx dy in Point_laws.strictly_in_def q n (n * e.a.x + k * (e.b.x - e.a.x)) (n * e.a.y + k * (e.b.y - e.a.y)); Point_laws.enters_by e q k n
let (enters_then @ total) (e : Shape_spec.edge) (west : Bigint.t) (south : Bigint.t) (dx : {d : Bigint.t | 0Z < d}) (dy : {d : Bigint.t | 0Z < d && Shape_spec.enters e (square_from west south dx d)}) :
    {s : Point_laws.spot | 0Z < s.n && 0Z <= s.k && s.k <= s.n && is_within e west south dx dy s.k s.n} =
  let q = square_from west south dx dy in let s = Point_laws.entering_point e q in ghost_ (Point_laws.strictly_in_def q s.n (s.n * e.a.x + s.k * (e.b.x - e.a.x)) (s.n * e.a.y + s.k * (e.b.y - e.a.y))); s
(* and it is near a point, which is (x / m, y / m), exactly when some point of it is at most [reach] mm away. With [kx] and [ky] mm to the degree and
   10^15 units to the degree, everything is in units of 10^-15 mm times m times n, and the square of the distance is that to the east and that to the north. *)
(* n times the way from the point of the edge to p, in one direction, where the edge goes from a to b. *)
let[@def] away (n : Bigint.t) (p : Bigint.t) (a : Bigint.t) (b : Bigint.t) (k : Bigint.t) : Bigint.t = n * p - (n * a + k * (b - a))
let[@def transparent] is_close (kx : Bigint.t) (ky : Bigint.t) (reach : Bigint.t) (m : Bigint.t) (e : Shape_spec.edge) (x : Bigint.t) (y : Bigint.t) (k : Bigint.t) (n : Bigint.t) : bool =
  Shape_spec.square (away n (kx * x) (m * kx * e.a.x) (m * kx * e.b.x) k) + Shape_spec.square (away n (ky * y) (m * ky * e.a.y) (m * ky * e.b.y) k) <= Shape_spec.square (n * (m * reach * 1_000_000_000_000_000Z))
let (near_if @ total) (kx : Bigint.t) (ky : Bigint.t) (reach : Bigint.t) (m : Bigint.t) (e : Shape_spec.edge) (x : Bigint.t) (y : Bigint.t) (k : Bigint.t)
    (n : {n : Bigint.t | 0Z < n && 0Z <= k && k <= n && is_close kx ky reach m e x y k n}) : {u : unit | Shape_spec.is_near kx ky reach m e x y} =
  Shape_spec.on_ground_def kx ky m e; let g = Shape_spec.on_ground kx ky m e in away_def n (kx * x) g.a.x g.b.x k; away_def n (ky * y) g.a.y g.b.y k; Word_laws.near_by kx ky reach m e x y k n
let (near_then @ total) (kx : Bigint.t) (ky : Bigint.t) (reach : {r : Bigint.t | 0Z <= r}) (m : {m : Bigint.t | 0Z < m}) (e : Shape_spec.edge) (x : Bigint.t) (y : {y : Bigint.t | Shape_spec.is_near kx ky reach m e x y}) :
    {s : Point_laws.spot | 0Z < s.n && 0Z <= s.k && s.k <= s.n && is_close kx ky reach m e x y s.k s.n} =
  let s = Word_laws.near_point kx ky reach m e x y in
  ghost_ (Shape_spec.on_ground_def kx ky m e; let g = Shape_spec.on_ground kx ky m e in away_def s.n (kx * x) g.a.x g.b.x s.k; away_def s.n (ky * y) g.a.y g.b.y s.k); s
let (square_is @ total) (v : Bigint.t) : {u : unit | Shape_spec.square v = v * v} = Shape_spec.square_def v
(* The premises are met: by the end of an edge, and by its middle. *)
let (first_end @ total) (e : Shape_spec.edge) (kx : Bigint.t) (ky : Bigint.t) (reach : Bigint.t) :
    {u : unit | Shape_spec.on_edge e e.a.x e.a.y && Shape_spec.share_point e e && Shape_spec.is_near kx ky reach 1Z e e.a.x e.a.y} =
  on_edge_if e.a.x e.a.y e.b.x e.b.y e.a.x e.a.y 0Z 1Z; share_if e e 0Z 0Z 1Z;
  away_def 1Z (kx * e.a.x) (1Z * kx * e.a.x) (1Z * kx * e.b.x) 0Z; away_def 1Z (ky * e.a.y) (1Z * ky * e.a.y) (1Z * ky * e.b.y) 0Z; Shape_spec.square_def 0Z;
  let r = 1Z * (1Z * reach * 1_000_000_000_000_000Z) in Shape_spec.square_def r; Distance_laws.square_up r; near_if kx ky reach 1Z e e.a.x e.a.y 0Z 1Z
let (middle_within @ total) (x : Bigint.t) (y : Bigint.t) : {u : unit | Shape_spec.enters (side_from (x - 1Z) y (x + 1Z) y) (square_from (x - 1Z) (y - 1Z) 2Z 2Z)} = enters_if (side_from (x - 1Z) y (x + 1Z) y) (x - 1Z) (y - 1Z) 2Z 2Z 1Z 2Z

(* {2 In and out}  A point (x / n, y / n) is asked for as (x, y) in the outline taken n times, and it does not matter over which n it is written. On the straight way from
   a point that is in an outline to one that is not there is a point of an edge: so the ray to the east is only a way to count. *)
let (by_odd_is @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u : unit | Shape_spec.in_outline o x y === Plain.by_odd o x y} =
  Plain_laws.there_told Shape_spec.Odd o x y; Plain.is_there_def Shape_spec.Odd o x y; Shape_spec.is_filled_def Shape_spec.Odd o x y
let (any_n @ total) (n : {n : Bigint.t | 0Z < n}) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain.by_odd (Shape_spec.outline_times n o) (n * x) (n * y) === Plain.by_odd o x y} =
  let w = { Sort_laws.x_ = n * x; y_ = n * y; n_ = n } in by_odd_is (Shape_spec.outline_times n o) (n * x) (n * y); by_odd_is o x y; In_laws.outline_in w o; Parity_laws.outline_whole n o x y
let (way_out @ total) (n : {n : Bigint.t | 0Z < n}) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) (u : Bigint.t)
    (v : {v : Bigint.t | Plain.by_odd (Shape_spec.outline_times n o) x y && not (Plain.by_odd (Shape_spec.outline_times n o) u v)}) :
    {h : Parity_laws.hit | Parity_laws.outline_has o h.of_ && (let e = h.of_ in let m = h.at_ in 0Z < m.over && 0Z <= m.on_g && m.on_g <= m.over && 0Z <= m.on_e && m.on_e <= m.over
      && m.over * x + m.on_g * (u - x) = m.over * (n * e.a.x) + m.on_e * (n * e.b.x - n * e.a.x) && m.over * y + m.on_g * (v - y) = m.over * (n * e.a.y) + m.on_e * (n * e.b.y - n * e.a.y))} =
  let g = side_from x y u v in
  ghost_ (by_odd_is (Shape_spec.outline_times n o) x y; by_odd_is (Shape_spec.outline_times n o) u v; In_laws.outline_in { Sort_laws.x_ = x; y_ = y; n_ = n } o; In_laws.outline_in { Sort_laws.x_ = u; y_ = v; n_ = n } o);
  let h = Parity_laws.outline_hit n g o in ghost_ (Parity_laws.times_def n h.of_; Parity_laws.is_meeting_def g (Parity_laws.times n h.of_) h.at_); h

(* {2 Areas}  The plane is cut into cells. A point (x / n, y / n) is strictly within one cell, or in none; *)
let[@def transparent] point_at (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) : Sort_laws.height_spot = { Sort_laws.x_ = x; y_ = y; n_ = n }
let (one_cell @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) :
    {u : unit | let k = Row_laws.having (Cell_spec.cells_of o) (point_at x y n) in k = 0Z || k = 1Z} = Area_laws.once_told o (point_at x y n)
let (its_number @ total) (l : Cell_spec.cell list) (x : Bigint.t) (n : {n : Bigint.t | 0Z < n}) (y : {y : Bigint.t | Row_laws.having l (point_at x y n) <> 0Z}) :
    {i : Bigint.t | 0Z <= i && Area_laws.in_cell l i (point_at x y n)} = Area_laws.find_cell l (point_at x y n)
(* the points of a cell are all in the shape or all out of it, in each of the three ways, as the second statement says it of points; *)
let (all_of_cell @ total) (fill : Shape_spec.fill) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) (i : {i : Bigint.t | Area_laws.in_cell (Cell_spec.cells_of o) i (point_at x y n)}) :
    {u : unit | Cell_spec.is_in fill (Area_laws.held_at (Cell_spec.cells_of o) i) === Plain.is_there fill (Shape_spec.outline_times n o) x y && Area_laws.area_at (Cell_spec.cells_of o) i} =
  Area_laws.cell_told fill o (point_at x y n) i; Plain_laws.there_told fill (Shape_spec.outline_times n o) x y
(* and a point in no cell is out of the shape, or on one of the lines of the outline. These are a list that depends on the outline alone, and each is a line. *)
let (no_cell @ total) (fill : Shape_spec.fill) (o : Shape_spec.outline) (x : Bigint.t) (n : {n : Bigint.t | 0Z < n}) (y : {y : Bigint.t | Row_laws.having (Cell_spec.cells_of o) (point_at x y n) = 0Z}) :
    {u : unit | not (Plain.is_there fill (Shape_spec.outline_times n o) x y) || Cell_laws.on_lines (Area_laws.lines_of o) (point_at x y n)} =
  Plain_laws.there_told fill (Shape_spec.outline_times n o) x y; if Cell_laws.on_lines (Area_laws.lines_of o) (point_at x y n) then () else Area_laws.outside_told fill o (point_at x y n)
let (true_lines @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) : {u : unit | Cell_laws.true_lines (Area_laws.lines_of o) && Cell_laws.true_lines (Area_laws.lines_of_both o p)} = Line_laws.true_told o p
(* The area of a cell is not below 0. *)
let rec (no_area_below_0 @ total) (l : {l : Cell_spec.cell list | Good_laws.all_good l}) (i : Bigint.t) :
    {u : unit | match Held_laws.cell_at l i with None -> true | Some c -> let f = Cell_spec.cell_area c in 0Z <= f.n && 0Z < f.d} =
  Good_laws.all_good_def l; Held_laws.cell_at_def l i; match l with [] -> () | c :: rest -> if i = 0Z then Good_laws.area_up c else no_area_below_0 rest (Bigint.( - ) i 1Z)
let (areas_up @ total) (o : Shape_spec.outline) (i : Bigint.t) :
    {u : unit | match Held_laws.cell_at (Cell_spec.cells_of o) i with None -> true | Some c -> let f = Cell_spec.cell_area c in 0Z <= f.n && 0Z < f.d} = Area_laws.cells_good o; no_area_below_0 (Cell_spec.cells_of o) i
(* The three ways are the same when they are for all points that are on none of the lines, and else there is a cell with an area and a point in it for which they
   are not, and so for all points of this cell. *)
let[@def transparent] ways_agree (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) (n : Bigint.t) : bool =
  let q = Shape_spec.outline_times n o in
  (if Plain.is_there Shape_spec.Odd q x y then Plain.is_there Shape_spec.Round q x y && Plain.is_there Shape_spec.Side q x y else not (Plain.is_there Shape_spec.Round q x y) && not (Plain.is_there Shape_spec.Side q x y))
let (three_told @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) (n : Bigint.t) :
    {u : unit | let q = Shape_spec.outline_times n o in Shape_spec.is_filled Shape_spec.Odd q x y === Plain.is_there Shape_spec.Odd q x y && Shape_spec.is_filled Shape_spec.Round q x y === Plain.is_there Shape_spec.Round q x y && Shape_spec.is_filled Shape_spec.Side q x y === Plain.is_there Shape_spec.Side q x y} =
  let q = Shape_spec.outline_times n o in Plain_laws.there_told Shape_spec.Odd q x y; Plain_laws.there_told Shape_spec.Round q x y; Plain_laws.there_told Shape_spec.Side q x y
let (same_ways @ total) (o : {o : Shape_spec.outline | Cell_spec.all_alike (Cell_spec.cells_of o)}) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) :
    {u : unit | ways_agree o x y n || Cell_laws.on_lines (Area_laws.lines_of o) (point_at x y n)} =
  three_told o x y n; if Cell_laws.on_lines (Area_laws.lines_of o) (point_at x y n) then () else Area_laws.same_told o (point_at x y n)
let (other_ways @ total) (o : {o : Shape_spec.outline | not (Cell_spec.all_alike (Cell_spec.cells_of o))}) :
    {r : Area_laws.inside | let w = r.at_spot in 0Z < w.n_ && Area_laws.in_cell (Cell_spec.cells_of o) r.cell_no w && Area_laws.area_at (Cell_spec.cells_of o) r.cell_no && not (ways_agree o w.x_ w.y_ w.n_)} =
  let r = Area_laws.unlike_told o in ghost_ (let w = r.at_spot in three_told o w.x_ w.y_ w.n_; Area_laws.cell_told Shape_spec.Odd o w r.cell_no); r
(* Two outlines share an area when a cell with an area has a point that is in both, and else no point is in both, but for points on the lines of the two. *)
let (common_area @ total) (o : Shape_spec.outline) (p : {p : Shape_spec.outline | Cell_spec.share_area o p}) :
    {r : Area_laws.inside | let w = r.at_spot in 0Z < w.n_ && Area_laws.in_cell (Cell_spec.cells_of_both o p) r.cell_no w && Area_laws.area_at (Cell_spec.cells_of_both o p) r.cell_no
      && Plain.by_odd (Shape_spec.outline_times w.n_ o) w.x_ w.y_ && Plain.by_odd (Shape_spec.outline_times w.n_ p) w.x_ w.y_} =
  let r = Area_laws.shared_told o p in ghost_ (let w = r.at_spot in by_odd_is (Shape_spec.outline_times w.n_ o) w.x_ w.y_; by_odd_is (Shape_spec.outline_times w.n_ p) w.x_ w.y_); r
let (all_in_common @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) (i : {i : Bigint.t | Area_laws.in_cell (Cell_spec.cells_of_both o p) i (point_at x y n)}) :
    {u : unit | let h = (Area_laws.held_at (Cell_spec.cells_of_both o p) i).odd in Cell_spec.one_of_first h === Plain.by_odd (Shape_spec.outline_times n o) x y && Cell_spec.one_of_second h === Plain.by_odd (Shape_spec.outline_times n p) x y
      && Area_laws.area_at (Cell_spec.cells_of_both o p) i} =
  Area_laws.both_told o p (point_at x y n) i; by_odd_is (Shape_spec.outline_times n o) x y; by_odd_is (Shape_spec.outline_times n p) x y
let (no_common_area @ total) (o : Shape_spec.outline) (p : {p : Shape_spec.outline | not (Cell_spec.share_area o p)}) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) :
    {u : unit | not (Plain.by_odd (Shape_spec.outline_times n o) x y && Plain.by_odd (Shape_spec.outline_times n p) x y) || Cell_laws.on_lines (Area_laws.lines_of_both o p) (point_at x y n)} =
  by_odd_is (Shape_spec.outline_times n o) x y; by_odd_is (Shape_spec.outline_times n p) x y; if Cell_laws.on_lines (Area_laws.lines_of_both o p) (point_at x y n) then () else Area_laws.apart_told o p (point_at x y n)
(* Two outlines that touch have a point in common: one that is in each of them or on one of its edges. *)
let (point_in_common @ total) (o : Shape_spec.outline) (p : {p : Shape_spec.outline | Shape_spec.touches o p}) :
    {w : Sort_laws.height_spot | 0Z < w.n_ && (Plain.by_odd (Shape_spec.outline_times w.n_ o) w.x_ w.y_ || Common_laws.on_one_at w (Shape_spec.all_edges o))
      && (Plain.by_odd (Shape_spec.outline_times w.n_ p) w.x_ w.y_ || Common_laws.on_one_at w (Shape_spec.all_edges p))} =
  let w = Common_laws.point_in_common o p in ghost_ (Common_laws.belongs_at_def o w; Common_laws.belongs_at_def p w); w
(* When an edge of the one shares a point with an edge of the other, or an edge of the one begins at a point that belongs to the other, they touch: in whatever part or ring that edge is. *)
let (one_edge @ total) (d : Shape_spec.edge) (e : {e : Shape_spec.edge | Parity_laws.same_edge d e}) : {u : unit | d === e} = ()
let rec (corner_found @ total) (k : Shape_spec.edge list) (o : Shape_spec.outline) (e : {e : Shape_spec.edge | Parity_laws.has_edge k e && Shape_spec.belongs o e.a.x e.a.y}) : {u : unit | Shape_spec.corner_in k o} =
  Parity_laws.has_edge_def k e; Shape_spec.corner_in_def k o; match k with [] -> () | d :: rest -> if Parity_laws.same_edge d e then one_edge d e else corner_found rest o e
let rec (edge_met @ total) (e : Shape_spec.edge) (l : Shape_spec.edge list) (f : {f : Shape_spec.edge | Parity_laws.has_edge l f && Shape_spec.share_point e f}) : {u : unit | Shape_spec.meets_one e l} =
  Parity_laws.has_edge_def l f; Shape_spec.meets_one_def e l; match l with [] -> () | d :: rest -> if Parity_laws.same_edge d f then one_edge d f else edge_met e rest f
let rec (edge_found @ total) (k : Shape_spec.edge list) (l : Shape_spec.edge list) (e : {e : Shape_spec.edge | Parity_laws.has_edge k e}) (f : {f : Shape_spec.edge | Parity_laws.has_edge l f && Shape_spec.share_point e f}) : {u : unit | Shape_spec.edges_meet k l} =
  Parity_laws.has_edge_def k e; Shape_spec.edges_meet_def k l; match k with [] -> () | d :: rest -> if Parity_laws.same_edge d e then begin one_edge d e; edge_met e l f end else edge_found rest l e f
let (touch_by_edge @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) (e : {e : Shape_spec.edge | Parity_laws.has_edge (Shape_spec.all_edges o) e}) (f : {f : Shape_spec.edge | Parity_laws.has_edge (Shape_spec.all_edges p) f && Shape_spec.share_point e f}) :
    {u : unit | Shape_spec.touches o p} = Shape_spec.touches_def o p; edge_found (Shape_spec.all_edges o) (Shape_spec.all_edges p) e f
let (touch_by_corner @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) (e : {e : Shape_spec.edge | Parity_laws.has_edge (Shape_spec.all_edges o) e && Shape_spec.belongs p e.a.x e.a.y}) :
    {u : unit | Shape_spec.touches o p && Shape_spec.touches p o} = Shape_spec.touches_def o p; Shape_spec.touches_def p o; corner_found (Shape_spec.all_edges o) p e
(* The area of the cell between two sides and the heights a / q and b / q adds up when it is cut at a height, and is that of no smaller and no larger rectangle: only
   the sum of thinner and thinner rectangles is so. The width at a height is w.rise e.rise q times the way from the one side to the other. *)
let (cell_from_sides @ total) (w : Cell_spec.side) (e : Cell_spec.side) (q : Bigint.t) (a : Bigint.t) (b : Bigint.t) :
    {u : unit | Area_adds.area_between w e q a b === Cell_spec.cell_area (Area_adds.between_sides w e (Cell_spec.height a q) (Cell_spec.height b q))} = Area_adds.area_between_def w e q a b
let (sides_of_cell @ total) (w : Cell_spec.side) (e : Cell_spec.side) (a : Cell_spec.item) (b : Cell_spec.item) :
    {u : unit | let c = Area_adds.between_sides w e a b in let m = Cell_spec.mid_above a b in let d = Cell_spec.mid_below a b in c.bottom === a && c.top === b
      && c.to_west === { Cell_spec.above = 0Z - (w.cut * d + m * w.lean); below = w.rise; of_ = w } && c.to_east === { Cell_spec.above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e }} =
  Area_adds.between_sides_def w e a b; Area_adds.at_mid_def w a b; Area_adds.at_mid_def e a b
let (width_is @ total) (w : Cell_spec.side) (e : Cell_spec.side) (a : Bigint.t) (q : Bigint.t) :
    {u : unit | Area_adds.width w e (Cell_spec.height a q) = (e.cut * w.rise - w.cut * e.rise) * q + (e.lean * w.rise - w.lean * e.rise) * a} =
  let h = Cell_spec.height a q in Cell_spec.height_def a q; Area_adds.width_def w e h; Area_adds.lead_def w e; Area_adds.slope_def w e; Area_adds.mixed__def (Area_adds.lead w e) (Area_adds.slope w e) q a
let (areas_add @ total) (w : Cell_spec.side) (e : Cell_spec.side) (q : Bigint.t) (a : Bigint.t) (m : Bigint.t) (b : Bigint.t) :
    {u : unit | let f = Area_adds.area_between w e q a m in let g = Area_adds.area_between w e q m b in let h = Area_adds.area_between w e q a b in f.n + g.n = h.n && f.d = h.d && g.d = h.d} = ghost_ (Area_adds.areas_add w e q a m b)
let (as_rectangles @ total) (w : Cell_spec.side) (e : Cell_spec.side) (q : {q : Bigint.t | 0Z < q}) (a : Bigint.t) (b : {b : Bigint.t | a <= b})
    (low : {l : Bigint.t | l <= Area_adds.width w e (Cell_spec.height a q) && l <= Area_adds.width w e (Cell_spec.height b q)}) (high : {h : Bigint.t | Area_adds.width w e (Cell_spec.height a q) <= h && Area_adds.width w e (Cell_spec.height b q) <= h}) :
    {u : unit | let f = Area_adds.area_between w e q a b in (2Z * (low * q)) * ((b - a) * q) <= f.n && f.n <= (2Z * (high * q)) * ((b - a) * q) && f.d = (w.rise * e.rise) * (2Z * (q * q)) * (q * q)} = ghost_ (Area_adds.squeezed w e q a b low high)
(* The cells of the program have this form: between the sides that they name, with the two heights put over one number q. The two fractions are the same one. *)
let[@def transparent] has_form (c : Cell_spec.cell) : bool =
  let q = c.bottom.below * c.top.below in let a = c.bottom.above * c.top.below in let b = c.top.above * c.bottom.below in
  let f = Cell_spec.cell_area c in let g = Area_adds.area_between c.to_west.of_ c.to_east.of_ q a b in 0Z < q && a <= b && g.n = (q * q) * f.n && g.d = (q * q) * f.d
let rec (each_has_form @ total) (l : {l : Cell_spec.cell list | Good_laws.all_good l}) (i : Bigint.t) : {u : unit | match Held_laws.cell_at l i with None -> true | Some c -> has_form c} = ghost_ (
  Good_laws.all_good_def l; Held_laws.cell_at_def l i;
  match l with [] -> () | c :: rest -> if i = 0Z then begin Area_adds.in_form c; Area_adds.over_both_def c; Area_adds.low_over_def c; Area_adds.high_over_def c end else each_has_form rest (Bigint.( - ) i 1Z))
let (cells_have_form @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) (i : Bigint.t) :
    {u : unit | (match Held_laws.cell_at (Cell_spec.cells_of o) i with None -> true | Some c -> has_form c) && (match Held_laws.cell_at (Cell_spec.cells_of_both o p) i with None -> true | Some c -> has_form c)} = ghost_ (
  Area_laws.cells_good o; Area_laws.cells_good_both o p; each_has_form (Cell_spec.cells_of o) i; each_has_form (Cell_spec.cells_of_both o p) i)
(* What / and mod of Bigint give, for every number and every divisor above 0: x / s is q exactly when q s <= x < q s + s, and x mod s is what is left. *)
let (division @ total) (x : Bigint.t) (s : {s : Bigint.t | 0Z < s}) : {u : unit | (Bigint.( / ) x s) * s <= x && x < (Bigint.( / ) x s) * s + s && Bigint.( mod ) x s = x - (Bigint.( / ) x s) * s} = ()
let (one_quotient @ total) (x : Bigint.t) (s : {s : Bigint.t | 0Z < s}) (q : {q : Bigint.t | q * s <= x && x < q * s + s}) : {u : unit | q = (Bigint.( / ) x s)} =
  let d = q - (Bigint.( / ) x s) in let _ : {u : unit | d * s = q * s - (Bigint.( / ) x s) * s} = () in
  if 1Z <= d then Distance_laws.not_below s (d - 1Z) else if d <= 0Z - 1Z then Distance_laws.not_below s (0Z - 1Z - d) else ()
(* Square centimetres are the nearest whole number, a half up: [r] is the largest one that is at most v + 1/2, for v = kx ky p / (100 10^30 q). *)
let (nearest_cm2 @ total) (kx : Bigint.t) (ky : Bigint.t) (p : Bigint.t) (q : {q : Bigint.t | 0Z < q}) :
    {u : unit | let r = Cell_spec.in_cm2 kx ky { Cell_spec.n = p; d = q } in let whole = 100_000_000_000_000_000_000_000_000_000_000Z * q in
      2Z * whole * r <= 2Z * (kx * ky * p) + whole && 2Z * (kx * ky * p) + whole < 2Z * whole * (r + 1Z)} = Touch_laws.cm2_told kx ky { Cell_spec.n = p; d = q }

(* {2 Texts}  A number is written with the digits that give it back, and without a 0 in front. *)
let (digits_of @ total) (v : {v : Bigint.t | 0Z <= v}) :
    {u : unit | let l = Text_order.decimal v [] in Word_laws.reads 0Z l = v && Word_laws.digits_only l && (match l with [] -> false | c :: _ -> (c = 48Z) === (v = 0Z))} = Word_laws.decimal_is v
(* The names of a list in order: each comes before the next, so none is there twice, and they are the known names of the list. *)
let (in_order_is @ total) (l : Bigint.t list option list) (n : Bigint.t list) :
    {u : unit | Group_laws.growing (Text_order.in_order l) && Census_spec.has_name (Text_order.in_order l) n === Group_laws.among l n} = Group_laws.ordered_told l n
(* Of two texts one comes before the other, or they are the same, and what comes before what comes before is before. *)
let (one_before @ total) (a : Bigint.t list) (b : Bigint.t list) :
    {u : unit | (if Text_order.same_text a b then a === b && not (Text_order.earlier a b) else Text_order.earlier a b || Text_order.earlier b a) && not (Text_order.earlier a b && Text_order.earlier b a)} = Group_laws.one_earlier a b
let (before_all @ total) (a : Bigint.t list) (b : {b : Bigint.t list | Text_order.earlier a b}) (c : {c : Bigint.t list | Text_order.earlier b c}) : {u : unit | Text_order.earlier a c} = Group_laws.earlier_on a b c
let (three_texts @ total) (u : unit) : {w : unit | Text_order.earlier [] [ 66Z ] && Text_order.earlier [ 66Z ] [ 97Z ] && Text_order.earlier [ 97Z ] [ 97Z; 98Z ]} =
  Text_order.earlier_def [] [ 66Z ]; Text_order.earlier_def [ 66Z ] [ 97Z ]; Text_order.earlier_def [ 97Z ] [ 97Z; 98Z ]; Text_order.earlier_def [] [ 98Z ]

(* {2 Pairs and groups}  Body i and pond j are a pair exactly when both are there and meet, by the second statement. *)
let (is_pair @ total) (how : Meet_spec.meet) (bodies : Shape_spec.corner list list list list) (ponds : Shape_spec.corner list list list list) (i : Bigint.t) (j : Bigint.t) :
    {u : unit | Plain_lists.tied_to (Meet_spec.pairs how bodies 1Z ponds) i j ===
      (1Z <= i && i <= Plain.amount bodies && 1Z <= j && j <= Plain.amount ponds && Plain_lists.do_meet how (Plain_lists.outline_with bodies i) (Plain_lists.outline_with ponds j))} =
  Word_laws.pairs_told how bodies 1Z ponds i j; Lists_laws.meet_agrees how (Plain_lists.outline_with bodies i) (Plain_lists.outline_with ponds j)
(* What is tied to a group: it has the group, no pair has one end in it and the other not, and it is in every list for which this holds. *)
let (tied_is @ total) (g : Bigint.t list) (l : Meet_spec.pair list) : {u : unit | Group_laws.all_in g (Meet_spec.tied g l) && Group_laws.closed (Meet_spec.tied g l) l} = Group_laws.tied_told g l
let (tied_only @ total) (g : Bigint.t list) (l : Meet_spec.pair list) (h : {h : Bigint.t list | Group_laws.all_in g h && Group_laws.closed h l}) : {u : unit | Group_laws.all_in (Meet_spec.tied g l) h} = Group_laws.tied_least g l h
let (any_pair @ total) (i : Bigint.t) (j : Bigint.t) : {p : Meet_spec.pair | p.body = i && p.pond = j} = { Meet_spec.body = i; pond = j }

(* {1 The order of the reasons}  A question is refused for reason k of its section exactly when this reason holds and none before it does. *)
let rec (first_is @ total) (q : Question_spec.question) (from : {f : Bigint.t | 1Z <= f}) :
    {u : unit | let k = Plain.first_against q from in k = 0Z || (from <= k && k <= 8Z && Plain.is_against q k)} =
  Plain.first_against_def q from; if Bigint.( < ) 8Z from then () else if Plain.is_against q from then () else first_is q (Bigint.( + ) from 1Z)
[@@decreases if Bigint.( < ) 8Z from then 0Z else Bigint.( - ) 9Z from]
let rec (none_sooner @ total) (q : Question_spec.question) (from : {f : Bigint.t | 1Z <= f}) (j : {j : Bigint.t | from <= j && j <= 8Z && Plain.is_against q j}) :
    {u : unit | let k = Plain.first_against q from in 1Z <= k && k <= j} =
  Plain.first_against_def q from; first_is q from; if Plain.is_against q from then () else if Bigint.( < ) 8Z from then () else begin first_is q (Bigint.( + ) from 1Z); none_sooner q (Bigint.( + ) from 1Z) j end
[@@decreases if Bigint.( < ) 8Z from then 0Z else Bigint.( - ) 9Z from]
let (refused_for @ total) (q : Question_spec.question) (j : {j : Bigint.t | 1Z <= j && j <= 8Z && Plain.is_against q j}) :
    {u : unit | let r = Plain.refused_with q in let s = 10Z * Plain.section q in s <= r && r < s + j && Plain.is_against q (r - s + 1Z)} =
  Plain.refused_with_def q; first_is q 1Z; none_sooner q 1Z j
let (taken_when @ total) (q : {q : Question_spec.question | Plain.refused_with q = 0Z}) (j : {j : Bigint.t | 1Z <= j && j <= 8Z}) : {u : unit | not (Plain.is_against q j)} =
  Plain.section_def q; if Plain.is_against q j then refused_for q j else ()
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
cp $here/run.ml $here/words.ml $here/letters.ml $out/; cd $out; for m in contract letters words; do $voxc $strict -c $m.ml; done
# Every function is total, also one that nothing uses, and no name is given twice or hides another one. Each word that these files define has its equation
# in words.ml or letters.ml, with the text of the definition. The names come from the syntax tree of the compiler. In the first ten files every value is such
# a word; in the others there are laws too.
"$python" -I -B $native/$here/marks.py "${own[@]}" words.ml letters.ml -- contract.ml "${shared[@]}" -- words.ml letters.ml \
  -- {shape_spec,map_spec,text_order,census_spec,question_spec,asked_spec,text_spec,plain,plain_maps,plain_lists}.ml \
  -- {cell_spec,meet_spec,text_laws,whole_laws,reading,program,asked_laws,area_laws,cell_laws,row_laws,held_laws,good_laws,sort_laws,point_laws,parity_laws}.ml \
  {in_laws,plain_laws,distance_laws,touch_laws,common_laws,area_adds,group_laws,word_laws}.ml
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o $here
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/$here/$t.py $out/$here; done
finish
