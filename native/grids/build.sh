#!/bin/bash -p
# Checks everything, links the runner to native/build/grids/grids, and tests it. order.txt has the files in their order:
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/grids; vox=$native/../.tools/vox; here=grids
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
# The compiler takes settings from this file beside its library, a preprocessor among them. trusted.py looks for it below .tools of this folder only.
[ ! -e "$where/ocaml_compiler_internal_params" ] && [ ! -L "$where/ocaml_compiler_internal_params" ] || { echo "a file with settings of the compiler: $where/ocaml_compiler_internal_params"; exit 1; }
# The interpreter of trusted.py, marks.py and the tests is the one at this place. It has no checksum, as it is made of many files.
python=/opt/homebrew/bin/python3; [ -z "$PYTHON" ] || [ "$PYTHON" = $python ] || { python=$PYTHON; other="$other python $PYTHON"; }
echo "$python $("$python" -I --version)"
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler, solver or interpreter:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0; }
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec basic_spec land_spec years_spec series_spec small_spec profile_spec join_spec outline_spec cell_spec grid_spec question_spec asked_spec reading text_spec scan text_laws point_laws parity_laws sort_laws slab_laws row_laws cell_laws side_laws good_laws held_laws in_laws area_laws line_laws plain plain_land plain_years plain_series plain_small plain_profile plain_join plain_grid plain_laws land_laws years_laws series_laws small_laws profile_laws cuts_laws join_laws twice_laws few_laws lost_laws grid_laws left_laws cover_laws inside_laws plain_said said_laws word_laws quick_sides quick_sums quick_grid quick_join quick program whole_laws same_laws"
[ "$(tr '\n' ' ' < $here/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# The names of the files, letter by letter. A file that is not in this list could stand for another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / $here/order.txt) run words; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo __pycache__)
strange=$(ls -A $here | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in $here zones areas trusted.py $(sed '/^vox/d; s/$/.ml/; /^zones/!s#^#'$here'/#' $here/order.txt) $here/{run,words}.ml $here/{marks,model,examples,effects,runner_test}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# A name of a module means one file only: no two files have the same name, none has that of a module of the compiler, and no file of this folder holds a
# module, also one without a name, but for the short name View. Else a module in an opened file could stand in front of the program that the contract
# speaks of. Only files are opened. Attributes are the four in use here, written in one way, and there are no extensions.
twice=$(sed 's#.*/##' $here/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat $here/order.txt) run words contract; do
  b=${m##*/}; { [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ]; } || { echo "$b has the name of a module of the compiler"; exit 1; }
  case $m in */* | contract) ;; *) if grep -HnE '\<(module|include|functor|struct|sig)\>' $here/$m.ml | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
    if [ "$m" != words ] && sed 's/^open [A-Z][a-z_]*$//' $here/$m.ml | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
    if sed -E 's/\[@def( transparent)?\]|\[@@decreases |\[@@inductive\]//g' $here/$m.ml | grep -nE '\[[[:space:]]*[@%]|\{%|\[$'; then echo "$m.ml has an attribute or an extension that is not allowed"; exit 1; fi ;; esac
done
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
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
run_sum=$(shasum -a 256 $here/run.ml); [ "${run_sum%% *}" = b3f0ca60d4e74dd0b1d21b5874b40a707b507fd9d738ad8a977d0bdeed5e756a ] || { echo "run.ml has changed: $run_sum"; exit 1; }
# What the words of the second statement mean. This is a part of the contract below, in a file of its own because of its length.
words=$(shasum -a 256 $here/words.ml); [ "${words%% *}" = dbc81e4c23c865e25094386d633640dd3164ac5c78b24c8d18ee0bff6785c667 ] || { echo "words.ml has changed: $words"; exit 1; }
# The tests and marks.py, which end without an error when they are empty: these are the texts that were read.
while IFS= read -r line; do
  known=${line%% *}; file=${line#* }; sum=$(shasum -a 256 "$here/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file has changed: $sum"; exit 1; }
done <<END
480c27e35bc0ece43b4aa2ff5b3e2e4e48ac06a1b9e3f1053b4f7c6cb61fe175 examples.py
27c9922438515fa417a81ac72ac4145d3366e284e98b5d463859c4700352d451 effects.py
947800cf3a03ebaf6f36b650c2e3eaf45bdee0bca4f3ee53a907ca06bab2bdc1 runner_test.py
4e707d53ea92681a98306483e58ff6d46d0419ebf11416765e63905dd1c5274e model.py
39434788f50453d29509adef7461fbbb585baa507850eb98f8d482ebd727d9cd marks.py
END
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
cat > $out/contract.ml <<'END'
(* What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. All names are full and nothing is opened: a module
   inside a file of the proof could otherwise stand in front of the program. What the words mean is in words.ml. *)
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

(* {1 Which question a line asks}  The numbers are a question exactly when they are what [asked] writes for one that [is_question] takes, and then it is this
   one. The first law stands before the others because Vox takes a question that can be missing only after a statement about a question. *)
let (itself @ total) (q : Question_spec.question) : {u : unit | q === q} = ()
let (is_asked @ total) (v : Bigint.t list) :
    {u : unit | match Said_laws.question_in v with None -> true | Some q -> Asked_spec.asked q === v && Asked_spec.is_question q} = Said_laws.asked_is v
let (only_asked @ total) (q : {q : Question_spec.question | Asked_spec.is_question q}) : {u : unit | Said_laws.question_in (Asked_spec.asked q) === Some q} = Said_laws.asked_only q
(* No type of a question leaves anything out: each can be made from any parts. *)
let (any_ring @ total) (x : Bigint.t) (y : Bigint.t) (r : Outline_spec.ring) (p : Outline_spec.part) (o : Outline_spec.outline) :
    {l : Outline_spec.outline | l === (({ Outline_spec.x = x; y } :: r) :: p) :: o} = (({ Outline_spec.x = x; y } :: r) :: p) :: o
let (any_grid @ total) (parts : bool) (fill : bool) (side : Bigint.t) (least : Bigint.t) (o : Outline_spec.corner list list list) :
    {q : Question_spec.question | q === Question_spec.Cells { Question_spec.by_parts = parts; fill; side; least_part = least; land_ = o }} =
  Question_spec.Cells { Question_spec.by_parts = parts; fill; side; least_part = least; land_ = o }
let (any_crops @ total) (over : Bigint.t) (crops : Bigint.t list) (cells : Bigint.t option list list) : {q : Question_spec.question | q === Question_spec.Crops (over, crops, cells)} = Question_spec.Crops (over, crops, cells)
let (any_line @ total) (key : Bigint.t list option) (values : Bigint.t list option list) : {x : Join_spec.table_line | x.key === key && x.values === values} = { Join_spec.key = key; values }
let (any_table @ total) (columns : Bigint.t list list) (lines : Join_spec.table_line list) : {x : Join_spec.table | x.columns === columns && x.lines === lines} = { Join_spec.columns = columns; lines }
let (any_tables @ total) (outer : bool) (refuse : bool) (latest : bool) (first : Join_spec.table) (others : Join_spec.table option list) :
    {q : Question_spec.question | q === Question_spec.Tables { Question_spec.outer = outer; refuse; latest; first_table = first; others }} = Question_spec.Tables { Question_spec.outer = outer; refuse; latest; first_table = first; others }
let (any_pixel @ total) (a : Bigint.t) (b : Bigint.t) (d : Bigint.t) (e : Bigint.t) : {q : Question_spec.question | q === Question_spec.Pixel (a, b, d, e)} = Question_spec.Pixel (a, b, d, e)
let (any_years @ total) (skip : bool) (tie : Years_spec.tie) (years : Bigint.t) (pixels : Bigint.t option list list) :
    {q : Question_spec.question | q === Question_spec.Years (skip, tie, years, pixels)} = Question_spec.Years (skip, tie, years, pixels)
let (any_soil @ total) (land_ : Bigint.t list) (values : Bigint.t option list) (classes : Bigint.t option list) : {q : Question_spec.question | q === Question_spec.Soil (land_, values, classes)} = Question_spec.Soil (land_, values, classes)
let (any_date @ total) (day : Bigint.t) (ndvi : Bigint.t option) (weight : Bigint.t option) : {x : Series_spec.date | x.day = day && x.ndvi === ndvi && x.weight === weight} = { Series_spec.day = day; ndvi; weight }
let (any_greenness @ total) (closed : bool) (first : Bigint.t) (last : Bigint.t) (drop : Bigint.t list) (dates : Series_spec.date list) :
    {q : Question_spec.question | q === Question_spec.Greenness { Question_spec.closed = closed; first_day = first; last_day = last; drop; dates }} =
  Question_spec.Greenness { Question_spec.closed = closed; first_day = first; last_day = last; drop; dates }
let (any_fire @ total) (inside : Bigint.t) (power : Bigint.t option) (peak : Bigint.t option) (days : Bigint.t option) :
    {x : Series_spec.fire | x.inside = inside && x.power === power && x.peak === peak && x.days === days} = { Series_spec.inside = inside; power; peak; days }
let (any_fires @ total) (years : Bigint.t) (least : Bigint.t) (l : Series_spec.fire list) : {q : Question_spec.question | q === Question_spec.Fires (years, least, l)} = Question_spec.Fires (years, least, l)
let (any_profile @ total) (text : Bigint.t list) : {q : Question_spec.question | q === Question_spec.Profile text} = Question_spec.Profile text
let (any_dry @ total) (c : Bigint.t option) : {q : Question_spec.question | q === Question_spec.Dry c} = Question_spec.Dry c
let (any_slope @ total) (a : Bigint.t) (b : Bigint.t) : {q : Question_spec.question | q === Question_spec.Slope (Some { Small_spec.over_ = a; under = b })} = Question_spec.Slope (Some { Small_spec.over_ = a; under = b })
(* Every question is one but for four kinds, of which these laws say when. So those of sections 2, 3, 5, 7, 8, 9 and 11 are questions of whatever size; *)
let (all_questions @ total) (q : Question_spec.question) :
    {u : unit | match q with Question_spec.Tables _ | Question_spec.Years _ | Question_spec.Profile _ | Question_spec.Slope _ -> true | _ -> Asked_spec.is_question q} = Asked_spec.is_question_def q
(* the others grow: by one more pixel with a class or a mark for each year, *)
let (no_pixels @ total) (skip : bool) (tie : Years_spec.tie) (years : Bigint.t) : {u : unit | Asked_spec.is_question (Question_spec.Years (skip, tie, years, []))} =
  Asked_spec.is_question_def (Question_spec.Years (skip, tie, years, [])); Asked_spec.rows_even_def (if Bigint.( < ) years 0Z then 0Z else years) []
let (one_pixel_more @ total) (skip : bool) (tie : Years_spec.tie) (r : Bigint.t option list) (l : {l : Bigint.t option list list | Asked_spec.is_question (Question_spec.Years (skip, tie, Plain.amount r, l))}) :
    {u : unit | Asked_spec.is_question (Question_spec.Years (skip, tie, Plain.amount r, r :: l))} =
  let y = Plain.amount r in Plain_laws.amount_is r; Asked_spec.is_question_def (Question_spec.Years (skip, tie, y, l)); Asked_spec.is_question_def (Question_spec.Years (skip, tie, y, r :: l)); Asked_spec.rows_even_def y (r :: l)
(* by one more character, *)
let (no_text @ total) (u : unit) : {u : unit | Asked_spec.all_letters []} = Asked_spec.all_letters_def []
let (one_letter_more @ total) (c : {c : Bigint.t | (Bigint.( <= ) 0Z c && Bigint.( < ) c 55_296Z) || (Bigint.( < ) 57_343Z c && Bigint.( <= ) c 1_114_111Z)}) (n : {n : Bigint.t list | Asked_spec.all_letters n}) :
    {u : unit | Asked_spec.all_letters (c :: n) && Asked_spec.is_question (Question_spec.Profile (c :: n))} =
  Asked_spec.all_letters_def (c :: n); Asked_spec.is_letter_def c; Asked_spec.is_question_def (Question_spec.Profile (c :: n))
let (empty_profile @ total) (u : unit) : {u : unit | Asked_spec.is_question (Question_spec.Profile [])} = Asked_spec.is_question_def (Question_spec.Profile []); no_text ()
let (no_character @ total) (u : unit) : {w : unit | not (Asked_spec.all_letters [ 55_296Z ]) && not (Asked_spec.all_letters [ 57_343Z ]) && not (Asked_spec.all_letters [ -1Z ]) && not (Asked_spec.all_letters [ 1_114_112Z ])} =
  Asked_spec.all_letters_def [ 55_296Z ]; Asked_spec.all_letters_def [ 57_343Z ]; Asked_spec.all_letters_def [ -1Z ]; Asked_spec.all_letters_def [ 1_114_112Z ]; Asked_spec.all_letters_def [];
  Asked_spec.is_letter_def 55_296Z; Asked_spec.is_letter_def 57_343Z; Asked_spec.is_letter_def (-1Z); Asked_spec.is_letter_def 1_114_112Z
(* by one more column, line or value of a table, and by one more table, *)
let (empty_table @ total) (u : unit) : {u : unit | Asked_spec.table_said { Join_spec.columns = []; lines = [] }} =
  Asked_spec.table_said_def { Join_spec.columns = []; lines = [] }; Asked_spec.all_texts_def []; Asked_spec.all_lines_def []
let (one_column_more @ total) (n : {n : Bigint.t list | Asked_spec.all_letters n}) (x : {x : Join_spec.table | Asked_spec.table_said x}) : {u : unit | Asked_spec.table_said { Join_spec.columns = n :: x.columns; lines = x.lines }} =
  Asked_spec.table_said_def x; Asked_spec.table_said_def { Join_spec.columns = n :: x.columns; lines = x.lines }; Asked_spec.all_texts_def (n :: x.columns)
let (one_value_more @ total) (v : {v : Bigint.t list option | match v with None -> true | Some n -> Asked_spec.all_letters n}) (l : {l : Bigint.t list option list | Asked_spec.all_values l}) : {u : unit | Asked_spec.all_values (v :: l) && Asked_spec.all_values []} =
  Asked_spec.all_values_def (v :: l); Asked_spec.all_values_def []; Asked_spec.letters_or_none_def v
let (one_line_more @ total) (key : {v : Bigint.t list option | match v with None -> true | Some n -> Asked_spec.all_letters n}) (values : {l : Bigint.t list option list | Asked_spec.all_values l}) (x : {x : Join_spec.table | Asked_spec.table_said x}) :
    {u : unit | Asked_spec.table_said { Join_spec.columns = x.columns; lines = { Join_spec.key = key; values } :: x.lines }} =
  let l = { Join_spec.key = key; values } :: x.lines in Asked_spec.table_said_def x; Asked_spec.table_said_def { Join_spec.columns = x.columns; lines = l }; Asked_spec.all_lines_def l; Asked_spec.letters_or_none_def key
let (one_table_more @ total) (x : {x : Join_spec.table option | match x with None -> true | Some x -> Asked_spec.table_said x}) (l : {l : Join_spec.table option list | Asked_spec.tables_said l}) : {u : unit | Asked_spec.tables_said (x :: l) && Asked_spec.tables_said []} =
  Asked_spec.tables_said_def (x :: l); Asked_spec.tables_said_def []
let (tables_are_asked @ total) (outer : bool) (refuse : bool) (latest : bool) (first : {x : Join_spec.table | Asked_spec.table_said x}) (others : {l : Join_spec.table option list | Asked_spec.tables_said l}) :
    {u : unit | Asked_spec.is_question (Question_spec.Tables { Question_spec.outer = outer; refuse; latest; first_table = first; others })} =
  Asked_spec.is_question_def (Question_spec.Tables { Question_spec.outer = outer; refuse; latest; first_table = first; others })
(* and a slope is one exactly when it is missing or the lower number of its fraction is above 0. *)
let (slopes_are_asked @ total) (a : Bigint.t) (b : Bigint.t) :
    {u : unit | Asked_spec.is_question (Question_spec.Slope None) && Asked_spec.is_question (Question_spec.Slope (Some { Small_spec.over_ = a; under = b })) === Bigint.( < ) 0Z b} =
  Asked_spec.is_question_def (Question_spec.Slope None); Asked_spec.is_question_def (Question_spec.Slope (Some { Small_spec.over_ = a; under = b }))

let ( <= ) = Bigint.( <= )
let ( < ) = Bigint.( < )
let ( + ) = Bigint.( + )
let ( - ) = Bigint.( - )
let ( * ) = Bigint.( * )
let ( / ) = Bigint.( / )
let ( mod ) = Bigint.( mod )
(* What / and mod of Bigint give, for every number and every divisor above 0: x / s is q exactly when q s <= x < q s + s, and x mod s is what is left. *)
let (division @ total) (x : Bigint.t) (s : {s : Bigint.t | 0Z < s}) : {u : unit | (Bigint.( / ) x s) * s <= x && x < (Bigint.( / ) x s) * s + s && Bigint.( mod ) x s = x - (Bigint.( / ) x s) * s} = ()
let (one_quotient @ total) (x : Bigint.t) (s : {s : Bigint.t | 0Z < s}) (q : {q : Bigint.t | q * s <= x && x < q * s + s}) : {u : unit | q = (Bigint.( / ) x s)} =
  let d = q - (Bigint.( / ) x s) in let _ : {u : unit | d * s = q * s - (Bigint.( / ) x s) * s} = () in
  if 1Z <= d then Point_laws.product s (d - 1Z) else if d <= 0Z - 1Z then Point_laws.product s (0Z - 1Z - d) else ()

(* {1 Section 2: points and areas}  The area that two outlines share is one function in both statements. So it is said here what it is, for the points
   (x / n, y / n) with whole numbers x, y and n above 0. [is_inside] is the word of the second statement for a point in an outline. *)
let[@def transparent] is_at (o : Outline_spec.outline) (x : Bigint.t) (y : Bigint.t) (n : Bigint.t) : bool = Plain_grid.is_inside (Outline_spec.outline_times n o) x y
let[@def transparent] point_at (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) : Sort_laws.height_spot = { Sort_laws.x_ = x; y_ = y; n_ = n }
(* It does not matter over which n a point is written. *)
let (any_n @ total) (n : {n : Bigint.t | 0Z < n}) (o : Outline_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u : unit | is_at o (n * x) (n * y) n === is_at o x y 1Z && is_at o x y 1Z === Plain_grid.is_inside o x y} =
  Inside_laws.inside_is (Outline_spec.outline_times n o) (n * x) (n * y); Inside_laws.inside_is (Outline_spec.outline_times 1Z o) x y; Inside_laws.inside_is o x y;
  In_laws.outline_in (point_at (n * x) (n * y) n) o; In_laws.outline_in (point_at x y 1Z) o; Parity_laws.outline_whole n o x y; Parity_laws.outline_whole 1Z o x y
(* On the straight way from a point that is in an outline to one that is not there is a point of a side, i / m of the way on the one and j / m on the other: so
   the line to the east is only a way to count. *)
let (way_out @ total) (n : {n : Bigint.t | 0Z < n}) (o : Outline_spec.outline) (x : Bigint.t) (y : Bigint.t) (u : Bigint.t) (v : {v : Bigint.t | is_at o x y n && not (is_at o u v n)}) :
    {h : Parity_laws.hit | Parity_laws.outline_has o h.of_ && (let e = h.of_ in let m = h.at_ in 0Z < m.over && 0Z <= m.on_g && m.on_g <= m.over && 0Z <= m.on_e && m.on_e <= m.over
      && m.over * x + m.on_g * (u - x) = m.over * (n * e.a.x) + m.on_e * (n * e.b.x - n * e.a.x) && m.over * y + m.on_g * (v - y) = m.over * (n * e.a.y) + m.on_e * (n * e.b.y - n * e.a.y))} =
  let g = { Outline_spec.a = { Outline_spec.x = x; y }; b = { Outline_spec.x = u; y = v } } in
  ghost_ (Inside_laws.inside_is (Outline_spec.outline_times n o) x y; Inside_laws.inside_is (Outline_spec.outline_times n o) u v; In_laws.outline_in (point_at x y n) o; In_laws.outline_in (point_at u v n) o);
  let h = Parity_laws.outline_hit n g o in ghost_ (Parity_laws.times_def n h.of_; Parity_laws.is_meeting_def g (Parity_laws.times n h.of_) h.at_); h
(* The plane is cut into cells. A point is strictly within one cell or in none, and [its_number] finds the cell; *)
let (one_cell @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) :
    {u : unit | let k = Row_laws.having (Cell_spec.cells_of_both o p) (point_at x y n) in k = 0Z || k = 1Z} = Area_laws.once_told o p (point_at x y n)
let (its_number @ total) (l : Cell_spec.cell list) (x : Bigint.t) (n : {n : Bigint.t | 0Z < n}) (y : {y : Bigint.t | Row_laws.having l (point_at x y n) <> 0Z}) :
    {i : Bigint.t | 0Z <= i && Area_laws.in_cell l i (point_at x y n)} = Area_laws.find_cell l (point_at x y n)
(* the points of a cell are all in both outlines, or none is, and its area is counted exactly in the first case; *)
let (all_of_cell @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) (i : {i : Bigint.t | Area_laws.in_cell (Cell_spec.cells_of_both o p) i (point_at x y n)}) :
    {u : unit | let l = Cell_spec.cells_of_both o p in Area_laws.both_at l i === (is_at o x y n && is_at p x y n) && Area_laws.area_at l i} =
  Area_laws.both_told o p (point_at x y n) i; Inside_laws.inside_is (Outline_spec.outline_times n o) x y; Inside_laws.inside_is (Outline_spec.outline_times n p) x y
(* a point in no cell is not in both, or it is on one of the lines of the two outlines, which are a list that depends on these alone, and each is a line; *)
let (no_cell @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) (x : Bigint.t) (n : {n : Bigint.t | 0Z < n}) (y : {y : Bigint.t | Row_laws.having (Cell_spec.cells_of_both o p) (point_at x y n) = 0Z}) :
    {u : unit | not (is_at o x y n && is_at p x y n) || Cell_laws.on_lines (Area_laws.lines_of_both o p) (point_at x y n)} =
  Inside_laws.inside_is (Outline_spec.outline_times n o) x y; Inside_laws.inside_is (Outline_spec.outline_times n p) x y;
  if Cell_laws.on_lines (Area_laws.lines_of_both o p) (point_at x y n) then () else Area_laws.outside_told o p (point_at x y n)
let (true_lines @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) : {u : unit | Cell_laws.true_lines (Area_laws.lines_of_both o p)} = Line_laws.true_told o p
(* the area of a cell is half the sum of its widths at the bottom and at the top, times its height, and is not below 0. A side is at x = (cut + y lean) / rise,
   so with y = p / q the width there, between the sides [w] and [e], is [width_at] / (q e.rise w.rise). *)
let rec (cell_areas @ total) (l : {l : Cell_spec.cell list | Good_laws.all_good l}) (i : Bigint.t) :
    {u : unit | match Held_laws.cell_at l i with None -> true | Some c ->
      let e = c.to_east.of_ in let w = c.to_west.of_ in let a = c.bottom in let b = c.top in let f = Cell_spec.cell_area c in
      f.n = (b.below * Area_laws.width_at e w a.above a.below + a.below * Area_laws.width_at e w b.above b.below) * (b.above * a.below - a.above * b.below)
      && f.d = (w.rise * e.rise) * (2Z * (a.below * b.below)) * (b.below * a.below) && 0Z <= f.n && 0Z < f.d} =
  Good_laws.all_good_def l; Held_laws.cell_at_def l i; match l with [] -> () | c :: rest -> if i = 0Z then Area_laws.trapezium c else cell_areas rest (i - 1Z)
let (areas_of_both @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) (i : Bigint.t) :
    {u : unit | match Held_laws.cell_at (Cell_spec.cells_of_both o p) i with None -> true | Some c ->
      let e = c.to_east.of_ in let w = c.to_west.of_ in let a = c.bottom in let b = c.top in let f = Cell_spec.cell_area c in
      f.n = (b.below * Area_laws.width_at e w a.above a.below + a.below * Area_laws.width_at e w b.above b.below) * (b.above * a.below - a.above * b.below)
      && f.d = (w.rise * e.rise) * (2Z * (a.below * b.below)) * (b.below * a.below) && 0Z <= f.n && 0Z < f.d} = Area_laws.cells_good_both o p; cell_areas (Cell_spec.cells_of_both o p) i
(* and areas are added as fractions, which stay equal: a / b + c / d = (a d + c b) / (b d). *)
let (added_right @ total) (a : Bigint.t) (b : {b : Bigint.t | 0Z < b && 0Z <= a}) (c : Bigint.t) (d : {d : Bigint.t | 0Z < d && 0Z <= c}) :
    {u : unit | let r = Cell_spec.plus { Cell_spec.n = a; d = b } { Cell_spec.n = c; d } in 0Z < r.d && 0Z <= r.n && r.n * (b * d) = (a * d + c * b) * r.d} = Area_laws.plus_up { Cell_spec.n = a; d = b } { Cell_spec.n = c; d }
(* The area that two outlines share is the sum over the cells that are in both, for any number of cells. *)
let (shared_is @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) : {u : unit | Cell_spec.shared_area o p === Cell_spec.both_sum (Cell_spec.cells_of_both o p)} = Cell_spec.shared_area_def o p
let (sum_none @ total) (u : unit) : {u : unit | Cell_spec.both_sum [] === { Cell_spec.n = 0Z; d = 1Z }} = Cell_spec.both_sum_def []; Cell_spec.nothing_def ()
let (sum_one_more @ total) (c : Cell_spec.cell) (l : Cell_spec.cell list) :
    {u : unit | Cell_spec.both_sum (c :: l) === (if Cell_spec.in_both c then Cell_spec.plus (Cell_spec.cell_area c) (Cell_spec.both_sum l) else Cell_spec.both_sum l)} = Cell_spec.both_sum_def (c :: l)

(* {1 Section 2: the squares}  A rectangle has the points from its west side on up to its east side, and from its south side on up to its north side. *)
let (rectangle_is @ total) (west : Bigint.t) (south : Bigint.t) (east : {e : Bigint.t | west <= e}) (north : {n : Bigint.t | south <= n}) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n}) :
    {u : unit | is_at (Plain_grid.rectangle west south east north) x y n === (west * n <= x && x < east * n && south * n <= y && y < north * n)} =
  let q = { Outline_spec.west = west; east; south; north } in let w = point_at x y n in Plain_grid.rectangle_def west south east north; Grid_spec.box_outline_def q; Cover_laws.box_is q w; Cover_laws.in_box_def q w;
  Inside_laws.inside_is (Outline_spec.outline_times n (Plain_grid.rectangle west south east north)) x y
(* Each point of an outline is in one of the squares that are listed for it, and in one only: here is the number of it. *)
type square_no = { i : Bigint.t; j : Bigint.t }
let[@def transparent] in_square (side : Bigint.t) (e : Plain_grid.extent) (f : Plain_grid.extent) (i : Bigint.t) (j : Bigint.t) (x : Bigint.t) (y : Bigint.t) (n : Bigint.t) : bool = is_at (Plain_grid.square_said side e f i j) x y n
let (square_there @ total) (side : {s : Bigint.t | 0Z < s}) (o : Outline_spec.outline) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n && is_at o x y n}) :
    {s : square_no | match Plain_grid.extent_of Plain_grid.Eastward o, Plain_grid.extent_of Plain_grid.Northward o with
      | Some e, Some f -> 0Z <= s.i && s.i < Plain_grid.squares_in side e && 0Z <= s.j && s.j < Plain_grid.squares_in side f && in_square side e f s.i s.j x y n
      | _ -> false} =
  let w = point_at x y n in ghost_ (Grid_laws.frame_is o; Inside_laws.inside_is (Outline_spec.outline_times n o) x y);
  match Outline_spec.frame o with
  | None -> ghost_ (Cover_laws.no_corner_at_all { Outline_spec.west = 0Z; east = -1Z; south = 0Z; north = -1Z } o; Cover_laws.is_in_frame o { Outline_spec.west = 0Z; east = -1Z; south = 0Z; north = -1Z } w); { i = 0Z; j = 0Z }
  | Some f ->
    ghost_ (Cover_laws.outline_in_it f o); let s = Cover_laws.square_of o f side w in
    ghost_ (Grid_laws.square_is f side s.Cover_laws.i_no s.Cover_laws.j_no; Grid_spec.last_i_def f side; Grid_spec.last_j_def f side; Plain_grid.squares_in_def side { Plain_grid.from_ = f.west; upto_ = f.east }; Plain_grid.squares_in_def side { Plain_grid.from_ = f.south; upto_ = f.north };
      let q = Grid_spec.grid_square f side s.Cover_laws.i_no s.Cover_laws.j_no in Grid_spec.grid_square_def f side s.Cover_laws.i_no s.Cover_laws.j_no; Cover_laws.in_box_def q w; Cover_laws.box_is q w; Inside_laws.inside_is (Outline_spec.outline_times n (Grid_spec.box_outline q)) x y);
    { i = s.Cover_laws.i_no; j = s.Cover_laws.j_no }
let (squares_apart @ total) (side : {s : Bigint.t | 0Z < s}) (e : Plain_grid.extent) (f : Plain_grid.extent) (x : Bigint.t) (y : Bigint.t) (n : {n : Bigint.t | 0Z < n})
    (i : Bigint.t) (j : {j : Bigint.t | in_square side e f i j x y n}) (k : Bigint.t) (m : {m : Bigint.t | in_square side e f k m x y n}) : {u : unit | i = k && j = m} =
  Plain_grid.square_said_def side e f i j; Plain_grid.square_said_def side e f k m; let a = e.from_ + side * i in let b = f.from_ + side * j in let c = e.from_ + side * k in let d = f.from_ + side * m in
  rectangle_is a b (a + side) (b + side) x y n; rectangle_is c d (c + side) (d + side) x y n;
  let _ : {u : unit | e.from_ + i * side = a && e.from_ + (i + 1Z) * side = a + side && e.from_ + k * side = c && e.from_ + (k + 1Z) * side = c + side && f.from_ + j * side = b && f.from_ + (j + 1Z) * side = b + side && f.from_ + m * side = d && f.from_ + (m + 1Z) * side = d + side} = () in
  Cover_laws.one_number e.from_ side x n i k; Cover_laws.one_number f.from_ side y n j m

(* {1 Rounding, reasons, cuts and slopes}  [rounded] a b is the largest whole number that is at most a / b + 1/2. *)
let (nearest_is @ total) (a : Bigint.t) (b : {b : Bigint.t | 0Z < b}) : {u : unit | let r = Plain.rounded a b in 2Z * b * r <= 2Z * a + b && 2Z * a + b < 2Z * b * (r + 1Z)} = Word_laws.rounded_told a b
(* What is given out for a list of reasons is the first that holds, and [] when none does. *)
let (none_given @ total) (l : {l : Plain.reason list | Word_laws.none_holds l}) : {u : unit | Plain.first_reason l === []} = Word_laws.no_reason l
let (first_given @ total) (before : {l : Plain.reason list | Word_laws.none_holds l}) (r : {r : Plain.reason | r.holds_}) (after : Plain.reason list) :
    {u : unit | Plain.first_reason (Word_laws.reasons_and before (r :: after)) === r.given_out} = Word_laws.this_reason before r after
(* A joined table that is not refused has at most 10,000,000 lines after each of its tables, with the lines that met none among them. *)
let (few_lines @ total) (stays : bool) (once : bool) (first : Join_spec.table) (tables : {l : Join_spec.table option list | Plain.first_reason (Plain_join.join_reasons stays once first l) === []}) (k : {k : Bigint.t | k <= Plain.amount tables}) :
    {u : unit | Plain.amount (Plain_join.lines_after stays first (Plain_join.first_ones k tables)) <= 10_000_000Z && Plain_join.first_ones (Plain.amount tables) tables === tables} = Few_laws.few_lines stays once first tables k
(* {1 Which lines a join lost}  Each further table that is there has a column of its own, its mark, with a value on each of its lines, and neither another further
   table nor the first one has this column. Then the lines of [left] with a value in each mark are the lines of [inner], in the same order. A line that met
   nothing in one table can still have come several times, once for each line that it met in another. What the words say comes first. *)
let (same_text_is @ total) (a : Basic_spec.letters) (b : Basic_spec.letters) :
    {u_ : unit | Basic_spec.same_text a b === (match a, b with [], [] -> true | c :: a, d :: b -> c = d && Basic_spec.same_text a b | _ -> false)} = Basic_spec.same_text_def a b
let (has_text_is @ total) (n : Basic_spec.letters) (l : Basic_spec.letters list) :
    {u_ : unit | Join_spec.has_text n l === (match l with [] -> false | m :: rest -> Basic_spec.same_text n m || Join_spec.has_text n rest)} = Join_spec.has_text_def n l
let (value_in_is @ total) (name : Basic_spec.letters) (names : Basic_spec.letters list) (given : Basic_spec.letters option list) :
    {u_ : unit | Join_spec.value_in name names given === (match names, given with n :: names, v :: given -> if Basic_spec.same_text name n then v else Join_spec.value_in name names given | _ -> None)} = Join_spec.value_in_def name names given
let (gives_is @ total) (m : Basic_spec.letters) (g : Join_spec.gift) :
    {u_ : unit | Lost_laws.gives m g === (match Join_spec.value_in m g.Join_spec.names g.Join_spec.given with None -> false | Some _ -> true)} = Lost_laws.gives_def m g
let (met_is @ total) (m : Basic_spec.letters) (l : Join_spec.gift list) :
    {u_ : unit | Lost_laws.met m l === (match l with [] -> false | g :: rest -> Lost_laws.gives m g || Lost_laws.met m rest)} = Lost_laws.met_def m l
let (all_met_is @ total) (marks : Basic_spec.letters list) (l : Join_spec.gift list) :
    {u_ : unit | Lost_laws.all_met marks l === (match marks with [] -> true | m :: rest -> Lost_laws.met m l && Lost_laws.all_met rest l)} = Lost_laws.all_met_def marks l
let (none_has_is @ total) (marks : Basic_spec.letters list) (names : Basic_spec.letters list) :
    {u_ : unit | Lost_laws.none_has marks names === (match marks with [] -> true | m :: rest -> not (Join_spec.has_text m names) && Lost_laws.none_has rest names)} = Lost_laws.none_has_def marks names
let (on_each_line_is @ total) (m : Basic_spec.letters) (names : Basic_spec.letters list) (l : Join_spec.table_line list) :
    {u_ : unit | Lost_laws.on_each_line m names l === (match l with [] -> true | x :: rest -> (match Join_spec.value_in m names x.Join_spec.values with None -> false | Some _ -> true) && Lost_laws.on_each_line m names rest)} = Lost_laws.on_each_line_def m names l
let (in_no_table_is @ total) (m : Basic_spec.letters) (tables : Join_spec.table option list) :
    {u_ : unit | Lost_laws.in_no_table m tables === (match tables with [] -> true | None :: rest -> Lost_laws.in_no_table m rest | Some t :: rest -> not (Join_spec.has_text m t.Join_spec.columns) && Lost_laws.in_no_table m rest)} = Lost_laws.in_no_table_def m tables
let (marked_is @ total) (marks : Basic_spec.letters list) (tables : Join_spec.table option list) :
    {u_ : unit | Lost_laws.marked marks tables === (match tables with | [] -> (match marks with [] -> true | _ -> false) | None :: rest -> Lost_laws.marked marks rest | Some t :: rest -> (match marks with [] -> false | m :: later -> Lost_laws.on_each_line m t.Join_spec.columns t.Join_spec.lines && Lost_laws.in_no_table m rest && Lost_laws.none_has later t.Join_spec.columns && Lost_laws.marked later rest))} = Lost_laws.marked_def marks tables
let (kept_rows_is @ total) (marks : Basic_spec.letters list) (l : Join_spec.row list) :
    {u_ : unit | Lost_laws.kept_rows marks l === (match l with [] -> [] | r :: rest -> if Lost_laws.all_met marks r.Join_spec.gifts then r :: Lost_laws.kept_rows marks rest else Lost_laws.kept_rows marks rest)} = Lost_laws.kept_rows_def marks l
let (lines_marked_is @ total) (v : Basic_spec.letters) (l : Join_spec.table_line list) :
    {u_ : unit | Lost_laws.lines_marked v l === (match l with [] -> [] | x :: rest -> { Join_spec.key = x.Join_spec.key; values = Some v :: x.Join_spec.values } :: Lost_laws.lines_marked v rest)} = Lost_laws.lines_marked_def v l
let (with_mark_is @ total) (m : Basic_spec.letters) (v : Basic_spec.letters) (t : Join_spec.table) :
    {u_ : unit | Lost_laws.with_mark m v t === ({ Join_spec.columns = m :: t.Join_spec.columns; lines = Lost_laws.lines_marked v t.Join_spec.lines })} = Lost_laws.with_mark_def m v t
let (left_and_inner @ total) (marks : Basic_spec.letters list) (first : {t : Join_spec.table | Lost_laws.none_has marks t.Join_spec.columns}) (tables : {l : Join_spec.table option list | Lost_laws.marked marks l}) :
    {u : unit | Lost_laws.kept_rows marks (Plain_join.lines_after true first tables) === Plain_join.lines_after false first tables} = Lost_laws.left_and_inner marks first tables
(* The answer has a value in a mark exactly when one of the tables that the line met gives one, whichever value [clash] takes. *)
let (mark_seen @ total) (latest : bool) (m : Basic_spec.letters) (l : Join_spec.gift list) :
    {u : unit | Lost_laws.met m l === (match (if latest then Plain_join.last_one (Plain_join.known_values m l) else Plain_join.first_of_all (Plain_join.known_values m l)) with None -> false | Some _ -> true)} = Lost_laws.mark_seen latest m l
(* Tables of any number and size can be marked: one column in front, with one value on all lines, is enough, if no other table has its name. *)
let (nothing_marked @ total) (u : unit) : {u_ : unit | Lost_laws.marked [] []} = Lost_laws.marked_def [] []
let (one_table_more @ total) (m : Basic_spec.letters) (v : Basic_spec.letters) (t : Join_spec.table) (later : {l : Basic_spec.letters list | Lost_laws.none_has l (m :: t.Join_spec.columns)})
    (rest : {l : Join_spec.table option list | Lost_laws.in_no_table m l && Lost_laws.marked later l}) :
    {u : unit | Lost_laws.marked (m :: later) (Some (Lost_laws.with_mark m v t) :: rest)} = Lost_laws.one_table_more m v t later rest
(* The cuts of a profile grow, and with a first label that changes at each cut they give each value its own; and there is no other way to do this. *)
let (cuts_right @ total) (l : Profile_spec.form list) (x : Bigint.t) :
    {u : unit | let c = Plain_profile.cuts_said l in Cuts_laws.growing c && Cuts_laws.label_at (Profile_spec.wanted_below l) c x === Plain_profile.some_holds l x} = Word_laws.cuts_told l x
let (no_other_cuts @ total) (l : Profile_spec.form list) (first : bool) (cuts : {c : Bigint.t list | Cuts_laws.growing c}) (right : (x : Bigint.t) -> {u : unit | Cuts_laws.label_at first cuts x === Plain_profile.some_holds l x}) :
    {u : unit | cuts === Plain_profile.cuts_said l && first === Profile_spec.wanted_below l} = Word_laws.cuts_alone l first cuts right
(* The gradient d of a slope with the square of the tangent a / b is the nearest: (d - 1/2)^2 <= 10^12 a / b < (d + 1/2)^2. The lower number of the fraction in lowest
   terms is b over the largest number that divides both. *)
let (gradient_is @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | 0Z < b && a <= 242_000_000Z * b}) :
    {u : unit | let d = Plain_small.put_together { Small_spec.over_ = a; under = b } 8_589_934_592Z 0Z in
      0Z <= d && (d = 0Z || (2Z * d - 1Z) * (2Z * d - 1Z) * b <= 4_000_000_000_000Z * a) && 4_000_000_000_000Z * a < (2Z * d + 1Z) * (2Z * d + 1Z) * b} =
  let x = { Small_spec.over_ = a; under = b } in Word_laws.put_is x; Small_laws.is_gradient_def x (Plain_small.put_together x 8_589_934_592Z 0Z)
let (largest_divides @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | 0Z < b}) (k : {k : Bigint.t | 0Z < k && a mod k = 0Z && b mod k = 0Z}) :
    {u : unit | let g = Plain_small.largest_common a b b in 0Z < g && a mod g = 0Z && b mod g = 0Z && k <= g} = Word_laws.common_is a b k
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
# Every function is total, also one that nothing uses, and no name is given twice or hides another one.
"$python" -I $native/$here/marks.py "${own[@]}" -- contract.ml words.ml "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o $here
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/$here/$t.py $out/$here; done
finish
