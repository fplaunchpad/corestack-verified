#!/bin/bash -p
# Checks everything, links the runner to native/build/pattern_engine/pattern_engine, and tests it. order.txt has the files in their order: vox/ is
# the array library of Vox, zones/ is native/zones, watershed_texts/ is native/watershed_texts, whose files are used as they are there, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no word. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings. Called as "bash build.sh" it has read both when it comes
# here. In posix mode [unset] is that of bash all the same, and it takes away the functions that stand for what is used up to [exec].
POSIXLY_CORRECT=1; \unset -f unset set exec exit unalias; unset POSIXLY_CORRECT; set +o posix; unalias -a
unset -f echo command export [ builtin /usr/bin/env /usr/bin/sed /usr/bin/grep; unset CDPATH
path=/opt/homebrew/bin:/usr/bin:/bin; [ "$PATH" = $path ] && same=1 || same=; export PATH=$path
[ $# = 0 ] || { echo "build.sh takes no word"; exit 1; }
case "$HOME$TMPDIR$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ -z "$same" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH=$path VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0" "$@"
fi
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/pattern_engine; vox=$native/../.tools/vox
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
# A path with a blank at its end could name another file than the one whose checksum is taken.
for file in "$VOX" "$PYTHON" "$native" "$(command -v z3)"; do case "$file" in *[!A-Za-z0-9_./+@-]*) echo "a path with other signs than letters, digits and _ . / + @ -: '$file'"; exit 1 ;; esac; done
while IFS= read -r line; do known=${line%% *}; file=${line#* }
  sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); echo "$file $sum"; [ "$sum" = "$known" ] || other="$other $file $sum"
done <<END
9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0 $VOX
3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f $native/areas/voxc
537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7 $(command -v z3 || echo z3)
END
# The standard library and the runtime that the compiler reads and links: one sum for the names and bytes of the compiled files.
where=$("$VOX" -where || true); sum=$(LC_ALL=C; cd "$where" 2>/dev/null && shasum -a 256 *.cmi *.cmx *.cmxa *.a *.o | shasum -a 256 | cut -d ' ' -f 1 || true); echo "$where $sum"
[ "$sum" = c38632be59af847452c7c7cedf23eb3e6e29a91e0ffbed0e797a81aa543699bd ] || other="$other $where $sum"
# The compiler takes settings from this file beside its library, a preprocessor among them. trusted.py looks for it below the .tools of this folder only.
[ ! -e "$where/ocaml_compiler_internal_params" ] && [ ! -L "$where/ocaml_compiler_internal_params" ] || { echo "a file with settings of the compiler: $where/ocaml_compiler_internal_params"; exit 1; }
# The interpreter of trusted.py, marks.py and the tests is the one at this place. It has no checksum, as it is made of many files.
python=/opt/homebrew/bin/python3; [ -z "$PYTHON" ] || [ "$PYTHON" = $python ] || { python=$PYTHON; other="$other python $PYTHON"; }
echo "$python $("$python" -I --version)"
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler, solver or interpreter:$other"; exit 1; }
finish() {
  [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0
}
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec watershed_texts/latest_spec watershed_texts/pattern_spec watershed_texts/rows_spec watershed_texts/grid_spec watershed_texts/marked_spec watershed_texts/names_spec layers_spec reduce_spec engine_spec question_spec key_tree index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/text_laws watershed_texts/plain watershed_texts/rows_plain watershed_texts/names_plain watershed_texts/pattern_plain watershed_texts/grid_plain watershed_texts/place_laws watershed_texts/rows_laws watershed_texts/latest_plain watershed_texts/latest_laws watershed_texts/names_laws watershed_texts/pattern_read_laws watershed_texts/grid_laws lines_plain patterns_plain rule_plain stand_laws refuse_laws layer_laws reduce_laws kind_laws engine_laws rule_laws figure_plain figure_laws value_laws fit_laws close_laws asked_plain trend_laws asked_laws taken_laws written_laws reason_plain reason_laws watershed_texts/whole_laws watershed_texts/same_laws"
[ "$(tr '\n' ' ' < pattern_engine/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run here,
# and is held in the same way. marks.py is that of native/watershed_texts.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
d95d314e75955932588d3b390a8f2c4a4d6f8a10a153f80e5f0ee58c178011da watershed_texts/marks.py
fa907bc89a8141602c69564340a5a999c0d885cd39255baa6fa5665ca264edbd pattern_engine/model.py
1e158b10f48b089a61b31962b2891fc04f14933aff1343c7c3e0cc91ddeff50a pattern_engine/examples.py
108aa6f3edf91399ac17fcc72d0352a7eae50bfc4fe9730a977b0d9849e25f24 pattern_engine/effects.py
6b6ad520127d0d02b3e62b55c8b5f20be818476c8488bdb7fa80e8e298bbe9ef pattern_engine/runner_test.py
ee4c828c2662a938921737dbdb40a7c6c3bba62f8da5250db0e61fa8a9e9d5d8 pattern_engine/breaks.py
END
# against_reference.py asks a program that another author wrote from the words of the rule. It may be missing; when it is here, it has this checksum.
reference=eb3c864b2b864e0273cd5b96b494ad489db2d68eb60509cca3f3ba0344a51479
if [ -e pattern_engine/against_reference.py ] || [ -L pattern_engine/against_reference.py ]; then
  sum=$(shasum -a 256 pattern_engine/against_reference.py | cut -d ' ' -f 1); [ "$sum" = "$reference" ] && [ ! -L pattern_engine/against_reference.py ] || { echo "pattern_engine/against_reference.py is another one: $sum"; exit 1; }; fi
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/pattern_engine/'; grep -E '^(zones|watershed_texts)/' pattern_engine/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / pattern_engine/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples glue model runner_test; do echo $m.py; done; echo build.sh; echo glue.txt; echo order.txt; echo README.md; echo __pycache__)
strange=$(ls -A pattern_engine | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in pattern_engine watershed_texts zones areas trusted.py watershed_texts/marks.py watershed_texts/build.sh $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#pattern_engine/#' pattern_engine/order.txt) pattern_engine/run.ml pattern_engine/{model,examples,effects,runner_test,breaks}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
twice=$(sed 's#.*/##' pattern_engine/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat pattern_engine/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / pattern_engine/order.txt) run; do f=pattern_engine/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|class|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' pattern_engine/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml. It is that of native/watershed_texts but for its name, and breaks.py of that folder plants the mistakes in it.
sed 's/watershed_texts/pattern_engine/g' watershed_texts/run.ml | cmp - pattern_engine/run.ml || { echo "run.ml is not that of native/watershed_texts"; exit 1; }
# The files that come from native/watershed_texts are used as they are there: these are the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of another folder has changed: $file $sum"; exit 1; }; done <<END
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
ef4181dc3bfcbd59aa86bdde530e5b09c99e3509cc002a23cfed79a4cd37e2d0 watershed_texts/latest_spec.ml
187e4f6f4b37fd0b1c1ef5455463a82299a166c9fb9a99d55979b7c5fd783021 watershed_texts/pattern_spec.ml
a43b8b037ee6484356b7d8191a2443ad72e8f5e2ea7a4f943c956fd5c6d306a9 watershed_texts/rows_spec.ml
712ba2ea50247a151445357acc45f18cfc4c679c366da0edb6496caca5d03eb7 watershed_texts/grid_spec.ml
01d24fa5c42326a5c25e0d420848a0919075a68152616e5bef683bd32bc677e0 watershed_texts/marked_spec.ml
d77029d51cd5b95eb002b5edef76a6d83ef59d143c185eb6c8c869eae8ba7ee9 watershed_texts/names_spec.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
37191c4136cafaba588915d91a94d48ab781418900970cf0c491adabb75d1375 watershed_texts/rows_plain.ml
848b55afb2b9d2462b43b9b8660cdf1d8611e551fa897adc221c873a8ea917dc watershed_texts/names_plain.ml
c087040dd54f18756edd349b1161426815619f52a4808900bb3c42570169a866 watershed_texts/pattern_plain.ml
044ce3279507a41e8c54a717bb2d31a14f869c63ad7a7ec070527344a5f7e5af watershed_texts/grid_plain.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
b0c44fd9e9412aa4e674636f8ee59fdea91505dac87a01e284fc2ddcaac5286f watershed_texts/rows_laws.ml
0190642b8483440653af6203ee63c4172439acab2fef0970846f63de66f5d0ba watershed_texts/latest_plain.ml
cddcbb61ba09ad0e4b28e9df8aa7aa0c92e1641a60da58ee58a3f287385b34ac watershed_texts/latest_laws.ml
7da3fb95fab177a62d8a76fe6210b2ef9b3064299bc26df9caebc5636f482881 watershed_texts/names_laws.ml
80a78f108df49fae5e712a58526ea14f4c86ab5e038e6d5c64b37775a57044e6 watershed_texts/pattern_read_laws.ml
d904bca2cd2344adf43b4b75e61c91c6379a2a051f7770efef020aab7a6fdab8 watershed_texts/grid_laws.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
24b37a1f9398da21cfa60042ed3912b0b2381ad99b85662131114cdfe336b1b4 watershed_texts/run.ml
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' pattern_engine/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws that a reader of the
# figures expects. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/pattern_engine/contract.ml <<'END'
(* The types of the statements below. Each value of them is one of these, and each can be made of any parts: a text is a list of whole numbers of the machine, an
   input is a string of the machine, a word is a number, the mark or neither, and a place is a number. *)
let (text_of @ total) (l : int list) : Text_spec.text = l
let (parts_of_text @ total) (t : Text_spec.text) : int list = t
let (characters_of @ total) (b : char iarray) : Text_spec.characters = b
let (word_of @ total) (v : Bigint.t option option) : {w : Word_spec.word | w === (match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd)} = match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd
let (parts_of_word @ total) (w : Word_spec.word) : {v : Bigint.t option option | w === (match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd)} = match w with Word_spec.Word v -> Some v | Word_spec.Odd -> None
let (place_of @ total) (i : int) : Program.place @ unique = { Program.from = i }
let (sort_is @ total) (s : Text_laws.sort) : bool = match s with Text_laws.Between | Text_laws.Feed | Text_laws.Minus | Text_laws.Digit _ | Text_laws.Other -> true

(* The lines that the program gives, one after the other from a place on until there is none. *)
let rec (given @ total) (s : string) (p : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique) :
    {r : Text_spec.text list | r === Text_spec.answers (Text_spec.lines_from (Vox_string_view.contents s) p.Program.from)} =
  match Program.next s p with Program.Done -> [] | Program.Line (t, later) -> let more = given s later in t :: more
[@@decreases Stdlib.( - ) (Vox_string_view.length s) p.Program.from]
(* For every input: they are those of the definition, the input can be cut into the lines [l], and one line is given for each of them, which is right by the
   second statement. *)
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in r === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l r} =
  let r = given s (Program.first s) in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Whole_laws.all_says_def b (Text_spec.lines_from b 0) e; Text_spec.output_def b); r
(* No other lines are right, an input can be cut into lines in one way only, and a line into words. *)
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) : {u : unit | x === y} = Same_laws.only_one l x y
let (no_other_lines @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Same_laws.one_cutting b l m)
let (no_other_words @ total) (t : Text_spec.text) (a : {a : Text_spec.text list | Text_laws.is_cut t a}) (b : {b : Text_spec.text list | Text_laws.is_cut t b}) : {u : unit | a === b} = Same_laws.one_cut t a b
(* The same without any text: the values of the answer are right for the words of a line, and no others are. *)
let (right_values @ total) (l : Word_spec.word list) : {u : unit | Rule_plain.right l (Question_spec.reply l)} = Rule_laws.reply_is_right l
let (no_other_values @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | Rule_plain.right l a}) (b : {b : Bigint.t option list | Rule_plain.right l b}) : {u : unit | a === b} = Rule_laws.one_answer l a b
(* What a reader takes for granted of the figures and patterns, in the words of figure_plain.ml, which are comparisons and sums over lists of any length. [l] is any line for
   this entry and [a] any right answer to it that begins with 0. Such a line asks one thing, which engine_of reads, and the answer is 0 and what is said of its figures. *)
open Bigint
let[@def transparent] answered (l : Word_spec.word list) (a : t option list) : bool = Plain.is_number l 0Z && Plain.number_at l 0Z = 5Z && Plain.is_number l 1Z && Plain.number_at l 1Z = 315Z && Rule_plain.right l a && Plain.gives a 0Z 0Z
let (is_the_same @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) : {u : unit | Close_laws.is_answered l a} = Close_laws.is_answered_def l a; Rule_plain.is_engine_def l
let (asks_one @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) : {x : Figure_plain.asked | Figure_plain.is_asked l x} = is_the_same l a; Close_laws.asks_one l a
let (whole_answer @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) :
    {u : unit | a === Some 0Z :: Figure_plain.said_in_all x.Figure_plain.unknown x.Figure_plain.q.Engine_spec.table (Engine_spec.engine_figures x.Figure_plain.w x.Figure_plain.unrated_ x.Figure_plain.crit_ x.Figure_plain.q)} =
  is_the_same l a; Close_laws.answer_from l a x
(* Figure [f] of watershed [i], which is counted from 0, comes from the rows, names and villages of that watershed alone, and is what [fits] says of them: no cap and no
   least share. For villages a condition holds when one known amount meets it, is open when none does and one is not known, and is missing without a list. *)
let (each_figure @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) (i : {i : t | 0Z <= i && i < x.Figure_plain.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = Figure_plain.wanted_number f x.Figure_plain.q.Engine_spec.wanted_ in Cell_spec.number g.Reduce_spec.kind = 8Z || Figure_plain.fits (Figure_plain.given_of x) (Figure_plain.own_of_it x i) g (Figure_plain.figure_asked x i f)} =
  is_the_same l a; Close_laws.numbers_fit l a x i f
let (each_village_figure @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) (i : {i : t | 0Z <= i && i < x.Figure_plain.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z})
    (c : Pattern_spec.condition) :
    {u : unit | let g = Figure_plain.wanted_number f x.Figure_plain.q.Engine_spec.wanted_ in Cell_spec.number g.Reduce_spec.kind <> 8Z
      || (let values = Reduce_spec.values_at x.Figure_plain.q.Engine_spec.values_ (Reduce_spec.first_of g.Reduce_spec.columns) in match Layers_spec.list_at x.Figure_plain.q.Engine_spec.lists_ (1Z + i), Figure_plain.figure_asked x i f with
          | Layers_spec.Listed e, Pattern_spec.Any v -> Figure_plain.one_meets c v === Figure_plain.one_village_meets values c e && Figure_plain.one_silent v === Figure_plain.one_village_silent values e
          | Layers_spec.Unlisted r, Pattern_spec.Absent s -> r = s && r <> 0Z
          | _ -> false)} = is_the_same l a; Close_laws.villages_fit l a x i f c
(* The amount of a village, and the list of a watershed: there is a line, and each line for it says the same. *)
let (amount_of_lines @ total) (l : {l : Layers_spec.value_line list | Figure_plain.no_odd l}) (k : t) (v : t) : {u : unit | (Layers_spec.amount_of (Layers_spec.Layer l) k === Cell_spec.known v) === (Figure_plain.has_line k l && Figure_plain.each_line k v l)} = Value_laws.amount_told l k v
let (list_of_lines @ total) (l : Layers_spec.list_line list) (k : t) (e : Word_spec.word list) : {u : unit | (Layers_spec.list_at (Layers_spec.Lists l) k === Layers_spec.Listed e) === (Figure_plain.has_list k l && Figure_plain.each_list k e l)} = Fit_laws.list_told l k e
(* {1 One more, and another order}  [behind front (x :: back)] is a list with [x] put in at any place. One more condition: the pattern holds when it held and this one holds. *)
let (condition_more @ total) (x : Pattern_spec.entry list) (front : Pattern_spec.condition list) (c : Pattern_spec.condition) (back : Pattern_spec.condition list) :
    {u : unit | let l = Figure_plain.behind front back in let more = Figure_plain.behind front (c :: back) in Figure_plain.it_holds x more === (Figure_plain.it_holds x l && Figure_plain.meets x c)
      && Figure_plain.met x more = Figure_plain.met x l + Figure_plain.if_so (Figure_plain.meets x c) && Figure_plain.left_open x more = Figure_plain.left_open x l + Figure_plain.if_so (Figure_plain.is_open x c)} = Figure_laws.condition_more x front c back
(* Two neighbours that change places leave whether a pattern holds, whether it is unknown and how many conditions hold as they are. So any order does; only the reason can change. *)
let (conditions_in_any_order @ total) (unknown : t) (x : Pattern_spec.entry list) (front : Pattern_spec.condition list) (c : Pattern_spec.condition) (d : Pattern_spec.condition) (back : Pattern_spec.condition list) :
    {u : unit | let l = Figure_plain.behind front (c :: d :: back) in let m = Figure_plain.behind front (d :: c :: back) in Figure_plain.met x l = Figure_plain.met x m && Figure_plain.it_holds x l === Figure_plain.it_holds x m
      && Figure_plain.it_is_open unknown x l === Figure_plain.it_is_open unknown x m} = Figure_laws.any_order unknown x front c d back
(* The intensity, the unknown ones and those that fail are together the patterns that count, and none is unknown with [unknown] = 1. *)
let (counted_together @ total) (unknown : t) (x : Pattern_spec.entry list) (l : Pattern_spec.pattern list) :
    {u : unit | let a = Figure_plain.counted_that_hold x l in let b = Figure_plain.counted_open unknown x l in let c = Figure_plain.counted_that_fail unknown x l in a + b + c = Figure_plain.counted_ l && 0Z <= a && 0Z <= b && 0Z <= c && (unknown = 0Z || b = 0Z)} =
  Figure_laws.parts_together unknown x l
(* One more watershed adds its own to the numbers of the tehsil, and leaves the answers of the others as they are, in front of its own and behind it. *)
let (watershed_more @ total) (unknown : t) (c : Pattern_spec.condition list) (front : Pattern_spec.entry list list) (x : Pattern_spec.entry list) (back : Pattern_spec.entry list list) :
    {u : unit | let l = Figure_plain.behind front back in let more = Figure_plain.behind front (x :: back) in Figure_plain.holding c more = Figure_plain.holding c l + Figure_plain.if_so (Figure_plain.it_holds x c)
      && Figure_plain.opening unknown c more = Figure_plain.opening unknown c l + Figure_plain.if_so (Figure_plain.it_is_open unknown x c) && Figure_plain.somewhere c more === (Figure_plain.somewhere c l || Figure_plain.it_holds x c)} =
  Figure_laws.watershed_put unknown c front x back
let (others_stay @ total) (unknown : t) (table : Pattern_spec.pattern list) (front : Pattern_spec.entry list list) (back : Pattern_spec.entry list list) (rest : t option list) :
    {u : unit | Figure_plain.said_of_each unknown table (Figure_plain.behind front back) rest === Figure_plain.said_of_each unknown table front (Figure_plain.said_of_each unknown table back rest)} = Figure_laws.said_in_order unknown table front back rest
let (watersheds_in_any_order @ total) (unknown : t) (table : Pattern_spec.pattern list) (front : Pattern_spec.entry list list) (x : Pattern_spec.entry list) (y : Pattern_spec.entry list) (back : Pattern_spec.entry list list) :
    {u : unit | Figure_plain.said_of_all unknown table (Figure_plain.behind front (x :: y :: back)) === Figure_plain.said_of_all unknown table (Figure_plain.behind front (y :: x :: back))} = Figure_laws.watersheds_change_places unknown table front x y back
(* One more village never undoes a condition that holds, and one that is in the list, a number below 1 or the mark changes nothing. *)
let (village_more @ total) (values : Layers_spec.values) (c : Pattern_spec.condition) (front : Word_spec.word list) (w : Word_spec.word) (back : Word_spec.word list) :
    {u : unit | let l = Figure_plain.behind front back in let more = Figure_plain.behind front (w :: back) in Figure_plain.one_village_meets values c more === (Figure_plain.one_village_meets values c l || Figure_plain.village_meets values c w)
      && Figure_plain.one_village_silent values more === (Figure_plain.one_village_silent values l || Figure_plain.village_silent values w)} = Value_laws.village_put values c front w back
let (village_twice @ total) (values : Layers_spec.values) (c : Pattern_spec.condition) (front : Word_spec.word list) (w : Word_spec.word)
    (back : {b : Word_spec.word list | match w with Word_spec.Word (Some v) -> v < 1Z || Figure_plain.is_among v (Figure_plain.behind front b) | _ -> true}) :
    {u : unit | let l = Figure_plain.behind front back in let more = Figure_plain.behind front (w :: back) in Figure_plain.one_village_meets values c more === Figure_plain.one_village_meets values c l
      && Figure_plain.one_village_silent values more === Figure_plain.one_village_silent values l} = Value_laws.village_again values c front w back
(* One more year of a mean, a total or a trend, of a share, and of a number of years. *)
let (year_more @ total) (front : Cell_spec.cell list) (c : Cell_spec.cell) (back : Cell_spec.cell list) :
    {u : unit | let l = Figure_plain.behind front back in let more = Figure_plain.behind front (c :: back) in Figure_plain.known_cells more = Figure_plain.known_cells l + Figure_plain.if_so (Figure_plain.is_known c)
      && Figure_plain.known_sum more = Figure_plain.known_sum l + (if Figure_plain.is_known c then Cell_spec.num c else 0Z) && Figure_plain.many more = Figure_plain.many l + 1Z} = Value_laws.year_put front c back
let (year_of_share_more @ total) (a : Cell_spec.cell list) (b : {b : Cell_spec.cell list | Figure_plain.many a = Figure_plain.many b}) (x : Cell_spec.cell) (y : Cell_spec.cell) (c : Cell_spec.cell list) (d : Cell_spec.cell list) :
    {u : unit | let l = Figure_plain.behind a c in let m = Figure_plain.behind b d in let p = Figure_plain.behind a (x :: c) in let q = Figure_plain.behind b (y :: d) in let one = Figure_plain.is_divided x y in
      Figure_plain.quotients_many p q = Figure_plain.quotients_many l m + Figure_plain.if_so one && Figure_plain.quotients_down p q = (if one then Cell_spec.num y else 1Z) * Figure_plain.quotients_down l m
      && Figure_plain.quotients_up p q = (if one then Cell_spec.num x * Figure_plain.quotients_down l m + Cell_spec.num y * Figure_plain.quotients_up l m else Figure_plain.quotients_up l m)} = Value_laws.year_beside a b x y c d; Value_laws.quotient_put a b x y c d
let (year_of_years_more @ total) (limit : t) (n : {n : t | 0Z <= n}) (l : {l : Cell_spec.cell list list | Figure_plain.each_has n l}) (c : {c : Cell_spec.cell list | Figure_plain.many c = Figure_plain.many l}) :
    {u : unit | let m = Figure_plain.one_year_more l c in Figure_plain.known_years m (n + 1Z) = Figure_plain.known_years l n + Figure_plain.if_so (Figure_plain.all_are_known c)
      && Figure_plain.years_at_least limit m (n + 1Z) = Figure_plain.years_at_least limit l n + Figure_plain.if_so (Figure_plain.all_are_known c && limit <= Figure_plain.amount_together c)} = Value_laws.one_year_adds limit n l c
(* With [unrated] = 1 a class with the code 4 gives the figure of a blank name. *)
let (unrated_is_blank @ total) (q : {q : Reduce_spec.given | q.Reduce_spec.unrated = 1Z}) (f : {f : Reduce_spec.wanted | Cell_spec.number f.Reduce_spec.kind = 7Z && Cell_spec.number f.Reduce_spec.extra = 1Z}) (own : Reduce_spec.own) (other : Reduce_spec.own) :
    {u : unit | not (Names_spec.code_of 1Z (Reduce_spec.name_at own.Reduce_spec.names (Reduce_spec.first_of f.Reduce_spec.columns)) === Cell_spec.known 4Z && Names_spec.code_of 1Z (Reduce_spec.name_at other.Reduce_spec.names (Reduce_spec.first_of f.Reduce_spec.columns)) === Cell_spec.missing 4Z)
      || Reduce_spec.figure_of q own f === Reduce_spec.figure_of q other f} = Value_laws.unrated_is_blank q f own other
let (not_accessed_is @ total) (u : unit) : {u : unit | Names_spec.code_of 1Z (Names_spec.Text (Value_laws.as_words [ 78Z; 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ])) === Cell_spec.known 4Z && Names_spec.code_of 1Z (Names_spec.Text []) === Cell_spec.missing 4Z} =
  Value_laws.not_accessed_def (); Value_laws.not_accessed_is ()
(* {1 Trends and reasons}  In the words of asked_plain.ml. A trend that is there is 1 when more pairs of known years go up than down and the difference is more than chance, -1 the other
   way, and else 0: no least change, no cap on the years, and [crit] as the line gives it. *)
let (each_trend @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) (i : {i : t | 0Z <= i && i < x.Figure_plain.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = Figure_plain.wanted_number f x.Figure_plain.q.Engine_spec.wanted_ in Cell_spec.number g.Reduce_spec.kind <> 2Z || (match Figure_plain.figure_asked x i f with
      | Pattern_spec.One { Pattern_spec.f = Some d; _ } -> Asked_plain.is_direction x.Figure_plain.crit_ (Asked_plain.known_numbers (Figure_plain.row_in (Figure_plain.own_of_it x i).Reduce_spec.rows (Figure_plain.column_number 1Z g.Reduce_spec.columns))) d.up && d.down = 1Z
      | Pattern_spec.One { Pattern_spec.f = None; _ } -> true | Pattern_spec.Any _ | Pattern_spec.Absent _ -> false)} =
  is_the_same l a; Trend_laws.trends_go l a x i f
(* Why a figure of one number is missing, in the words of reason_plain.ml: the first cell that is not known, and 5 when there is nothing to work out. *)
let (each_reason @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) (i : {i : t | 0Z <= i && i < x.Figure_plain.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = Figure_plain.wanted_number f x.Figure_plain.q.Engine_spec.wanted_ in Cell_spec.number g.Reduce_spec.kind = 8Z || Reason_plain.has_reason (Figure_plain.figure_asked x i f) (Reason_plain.why_missing (Figure_plain.given_of x) (Figure_plain.own_of_it x i) g)} =
  is_the_same l a; Reason_laws.reasons_told l a x i f
(* And for villages: why there is no list, and which village gives the reason of a condition that is undecided. *)
let (each_village_reason @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) (i : {i : t | 0Z <= i && i < x.Figure_plain.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = Figure_plain.wanted_number f x.Figure_plain.q.Engine_spec.wanted_ in Cell_spec.number g.Reduce_spec.kind <> 8Z
      || (let values = Reduce_spec.values_at x.Figure_plain.q.Engine_spec.values_ (Reduce_spec.first_of g.Reduce_spec.columns) in let lists = x.Figure_plain.q.Engine_spec.lists_ in match Layers_spec.list_at lists (1Z + i), Figure_plain.figure_asked x i f with
          | Layers_spec.Unlisted _, Pattern_spec.Absent r -> r = Reason_plain.why_no_list lists (1Z + i) | Layers_spec.Listed e, Pattern_spec.Any v -> Figure_plain.reason_among v = Reason_plain.first_village_gap values e | _ -> false)} =
  is_the_same l a; Reason_laws.village_reasons_told l a x i f
(* {1 Reading and refusing}  There is one watershed for each that the line names, and no other. *)
let (each_watershed_once @ total) (w : {w : t | 0Z <= w}) (unrated : t) (crit : t) (q : Engine_spec.engine) : {u : unit | Asked_plain.long (Engine_spec.engine_figures w unrated crit q) = w} = Trend_laws.no_other_watershed w unrated crit q
(* What is read of an answered line is the line: written as words it is the same, the numbers in front are those of the things, and it has a row and a name for each watershed. Without a
   watershed the number of the columns of names is that of columns without a word. *)
let (read_as_written @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) :
    {u : unit | match l with _ :: _ :: _ :: _ :: _ :: _ :: Word_spec.Word (Some c) :: Word_spec.Word (Some n) :: Word_spec.Word (Some v) :: Word_spec.Word (Some f) :: Word_spec.Word (Some p) :: rest ->
      let q = x.Figure_plain.q in let w = x.Figure_plain.w in rest === Asked_plain.write_question q && Asked_plain.is_shaped w q && Asked_plain.long q.Engine_spec.columns_ = c && (w = 0Z || Asked_plain.long q.Engine_spec.names_ = n)
        && Asked_plain.long q.Engine_spec.values_ = v && Asked_plain.long q.Engine_spec.wanted_ = f && Asked_plain.long q.Engine_spec.table = p
    | _ -> false} =
  is_the_same l a; Asked_laws.line_is_question l a x
(* And each question of this shape is read, as itself. So a line without a question below is one that no question of this shape writes. *)
let (written_as_read @ total) (w : t) (q : {q : Engine_spec.engine | Asked_plain.is_shaped w q}) (n : {n : t | w = 0Z || n = Asked_plain.long q.Engine_spec.names_}) :
    {u : unit | Engine_spec.engine_of w { Engine_spec.some_c = Asked_plain.long q.Engine_spec.columns_; some_n = n; some_v = Asked_plain.long q.Engine_spec.values_; some_f = Asked_plain.long q.Engine_spec.wanted_; some_p = Asked_plain.long q.Engine_spec.table }
      (Asked_plain.write_question q) === Some q} = Written_laws.written_is_read w q n
(* How the answer to any line begins, and so when a line is refused and with which number. 2 is no question: other first words, a number of watersheds that is no word of the format, a strange
   word, a count below 0, or words that do not come out as a question. A number of watersheds that is out of its range is 11 in front of this. Else the first kind of limit that is not kept
   decides: 11, 12 or 13. With all of them kept the answer begins with 0. *)
let (each_beginning @ total) (l : Word_spec.word list) (a : {a : t option list | Rule_plain.right l a}) :
    {u : unit | match l with
      | Word_spec.Word (Some five) :: Word_spec.Word (Some entry) :: w :: tail ->
        if not (five = 5Z && entry = 315Z) then Plain.alone a 2Z
        else if Asked_plain.strange (w :: []) then Plain.alone a 2Z
        else if not (Asked_plain.between 0Z w 100_000Z) then Plain.alone a 11Z
        else if Asked_plain.strange tail then Plain.alone a 2Z
        else (match tail with
          | unknown :: unrated :: crit :: Word_spec.Word (Some c) :: Word_spec.Word (Some n) :: Word_spec.Word (Some v) :: Word_spec.Word (Some f) :: Word_spec.Word (Some p) :: rest ->
            if c < 0Z || n < 0Z || v < 0Z || f < 0Z || p < 0Z then Plain.alone a 2Z
            else (match Engine_spec.engine_of (Asked_plain.the_number w) { Engine_spec.some_c = c; some_n = n; some_v = v; some_f = f; some_p = p } rest with
              | None -> Plain.alone a 2Z
              | Some q -> let k = Asked_plain.verdict w unknown unrated crit { Asked_plain.of_columns = c; of_names = n; of_layers = v } f p q in if k = 0Z then Plain.gives a 0Z 0Z else Plain.alone a k)
          | _ -> Plain.alone a 2Z)
      | _ -> Plain.alone a 2Z} = Taken_laws.each_beginning l a
(* Which layer a figure of villages asks: the one with its number. *)
let (layer_of_its_number @ total) (l : Layers_spec.values list) (columns : Word_spec.word list) : {u : unit | Reduce_spec.values_at l (Reduce_spec.first_of columns) === Reason_plain.layer_in l (Figure_plain.column_number 1Z columns)} =
  Reason_laws.first_told columns; Reason_laws.layer_told l (Reduce_spec.first_of columns)
(* What is not said by a line is no number, and a list that is not there is not an empty one: an amount that is known is that of each line of the village, and there is one, and else it has its reason. The same for a list. *)
let (no_amount_without_lines @ total) (values : {v : Layers_spec.values | match v with Layers_spec.No_layer -> true | Layers_spec.Layer l -> Figure_plain.no_odd l}) (k : t) :
    {u : unit | let a = Layers_spec.amount_of values k in if a.Cell_spec.why = 0Z then (match values with Layers_spec.No_layer -> false | Layers_spec.Layer l -> Figure_plain.has_line k l && Figure_plain.each_line k (Cell_spec.num a) l) else a.Cell_spec.why = Reason_plain.why_no_amount values k} = Reason_laws.amount_whole values k
let (no_list_without_lines @ total) (lists : Layers_spec.lists) (k : t) :
    {u : unit | match Layers_spec.list_at lists k with Layers_spec.Listed e -> (match lists with Layers_spec.No_lists -> false | Layers_spec.Lists l -> Figure_plain.has_list k l && Figure_plain.each_list k e l) | Layers_spec.Unlisted r -> r = Reason_plain.why_no_list lists k} = Reason_laws.list_whole lists k
(* The code of a name, for any text: one name for each code, however it is written. An absent name has its own reason. *)
let (code_of_name @ total) (table : t) (l : Word_spec.word list) : {u : unit | Reason_plain.has_code table (Reason_plain.made_plain l) (Names_spec.code_of table (Names_spec.Text l))} = Reason_laws.code_told table l
let (code_of_none @ total) (table : t) (w : Word_spec.word) : {u : unit | Names_spec.code_of table (Names_spec.Unnamed w) === Cell_spec.missing (Cell_spec.number w)} = Names_spec.code_of_def table (Names_spec.Unnamed w)
(* What is read of any line is the line, also when it is refused: so words that no question writes are not taken for one with another fault. The one thing left out is a reason that is no number, which has no place in a cell. *)
let (read_is_line @ total) (w : t) (k : Engine_spec.counts) (l : Word_spec.word list) :
    {u : unit | match Engine_spec.engine_of w k l with None -> true | Some q -> not (Asked_laws.columns_told q.Engine_spec.columns_) || l === Asked_plain.write_question q} = Asked_laws.engine_whole w k l
END
# The equations of the words of plain.ml, rows_plain.ml, names_plain.ml, pattern_plain.ml and grid_plain.ml, and those for the characters, are taken from the build.sh of
# native/watershed_texts. Whatever stands there, each has to hold, and marks.py looks that no word is without one.
piece() { sed -n "/^cat > build.watershed_texts.$1.ml /,/^END\$/p" watershed_texts/build.sh | sed '1d;$d'; }
{ echo "open Bigint"; piece words | awk '/^let \(/ { on = /\{ok : unit \| (Plain|Rows_plain|Names_plain|Pattern_plain|Grid_plain)\./ } on'; } > build/pattern_engine/words.ml
piece letters > build/pattern_engine/letters.ml
# The equations of the words of this folder. What is behind === is the text of the definition, with the name of its file in front of each word.
cat >> build/pattern_engine/words.ml <<'END'
let (number_is @ total) (w : Word_spec.word) : {ok : unit | Cell_spec.number w === (match w with Word_spec.Word (Some v) -> v | Word_spec.Word None | Word_spec.Odd -> 0Z)} = Cell_spec.number_def w
let (num_is @ total) (c : Cell_spec.cell) : {ok : unit | Cell_spec.num c === (match c.v with Some v -> v | None -> 0Z)} = Cell_spec.num_def c
let (known_is @ total) (v : t) : {ok : unit | Cell_spec.known v === { Cell_spec.v = Some v; why = 0Z }} = Cell_spec.known_def v
let (missing_is @ total) (why : t) : {ok : unit | Cell_spec.missing why === { Cell_spec.v = None; why }} = Cell_spec.missing_def why
let (first_of_is @ total) (l : Word_spec.word list) : {ok : unit | Reduce_spec.first_of l === (match l with [] -> 0Z | i :: _ -> Cell_spec.number i)} = Reduce_spec.first_of_def l
let (values_at_is @ total) (l : Layers_spec.values list) (i : t) : {ok : unit | Reduce_spec.values_at l i === (match l with [] -> Layers_spec.No_layer | x :: rest -> if i <= 1Z then x else Reduce_spec.values_at rest (i - 1Z))} = Reduce_spec.values_at_def l i
let (name_at_is @ total) (l : Names_spec.name list) (i : t) : {ok : unit | Reduce_spec.name_at l i === (match l with [] -> Names_spec.Unnamed (Word_spec.Word (Some 5Z)) | x :: rest -> if i <= 1Z then x else Reduce_spec.name_at rest (i - 1Z))} = Reduce_spec.name_at_def l i
let (all_told_is @ total) (l : Cell_spec.cell list) : {ok : unit | Asked_laws.all_told l === (match l with [] -> true | c :: more -> 0Z <= c.why && Asked_laws.all_told more)} = Asked_laws.all_told_def l
let (rows_told_is @ total) (l : Cell_spec.cell list list) : {ok : unit | Asked_laws.rows_told l === (match l with [] -> true | r :: more -> Asked_laws.all_told r && Asked_laws.rows_told more)} = Asked_laws.rows_told_def l
let (columns_told_is @ total) (l : Engine_spec.column list) : {ok : unit | Asked_laws.columns_told l === (match l with [] -> true | c :: more -> Asked_laws.rows_told c.rows_ && Asked_laws.columns_told more)} = Asked_laws.columns_told_def l
let (column_end_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Lines_plain.column_end l p === (p + 1Z + 2Z * (Plain.number_at l p * Plain.number_at l 2Z))} = Lines_plain.column_end_def l p
let (columns_end_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.columns_end l p n === (if n <= 0Z then p else Lines_plain.columns_end l (Lines_plain.column_end l p) (n - 1Z))} = Lines_plain.columns_end_def l p n
let (list_end_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Lines_plain.list_end l p === (if Plain.is_mark l (p + 1Z) then p + 2Z else p + 2Z + Plain.number_at l (p + 1Z))} = Lines_plain.list_end_def l p
let (lists_end_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.lists_end l p n === (if n <= 0Z then p else Lines_plain.lists_end l (Lines_plain.list_end l p) (n - 1Z))} = Lines_plain.lists_end_def l p n
let (layer_end_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Lines_plain.layer_end l p === (if Plain.number_at l p = 0Z then p + 1Z else p + 2Z + 2Z * Plain.number_at l (p + 1Z))} = Lines_plain.layer_end_def l p
let (layers_end_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.layers_end l p n === (if n <= 0Z then p else Lines_plain.layers_end l (Lines_plain.layer_end l p) (n - 1Z))} = Lines_plain.layers_end_def l p n
let (wanted_end_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Lines_plain.wanted_end l p === (p + 4Z + Plain.number_at l (p + 3Z))} = Lines_plain.wanted_end_def l p
let (wanteds_end_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.wanteds_end l p n === (if n <= 0Z then p else Lines_plain.wanteds_end l (Lines_plain.wanted_end l p) (n - 1Z))} = Lines_plain.wanteds_end_def l p n
let (names_at_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.names_at l === (Lines_plain.columns_end l 11Z (Plain.number_at l 6Z))} = Lines_plain.names_at_def l
let (all_names_there_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.all_names_there l === (Plain.number_at l 7Z * Plain.number_at l 2Z)} = Lines_plain.all_names_there_def l
let (lists_at_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.lists_at l === (Names_plain.names_end l (Lines_plain.names_at l) (Lines_plain.all_names_there l))} = Lines_plain.lists_at_def l
let (layers_at_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.layers_at l === (let p = Lines_plain.lists_at l in if Plain.number_at l p = 0Z then p + 1Z else Lines_plain.lists_end l (p + 2Z) (Plain.number_at l (p + 1Z)))} = Lines_plain.layers_at_def l
let (wanteds_at_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.wanteds_at l === (Lines_plain.layers_end l (Lines_plain.layers_at l) (Plain.number_at l 8Z))} = Lines_plain.wanteds_at_def l
let (patterns_at_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.patterns_at l === (Lines_plain.wanteds_end l (Lines_plain.wanteds_at l) (Plain.number_at l 9Z))} = Lines_plain.patterns_at_def l
let (column_at_is @ total) (l : Word_spec.word list) (c : t) : {ok : unit | Lines_plain.column_at l c === (Lines_plain.columns_end l 11Z (c - 1Z))} = Lines_plain.column_at_def l c
let (years_in_is @ total) (l : Word_spec.word list) (c : t) : {ok : unit | Lines_plain.years_in l c === (Plain.number_at l (Lines_plain.column_at l c))} = Lines_plain.years_in_def l c
let (layer_at_is @ total) (l : Word_spec.word list) (v : t) : {ok : unit | Lines_plain.layer_at l v === (Lines_plain.layers_end l (Lines_plain.layers_at l) (v - 1Z))} = Lines_plain.layer_at_def l v
let (wanted_at_is @ total) (l : Word_spec.word list) (f : t) : {ok : unit | Lines_plain.wanted_at l f === (Lines_plain.wanteds_end l (Lines_plain.wanteds_at l) (f - 1Z))} = Lines_plain.wanted_at_def l f
let (name_place_is @ total) (l : Word_spec.word list) (c : t) (w : t) : {ok : unit | Lines_plain.name_place l c w === (Names_plain.names_end l (Lines_plain.names_at l) ((c - 1Z) * Plain.number_at l 2Z + (w - 1Z)))} = Lines_plain.name_place_def l c w
let (is_length_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Lines_plain.is_length l p === (Plain.is_number l p && 0Z <= Plain.number_at l p)} = Lines_plain.is_length_def l p
let (columns_stand_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.columns_stand l p n === (n <= 0Z || (Lines_plain.is_length l p && Lines_plain.column_end l p <= Plain.amount l && Lines_plain.columns_stand l (Lines_plain.column_end l p) (n - 1Z)))} = Lines_plain.columns_stand_def l p n
let (lists_stand_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.lists_stand l p n === (n <= 0Z || ((Plain.is_mark l (p + 1Z) || Lines_plain.is_length l (p + 1Z)) && Lines_plain.list_end l p <= Plain.amount l && Lines_plain.lists_stand l (Lines_plain.list_end l p) (n - 1Z)))} = Lines_plain.lists_stand_def l p n
let (is_layer_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Lines_plain.is_layer l p === (Plain.is_number l p && (Plain.number_at l p = 0Z || (Plain.number_at l p = 1Z && Lines_plain.is_length l (p + 1Z))))} = Lines_plain.is_layer_def l p
let (layers_stand_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.layers_stand l p n === (n <= 0Z || (Lines_plain.is_layer l p && Lines_plain.layer_end l p <= Plain.amount l && Lines_plain.layers_stand l (Lines_plain.layer_end l p) (n - 1Z)))} = Lines_plain.layers_stand_def l p n
let (wanteds_stand_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.wanteds_stand l p n === (n <= 0Z || (Lines_plain.is_length l (p + 3Z) && Lines_plain.wanted_end l p <= Plain.amount l && Lines_plain.wanteds_stand l (Lines_plain.wanted_end l p) (n - 1Z)))} = Lines_plain.wanteds_stand_def l p n
let (some_strange_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Lines_plain.some_strange l p === (p < Plain.amount l && ((not (Plain.is_number l p) && not (Plain.is_mark l p)) || Lines_plain.some_strange l (p + 1Z)))} = Lines_plain.some_strange_def l p
let (parts_stand_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.parts_stand l === (Lines_plain.is_length l 6Z && Lines_plain.is_length l 7Z && Lines_plain.is_length l 8Z && Lines_plain.is_length l 9Z && Lines_plain.is_length l 10Z && Lines_plain.columns_stand l 11Z (Plain.number_at l 6Z) && Names_plain.names_fit l (Lines_plain.names_at l) (Lines_plain.all_names_there l)
  && Lines_plain.is_layer l (Lines_plain.lists_at l) && (Plain.number_at l (Lines_plain.lists_at l) = 0Z || Lines_plain.lists_stand l (Lines_plain.lists_at l + 2Z) (Plain.number_at l (Lines_plain.lists_at l + 1Z))) && Lines_plain.layers_stand l (Lines_plain.layers_at l) (Plain.number_at l 8Z)
  && Lines_plain.wanteds_stand l (Lines_plain.wanteds_at l) (Plain.number_at l 9Z) && Pattern_plain.table_fits l (Lines_plain.patterns_at l) (Plain.number_at l 10Z) && Pattern_plain.table_end l (Lines_plain.patterns_at l) (Plain.number_at l 10Z) = Plain.amount l)} = Lines_plain.parts_stand_def l
let (can_be_read_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.can_be_read l === (not (Lines_plain.some_strange l 3Z) && Lines_plain.parts_stand l)} = Lines_plain.can_be_read_def l
let (beyond_is @ total) (l : Word_spec.word list) (i : t) (stop : t) (high : t) : {ok : unit | Lines_plain.beyond l i stop high === (i < stop && (Plain.bad_argument l i 1Z high || Lines_plain.beyond l (i + 1Z) stop high))} = Lines_plain.beyond_def l i stop high
let (once_more_is @ total) (l : Word_spec.word list) (c : t) (i : t) (stop : t) : {ok : unit | Lines_plain.once_more l c i stop === (i < stop && (Plain.number_at l i = c || Lines_plain.once_more l c (i + 1Z) stop))} = Lines_plain.once_more_def l c i stop
let (repeated_is @ total) (l : Word_spec.word list) (i : t) (stop : t) : {ok : unit | Lines_plain.repeated l i stop === (i < stop && (Lines_plain.once_more l (Plain.number_at l i) (i + 1Z) stop || Lines_plain.repeated l (i + 1Z) stop))} = Lines_plain.repeated_def l i stop
let (uneven_is @ total) (l : Word_spec.word list) (years : t) (i : t) (stop : t) : {ok : unit | Lines_plain.uneven l years i stop === (i < stop && (Lines_plain.years_in l (Plain.number_at l i) <> years || Lines_plain.uneven l years (i + 1Z) stop))} = Lines_plain.uneven_def l years i stop
let (how_many_things_is @ total) (l : Word_spec.word list) (kind : t) : {ok : unit | Lines_plain.how_many_things l kind === (if kind = 8Z then Plain.number_at l 8Z else if kind = 7Z then Plain.number_at l 7Z else Plain.number_at l 6Z)} = Lines_plain.how_many_things_def l kind
let (bad_extra_is @ total) (l : Word_spec.word list) (kind : t) (i : t) : {ok : unit | Lines_plain.bad_extra l kind i === (if kind = 5Z then Plain.bad_argument l i (-10_000Z * 1_000_000_000_000Z) (10_000Z * 1_000_000_000_000Z) else if kind = 7Z then Plain.bad_argument l i 0Z 1Z else Plain.bad_argument l i 0Z 0Z)} = Lines_plain.bad_extra_def l kind i
let (bad_number_is @ total) (kind : t) (n : t) : {ok : unit | Lines_plain.bad_number kind n === (if kind = 4Z || kind = 5Z then Plain.outside 1Z n 20Z else if kind = 3Z then n <> 2Z else n <> 1Z)} = Lines_plain.bad_number_def kind n
let (bad_wanted_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Lines_plain.bad_wanted l p === (let kind = Plain.number_at l p in let first = p + 4Z in let stop = Lines_plain.wanted_end l p in
  Plain.bad_argument l p 1Z 8Z || Plain.bad_argument l (p + 1Z) 0Z 1Z || Lines_plain.bad_extra l kind (p + 2Z) || Lines_plain.bad_number kind (stop - first) || Lines_plain.beyond l first stop (Lines_plain.how_many_things l kind)
  || (kind <> 3Z && Lines_plain.repeated l first stop) || ((kind = 3Z || kind = 5Z) && Lines_plain.uneven l (Lines_plain.years_in l (Plain.number_at l first)) first stop) || (kind = 6Z && 2Z <= Lines_plain.years_in l (Plain.number_at l first)))} = Lines_plain.bad_wanted_def l p
let (bad_wanteds_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.bad_wanteds l p n === (1Z <= n && (Lines_plain.bad_wanted l p || Lines_plain.bad_wanteds l (Lines_plain.wanted_end l p) (n - 1Z)))} = Lines_plain.bad_wanteds_def l p n
let (wrong_conditions_is @ total) (l : Word_spec.word list) (c : t) (stop : t) : {ok : unit | Lines_plain.wrong_conditions l c stop === (c < stop && (Plain.bad_argument l c 1Z (Plain.number_at l 9Z) || Plain.bad_argument l (c + 1Z) 1Z 6Z || Pattern_plain.bad_fraction l (c + 2Z) || Lines_plain.wrong_conditions l (c + 4Z) stop))} = Lines_plain.wrong_conditions_def l c stop
let (wrong_table_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.wrong_table l p n === (1Z <= n && (Plain.bad_argument l p 0Z 1Z || Lines_plain.wrong_conditions l (p + 2Z) (Pattern_plain.pattern_end l p) || Lines_plain.wrong_table l (Pattern_plain.pattern_end l p) (n - 1Z)))} = Lines_plain.wrong_table_def l p n
let (engine_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.engine_argument l === (Plain.bad_argument l 3Z 0Z 1Z || Plain.bad_argument l 4Z 0Z 1Z || Plain.bad_argument l 5Z 0Z 1_000_000_000Z || Lines_plain.bad_wanteds l (Lines_plain.wanteds_at l) (Plain.number_at l 9Z) || Lines_plain.wrong_table l (Lines_plain.patterns_at l) (Plain.number_at l 10Z))} = Lines_plain.engine_argument_def l
let (bad_years_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.bad_years l p n === (1Z <= n && (Plain.outside 1Z (Plain.number_at l p) 1_000Z || Lines_plain.bad_years l (Lines_plain.column_end l p) (n - 1Z)))} = Lines_plain.bad_years_def l p n
let (long_list_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.long_list l p n === (1Z <= n && (10_001Z <= Plain.number_at l (p + 1Z) || Lines_plain.long_list l (Lines_plain.list_end l p) (n - 1Z)))} = Lines_plain.long_list_def l p n
let (how_many_lists_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.how_many_lists l === (if Plain.number_at l (Lines_plain.lists_at l) = 0Z then 0Z else Plain.number_at l (Lines_plain.lists_at l + 1Z))} = Lines_plain.how_many_lists_def l
let (engine_size_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.engine_size l === (1_001Z <= Plain.number_at l 9Z || 101Z <= Plain.number_at l 10Z || Pattern_plain.bad_lengths l (Lines_plain.patterns_at l) (Plain.number_at l 10Z) || Lines_plain.bad_years l 11Z (Plain.number_at l 6Z)
  || Names_plain.some_long_name l (Lines_plain.names_at l) (Lines_plain.all_names_there l) || Lines_plain.long_list l (Lines_plain.lists_at l + 2Z) (Lines_plain.how_many_lists l))} = Lines_plain.engine_size_def l
let (divides_is @ total) (l : Word_spec.word list) (c : t) (p : t) (n : t) : {ok : unit | Lines_plain.divides l c p n === (1Z <= n && ((Plain.number_at l p = 3Z && Plain.number_at l (p + 5Z) = c) || Lines_plain.divides l c (Lines_plain.wanted_end l p) (n - 1Z)))} = Lines_plain.divides_def l c p n
let (lowest_is @ total) (l : Word_spec.word list) (c : t) : {ok : unit | Lines_plain.lowest l c === (if Lines_plain.divides l c (Lines_plain.wanteds_at l) (Plain.number_at l 9Z) then 0Z else -100_000_000Z * 1_000_000Z)} = Lines_plain.lowest_def l c
let (bad_columns__is @ total) (l : Word_spec.word list) (c : t) (p : t) (n : t) : {ok : unit | Lines_plain.bad_columns_ l c p n === (1Z <= n && (Plain.some_bad l (p + 1Z) (Lines_plain.column_end l p) (Lines_plain.lowest l c) (100_000_000Z * 1_000_000Z) || Lines_plain.bad_columns_ l (c + 1Z) (Lines_plain.column_end l p) (n - 1Z)))} = Lines_plain.bad_columns__def l c p n
let (bad_key_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Lines_plain.bad_key l p === (not (Plain.is_number l p) || Plain.number_at l p <= 0Z)} = Lines_plain.bad_key_def l p
let (bad_list_key_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.bad_list_key l p n === (1Z <= n && (Lines_plain.bad_key l p || Lines_plain.bad_list_key l (Lines_plain.list_end l p) (n - 1Z)))} = Lines_plain.bad_list_key_def l p n
let (bad_lines_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.bad_lines l p n === (1Z <= n && (Lines_plain.bad_key l p || (not (Plain.is_mark l (p + 1Z)) && Plain.bad_argument l (p + 1Z) (-100_000_000Z * 1_000_000Z) (100_000_000Z * 1_000_000Z)) || Lines_plain.bad_lines l (p + 2Z) (n - 1Z)))} = Lines_plain.bad_lines_def l p n
let (bad_layers_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Lines_plain.bad_layers l p n === (1Z <= n && ((Plain.number_at l p <> 0Z && Lines_plain.bad_lines l (p + 2Z) (Plain.number_at l (p + 1Z))) || Lines_plain.bad_layers l (Lines_plain.layer_end l p) (n - 1Z)))} = Lines_plain.bad_layers_def l p n
let (engine_range_is @ total) (l : Word_spec.word list) : {ok : unit | Lines_plain.engine_range l === (Lines_plain.bad_columns_ l 1Z 11Z (Plain.number_at l 6Z) || Names_plain.some_bad_name l (Lines_plain.names_at l) (Lines_plain.all_names_there l) || Lines_plain.bad_list_key l (Lines_plain.lists_at l + 2Z) (Lines_plain.how_many_lists l) || Lines_plain.bad_layers l (Lines_plain.layers_at l) (Plain.number_at l 8Z))} = Lines_plain.engine_range_def l
let (row_place_is @ total) (l : Word_spec.word list) (c : t) (w : t) : {ok : unit | Patterns_plain.row_place l c w === (Lines_plain.column_at l c + 1Z + 2Z * (Lines_plain.years_in l c * (w - 1Z)))} = Patterns_plain.row_place_def l c w
let (alone__is @ total) (l : Word_spec.word list) (c : t) (w : t) : {ok : unit | Patterns_plain.alone_ l c w === ({ Rows_plain.x = Patterns_plain.row_place l c w; x_step = 2Z; y = -1Z; y_step = 0Z; n = Lines_plain.years_in l c })} = Patterns_plain.alone__def l c w
let (against_is @ total) (l : Word_spec.word list) (c : t) (d : t) (w : t) : {ok : unit | Patterns_plain.against l c d w === ({ Rows_plain.x = Patterns_plain.row_place l c w; x_step = 2Z; y = Patterns_plain.row_place l d w; y_step = 2Z; n = Lines_plain.years_in l c })} = Patterns_plain.against_def l c d w
let (known_in_is @ total) (l : Word_spec.word list) (w : t) (i : t) (stop : t) : {ok : unit | Patterns_plain.known_in l w i stop === (if stop <= i then 0Z else Patterns_plain.known_in l w (i + 1Z) stop + Rows_plain.used_from l (Patterns_plain.alone_ l (Plain.number_at l i) w) 1Z)} = Patterns_plain.known_in_def l w i stop
let (sum_in_is @ total) (l : Word_spec.word list) (w : t) (i : t) (stop : t) : {ok : unit | Patterns_plain.sum_in l w i stop === (if stop <= i then 0Z else Patterns_plain.sum_in l w (i + 1Z) stop + Rows_plain.worths l (Patterns_plain.alone_ l (Plain.number_at l i) w) 1Z)} = Patterns_plain.sum_in_def l w i stop
let (lack_in_is @ total) (l : Word_spec.word list) (w : t) (i : t) (stop : t) : {ok : unit | Patterns_plain.lack_in l w i stop === (if stop <= i then 0Z else Plain.or_else (Rows_plain.lack_from l (Patterns_plain.alone_ l (Plain.number_at l i) w) 1Z) (Patterns_plain.lack_in l w (i + 1Z) stop))} = Patterns_plain.lack_in_def l w i stop
let (year_sum_is @ total) (l : Word_spec.word list) (w : t) (j : t) (i : t) (stop : t) : {ok : unit | Patterns_plain.year_sum l w j i stop === (if stop <= i then 0Z else Patterns_plain.year_sum l w j (i + 1Z) stop + Plain.number_at l (Patterns_plain.row_place l (Plain.number_at l i) w + 2Z * (j - 1Z)))} = Patterns_plain.year_sum_def l w j i stop
let (year_lack_is @ total) (l : Word_spec.word list) (w : t) (j : t) (i : t) (stop : t) : {ok : unit | Patterns_plain.year_lack l w j i stop === (if stop <= i then 0Z else Plain.or_else (Plain.why l (Patterns_plain.row_place l (Plain.number_at l i) w + 2Z * (j - 1Z))) (Patterns_plain.year_lack l w j (i + 1Z) stop))} = Patterns_plain.year_lack_def l w j i stop
let (years_known_is @ total) (l : Word_spec.word list) (w : t) (i : t) (stop : t) (j : t) (last : t) : {ok : unit | Patterns_plain.years_known l w i stop j last === (if last < j then 0Z else Patterns_plain.years_known l w i stop (j + 1Z) last + Plain.flag (Patterns_plain.year_lack l w j i stop = 0Z))} = Patterns_plain.years_known_def l w i stop j last
let (years_reaching_is @ total) (l : Word_spec.word list) (w : t) (limit : t) (i : t) (stop : t) (j : t) (last : t) : {ok : unit | Patterns_plain.years_reaching l w limit i stop j last === (if last < j then 0Z else Patterns_plain.years_reaching l w limit i stop (j + 1Z) last + Plain.flag (Patterns_plain.year_lack l w j i stop = 0Z && limit <= Patterns_plain.year_sum l w j i stop))} = Patterns_plain.years_reaching_def l w limit i stop j last
let (years_lack_is @ total) (l : Word_spec.word list) (w : t) (i : t) (stop : t) (j : t) (last : t) : {ok : unit | Patterns_plain.years_lack l w i stop j last === (if last < j then 0Z else Plain.or_else (Patterns_plain.year_lack l w j i stop) (Patterns_plain.years_lack l w i stop (j + 1Z) last))} = Patterns_plain.years_lack_def l w i stop j last
let (code_why_is @ total) (l : Word_spec.word list) (table : t) (p : t) : {ok : unit | Patterns_plain.code_why l table p === (let r = Names_plain.code_reason l table p in if r = 0Z && table = 1Z && Plain.number_at l 4Z = 1Z && Names_plain.code_at l table p = 4Z then 4Z else r)} = Patterns_plain.code_why_def l table p
let (skipping_is @ total) (gaps : t) (known : t) (first : t) : {ok : unit | Patterns_plain.skipping gaps known first === (if gaps = 1Z && 1Z <= known then 0Z else first)} = Patterns_plain.skipping_def gaps known first
let (number_why_is @ total) (l : Word_spec.word list) (w : t) (p : t) : {ok : unit | Patterns_plain.number_why l w p === (let kind = Plain.number_at l p in let gaps = Plain.number_at l (p + 1Z) in let i = p + 4Z in let stop = Lines_plain.wanted_end l p in let c = Plain.number_at l i in let r = Patterns_plain.alone_ l c w in
  if kind = 1Z then Rows_plain.row_why l r gaps
  else if kind = 2Z then Rows_plain.trend_why l r 1Z gaps
  else if kind = 3Z then (let r = Patterns_plain.against l c (Plain.number_at l (p + 5Z)) w in Plain.or_else (Rows_plain.row_why l r gaps) (Plain.no_answer_if (Rows_plain.quotient_count l r 1Z = 0Z)))
  else if kind = 4Z then Patterns_plain.skipping gaps (Patterns_plain.known_in l w i stop) (Patterns_plain.lack_in l w i stop)
  else if kind = 5Z then Patterns_plain.skipping gaps (Patterns_plain.years_known l w i stop 1Z (Lines_plain.years_in l c)) (Patterns_plain.years_lack l w i stop 1Z (Lines_plain.years_in l c))
  else if kind = 6Z then (let r = Plain.why l (Patterns_plain.row_place l c w) in if r = 0Z || (2Z <= r && r <= 4Z) then 0Z else r)
  else Patterns_plain.code_why l (Plain.number_at l (p + 2Z)) (Lines_plain.name_place l c w))} = Patterns_plain.number_why_def l w p
let (number_top_is @ total) (l : Word_spec.word list) (w : t) (p : t) : {ok : unit | Patterns_plain.number_top l w p === (let kind = Plain.number_at l p in let i = p + 4Z in let stop = Lines_plain.wanted_end l p in let c = Plain.number_at l i in let r = Patterns_plain.alone_ l c w in
  if kind = 1Z then Rows_plain.worths l r 1Z
  else if kind = 2Z then Rows_plain.trend l r 1Z (Plain.number_at l 5Z)
  else if kind = 3Z then (let r = Patterns_plain.against l c (Plain.number_at l (p + 5Z)) w in Rows_plain.quotient_total l r (Rows_plain.shared l r 1Z) 1Z)
  else if kind = 4Z then Patterns_plain.sum_in l w i stop
  else if kind = 5Z then Patterns_plain.years_reaching l w (Plain.number_at l (p + 2Z)) i stop 1Z (Lines_plain.years_in l c)
  else if kind = 6Z then Plain.flag (Plain.why l (Patterns_plain.row_place l c w) <> 2Z)
  else Names_plain.code_at l (Plain.number_at l (p + 2Z)) (Lines_plain.name_place l c w))} = Patterns_plain.number_top_def l w p
let (number_under_is @ total) (l : Word_spec.word list) (w : t) (p : t) : {ok : unit | Patterns_plain.number_under l w p === (let kind = Plain.number_at l p in let c = Plain.number_at l (p + 4Z) in
  if kind = 1Z then Rows_plain.used_from l (Patterns_plain.alone_ l c w) 1Z else if kind = 3Z then (let r = Patterns_plain.against l c (Plain.number_at l (p + 5Z)) w in Rows_plain.quotient_count l r 1Z * Rows_plain.shared l r 1Z) else 1Z)} = Patterns_plain.number_under_def l w p
let (list_home_is @ total) (l : Word_spec.word list) (k : t) (p : t) (n : t) : {ok : unit | Patterns_plain.list_home l k p n === (if n <= 0Z then -1Z else if Plain.number_at l p = k then p else Patterns_plain.list_home l k (Lines_plain.list_end l p) (n - 1Z))} = Patterns_plain.list_home_def l k p n
let (alike_is @ total) (l : Word_spec.word list) (p : t) (q : t) : {ok : unit | Patterns_plain.alike l p q === (if Plain.is_mark l p then Plain.is_mark l q else if Plain.is_number l p then Plain.is_number l q && Plain.number_at l p = Plain.number_at l q else not (Plain.is_mark l q) && not (Plain.is_number l q))} = Patterns_plain.alike_def l p q
let (all_alike_is @ total) (l : Word_spec.word list) (p : t) (q : t) (n : t) : {ok : unit | Patterns_plain.all_alike l p q n === (n <= 0Z || (Patterns_plain.alike l p q && Patterns_plain.all_alike l (p + 1Z) (q + 1Z) (n - 1Z)))} = Patterns_plain.all_alike_def l p q n
let (same_lists_is @ total) (l : Word_spec.word list) (p : t) (q : t) : {ok : unit | Patterns_plain.same_lists l p q === (Patterns_plain.alike l (p + 1Z) (q + 1Z) && Patterns_plain.all_alike l (p + 2Z) (q + 2Z) (Plain.number_at l (p + 1Z)))} = Patterns_plain.same_lists_def l p q
let (other_list_is @ total) (l : Word_spec.word list) (k : t) (q : t) (p : t) (n : t) : {ok : unit | Patterns_plain.other_list l k q p n === (1Z <= n && ((Plain.number_at l p = k && not (Patterns_plain.same_lists l q p)) || Patterns_plain.other_list l k q (Lines_plain.list_end l p) (n - 1Z)))} = Patterns_plain.other_list_def l k q p n
let (home_of_is @ total) (l : Word_spec.word list) (w : t) : {ok : unit | Patterns_plain.home_of l w === (Patterns_plain.list_home l w (Lines_plain.lists_at l + 2Z) (Lines_plain.how_many_lists l))} = Patterns_plain.home_of_def l w
let (list_why_is @ total) (l : Word_spec.word list) (w : t) : {ok : unit | Patterns_plain.list_why l w === (let q = Patterns_plain.home_of l w in
  if Plain.number_at l (Lines_plain.lists_at l) = 0Z then 1Z else if q < 0Z then 2Z else if Patterns_plain.other_list l w q (Lines_plain.lists_at l + 2Z) (Lines_plain.how_many_lists l) then 3Z else if Plain.is_mark l (q + 1Z) then 4Z else 0Z)} = Patterns_plain.list_why_def l w
let (value_home_is @ total) (l : Word_spec.word list) (k : t) (p : t) (n : t) : {ok : unit | Patterns_plain.value_home l k p n === (if n <= 0Z then -1Z else if Plain.number_at l p = k then p else Patterns_plain.value_home l k (p + 2Z) (n - 1Z))} = Patterns_plain.value_home_def l k p n
let (other_value_is @ total) (l : Word_spec.word list) (k : t) (q : t) (p : t) (n : t) : {ok : unit | Patterns_plain.other_value l k q p n === (1Z <= n && ((Plain.number_at l p = k && not (Patterns_plain.alike l (q + 1Z) (p + 1Z))) || Patterns_plain.other_value l k q (p + 2Z) (n - 1Z)))} = Patterns_plain.other_value_def l k q p n
let (amount_place_is @ total) (l : Word_spec.word list) (p : t) (k : t) : {ok : unit | Patterns_plain.amount_place l p k === (Patterns_plain.value_home l k (p + 2Z) (Plain.number_at l (p + 1Z)) + 1Z)} = Patterns_plain.amount_place_def l p k
let (amount_why_is @ total) (l : Word_spec.word list) (p : t) (k : t) : {ok : unit | Patterns_plain.amount_why l p k === (let q = Patterns_plain.value_home l k (p + 2Z) (Plain.number_at l (p + 1Z)) in
  if Plain.number_at l p = 0Z then 1Z else if q < 0Z then 2Z else if Patterns_plain.other_value l k q (p + 2Z) (Plain.number_at l (p + 1Z)) then 3Z else if Plain.is_mark l (q + 1Z) then 4Z else 0Z)} = Patterns_plain.amount_why_def l p k
let (fulfils_is @ total) (l : Word_spec.word list) (c : t) (top : t) (under : t) : {ok : unit | Patterns_plain.fulfils l c top under === (Plain.satisfies (Plain.number_at l (c + 1Z)) (top * Plain.number_at l (c + 3Z)) (Plain.number_at l (c + 2Z) * under))} = Patterns_plain.fulfils_def l c top under
let (one_fulfils_is @ total) (l : Word_spec.word list) (c : t) (p : t) (i : t) (stop : t) : {ok : unit | Patterns_plain.one_fulfils l c p i stop === (i < stop && ((1Z <= Plain.number_at l i && Patterns_plain.amount_why l p (Plain.number_at l i) = 0Z && Patterns_plain.fulfils l c (Plain.number_at l (Patterns_plain.amount_place l p (Plain.number_at l i))) 1Z) || Patterns_plain.one_fulfils l c p (i + 1Z) stop))} = Patterns_plain.one_fulfils_def l c p i stop
let (first_silent_is @ total) (l : Word_spec.word list) (p : t) (i : t) (stop : t) : {ok : unit | Patterns_plain.first_silent l p i stop === (if stop <= i then 0Z else Plain.or_else (if 1Z <= Plain.number_at l i then Patterns_plain.amount_why l p (Plain.number_at l i) else 0Z) (Patterns_plain.first_silent l p (i + 1Z) stop))} = Patterns_plain.first_silent_def l p i stop
let (asks_is @ total) (l : Word_spec.word list) (c : t) : {ok : unit | Patterns_plain.asks l c === (Lines_plain.wanted_at l (Plain.number_at l c))} = Patterns_plain.asks_def l c
let (is_fulfilled_is @ total) (l : Word_spec.word list) (w : t) (c : t) : {ok : unit | Patterns_plain.is_fulfilled l w c === (let p = Patterns_plain.asks l c in
  if Plain.number_at l p = 8Z then (let q = Patterns_plain.home_of l w in Patterns_plain.list_why l w = 0Z && Patterns_plain.one_fulfils l c (Lines_plain.layer_at l (Plain.number_at l (p + 4Z))) (q + 2Z) (Lines_plain.list_end l q))
  else Patterns_plain.number_why l w p = 0Z && Patterns_plain.fulfils l c (Patterns_plain.number_top l w p) (Patterns_plain.number_under l w p))} = Patterns_plain.is_fulfilled_def l w c
let (unknown_why_is @ total) (l : Word_spec.word list) (w : t) (c : t) : {ok : unit | Patterns_plain.unknown_why l w c === (let p = Patterns_plain.asks l c in
  if Plain.number_at l 3Z = 1Z || Patterns_plain.is_fulfilled l w c then 0Z
  else if Plain.number_at l p = 8Z then (let q = Patterns_plain.home_of l w in Plain.or_else (Patterns_plain.list_why l w) (Patterns_plain.first_silent l (Lines_plain.layer_at l (Plain.number_at l (p + 4Z))) (q + 2Z) (Lines_plain.list_end l q)))
  else Patterns_plain.number_why l w p)} = Patterns_plain.unknown_why_def l w c
let (fulfilled_is @ total) (l : Word_spec.word list) (w : t) (c : t) (stop : t) : {ok : unit | Patterns_plain.fulfilled l w c stop === (if stop <= c then 0Z else Patterns_plain.fulfilled l w (c + 4Z) stop + Plain.flag (Patterns_plain.is_fulfilled l w c))} = Patterns_plain.fulfilled_def l w c stop
let (one_fails_is @ total) (l : Word_spec.word list) (w : t) (c : t) (stop : t) : {ok : unit | Patterns_plain.one_fails l w c stop === (c < stop && ((not (Patterns_plain.is_fulfilled l w c) && Patterns_plain.unknown_why l w c = 0Z) || Patterns_plain.one_fails l w (c + 4Z) stop))} = Patterns_plain.one_fails_def l w c stop
let (first_unclear_is @ total) (l : Word_spec.word list) (w : t) (c : t) (stop : t) : {ok : unit | Patterns_plain.first_unclear l w c stop === (if stop <= c then 0Z else Plain.or_else (Patterns_plain.unknown_why l w c) (Patterns_plain.first_unclear l w (c + 4Z) stop))} = Patterns_plain.first_unclear_def l w c stop
let (fails_in_is @ total) (l : Word_spec.word list) (w : t) (p : t) : {ok : unit | Patterns_plain.fails_in l w p === (Patterns_plain.one_fails l w (p + 2Z) (Pattern_plain.pattern_end l p))} = Patterns_plain.fails_in_def l w p
let (unclear_in_is @ total) (l : Word_spec.word list) (w : t) (p : t) : {ok : unit | Patterns_plain.unclear_in l w p === (if Patterns_plain.fails_in l w p then 0Z else Patterns_plain.first_unclear l w (p + 2Z) (Pattern_plain.pattern_end l p))} = Patterns_plain.unclear_in_def l w p
let (holds_at_is @ total) (l : Word_spec.word list) (w : t) (p : t) : {ok : unit | Patterns_plain.holds_at l w p === (not (Patterns_plain.fails_in l w p) && Patterns_plain.unclear_in l w p = 0Z)} = Patterns_plain.holds_at_def l w p
let (intensity_is @ total) (l : Word_spec.word list) (w : t) (p : t) (n : t) : {ok : unit | Patterns_plain.intensity l w p n === (if n <= 0Z then 0Z else Plain.flag (Plain.number_at l p = 1Z && Patterns_plain.holds_at l w p) + Patterns_plain.intensity l w (Pattern_plain.pattern_end l p) (n - 1Z))} = Patterns_plain.intensity_def l w p n
let (unclear_is @ total) (l : Word_spec.word list) (w : t) (p : t) (n : t) : {ok : unit | Patterns_plain.unclear l w p n === (if n <= 0Z then 0Z else Plain.flag (Plain.number_at l p = 1Z && Patterns_plain.unclear_in l w p <> 0Z) + Patterns_plain.unclear l w (Pattern_plain.pattern_end l p) (n - 1Z))} = Patterns_plain.unclear_def l w p n
let (pattern_items_is @ total) (l : Word_spec.word list) (w : t) (p : t) (n : t) (rest : Grid_plain.item list) : {ok : unit | Patterns_plain.pattern_items l w p n rest === (if n <= 0Z then rest else Grid_plain.Figure (Patterns_plain.unclear_in l w p, Plain.flag (Patterns_plain.holds_at l w p), 1Z) :: Grid_plain.Number (Patterns_plain.fulfilled l w (p + 2Z) (Pattern_plain.pattern_end l p)) :: Patterns_plain.pattern_items l w (Pattern_plain.pattern_end l p) (n - 1Z) rest)} = Patterns_plain.pattern_items_def l w p n rest
let (watershed_items_is @ total) (l : Word_spec.word list) (w : t) (rest : Grid_plain.item list) : {ok : unit | Patterns_plain.watershed_items l w rest === (if Plain.number_at l 2Z < w then rest
  else
    let p = Lines_plain.patterns_at l in let n = Plain.number_at l 10Z in
    Patterns_plain.pattern_items l w p n (Grid_plain.Number (Patterns_plain.intensity l w p n) :: Grid_plain.Number (Patterns_plain.unclear l w p n) :: Patterns_plain.watershed_items l (w + 1Z) rest))} = Patterns_plain.watershed_items_def l w rest
let (places_held_is @ total) (l : Word_spec.word list) (p : t) (w : t) : {ok : unit | Patterns_plain.places_held l p w === (if Plain.number_at l 2Z < w then 0Z else Patterns_plain.places_held l p (w + 1Z) + Plain.flag (Patterns_plain.holds_at l w p))} = Patterns_plain.places_held_def l p w
let (places_unclear_is @ total) (l : Word_spec.word list) (p : t) (w : t) : {ok : unit | Patterns_plain.places_unclear l p w === (if Plain.number_at l 2Z < w then 0Z else Patterns_plain.places_unclear l p (w + 1Z) + Plain.flag (Patterns_plain.unclear_in l w p <> 0Z))} = Patterns_plain.places_unclear_def l p w
let (held_somewhere_is @ total) (l : Word_spec.word list) (p : t) (w : t) : {ok : unit | Patterns_plain.held_somewhere l p w === (w <= Plain.number_at l 2Z && (Patterns_plain.holds_at l w p || Patterns_plain.held_somewhere l p (w + 1Z)))} = Patterns_plain.held_somewhere_def l p w
let (tehsil_items_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Patterns_plain.tehsil_items l p n === (if n <= 0Z then [] else Grid_plain.Number (Patterns_plain.places_held l p 1Z) :: Grid_plain.Number (Patterns_plain.places_unclear l p 1Z) :: Grid_plain.Number (Plain.flag (Patterns_plain.held_somewhere l p 1Z)) :: Patterns_plain.tehsil_items l (Pattern_plain.pattern_end l p) (n - 1Z))} = Patterns_plain.tehsil_items_def l p n
let (engine_items_is @ total) (l : Word_spec.word list) : {ok : unit | Patterns_plain.engine_items l === (Patterns_plain.watershed_items l 1Z (Patterns_plain.tehsil_items l (Lines_plain.patterns_at l) (Plain.number_at l 10Z)))} = Patterns_plain.engine_items_def l
let (engine_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Patterns_plain.engine_says l a === (Grid_plain.shows a 1Z (Patterns_plain.engine_items l))} = Patterns_plain.engine_says_def l a
let (is_engine_is @ total) (l : Word_spec.word list) : {ok : unit | Rule_plain.is_engine l === (Plain.is_number l 0Z && Plain.number_at l 0Z = 5Z && Plain.is_number l 1Z && Plain.number_at l 1Z = 315Z)} = Rule_plain.is_engine_def l
let (engine_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.engine_right l a === (if Plain.is_number l 2Z || Plain.is_mark l 2Z then
    if Plain.bad_argument l 2Z 0Z 100_000Z then Plain.alone a 11Z
    else Plain.settled (Lines_plain.can_be_read l) (Lines_plain.engine_argument l) (Lines_plain.engine_size l) (Lines_plain.engine_range l) (Patterns_plain.engine_says l a) a
  else Plain.alone a 2Z)} = Rule_plain.engine_right_def l a
let (right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (if Rule_plain.is_engine l then Rule_plain.engine_right l a else Plain.alone a 2Z)} = Rule_plain.right_def l a
let (reader_behind_is @ total) (front : ('a : immutable_data) list) (back : ('a : immutable_data) list) : {ok : unit | Figure_plain.behind front back === (match front with [] -> back | x :: more -> x :: Figure_plain.behind more back)} = Figure_plain.behind_def front back
let (reader_many_is @ total) (l : ('a : immutable_data) list) : {ok : unit | Figure_plain.many l === (match l with [] -> 0Z | _ :: more -> 1Z + Figure_plain.many more)} = Figure_plain.many_def l
let (reader_if_so_is @ total) (b : bool) : {ok : unit | Figure_plain.if_so b === (if b then 1Z else 0Z)} = Figure_plain.if_so_def b
let (reader_compared_is @ total) (op : t) (a : t) (b : t) : {ok : unit | Figure_plain.compared op a b === ((op = 1Z && a = b) || (op = 2Z && (a < b || b < a)) || (op = 3Z && b < a) || (op = 4Z && a < b) || (op = 5Z && not (a < b)) || (op = 6Z && not (b < a)))} = Figure_plain.compared_def op a b
let (reader_value_meets_is @ total) (c : Pattern_spec.condition) (x : Pattern_spec.value) : {ok : unit | Figure_plain.value_meets c x === (match x.f with None -> false | Some f -> Figure_plain.compared (Cell_spec.number c.op) (f.up * Cell_spec.number c.down_) (Cell_spec.number c.up_ * f.down))} = Figure_plain.value_meets_def c x
let (reader_one_meets_is @ total) (c : Pattern_spec.condition) (l : Pattern_spec.value list) : {ok : unit | Figure_plain.one_meets c l === (match l with [] -> false | x :: more -> Figure_plain.value_meets c x || Figure_plain.one_meets c more)} = Figure_plain.one_meets_def c l
let (reader_no_value_is @ total) (x : Pattern_spec.value) : {ok : unit | Figure_plain.no_value x === (match x.f with None -> true | Some _ -> false)} = Figure_plain.no_value_def x
let (reader_one_silent_is @ total) (l : Pattern_spec.value list) : {ok : unit | Figure_plain.one_silent l === (match l with [] -> false | x :: more -> Figure_plain.no_value x || Figure_plain.one_silent more)} = Figure_plain.one_silent_def l
let (reader_entry_number_is @ total) (l : Pattern_spec.entry list) (i : t) : {ok : unit | Figure_plain.entry_number l i === (match l with [] -> Pattern_spec.Absent 5Z | x :: more -> if i <= 1Z then x else Figure_plain.entry_number more (i - 1Z))} = Figure_plain.entry_number_def l i
let (reader_meets_is @ total) (x : Pattern_spec.entry list) (c : Pattern_spec.condition) : {ok : unit | Figure_plain.meets x c === (match Figure_plain.entry_number x (Cell_spec.number c.figure_) with Pattern_spec.One v -> Figure_plain.value_meets c v | Pattern_spec.Any l -> Figure_plain.one_meets c l | Pattern_spec.Absent _ -> false)} = Figure_plain.meets_def x c
let (reader_is_open_is @ total) (x : Pattern_spec.entry list) (c : Pattern_spec.condition) : {ok : unit | Figure_plain.is_open x c === (not (Figure_plain.meets x c) && (match Figure_plain.entry_number x (Cell_spec.number c.figure_) with Pattern_spec.One v -> Figure_plain.no_value v | Pattern_spec.Any l -> Figure_plain.one_silent l | Pattern_spec.Absent _ -> true))} = Figure_plain.is_open_def x c
let (reader_reason_among_is @ total) (l : Pattern_spec.value list) : {ok : unit | Figure_plain.reason_among l === (match l with [] -> 0Z | x :: more -> if Figure_plain.no_value x then x.r else Figure_plain.reason_among more)} = Figure_plain.reason_among_def l
let (reader_open_reason_is @ total) (x : Pattern_spec.entry list) (c : Pattern_spec.condition) : {ok : unit | Figure_plain.open_reason x c === (match Figure_plain.entry_number x (Cell_spec.number c.figure_) with Pattern_spec.One v -> v.r | Pattern_spec.Any l -> Figure_plain.reason_among l | Pattern_spec.Absent r -> r)} = Figure_plain.open_reason_def x c
let (reader_is_whole_is @ total) (x : Pattern_spec.value) : {ok : unit | Figure_plain.is_whole x === (if Figure_plain.no_value x then x.r <> 0Z else x.r = 0Z)} = Figure_plain.is_whole_def x
let (reader_are_whole_is @ total) (l : Pattern_spec.value list) : {ok : unit | Figure_plain.are_whole l === (match l with [] -> true | x :: more -> Figure_plain.is_whole x && Figure_plain.are_whole more)} = Figure_plain.are_whole_def l
let (reader_whole_entries_is @ total) (l : Pattern_spec.entry list) : {ok : unit | Figure_plain.whole_entries l === (match l with [] -> true | x :: more -> (match x with Pattern_spec.One v -> Figure_plain.is_whole v | Pattern_spec.Any l -> Figure_plain.are_whole l | Pattern_spec.Absent r -> r <> 0Z) && Figure_plain.whole_entries more)} = Figure_plain.whole_entries_def l
let (reader_met_is @ total) (x : Pattern_spec.entry list) (l : Pattern_spec.condition list) : {ok : unit | Figure_plain.met x l === (match l with [] -> 0Z | c :: more -> Figure_plain.if_so (Figure_plain.meets x c) + Figure_plain.met x more)} = Figure_plain.met_def x l
let (reader_left_open_is @ total) (x : Pattern_spec.entry list) (l : Pattern_spec.condition list) : {ok : unit | Figure_plain.left_open x l === (match l with [] -> 0Z | c :: more -> Figure_plain.if_so (Figure_plain.is_open x c) + Figure_plain.left_open x more)} = Figure_plain.left_open_def x l
let (reader_first_open_is @ total) (x : Pattern_spec.entry list) (l : Pattern_spec.condition list) : {ok : unit | Figure_plain.first_open x l === (match l with [] -> 0Z | c :: more -> if Figure_plain.is_open x c then Figure_plain.open_reason x c else Figure_plain.first_open x more)} = Figure_plain.first_open_def x l
let (reader_it_holds_is @ total) (x : Pattern_spec.entry list) (l : Pattern_spec.condition list) : {ok : unit | Figure_plain.it_holds x l === (Figure_plain.met x l = Figure_plain.many l)} = Figure_plain.it_holds_def x l
let (reader_it_is_open_is @ total) (unknown : t) (x : Pattern_spec.entry list) (l : Pattern_spec.condition list) : {ok : unit | Figure_plain.it_is_open unknown x l === (unknown = 0Z && Figure_plain.met x l < Figure_plain.many l && Figure_plain.met x l + Figure_plain.left_open x l = Figure_plain.many l)} = Figure_plain.it_is_open_def unknown x l
let (reader_counted_that_hold_is @ total) (x : Pattern_spec.entry list) (l : Pattern_spec.pattern list) : {ok : unit | Figure_plain.counted_that_hold x l === (match l with [] -> 0Z | p :: more -> Figure_plain.if_so (Cell_spec.number p.counted = 1Z && Figure_plain.it_holds x p.conditions) + Figure_plain.counted_that_hold x more)} = Figure_plain.counted_that_hold_def x l
let (reader_counted_open_is @ total) (unknown : t) (x : Pattern_spec.entry list) (l : Pattern_spec.pattern list) : {ok : unit | Figure_plain.counted_open unknown x l === (match l with [] -> 0Z | p :: more -> Figure_plain.if_so (Cell_spec.number p.counted = 1Z && Figure_plain.it_is_open unknown x p.conditions) + Figure_plain.counted_open unknown x more)} = Figure_plain.counted_open_def unknown x l
let (reader_counted_that_fail_is @ total) (unknown : t) (x : Pattern_spec.entry list) (l : Pattern_spec.pattern list) : {ok : unit | Figure_plain.counted_that_fail unknown x l === (match l with [] -> 0Z | p :: more -> Figure_plain.if_so (Cell_spec.number p.counted = 1Z && not (Figure_plain.it_holds x p.conditions) && not (Figure_plain.it_is_open unknown x p.conditions)) + Figure_plain.counted_that_fail unknown x more)} = Figure_plain.counted_that_fail_def unknown x l
let (reader_counted__is @ total) (l : Pattern_spec.pattern list) : {ok : unit | Figure_plain.counted_ l === (match l with [] -> 0Z | p :: more -> Figure_plain.if_so (Cell_spec.number p.counted = 1Z) + Figure_plain.counted_ more)} = Figure_plain.counted__def l
let (reader_said_is @ total) (unknown : t) (x : Pattern_spec.entry list) (l : Pattern_spec.pattern list) (rest : t option list) : {ok : unit | Figure_plain.said unknown x l rest === (match l with
  | [] -> rest
  | p :: more ->
    let c = p.conditions in
    (if Figure_plain.it_holds x c then Some 1Z else if Figure_plain.it_is_open unknown x c then None else Some 0Z) :: Some (if Figure_plain.it_is_open unknown x c then Figure_plain.first_open x c else 0Z) :: Some (Figure_plain.met x c) :: Figure_plain.said unknown x more rest)} = Figure_plain.said_def unknown x l rest
let (reader_holding_is @ total) (c : Pattern_spec.condition list) (l : Pattern_spec.entry list list) : {ok : unit | Figure_plain.holding c l === (match l with [] -> 0Z | x :: more -> Figure_plain.if_so (Figure_plain.it_holds x c) + Figure_plain.holding c more)} = Figure_plain.holding_def c l
let (reader_opening_is @ total) (unknown : t) (c : Pattern_spec.condition list) (l : Pattern_spec.entry list list) : {ok : unit | Figure_plain.opening unknown c l === (match l with [] -> 0Z | x :: more -> Figure_plain.if_so (Figure_plain.it_is_open unknown x c) + Figure_plain.opening unknown c more)} = Figure_plain.opening_def unknown c l
let (reader_somewhere_is @ total) (c : Pattern_spec.condition list) (l : Pattern_spec.entry list list) : {ok : unit | Figure_plain.somewhere c l === (match l with [] -> false | x :: more -> Figure_plain.it_holds x c || Figure_plain.somewhere c more)} = Figure_plain.somewhere_def c l
let (reader_said_of_all_is @ total) (unknown : t) (table : Pattern_spec.pattern list) (l : Pattern_spec.entry list list) : {ok : unit | Figure_plain.said_of_all unknown table l === (match table with [] -> [] | p :: more -> let c = p.conditions in Some (Figure_plain.holding c l) :: Some (Figure_plain.opening unknown c l) :: Some (Figure_plain.if_so (Figure_plain.somewhere c l)) :: Figure_plain.said_of_all unknown more l)} = Figure_plain.said_of_all_def unknown table l
let (reader_all_whole_is @ total) (l : Pattern_spec.entry list list) : {ok : unit | Figure_plain.all_whole l === (match l with [] -> true | x :: more -> Figure_plain.whole_entries x && Figure_plain.all_whole more)} = Figure_plain.all_whole_def l
let (reader_row_number_is @ total) (i : t) (l : Cell_spec.cell list list) : {ok : unit | Figure_plain.row_number i l === (match l with [] -> [] | r :: more -> if i <= 0Z then r else Figure_plain.row_number (i - 1Z) more)} = Figure_plain.row_number_def i l
let (reader_name_number_is @ total) (i : t) (l : Names_spec.name list) : {ok : unit | Figure_plain.name_number i l === (match l with [] -> Names_spec.Unnamed (Word_spec.Word (Some 5Z)) | n :: more -> if i <= 0Z then n else Figure_plain.name_number (i - 1Z) more)} = Figure_plain.name_number_def i l
let (reader_rows_of_it_is @ total) (i : t) (l : Engine_spec.column list) : {ok : unit | Figure_plain.rows_of_it i l === (match l with [] -> [] | c :: more -> Figure_plain.row_number i c.rows_ :: Figure_plain.rows_of_it i more)} = Figure_plain.rows_of_it_def i l
let (reader_names_of_it_is @ total) (i : t) (l : Names_spec.name list list) : {ok : unit | Figure_plain.names_of_it i l === (match l with [] -> [] | c :: more -> Figure_plain.name_number i c :: Figure_plain.names_of_it i more)} = Figure_plain.names_of_it_def i l
let (reader_watershed_number_is @ total) (i : t) (l : Pattern_spec.entry list list) : {ok : unit | Figure_plain.watershed_number i l === (match l with [] -> [] | x :: more -> if i <= 0Z then x else Figure_plain.watershed_number (i - 1Z) more)} = Figure_plain.watershed_number_def i l
let (reader_is_for_is @ total) (k : t) (w : Word_spec.word) : {ok : unit | Figure_plain.is_for k w === (match w with Word_spec.Word (Some v) -> v = k | _ -> false)} = Figure_plain.is_for_def k w
let (reader_is_the_number_is @ total) (v : t) (w : Word_spec.word) : {ok : unit | Figure_plain.is_the_number v w === (match w with Word_spec.Word (Some u) -> u = v | _ -> false)} = Figure_plain.is_the_number_def v w
let (reader_has_line_is @ total) (k : t) (l : Layers_spec.value_line list) : {ok : unit | Figure_plain.has_line k l === (match l with [] -> false | x :: more -> Figure_plain.is_for k x.village || Figure_plain.has_line k more)} = Figure_plain.has_line_def k l
let (reader_each_line_is @ total) (k : t) (v : t) (l : Layers_spec.value_line list) : {ok : unit | Figure_plain.each_line k v l === (match l with [] -> true | x :: more -> (not (Figure_plain.is_for k x.village) || Figure_plain.is_the_number v x.amount) && Figure_plain.each_line k v more)} = Figure_plain.each_line_def k v l
let (reader_no_odd_is @ total) (l : Layers_spec.value_line list) : {ok : unit | Figure_plain.no_odd l === (match l with [] -> true | x :: more -> (match x.amount with Word_spec.Odd -> false | Word_spec.Word _ -> true) && Figure_plain.no_odd more)} = Figure_plain.no_odd_def l
let (reader_amount_meets_is @ total) (values : Layers_spec.values) (c : Pattern_spec.condition) (v : t) : {ok : unit | Figure_plain.amount_meets values c v === (let a = Layers_spec.amount_of values v in a.why = 0Z && Figure_plain.compared (Cell_spec.number c.op) (Cell_spec.num a * Cell_spec.number c.down_) (Cell_spec.number c.up_))} = Figure_plain.amount_meets_def values c v
let (reader_village_meets_is @ total) (values : Layers_spec.values) (c : Pattern_spec.condition) (w : Word_spec.word) : {ok : unit | Figure_plain.village_meets values c w === (match w with Word_spec.Word (Some v) -> 1Z <= v && Figure_plain.amount_meets values c v | _ -> false)} = Figure_plain.village_meets_def values c w
let (reader_village_silent_is @ total) (values : Layers_spec.values) (w : Word_spec.word) : {ok : unit | Figure_plain.village_silent values w === (match w with Word_spec.Word (Some v) -> 1Z <= v && (Layers_spec.amount_of values v).why <> 0Z | _ -> false)} = Figure_plain.village_silent_def values w
let (reader_one_village_meets_is @ total) (values : Layers_spec.values) (c : Pattern_spec.condition) (l : Word_spec.word list) : {ok : unit | Figure_plain.one_village_meets values c l === (match l with [] -> false | w :: more -> Figure_plain.village_meets values c w || Figure_plain.one_village_meets values c more)} = Figure_plain.one_village_meets_def values c l
let (reader_one_village_silent_is @ total) (values : Layers_spec.values) (l : Word_spec.word list) : {ok : unit | Figure_plain.one_village_silent values l === (match l with [] -> false | w :: more -> Figure_plain.village_silent values w || Figure_plain.one_village_silent values more)} = Figure_plain.one_village_silent_def values l
let (reader_is_among_is @ total) (v : t) (l : Word_spec.word list) : {ok : unit | Figure_plain.is_among v l === (match l with [] -> false | w :: more -> Figure_plain.is_for v w || Figure_plain.is_among v more)} = Figure_plain.is_among_def v l
let (reader_is_known_is @ total) (c : Cell_spec.cell) : {ok : unit | Figure_plain.is_known c === (c.why = 0Z)} = Figure_plain.is_known_def c
let (reader_known_cells_is @ total) (l : Cell_spec.cell list) : {ok : unit | Figure_plain.known_cells l === (match l with [] -> 0Z | c :: more -> Figure_plain.if_so (Figure_plain.is_known c) + Figure_plain.known_cells more)} = Figure_plain.known_cells_def l
let (reader_known_sum_is @ total) (l : Cell_spec.cell list) : {ok : unit | Figure_plain.known_sum l === (match l with [] -> 0Z | c :: more -> (if Figure_plain.is_known c then Cell_spec.num c else 0Z) + Figure_plain.known_sum more)} = Figure_plain.known_sum_def l
let (reader_is_given_is @ total) (gaps : t) (known : t) (all : t) : {ok : unit | Figure_plain.is_given gaps known all === (1Z <= known && (gaps = 1Z || known = all))} = Figure_plain.is_given_def gaps known all
let (reader_all_known_cells_is @ total) (l : Cell_spec.cell list list) : {ok : unit | Figure_plain.all_known_cells l === (match l with [] -> 0Z | r :: more -> Figure_plain.known_cells r + Figure_plain.all_known_cells more)} = Figure_plain.all_known_cells_def l
let (reader_all_known_sum_is @ total) (l : Cell_spec.cell list list) : {ok : unit | Figure_plain.all_known_sum l === (match l with [] -> 0Z | r :: more -> Figure_plain.known_sum r + Figure_plain.all_known_sum more)} = Figure_plain.all_known_sum_def l
let (reader_all_cells_is @ total) (l : Cell_spec.cell list list) : {ok : unit | Figure_plain.all_cells l === (match l with [] -> 0Z | r :: more -> Figure_plain.many r + Figure_plain.all_cells more)} = Figure_plain.all_cells_def l
let (reader_cell_number_is @ total) (j : t) (l : Cell_spec.cell list) : {ok : unit | Figure_plain.cell_number j l === (match l with [] -> { v = None; why = 5Z } | c :: more -> if j <= 1Z then c else Figure_plain.cell_number (j - 1Z) more)} = Figure_plain.cell_number_def j l
let (reader_year_known_is @ total) (j : t) (l : Cell_spec.cell list list) : {ok : unit | Figure_plain.year_known j l === (match l with [] -> true | r :: more -> Figure_plain.is_known (Figure_plain.cell_number j r) && Figure_plain.year_known j more)} = Figure_plain.year_known_def j l
let (reader_year_amount_is @ total) (j : t) (l : Cell_spec.cell list list) : {ok : unit | Figure_plain.year_amount j l === (match l with [] -> 0Z | r :: more -> Cell_spec.num (Figure_plain.cell_number j r) + Figure_plain.year_amount j more)} = Figure_plain.year_amount_def j l
let (reader_known_years_is @ total) (l : Cell_spec.cell list list) (n : t) : {ok : unit | Figure_plain.known_years l n === (if n <= 0Z then 0Z else Figure_plain.known_years l (n - 1Z) + Figure_plain.if_so (Figure_plain.year_known n l))} = Figure_plain.known_years_def l n
let (reader_years_at_least_is @ total) (limit : t) (l : Cell_spec.cell list list) (n : t) : {ok : unit | Figure_plain.years_at_least limit l n === (if n <= 0Z then 0Z else Figure_plain.years_at_least limit l (n - 1Z) + Figure_plain.if_so (Figure_plain.year_known n l && limit <= Figure_plain.year_amount n l))} = Figure_plain.years_at_least_def limit l n
let (reader_each_has_is @ total) (n : t) (l : Cell_spec.cell list list) : {ok : unit | Figure_plain.each_has n l === (match l with [] -> true | r :: more -> Figure_plain.many r = n && Figure_plain.each_has n more)} = Figure_plain.each_has_def n l
let (reader_one_year_more_is @ total) (l : Cell_spec.cell list list) (c : Cell_spec.cell list) : {ok : unit | Figure_plain.one_year_more l c === (match l, c with r :: more, x :: later -> Figure_plain.behind r [ x ] :: Figure_plain.one_year_more more later | _ -> l)} = Figure_plain.one_year_more_def l c
let (reader_all_are_known_is @ total) (l : Cell_spec.cell list) : {ok : unit | Figure_plain.all_are_known l === (match l with [] -> true | c :: more -> Figure_plain.is_known c && Figure_plain.all_are_known more)} = Figure_plain.all_are_known_def l
let (reader_amount_together_is @ total) (l : Cell_spec.cell list) : {ok : unit | Figure_plain.amount_together l === (match l with [] -> 0Z | c :: more -> Cell_spec.num c + Figure_plain.amount_together more)} = Figure_plain.amount_together_def l
let (reader_said_of_each_is @ total) (unknown : t) (table : Pattern_spec.pattern list) (l : Pattern_spec.entry list list) (rest : t option list) : {ok : unit | Figure_plain.said_of_each unknown table l rest === (match l with [] -> rest | x :: more -> Figure_plain.said unknown x table (Some (Figure_plain.counted_that_hold x table) :: Some (Figure_plain.counted_open unknown x table) :: Figure_plain.said_of_each unknown table more rest))} = Figure_plain.said_of_each_def unknown table l rest
let (reader_said_in_all_is @ total) (unknown : t) (table : Pattern_spec.pattern list) (l : Pattern_spec.entry list list) : {ok : unit | Figure_plain.said_in_all unknown table l === (Figure_plain.said_of_each unknown table l (Figure_plain.said_of_all unknown table l))} = Figure_plain.said_in_all_def unknown table l
let (reader_gives_number_is @ total) (x : Pattern_spec.entry) (there : bool) (up : t) (down : t) : {ok : unit | Figure_plain.gives_number x there up down === (match x with Pattern_spec.One v -> (match v.f with None -> not there && v.r <> 0Z | Some f -> there && v.r = 0Z && f.up = up && f.down = down) | Pattern_spec.Any _ | Pattern_spec.Absent _ -> false)} = Figure_plain.gives_number_def x there up down
let (reader_row_in_is @ total) (l : Cell_spec.cell list list) (i : t) : {ok : unit | Figure_plain.row_in l i === (match l with [] -> [] | r :: more -> if i <= 1Z then r else Figure_plain.row_in more (i - 1Z))} = Figure_plain.row_in_def l i
let (reader_name_in_is @ total) (l : Names_spec.name list) (i : t) : {ok : unit | Figure_plain.name_in l i === (match l with [] -> Names_spec.Unnamed (Word_spec.Word (Some 5Z)) | n :: more -> if i <= 1Z then n else Figure_plain.name_in more (i - 1Z))} = Figure_plain.name_in_def l i
let (reader_rows_in_is @ total) (l : Cell_spec.cell list list) (columns : Word_spec.word list) : {ok : unit | Figure_plain.rows_in l columns === (match columns with [] -> [] | c :: more -> Figure_plain.row_in l (Cell_spec.number c) :: Figure_plain.rows_in l more)} = Figure_plain.rows_in_def l columns
let (reader_column_number_is @ total) (i : t) (l : Word_spec.word list) : {ok : unit | Figure_plain.column_number i l === (match l with [] -> 0Z | a :: more -> if i = 1Z then Cell_spec.number a else (match more with [] -> 0Z | b :: _ -> Cell_spec.number b))} = Figure_plain.column_number_def i l
let (reader_known_beside_is @ total) (a : Cell_spec.cell list) (b : Cell_spec.cell list) : {ok : unit | Figure_plain.known_beside a b === (match a, b with x :: a, y :: b -> Figure_plain.if_so (Figure_plain.is_known x && Figure_plain.is_known y) + Figure_plain.known_beside a b | _ -> 0Z)} = Figure_plain.known_beside_def a b
let (reader_many_beside_is @ total) (a : Cell_spec.cell list) (b : Cell_spec.cell list) : {ok : unit | Figure_plain.many_beside a b === (match a, b with _ :: a, _ :: b -> 1Z + Figure_plain.many_beside a b | _ -> 0Z)} = Figure_plain.many_beside_def a b
let (reader_is_divided_is @ total) (x : Cell_spec.cell) (y : Cell_spec.cell) : {ok : unit | Figure_plain.is_divided x y === (Figure_plain.is_known x && Figure_plain.is_known y && 0Z < Cell_spec.num y)} = Figure_plain.is_divided_def x y
let (reader_quotients_many_is @ total) (a : Cell_spec.cell list) (b : Cell_spec.cell list) : {ok : unit | Figure_plain.quotients_many a b === (match a, b with x :: a, y :: b -> Figure_plain.if_so (Figure_plain.is_divided x y) + Figure_plain.quotients_many a b | _ -> 0Z)} = Figure_plain.quotients_many_def a b
let (reader_quotients_down_is @ total) (a : Cell_spec.cell list) (b : Cell_spec.cell list) : {ok : unit | Figure_plain.quotients_down a b === (match a, b with x :: a, y :: b -> (if Figure_plain.is_divided x y then Cell_spec.num y else 1Z) * Figure_plain.quotients_down a b | _ -> 1Z)} = Figure_plain.quotients_down_def a b
let (reader_quotients_up_is @ total) (a : Cell_spec.cell list) (b : Cell_spec.cell list) : {ok : unit | Figure_plain.quotients_up a b === (match a, b with x :: a, y :: b -> if Figure_plain.is_divided x y then Cell_spec.num x * Figure_plain.quotients_down a b + Cell_spec.num y * Figure_plain.quotients_up a b else Figure_plain.quotients_up a b | _ -> 0Z)} = Figure_plain.quotients_up_def a b
let (reader_is_turn_is @ total) (x : Pattern_spec.entry) (there : bool) : {ok : unit | Figure_plain.is_turn x there === (match x with Pattern_spec.One v -> (match v.f with None -> not there && v.r <> 0Z | Some f -> there && v.r = 0Z && f.down = 1Z && -1Z <= f.up && f.up <= 1Z) | Pattern_spec.Any _ | Pattern_spec.Absent _ -> false)} = Figure_plain.is_turn_def x there
let (reader_fits_is @ total) (q : Reduce_spec.given) (own : Reduce_spec.own) (f : Reduce_spec.wanted) (x : Pattern_spec.entry) : {ok : unit | Figure_plain.fits q own f x === (let kind = Cell_spec.number f.kind in let gaps = Cell_spec.number f.gaps in let row = Figure_plain.row_in own.rows (Figure_plain.column_number 1Z f.columns) in let rows = Figure_plain.rows_in own.rows f.columns in
  if kind = 1Z then Figure_plain.gives_number x (Figure_plain.is_given gaps (Figure_plain.known_cells row) (Figure_plain.many row)) (Figure_plain.known_sum row) (Figure_plain.known_cells row)
  else if kind = 2Z then Figure_plain.is_turn x (Figure_plain.is_given gaps (Figure_plain.known_cells row) (Figure_plain.many row) && 5Z <= Figure_plain.known_cells row)
  else if kind = 3Z then
    (let b = Figure_plain.row_in own.rows (Figure_plain.column_number 2Z f.columns) in
     Figure_plain.gives_number x (Figure_plain.is_given gaps (Figure_plain.known_beside row b) (Figure_plain.many_beside row b) && 1Z <= Figure_plain.quotients_many row b) (Figure_plain.quotients_up row b) (Figure_plain.quotients_many row b * Figure_plain.quotients_down row b))
  else if kind = 4Z then Figure_plain.gives_number x (Figure_plain.is_given gaps (Figure_plain.all_known_cells rows) (Figure_plain.all_cells rows)) (Figure_plain.all_known_sum rows) 1Z
  else if kind = 5Z then Figure_plain.gives_number x (Figure_plain.is_given gaps (Figure_plain.known_years rows (Figure_plain.many row)) (Figure_plain.many row)) (Figure_plain.years_at_least (Cell_spec.number f.extra) rows (Figure_plain.many row)) 1Z
  else if kind = 6Z then (match row with [] -> false | c :: _ -> Figure_plain.gives_number x (c.why = 0Z || c.why = 2Z || c.why = 3Z || c.why = 4Z) (if c.why = 2Z then 0Z else 1Z) 1Z)
  else
    let table = Cell_spec.number f.extra in let c = Names_spec.code_of table (Figure_plain.name_in own.names (Figure_plain.column_number 1Z f.columns)) in
    Figure_plain.gives_number x (Figure_plain.is_known c && not (q.unrated = 1Z && table = 1Z && Cell_spec.num c = 4Z)) (Cell_spec.num c) 1Z)} = Figure_plain.fits_def q own f x
let (reader_is_even_is @ total) (own : Reduce_spec.own) (f : Reduce_spec.wanted) : {ok : unit | Figure_plain.is_even own f === (let row = Figure_plain.row_in own.rows (Figure_plain.column_number 1Z f.columns) in
  (Cell_spec.number f.kind <> 5Z || ((match f.columns with [] -> false | _ :: _ -> true) && Figure_plain.each_has (Figure_plain.many row) (Figure_plain.rows_in own.rows f.columns))) && (Cell_spec.number f.kind <> 6Z || (match row with [] -> false | _ :: _ -> true)))} = Figure_plain.is_even_def own f
let (reader_same_as_they_stand_is @ total) (a : Word_spec.word list) (b : Word_spec.word list) : {ok : unit | Figure_plain.same_as_they_stand a b === (match a, b with [], [] -> true | x :: a, y :: b -> (match x, y with Word_spec.Word None, Word_spec.Word None -> true | Word_spec.Word (Some u), Word_spec.Word (Some v) -> u = v | Word_spec.Odd, Word_spec.Odd -> true | _ -> false) && Figure_plain.same_as_they_stand a b | _ -> false)} = Figure_plain.same_as_they_stand_def a b
let (reader_is_list_is @ total) (e : Word_spec.word list) (b : Layers_spec.bag) : {ok : unit | Figure_plain.is_list e b === (match b with Layers_spec.Blank -> false | Layers_spec.Full l -> Figure_plain.same_as_they_stand e l)} = Figure_plain.is_list_def e b
let (reader_has_list_is @ total) (k : t) (l : Layers_spec.list_line list) : {ok : unit | Figure_plain.has_list k l === (match l with [] -> false | x :: more -> Figure_plain.is_for k x.watershed || Figure_plain.has_list k more)} = Figure_plain.has_list_def k l
let (reader_each_list_is @ total) (k : t) (e : Word_spec.word list) (l : Layers_spec.list_line list) : {ok : unit | Figure_plain.each_list k e l === (match l with [] -> true | x :: more -> (not (Figure_plain.is_for k x.watershed) || Figure_plain.is_list e x.bag) && Figure_plain.each_list k e more)} = Figure_plain.each_list_def k e l
let (reader_wanted_number_is @ total) (i : t) (l : Reduce_spec.wanted list) : {ok : unit | Figure_plain.wanted_number i l === (match l with [] -> { kind = Word_spec.Odd; gaps = Word_spec.Odd; extra = Word_spec.Odd; columns = [] } | f :: more -> if i <= 1Z then f else Figure_plain.wanted_number (i - 1Z) more)} = Figure_plain.wanted_number_def i l
let (reader_is_asked_is @ total) (l : Word_spec.word list) (x : Figure_plain.asked) : {ok : unit | Figure_plain.is_asked l x === ((
  match l with
  | _ :: _ :: Word_spec.Word (Some w) :: Word_spec.Word (Some unknown) :: Word_spec.Word (Some unrated) :: Word_spec.Word (Some crit) :: Word_spec.Word (Some some_c) :: Word_spec.Word (Some some_n) :: Word_spec.Word (Some some_v) :: Word_spec.Word (Some some_f) :: Word_spec.Word (Some some_p) :: rest ->
    w = x.w && unknown = x.unknown && unrated = x.unrated_ && crit = x.crit_ && Engine_spec.engine_of w { some_c; some_n; some_v; some_f; some_p } rest === Some x.q
  | _ -> false))} = Figure_plain.is_asked_def l x
let (reader_own_of_it_is @ total) (x : Figure_plain.asked) (i : t) : {ok : unit | Figure_plain.own_of_it x i === ({ rows = Figure_plain.rows_of_it i x.q.columns_; names = Figure_plain.names_of_it i x.q.names_; villages = Layers_spec.list_at x.q.lists_ (1Z + i) })} = Figure_plain.own_of_it_def x i
let (reader_given_of_is @ total) (x : Figure_plain.asked) : {ok : unit | Figure_plain.given_of x === ({ unrated = x.unrated_; crit = x.crit_; values = x.q.values_ })} = Figure_plain.given_of_def x
let (reader_figure_asked_is @ total) (x : Figure_plain.asked) (i : t) (f : t) : {ok : unit | Figure_plain.figure_asked x i f === (Figure_plain.entry_number (Figure_plain.watershed_number i (Engine_spec.engine_figures x.w x.unrated_ x.crit_ x.q)) f)} = Figure_plain.figure_asked_def x i f
let (asked_long_is @ total) (l : ('a : immutable_data) list) : {ok : unit | Asked_plain.long l === (match l with [] -> 0Z | _ :: more -> 1Z + Asked_plain.long more)} = Asked_plain.long_def l
let (asked_laid_before_is @ total) (a : Word_spec.word list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.laid_before a rest === (match a with [] -> rest | w :: more -> w :: Asked_plain.laid_before more rest)} = Asked_plain.laid_before_def a rest
let (asked_write_cells_is @ total) (l : Cell_spec.cell list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_cells l rest === (match l with [] -> rest | c :: more -> Word_spec.Word c.v :: Word_spec.Word (Some c.why) :: Asked_plain.write_cells more rest)} = Asked_plain.write_cells_def l rest
let (asked_write_rows_is @ total) (l : Cell_spec.cell list list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_rows l rest === (match l with [] -> rest | r :: more -> Asked_plain.write_cells r (Asked_plain.write_rows more rest))} = Asked_plain.write_rows_def l rest
let (asked_write_columns_is @ total) (l : Engine_spec.column list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_columns l rest === (match l with [] -> rest | c :: more -> Word_spec.Word (Some c.years) :: Asked_plain.write_rows c.rows_ (Asked_plain.write_columns more rest))} = Asked_plain.write_columns_def l rest
let (asked_write_names_is @ total) (l : Names_spec.name list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_names l rest === (match l with
  | [] -> rest
  | n :: more -> (match n with Names_spec.Unnamed w -> Word_spec.Word (Some 0Z) :: w :: Asked_plain.write_names more rest | Names_spec.Text a -> Word_spec.Word (Some 1Z) :: Word_spec.Word (Some (Asked_plain.long a)) :: Asked_plain.laid_before a (Asked_plain.write_names more rest)))} = Asked_plain.write_names_def l rest
let (asked_write_named_is @ total) (l : Names_spec.name list list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_named l rest === (match l with [] -> rest | n :: more -> Asked_plain.write_names n (Asked_plain.write_named more rest))} = Asked_plain.write_named_def l rest
let (asked_write_list_lines_is @ total) (l : Layers_spec.list_line list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_list_lines l rest === (match l with [] -> rest | x :: more -> x.watershed :: (match x.bag with Layers_spec.Blank -> Word_spec.Word None :: Asked_plain.write_list_lines more rest | Layers_spec.Full a -> Word_spec.Word (Some (Asked_plain.long a)) :: Asked_plain.laid_before a (Asked_plain.write_list_lines more rest)))} = Asked_plain.write_list_lines_def l rest
let (asked_write_lists_is @ total) (l : Layers_spec.lists) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_lists l rest === (match l with Layers_spec.No_lists -> Word_spec.Word (Some 0Z) :: rest | Layers_spec.Lists l -> Word_spec.Word (Some 1Z) :: Word_spec.Word (Some (Asked_plain.long l)) :: Asked_plain.write_list_lines l rest)} = Asked_plain.write_lists_def l rest
let (asked_write_amounts_is @ total) (l : Layers_spec.value_line list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_amounts l rest === (match l with [] -> rest | x :: more -> x.village :: x.amount :: Asked_plain.write_amounts more rest)} = Asked_plain.write_amounts_def l rest
let (asked_write_layers_is @ total) (l : Layers_spec.values list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_layers l rest === (match l with [] -> rest | x :: more -> (match x with Layers_spec.No_layer -> Word_spec.Word (Some 0Z) :: Asked_plain.write_layers more rest | Layers_spec.Layer l -> Word_spec.Word (Some 1Z) :: Word_spec.Word (Some (Asked_plain.long l)) :: Asked_plain.write_amounts l (Asked_plain.write_layers more rest)))} = Asked_plain.write_layers_def l rest
let (asked_write_wanted_is @ total) (l : Reduce_spec.wanted list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_wanted l rest === (match l with [] -> rest | f :: more -> f.kind :: f.gaps :: f.extra :: Word_spec.Word (Some (Asked_plain.long f.columns)) :: Asked_plain.laid_before f.columns (Asked_plain.write_wanted more rest))} = Asked_plain.write_wanted_def l rest
let (asked_write_conditions_is @ total) (l : Pattern_spec.condition list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_conditions l rest === (match l with [] -> rest | c :: more -> c.figure_ :: c.op :: c.up_ :: c.down_ :: Asked_plain.write_conditions more rest)} = Asked_plain.write_conditions_def l rest
let (asked_write_table_is @ total) (l : Pattern_spec.pattern list) (rest : Word_spec.word list) : {ok : unit | Asked_plain.write_table l rest === (match l with [] -> rest | p :: more -> p.counted :: Word_spec.Word (Some (Asked_plain.long p.conditions)) :: Asked_plain.write_conditions p.conditions (Asked_plain.write_table more rest))} = Asked_plain.write_table_def l rest
let (asked_write_question_is @ total) (q : Engine_spec.engine) : {ok : unit | Asked_plain.write_question q === (Asked_plain.write_columns q.columns_ (Asked_plain.write_named q.names_ (Asked_plain.write_lists q.lists_ (Asked_plain.write_layers q.values_ (Asked_plain.write_wanted q.wanted_ (Asked_plain.write_table q.table []))))))} = Asked_plain.write_question_def q
let (asked_known_numbers_is @ total) (l : Cell_spec.cell list) : {ok : unit | Asked_plain.known_numbers l === (match l with [] -> [] | c :: more -> if c.why = 0Z then Cell_spec.num c :: Asked_plain.known_numbers more else Asked_plain.known_numbers more)} = Asked_plain.known_numbers_def l
let (asked_above_it_is @ total) (v : t) (l : t list) : {ok : unit | Asked_plain.above_it v l === (match l with [] -> 0Z | w :: more -> (if v < w then 1Z else 0Z) + Asked_plain.above_it v more)} = Asked_plain.above_it_def v l
let (asked_below_it_is @ total) (v : t) (l : t list) : {ok : unit | Asked_plain.below_it v l === (match l with [] -> 0Z | w :: more -> (if w < v then 1Z else 0Z) + Asked_plain.below_it v more)} = Asked_plain.below_it_def v l
let (asked_equal_to_is @ total) (v : t) (l : t list) : {ok : unit | Asked_plain.equal_to v l === (match l with [] -> 0Z | w :: more -> (if w = v then 1Z else 0Z) + Asked_plain.equal_to v more)} = Asked_plain.equal_to_def v l
let (asked_going_up_is @ total) (l : t list) : {ok : unit | Asked_plain.going_up l === (match l with [] -> 0Z | v :: more -> Asked_plain.above_it v more + Asked_plain.going_up more)} = Asked_plain.going_up_def l
let (asked_going_down_is @ total) (l : t list) : {ok : unit | Asked_plain.going_down l === (match l with [] -> 0Z | v :: more -> Asked_plain.below_it v more + Asked_plain.going_down more)} = Asked_plain.going_down_def l
let (asked_same_values_is @ total) (all : t list) (l : t list) : {ok : unit | Asked_plain.same_values all l === (match l with [] -> 0Z | v :: more -> (Asked_plain.equal_to v all - 1Z) * (2Z * Asked_plain.equal_to v all + 5Z) + Asked_plain.same_values all more)} = Asked_plain.same_values_def all l
let (asked_spread_of_is @ total) (l : t list) : {ok : unit | Asked_plain.spread_of l === (let k = Asked_plain.long l in k * (k - 1Z) * (2Z * k + 5Z) - Asked_plain.same_values l l)} = Asked_plain.spread_of_def l
let (asked_stands_out_is @ total) (crit : t) (more : t) (l : t list) : {ok : unit | Asked_plain.stands_out crit more l === (1Z <= more && crit * Asked_plain.spread_of l < 18Z * (more - 1Z) * (more - 1Z) * 100_000_000Z)} = Asked_plain.stands_out_def crit more l
let (asked_is_direction_is @ total) (crit : t) (l : t list) (v : t) : {ok : unit | Asked_plain.is_direction crit l v === (let up = Asked_plain.stands_out crit (Asked_plain.going_up l - Asked_plain.going_down l) l in let down = Asked_plain.stands_out crit (Asked_plain.going_down l - Asked_plain.going_up l) l in (v = 1Z && up) || (v = -1Z && down) || (v = 0Z && not up && not down))} = Asked_plain.is_direction_def crit l v
let (asked_between_is @ total) (low : t) (w : Word_spec.word) (high : t) : {ok : unit | Asked_plain.between low w high === (match w with Word_spec.Word (Some v) -> not (v < low) && not (high < v) | _ -> false)} = Asked_plain.between_def low w high
let (asked_the_number_is @ total) (w : Word_spec.word) : {ok : unit | Asked_plain.the_number w === (match w with Word_spec.Word (Some v) -> v | _ -> 0Z)} = Asked_plain.the_number_def w
let (asked_each_between_is @ total) (low : t) (l : Word_spec.word list) (high : t) : {ok : unit | Asked_plain.each_between low l high === (match l with [] -> true | w :: more -> Asked_plain.between low w high && Asked_plain.each_between low more high)} = Asked_plain.each_between_def low l high
let (asked_has_number_is @ total) (v : t) (l : Word_spec.word list) : {ok : unit | Asked_plain.has_number v l === (match l with [] -> false | w :: more -> Asked_plain.the_number w = v || Asked_plain.has_number v more)} = Asked_plain.has_number_def v l
let (asked_all_different_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_plain.all_different l === (match l with [] -> true | w :: more -> not (Asked_plain.has_number (Asked_plain.the_number w) more) && Asked_plain.all_different more)} = Asked_plain.all_different_def l
let (asked_years_of_column_is @ total) (l : Engine_spec.column list) (i : t) : {ok : unit | Asked_plain.years_of_column l i === (match l with [] -> 0Z | c :: more -> if i <= 1Z then c.years else Asked_plain.years_of_column more (i - 1Z))} = Asked_plain.years_of_column_def l i
let (asked_each_of_years_is @ total) (columns : Engine_spec.column list) (years : t) (l : Word_spec.word list) : {ok : unit | Asked_plain.each_of_years columns years l === (match l with [] -> true | w :: more -> Asked_plain.years_of_column columns (Asked_plain.the_number w) = years && Asked_plain.each_of_years columns years more)} = Asked_plain.each_of_years_def columns years l
let (asked_figure_is_right_is @ total) (columns : Engine_spec.column list) (n : Asked_plain.stock) (f : Reduce_spec.wanted) : {ok : unit | Asked_plain.figure_is_right columns n f === (let kind = Asked_plain.the_number f.kind in let many = Asked_plain.long f.columns in let years = (match f.columns with [] -> 0Z | w :: _ -> Asked_plain.years_of_column columns (Asked_plain.the_number w)) in
  Asked_plain.between 1Z f.kind 8Z && Asked_plain.between 0Z f.gaps 1Z
  && (if kind = 5Z then Asked_plain.between (-10_000_000_000_000_000Z) f.extra 10_000_000_000_000_000Z else if kind = 7Z then Asked_plain.between 0Z f.extra 1Z else Asked_plain.between 0Z f.extra 0Z)
  && (if kind = 3Z then many = 2Z else if kind = 4Z || kind = 5Z then 1Z <= many && many <= 20Z else many = 1Z)
  && Asked_plain.each_between 1Z f.columns (if kind = 7Z then n.of_names else if kind = 8Z then n.of_layers else n.of_columns)
  && (kind = 3Z || Asked_plain.all_different f.columns) && ((kind <> 3Z && kind <> 5Z) || Asked_plain.each_of_years columns years f.columns) && (kind <> 6Z || years <= 1Z))} = Asked_plain.figure_is_right_def columns n f
let (asked_figures_are_right_is @ total) (columns : Engine_spec.column list) (n : Asked_plain.stock) (l : Reduce_spec.wanted list) : {ok : unit | Asked_plain.figures_are_right columns n l === (match l with [] -> true | f :: more -> Asked_plain.figure_is_right columns n f && Asked_plain.figures_are_right columns n more)} = Asked_plain.figures_are_right_def columns n l
let (asked_with_zeros_is @ total) (n : t) : {ok : unit | Asked_plain.with_zeros n === (if n <= 0Z then 1Z else 10Z * Asked_plain.with_zeros (n - 1Z))} = Asked_plain.with_zeros_def n
let (asked_conditions_are_right_is @ total) (top : t) (figures : t) (l : Pattern_spec.condition list) : {ok : unit | Asked_plain.conditions_are_right top figures l === (match l with [] -> true | c :: more -> Asked_plain.between 1Z c.figure_ figures && Asked_plain.between 1Z c.op 6Z && Asked_plain.between (0Z - top) c.up_ top && Asked_plain.between 1Z c.down_ top && Asked_plain.conditions_are_right top figures more)} = Asked_plain.conditions_are_right_def top figures l
let (asked_table_is_right_is @ total) (top : t) (figures : t) (l : Pattern_spec.pattern list) : {ok : unit | Asked_plain.table_is_right top figures l === (match l with [] -> true | p :: more -> Asked_plain.between 0Z p.counted 1Z && Asked_plain.conditions_are_right top figures p.conditions && Asked_plain.table_is_right top figures more)} = Asked_plain.table_is_right_def top figures l
let (asked_table_has_size_is @ total) (l : Pattern_spec.pattern list) : {ok : unit | Asked_plain.table_has_size l === (match l with [] -> true | p :: more -> 1Z <= Asked_plain.long p.conditions && Asked_plain.long p.conditions <= 20Z && Asked_plain.table_has_size more)} = Asked_plain.table_has_size_def l
let (asked_years_have_size_is @ total) (l : Engine_spec.column list) : {ok : unit | Asked_plain.years_have_size l === (match l with [] -> true | c :: more -> 1Z <= c.years && c.years <= 1_000Z && Asked_plain.years_have_size more)} = Asked_plain.years_have_size_def l
let (asked_lists_have_size_is @ total) (l : Layers_spec.list_line list) : {ok : unit | Asked_plain.lists_have_size l === (match l with [] -> true | x :: more -> (match x.bag with Layers_spec.Blank -> true | Layers_spec.Full a -> Asked_plain.long a <= 10_000Z) && Asked_plain.lists_have_size more)} = Asked_plain.lists_have_size_def l
let (asked_names_are_right_is @ total) (l : Names_spec.name list) : {ok : unit | Asked_plain.names_are_right l === (match l with [] -> true | n :: more -> (match n with Names_spec.Unnamed w -> Asked_plain.between 1Z w 5Z | Names_spec.Text a -> Asked_plain.each_between 0Z a 1_114_111Z) && Asked_plain.names_are_right more)} = Asked_plain.names_are_right_def l
let (asked_all_names_right_is @ total) (l : Names_spec.name list list) : {ok : unit | Asked_plain.all_names_right l === (match l with [] -> true | n :: more -> Asked_plain.names_are_right n && Asked_plain.all_names_right more)} = Asked_plain.all_names_right_def l
let (asked_names_have_size_is @ total) (l : Names_spec.name list) : {ok : unit | Asked_plain.names_have_size l === (match l with [] -> true | n :: more -> (match n with Names_spec.Unnamed _ -> true | Names_spec.Text a -> Asked_plain.long a <= 1_000Z) && Asked_plain.names_have_size more)} = Asked_plain.names_have_size_def l
let (asked_all_names_size_is @ total) (l : Names_spec.name list list) : {ok : unit | Asked_plain.all_names_size l === (match l with [] -> true | n :: more -> Asked_plain.names_have_size n && Asked_plain.all_names_size more)} = Asked_plain.all_names_size_def l
let (asked_cell_is_right_is @ total) (low : t) (c : Cell_spec.cell) : {ok : unit | Asked_plain.cell_is_right low c === (match c.v with Some v -> c.why = 0Z && low <= v && v <= 100_000_000_000_000Z | None -> 1Z <= c.why && c.why <= 5Z)} = Asked_plain.cell_is_right_def low c
let (asked_cells_are_right_is @ total) (low : t) (l : Cell_spec.cell list) : {ok : unit | Asked_plain.cells_are_right low l === (match l with [] -> true | c :: more -> Asked_plain.cell_is_right low c && Asked_plain.cells_are_right low more)} = Asked_plain.cells_are_right_def low l
let (asked_rows_are_right_is @ total) (low : t) (l : Cell_spec.cell list list) : {ok : unit | Asked_plain.rows_are_right low l === (match l with [] -> true | r :: more -> Asked_plain.cells_are_right low r && Asked_plain.rows_are_right low more)} = Asked_plain.rows_are_right_def low l
let (asked_is_divisor_is @ total) (i : t) (l : Reduce_spec.wanted list) : {ok : unit | Asked_plain.is_divisor i l === (match l with [] -> false | f :: more -> (Asked_plain.the_number f.kind = 3Z && (match f.columns with _ :: w :: _ -> Asked_plain.the_number w | _ -> 0Z) = i) || Asked_plain.is_divisor i more)} = Asked_plain.is_divisor_def i l
let (asked_columns_are_right_is @ total) (f : Reduce_spec.wanted list) (i : t) (l : Engine_spec.column list) : {ok : unit | Asked_plain.columns_are_right f i l === (match l with [] -> true | c :: more -> Asked_plain.rows_are_right (if Asked_plain.is_divisor i f then 0Z else -100_000_000_000_000Z) c.rows_ && Asked_plain.columns_are_right f (i + 1Z) more)} = Asked_plain.columns_are_right_def f i l
let (asked_is_a_key_is @ total) (w : Word_spec.word) : {ok : unit | Asked_plain.is_a_key w === (match w with Word_spec.Word (Some v) -> 0Z < v | _ -> false)} = Asked_plain.is_a_key_def w
let (asked_list_keys_right_is @ total) (l : Layers_spec.list_line list) : {ok : unit | Asked_plain.list_keys_right l === (match l with [] -> true | x :: more -> Asked_plain.is_a_key x.watershed && Asked_plain.list_keys_right more)} = Asked_plain.list_keys_right_def l
let (asked_is_the_mark_is @ total) (w : Word_spec.word) : {ok : unit | Asked_plain.is_the_mark w === (match w with Word_spec.Word None -> true | _ -> false)} = Asked_plain.is_the_mark_def w
let (asked_amounts_right_is @ total) (l : Layers_spec.value_line list) : {ok : unit | Asked_plain.amounts_right l === (match l with [] -> true | x :: more -> Asked_plain.is_a_key x.village && (Asked_plain.is_the_mark x.amount || Asked_plain.between (-100_000_000_000_000Z) x.amount 100_000_000_000_000Z) && Asked_plain.amounts_right more)} = Asked_plain.amounts_right_def l
let (asked_layers_right_is @ total) (l : Layers_spec.values list) : {ok : unit | Asked_plain.layers_right l === (match l with [] -> true | x :: more -> (match x with Layers_spec.No_layer -> true | Layers_spec.Layer l -> Asked_plain.amounts_right l) && Asked_plain.layers_right more)} = Asked_plain.layers_right_def l
let (asked_arguments_right_is @ total) (n : Asked_plain.stock) (f : t) (q : Engine_spec.engine) : {ok : unit | Asked_plain.arguments_right n f q === (Asked_plain.figures_are_right q.columns_ n q.wanted_ && Asked_plain.table_is_right (Asked_plain.with_zeros 300Z) f q.table)} = Asked_plain.arguments_right_def n f q
let (asked_sizes_right_is @ total) (f : t) (p : t) (q : Engine_spec.engine) : {ok : unit | Asked_plain.sizes_right f p q === (f <= 1_000Z && p <= 100Z && Asked_plain.table_has_size q.table && Asked_plain.years_have_size q.columns_ && Asked_plain.all_names_size q.names_ && (match q.lists_ with Layers_spec.No_lists -> true | Layers_spec.Lists l -> Asked_plain.lists_have_size l))} = Asked_plain.sizes_right_def f p q
let (asked_ranges_right_is @ total) (q : Engine_spec.engine) : {ok : unit | Asked_plain.ranges_right q === (Asked_plain.columns_are_right q.wanted_ 1Z q.columns_ && Asked_plain.all_names_right q.names_ && (match q.lists_ with Layers_spec.No_lists -> true | Layers_spec.Lists l -> Asked_plain.list_keys_right l) && Asked_plain.layers_right q.values_)} = Asked_plain.ranges_right_def q
let (asked_rows_as_long_is @ total) (years : t) (l : Cell_spec.cell list list) : {ok : unit | Asked_plain.rows_as_long years l === (match l with [] -> true | r :: more -> Asked_plain.long r = years && Asked_plain.rows_as_long years more)} = Asked_plain.rows_as_long_def years l
let (asked_columns_for_is @ total) (w : t) (l : Engine_spec.column list) : {ok : unit | Asked_plain.columns_for w l === (match l with [] -> true | c :: more -> 0Z <= c.years && Asked_plain.long c.rows_ = w && Asked_plain.rows_as_long c.years c.rows_ && Asked_plain.columns_for w more)} = Asked_plain.columns_for_def w l
let (asked_named_for_is @ total) (w : t) (l : Names_spec.name list list) : {ok : unit | Asked_plain.named_for w l === (match l with [] -> true | n :: more -> Asked_plain.long n = w && Asked_plain.named_for w more)} = Asked_plain.named_for_def w l
let (asked_is_shaped_is @ total) (w : t) (q : Engine_spec.engine) : {ok : unit | Asked_plain.is_shaped w q === (0Z <= w && Asked_plain.columns_for w q.columns_ && (if w = 0Z then Asked_plain.long q.names_ = 0Z else Asked_plain.named_for w q.names_))} = Asked_plain.is_shaped_def w q
let (asked_strange_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_plain.strange l === (match l with [] -> false | w :: more -> (match w with Word_spec.Odd -> true | Word_spec.Word _ -> false) || Asked_plain.strange more)} = Asked_plain.strange_def l
let (asked_verdict_is @ total) (w : Word_spec.word) (unknown : Word_spec.word) (unrated : Word_spec.word) (crit : Word_spec.word) (n : Asked_plain.stock) (f : t) (p : t) (q : Engine_spec.engine) : {ok : unit | Asked_plain.verdict w unknown unrated crit n f p q === (if not (Asked_plain.between 0Z w 100_000Z && Asked_plain.between 0Z unknown 1Z && Asked_plain.between 0Z unrated 1Z && Asked_plain.between 0Z crit 1_000_000_000Z && Asked_plain.arguments_right n f q) then 11Z else if not (Asked_plain.sizes_right f p q) then 12Z else if not (Asked_plain.ranges_right q) then 13Z else 0Z)} = Asked_plain.verdict_def w unknown unrated crit n f p q
let (reason_first_gap_in_is @ total) (l : Cell_spec.cell list) : {ok : unit | Reason_plain.first_gap_in l === (match l with [] -> 0Z | c :: more -> if Figure_plain.is_known c then Reason_plain.first_gap_in more else c.why)} = Reason_plain.first_gap_in_def l
let (reason_first_gap_among_is @ total) (l : Cell_spec.cell list list) : {ok : unit | Reason_plain.first_gap_among l === (match l with [] -> 0Z | r :: more -> if Reason_plain.first_gap_in r <> 0Z then Reason_plain.first_gap_in r else Reason_plain.first_gap_among more)} = Reason_plain.first_gap_among_def l
let (reason_first_gap_beside_is @ total) (a : Cell_spec.cell list) (b : Cell_spec.cell list) : {ok : unit | Reason_plain.first_gap_beside a b === (match a, b with x :: a, y :: b -> if not (Figure_plain.is_known x) then x.why else if not (Figure_plain.is_known y) then y.why else Reason_plain.first_gap_beside a b | _ -> 0Z)} = Reason_plain.first_gap_beside_def a b
let (reason_first_gap_of_year_is @ total) (j : t) (l : Cell_spec.cell list list) : {ok : unit | Reason_plain.first_gap_of_year j l === (match l with [] -> 0Z | r :: more -> let c = Figure_plain.cell_number j r in if Figure_plain.is_known c then Reason_plain.first_gap_of_year j more else c.why)} = Reason_plain.first_gap_of_year_def j l
let (reason_first_gap_of_years_is @ total) (l : Cell_spec.cell list list) (j : t) (last : t) : {ok : unit | Reason_plain.first_gap_of_years l j last === (if last < j then 0Z else if Figure_plain.year_known j l then Reason_plain.first_gap_of_years l (j + 1Z) last else Reason_plain.first_gap_of_year j l)} = Reason_plain.first_gap_of_years_def l j last
let (reason_or_no_answer_is @ total) (r : t) : {ok : unit | Reason_plain.or_no_answer r === (if r = 0Z then 5Z else r)} = Reason_plain.or_no_answer_def r
let (reason_why_missing_is @ total) (q : Reduce_spec.given) (own : Reduce_spec.own) (f : Reduce_spec.wanted) : {ok : unit | Reason_plain.why_missing q own f === (let kind = Cell_spec.number f.kind in let gaps = Cell_spec.number f.gaps in let row = Figure_plain.row_in own.rows (Figure_plain.column_number 1Z f.columns) in let rows = Figure_plain.rows_in own.rows f.columns in
  if kind = 1Z then Reason_plain.or_no_answer (Reason_plain.first_gap_in row)
  else if kind = 2Z then (if Figure_plain.is_given gaps (Figure_plain.known_cells row) (Figure_plain.many row) then 5Z else Reason_plain.or_no_answer (Reason_plain.first_gap_in row))
  else if kind = 3Z then (let b = Figure_plain.row_in own.rows (Figure_plain.column_number 2Z f.columns) in if Figure_plain.is_given gaps (Figure_plain.known_beside row b) (Figure_plain.many_beside row b) then 5Z else Reason_plain.or_no_answer (Reason_plain.first_gap_beside row b))
  else if kind = 4Z then Reason_plain.or_no_answer (Reason_plain.first_gap_among rows)
  else if kind = 5Z then Reason_plain.or_no_answer (Reason_plain.first_gap_of_years rows 1Z (Figure_plain.many row))
  else if kind = 6Z then (match row with [] -> 5Z | c :: _ -> c.why)
  else
    
    (match Figure_plain.name_in own.names (Figure_plain.column_number 1Z f.columns) with
     | Names_spec.Unnamed w -> Cell_spec.number w
     | Names_spec.Text a -> let c = Names_spec.code_of (Cell_spec.number f.extra) (Names_spec.Text a) in if Figure_plain.is_known c then 4Z else c.why))} = Reason_plain.why_missing_def q own f
let (reason_has_reason_is @ total) (x : Pattern_spec.entry) (r : t) : {ok : unit | Reason_plain.has_reason x r === (match x with Pattern_spec.One v -> (match v.f with None -> v.r = r | Some _ -> v.r = 0Z) | Pattern_spec.Any _ | Pattern_spec.Absent _ -> false)} = Reason_plain.has_reason_def x r
let (reason_each_blank_is @ total) (k : t) (l : Layers_spec.value_line list) : {ok : unit | Reason_plain.each_blank k l === (match l with [] -> true | x :: more -> (not (Figure_plain.is_for k x.village) || (match x.amount with Word_spec.Word None -> true | _ -> false)) && Reason_plain.each_blank k more)} = Reason_plain.each_blank_def k l
let (reason_each_blank_list_is @ total) (k : t) (l : Layers_spec.list_line list) : {ok : unit | Reason_plain.each_blank_list k l === (match l with [] -> true | x :: more -> (not (Figure_plain.is_for k x.watershed) || (match x.bag with Layers_spec.Blank -> true | Layers_spec.Full _ -> false)) && Reason_plain.each_blank_list k more)} = Reason_plain.each_blank_list_def k l
let (reason_why_no_amount_is @ total) (values : Layers_spec.values) (k : t) : {ok : unit | Reason_plain.why_no_amount values k === (match values with Layers_spec.No_layer -> 1Z | Layers_spec.Layer l -> if not (Figure_plain.has_line k l) then 2Z else if Reason_plain.each_blank k l then 4Z else 3Z)} = Reason_plain.why_no_amount_def values k
let (reason_why_no_list_is @ total) (lists : Layers_spec.lists) (k : t) : {ok : unit | Reason_plain.why_no_list lists k === (match lists with Layers_spec.No_lists -> 1Z | Layers_spec.Lists l -> if not (Figure_plain.has_list k l) then 2Z else if Reason_plain.each_blank_list k l then 4Z else 3Z)} = Reason_plain.why_no_list_def lists k
let (reason_first_village_gap_is @ total) (values : Layers_spec.values) (l : Word_spec.word list) : {ok : unit | Reason_plain.first_village_gap values l === (match l with [] -> 0Z | w :: more -> if Figure_plain.village_silent values w then Reason_plain.why_no_amount values (Cell_spec.number w) else Reason_plain.first_village_gap values more)} = Reason_plain.first_village_gap_def values l
let (reason_layer_in_is @ total) (l : Layers_spec.values list) (i : t) : {ok : unit | Reason_plain.layer_in l i === (match l with [] -> Layers_spec.No_layer | x :: more -> if i <= 1Z then x else Reason_plain.layer_in more (i - 1Z))} = Reason_plain.layer_in_def l i
let (reason_small_letter_is @ total) (c : t) : {ok : unit | Reason_plain.small_letter c === (if 65Z <= c && c <= 90Z then c + 32Z else if c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z then 32Z else c)} = Reason_plain.small_letter_def c
let (reason_spaced_once_is @ total) (l : Word_spec.word list) : {ok : unit | Reason_plain.spaced_once l === (match l with [] -> [] | w :: more -> let c = Reason_plain.small_letter (Cell_spec.number w) in let rest = Reason_plain.spaced_once more in if c = 32Z then (match rest with [] -> [] | d :: _ -> if d = 32Z then rest else c :: rest) else c :: rest)} = Reason_plain.spaced_once_def l
let (reason_made_plain_is @ total) (l : Word_spec.word list) : {ok : unit | Reason_plain.made_plain l === (match Reason_plain.spaced_once l with [] -> [] | c :: more -> if c = 32Z then more else c :: more)} = Reason_plain.made_plain_def l
let (reason_has_code_is @ total) (table : t) (text : t list) (c : Cell_spec.cell) : {ok : unit | Reason_plain.has_code table text c === (if text === [] || text === [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] then c === { v = None; why = 4Z }
  else if table = 0Z then (if text === [ 104Z; 97Z; 114Z; 100Z; 32Z; 114Z; 111Z; 99Z; 107Z ] then c === { v = Some 0Z; why = 0Z } else if text === [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 117Z; 109Z ] then c === { v = Some 1Z; why = 0Z } else if text === [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 97Z; 108Z ] then c === { v = Some 1Z; why = 0Z } else c === { v = None; why = 5Z })
  else (if text === [ 115Z; 97Z; 102Z; 101Z ] then c === { v = Some 0Z; why = 0Z } else if text === [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] then c === { v = Some 1Z; why = 0Z } else if text === [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] then c === { v = Some 2Z; why = 0Z } else if text === [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ] then c === { v = Some 3Z; why = 0Z } else if text === [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ] then c === { v = Some 4Z; why = 0Z } else if text === [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] then c === { v = Some 4Z; why = 0Z } else c === { v = None; why = 5Z }))} = Reason_plain.has_code_def table text c
END
# A law for inputs that do not exist says nothing. Here are inputs of any size for each condition that a law above has.
cat > build/pattern_engine/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
(* Two parts with the same years, and years for a number of them. *)
open Bigint
let (met_parts @ total) (a : Cell_spec.cell list) : {b : Cell_spec.cell list | Figure_plain.many a = Figure_plain.many b} = a
let rec (met_years @ total) (n : t) : {x : Cell_spec.cell list | Figure_plain.many x = (if n <= 0Z then 0Z else n)} =
  let none : Cell_spec.cell list = [] in ghost_ (Figure_plain.many_def none);
  if n <= 0Z then none else begin let more = met_years (n - 1Z) in let c = { Cell_spec.v = Some 0Z; why = 0Z } in ghost_ (Figure_plain.many_def (c :: more)); c :: more end
[@@decreases if n <= 0Z then 0Z else n]
(* A line that has figures, for each number [v] from -10^14 to 10^14: one watershed, one column of one year with [v], its mean as the one figure, and one pattern that asks whether
   it is 1 or more. So what contract.ml says of an answered line is said of something. *)
open Word_spec
open Cell_spec
let[@def] of_pattern (u : unit) : word list = Word (Some 1Z) :: Word (Some 1Z) :: Word (Some 1Z) :: Word (Some 5Z) :: Word (Some 1Z) :: Word (Some 1Z) :: []
let[@def] of_figure (u : unit) : word list = Word (Some 1Z) :: Word (Some 1Z) :: Word (Some 0Z) :: Word (Some 1Z) :: Word (Some 1Z) :: of_pattern ()
let[@def] of_parts (v : t) : word list = Word (Some 1Z) :: Word (Some v) :: Word (Some 0Z) :: Word (Some 0Z) :: of_figure ()
let[@def] of_line (v : t) : word list =
  Word (Some 5Z) :: Word (Some 315Z) :: Word (Some 1Z) :: Word (Some 0Z) :: Word (Some 0Z) :: Word (Some 0Z) :: Word (Some 1Z) :: Word (Some 0Z) :: Word (Some 0Z) :: Word (Some 1Z) :: Word (Some 1Z) :: of_parts v
let[@def] one_condition (u : unit) : Pattern_spec.condition = { Pattern_spec.figure_ = Word (Some 1Z); op = Word (Some 5Z); up_ = Word (Some 1Z); down_ = Word (Some 1Z) }
let[@def] one_pattern (u : unit) : Pattern_spec.pattern = { Pattern_spec.counted = Word (Some 1Z); conditions = one_condition () :: [] }
let[@def] one_wanted (u : unit) : Reduce_spec.wanted = { Reduce_spec.kind = Word (Some 1Z); gaps = Word (Some 1Z); extra = Word (Some 0Z); columns = Word (Some 1Z) :: [] }
let[@def] one_cell (v : t) : Cell_spec.cell = { Cell_spec.v = Some v; why = 0Z }
let[@def] one_column (v : t) : Engine_spec.column = { Engine_spec.years = 1Z; rows_ = (one_cell v :: []) :: [] }
let[@def] one_counts (u : unit) : Engine_spec.counts = { Engine_spec.some_c = 1Z; some_n = 0Z; some_v = 0Z; some_f = 1Z; some_p = 1Z }
let[@def] one_engine (v : t) : Engine_spec.engine =
  { Engine_spec.columns_ = one_column v :: []; names_ = []; lists_ = Layers_spec.No_lists; values_ = []; wanted_ = one_wanted () :: []; table = one_pattern () :: [] }
let (pattern_read @ total) (u : unit) : {u : unit | Pattern_spec.table_of 1Z (of_pattern ()) === Pattern_spec.Table (one_pattern () :: [], [])} =
  let l = of_pattern () in of_pattern_def (); one_pattern_def (); one_condition_def (); Pattern_spec.table_of_def 1Z l; Pattern_spec.table_of_def 0Z [];
  match l with _ :: _ :: r -> Pattern_spec.conditions_of_def 1Z r; Pattern_spec.conditions_of_def 0Z [] | _ -> ()
let (figure_read @ total) (u : unit) : {u : unit | Engine_spec.wanted_of 1Z (of_figure ()) === Engine_spec.Figures (one_wanted () :: [], of_pattern ())} =
  let l = of_figure () in let p = of_pattern () in of_figure_def (); one_wanted_def (); Engine_spec.wanted_of_def 1Z l; Engine_spec.wanted_of_def 0Z p; Latest_spec.split_def 1Z (Word (Some 1Z) :: p); Latest_spec.split_def 0Z p
let (parts_read @ total) (v : t) : {u : unit | Engine_spec.engine_of 1Z (one_counts ()) (of_parts v) === Some (one_engine v)} =
  let k = one_counts () in one_counts_def (); let l = of_parts v in of_parts_def v; let f = of_figure () in one_engine_def v; one_column_def v; one_cell_def v; let z = Word (Some 0Z) in
  Engine_spec.engine_of_def 1Z k l; Engine_spec.columns_of_def 1Z 1Z l; let r = Word (Some v) :: z :: z :: f in Engine_spec.rows_of_def 1Z 1Z r; Latest_spec.split_def 2Z r; Latest_spec.split_def 1Z (z :: z :: f); Latest_spec.split_def 0Z (z :: f);
  Engine_spec.rows_of_def 0Z 1Z (z :: f); Engine_spec.columns_of_def 1Z 0Z (z :: f); Cell_spec.cells_of_def (Word (Some v) :: z :: []); Cell_spec.cells_of_def []; Cell_spec.cell_of_def (Word (Some v)) z;
  Engine_spec.named_of_def 1Z 0Z (z :: f); Engine_spec.lists_of_def (z :: f); Engine_spec.layers_of_def 0Z f; figure_read (); pattern_read ()
let rec (at_least_one @ total) (n : t) : {u : unit | 1Z <= Pattern_spec.ten_to n} = Pattern_spec.ten_to_def n; if n <= 0Z then () else at_least_one (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let (parts_right @ total) (v : {v : t | -100_000_000_000_000Z <= v && v <= 100_000_000_000_000Z}) :
    {u : unit | let k = one_counts () in let q = one_engine v in Engine_spec.right_arguments k q && Engine_spec.right_sizes k q && Engine_spec.right_ranges q} =
  let k = one_counts () in let q = one_engine v in one_counts_def (); one_engine_def v; one_column_def v; one_cell_def v; one_wanted_def (); one_pattern_def (); one_condition_def (); at_least_one 300Z;
  let f = one_wanted () in let p = one_pattern () in let c = one_condition () in let x = one_column v in let one = Word (Some 1Z) in let i = one :: [] in let n = { Engine_spec.columns_there = 1Z; names_there = 0Z; values_there = 0Z } in let top = Pattern_spec.ten_to 300Z in
  let from (a : t) (w : word) (b : t) : {u : unit | is_from_to a w b === (match w with Word (Some v) -> a <= v && v <= b | _ -> false)} = is_from_to_def a w b in from 1Z one 8Z; from 0Z one 1Z; from 0Z f.Reduce_spec.extra 0Z; from 1Z one 1Z; from 1Z one top; from 1Z c.Pattern_spec.op 6Z; from (-top) one top;
  Cell_spec.number_def one; words_def i; words_def [];
  Engine_spec.right_arguments_def k q; Engine_spec.are_wanted_def q.Engine_spec.columns_ n (f :: []); Engine_spec.are_wanted_def q.Engine_spec.columns_ n []; Engine_spec.is_wanted_def q.Engine_spec.columns_ n f; Engine_spec.right_extra_def 1Z f.Reduce_spec.extra; Engine_spec.right_number_def 1Z 1Z;
  Engine_spec.things_def n 1Z; Engine_spec.all_among_def 1Z i; Engine_spec.all_among_def 1Z []; Engine_spec.right_columns_def q.Engine_spec.columns_ 1Z i; Engine_spec.none_twice_def i; Engine_spec.none_twice_def []; Engine_spec.among_def 1Z [];
  Pattern_spec.is_table_def top 1Z (p :: []); Pattern_spec.is_table_def top 1Z []; Pattern_spec.are_conditions_def top 1Z (c :: []); Pattern_spec.are_conditions_def top 1Z []; Pattern_spec.is_condition_def top 1Z c;
  Engine_spec.right_sizes_def k q; Pattern_spec.none_long_def (p :: []); Pattern_spec.none_long_def []; Pattern_spec.how_many_conditions_def (c :: []); Pattern_spec.how_many_conditions_def []; Engine_spec.right_years_def (x :: []); Engine_spec.right_years_def []; Engine_spec.all_short_names_def [];
  Engine_spec.lists_short_def Layers_spec.No_lists; Engine_spec.right_ranges_def q; Engine_spec.columns_fit_def (f :: []) 1Z (x :: []); Engine_spec.columns_fit_def (f :: []) 2Z []; Engine_spec.is_second_def 1Z (f :: []); Engine_spec.is_second_def 1Z [];
  let row = one_cell v :: [] in let low = -100_000_000_000_000Z in Engine_spec.rows_fit_def low (row :: []); Engine_spec.rows_fit_def low []; Cell_spec.are_cells_def low 100_000_000_000_000Z row; Cell_spec.are_cells_def low 100_000_000_000_000Z []; Cell_spec.is_cell_def low 100_000_000_000_000Z (one_cell v);
  Engine_spec.all_names_def []; Engine_spec.layers_fit_def []
let (word_before @ total) (v : t) (l : {l : word list | not (Engine_spec.some_odd l)}) : {r : word list | r === Word (Some v) :: l && not (Engine_spec.some_odd r)} = ghost_ (Engine_spec.some_odd_def (Word (Some v) :: l)); Word (Some v) :: l
let (none_odd @ total) (v : t) : {u : unit | match of_line v with _ :: _ :: _ :: l -> not (Engine_spec.some_odd l) | _ -> false} =
  of_line_def v; of_parts_def v; of_figure_def (); of_pattern_def (); Engine_spec.some_odd_def []; let o = word_before in
  let p = o 1Z (o 1Z (o 1Z (o 5Z (o 1Z (o 1Z []))))) in let f = o 1Z (o 1Z (o 0Z (o 1Z (o 1Z p)))) in let l = o 1Z (o v (o 0Z (o 0Z f))) in let _ = o 0Z (o 0Z (o 0Z (o 1Z (o 0Z (o 0Z (o 1Z (o 1Z l))))))) in ()
let (met_answered @ total) (v : {v : t | -100_000_000_000_000Z <= v && v <= 100_000_000_000_000Z}) : {l : word list | Contract.answered l (Question_spec.reply l)} =
  let l = of_line v in ghost_ (let a = Question_spec.reply l in none_odd v; of_line_def v; parts_read v; parts_right v; one_counts_def (); let z = Word (Some 0Z) in let one = Word (Some 1Z) in
    is_from_to_def 0Z one 100_000Z; is_from_to_def 0Z z 1Z; is_from_to_def 0Z z 1_000_000_000Z; Cell_spec.number_def one; Question_spec.reply_def l; Engine_spec.engine_reply_def l; Rule_laws.reply_is_right l; Rule_laws.first_words l; Rule_plain.is_engine_def l; Rule_plain.right_def l a; Plain.gives_def a 0Z 0Z; Plain.out_def a 0Z; Close_laws.is_answered_def l a); l
(* A question with the shape of a tehsil, for any cell, name, lists, layers, figures and table: one watershed with one column of one year and one name. *)
let (met_shape @ total) (c : Cell_spec.cell) (name : Names_spec.name) (lists_ : Layers_spec.lists) (values_ : Layers_spec.values list) (wanted_ : Reduce_spec.wanted list) (table : Pattern_spec.pattern list) :
    {q : Engine_spec.engine | Asked_plain.is_shaped 1Z q && q.Engine_spec.lists_ === lists_ && q.Engine_spec.values_ === values_ && q.Engine_spec.wanted_ === wanted_ && q.Engine_spec.table === table} =
  let row = c :: [] in let rows_ = row :: [] in let column = { Engine_spec.years = 1Z; rows_ } in let names = name :: [] in let q = { Engine_spec.columns_ = column :: []; names_ = names :: []; lists_; values_; wanted_; table } in
  let no_cell : Cell_spec.cell list = [] in let no_row : Cell_spec.cell list list = [] in let no_name : Names_spec.name list = [] in
  ghost_ (Asked_plain.is_shaped_def 1Z q; Asked_plain.columns_for_def 1Z q.Engine_spec.columns_; Asked_plain.columns_for_def 1Z []; Asked_plain.rows_as_long_def 1Z rows_; Asked_plain.rows_as_long_def 1Z no_row; Asked_plain.named_for_def 1Z q.Engine_spec.names_; Asked_plain.named_for_def 1Z [];
    Asked_plain.long_def row; Asked_plain.long_def no_cell; Asked_plain.long_def rows_; Asked_plain.long_def no_row; Asked_plain.long_def names; Asked_plain.long_def no_name); q
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat pattern_engine/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp pattern_engine/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp pattern_engine/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Of the definition the statements of contract.ml use seven names without one: Question_spec.reply, which [right_values] and [each_beginning] hold; amount_of and
# list_at, by [no_amount_without_lines] and [no_list_without_lines]; code_of, by [code_of_name] and [code_of_none]; engine_of, by [read_is_line] and [written_as_read];
# engine_figures, whose figures are those of [each_figure], [each_reason], [each_trend], [each_village_figure] and [each_village_reason]; and figure_of, of which
# [unrated_is_blank] says only that it is the same for two names, and whose figures are held by the laws just named.
# The last three files have words of the definition and of the laws. Eight of them have an equation too, and marks.py holds each of these against its definition.
"$python" -I -B $native/watershed_texts/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml rows_plain.ml names_plain.ml pattern_plain.ml grid_plain.ml lines_plain.ml patterns_plain.ml rule_plain.ml figure_plain.ml asked_plain.ml reason_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml -- Question_spec.reply Layers_spec.amount_of Layers_spec.list_at Names_spec.code_of Engine_spec.engine_of Engine_spec.engine_figures -- reduce_spec.ml cell_spec.ml asked_laws.ml
# Which lines only join finished steps: each function has to be in glue.txt.
"$python" -I -B -X pycache_prefix=$out/none $native/pattern_engine/glue.py
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only what stands in front of text_laws in order.txt is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o pattern_engine
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/pattern_engine/$t.py $out/pattern_engine; done
# A few questions against the program that another author wrote from the words of the rule.
if [ -e $native/pattern_engine/against_reference.py ] && [ -d $native/../reference/pattern_engine ]; then second=$native/../reference/pattern_engine
  while read -r known file; do sum=$(shasum -a 256 "$second/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] && [ ! -L "$second/$file" ] || { echo "the program of the other author has changed: $file $sum"; exit 1; }; done <<END
275cdcb84a8356fa6faf6fa5f1c47f7d83daa8727fc78db96b65adecc03f3185 made_up.py
460b4eed6827208e454385b0d8b4fad14d7afd8ba639b2ddad868ab37e0b4001 pattern_engine.py
END
  "$python" -I -B -X pycache_prefix=$out/none $native/pattern_engine/against_reference.py 4 200
else echo "no program of another author was compared"; fi
finish
