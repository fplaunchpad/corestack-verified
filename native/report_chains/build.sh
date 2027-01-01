#!/bin/bash -p
# Checks everything, links the runner to native/build/report_chains/report_chains, and tests it. order.txt has the files in their order: vox/ is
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/report_chains; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec watershed_texts/latest_spec watershed_texts/pattern_spec watershed_texts/rows_spec watershed_texts/grid_spec watershed_texts/marked_spec steps_spec slopes_spec spells_spec fish_spec question_spec index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/text_laws watershed_texts/plain watershed_texts/place_laws watershed_texts/rows_plain watershed_texts/rows_laws watershed_texts/grid_plain watershed_texts/grid_laws watershed_texts/marked_plain watershed_texts/marked_laws steps_laws slopes_plain slopes_laws spells_plain spells_laws fish_plain fish_laws rule_plain rule_laws figure_plain figure_laws watershed_texts/whole_laws watershed_texts/same_laws"
[ "$(tr '\n' ' ' < report_chains/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py, said.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run here,
# and is held in the same way. marks.py is that of native/watershed_texts.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
63381d2231e9ce164bbe4b1d5253c366e2fecd8f6e60c018905ccdbced79a369 said.py
d95d314e75955932588d3b390a8f2c4a4d6f8a10a153f80e5f0ee58c178011da watershed_texts/marks.py
1b8ea81d2344bfe07cca8eae1f04888a8cc2fc336a644f72eed65c97b16f6d9a report_chains/model.py
753cdf6dfe1a6b60f990b136d5d989b2b62b850beb8a2489874f4e9827b8485c report_chains/examples.py
1ced722cd68db871ddcd63ac0719f9e1f6639a7f99c9e7d22522673cb054cca2 report_chains/effects.py
c93a3fe61311268d96cbcf3ec6a84157d8aa2b55eb21e836ae47586d76d8c04e report_chains/runner_test.py
754ee3734fbc702778bd885bfff1d5d27710bed0c651ba95c7ebaffc92913f5d report_chains/breaks.py
END
# against_reference.py asks a program that another author wrote from the words of the rule. It may be missing; when it is here, it has this checksum.
reference=2021436bf5e45700db27488db90c7d63bf16987b061f24794c31bf32b2cc5516
if [ -e report_chains/against_reference.py ] || [ -L report_chains/against_reference.py ]; then
  sum=$(shasum -a 256 report_chains/against_reference.py | cut -d ' ' -f 1); [ "$sum" = "$reference" ] && [ ! -L report_chains/against_reference.py ] || { echo "report_chains/against_reference.py is another one: $sum"; exit 1; }; fi
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/report_chains/'; grep -E '^(zones|watershed_texts)/' report_chains/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / report_chains/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples glue model runner_test; do echo $m.py; done; echo build.sh; echo glue.txt; echo order.txt; echo said.txt; echo README.md; echo __pycache__)
strange=$(ls -A report_chains | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in report_chains watershed_texts zones areas trusted.py said.py watershed_texts/marks.py watershed_texts/build.sh $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#report_chains/#' report_chains/order.txt) report_chains/run.ml report_chains/said.txt report_chains/{model,examples,effects,runner_test,breaks}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
twice=$(sed 's#.*/##' report_chains/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat report_chains/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / report_chains/order.txt) run; do f=report_chains/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|class|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' report_chains/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml. It is that of native/watershed_texts but for its name, and breaks.py of that folder plants the mistakes in it.
sed 's/watershed_texts/report_chains/g' watershed_texts/run.ml | cmp - report_chains/run.ml || { echo "run.ml is not that of native/watershed_texts"; exit 1; }
# The files that come from native/watershed_texts are used as they are there: these are the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of another folder has changed: $file $sum"; exit 1; }; done <<END
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
ef4181dc3bfcbd59aa86bdde530e5b09c99e3509cc002a23cfed79a4cd37e2d0 watershed_texts/latest_spec.ml
187e4f6f4b37fd0b1c1ef5455463a82299a166c9fb9a99d55979b7c5fd783021 watershed_texts/pattern_spec.ml
a43b8b037ee6484356b7d8191a2443ad72e8f5e2ea7a4f943c956fd5c6d306a9 watershed_texts/rows_spec.ml
712ba2ea50247a151445357acc45f18cfc4c679c366da0edb6496caca5d03eb7 watershed_texts/grid_spec.ml
01d24fa5c42326a5c25e0d420848a0919075a68152616e5bef683bd32bc677e0 watershed_texts/marked_spec.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
37191c4136cafaba588915d91a94d48ab781418900970cf0c491adabb75d1375 watershed_texts/rows_plain.ml
b0c44fd9e9412aa4e674636f8ee59fdea91505dac87a01e284fc2ddcaac5286f watershed_texts/rows_laws.ml
044ce3279507a41e8c54a717bb2d31a14f869c63ad7a7ec070527344a5f7e5af watershed_texts/grid_plain.ml
d904bca2cd2344adf43b4b75e61c91c6379a2a051f7770efef020aab7a6fdab8 watershed_texts/grid_laws.ml
7dea0b407c20179a4c6e7a6fe6075b0a93482a876a3ef26405017b843a35f68b watershed_texts/marked_plain.ml
d3a94f8e9f661af67b69caf0e06a12fc38ea75122c47bce4ebcac297ced8cd3f watershed_texts/marked_laws.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
24b37a1f9398da21cfa60042ed3912b0b2381ad99b85662131114cdfe336b1b4 watershed_texts/run.ml
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' report_chains/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws that a reader of the
# figures expects. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/report_chains/contract.ml <<'END'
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
(* What a reader takes for granted of the final figures: [l] is any line and [a] any right answer to it that begins with 0, so that it has figures. *)
let[@def transparent] shown (section : Bigint.t) (l : Word_spec.word list) (a : Bigint.t option list) : bool = Plain.number_at l 0Z = section && Rule_plain.right l a && Plain.gives a 0Z 0Z
(* 320: the good share is at most all of the land, and the good area at most the sum of the known areas. *)
let (good_share @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | shown 4Z l a}) :
    {u : unit | Figure_plain.lies a 1Z 0Z 1_000_000Z && Figure_plain.lies a 3Z 0Z (Figure_plain.known_land l 10Z (Fish_plain.fish_size l) (Plain.number_at l 2Z))} = Figure_laws.fish_figures l a
(* The flag of a watershed is 1 exactly when its score is 100, and both are missing together. *)
let (good_flag @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | shown 4Z l a}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Plain.number_at l 2Z)}) :
    {u : unit | Figure_plain.marks_it a (Bigint.( + ) 5Z (Bigint.( * ) 4Z i)) 100Z (Bigint.( + ) 7Z (Bigint.( * ) 4Z i))} = Figure_laws.flag_by_score l a i
(* 317: the matched area is at most the sum of the known areas, and its share at most all of the land; so is the share of each year [j]. *)
let (matched_share @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | shown 3Z l a}) :
    {u : unit | Figure_plain.lies a 1Z 0Z (Figure_plain.known_land l 12Z (Spells_plain.spells_size l) (Plain.number_at l 2Z)) && Figure_plain.lies a 3Z 0Z 1_000_000Z} = Figure_laws.matched_lies l a
let (year_share @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | shown 3Z l a}) (j : {j : Bigint.t | Bigint.( <= ) 1Z j && Bigint.( <= ) j (Plain.number_at l 3Z)}) :
    {u : unit | Figure_plain.lies a (Bigint.( + ) 3Z (Bigint.( * ) 2Z j)) 0Z 1_000_000Z} = Figure_laws.year_lies l a j
(* A watershed that has both signs has one. *)
let (both_and_one @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | shown 3Z l a}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Plain.number_at l 2Z)}) :
    {u : unit | let o = Bigint.( + ) (Bigint.( + ) 5Z (Bigint.( * ) 3Z (Plain.number_at l 3Z))) (Bigint.( * ) 11Z i) in Figure_plain.brings a o (Bigint.( + ) o 2Z)} = Figure_laws.both_is_one l a i
(* 299: when the shares that a mean uses lie between two whole numbers, so does the mean; so between the smallest and the largest. *)
let (mean_between @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | shown 2Z l a}) (side : {s : Bigint.t | s = 0Z || s = 1Z}) (k : {k : Bigint.t | Bigint.( <= ) 1Z k && Bigint.( <= ) k 4Z}) (low : Bigint.t)
    (high : {h : Bigint.t | Figure_plain.shares_lie l side k 8Z (Plain.number_at l 2Z) low h}) : {u : unit | Figure_plain.lies a (Bigint.( - ) (Bigint.( + ) (Bigint.( * ) 8Z side) (Bigint.( * ) 2Z k)) 1Z) low high} = Figure_laws.mean_lies l a side k low high
open Bigint
(* 299 in plain comparisons and sums. The words of figure_plain.ml say by the places of the line which watersheds a mean uses, [counts], and what they weigh, and use no word
   of the second statement of section 2. A mean that is there is the nearest whole number to the exact quotient of two sums of whole numbers, a half up, with [parts]
   and with [whole]: no weight is rounded, and none goes by how many watersheds there are. *)
let (mean_exact @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | shown 2Z l a}) (side : {s : Bigint.t | s = 0Z || s = 1Z}) (k : {k : Bigint.t | 1Z <= k && k <= 4Z}) :
    {u : unit | let n = Plain.number_at l 2Z in let all = Figure_plain.land_sum l side k 8Z n false in let part = Figure_plain.land_sum l side k 8Z n true in
      match Plain.out a (8Z * side + 2Z * k - 1Z) with Some v -> 0Z < all && 2Z * part - all < 2Z * (v * all) && 2Z * (v * all) <= 2Z * part + all | None -> true} = Figure_laws.mean_exact l a side k
(* The number that is given for a mean is how many watersheds count for it. The mean is there exactly when all count, or with [skip] at least one, and they weigh more than 0. *)
let (mean_there @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | shown 2Z l a}) (side : {s : Bigint.t | s = 0Z || s = 1Z}) (k : {k : Bigint.t | 1Z <= k && k <= 4Z}) :
    {u : unit | let n = Plain.number_at l 2Z in let c = Figure_plain.counted l side k 8Z n in Plain.gives a (16Z + 4Z * side + k) c
      && (match Plain.out a (8Z * side + 2Z * k - 1Z) with Some _ -> true | None -> false) === ((c = n || (Plain.number_at l 4Z = 1Z && 1Z <= c)) && 0Z < Figure_plain.land_sum l side k 8Z n false)} = Figure_laws.mean_there l a side k
END
# The equations of the words of plain.ml, rows_plain.ml, grid_plain.ml and marked_plain.ml, and those for the characters, are taken from the build.sh of
# native/watershed_texts. Whatever stands there, each has to hold, and marks.py looks that no word is without one.
piece() { sed -n "/^cat > build.watershed_texts.$1.ml /,/^END\$/p" watershed_texts/build.sh | sed '1d;$d'; }
{ echo "open Bigint"; piece words | awk '/^let \(/ { on = /\{ok : unit \| (Plain|Rows_plain|Grid_plain|Marked_plain)\./ } on'; } > build/report_chains/words.ml
piece letters > build/report_chains/letters.ml
# The equations of the words of this folder. What is behind === is the text of the definition, with the name of its file in front of each word.
cat >> build/report_chains/words.ml <<'END'
let (share_gap_is @ total) (l : Word_spec.word list) (q : t) : {ok : unit | Slopes_plain.share_gap l q === (if Plain.why l q = 2Z && Plain.number_at l 5Z = 1Z then 0Z else Plain.why l q)} = Slopes_plain.share_gap_def l q
let (share_at_is @ total) (l : Word_spec.word list) (q : t) : {ok : unit | Slopes_plain.share_at l q === (if Plain.why l q = 0Z then Plain.number_at l q else 0Z)} = Slopes_plain.share_at_def l q
let (crops_place_is @ total) (p : t) (side : t) : {ok : unit | Slopes_plain.crops_place p side === (p + 12Z + 14Z * side)} = Slopes_plain.crops_place_def p side
let (is_second_in_is @ total) (l : Word_spec.word list) (side : t) : {ok : unit | Slopes_plain.is_second_in l side === (side = 0Z || Plain.number_at l 6Z = 0Z)} = Slopes_plain.is_second_in_def l side
let (farm_gap_is @ total) (l : Word_spec.word list) (p : t) (side : t) : {ok : unit | Slopes_plain.farm_gap l p side === (let q = Slopes_plain.crops_place p side in
      Plain.or_else (Slopes_plain.share_gap l q) (Plain.or_else (if Slopes_plain.is_second_in l side then Slopes_plain.share_gap l (q + 2Z) else 0Z) (Plain.or_else (Slopes_plain.share_gap l (q + 4Z)) (Slopes_plain.share_gap l (q + 6Z)))))} = Slopes_plain.farm_gap_def l p side
let (farm_share_is @ total) (l : Word_spec.word list) (p : t) (side : t) : {ok : unit | Slopes_plain.farm_share l p side === (let q = Slopes_plain.crops_place p side in Slopes_plain.share_at l (q + 6Z) + Slopes_plain.share_at l (q + 4Z) + (if Slopes_plain.is_second_in l side then Slopes_plain.share_at l (q + 2Z) else 0Z) + Slopes_plain.share_at l q)} = Slopes_plain.farm_share_def l p side
let (use_gap_is @ total) (l : Word_spec.word list) (p : t) (side : t) (k : t) : {ok : unit | Slopes_plain.use_gap l p side k === (if k = 4Z then Slopes_plain.farm_gap l p side else Slopes_plain.share_gap l (p + 4Z + 2Z * k + 14Z * side))} = Slopes_plain.use_gap_def l p side k
let (use_share_is @ total) (l : Word_spec.word list) (p : t) (side : t) (k : t) : {ok : unit | Slopes_plain.use_share l p side k === (if k = 4Z then Slopes_plain.farm_share l p side else Slopes_plain.share_at l (p + 4Z + 2Z * k + 14Z * side))} = Slopes_plain.use_share_def l p side k
let (weight_gap_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Slopes_plain.weight_gap l p === (if Plain.number_at l 7Z = 1Z then Plain.why l p else Plain.or_else (Plain.why l p) (Plain.or_else (Plain.why l (p + 2Z)) (Plain.why l (p + 4Z))))} = Slopes_plain.weight_gap_def l p
let (weight_at_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Slopes_plain.weight_at l p === (if Plain.number_at l 7Z = 1Z then Plain.number_at l p else Plain.number_at l p * (Plain.number_at l (p + 2Z) + Plain.number_at l (p + 4Z)))} = Slopes_plain.weight_at_def l p
let (use_lack_is @ total) (l : Word_spec.word list) (p : t) (side : t) (k : t) : {ok : unit | Slopes_plain.use_lack l p side k === (Plain.or_else (Slopes_plain.use_gap l p side k) (Slopes_plain.weight_gap l p))} = Slopes_plain.use_lack_def l p side k
let (land_used_is @ total) (l : Word_spec.word list) (side : t) (k : t) (p : t) (n : t) : {ok : unit | Slopes_plain.land_used l side k p n === (if n <= 0Z then 0Z else Slopes_plain.land_used l side k (p + 34Z) (n - 1Z) + Plain.flag (Slopes_plain.use_lack l p side k = 0Z))} = Slopes_plain.land_used_def l side k p n
let (land_lack_is @ total) (l : Word_spec.word list) (side : t) (k : t) (p : t) (n : t) : {ok : unit | Slopes_plain.land_lack l side k p n === (if n <= 0Z then 0Z else Plain.or_else (Slopes_plain.use_lack l p side k) (Slopes_plain.land_lack l side k (p + 34Z) (n - 1Z)))} = Slopes_plain.land_lack_def l side k p n
let (land_all_is @ total) (l : Word_spec.word list) (side : t) (k : t) (p : t) (n : t) : {ok : unit | Slopes_plain.land_all l side k p n === (if n <= 0Z then 0Z else Slopes_plain.land_all l side k (p + 34Z) (n - 1Z) + (if Slopes_plain.use_lack l p side k = 0Z then Slopes_plain.weight_at l p else 0Z))} = Slopes_plain.land_all_def l side k p n
let (land_in_use_is @ total) (l : Word_spec.word list) (side : t) (k : t) (p : t) (n : t) : {ok : unit | Slopes_plain.land_in_use l side k p n === (if n <= 0Z then 0Z else Slopes_plain.land_in_use l side k (p + 34Z) (n - 1Z) + (if Slopes_plain.use_lack l p side k = 0Z then Slopes_plain.weight_at l p * Slopes_plain.use_share l p side k else 0Z))} = Slopes_plain.land_in_use_def l side k p n
let (use_reason_is @ total) (l : Word_spec.word list) (side : t) (k : t) : {ok : unit | Slopes_plain.use_reason l side k === (let n = Plain.number_at l 2Z in let r = (if Plain.number_at l 4Z = 1Z && 1Z <= Slopes_plain.land_used l side k 8Z n then 0Z else Slopes_plain.land_lack l side k 8Z n) in Plain.or_else r (Plain.no_answer_if (Slopes_plain.land_all l side k 8Z n <= 0Z)))} = Slopes_plain.use_reason_def l side k
let (use_item_is @ total) (l : Word_spec.word list) (side : t) (k : t) : {ok : unit | Slopes_plain.use_item l side k === (let n = Plain.number_at l 2Z in Grid_plain.Figure (Slopes_plain.use_reason l side k, Slopes_plain.land_in_use l side k 8Z n, Slopes_plain.land_all l side k 8Z n))} = Slopes_plain.use_item_def l side k
let (use_count_is @ total) (l : Word_spec.word list) (side : t) (k : t) : {ok : unit | Slopes_plain.use_count l side k === (Grid_plain.Number (Slopes_plain.land_used l side k 8Z (Plain.number_at l 2Z)))} = Slopes_plain.use_count_def l side k
let (farm_items_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Slopes_plain.farm_items l p n === (if n <= 0Z then [] else Grid_plain.Figure (Slopes_plain.farm_gap l p 0Z, Slopes_plain.farm_share l p 0Z, 1Z) :: Grid_plain.Figure (Slopes_plain.farm_gap l p 1Z, Slopes_plain.farm_share l p 1Z, 1Z) :: Slopes_plain.farm_items l (p + 34Z) (n - 1Z))} = Slopes_plain.farm_items_def l p n
let (slopes_items_is @ total) (l : Word_spec.word list) : {ok : unit | Slopes_plain.slopes_items l === (Slopes_plain.use_item l 0Z 1Z :: Slopes_plain.use_item l 0Z 2Z :: Slopes_plain.use_item l 0Z 3Z :: Slopes_plain.use_item l 0Z 4Z :: Slopes_plain.use_item l 1Z 1Z :: Slopes_plain.use_item l 1Z 2Z :: Slopes_plain.use_item l 1Z 3Z :: Slopes_plain.use_item l 1Z 4Z
      :: Slopes_plain.use_count l 0Z 1Z :: Slopes_plain.use_count l 0Z 2Z :: Slopes_plain.use_count l 0Z 3Z :: Slopes_plain.use_count l 0Z 4Z :: Slopes_plain.use_count l 1Z 1Z :: Slopes_plain.use_count l 1Z 2Z :: Slopes_plain.use_count l 1Z 3Z :: Slopes_plain.use_count l 1Z 4Z :: Slopes_plain.farm_items l 8Z (Plain.number_at l 2Z))} = Slopes_plain.slopes_items_def l
let (slopes_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Slopes_plain.slopes_argument l === (Plain.bad_argument l 4Z 0Z 1Z || Plain.bad_argument l 5Z 0Z 1Z || Plain.bad_argument l 6Z 0Z 1Z || Plain.bad_argument l 7Z 0Z 1Z)} = Slopes_plain.slopes_argument_def l
let (slopes_range_is @ total) (l : Word_spec.word list) : {ok : unit | Slopes_plain.slopes_range l === (Grid_plain.bad_areas l 8Z 2Z 1Z 34Z || Grid_plain.bad_in_watersheds l 10Z 2Z 16Z 34Z (Plain.number_at l 2Z) 0Z 1_000_000Z)} = Slopes_plain.slopes_range_def l
let (slopes_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Slopes_plain.slopes_says l a === (Grid_plain.shows a 1Z (Slopes_plain.slopes_items l))} = Slopes_plain.slopes_says_def l a
let (spells_size_is @ total) (l : Word_spec.word list) : {ok : unit | Spells_plain.spells_size l === (Grid_plain.watershed_size l 1Z 3Z)} = Spells_plain.spells_size_def l
let (year_place_is @ total) (p : t) (j : t) : {ok : unit | Spells_plain.year_place p j === (p + 2Z + 6Z * (j - 1Z))} = Spells_plain.year_place_def p j
let (weeks_gap_is @ total) (l : Word_spec.word list) (q : t) : {ok : unit | Spells_plain.weeks_gap l q === (Plain.or_else (Plain.why l q) (Plain.why l (q + 2Z)))} = Spells_plain.weeks_gap_def l q
let (is_drought_is @ total) (l : Word_spec.word list) (q : t) (above : t) : {ok : unit | Spells_plain.is_drought l q above === (let spare = Plain.number_at l (q + 2Z) + Plain.number_at l q - Plain.number_at l 6Z in if above = 1Z then 1Z <= spare else 0Z <= spare)} = Spells_plain.is_drought_def l q above
let (drought_years_is @ total) (l : Word_spec.word list) (q : t) (n : t) : {ok : unit | Spells_plain.drought_years l q n === (if n <= 0Z then [] else { Marked_plain.lack_ = Spells_plain.weeks_gap l q; marked = Spells_plain.is_drought l q (Plain.number_at l 7Z); area = 1Z } :: Spells_plain.drought_years l (q + 6Z) (n - 1Z))} = Spells_plain.drought_years_def l q n
let (droughts_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.droughts l p === (Spells_plain.drought_years l (p + 2Z) (Plain.number_at l 3Z))} = Spells_plain.droughts_def l p
let (droughts_reason_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.droughts_reason l p === (Marked_plain.parts_reason (Plain.number_at l 4Z) (Spells_plain.droughts l p))} = Spells_plain.droughts_reason_def l p
let (dry_spells_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.dry_spells l p === ({ Rows_plain.x = p + 6Z; x_step = 6Z; y = -1Z; y_step = 0Z; n = Plain.number_at l 3Z })} = Spells_plain.dry_spells_def l p
let (spells_reason_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.spells_reason l p === (Rows_plain.row_why l (Spells_plain.dry_spells l p) (Plain.number_at l 4Z))} = Spells_plain.spells_reason_def l p
let (spells_sum_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.spells_sum l p === (Rows_plain.worths l (Spells_plain.dry_spells l p) 1Z)} = Spells_plain.spells_sum_def l p
let (spells_years_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.spells_years l p === (Rows_plain.used_from l (Spells_plain.dry_spells l p) 1Z)} = Spells_plain.spells_years_def l p
let (is_frequent__is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.is_frequent_ l p === ({ Marked_plain.open_ = Spells_plain.droughts_reason l p; met = Plain.number_at l 9Z <= Marked_plain.marked_area (Spells_plain.droughts l p) })} = Spells_plain.is_frequent__def l p
let (is_long_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.is_long l p === ({ Marked_plain.open_ = Spells_plain.spells_reason l p; met = Plain.number_at l 10Z * Spells_plain.spells_years l p <= Spells_plain.spells_sum l p })} = Spells_plain.is_long_def l p
let (two_reason_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.two_reason l p === (Marked_plain.both_reason (Plain.number_at l 5Z) (Spells_plain.is_frequent_ l p) (Spells_plain.is_long l p))} = Spells_plain.two_reason_def l p
let (has_two_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.has_two l p === (Marked_plain.both_hold (Spells_plain.is_frequent_ l p) (Spells_plain.is_long l p))} = Spells_plain.has_two_def l p
let (any_reason_is @ total) (unknown : t) (c : Marked_plain.condition) (d : Marked_plain.condition) : {ok : unit | Spells_plain.any_reason unknown c d === (if unknown = 1Z || Marked_plain.is_true c || Marked_plain.is_true d then 0Z else Plain.or_else c.open_ d.open_)} = Spells_plain.any_reason_def unknown c d
let (one_reason_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.one_reason l p === (Spells_plain.any_reason (Plain.number_at l 5Z) (Spells_plain.is_frequent_ l p) (Spells_plain.is_long l p))} = Spells_plain.one_reason_def l p
let (has_one_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.has_one l p === (Marked_plain.is_true (Spells_plain.is_frequent_ l p) || Marked_plain.is_true (Spells_plain.is_long l p))} = Spells_plain.has_one_def l p
let (two_parts_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Spells_plain.two_parts l p n === (if n <= 0Z then [] else { Marked_plain.lack_ = Plain.or_else (Spells_plain.two_reason l p) (Plain.why l p); marked = Spells_plain.has_two l p; area = Plain.number_at l p } :: Spells_plain.two_parts l (p + Spells_plain.spells_size l) (n - 1Z))} = Spells_plain.two_parts_def l p n
let (is_out_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Spells_plain.is_out l p === (Plain.number_at l 11Z = 1Z && Spells_plain.one_reason l p = 0Z && not (Spells_plain.has_one l p))} = Spells_plain.is_out_def l p
let (year_lack_is @ total) (l : Word_spec.word list) (p : t) (j : t) : {ok : unit | Spells_plain.year_lack l p j === (Plain.or_else (if Plain.number_at l 11Z = 1Z then Spells_plain.one_reason l p else 0Z) (Plain.or_else (Spells_plain.weeks_gap l (Spells_plain.year_place p j)) (Plain.why l p)))} = Spells_plain.year_lack_def l p j
let (year_parts_is @ total) (l : Word_spec.word list) (j : t) (p : t) (n : t) : {ok : unit | Spells_plain.year_parts l j p n === (if n <= 0Z then []
      else
      let rest = Spells_plain.year_parts l j (p + Spells_plain.spells_size l) (n - 1Z) in
      if Spells_plain.is_out l p then rest else { Marked_plain.lack_ = Spells_plain.year_lack l p j; marked = Spells_plain.is_drought l (Spells_plain.year_place p j) (Plain.number_at l 8Z); area = Plain.number_at l p } :: rest)} = Spells_plain.year_parts_def l j p n
let (in_year__is @ total) (l : Word_spec.word list) (j : t) : {ok : unit | Spells_plain.in_year_ l j === (Spells_plain.year_parts l j 12Z (Plain.number_at l 2Z))} = Spells_plain.in_year__def l j
let (year_item_is @ total) (l : Word_spec.word list) (j : t) : {ok : unit | Spells_plain.year_item l j === (let m = Spells_plain.in_year_ l j in Grid_plain.Figure (Plain.or_else (Marked_plain.parts_reason (Plain.number_at l 4Z) m) (Plain.no_answer_if (Marked_plain.used_area m <= 0Z)), 1_000_000Z * Marked_plain.marked_area m, Marked_plain.used_area m))} = Spells_plain.year_item_def l j
let (share_items_is @ total) (l : Word_spec.word list) (j : t) (rest : Grid_plain.item list) : {ok : unit | Spells_plain.share_items l j rest === (if Plain.number_at l 3Z < j then rest else Spells_plain.year_item l j :: Spells_plain.share_items l (j + 1Z) rest)} = Spells_plain.share_items_def l j rest
let (count_items_is @ total) (l : Word_spec.word list) (j : t) (rest : Grid_plain.item list) : {ok : unit | Spells_plain.count_items l j rest === (if Plain.number_at l 3Z < j then rest else Grid_plain.Number (Marked_plain.used_parts (Spells_plain.in_year_ l j)) :: Spells_plain.count_items l (j + 1Z) rest)} = Spells_plain.count_items_def l j rest
let (sign_items_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Spells_plain.sign_items l p n === (if n <= 0Z then []
      else
      Grid_plain.Figure (Spells_plain.two_reason l p, Plain.flag (Spells_plain.has_two l p), 1Z) :: Grid_plain.Figure (Spells_plain.one_reason l p, Plain.flag (Spells_plain.has_one l p), 1Z) :: Grid_plain.Figure (Spells_plain.droughts_reason l p, Marked_plain.marked_area (Spells_plain.droughts l p), 1Z) :: Grid_plain.Number (Marked_plain.used_parts (Spells_plain.droughts l p))
      :: Grid_plain.Figure (Spells_plain.spells_reason l p, Spells_plain.spells_sum l p, 1Z) :: Grid_plain.Figure (Spells_plain.spells_reason l p, Spells_plain.spells_years l p, 1Z) :: Spells_plain.sign_items l (p + Spells_plain.spells_size l) (n - 1Z))} = Spells_plain.sign_items_def l p n
let (spells_items_is @ total) (l : Word_spec.word list) : {ok : unit | Spells_plain.spells_items l === (Marked_plain.marked_items (Plain.number_at l 4Z) (Spells_plain.two_parts l 12Z (Plain.number_at l 2Z)) (Spells_plain.share_items l 1Z (Spells_plain.count_items l 1Z (Spells_plain.sign_items l 12Z (Plain.number_at l 2Z)))))} = Spells_plain.spells_items_def l
let (spells_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Spells_plain.spells_argument l === (Plain.bad_argument l 4Z 0Z 1Z || Plain.bad_argument l 5Z 0Z 1Z || Plain.bad_argument l 6Z 0Z 100Z || Plain.bad_argument l 7Z 0Z 1Z || Plain.bad_argument l 8Z 0Z 1Z || Plain.bad_argument l 9Z 0Z 100Z
      || Plain.bad_argument l 10Z 0Z 100_000_000_000_000Z || Plain.bad_argument l 11Z 0Z 1Z)} = Spells_plain.spells_argument_def l
let (spells_range_is @ total) (l : Word_spec.word list) : {ok : unit | Spells_plain.spells_range l === (let size = Spells_plain.spells_size l in let w = Plain.number_at l 2Z in let y = Plain.number_at l 3Z in
      Grid_plain.bad_areas l 12Z 2Z 1Z size || Grid_plain.bad_in_watersheds l 14Z 6Z y size w 0Z 100Z || Grid_plain.bad_in_watersheds l 16Z 6Z y size w 0Z 100Z || Grid_plain.bad_areas l 18Z 6Z y size)} = Spells_plain.spells_range_def l
let (spells_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Spells_plain.spells_says l a === (Grid_plain.shows a 1Z (Spells_plain.spells_items l))} = Spells_plain.spells_says_def l a
let (fish_size_is @ total) (l : Word_spec.word list) : {ok : unit | Fish_plain.fish_size l === (Grid_plain.watershed_size l 1Z 3Z)} = Fish_plain.fish_size_def l
let (season_in_whole_is @ total) (l : Word_spec.word list) (p : t) (season : t) : {ok : unit | Fish_plain.season_in_whole l p season === ({ Rows_plain.x = p + 2Z * season; x_step = 6Z; y = p + 6Z; y_step = 6Z; n = Plain.number_at l 3Z })} = Fish_plain.season_in_whole_def l p season
let (whole_water_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Fish_plain.whole_water l p === ({ Rows_plain.x = p + 6Z; x_step = 6Z; y = -1Z; y_step = 0Z; n = Plain.number_at l 3Z })} = Fish_plain.whole_water_def l p
let (water_years_is @ total) (l : Word_spec.word list) (p : t) (season : t) : {ok : unit | Fish_plain.water_years l p season === (let r = Fish_plain.season_in_whole l p season in if Plain.number_at l 9Z = 1Z then Rows_plain.used_from l r 1Z else Rows_plain.quotient_count l r 1Z)} = Fish_plain.water_years_def l p season
let (water_top_is @ total) (l : Word_spec.word list) (p : t) (season : t) : {ok : unit | Fish_plain.water_top l p season === (let r = Fish_plain.season_in_whole l p season in Rows_plain.quotient_total l r (Rows_plain.shared l r 1Z) 1Z)} = Fish_plain.water_top_def l p season
let (water_under_is @ total) (l : Word_spec.word list) (p : t) (season : t) : {ok : unit | Fish_plain.water_under l p season === (Fish_plain.water_years l p season * Rows_plain.shared l (Fish_plain.season_in_whole l p season) 1Z)} = Fish_plain.water_under_def l p season
let (water_reason_is @ total) (l : Word_spec.word list) (p : t) (season : t) : {ok : unit | Fish_plain.water_reason l p season === (Plain.or_else (Rows_plain.row_why l (Fish_plain.season_in_whole l p season) (Plain.number_at l 4Z)) (Plain.no_answer_if (Fish_plain.water_years l p season = 0Z)))} = Fish_plain.water_reason_def l p season
let (water_trend_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Fish_plain.water_trend l p === (Rows_plain.trend l (Fish_plain.whole_water l p) 1Z (Plain.number_at l 6Z))} = Fish_plain.water_trend_def l p
let (trend_reason_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Fish_plain.trend_reason l p === (Rows_plain.trend_why l (Fish_plain.whole_water l p) 1Z (Plain.number_at l 4Z))} = Fish_plain.trend_reason_def l p
let (is_much_is @ total) (l : Word_spec.word list) (p : t) (season : t) : {ok : unit | Fish_plain.is_much l p season === ({ Marked_plain.open_ = Fish_plain.water_reason l p season; met = Plain.number_at l 7Z * Fish_plain.water_under l p season < Fish_plain.water_top l p season * Plain.number_at l 8Z })} = Fish_plain.is_much_def l p season
let (is_steady_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Fish_plain.is_steady l p === ({ Marked_plain.open_ = Fish_plain.trend_reason l p; met = Fish_plain.water_trend l p <> -1Z })} = Fish_plain.is_steady_def l p
let (fish_reason_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Fish_plain.fish_reason l p === (if Plain.number_at l 5Z = 1Z then 0Z else Plain.or_else (Fish_plain.is_much l p 1Z).open_ (Plain.or_else (Fish_plain.is_much l p 2Z).open_ (Fish_plain.is_steady l p).open_))} = Fish_plain.fish_reason_def l p
let (fish_score_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Fish_plain.fish_score l p === (100Z - (if Marked_plain.is_true (Fish_plain.is_much l p 1Z) then 0Z else 34Z) - (if Marked_plain.is_true (Fish_plain.is_much l p 2Z) then 0Z else 33Z) - (if Marked_plain.is_true (Fish_plain.is_steady l p) then 0Z else 33Z))} = Fish_plain.fish_score_def l p
let (is_good_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Fish_plain.is_good l p === (Marked_plain.is_true (Fish_plain.is_much l p 1Z) && Marked_plain.is_true (Fish_plain.is_much l p 2Z) && Marked_plain.is_true (Fish_plain.is_steady l p))} = Fish_plain.is_good_def l p
let (good_parts_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Fish_plain.good_parts l p n === (if n <= 0Z then [] else { Marked_plain.lack_ = Plain.or_else (Fish_plain.fish_reason l p) (Plain.why l p); marked = Fish_plain.is_good l p; area = Plain.number_at l p } :: Fish_plain.good_parts l (p + Fish_plain.fish_size l) (n - 1Z))} = Fish_plain.good_parts_def l p n
let (score_items_is @ total) (l : Word_spec.word list) (p : t) (n : t) (rest : Grid_plain.item list) : {ok : unit | Fish_plain.score_items l p n rest === (if n <= 0Z then rest else Grid_plain.Figure (Fish_plain.fish_reason l p, Fish_plain.fish_score l p, 1Z) :: Grid_plain.Figure (Fish_plain.fish_reason l p, Plain.flag (Fish_plain.is_good l p), 1Z) :: Fish_plain.score_items l (p + Fish_plain.fish_size l) (n - 1Z) rest)} = Fish_plain.score_items_def l p n rest
let (water_items_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Fish_plain.water_items l p n === (if n <= 0Z then []
      else
      Grid_plain.Figure (Fish_plain.water_reason l p 1Z, 1_000_000Z * Fish_plain.water_top l p 1Z, Fish_plain.water_under l p 1Z) :: Grid_plain.Figure (Fish_plain.water_reason l p 2Z, 1_000_000Z * Fish_plain.water_top l p 2Z, Fish_plain.water_under l p 2Z)
      :: Grid_plain.Figure (Fish_plain.trend_reason l p, Fish_plain.water_trend l p, 1Z) :: Fish_plain.water_items l (p + Fish_plain.fish_size l) (n - 1Z))} = Fish_plain.water_items_def l p n
let (fish_items_is @ total) (l : Word_spec.word list) : {ok : unit | Fish_plain.fish_items l === (let w = Plain.number_at l 2Z in let m = Fish_plain.good_parts l 10Z w in let r = Marked_plain.parts_reason (Plain.number_at l 4Z) m in
      Grid_plain.Figure (Plain.or_else r (Plain.no_answer_if (Marked_plain.used_area m <= 0Z)), 1_000_000Z * Marked_plain.marked_area m, Marked_plain.used_area m) :: Grid_plain.Figure (r, Marked_plain.marked_area m, 1Z) :: Fish_plain.score_items l 10Z w (Grid_plain.Number (Marked_plain.used_parts m) :: Fish_plain.water_items l 10Z w))} = Fish_plain.fish_items_def l
let (fish_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Fish_plain.fish_argument l === (Plain.bad_argument l 4Z 0Z 1Z || Plain.bad_argument l 5Z 0Z 1Z || Plain.bad_argument l 6Z 0Z 1_000_000_000Z || Plain.bad_argument l 7Z 0Z (Plain.number_at l 8Z) || Plain.bad_argument l 8Z 1Z 1_000Z || Plain.bad_argument l 9Z 0Z 1Z)} = Fish_plain.fish_argument_def l
let (fish_range_is @ total) (l : Word_spec.word list) : {ok : unit | Fish_plain.fish_range l === (let size = Fish_plain.fish_size l in let y = Plain.number_at l 3Z in Grid_plain.bad_areas l 10Z 2Z 1Z size || Grid_plain.bad_areas l 12Z 6Z y size || Grid_plain.bad_areas l 14Z 6Z y size || Grid_plain.bad_areas l 16Z 6Z y size)} = Fish_plain.fish_range_def l
let (fish_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Fish_plain.fish_says l a === (Grid_plain.shows a 1Z (Fish_plain.fish_items l))} = Fish_plain.fish_says_def l a
let (right_in_is @ total) (section : t) (entry : t) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right_in section entry l a === (if section = 2Z && entry = 299Z then Plain.settled (Grid_plain.grid_question l 8Z 17Z 0Z) (Slopes_plain.slopes_argument l) (Grid_plain.once_size l) (Slopes_plain.slopes_range l) (Slopes_plain.slopes_says l a) a
      else if section = 3Z && entry = 317Z then Plain.settled (Grid_plain.grid_question l 12Z 1Z 3Z) (Spells_plain.spells_argument l) (Grid_plain.yearly_size l) (Spells_plain.spells_range l) (Spells_plain.spells_says l a) a
      else if section = 4Z && entry = 320Z then Plain.settled (Grid_plain.grid_question l 10Z 1Z 3Z) (Fish_plain.fish_argument l) (Grid_plain.yearly_size l) (Fish_plain.fish_range l) (Fish_plain.fish_says l a) a
      else Plain.alone a 2Z)} = Rule_plain.right_in_def section entry l a
let (right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (if Plain.is_number l 0Z && Plain.is_number l 1Z then Rule_plain.right_in (Plain.number_at l 0Z) (Plain.number_at l 1Z) l a else Plain.alone a 2Z)} = Rule_plain.right_def l a
let (lies_is @ total) (a : t option list) (o : t) (low : t) (high : t) : {ok : unit | Figure_plain.lies a o low high === (match Plain.out a o with Some v -> low <= v && v <= high | None -> true)} = Figure_plain.lies_def a o low high
let (brings_is @ total) (a : t option list) (o : t) (q : t) : {ok : unit | Figure_plain.brings a o q === (match Plain.out a o with Some v -> if v = 1Z then Plain.gives a q 1Z else true | None -> true)} = Figure_plain.brings_def a o q
let (marks_it_is @ total) (a : t option list) (o : t) (v : t) (q : t) : {ok : unit | Figure_plain.marks_it a o v q === (match Plain.out a o, Plain.out a q with Some s, Some g -> (if s = v then g = 1Z else g = 0Z) | None, None -> true | _ -> false)} = Figure_plain.marks_it_def a o v q
let (known_land_is @ total) (l : Word_spec.word list) (p : t) (size : t) (n : t) : {ok : unit | Figure_plain.known_land l p size n === (if n <= 0Z then 0Z else Figure_plain.known_land l (p + size) size (n - 1Z) + (if Plain.why l p = 0Z then Plain.number_at l p else 0Z))} = Figure_plain.known_land_def l p size n
let (shares_lie_is @ total) (l : Word_spec.word list) (side : t) (k : t) (p : t) (n : t) (low : t) (high : t) : {ok : unit | Figure_plain.shares_lie l side k p n low high === (n <= 0Z || ((Slopes_plain.use_lack l p side k <> 0Z || (low <= Slopes_plain.use_share l p side k && Slopes_plain.use_share l p side k <= high)) && Figure_plain.shares_lie l side k (p + 34Z) (n - 1Z) low high))} = Figure_plain.shares_lie_def l side k p n low high
let (is_known_is @ total) (l : Word_spec.word list) (q : t) : {ok : unit | Figure_plain.is_known l q === (Plain.number_at l (q + 1Z) = 0Z)} = Figure_plain.is_known_def l q
let (is_taken_is @ total) (l : Word_spec.word list) (q : t) : {ok : unit | Figure_plain.is_taken l q === (Figure_plain.is_known l q || (Plain.number_at l 5Z = 1Z && Plain.number_at l (q + 1Z) = 2Z))} = Figure_plain.is_taken_def l q
let (amount_at_is @ total) (l : Word_spec.word list) (q : t) : {ok : unit | Figure_plain.amount_at l q === (if Figure_plain.is_known l q then Plain.number_at l q else 0Z)} = Figure_plain.amount_at_def l q
let (counts_is @ total) (l : Word_spec.word list) (side : t) (k : t) (p : t) : {ok : unit | Figure_plain.counts l side k p === (Figure_plain.is_known l p && (Plain.number_at l 7Z = 1Z || (Figure_plain.is_known l (p + 2Z) && Figure_plain.is_known l (p + 4Z)))
      && (if k <> 4Z then Figure_plain.is_taken l (p + 4Z + 2Z * k + 14Z * side)
      else let q = p + 12Z + 14Z * side in Figure_plain.is_taken l q && (Figure_plain.is_taken l (q + 2Z) || (side <> 0Z && Plain.number_at l 6Z <> 0Z)) && Figure_plain.is_taken l (q + 4Z) && Figure_plain.is_taken l (q + 6Z)))} = Figure_plain.counts_def l side k p
let (share_here_is @ total) (l : Word_spec.word list) (side : t) (k : t) (p : t) : {ok : unit | Figure_plain.share_here l side k p === (if k <> 4Z then Figure_plain.amount_at l (p + 4Z + 2Z * k + 14Z * side)
      else let q = p + 12Z + 14Z * side in Figure_plain.amount_at l q + (if side <> 0Z && Plain.number_at l 6Z <> 0Z then 0Z else Figure_plain.amount_at l (q + 2Z)) + Figure_plain.amount_at l (q + 4Z) + Figure_plain.amount_at l (q + 6Z))} = Figure_plain.share_here_def l side k p
let (counted_is @ total) (l : Word_spec.word list) (side : t) (k : t) (p : t) (n : t) : {ok : unit | Figure_plain.counted l side k p n === (if n <= 0Z then 0Z else Figure_plain.counted l side k (p + 34Z) (n - 1Z) + (if Figure_plain.counts l side k p then 1Z else 0Z))} = Figure_plain.counted_def l side k p n
let (land_sum_is @ total) (l : Word_spec.word list) (side : t) (k : t) (p : t) (n : t) (shared : bool) : {ok : unit | Figure_plain.land_sum l side k p n shared === (if n <= 0Z then 0Z else Figure_plain.land_sum l side k (p + 34Z) (n - 1Z) shared
      + (if Figure_plain.counts l side k p then Plain.number_at l p * (if Plain.number_at l 7Z = 1Z then 1Z else Plain.number_at l (p + 2Z) + Plain.number_at l (p + 4Z)) * (if shared then Figure_plain.share_here l side k p else 1Z) else 0Z))} = Figure_plain.land_sum_def l side k p n shared
END
# A law for inputs that do not exist says nothing. Here are inputs of any size for each condition that a law above has.
cat > build/report_chains/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }

END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat report_chains/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp report_chains/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp report_chains/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Question_spec.reply is the one name of the definition that they use without one: [right_values] and [no_other_values] hold it.
told="Question_spec.reply"
"$python" -I -B $native/watershed_texts/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml rows_plain.ml grid_plain.ml marked_plain.ml slopes_plain.ml spells_plain.ml fish_plain.ml rule_plain.ml figure_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml -- $told
# said.txt is what the compiler reads in the statements of contract.ml, with the types and words that they reach. It was read, and has to stay as it is.
# program.ml is among the files with statements, as run.ml asks `Program.next` for each line: its type says what that gives.
"$python" -I -B $native/said.py $native/report_chains/said.txt "${own[@]}" "${shared[@]}" -- contract.ml premises.ml program.ml -- words.ml letters.ml -- $told -- Bigint Iarray Iarray.Refined Int.Refined Vox_iarray Vox_string_view -- contract.ml program.ml
# Which lines only join finished steps: each function has to be in glue.txt.
"$python" -I -B -X pycache_prefix=$out/none $native/report_chains/glue.py
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only what stands in front of text_laws in order.txt is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o report_chains
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/report_chains/$t.py $out/report_chains; done
# A few questions against the program that another author wrote from the words of the rule.
if [ -e $native/report_chains/against_reference.py ] && [ -d $native/../reference/report_chains ]; then "$python" -I -B -X pycache_prefix=$out/none $native/report_chains/against_reference.py 4 200
else echo "no program of another author was compared"; fi
finish
