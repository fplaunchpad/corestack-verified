#!/bin/bash -p
# Checks everything, links the runner to native/build/village_chains/village_chains, and tests it. order.txt has the files in their order: vox/ is
# the array library of Vox, zones/ is native/zones, village_texts/ is native/village_texts, whose files are used as they are there, and the others are in this folder.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/village_chains; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec village_texts/cell_spec village_texts/words_spec village_texts/rule_spec village_texts/question_spec village_texts/text_spec village_texts/tree village_texts/sort village_texts/rank_laws village_texts/index village_texts/scan village_texts/writing village_texts/program village_texts/text_laws village_texts/plain village_texts/plain_texts village_texts/plain_answers village_texts/place_laws village_texts/calendar_laws village_texts/name_laws village_texts/stamp_laws village_texts/refusal_laws village_texts/cell_laws village_texts/line_laws village_texts/season_laws village_texts/village_laws village_texts/mark_laws village_texts/group_laws village_texts/share_laws village_texts/count_laws village_texts/answer_laws village_texts/whole_laws village_texts/unique_laws village_texts/same_laws ask_spec works_spec reach_spec homes_spec marked_spec chain_spec quick_homes quick_marked chain_index chain_text chain_program ask_plain works_plain reach_plain homes_plain marked_plain chain_plain ask_laws works_laws reach_laws homes_laws marked_laws chain_laws one_laws figure_plain figure_laws chain_whole"
[ "$(tr '\n' ' ' < village_chains/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py, said.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run here,
# and is held in the same way. marks.py is that of native/watershed_texts.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
63381d2231e9ce164bbe4b1d5253c366e2fecd8f6e60c018905ccdbced79a369 said.py
d95d314e75955932588d3b390a8f2c4a4d6f8a10a153f80e5f0ee58c178011da watershed_texts/marks.py
c39bc1262706b4bfcc3b81697056ba5ac24d0ea2b8911f5e796cb5498d2e662f village_chains/model.py
c1656c9bb9beebfb6d4c8ba6290bb2ee1e81a41c2b4306a5bd3dd882295b295d village_chains/examples.py
2b6c294cda4eb5621300c0c33a0e34f091edff9bd23b549ab02c5c4257558086 village_chains/effects.py
e494c9dbe00034af58b8c26f2d8bd125197968e94da6c4cf2d814c7bd00db39a village_chains/runner_test.py
6e8a6398b53b37f0bc587ca212584035c62d28eb355e7c3aeeb39a57b9368f09 village_chains/breaks.py
END
# against_reference.py asks a program that another author wrote from the words of the rule. It may be missing; when it is here, it has this checksum.
reference=2cacc0817b70a6505e62da340b0068600d87712eb7dc22fc88857052a3b00d65
if [ -e village_chains/against_reference.py ] || [ -L village_chains/against_reference.py ]; then
  sum=$(shasum -a 256 village_chains/against_reference.py | cut -d ' ' -f 1); [ "$sum" = "$reference" ] && [ ! -L village_chains/against_reference.py ] || { echo "village_chains/against_reference.py is another one: $sum"; exit 1; }; fi
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/village_chains/'; grep -E '^(zones|village_texts)/' village_chains/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / village_chains/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples model runner_test; do echo $m.py; done; echo build.sh; echo glue.txt; echo order.txt; echo said.txt; echo README.md; echo __pycache__)
strange=$(ls -A village_chains | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in village_chains village_texts watershed_texts zones areas trusted.py said.py watershed_texts/marks.py village_texts/build.sh $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#village_chains/#' village_chains/order.txt) village_chains/run.ml village_chains/said.txt village_chains/{model,examples,effects,runner_test,breaks}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
twice=$(sed 's#.*/##' village_chains/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat village_chains/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / village_chains/order.txt) run; do f=village_chains/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|class|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' village_chains/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml. It is that of native/village_texts but for its name and the name of the step that it asks for, and breaks.py of that folder plants
# the mistakes in it.
sed 's/Program\.next s p/Chain_program.next_line s p/; s/village_texts/village_chains/g' village_texts/run.ml | cmp - village_chains/run.ml || { echo "run.ml is not that of native/village_texts"; exit 1; }
# The files that come from native/village_texts are used as they are there: these are the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of another folder has changed: $file $sum"; exit 1; }; done <<END
143ebf8b04340f68501b67f59147b060b4c5b7eb6a5c95296e3d39425dc2b955 village_texts/cell_spec.ml
ba338b13b09178a2297490b549b3d8dca4864ab25dd7814a09ce4eb84376ae26 village_texts/words_spec.ml
9d06e7e3f4ef73508d17d1f324861927a886f3529516dc6c51752bc345dd659c village_texts/rule_spec.ml
d71a9ad4800a6d8f5394e90522e6a3c9af2adb3c215e16e13e71289fc9f051c6 village_texts/question_spec.ml
51e5d2922c0f36ea753a69f54038261f187f48ad723bfead27d1f43571255343 village_texts/text_spec.ml
b8372aef35ccc1f6426034adf4746a44b1fcaadc614b99961a1052e2a275b219 village_texts/tree.ml
e7fe882fcb3b71749c1a70fc6e2f880b2719b5acdd3080c4b996633a8d3a4386 village_texts/sort.ml
0f71b06542e7dc74a8bbee64a9d49f7ae29dc4257f8d8626b0b42e852cfe1ed3 village_texts/rank_laws.ml
5006b323e0dd2f734482e0e73f644d715641b232806de05d4ef1e2c60995b845 village_texts/index.ml
c212943e07c1bb5c75e75bb39125f624725d48eb25bb502d2ec59a2020031f60 village_texts/scan.ml
0bef97c384096f1bcc07a8091c5af7ed571ea8a525201f813755df377f4f75dc village_texts/writing.ml
327fa7f3c969b0e27c44ae2abd2b08d28557bd928fc4fadc5887df9bd6ff8747 village_texts/program.ml
b20be76868bfa3a22efbe599eab047080e16eafcba25db69eb8e6851edf631c6 village_texts/text_laws.ml
be608014619dab6473a0c6605bd2094e3feac27ce517216306028a5a475e52fe village_texts/plain.ml
c3cc8676eb01b3be7afb078fd918ab078fc781c36218ba13241b1299b5c39422 village_texts/plain_texts.ml
5d6bd481a40d1b313a4e6a3f9e9ec3d7460b148fa1639315d9e78ed7e4069921 village_texts/plain_answers.ml
e3eca904296db286b8a87304c74360877e78a410fb276a44623770dad0ee3f97 village_texts/place_laws.ml
c9aea0c75d4cf9229bd1e0901bebb87d3eaffba05e48590527eea91fbc636888 village_texts/calendar_laws.ml
31cc6c63f76be702363ab7ff49732f1d52481010bbe93177fd2961bca815480b village_texts/name_laws.ml
4ecc5550ecce19a35fbebe4fe164dd5f8fe6c3e5555ceb6c5bc70cb9c35a536a village_texts/stamp_laws.ml
40b1c919345e08beb570ed69a6a69fbd46b00af07b62e6cc0bb4a84853599469 village_texts/refusal_laws.ml
c0bd5fc028aafe59f718c58a0bdade739d5b110fd1f73b7e4bba7a3cdd76f65b village_texts/cell_laws.ml
6f5b12d57af54d300397838d93fcc940fcc0ab4c0945def218ebba0a38f0630b village_texts/line_laws.ml
4562fec03930aac730561fd2f4f5906d27ff796a43d27695888dbc81223c8d2e village_texts/season_laws.ml
2a4b714643999e281d5e2fac00fc9a64b554ef641b03b0d4f076ac1b75c66237 village_texts/village_laws.ml
a8259ae1195473b367b56b8928908499204c12ccbc2b7f0b4aa46a2a8d5aa12a village_texts/mark_laws.ml
9f3ca012d84c402333822fc049af93488c2ab01f03220821b1becca1d8dae3a8 village_texts/group_laws.ml
8790fb3758c83b7eb43d80ba85210b2d876a80b24a2ed6dca2f9dc847f10eae4 village_texts/share_laws.ml
e3b01a8eaf1b4dfdce09aa6f5534ef56a3e9eeb4840b5167bd3a87c2cf926476 village_texts/count_laws.ml
6b1ed44c2040c8d34d0ed0ed04a4c244363cc8f418e3253e212b2678a5c26de0 village_texts/answer_laws.ml
5a6f7c55a35fd6e7c82b16487f444533937a44540adf43c8ffbf296b5d245dcc village_texts/whole_laws.ml
4eb97f823da61ff79015ce8dee080a0d6ee2356840c52a87ec92452bb45ecc2c village_texts/unique_laws.ml
3fef942e9d69dcf40dc26c50b91497847307df07f7cd6bdb89a5399cfa78917d village_texts/same_laws.ml
17a3bf521c103526773b609b5a80ed9d10d98a347debd5844a0d8c787e61eef0 village_texts/run.ml
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' village_chains/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws that a reader of the
# figures expects. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/village_chains/contract.ml <<'END'
(* The types of the statements below. Each value of them is one of these, and each can be made of any parts: a text is a list of whole numbers of the machine, an
   input is a string of the machine, a word is a number, the mark or neither, and a place is a number. *)
let (text_of @ total) (l : int list) : Text_spec.text = l
let (parts_of_text @ total) (t : Text_spec.text) : int list = t
let (characters_of @ total) (b : char iarray) : Text_spec.characters = b
let (word_of @ total) (v : Bigint.t option) : Question_spec.word = v
let (parts_of_word @ total) (w : Question_spec.word) : Bigint.t option = w
let (place_of @ total) (i : int) : Program.place @ unique = { Program.from = i }

(* The lines that the program gives, one after the other from a place on until there is none. *)
let rec (given @ total) (s : string) (p : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique) :
    {r : Text_spec.text list | r === Chain_text.reply_lines (Text_spec.lines_from (Vox_string_view.contents s) p.Program.from)} =
  match Chain_program.next_line s p with Program.Done -> [] | Program.Line (t, later) -> let more = given s later in t :: more
[@@decreases Stdlib.( - ) (Vox_string_view.length s) p.Program.from]
(* For every input: they are those of the definition, the input can be cut into the lines [l], and one line is given for each of them, which is right by the
   second statement. *)
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in r === Chain_text.given_out b && Text_laws.cut_into b l && Chain_whole.replies_right l r} =
  let r = given s (Program.first s) in
  ghost_ (let e = Chain_whole.all_of_it s in let b = Vox_string_view.contents s in Chain_whole.chain_says_def b (Text_spec.lines_from b 0) e; Chain_text.given_out_def b); r
(* No other lines are right, an input can be cut into lines in one way only, and a line into words. *)
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Chain_whole.replies_right l x}) (y : {y : Text_spec.text list | Chain_whole.replies_right l y}) : {u : unit | x === y} = Chain_whole.one_output l x y
let (no_other_lines @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Same_laws.one_cutting b l m)
let (no_other_words @ total) (t : Text_spec.text) (a : {a : Text_spec.text list | Text_laws.is_cut t a}) (b : {b : Text_spec.text list | Text_laws.is_cut t b}) : {u : unit | a === b} = Same_laws.one_cut t a b
(* The same without any text: the numbers of the answer are right for the words of a line, and no others are. *)
let (right_values @ total) (l : Bigint.t option list) : {u : unit | Chain_plain.right l (Chain_spec.chain_reply l)} = Chain_laws.reply_is_right l
let (no_other_values @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | Chain_plain.right l a}) (b : {b : Bigint.t list | Chain_plain.right l b}) : {u : unit | a === b} = One_laws.one_right l a b
(* What a reader takes for granted of the final figures: [l] is any line and [a] any right answer to it that begins with 0, so that it has figures. *)
let[@def transparent] shown (section : Bigint.t) (l : Bigint.t option list) (a : Bigint.t list) : bool = Plain.number_at l 0Z = section && Chain_plain.right l a && Plain.out a 0Z = 0Z
(* 324, village [i] from 0 on: the score is from 16.5 to 100 percent, both classes are 1, 2 or 3, and not more numbers of works are known than there are. *)
let (village_between @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 5Z l a}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Plain.number_at l 12Z)}) :
    {u : unit | let o = Bigint.( + ) 1Z (Bigint.( * ) 11Z i) in Figure_plain.lies a o 165_000Z 1_000_000Z && Figure_plain.lies a (Bigint.( + ) o 2Z) 1Z 3Z && Figure_plain.lies a (Bigint.( + ) o 5Z) 1Z 3Z && Figure_plain.is_within a (Bigint.( + ) o 10Z) 0Z (Plain.number_at l 10Z)} =
  Figure_laws.village_figures l a i
(* 322: the class of the schools is 1, 2 or 3, and of group [k] not more services are known than it has. *)
let (services_between @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 6Z l a}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Plain.number_at l 7Z)}) (k : {k : Bigint.t | Bigint.( <= ) 1Z k && Bigint.( <= ) k 10Z}) :
    {u : unit | let o = Bigint.( * ) 33Z i in Figure_plain.lies a (Bigint.( + ) 21Z o) 1Z 3Z && Figure_plain.is_within a (Bigint.( + ) (Bigint.( + ) 23Z o) k) 0Z (Reach_plain.classes k)} = Figure_laws.service_figures l a i k
(* 326, group [g]: not more records are known than there are, and the households are at most 10^7 for each known one. *)
let (group_between @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 7Z l a}) (g : {g : Bigint.t | Bigint.( <= ) 1Z g && Bigint.( <= ) g (Plain_answers.all_groups l 8Z (Plain.number_at l 7Z))}) :
    {u : unit | let o = Bigint.( * ) 5Z g in Figure_plain.is_within a o 0Z (Plain.out a (Bigint.( - ) o 3Z)) && Figure_plain.lies a (Bigint.( - ) o 2Z) 0Z (Bigint.( * ) 10_000_000Z (Plain.out a o))} = Figure_laws.group_figures l a g
(* 319: a mark is 0 or 1, for watershed [w] and for village [i] from 0 on, not more marks are known than there are watersheds, and each village is counted once. *)
let (mark_between @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 8Z l a}) (w : {w : Bigint.t | Bigint.( <= ) 1Z w && Bigint.( <= ) w (Plain.number_at l 8Z)}) : {u : unit | Figure_plain.lies a (Bigint.( - ) (Bigint.( * ) 2Z w) 1Z) 0Z 1Z} = Figure_laws.mark_figure l a w
let (asked_between @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 8Z l a}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Plain.number_at l 11Z)}) :
    {u : unit | let o = Bigint.( + ) (Bigint.( + ) 5Z (Bigint.( * ) 2Z (Plain.number_at l 8Z))) (Bigint.( * ) 4Z i) in Figure_plain.lies a o 0Z 1Z && Figure_plain.is_within a (Bigint.( + ) o 2Z) 0Z (Plain.out a (Bigint.( + ) o 3Z))} = Figure_laws.asked_figure l a i
let (counted_once @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 8Z l a}) :
    {u : unit | let o = Bigint.( + ) 1Z (Bigint.( * ) 2Z (Plain.number_at l 8Z)) in Bigint.( + ) (Bigint.( + ) (Plain.out a o) (Plain.out a (Bigint.( + ) o 1Z))) (Plain.out a (Bigint.( + ) o 2Z)) = Plain.number_at l 11Z} = Figure_laws.counts_together l a
(* From here on numbers of any size are compared and added by the signs of the module Bigint of the library. *)
open Bigint
(* Which figures are there. A figure over a list of numbers, of which its answer says how many are known, is there with [skip] exactly when at least one is known,
   and with [strict] exactly when all are, also when the list is empty: then none is. 324: the works of village [i], and with them their class; a score is there
   only when the works are. *)
let (works_there @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 5Z l a}) (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 12Z}) :
    {u : unit | let o = 1Z + 11Z * i in Figure_plain.there_by a (o + 8Z) (Plain.number_at l 2Z) (Plain.number_at l 10Z) (Plain.out a (o + 10Z)) && Plain.out a (o + 6Z) = Plain.out a (o + 9Z) && (Plain.out a (o + 1Z) <> 0Z || Plain.out a (o + 9Z) = 0Z)} = Figure_laws.works_there_by l a i
(* 322: distance [k] of village [i], with [far] for the schools, health and banks and [near] for the others; and the class has the first reason of the first two. *)
let (distance_there @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 6Z l a}) (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 7Z}) (k : {k : Bigint.t | 1Z <= k && k <= 10Z}) :
    {u : unit | let o = 1Z + 33Z * i in Figure_plain.there_by a (o + 2Z * k - 2Z) (Plain.number_at l (if Reach_plain.is_far k then 2Z else 3Z)) (Reach_plain.classes k) (Plain.out a (o + 22Z + k))
      && Plain.out a (o + 21Z) = (if Plain.out a (o + 1Z) <> 0Z then Plain.out a (o + 1Z) else Plain.out a (o + 3Z))} = Figure_laws.distance_there_by l a i k
(* 326: the households of group [g]. *)
let (homes_there @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 7Z l a}) (g : {g : Bigint.t | 1Z <= g && g <= Plain_answers.all_groups l 8Z (Plain.number_at l 7Z)}) :
    {u : unit | Figure_plain.there_by a (5Z * g - 2Z) (Plain.number_at l 2Z) (Plain.out a (5Z * g - 3Z)) (Plain.out a (5Z * g))} = Figure_laws.homes_there_by l a g
(* 319: the mark of village [i]. *)
let (asked_there @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 8Z l a}) (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 11Z}) :
    {u : unit | let o = 5Z + 2Z * Plain.number_at l 8Z + 4Z * i in Figure_plain.there_by a o (Plain.number_at l 5Z) (Plain.out a (o + 3Z)) (Plain.out a (o + 2Z))} = Figure_laws.asked_there_by l a i
(* From here to the laws on who is answered a figure is said in plain comparisons and sums. Of the second statement these laws use only the words on where a table, a
   line and a value stand, which group a record is in, and which list a village is in, so that a limit that is put into any other word of it is refused here.
   324, village [i] from 0 on, whose line begins at place [p]: the score is there exactly when the index of organic farming and the works are, and twice the score is
   that index and 10,000 times the points of the works, or 1 more. *)
let (score_there @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 5Z l a}) (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 12Z}) :
    {u : unit | let p = Figure_plain.line_at l 13Z (4Z + 2Z * Plain.number_at l 10Z) 1Z i in let o = 1Z + 11Z * i in (Plain.out a (o + 1Z) = 0Z) === (Plain.number_at l (p + 3Z) = 0Z && Plain.out a (o + 9Z) = 0Z)
      && (Plain.out a (o + 1Z) <> 0Z || (let both = Plain.number_at l (p + 2Z) + 10_000Z * Plain.out a (o + 7Z) in both <= 2Z * Plain.out a o && 2Z * Plain.out a o <= both + 1Z))} = Figure_laws.score_there l a i
(* 324: works that are there are the sum of the known numbers, and their class goes by the two limits. *)
let (works_by_sum @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 5Z l a}) (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 12Z}) :
    {u : unit | let n = Plain.number_at l in let p = Figure_plain.line_at l 13Z (4Z + 2Z * n 10Z) 1Z i in let o = 1Z + 11Z * i in Plain.out a (o + 9Z) <> 0Z || (let v = Plain.out a (o + 8Z) in v = Figure_plain.cells_sum l (p + 4Z) (n 10Z)
      && Plain.out a (o + 5Z) = (if v < n 7Z then 3Z else if v < n 8Z || (v = n 8Z && n 9Z = 1Z) then 2Z else 1Z))} = Figure_laws.works_by_sum l a i
(* 324 with [strict]: when number [j], from 0 on, is missing and none in front of it is, its reason is that of the works. *)
let (works_first_reason @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 5Z l a && Plain.number_at l 2Z = 0Z}) (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 12Z})
    (j : {j : Bigint.t | let q = Figure_plain.line_at l 13Z (4Z + 2Z * Plain.number_at l 10Z) 1Z i + 4Z in let absent = Plain.number_at l 3Z in 0Z <= j && j < Plain.number_at l 10Z && Figure_plain.none_open l q j absent && Figure_plain.is_open l (q + 2Z * j) absent}) :
    {u : unit | Plain.out a (10Z + 11Z * i) = Plain.number_at l (Figure_plain.line_at l 13Z (4Z + 2Z * Plain.number_at l 10Z) 1Z i + 2Z * j + 5Z)} = Figure_laws.works_first_reason l a i j
(* 322: the class of the schools is there exactly when the first two distances are, and is 1 when both are within their limits, 3 when both are beyond, and else 2. *)
let (class_by_two @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 6Z l a}) (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 7Z}) :
    {u : unit | let o = 1Z + 33Z * i in let e = Plain.out a o in let h = Plain.out a (o + 2Z) in (Plain.out a (o + 21Z) = 0Z) === (Plain.out a (o + 1Z) = 0Z && Plain.out a (o + 3Z) = 0Z)
      && (Plain.out a (o + 21Z) <> 0Z || Plain.out a (o + 20Z) = (if e < Plain.number_at l 4Z && h < Plain.number_at l 5Z then 1Z else if Plain.number_at l 4Z < e && Plain.number_at l 5Z < h then 3Z else 2Z))} = Figure_laws.class_by_two l a i
(* 322: no known distance of the kinds [c] of group [k] is beyond the farthest one that is given, or nearer than the nearest. *)
let (distance_past @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 6Z l a}) (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 7Z}) (k : {k : Bigint.t | 1Z <= k && k <= 10Z && Plain.out a (33Z * i + 2Z * k) = 0Z})
    (c : {c : Bigint.t | Reach_plain.first_class k <= c && c < Reach_plain.first_class k + Reach_plain.classes k && Plain.number_at l (Figure_plain.line_at l 8Z 0Z 1Z i + 2Z * c) = 0Z}) :
    {u : unit | let d = Plain.out a (33Z * i + 2Z * k - 1Z) in let v = Plain.number_at l (Figure_plain.line_at l 8Z 0Z 1Z i + 2Z * c - 1Z) in if k = 1Z || k = 3Z || k = 5Z then v <= d else d <= v} = Figure_laws.distance_past l a i k c
(* 326: households that are there are the sum of the known ones of the records of the group. *)
let (homes_by_sum @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 7Z l a}) (g : {g : Bigint.t | 1Z <= g && g <= Plain_answers.all_groups l 8Z (Plain.number_at l 7Z)}) :
    {u : unit | Plain.out a (5Z * g - 1Z) <> 0Z || Plain.out a (5Z * g - 2Z) = Figure_plain.group_sum l g 8Z (Plain.behind_table l 6Z 0Z 2Z + 2Z) (Plain.number_at l 7Z)} = Figure_laws.homes_by_sum l a g
(* 319 by works: the mark of watershed [w] is there by how many of its F numbers count as known, and then it is whether their sum stands to the limit as [op] says. So
   it depends on nothing but this sum minus the limit. *)
let (mark_by_sum @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 8Z l a && Plain.number_at l 2Z = 1Z}) (w : {w : Bigint.t | 1Z <= w && w <= Plain.number_at l 8Z}) :
    {u : unit | let f = Plain.number_at l 9Z in Figure_plain.there_by a (2Z * w - 1Z) (Plain.number_at l 5Z) f (Figure_plain.values_there l w 0Z f)
      && (Plain.out a (2Z * w) <> 0Z || Plain.out a (2Z * w - 1Z) = (if Figure_plain.compares (Plain.number_at l 3Z) (Figure_plain.values_sum l w 0Z f) (Plain.number_at l 4Z) then 1Z else 0Z))} = Figure_laws.mark_by_sum l a w
(* 319 by villages: when the list of watershed [w] is known, one entry of it, at place [i] of the line, that is 1 or more, of any size, and whose known amount stands to
   the limit as [op] says gives the mark 1, whatever the other entries and [unknown] are. *)
let (one_is_enough @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 8Z l a && Plain.number_at l 2Z = 0Z}) (w : {w : Bigint.t | 1Z <= w && w <= Plain.number_at l 8Z})
    (i : {i : Bigint.t | let v = Figure_plain.list_at l w in let q = Plain.home v + 1Z in let x = Plain.number_at l i in Plain.is_listed v && q < i && i < Plain.behind_bag l q && 1Z <= x && Figure_plain.has_value l x 0Z
      && Figure_plain.compares (Plain.number_at l 3Z) (Figure_plain.value_of l x 0Z) (Plain.number_at l 4Z)}) : {u : unit | Plain.out a (2Z * w - 1Z) = 1Z && Plain.out a (2Z * w) = 0Z} = Figure_laws.one_passes l a w i
(* 319 by villages with [open]: a mark 0 means that the list is known, and that each entry of it that is 1 or more has a known amount, which does not pass. *)
let (zero_is_known @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 8Z l a && Plain.number_at l 2Z = 0Z && Plain.number_at l 6Z = 0Z}) (w : {w : Bigint.t | 1Z <= w && w <= Plain.number_at l 8Z && Plain.out a (2Z * w - 1Z) = 0Z}) :
    {u : unit | Plain.is_listed (Figure_plain.list_at l w)} = Figure_laws.zero_is_known l a w
let (zero_is_each @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 8Z l a && Plain.number_at l 2Z = 0Z && Plain.number_at l 6Z = 0Z}) (w : {w : Bigint.t | 1Z <= w && w <= Plain.number_at l 8Z && Plain.out a (2Z * w - 1Z) = 0Z})
    (i : {i : Bigint.t | let v = Figure_plain.list_at l w in let q = Plain.home v + 1Z in Plain.is_listed v && q < i && i < Plain.behind_bag l q && 1Z <= Plain.number_at l i}) :
    {u : unit | let x = Plain.number_at l i in Figure_plain.has_value l x 0Z && not (Figure_plain.compares (Plain.number_at l 3Z) (Figure_plain.value_of l x 0Z) (Plain.number_at l 4Z))} = Figure_laws.zero_is_each l a w i
(* 319: the numbers n and k of village [i], from 0 on, are how many watersheds have it on a known list, and how many of these have a mark in the same answer that is
   there; and its own mark, when it is there, is 1 exactly when one of them has the mark 1. *)
let (asked_by_votes @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | shown 8Z l a}) (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 11Z}) :
    {u : unit | let o = 5Z + 2Z * Plain.number_at l 8Z + 4Z * i in let x = Plain.number_at l (12Z + i) in Plain.out a (o + 3Z) = Figure_plain.votes l a x 1Z 1Z && Plain.out a (o + 2Z) = Figure_plain.votes l a x 2Z 1Z
      && (Plain.out a (o + 1Z) <> 0Z || Plain.out a o = (if 1Z <= Figure_plain.votes l a x 3Z 1Z then 1Z else 0Z))} = Figure_laws.asked_by_votes l a i
(* Who is answered: a line that is laid out as a question of its entry, has a whole number for each word, and is inside of the ranges that stand here. Then each right
   answer begins with 0, so that it has figures. 324: the arguments, F and the number of villages; at most 1,000 characters in a name; and each cell known and from
   0 to 1,000,000, or M with a reason from 1 to 5. *)
let (works_answered @ total) (l : {l : Bigint.t option list | let n = Plain.number_at l in n 0Z = 5Z && n 1Z = 324Z && Works_plain.works_question l && 0Z <= n 2Z && n 2Z <= 1Z && 0Z <= n 3Z && n 3Z <= 1Z
      && 0Z <= n 4Z && n 4Z <= n 5Z && n 5Z <= 1_000_000_000Z && 0Z <= n 6Z && n 6Z <= 1Z && 0Z <= n 7Z && n 7Z <= n 8Z && n 8Z <= 1_000_000_000Z && 0Z <= n 9Z && n 9Z <= 1Z
      && 1Z <= n 10Z && n 10Z <= 1_000Z && 1Z <= n 12Z && n 12Z <= 100_000Z})
    (whole : (i : Bigint.t) -> {u : unit | not (Plain.odd_at l i)})
    (short : (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 12Z}) -> {u : unit | let g = 4Z + 2Z * Plain.number_at l 10Z in Plain.number_at l (Figure_plain.line_at l 13Z g 1Z i + g) <= 1_000Z})
    (good : (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 12Z}) -> (j : {j : Bigint.t | 0Z <= j && j < Plain.number_at l 10Z + 2Z}) -> {u : unit | Figure_plain.fits l (Figure_plain.line_at l 13Z (4Z + 2Z * Plain.number_at l 10Z) 1Z i + 2Z * j) 0Z 1_000_000Z 1Z 5Z})
    (a : {a : Bigint.t list | Chain_plain.right l a}) : {u : unit | Plain.out a 0Z = 0Z} = Figure_laws.works_answered l (fun i -> whole i) (fun i -> short i) (fun i j -> good i j) a
(* 322: 23 cells for each village, with distances from 0 to 20,015,114,000. *)
let (reach_answered @ total) (l : {l : Bigint.t option list | let n = Plain.number_at l in n 0Z = 6Z && n 1Z = 322Z && Reach_plain.reach_question l && 0Z <= n 2Z && n 2Z <= 1Z && 0Z <= n 3Z && n 3Z <= 1Z
      && 0Z <= n 4Z && n 4Z <= 20_015_114_000Z && 0Z <= n 5Z && n 5Z <= 20_015_114_000Z && 1Z <= n 7Z && n 7Z <= 100_000Z})
    (whole : (i : Bigint.t) -> {u : unit | not (Plain.odd_at l i)})
    (wide : (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 7Z}) -> {u : unit | Plain.number_at l (Figure_plain.line_at l 8Z 0Z 1Z i) = 46Z})
    (good : (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 7Z}) -> (j : {j : Bigint.t | 0Z <= j && j < 23Z}) -> {u : unit | Figure_plain.fits l (Figure_plain.line_at l 8Z 0Z 1Z i + 1Z + 2Z * j) 0Z 20_015_114_000Z 1Z 5Z})
    (a : {a : Bigint.t list | Chain_plain.right l a}) : {u : unit | Plain.out a 0Z = 0Z} = Figure_laws.reach_answered l (fun i -> whole i) (fun i -> wide i) (fun i j -> good i j) a
(* 326: at most 1,000,000 records, 1,000 characters in each of the two names, and 10,000,000 households. *)
let (homes_answered @ total) (l : {l : Bigint.t option list | let n = Plain.number_at l in n 0Z = 7Z && n 1Z = 326Z && Homes_plain.homes_question l && 0Z <= n 2Z && n 2Z <= 1Z && n 7Z <= 1_000_000Z})
    (whole : (i : Bigint.t) -> {u : unit | not (Plain.odd_at l i)})
    (short : (i : {i : Bigint.t | 0Z <= i && i < Plain.number_at l 7Z}) -> {u : unit | let p = Figure_plain.line_at l 8Z 0Z 2Z i in Plain.number_at l p <= 1_000Z && Plain.number_at l (Plain.behind_bag l p) <= 1_000Z})
    (good : (j : {j : Bigint.t | 0Z <= j && j < Plain.number_at l 7Z}) -> {u : unit | Figure_plain.fits l (Homes_plain.cells_at l + 2Z * j) 0Z 10_000_000Z 1Z 5Z})
    (a : {a : Bigint.t list | Chain_plain.right l a}) : {u : unit | Plain.out a 0Z = 0Z} = Figure_laws.homes_answered l (fun i -> whole i) (fun i -> short i) (fun j -> good j) a
(* 319: the arguments, W and F; the villages that are asked for, all different and from 1 to 10^9; the keys of the lists and of the data from 1 on; and each number of
   the data known and in the range of an amount or of a number of works, or M with 4. An entry of a list has no range. *)
let (marked_answered @ total) (l : {l : Bigint.t option list | let n = Plain.number_at l in n 0Z = 8Z && n 1Z = 319Z && Marked_plain.marked_question l && 0Z <= n 2Z && n 2Z <= 1Z && 1Z <= n 3Z && n 3Z <= 6Z
      && -100_000_000_000_000Z <= n 4Z && n 4Z <= 100_000_000_000_000Z && 0Z <= n 5Z && n 5Z <= 1Z && 0Z <= n 6Z && n 6Z <= 1Z && 0Z <= n 7Z && n 7Z <= 1Z && 1Z <= n 8Z && n 8Z <= 100_000Z && 1Z <= n 9Z && n 9Z <= 1_000Z})
    (whole : (i : Bigint.t) -> {u : unit | not (Plain.odd_at l i)})
    (named : (i : {i : Bigint.t | 12Z <= i && i < 12Z + Plain.number_at l 11Z}) -> {u : unit | 1Z <= Plain.number_at l i && Plain.number_at l i <= 1_000_000_000Z})
    (differ : (i : {i : Bigint.t | 12Z <= i && i < 12Z + Plain.number_at l 11Z}) -> (k : {k : Bigint.t | i < k && k < 12Z + Plain.number_at l 11Z}) -> {u : unit | Plain.number_at l i <> Plain.number_at l k})
    (listed : (i : {i : Bigint.t | 0Z <= i && i < Plain.line_count l (Plain.behind_table l 10Z 1Z 0Z)}) -> {u : unit | 1Z <= Plain.number_at l (Figure_plain.line_at l (Plain.behind_table l 10Z 1Z 0Z + 2Z) 1Z 1Z i)})
    (keyed : (i : {i : Bigint.t | 0Z <= i && i < Plain.line_count l (Plain.behind_table l (Plain.behind_table l 10Z 1Z 0Z) 1Z 1Z)}) ->
      {u : unit | 1Z <= Plain.number_at l (Figure_plain.line_at l (Plain.behind_table l (Plain.behind_table l 10Z 1Z 0Z) 1Z 1Z + 2Z) (1Z + 2Z * Plain.number_at l 9Z) 0Z i)})
    (good : (i : {i : Bigint.t | 0Z <= i && i < Plain.line_count l (Plain.behind_table l (Plain.behind_table l 10Z 1Z 0Z) 1Z 1Z)}) -> (j : {j : Bigint.t | 0Z <= j && j < Plain.number_at l 9Z}) ->
      {u : unit | let by = Plain.number_at l 2Z in Figure_plain.fits l (Figure_plain.line_at l (Plain.behind_table l (Plain.behind_table l 10Z 1Z 0Z) 1Z 1Z + 2Z) (1Z + 2Z * Plain.number_at l 9Z) 0Z i + 1Z + 2Z * j)
        (if by = 0Z then -100_000_000_000_000Z else 0Z) (if by = 0Z then 100_000_000_000_000Z else 1_000_000Z) 4Z 4Z})
    (a : {a : Bigint.t list | Chain_plain.right l a}) : {u : unit | Plain.out a 0Z = 0Z} =
  Figure_laws.marked_answered l (fun i -> whole i) (fun i -> named i) (fun i k -> differ i k) (fun i -> listed i) (fun i -> keyed i) (fun i j -> good i j) a
END
# The equations of the words that come from native/village_texts, of its definition and its second statement, are taken from the build.sh of that folder.
# Whatever stands there, each has to hold, and marks.py looks that no word is without one. It wants () for a parameter that is one, where they have its name.
piece() { sed -n "/^cat > build.village_texts.$1.ml /,/^END\$/p" village_texts/build.sh | sed '1d;$d'; }
piece words | sed '/ (u : unit) : /s/ u ===/ () ===/' > build/village_chains/words.ml; piece letters > build/village_chains/letters.ml
# The equations of the words of this folder. What is behind === is the text of the definition, with the name of its file in front of each word.
cat >> build/village_chains/words.ml <<'END'
let (is_wrong_cell_is @ total) (l : t option list) (i : t) (low : t) (high : t) : {ok : unit | Ask_plain.is_wrong_cell l i low high === (let r = Plain.number_at l (i + 1Z) in if r = 0Z then Plain.outside low (Plain.number_at l i) high else Plain.outside 1Z r 5Z || Plain.number_at l i <> Plain.gone ())} = Ask_plain.is_wrong_cell_def l i low high
let (some_wrong_cell_is @ total) (l : t option list) (i : t) (stop : t) (low : t) (high : t) : {ok : unit | Ask_plain.some_wrong_cell l i stop low high === (i < stop && (Ask_plain.is_wrong_cell l i low high || Ask_plain.some_wrong_cell l (i + 2Z) stop low high))} = Ask_plain.some_wrong_cell_def l i stop low high
let (lack_is @ total) (l : t option list) (i : t) (absent : t) : {ok : unit | Ask_plain.lack l i absent === (let r = Plain.number_at l (i + 1Z) in if absent = 1Z && r = 2Z then 0Z else r)} = Ask_plain.lack_def l i absent
let (worth_is @ total) (l : t option list) (i : t) : {ok : unit | Ask_plain.worth l i === (if Plain.number_at l (i + 1Z) = 0Z then Plain.number_at l i else 0Z)} = Ask_plain.worth_def l i
let (known_cells_is @ total) (l : t option list) (i : t) (stop : t) (absent : t) : {ok : unit | Ask_plain.known_cells l i stop absent === (if stop <= i then 0Z else Ask_plain.known_cells l (i + 2Z) stop absent + Plain_answers.yes (Ask_plain.lack l i absent = 0Z))} = Ask_plain.known_cells_def l i stop absent
let (worth_cells_is @ total) (l : t option list) (i : t) (stop : t) : {ok : unit | Ask_plain.worth_cells l i stop === (if stop <= i then 0Z else Ask_plain.worth_cells l (i + 2Z) stop + Ask_plain.worth l i)} = Ask_plain.worth_cells_def l i stop
let (first_lack_is @ total) (l : t option list) (i : t) (stop : t) (absent : t) : {ok : unit | Ask_plain.first_lack l i stop absent === (if stop <= i then 0Z else if Ask_plain.lack l i absent = 0Z then Ask_plain.first_lack l (i + 2Z) stop absent else Ask_plain.lack l i absent)} = Ask_plain.first_lack_def l i stop absent
let (some_odd_line_is @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) : {ok : unit | Ask_plain.some_odd_line l p g h m === (0Z < m && (let next = Plain.behind_line l p g h in Plain.some_odd l p next || Ask_plain.some_odd_line l next g h (m - 1Z)))} = Ask_plain.some_odd_line_def l p g h m
let (alone_is @ total) (a : t list) (why : t) : {ok : unit | Ask_plain.alone a why === (Plain.size a = 1Z && Plain.out a 0Z = why)} = Ask_plain.alone_def a why
let (settled_is @ total) (question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : t list) : {ok : unit | Ask_plain.settled question argument length range says a === (if not question then Ask_plain.alone a 2Z else if argument then Ask_plain.alone a 11Z else if length then Ask_plain.alone a 12Z else if range then Ask_plain.alone a 13Z else Plain.out a 0Z = 0Z && says)} = Ask_plain.settled_def question argument length range says a
let (wide_line_is @ total) (l : t option list) : {ok : unit | Works_plain.wide_line l === (4Z + 2Z * Plain.number_at l 10Z)} = Works_plain.wide_line_def l
let (level_is @ total) (low : t) (high : t) (top : t) (v : t) : {ok : unit | Works_plain.level low high top v === (if low <= v && (v < high || (v = high && top = 1Z)) then 2Z else if v < low then 3Z else 1Z)} = Works_plain.level_def low high top v
let (points_is @ total) (class_ : t) : {ok : unit | Works_plain.points class_ === (if class_ = 1Z then 100Z else if class_ = 2Z then 66Z else 33Z)} = Works_plain.points_def class_
let (name_of_is @ total) (l : t option list) (p : t) : {ok : unit | Works_plain.name_of l p === (Plain_texts.named_class l (p + Works_plain.wide_line l))} = Works_plain.name_of_def l p
let (why_water_is @ total) (l : t option list) (p : t) : {ok : unit | Works_plain.why_water l p === (if Works_plain.name_of l p = 0Z then Plain.number_at l (p + 1Z) else if Works_plain.name_of l p = -1Z then 6Z else 0Z)} = Works_plain.why_water_def l p
let (water_class_is @ total) (l : t option list) (p : t) : {ok : unit | Works_plain.water_class l p === (if Works_plain.name_of l p = 0Z then Works_plain.level (Plain.number_at l 4Z) (Plain.number_at l 5Z) (Plain.number_at l 6Z) (Plain.number_at l p) else Works_plain.name_of l p)} = Works_plain.water_class_def l p
let (works_known_is @ total) (l : t option list) (p : t) : {ok : unit | Works_plain.works_known l p === (Ask_plain.known_cells l (p + 4Z) (p + Works_plain.wide_line l) (Plain.number_at l 3Z))} = Works_plain.works_known_def l p
let (works_sum_is @ total) (l : t option list) (p : t) : {ok : unit | Works_plain.works_sum l p === (Ask_plain.worth_cells l (p + 4Z) (p + Works_plain.wide_line l))} = Works_plain.works_sum_def l p
let (why_works_is @ total) (l : t option list) (p : t) : {ok : unit | Works_plain.why_works l p === (Plain.why_gaps (Plain.number_at l 2Z) (Plain.number_at l 10Z) (Works_plain.works_known l p) (Ask_plain.first_lack l (p + 4Z) (p + Works_plain.wide_line l) (Plain.number_at l 3Z)))} = Works_plain.why_works_def l p
let (level_of_works_is @ total) (l : t option list) (p : t) : {ok : unit | Works_plain.level_of_works l p === (Works_plain.level (Plain.number_at l 7Z) (Plain.number_at l 8Z) (Plain.number_at l 9Z) (Works_plain.works_sum l p))} = Works_plain.level_of_works_def l p
let (village_says_is @ total) (l : t option list) (p : t) (a : t list) (o : t) : {ok : unit | Works_plain.village_says l p a o === (Plain.is_quotient a o (Plain.or_else (Plain.number_at l (p + 3Z)) (Works_plain.why_works l p)) (Plain.number_at l (p + 2Z) + 10_000Z * Works_plain.points (Works_plain.level_of_works l p)) 2Z
      && Plain_answers.class_says (Works_plain.why_water l p) (Works_plain.water_class l p) a (o + 2Z) && Plain_answers.class_says (Works_plain.why_works l p) (Works_plain.level_of_works l p) a (o + 5Z)
      && Plain.is_figure a (o + 8Z) (Works_plain.why_works l p) (Works_plain.works_sum l p) && Plain.out a (o + 10Z) = Works_plain.works_known l p)} = Works_plain.village_says_def l p a o
let (all_villages_say_is @ total) (l : t option list) (p : t) (m : t) (a : t list) (o : t) : {ok : unit | Works_plain.all_villages_say l p m a o === (if m <= 0Z then Plain.size a = o else Works_plain.village_says l p a o && Works_plain.all_villages_say l (Plain.behind_line l p (Works_plain.wide_line l) 1Z) (m - 1Z) a (o + 11Z))} = Works_plain.all_villages_say_def l p m a o
let (works_says_is @ total) (l : t option list) (a : t list) : {ok : unit | Works_plain.works_says l a === (Works_plain.all_villages_say l 13Z (Plain.number_at l 12Z) a 1Z)} = Works_plain.works_says_def l a
let (works_question_is @ total) (l : t option list) : {ok : unit | Works_plain.works_question l === (not (Plain.odd_at l 10Z) && 0Z <= Plain.number_at l 10Z && Plain.number_at l 11Z = 1Z && Plain.behind_table l 11Z (Works_plain.wide_line l) 1Z = Plain.amount l && not (Plain.some_no_text l 13Z (Works_plain.wide_line l) 1Z (Plain.number_at l 12Z)))} = Works_plain.works_question_def l
let (bad_limits_is @ total) (l : t option list) (i : t) : {ok : unit | Works_plain.bad_limits l i === (Plain.number_at l i < 0Z || 1_000_000_000Z < Plain.number_at l (i + 1Z) || Plain.number_at l (i + 1Z) < Plain.number_at l i || Plain.outside 0Z (Plain.number_at l (i + 2Z)) 1Z)} = Works_plain.bad_limits_def l i
let (works_argument_is @ total) (l : t option list) : {ok : unit | Works_plain.works_argument l === (Plain.some_odd l 2Z 10Z || Plain.outside 0Z (Plain.number_at l 2Z) 1Z || Plain.outside 0Z (Plain.number_at l 3Z) 1Z || Works_plain.bad_limits l 4Z || Works_plain.bad_limits l 7Z)} = Works_plain.works_argument_def l
let (works_size_is @ total) (l : t option list) : {ok : unit | Works_plain.works_size l === (let m = Plain.number_at l 12Z in m <= 0Z || 100_001Z <= m || Plain.number_at l 10Z <= 0Z || 1_001Z <= Plain.number_at l 10Z || Plain.some_long l 13Z (Works_plain.wide_line l) 1Z m 1_000Z)} = Works_plain.works_size_def l
let (some_wrong_village_is @ total) (l : t option list) (p : t) (m : t) : {ok : unit | Works_plain.some_wrong_village l p m === (0Z < m && (Ask_plain.some_wrong_cell l p (p + Works_plain.wide_line l) 0Z 1_000_000Z || Works_plain.some_wrong_village l (Plain.behind_line l p (Works_plain.wide_line l) 1Z) (m - 1Z)))} = Works_plain.some_wrong_village_def l p m
let (works_range_is @ total) (l : t option list) : {ok : unit | Works_plain.works_range l === (Ask_plain.some_odd_line l 13Z (Works_plain.wide_line l) 1Z (Plain.number_at l 12Z) || Works_plain.some_wrong_village l 13Z (Plain.number_at l 12Z))} = Works_plain.works_range_def l
let (first_class_is @ total) (n : t) : {ok : unit | Reach_plain.first_class n === (if n = 1Z then 1Z else if n = 2Z then 4Z else if n = 3Z then 7Z else if n = 4Z then 9Z else if n = 5Z then 12Z else if n = 6Z then 16Z else if n = 7Z then 20Z else if n = 8Z then 22Z else if n = 9Z then 23Z else 18Z)} = Reach_plain.first_class_def n
let (classes_is @ total) (n : t) : {ok : unit | Reach_plain.classes n === (if n = 5Z || n = 6Z then 4Z else if n = 1Z || n = 2Z || n = 4Z then 3Z else if n = 3Z || n = 7Z then 2Z else 1Z)} = Reach_plain.classes_def n
let (is_far_is @ total) (n : t) : {ok : unit | Reach_plain.is_far n === (n = 1Z || n = 3Z || n = 5Z)} = Reach_plain.is_far_def n
let (from_class_is @ total) (p : t) (n : t) : {ok : unit | Reach_plain.from_class p n === (p + 2Z * Reach_plain.first_class n - 1Z)} = Reach_plain.from_class_def p n
let (to_class_is @ total) (p : t) (n : t) : {ok : unit | Reach_plain.to_class p n === (Reach_plain.from_class p n + 2Z * Reach_plain.classes n)} = Reach_plain.to_class_def p n
let (known_of_is @ total) (l : t option list) (p : t) (n : t) : {ok : unit | Reach_plain.known_of l p n === (Ask_plain.known_cells l (Reach_plain.from_class p n) (Reach_plain.to_class p n) 0Z)} = Reach_plain.known_of_def l p n
let (why_group_is @ total) (l : t option list) (p : t) (n : t) : {ok : unit | Reach_plain.why_group l p n === (Plain.why_gaps (Plain.number_at l (if Reach_plain.is_far n then 2Z else 3Z)) (Reach_plain.classes n) (Reach_plain.known_of l p n) (Ask_plain.first_lack l (Reach_plain.from_class p n) (Reach_plain.to_class p n) 0Z))} = Reach_plain.why_group_def l p n
let (some_at_is @ total) (l : t option list) (i : t) (stop : t) (d : t) : {ok : unit | Reach_plain.some_at l i stop d === (i < stop && ((Plain.number_at l (i + 1Z) = 0Z && Plain.number_at l i = d) || Reach_plain.some_at l (i + 2Z) stop d))} = Reach_plain.some_at_def l i stop d
let (some_past_is @ total) (far : bool) (l : t option list) (i : t) (stop : t) (d : t) : {ok : unit | Reach_plain.some_past far l i stop d === (i < stop && ((Plain.number_at l (i + 1Z) = 0Z && (if far then d < Plain.number_at l i else Plain.number_at l i < d)) || Reach_plain.some_past far l (i + 2Z) stop d))} = Reach_plain.some_past_def far l i stop d
let (group_says_is @ total) (l : t option list) (p : t) (n : t) (a : t list) (o : t) : {ok : unit | Reach_plain.group_says l p n a o === (Plain.out a (o + 1Z) = Reach_plain.why_group l p n
      && (if Plain.out a (o + 1Z) <> 0Z then Plain.out a o = Plain.gone () else Reach_plain.some_at l (Reach_plain.from_class p n) (Reach_plain.to_class p n) (Plain.out a o) && not (Reach_plain.some_past (Reach_plain.is_far n) l (Reach_plain.from_class p n) (Reach_plain.to_class p n) (Plain.out a o))))} = Reach_plain.group_says_def l p n a o
let (groups_say_is @ total) (l : t option list) (p : t) (n : t) (a : t list) (o : t) : {ok : unit | Reach_plain.groups_say l p n a o === (10Z < n || (Reach_plain.group_says l p n a o && Reach_plain.groups_say l p (n + 1Z) a (o + 2Z)))} = Reach_plain.groups_say_def l p n a o
let (numbers_known_is @ total) (l : t option list) (p : t) (n : t) (a : t list) (o : t) : {ok : unit | Reach_plain.numbers_known l p n a o === (10Z < n || (Plain.out a o = Reach_plain.known_of l p n && Reach_plain.numbers_known l p (n + 1Z) a (o + 1Z)))} = Reach_plain.numbers_known_def l p n a o
let (near_or_far_is @ total) (e : t) (h : t) : {ok : unit | Reach_plain.near_or_far e h === (if e < 0Z && h < 0Z then 1Z else if 0Z < e && 0Z < h then 3Z else 2Z)} = Reach_plain.near_or_far_def e h
let (service_says_is @ total) (l : t option list) (p : t) (a : t list) (o : t) : {ok : unit | Reach_plain.service_says l p a o === (Reach_plain.groups_say l p 1Z a o && Plain_answers.class_says (Plain.or_else (Reach_plain.why_group l p 1Z) (Reach_plain.why_group l p 2Z)) (Reach_plain.near_or_far (Plain.out a o - Plain.number_at l 4Z) (Plain.out a (o + 2Z) - Plain.number_at l 5Z)) a (o + 20Z) && Reach_plain.numbers_known l p 1Z a (o + 23Z))} = Reach_plain.service_says_def l p a o
let (services_say_is @ total) (l : t option list) (p : t) (m : t) (a : t list) (o : t) : {ok : unit | Reach_plain.services_say l p m a o === (if m <= 0Z then Plain.size a = o else Reach_plain.service_says l p a o && Reach_plain.services_say l (Plain.behind_line l p 0Z 1Z) (m - 1Z) a (o + 33Z))} = Reach_plain.services_say_def l p m a o
let (reach_says_is @ total) (l : t option list) (a : t list) : {ok : unit | Reach_plain.reach_says l a === (Reach_plain.services_say l 8Z (Plain.number_at l 7Z) a 1Z)} = Reach_plain.reach_says_def l a
let (some_unpaired_is @ total) (l : t option list) (p : t) (m : t) : {ok : unit | Reach_plain.some_unpaired l p m === (0Z < m && (Plain.number_at l p = Plain.gone () || Plain.number_at l p mod 2Z <> 0Z || Reach_plain.some_unpaired l (Plain.behind_line l p 0Z 1Z) (m - 1Z)))} = Reach_plain.some_unpaired_def l p m
let (reach_question_is @ total) (l : t option list) : {ok : unit | Reach_plain.reach_question l === (Plain.number_at l 6Z = 1Z && Plain.behind_table l 6Z 0Z 1Z = Plain.amount l && not (Reach_plain.some_unpaired l 8Z (Plain.number_at l 7Z)))} = Reach_plain.reach_question_def l
let (reach_argument_is @ total) (l : t option list) : {ok : unit | Reach_plain.reach_argument l === (Plain.some_odd l 2Z 6Z || Plain.outside 0Z (Plain.number_at l 2Z) 1Z || Plain.outside 0Z (Plain.number_at l 3Z) 1Z || Plain.outside 0Z (Plain.number_at l 4Z) 20_015_114_000Z || Plain.outside 0Z (Plain.number_at l 5Z) 20_015_114_000Z)} = Reach_plain.reach_argument_def l
let (some_other_length_is @ total) (l : t option list) (p : t) (m : t) : {ok : unit | Reach_plain.some_other_length l p m === (0Z < m && (Plain.number_at l p <> 46Z || Reach_plain.some_other_length l (Plain.behind_line l p 0Z 1Z) (m - 1Z)))} = Reach_plain.some_other_length_def l p m
let (reach_size_is @ total) (l : t option list) : {ok : unit | Reach_plain.reach_size l === (let m = Plain.number_at l 7Z in m <= 0Z || 100_001Z <= m || Reach_plain.some_other_length l 8Z m)} = Reach_plain.reach_size_def l
let (some_wrong_distance_is @ total) (l : t option list) (p : t) (m : t) : {ok : unit | Reach_plain.some_wrong_distance l p m === (0Z < m && (let next = Plain.behind_line l p 0Z 1Z in Ask_plain.some_wrong_cell l (p + 1Z) next 0Z 20_015_114_000Z || Reach_plain.some_wrong_distance l next (m - 1Z)))} = Reach_plain.some_wrong_distance_def l p m
let (reach_range_is @ total) (l : t option list) : {ok : unit | Reach_plain.reach_range l === (Ask_plain.some_odd_line l 8Z 0Z 1Z (Plain.number_at l 7Z) || Reach_plain.some_wrong_distance l 8Z (Plain.number_at l 7Z))} = Reach_plain.reach_range_def l
let (cells_at_is @ total) (l : t option list) : {ok : unit | Homes_plain.cells_at l === (Plain.behind_table l 6Z 0Z 2Z + 2Z)} = Homes_plain.cells_at_def l
let (brings_in_is @ total) (l : t option list) (n : t) (what : t) (q : t) (i : t) : {ok : unit | Homes_plain.brings_in l n what q i === (if Plain_answers.group_of l q <> n then 0Z else if what = 3Z then Ask_plain.worth l i else Plain_answers.yes (what = 1Z || Plain.number_at l (i + 1Z) = 0Z))} = Homes_plain.brings_in_def l n what q i
let (brought_in_is @ total) (l : t option list) (n : t) (what : t) (q : t) (i : t) (m : t) : {ok : unit | Homes_plain.brought_in l n what q i m === (if m <= 0Z then 0Z else Homes_plain.brought_in l n what (Plain.behind_line l q 0Z 2Z) (i + 2Z) (m - 1Z) + Homes_plain.brings_in l n what q i)} = Homes_plain.brought_in_def l n what q i m
let (first_unknown_is @ total) (l : t option list) (n : t) (q : t) (i : t) (m : t) : {ok : unit | Homes_plain.first_unknown l n q i m === (if m <= 0Z then 0Z else if Plain_answers.group_of l q = n && Plain.number_at l (i + 1Z) <> 0Z then Plain.number_at l (i + 1Z) else Homes_plain.first_unknown l n (Plain.behind_line l q 0Z 2Z) (i + 2Z) (m - 1Z))} = Homes_plain.first_unknown_def l n q i m
let (home_says_is @ total) (l : t option list) (n : t) (a : t list) (o : t) : {ok : unit | Homes_plain.home_says l n a o === (let m = Plain.number_at l 7Z in let all (what : t) = Homes_plain.brought_in l n what 8Z (Homes_plain.cells_at l) m in
      Plain.out a o = Plain_answers.first_of_group l n 8Z m 1Z && Plain.out a (o + 1Z) = all 1Z && Plain.is_figure a (o + 2Z) (Plain.why_gaps (Plain.number_at l 2Z) (all 1Z) (all 2Z) (Homes_plain.first_unknown l n 8Z (Homes_plain.cells_at l) m)) (all 3Z) && Plain.out a (o + 4Z) = all 2Z)} = Homes_plain.home_says_def l n a o
let (homes_say_is @ total) (l : t option list) (n : t) (last : t) (a : t list) (o : t) : {ok : unit | Homes_plain.homes_say l n last a o === (if last < n then Plain.size a = o else Homes_plain.home_says l n a o && Homes_plain.homes_say l (n + 1Z) last a (o + 5Z))} = Homes_plain.homes_say_def l n last a o
let (homes_says_is @ total) (l : t option list) (a : t list) : {ok : unit | Homes_plain.homes_says l a === (Homes_plain.homes_say l 1Z (Plain_answers.all_groups l 8Z (Plain.number_at l 7Z)) a 1Z)} = Homes_plain.homes_says_def l a
let (homes_question_is @ total) (l : t option list) : {ok : unit | Homes_plain.homes_question l === (let h = Plain.behind_table l 6Z 0Z 2Z in let zero (i : t) = not (Plain.odd_at l i) && Plain.number_at l i = 0Z in
      zero 3Z && zero 4Z && zero 5Z && Plain.number_at l 6Z = 1Z && Plain.behind_table l h 2Z 0Z = Plain.amount l && Plain.number_at l h = 1Z && Plain.number_at l (h + 1Z) = Plain.number_at l 7Z && not (Plain.some_no_text l 8Z 0Z 2Z (Plain.number_at l 7Z)))} = Homes_plain.homes_question_def l
let (homes_argument_is @ total) (l : t option list) : {ok : unit | Homes_plain.homes_argument l === (Plain.odd_at l 2Z || Plain.outside 0Z (Plain.number_at l 2Z) 1Z)} = Homes_plain.homes_argument_def l
let (homes_size_is @ total) (l : t option list) : {ok : unit | Homes_plain.homes_size l === (1_000_001Z <= Plain.number_at l 7Z || Plain.some_long l 8Z 0Z 2Z (Plain.number_at l 7Z) 1_000Z)} = Homes_plain.homes_size_def l
let (homes_range_is @ total) (l : t option list) : {ok : unit | Homes_plain.homes_range l === (Ask_plain.some_odd_line l (Homes_plain.cells_at l) 2Z 0Z (Plain.number_at l 7Z) || Ask_plain.some_wrong_cell l (Homes_plain.cells_at l) (Homes_plain.cells_at l + 2Z * Plain.number_at l 7Z) 0Z 10_000_000Z)} = Homes_plain.homes_range_def l
let (lists_of_is @ total) (l : t option list) (w : t) : {ok : unit | Marked_plain.lists_of l w === ({ l; p = Plain.behind_table l 10Z 1Z 0Z; g = 1Z; h = 1Z; key = w })} = Marked_plain.lists_of_def l w
let (data_of_is @ total) (l : t option list) (k : t) : {ok : unit | Marked_plain.data_of l k === ({ l; p = Plain.behind_table l (Plain.behind_table l 10Z 1Z 0Z) 1Z 1Z; g = 1Z + 2Z * Plain.number_at l 9Z; h = 0Z; key = k })} = Marked_plain.data_of_def l k
let (why_list_is @ total) (v : Plain.view) : {ok : unit | Marked_plain.why_list v === (if Plain.number_at v.l v.p = 0Z then 1Z else if Plain.home v < 0Z then 2Z
      else if Plain.some_other_bag v.l (v.p + 2Z) v.g v.h (Plain.number_at v.l (v.p + 1Z)) v.key (Plain.home v + v.g) then 3Z else if Plain.number_at v.l (Plain.home v + v.g) = Plain.gone () then 4Z else 0Z)} = Marked_plain.why_list_def v
let (why_datum_is @ total) (v : Plain.view) (j : t) : {ok : unit | Marked_plain.why_datum v j === (Plain.or_else (Plain.why v (2Z * j + 2Z)) (if Plain.seen v (2Z * j + 2Z) <> 0Z then 4Z else if Plain.why v (2Z * j + 1Z) = 3Z then 3Z else 0Z))} = Marked_plain.why_datum_def v j
let (is_so_is @ total) (op : t) (d : t) : {ok : unit | Marked_plain.is_so op d === (if op = 1Z then d = 0Z else if op = 2Z then d < 0Z || 0Z < d else if op = 3Z then 0Z < d else if op = 4Z then d < 0Z else if op = 5Z then 0Z <= d else d <= 0Z)} = Marked_plain.is_so_def op d
let (passes_is @ total) (l : t option list) (v : t) : {ok : unit | Marked_plain.passes l v === (Marked_plain.is_so (Plain.number_at l 3Z) (v - Plain.number_at l 4Z))} = Marked_plain.passes_def l v
let (some_passes_is @ total) (l : t option list) (i : t) (stop : t) : {ok : unit | Marked_plain.some_passes l i stop === (i < stop && ((let v = Marked_plain.data_of l (Plain.number_at l i) in 0Z < Plain.number_at l i && Marked_plain.why_datum v 0Z = 0Z && Marked_plain.passes l (Plain.seen v 1Z)) || Marked_plain.some_passes l (i + 1Z) stop))} = Marked_plain.some_passes_def l i stop
let (first_silent_is @ total) (l : t option list) (i : t) (stop : t) : {ok : unit | Marked_plain.first_silent l i stop === (if stop <= i then 0Z else if 0Z < Plain.number_at l i && Marked_plain.why_datum (Marked_plain.data_of l (Plain.number_at l i)) 0Z <> 0Z then Marked_plain.why_datum (Marked_plain.data_of l (Plain.number_at l i)) 0Z else Marked_plain.first_silent l (i + 1Z) stop)} = Marked_plain.first_silent_def l i stop
let (list_passes_is @ total) (l : t option list) (w : t) : {ok : unit | Marked_plain.list_passes l w === (let v = Marked_plain.lists_of l w in let q = Plain.home v + v.g in Marked_plain.some_passes l (q + 1Z) (Plain.behind_bag l q))} = Marked_plain.list_passes_def l w
let (why_by_villages_is @ total) (l : t option list) (w : t) : {ok : unit | Marked_plain.why_by_villages l w === (let v = Marked_plain.lists_of l w in let q = Plain.home v + v.g in Plain.or_else (Marked_plain.why_list v) (if Plain.number_at l 6Z = 1Z || Marked_plain.list_passes l w then 0Z else Marked_plain.first_silent l (q + 1Z) (Plain.behind_bag l q)))} = Marked_plain.why_by_villages_def l w
let (lacks_is @ total) (l : t option list) (w : t) (j : t) : {ok : unit | Marked_plain.lacks l w j === (let r = Marked_plain.why_datum (Marked_plain.data_of l w) j in if r = 2Z && Plain.number_at l 7Z = 1Z then 0Z else r)} = Marked_plain.lacks_def l w j
let (works_there_is @ total) (l : t option list) (w : t) (j : t) (n : t) : {ok : unit | Marked_plain.works_there l w j n === (if n <= j then 0Z else Marked_plain.works_there l w (j + 1Z) n + Plain_answers.yes (Marked_plain.lacks l w j = 0Z))} = Marked_plain.works_there_def l w j n
let (works_of_is @ total) (l : t option list) (w : t) (j : t) (n : t) : {ok : unit | Marked_plain.works_of l w j n === (if n <= j then 0Z else Marked_plain.works_of l w (j + 1Z) n + (if Marked_plain.why_datum (Marked_plain.data_of l w) j = 0Z then Plain.seen (Marked_plain.data_of l w) (2Z * j + 1Z) else 0Z))} = Marked_plain.works_of_def l w j n
let (first_lacking_is @ total) (l : t option list) (w : t) (j : t) (n : t) : {ok : unit | Marked_plain.first_lacking l w j n === (if n <= j then 0Z else if Marked_plain.lacks l w j <> 0Z then Marked_plain.lacks l w j else Marked_plain.first_lacking l w (j + 1Z) n)} = Marked_plain.first_lacking_def l w j n
let (why_by_works_is @ total) (l : t option list) (w : t) : {ok : unit | Marked_plain.why_by_works l w === (let n = Plain.number_at l 9Z in Plain.why_gaps (Plain.number_at l 5Z) n (Marked_plain.works_there l w 0Z n) (Marked_plain.first_lacking l w 0Z n))} = Marked_plain.why_by_works_def l w
let (why_marked_is @ total) (l : t option list) (w : t) : {ok : unit | Marked_plain.why_marked l w === (if Plain.number_at l 2Z = 0Z then Marked_plain.why_by_villages l w else Marked_plain.why_by_works l w)} = Marked_plain.why_marked_def l w
let (is_marked_is @ total) (l : t option list) (w : t) : {ok : unit | Marked_plain.is_marked l w === (if Plain.number_at l 2Z = 0Z then Marked_plain.list_passes l w else Marked_plain.passes l (Marked_plain.works_of l w 0Z (Plain.number_at l 9Z)))} = Marked_plain.is_marked_def l w
let (marks_given_is @ total) (l : t option list) (w : t) (a : t list) (o : t) : {ok : unit | Marked_plain.marks_given l w a o === (Plain.number_at l 8Z < w || (Plain.is_figure a o (Marked_plain.why_marked l w) (Plain_answers.yes (Marked_plain.is_marked l w)) && Marked_plain.marks_given l (w + 1Z) a (o + 2Z)))} = Marked_plain.marks_given_def l w a o
let (speaks_is @ total) (l : t option list) (x : t) (what : t) (w : t) : {ok : unit | Marked_plain.speaks l x what w === (Plain_answers.yes (Plain.lists (Marked_plain.lists_of l w) x && (what = 1Z || (Marked_plain.why_marked l w = 0Z && (what = 2Z || Marked_plain.is_marked l w)))))} = Marked_plain.speaks_def l x what w
let (spoken_is @ total) (l : t option list) (x : t) (what : t) (w : t) : {ok : unit | Marked_plain.spoken l x what w === (if Plain.number_at l 8Z < w then 0Z else Marked_plain.spoken l x what (w + 1Z) + Marked_plain.speaks l x what w)} = Marked_plain.spoken_def l x what w
let (first_open_is @ total) (l : t option list) (x : t) (w : t) : {ok : unit | Marked_plain.first_open l x w === (if Plain.number_at l 8Z < w then 0Z else if Plain.lists (Marked_plain.lists_of l w) x && Marked_plain.why_marked l w <> 0Z then Marked_plain.why_marked l w else Marked_plain.first_open l x (w + 1Z))} = Marked_plain.first_open_def l x w
let (why_village_is @ total) (l : t option list) (x : t) : {ok : unit | Marked_plain.why_village l x === (Plain.why_gaps (Plain.number_at l 5Z) (Marked_plain.spoken l x 1Z 1Z) (Marked_plain.spoken l x 2Z 1Z) (Marked_plain.first_open l x 1Z))} = Marked_plain.why_village_def l x
let (village_mark_is @ total) (l : t option list) (x : t) : {ok : unit | Marked_plain.village_mark l x === (if Marked_plain.why_village l x <> 0Z then Plain.gone () else Plain_answers.yes (1Z <= Marked_plain.spoken l x 3Z 1Z))} = Marked_plain.village_mark_def l x
let (with_mark_is @ total) (l : t option list) (v : t) (i : t) (stop : t) : {ok : unit | Marked_plain.with_mark l v i stop === (if stop <= i then 0Z else Marked_plain.with_mark l v (i + 1Z) stop + Plain_answers.yes (Marked_plain.village_mark l (Plain.number_at l i) = v))} = Marked_plain.with_mark_def l v i stop
let (unlisted_is @ total) (l : t option list) (w : t) : {ok : unit | Marked_plain.unlisted l w === (if Plain.number_at l 8Z < w then 0Z else Marked_plain.unlisted l (w + 1Z) + Plain_answers.yes (not (Plain.is_listed (Marked_plain.lists_of l w))))} = Marked_plain.unlisted_def l w
let (each_village_is @ total) (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : {ok : unit | Marked_plain.each_village l i stop a o === (if stop <= i then Plain.size a = o
      else
      let x = Plain.number_at l i in
      Plain.out a o = Marked_plain.village_mark l x && Plain.out a (o + 1Z) = Marked_plain.why_village l x && Plain.out a (o + 2Z) = Marked_plain.spoken l x 2Z 1Z && Plain.out a (o + 3Z) = Marked_plain.spoken l x 1Z 1Z && Marked_plain.each_village l (i + 1Z) stop a (o + 4Z))} = Marked_plain.each_village_def l i stop a o
let (marked_says_is @ total) (l : t option list) (a : t list) : {ok : unit | Marked_plain.marked_says l a === (let stop = 12Z + Plain.number_at l 11Z in let o = 1Z + 2Z * Plain.number_at l 8Z in
      Marked_plain.marks_given l 1Z a 1Z && Plain.out a o = Marked_plain.with_mark l 1Z 12Z stop && Plain.out a (o + 1Z) = Marked_plain.with_mark l 0Z 12Z stop && Plain.out a (o + 2Z) = Marked_plain.with_mark l (Plain.gone ()) 12Z stop && Plain.out a (o + 3Z) = Marked_plain.unlisted l 1Z
      && Marked_plain.each_village l 12Z stop a (o + 4Z))} = Marked_plain.marked_says_def l a
let (marked_question_is @ total) (l : t option list) : {ok : unit | Marked_plain.marked_question l === (let f = Plain.number_at l 9Z in let z = Plain.behind_table l (Plain.behind_table l 10Z 1Z 0Z) 1Z 1Z in
      not (Plain.odd_at l 9Z) && 0Z <= f && (Plain.number_at l 2Z <> 0Z || f = 1Z) && Plain.number_at l 10Z = 1Z && Plain.behind_table l z (1Z + 2Z * f) 0Z = Plain.amount l)} = Marked_plain.marked_question_def l
let (marked_argument_is @ total) (l : t option list) : {ok : unit | Marked_plain.marked_argument l === (Plain.some_odd l 2Z 9Z || Plain.outside 0Z (Plain.number_at l 2Z) 1Z || Plain.outside 1Z (Plain.number_at l 3Z) 6Z || Plain.outside (-100_000_000_000_000Z) (Plain.number_at l 4Z) 100_000_000_000_000Z
      || Plain.outside 0Z (Plain.number_at l 5Z) 1Z || Plain.outside 0Z (Plain.number_at l 6Z) 1Z || Plain.outside 0Z (Plain.number_at l 7Z) 1Z || Plain.outside 1Z (Plain.number_at l 8Z) 100_000Z)} = Marked_plain.marked_argument_def l
let (marked_size_is @ total) (l : t option list) : {ok : unit | Marked_plain.marked_size l === ((Plain.number_at l 2Z <> 0Z && Plain.outside 1Z (Plain.number_at l 9Z) 1_000Z) || Plain.some_twice l 12Z (12Z + Plain.number_at l 11Z))} = Marked_plain.marked_size_def l
let (some_low_key_is @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) : {ok : unit | Marked_plain.some_low_key l p g h m === (0Z < m && (Plain.number_at l p <= 0Z || Marked_plain.some_low_key l (Plain.behind_line l p g h) g h (m - 1Z)))} = Marked_plain.some_low_key_def l p g h m
let (some_wrong_value_is @ total) (l : t option list) (i : t) (stop : t) (low : t) (high : t) : {ok : unit | Marked_plain.some_wrong_value l i stop low high === (i < stop && ((if Plain.number_at l (i + 1Z) = 0Z then Plain.outside low (Plain.number_at l i) high else Plain.number_at l (i + 1Z) <> 4Z || Plain.number_at l i <> Plain.gone ()) || Marked_plain.some_wrong_value l (i + 2Z) stop low high))} = Marked_plain.some_wrong_value_def l i stop low high
let (some_wrong_data_is @ total) (l : t option list) (p : t) (g : t) (m : t) (low : t) (high : t) : {ok : unit | Marked_plain.some_wrong_data l p g m low high === (0Z < m && (Marked_plain.some_wrong_value l (p + 1Z) (p + g) low high || Marked_plain.some_wrong_data l (Plain.behind_line l p g 0Z) g (m - 1Z) low high))} = Marked_plain.some_wrong_data_def l p g m low high
let (marked_range_is @ total) (l : t option list) : {ok : unit | Marked_plain.marked_range l === (let q = Plain.number_at l 11Z in let e = Plain.behind_table l 10Z 1Z 0Z in let z = Plain.behind_table l e 1Z 1Z in let g = 1Z + 2Z * Plain.number_at l 9Z in let n = Plain.line_count l e in let m = Plain.line_count l z in
      Ask_plain.some_odd_line l 12Z 1Z 0Z q || Ask_plain.some_odd_line l (e + 2Z) 1Z 1Z n || Ask_plain.some_odd_line l (z + 2Z) g 0Z m
      || Plain.some_outside l 12Z (12Z + q) 1Z 1_000_000_000Z || Marked_plain.some_low_key l (e + 2Z) 1Z 1Z n || Marked_plain.some_low_key l (z + 2Z) g 0Z m
      || (if Plain.number_at l 2Z = 0Z then Marked_plain.some_wrong_data l (z + 2Z) g m (-100_000_000_000_000Z) 100_000_000_000_000Z else Marked_plain.some_wrong_data l (z + 2Z) g m 0Z 1_000_000Z))} = Marked_plain.marked_range_def l
let (right_in_is @ total) (section : t) (entry : t) (l : t option list) (a : t list) : {ok : unit | Chain_plain.right_in section entry l a === (if section = 5Z && entry = 324Z then Ask_plain.settled (Works_plain.works_question l) (Works_plain.works_argument l) (Works_plain.works_size l) (Works_plain.works_range l) (Works_plain.works_says l a) a
      else if section = 6Z && entry = 322Z then Ask_plain.settled (Reach_plain.reach_question l) (Reach_plain.reach_argument l) (Reach_plain.reach_size l) (Reach_plain.reach_range l) (Reach_plain.reach_says l a) a
      else if section = 7Z && entry = 326Z then Ask_plain.settled (Homes_plain.homes_question l) (Homes_plain.homes_argument l) (Homes_plain.homes_size l) (Homes_plain.homes_range l) (Homes_plain.homes_says l a) a
      else if section = 8Z && entry = 319Z then Ask_plain.settled (Marked_plain.marked_question l) (Marked_plain.marked_argument l) (Marked_plain.marked_size l) (Marked_plain.marked_range l) (Marked_plain.marked_says l a) a
      else Ask_plain.alone a 2Z)} = Chain_plain.right_in_def section entry l a
let (right_is @ total) (l : t option list) (a : t list) : {ok : unit | Chain_plain.right l a === (if Plain.odd_at l 0Z || Plain.odd_at l 1Z then Ask_plain.alone a 2Z else Chain_plain.right_in (Plain.number_at l 0Z) (Plain.number_at l 1Z) l a)} = Chain_plain.right_def l a
let (lies_is @ total) (a : t list) (o : t) (low : t) (high : t) : {ok : unit | Figure_plain.lies a o low high === (Plain.out a o = Plain.gone () || (low <= Plain.out a o && Plain.out a o <= high))} = Figure_plain.lies_def a o low high
let (is_within_is @ total) (a : t list) (o : t) (low : t) (high : t) : {ok : unit | Figure_plain.is_within a o low high === (low <= Plain.out a o && Plain.out a o <= high)} = Figure_plain.is_within_def a o low high
let (there_by_is @ total) (a : t list) (o : t) (gaps : t) (n : t) (k : t) : {ok : unit | Figure_plain.there_by a o gaps n k === (if 1Z <= k && (gaps = 1Z || k = n) then Plain.out a (o + 1Z) = 0Z else Plain.out a (o + 1Z) <> 0Z)} = Figure_plain.there_by_def a o gaps n k
let (line_at_is @ total) (l : t option list) (p : t) (g : t) (h : t) (i : t) : {ok : unit | Figure_plain.line_at l p g h i === (if i <= 0Z then p else Plain.behind_line l (Figure_plain.line_at l p g h (i - 1Z)) g h)} = Figure_plain.line_at_def l p g h i
let (fits_is @ total) (l : t option list) (i : t) (low : t) (high : t) (least : t) (most : t) : {ok : unit | Figure_plain.fits l i low high least most === (let r = Plain.number_at l (i + 1Z) in (r = 0Z && low <= Plain.number_at l i && Plain.number_at l i <= high) || (least <= r && r <= most && Plain.number_at l i = Plain.gone ()))} = Figure_plain.fits_def l i low high least most
let (compares_is @ total) (op : t) (v : t) (limit : t) : {ok : unit | Figure_plain.compares op v limit === (if op = 1Z then v = limit else if op = 2Z then v <> limit else if op = 3Z then limit < v else if op = 4Z then v < limit else if op = 5Z then limit <= v else v <= limit)} = Figure_plain.compares_def op v limit
let (is_open_is @ total) (l : t option list) (i : t) (absent : t) : {ok : unit | Figure_plain.is_open l i absent === (Plain.number_at l (i + 1Z) <> 0Z && not (absent = 1Z && Plain.number_at l (i + 1Z) = 2Z))} = Figure_plain.is_open_def l i absent
let (none_open_is @ total) (l : t option list) (i : t) (n : t) (absent : t) : {ok : unit | Figure_plain.none_open l i n absent === (n <= 0Z || (not (Figure_plain.is_open l i absent) && Figure_plain.none_open l (i + 2Z) (n - 1Z) absent))} = Figure_plain.none_open_def l i n absent
let (cells_sum_is @ total) (l : t option list) (i : t) (n : t) : {ok : unit | Figure_plain.cells_sum l i n === (if n <= 0Z then 0Z else (if Plain.number_at l (i + 1Z) = 0Z then Plain.number_at l i else 0Z) + Figure_plain.cells_sum l (i + 2Z) (n - 1Z))} = Figure_plain.cells_sum_def l i n
let (group_sum_is @ total) (l : t option list) (g : t) (q : t) (i : t) (m : t) : {ok : unit | Figure_plain.group_sum l g q i m === (if m <= 0Z then 0Z else (if Plain_answers.group_of l q = g && Plain.number_at l (i + 1Z) = 0Z then Plain.number_at l i else 0Z) + Figure_plain.group_sum l g (Plain.behind_line l q 0Z 2Z) (i + 2Z) (m - 1Z))} = Figure_plain.group_sum_def l g q i m
let (list_at_is @ total) (l : t option list) (w : t) : {ok : unit | Figure_plain.list_at l w === ({ l; p = Plain.behind_table l 10Z 1Z 0Z; g = 1Z; h = 1Z; key = w })} = Figure_plain.list_at_def l w
let (data_at_is @ total) (l : t option list) (key : t) : {ok : unit | Figure_plain.data_at l key === ({ l; p = Plain.behind_table l (Plain.behind_table l 10Z 1Z 0Z) 1Z 1Z; g = 1Z + 2Z * Plain.number_at l 9Z; h = 0Z; key })} = Figure_plain.data_at_def l key
let (has_value_is @ total) (l : t option list) (key : t) (j : t) : {ok : unit | Figure_plain.has_value l key j === (let d = Figure_plain.data_at l key in Plain.why d (2Z * j + 2Z) = 0Z && Plain.seen d (2Z * j + 2Z) = 0Z && Plain.why d (2Z * j + 1Z) <> 3Z)} = Figure_plain.has_value_def l key j
let (value_of_is @ total) (l : t option list) (key : t) (j : t) : {ok : unit | Figure_plain.value_of l key j === (Plain.seen (Figure_plain.data_at l key) (2Z * j + 1Z))} = Figure_plain.value_of_def l key j
let (values_there_is @ total) (l : t option list) (w : t) (j : t) (n : t) : {ok : unit | Figure_plain.values_there l w j n === (if n <= j then 0Z else (if Figure_plain.has_value l w j || (Plain.number_at l 7Z = 1Z && Plain.why (Figure_plain.data_at l w) (2Z * j + 2Z) = 2Z) then 1Z else 0Z) + Figure_plain.values_there l w (j + 1Z) n)} = Figure_plain.values_there_def l w j n
let (values_sum_is @ total) (l : t option list) (w : t) (j : t) (n : t) : {ok : unit | Figure_plain.values_sum l w j n === (if n <= j then 0Z else (if Figure_plain.has_value l w j then Figure_plain.value_of l w j else 0Z) + Figure_plain.values_sum l w (j + 1Z) n)} = Figure_plain.values_sum_def l w j n
let (votes_is @ total) (l : t option list) (a : t list) (x : t) (what : t) (w : t) : {ok : unit | Figure_plain.votes l a x what w === (if Plain.number_at l 8Z < w then 0Z else (if Plain.lists (Figure_plain.list_at l w) x && (what = 1Z || (Plain.out a (2Z * w) = 0Z && (what = 2Z || Plain.out a (2Z * w - 1Z) = 1Z))) then 1Z else 0Z) + Figure_plain.votes l a x what (w + 1Z))} = Figure_plain.votes_def l a x what w
END
cat >> build/village_chains/letters.ml <<'END'
let (reply_line_is @ total) (t : Text_spec.text) : {ok : unit | Chain_text.reply_line t === (Text_spec.line_text (Chain_spec.chain_reply (Text_spec.words_of (Text_spec.cut t))))} = Chain_text.reply_line_def t
let (reply_lines_is @ total) (l : Text_spec.text list) : {ok : unit | Chain_text.reply_lines l === (match l with [] -> [] | t :: later -> Chain_text.reply_line t :: Chain_text.reply_lines later)} = Chain_text.reply_lines_def l
let (given_out_is @ total) (b : Text_spec.characters) : {ok : unit | Chain_text.given_out b === (Chain_text.reply_lines (Text_spec.lines_from b 0))} = Chain_text.given_out_def b
let (reply_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) : {ok : unit | Chain_whole.reply_right t out === ((
      Text_laws.one_line out && Text_laws.neat 0 out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Whole_laws.all_there (Text_laws.said (Text_spec.cut (Text_laws.bare out)))
      && Chain_plain.right (Text_laws.said (Text_spec.cut t)) (Whole_laws.kept (Text_laws.said (Text_spec.cut (Text_laws.bare out))))))} = Chain_whole.reply_right_def t out
let (replies_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Chain_whole.replies_right l out === ((match l, out with [], [] -> true | t :: l, o :: out -> Chain_whole.reply_right t o && Chain_whole.replies_right l out | _ -> false))} = Chain_whole.replies_right_def l out
let (chain_says_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Chain_whole.chain_says b l out === ((out === Chain_text.given_out b && Text_laws.cut_into b l && Chain_whole.replies_right l out))} = Chain_whole.chain_says_def b l out
END
# A law for inputs that do not exist says nothing. Here are inputs of any size for each condition that a law above has.
cat > build/village_chains/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Chain_whole.replies_right l x} = ghost_ (Chain_whole.replies_told l); Chain_text.reply_lines l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Bigint.t option list) : {a : Bigint.t list | Chain_plain.right l a} = Chain_laws.reply_is_right l; Chain_spec.chain_reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat village_chains/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    village_texts/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp village_chains/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp village_chains/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Chain_spec.chain_reply is the one name of the definition that they use without one: [right_values] and [no_other_values] hold it.
told="Chain_spec.chain_reply"
"$python" -I -B $native/watershed_texts/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- {cell_spec,words_spec,rule_spec,question_spec,text_spec,plain,plain_texts,plain_answers}.ml ask_plain.ml works_plain.ml reach_plain.ml homes_plain.ml marked_plain.ml chain_plain.ml figure_plain.ml -- text_laws.ml whole_laws.ml chain_text.ml chain_whole.ml -- $told
# said.txt is what the compiler reads in the statements of contract.ml, with the types and words that they reach. It was read, and has to stay as it is.
# program.ml and chain_program.ml are among the files with statements, as run.ml asks `Chain_program.next_line` for each line: its type says what that gives.
"$python" -I -B $native/said.py $native/village_chains/said.txt "${own[@]}" "${shared[@]}" -- contract.ml premises.ml program.ml chain_program.ml -- words.ml letters.ml -- $told -- Bigint Iarray Iarray.Refined Int.Refined Vox_iarray Vox_string_view -- contract.ml program.ml chain_program.ml
# Which lines only join finished steps: each function has to be in glue.txt.
"$python" -I -B -X pycache_prefix=$out/none $native/report_chains/glue.py village_chains
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Of native/village_texts what stands in front of text_laws in order.txt is linked, and of this folder what stands in front of ask_plain: the definition, the
# code, and the statements and laws that its proofs name.
cmx=(); laws=; for m in $files; do case $m in village_texts/text_laws|ask_plain) laws=1 ;; ask_spec) laws= ;; esac; [ -n "$laws" ] || cmx+=(${m##*/}.cmx); done
$voxc $strict "${cmx[@]}" run.ml -o village_chains
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/village_chains/$t.py $out/village_chains; done
# A few questions against the program that another author wrote from the words of the rule.
if [ -e $native/village_chains/against_reference.py ] && [ -d $native/../reference/report_chains ]; then "$python" -I -B -X pycache_prefix=$out/none $native/village_chains/against_reference.py 4 50
else echo "no program of another author was compared"; fi
finish
