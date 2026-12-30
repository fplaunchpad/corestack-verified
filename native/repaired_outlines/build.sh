#!/bin/bash -p
# Checks everything, links the program to native/build/repaired_outlines/repaired_outlines, and tests it. order.txt has the files in their order: vox/ is the array library of
# Vox, a name with another folder in front is that file of native/, and the others are in this folder. With In_shapes: in front a file is compiled as
# in_shapes__Name.ml, so that files with one name in two folders are in one program. The files themselves are not changed.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/repaired_outlines; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec ground/ground_spec overlaps/area_spec watershed_texts/word_spec watershed_texts/cell_spec shape_chains/land_spec shape_chains/quick_area In_shapes:shapes/shape_spec In_shapes:shapes/cell_spec border_spec edge_spec asked_form reading question_spec edge_code index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/plain In_shapes:shapes/point_laws In_shapes:shapes/distance_laws In_shapes:shapes/parity_laws In_shapes:shapes/sort_laws In_shapes:shapes/slab_laws In_shapes:shapes/row_laws In_shapes:shapes/cell_laws In_shapes:shapes/side_laws In_shapes:shapes/held_laws In_shapes:shapes/in_laws count_laws spot_laws meet_laws corner_laws wall_laws seen_laws turn_laws rows_laws border_laws edge_plain lowest_laws arrow_laws edge_laws rule_plain rule_laws answer_plain answer_laws watershed_texts/place_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws"
[ "$(tr '\n' ' ' < repaired_outlines/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
capital() { printf '%s%s' "$(printf %s "${1:0:1}" | tr a-z A-Z)" "${1:1}"; }
# The name under which a line of order.txt is compiled, and its file.
name() { local m=${1##*/}; case $1 in In_*:*) m=${1%%:*}; m=i${m#I}__$(capital "${1##*/}") ;; esac; echo "$m"; }
place() { local m=${1#In_*:}; case $m in vox/*) echo "$vox/verification/library/${m#vox/}.ml" ;; */*) echo "$m.ml" ;; *) echo "repaired_outlines/$m.ml" ;; esac; }
groups=$(echo $files | tr ' ' '\n' | sed -n 's/^\(In_[a-z_]*\):.*/\1/p' | sort -u)
# trusted.py, marks.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run here, and is
# held in the same way.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
4cba3c1bfc78dfa5f8efd357b8edabf6aa7b8c37217af04d1937653cfb26681a repaired_outlines/marks.py
923e3ca818c839847c45129ed41c5faa0fe354cbf3aeacf9f540617b65519b6d repaired_outlines/model.py
951240eea454648613ad76cb999c2e8236b067b683191cbba8af59ebc041654c repaired_outlines/examples.py
3a2551e4f8b2a700d4db45242586cbd95938b943b17f4136a8c2a2f040f78d83 repaired_outlines/effects.py
e82abaa2b35c058e60bbf721e90c4081e51f9aa9d26e9e2a543bd05e63d111b5 repaired_outlines/runner_test.py
a5c07faf94d0876495f63d0cb7235c27f79a4f0208657f7537131e01089d27d4 repaired_outlines/long_lines.py
affeb945bf68fa9ce8b0aa891dfc527eede6373c9c2cf4e0346a69cb6ecd8b49 repaired_outlines/breaks.py
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/repaired_outlines/'; for m in $files; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo "^native/$m\\.ml:" ;; esac; done)
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: a file that is not in this list could stand for another one, as a compiled file does for the source of a test.
known=$(for m in $files run; do case $m in (*/*) ;; (*) echo $m.ml ;; esac; done; for m in against_reference breaks effects examples long_lines marks model runner_test; do echo $m.py; done; for m in order.txt build.sh README.md __pycache__; do echo $m; done)
strange=$(ls -A repaired_outlines | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in repaired_outlines areas trusted.py $(for m in $files run; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo ${m%/*} $m.ml ;; (*) echo repaired_outlines/$m.ml ;; esac; done | tr ' ' '\n' | sort -u) repaired_outlines/{marks,model,examples,effects,runner_test,long_lines,breaks}.py repaired_outlines/order.txt; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In the files of the proof each name is that of one thing. No file has the name of a module of the compiler or of another file, and none of this folder has a module,
# opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
library=$("$VOX" -where)
twice=$(for m in $files $groups run contract readers words letters premises; do name $m; done | tr A-Z a-z | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
for m in $files $groups run contract readers words letters premises; do
  b=$(name $m); [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $files run; do case $m in */*) continue ;; esac; f=repaired_outlines/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. The files of other folders are used as they are there. These
# are the checksums of the texts that were read, and each file of another folder in the list has to have one.
held=
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file has changed: $file $sum"; exit 1; }; held="$held $file "; done <<END
795dd0e1c4af87beab8b7bb0c5a83fcbda7a7f01c8088fb5bab51ec4b1170cec repaired_outlines/run.ml
b3276140516589ef1587a20af427d4a0cc839f7d244d8ecb93dfaacf74be454f ground/ground_spec.ml
6837c3b1c5507e2c3fbae6b2447b1abb6a22f64e4e251432877c7a31483ba0b6 overlaps/area_spec.ml
4723854834e6114ac294c08ffbdf1f8e2569660db1e72df46fbfa42af01eb0c4 shape_chains/land_spec.ml
25022b078957fa795915472689f10779ef8076668d4940db69331a1554914f70 shape_chains/quick_area.ml
3fd2807caa333b54329e469598aa14953a70478243de89f1a45c2108dec97e91 shapes/cell_laws.ml
30c0c87b802b4e56b4fbdb45ef957d0cdb834771cad3704321d31be1756e5ce1 shapes/cell_spec.ml
0c0fa1205a64870ca3bcdbfbce69e48a80a0df7ff2d8f8f5ceaef18e60bb49e6 shapes/distance_laws.ml
12b5628d35846c405b316efd85b279a7b3cada61284b4040667c949da3b4fd90 shapes/held_laws.ml
df96e6c9990ad87fb52710ecf89b7613c38e399495767cc618c507c8d6344223 shapes/in_laws.ml
ce81983e225462328f851d9c8e20d82ae42047763dd09aa387599812ba70d98d shapes/parity_laws.ml
14972e56a9e6e32b6b9e48f65ff4f51a1d4a13de0bb455462fa60f49b65240a9 shapes/point_laws.ml
b29dcc65128b269440e8e1d876e6debce30c68cfc807a2f5b7744325c36b9973 shapes/row_laws.ml
ee10eb99ec19e8a08d7c7b86e236142a0ae09f5b8f572d06d0e4e3c1c620f13a shapes/shape_spec.ml
ac2e4781c4ac881938bbdca11e9694263d05965c8779f27caecd52b61baac43c shapes/side_laws.ml
5d524e88c80258edaedf7175b86d9e86211412691c987c843f3da31306a23aa1 shapes/slab_laws.ml
3f477aa3dc287ea6886a23a4a8b9cb168495352a39cd037e4004064deb75b8c1 shapes/sort_laws.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
779628b06e36ce5b7384d639de84020a57902c7dea745957d22fd17e4456aa93 zones/maps_spec.ml
a966c49817f82aeae23810fb1ecff436cff5ca1aa893ca6560c3f2e811d6e4b9 zones/real_spec.ml
29bfe082709f293a0bf68a594a0436fc806f3699bd708444103c2be6e08efbc8 zones/walk_spec.ml
END
for m in $files; do m=${m#In_*:}; case $m in vox/*) ;; */*) case $held in *" $m.ml "*) ;; *) echo "no checksum for $m.ml"; exit 1 ;; esac ;; esac; done
# The second program by another author is compared by against_reference.py, at the end. It may be here with the one text that was read, whose
# checksum stands behind [reference=], and with no other.
reference=c16b2ff3ddcf898938532ee0f55e754c1463785907c927c023d917aa1519c384
if [ -e repaired_outlines/against_reference.py ] || [ -L repaired_outlines/against_reference.py ]; then
  sum=$(shasum -a 256 repaired_outlines/against_reference.py | cut -d ' ' -f 1); [ -n "$reference" ] && [ ! -L repaired_outlines/against_reference.py ] && [ "$sum" = "$reference" ] || { echo "against_reference.py is another one: $sum"; exit 1; }; fi
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of ten of its files.
arrays=$(for m in $files; do case $m in (vox/*) cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml ;; esac; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program gives, one after the
# other until there is none, are those of the definition; each is right by the second statement for the line of the input in its place; no other lines are; and an input
# can be cut into lines, and a line into words, in this way only. The second statement takes the edges of an outline from the definition, and readers.ml says what they are:
# the four conditions of the rule, for each outline, each fill and each point of the plane.
cat > $out/contract.ml <<'END'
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

(* The types of a question. Each value of them is made of any parts: a corner of two numbers, an outline of lists of lists of lists of corners. *)
let (corner_of @ total) (x : Bigint.t) (y : Bigint.t) : Area_spec.corner = { Area_spec.x; y }
let (outline_of @ total) (o : Area_spec.corner list list list) : Land_spec.outline = o
let (question_of @ total) (fill : Bigint.t) (lands : Land_spec.outline option list) : Asked_form.question = { Asked_form.fill; lands }
(* How many things a list has. *)
let (many_is @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> {u : unit | Land_spec.many l === (match l with [] -> 0Z | _ :: r -> Bigint.( + ) 1Z (Land_spec.many r))} = fun l -> Land_spec.many_def l
(* The format: the line of a question is read as this question, and a line in which a question is read is the line of it. *)
let (written_is_read @ total) (q : Asked_form.question) : {u : unit | Reading.question_in (Asked_form.asked q) === Asked_form.Question q} = Reading.question_back q
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Reading.question_in l with Asked_form.Question q -> l === Asked_form.asked q | Asked_form.Nothing -> true} = Reading.line_is_asked l
(* What is given for a question is right for it, and nothing else is. *)
let (right_for_it @ total) (q : Asked_form.question) : {u : unit | Rule_plain.right_for q (Question_spec.reply (Asked_form.asked q))} = Answer_laws.reply_is q
let (no_other_for_it @ total) (q : Asked_form.question) (a : {a : Bigint.t option list | Rule_plain.right_for q a}) : {u : unit | a === Question_spec.reply (Asked_form.asked q)} =
  Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Rule_laws.question_right q a
END
cat > $out/readers.ml <<'END'
(* What the answers are, for a reader: for outlines of any length, in each of the three ways. The second statement takes the edges from the definition, by the name [Edge_spec.repaired],
   and here is what they are. No word of the way in which they are found is used. *)
open Bigint

(* A point of the plane is x / n, y / n, for any whole numbers x and y and any n above 0, so each point whose coordinates are fractions is one. *)
let (point_at @ total) (x : t) (y : t) (n : {n : t | 0Z < n}) : {w : Edge_plain.location | w.In_shapes__Sort_laws.x_ = x && w.In_shapes__Sort_laws.y_ = y && w.In_shapes__Sort_laws.n_ = n} = { In_shapes__Sort_laws.x_ = x; y_ = y; n_ = n }

(* {1 The four conditions} *)

(* 1. For each point the edges that count for it and go north, less those that go south, are 1 when it is in the outline by shapes section 2, and 0 when it is not. This holds for the points on a
   line or on an edge too, with the words that [crosses] has for them. *)
let (once_round_each_point_inside @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (w : Edge_plain.location) :
    {u : unit | Edge_plain.turns_at (Edge_spec.repaired fill o) w = (if Edge_plain.is_in_shape fill o w then 1Z else 0Z)} = Edge_laws.turns_told fill o w; Edge_plain.counted_if_def (Edge_plain.is_in_shape fill o w)
(* 2. At each point as many edges begin as end. *)
let (as_many_begin_as_end @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (w : Edge_plain.location) :
    {u : unit | let l = Edge_spec.repaired fill o in Edge_plain.begin_at l w = Edge_plain.end_at l w} = Edge_laws.begin_and_end fill o w
(* 3. A point that two edges have is an end of both, and no edge ends where it begins. *)
let (two_meet_at_ends_only @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (w : Edge_plain.location) (i : t) (j : {j : t | i <> j})
    (a : {a : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) i === Some a}) (b : {b : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) j === Some b && Edge_plain.has_point a w && Edge_plain.has_point b w}) :
    {u : unit | (Edge_plain.begins_at a w || Edge_plain.ends_at a w) && (Edge_plain.begins_at b w || Edge_plain.ends_at b w)} = Edge_laws.two_apart fill o w i j a b
let (each_has_a_length @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (w : Edge_plain.location) (i : t) (a : {a : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) i === Some a}) :
    {u : unit | not (Edge_plain.begins_at a w && Edge_plain.ends_at a w)} = Edge_laws.has_length fill o w i a
(* 4. Where one edge ends and one begins, and no other does, they are not in one line. *)
let (no_corner_is_straight @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (w : Edge_plain.location) (i : t) (j : t) (a : {a : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) i === Some a})
    (b : {b : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) j === Some b}) (meet : {u : unit | let l = Edge_spec.repaired fill o in Edge_plain.ends_at a w && Edge_plain.begins_at b w && Edge_plain.begin_at l w = 1Z && Edge_plain.end_at l w = 1Z}) :
    {u : unit | not (Edge_plain.one_direction a b)} = ignore (meet : unit); Edge_laws.bent fill o w i j a b

(* {1 How they are written} *)

(* Each corner is two fractions in lowest terms, with a number above 0 below the line, and the edges are in the order of the rule. *)
let (in_lowest_terms_and_in_order @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) : {u : unit | let l = Edge_spec.repaired fill o in Edge_plain.all_lowest l && Edge_plain.all_in_order l} = Edge_laws.corners_lowest fill o; Edge_laws.edges_in_order fill o
(* An edge ends where another one begins, so one can walk along them. *)
let (another_goes_on @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (i : t) (a : {a : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) i === Some a}) :
    {j : t | j <> i && (match Edge_plain.edge_at (Edge_spec.repaired fill o) j with None -> false | Some b -> Edge_plain.begins_at b (Edge_plain.spot_of a.Edge_spec.to_))} = Answer_laws.goes_on fill o i a
(* An outline without an edge has no point inside. *)
let (without_edges_nothing_is_inside @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (w : Edge_plain.location) : {u : unit | match Edge_spec.repaired fill o with [] -> not (Edge_plain.is_in_shape fill o w) | _ -> true} =
  if Edge_plain.is_in_shape fill o w then Answer_laws.nothing_inside fill o w else ()

(* {1 Where they stand}  The values of outline number [i] of a question, from 1 on, begin at the place [Answer_plain.place_of q i]: its reason, how many edges it has, and 8 values for each. *)

let (values_of_an_outline @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline option | Answer_plain.outline_at q.Asked_form.lands i === Some o}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in let p = Answer_plain.place_of q i in let l = Rule_plain.edges_of q.Asked_form.fill o in
      not (Plain.out a 0Z === Some 0Z) || Plain.out a p === Some (match o with None -> 1Z | Some _ -> (match l with [] -> 2Z | _ -> 0Z)) && Plain.out a (p + 1Z) === Some (Edge_spec.length l)} =
  Answer_laws.told_at q i; let a = Question_spec.reply (Asked_form.asked q) in let p = Answer_plain.place_of q i in let l = Rule_plain.edges_of q.Asked_form.fill o in Rule_plain.outline_told_def q.Asked_form.fill a p o; Rule_plain.reason_is_def a p o (Edge_spec.length l);
  Edge_spec.length_def l; Edge_spec.length_up l; (match l with [] -> () | _ :: r -> Edge_spec.length_up r); Plain.gives_def a p (match o with None -> 1Z | Some _ -> if Edge_spec.length l = 0Z then 2Z else 0Z); Plain.gives_def a (p + 1Z) (Edge_spec.length l)
let (values_of_an_edge @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline option | Answer_plain.outline_at q.Asked_form.lands i === Some o}) (j : t)
    (e : {e : Edge_spec.arrow | Edge_plain.edge_at (Rule_plain.edges_of q.Asked_form.fill o) j === Some e}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in let p = Answer_plain.place_of q i + 2Z + 8Z * j in let c = e.Edge_spec.from_ in let d = e.Edge_spec.to_ in
      not (Plain.out a 0Z === Some 0Z) || Plain.out a p === Some c.Edge_spec.px.Area_spec.n && Plain.out a (p + 1Z) === Some c.Edge_spec.px.Area_spec.d && Plain.out a (p + 2Z) === Some c.Edge_spec.py.Area_spec.n && Plain.out a (p + 3Z) === Some c.Edge_spec.py.Area_spec.d
        && Plain.out a (p + 4Z) === Some d.Edge_spec.px.Area_spec.n && Plain.out a (p + 5Z) === Some d.Edge_spec.px.Area_spec.d && Plain.out a (p + 6Z) === Some d.Edge_spec.py.Area_spec.n && Plain.out a (p + 7Z) === Some d.Edge_spec.py.Area_spec.d} =
  Answer_laws.told_at q i; Answer_laws.reply_is q; let a = Question_spec.reply (Asked_form.asked q) in let p = Answer_plain.place_of q i in let l = Rule_plain.edges_of q.Asked_form.fill o in Rule_plain.outline_told_def q.Asked_form.fill a p o;
  if Rule_plain.why_refused q = 0Z then begin
    let m = p + 2Z + 8Z * j in Answer_laws.edge_at_told a (p + 2Z) l j e; Rule_plain.edge_told_def a m e; let c = e.Edge_spec.from_ in let d = e.Edge_spec.to_ in
    Rule_plain.fraction_at_def a m c.Edge_spec.px; Rule_plain.fraction_at_def a (m + 2Z) c.Edge_spec.py; Rule_plain.fraction_at_def a (m + 4Z) d.Edge_spec.px; Rule_plain.fraction_at_def a (m + 6Z) d.Edge_spec.py;
    Plain.gives_def a m c.Edge_spec.px.Area_spec.n; Plain.gives_def a (m + 1Z) c.Edge_spec.px.Area_spec.d; Plain.gives_def a (m + 2Z) c.Edge_spec.py.Area_spec.n; Plain.gives_def a (m + 3Z) c.Edge_spec.py.Area_spec.d;
    Plain.gives_def a (m + 4Z) d.Edge_spec.px.Area_spec.n; Plain.gives_def a (m + 5Z) d.Edge_spec.px.Area_spec.d; Plain.gives_def a (m + 6Z) d.Edge_spec.py.Area_spec.n; Plain.gives_def a (m + 7Z) d.Edge_spec.py.Area_spec.d end else ()
(* One outline is in two questions with one [fill]. It has the same values, wherever it stands and whatever the others are. *)
let (each_outline_alone @ total) (q : Asked_form.question) (r : {r : Asked_form.question | r.Asked_form.fill = q.Asked_form.fill}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j})
    (o : {o : Land_spec.outline option | Answer_plain.outline_at q.Asked_form.lands i === Some o && Answer_plain.outline_at r.Asked_form.lands j === Some o}) (k : {k : t | 0Z <= k && k < Rule_plain.how_wide q.Asked_form.fill o}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in let b = Question_spec.reply (Asked_form.asked r) in
      not (Plain.out a 0Z === Some 0Z) || not (Plain.out b 0Z === Some 0Z) || Plain.out a (Answer_plain.place_of q i + k) === Plain.out b (Answer_plain.place_of r j + k)} = Answer_laws.alone_told q r i j o k
END
cat > $out/words.ml <<'END'
open Bigint
let (rule_plain_fraction_at @ total) (a : t option list) (i : t) (f : Area_spec.fraction) : {ok : unit | Rule_plain.fraction_at a i f === (Plain.gives a i f.Area_spec.n && Plain.gives a (i + 1Z) f.Area_spec.d)} = Rule_plain.fraction_at_def a i f
let (rule_plain_edge_told @ total) (a : t option list) (i : t) (e : Edge_spec.arrow) : {ok : unit | Rule_plain.edge_told a i e === (Rule_plain.fraction_at a i e.Edge_spec.from_.Edge_spec.px && Rule_plain.fraction_at a (i + 2Z) e.Edge_spec.from_.Edge_spec.py && Rule_plain.fraction_at a (i + 4Z) e.Edge_spec.to_.Edge_spec.px && Rule_plain.fraction_at a (i + 6Z) e.Edge_spec.to_.Edge_spec.py)} = Rule_plain.edge_told_def a i e
let (rule_plain_edges_from @ total) (a : t option list) (i : t) (l : Edge_spec.arrow list) : {ok : unit | Rule_plain.edges_from a i l === (match l with [] -> true | e :: r -> Rule_plain.edge_told a i e && Rule_plain.edges_from a (i + 8Z) r)} = Rule_plain.edges_from_def a i l
let (rule_plain_edges_of @ total) (fill : t) (o : Land_spec.outline option) : {ok : unit | Rule_plain.edges_of fill o === (match o with None -> [] | Some o -> Edge_spec.repaired (Question_spec.fill_of fill) (Question_spec.shape_of o))} = Rule_plain.edges_of_def fill o
let (rule_plain_how_wide @ total) (fill : t) (o : Land_spec.outline option) : {ok : unit | Rule_plain.how_wide fill o === (2Z + 8Z * Edge_spec.length (Rule_plain.edges_of fill o))} = Rule_plain.how_wide_def fill o
let (rule_plain_reason_is @ total) (a : t option list) (i : t) (o : Land_spec.outline option) (edges : t) : {ok : unit | Rule_plain.reason_is a i o edges === (Plain.gives a i (match o with None -> 1Z | Some _ -> if edges = 0Z then 2Z else 0Z))} = Rule_plain.reason_is_def a i o edges
let (rule_plain_outline_told @ total) (fill : t) (a : t option list) (i : t) (o : Land_spec.outline option) : {ok : unit | Rule_plain.outline_told fill a i o === (let l = Rule_plain.edges_of fill o in Rule_plain.reason_is a i o (Edge_spec.length l) && Plain.gives a (i + 1Z) (Edge_spec.length l) && Rule_plain.edges_from a (i + 2Z) l)} = Rule_plain.outline_told_def fill a i o
let (rule_plain_outlines_told @ total) (fill : t) (a : t option list) (i : t) (l : Land_spec.outline option list) : {ok : unit | Rule_plain.outlines_told fill a i l === (match l with [] -> Plain.size a = i | o :: r -> Rule_plain.outline_told fill a i o && Rule_plain.outlines_told fill a (i + Rule_plain.how_wide fill o) r)} = Rule_plain.outlines_told_def fill a i l
let (rule_plain_some_outside @ total) (l : Land_spec.outline option list) : {ok : unit | Rule_plain.some_outside l === (match l with [] -> false | o :: r -> Rule_plain.some_outside r || (match o with None -> false | Some o -> not (Land_spec.land_fits o)))} = Rule_plain.some_outside_def l
let (rule_plain_things_in @ total) (l : Land_spec.outline option list) : {ok : unit | Rule_plain.things_in l === (match l with [] -> 0Z | o :: r -> Rule_plain.things_in r + (match o with None -> 0Z | Some o -> Land_spec.land_size o))} = Rule_plain.things_in_def l
let (rule_plain_why_refused @ total) (q : Asked_form.question) : {ok : unit | Rule_plain.why_refused q === (if q.Asked_form.fill <> 0Z && q.Asked_form.fill <> 1Z && q.Asked_form.fill <> 2Z then 11Z else if 1_000_000Z < Land_spec.many q.Asked_form.lands || 100_000_000Z < Rule_plain.things_in q.Asked_form.lands then 12Z else if Rule_plain.some_outside q.Asked_form.lands then 13Z else 0Z)} = Rule_plain.why_refused_def q
let (rule_plain_right_for @ total) (q : Asked_form.question) (a : t option list) : {ok : unit | Rule_plain.right_for q a === (let why = Rule_plain.why_refused q in if why <> 0Z then Plain.alone a why else Plain.gives a 0Z 0Z && Rule_plain.outlines_told q.Asked_form.fill a 1Z q.Asked_form.lands)} = Rule_plain.right_for_def q a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Reading.question_in l with Asked_form.Nothing -> Plain.alone a 2Z | Asked_form.Question q -> Rule_plain.right_for q a)} = Rule_plain.right_def l a
let (edge_plain_whole_of @ total) (d : t) : {ok : unit | Edge_plain.whole_of d === (if 0Z < d then d else 1Z)} = Edge_plain.whole_of_def d
let (edge_plain_spot_of @ total) (p : Edge_spec.point) : {ok : unit | Edge_plain.spot_of p === (let d = p.Edge_spec.px.Area_spec.d * p.Edge_spec.py.Area_spec.d in
  { In_shapes__Sort_laws.x_ = p.Edge_spec.px.Area_spec.n * p.Edge_spec.py.Area_spec.d; y_ = p.Edge_spec.py.Area_spec.n * p.Edge_spec.px.Area_spec.d; n_ = Edge_plain.whole_of d })} = Edge_plain.spot_of_def p
let (edge_plain_laid_out @ total) (a : Edge_spec.arrow) (w : Edge_plain.location) : {ok : unit | Edge_plain.laid_out a w === (let p = Edge_plain.spot_of a.Edge_spec.from_ in let q = Edge_plain.spot_of a.Edge_spec.to_ in let n = w.In_shapes__Sort_laws.n_ in let i = p.In_shapes__Sort_laws.n_ in let j = q.In_shapes__Sort_laws.n_ in
  { Edge_plain.edge_ = { In_shapes__Shape_spec.a = { In_shapes__Shape_spec.x = p.In_shapes__Sort_laws.x_ * (j * n); In_shapes__Shape_spec.y = p.In_shapes__Sort_laws.y_ * (j * n) }; In_shapes__Shape_spec.b = { In_shapes__Shape_spec.x = q.In_shapes__Sort_laws.x_ * (i * n); In_shapes__Shape_spec.y = q.In_shapes__Sort_laws.y_ * (i * n) } }; Edge_plain.at_ = { In_shapes__Shape_spec.x = w.In_shapes__Sort_laws.x_ * (i * j); In_shapes__Shape_spec.y = w.In_shapes__Sort_laws.y_ * (i * j) } })} = Edge_plain.laid_out_def a w
let (edge_plain_same_point @ total) (c : In_shapes__Shape_spec.corner) (d : In_shapes__Shape_spec.corner) : {ok : unit | Edge_plain.same_point c d === (c.In_shapes__Shape_spec.x = d.In_shapes__Shape_spec.x && c.In_shapes__Shape_spec.y = d.In_shapes__Shape_spec.y)} = Edge_plain.same_point_def c d
let (edge_plain_counted_if @ total) (b : bool) : {ok : unit | Edge_plain.counted_if b === (if b then 1Z else 0Z)} = Edge_plain.counted_if_def b
let (edge_plain_turn_at @ total) (a : Edge_spec.arrow) (w : Edge_plain.location) : {ok : unit | Edge_plain.turn_at a w === (let l = Edge_plain.laid_out a w in if In_shapes__Shape_spec.crosses l.Edge_plain.edge_ l.Edge_plain.at_.In_shapes__Shape_spec.x l.Edge_plain.at_.In_shapes__Shape_spec.y then In_shapes__Shape_spec.climb l.Edge_plain.edge_ else 0Z)} = Edge_plain.turn_at_def a w
let (edge_plain_begins_at @ total) (a : Edge_spec.arrow) (w : Edge_plain.location) : {ok : unit | Edge_plain.begins_at a w === (let l = Edge_plain.laid_out a w in Edge_plain.same_point l.Edge_plain.edge_.In_shapes__Shape_spec.a l.Edge_plain.at_)} = Edge_plain.begins_at_def a w
let (edge_plain_ends_at @ total) (a : Edge_spec.arrow) (w : Edge_plain.location) : {ok : unit | Edge_plain.ends_at a w === (let l = Edge_plain.laid_out a w in Edge_plain.same_point l.Edge_plain.edge_.In_shapes__Shape_spec.b l.Edge_plain.at_)} = Edge_plain.ends_at_def a w
let (edge_plain_has_point @ total) (a : Edge_spec.arrow) (w : Edge_plain.location) : {ok : unit | Edge_plain.has_point a w === (let l = Edge_plain.laid_out a w in In_shapes__Shape_spec.on_edge l.Edge_plain.edge_ l.Edge_plain.at_.In_shapes__Shape_spec.x l.Edge_plain.at_.In_shapes__Shape_spec.y)} = Edge_plain.has_point_def a w
let (edge_plain_turns_at @ total) (l : Edge_spec.arrow list) (w : Edge_plain.location) : {ok : unit | Edge_plain.turns_at l w === (match l with [] -> 0Z | a :: rest -> Edge_plain.turn_at a w + Edge_plain.turns_at rest w)} = Edge_plain.turns_at_def l w
let (edge_plain_begin_at @ total) (l : Edge_spec.arrow list) (w : Edge_plain.location) : {ok : unit | Edge_plain.begin_at l w === (match l with [] -> 0Z | a :: rest -> Edge_plain.counted_if (Edge_plain.begins_at a w) + Edge_plain.begin_at rest w)} = Edge_plain.begin_at_def l w
let (edge_plain_end_at @ total) (l : Edge_spec.arrow list) (w : Edge_plain.location) : {ok : unit | Edge_plain.end_at l w === (match l with [] -> 0Z | a :: rest -> Edge_plain.counted_if (Edge_plain.ends_at a w) + Edge_plain.end_at rest w)} = Edge_plain.end_at_def l w
let (edge_plain_have_point @ total) (l : Edge_spec.arrow list) (w : Edge_plain.location) : {ok : unit | Edge_plain.have_point l w === (match l with [] -> 0Z | a :: rest -> Edge_plain.counted_if (Edge_plain.has_point a w) + Edge_plain.have_point rest w)} = Edge_plain.have_point_def l w
let (edge_plain_edge_at @ total) (l : Edge_spec.arrow list) (i : t) : {ok : unit | Edge_plain.edge_at l i === (match l with [] -> None | a :: rest -> if i = 0Z then Some a else Edge_plain.edge_at rest (i - 1Z))} = Edge_plain.edge_at_def l i
let (edge_plain_one_direction @ total) (a : Edge_spec.arrow) (b : Edge_spec.arrow) : {ok : unit | Edge_plain.one_direction a b === (let e = (Edge_plain.laid_out a (Edge_plain.spot_of a.Edge_spec.from_)).Edge_plain.edge_ in let f = (Edge_plain.laid_out b (Edge_plain.spot_of b.Edge_spec.from_)).Edge_plain.edge_ in (e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x) * (f.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y - f.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y) = (e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y) * (f.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x - f.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x))} = Edge_plain.one_direction_def a b
let (edge_plain_is_in_shape @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (w : Edge_plain.location) : {ok : unit | Edge_plain.is_in_shape fill o w === (In_shapes__Shape_spec.is_filled fill (In_shapes__Shape_spec.outline_times w.In_shapes__Sort_laws.n_ o) w.In_shapes__Sort_laws.x_ w.In_shapes__Sort_laws.y_)} = Edge_plain.is_in_shape_def fill o w
let (edge_plain_is_lowest @ total) (f : Area_spec.fraction) : {ok : unit | Edge_plain.is_lowest f === (0Z < f.Area_spec.d && Area_spec.divisor (if f.Area_spec.n < 0Z then 0Z - f.Area_spec.n else f.Area_spec.n) f.Area_spec.d = 1Z)} = Edge_plain.is_lowest_def f
let (edge_plain_all_lowest @ total) (l : Edge_spec.arrow list) : {ok : unit | Edge_plain.all_lowest l === (match l with [] -> true | a :: rest -> Edge_plain.is_lowest a.Edge_spec.from_.Edge_spec.px && Edge_plain.is_lowest a.Edge_spec.from_.Edge_spec.py && Edge_plain.is_lowest a.Edge_spec.to_.Edge_spec.px && Edge_plain.is_lowest a.Edge_spec.to_.Edge_spec.py && Edge_plain.all_lowest rest)} = Edge_plain.all_lowest_def l
let (edge_plain_all_in_order @ total) (l : Edge_spec.arrow list) : {ok : unit | Edge_plain.all_in_order l === (match l with [] -> true | a :: rest -> (match rest with [] -> true | b :: _ -> Edge_spec.not_after a b) && Edge_plain.all_in_order rest)} = Edge_plain.all_in_order_def l
let (answer_plain_outline_at @ total) (l : Land_spec.outline option list) (i : t) : {ok : unit | Answer_plain.outline_at l i === (match l with [] -> None | o :: r -> if i = 1Z then Some o else Answer_plain.outline_at r (i - 1Z))} = Answer_plain.outline_at_def l i
let (answer_plain_place_from @ total) (fill : t) (p : t) (l : Land_spec.outline option list) (i : t) : {ok : unit | Answer_plain.place_from fill p l i === (match l with [] -> p | o :: r -> if i = 1Z then p else Answer_plain.place_from fill (p + Rule_plain.how_wide fill o) r (i - 1Z))} = Answer_plain.place_from_def fill p l i
let (answer_plain_place_of @ total) (q : Asked_form.question) (i : t) : {ok : unit | Answer_plain.place_of q i === (Answer_plain.place_from q.Asked_form.fill 1Z q.Asked_form.lands i)} = Answer_plain.place_of_def q i
let (asked_form_asked @ total) (q : Asked_form.question) : {ok : unit | Asked_form.asked q === (Word_spec.Word (Some 6Z) :: Word_spec.Word (Some q.Asked_form.fill) :: Word_spec.Word (Some (Land_spec.many q.Asked_form.lands)) :: Asked_form.put_lands q.Asked_form.lands [])} = Asked_form.asked_def q
let (plain_gives @ total) (a : t option list) (o : t) (v : t) : {ok : unit | Plain.gives a o v === (match Plain.out a o with Some w -> w = v | None -> false)} = Plain.gives_def a o v
let (question_spec_fill_of @ total) (fill : t) : {ok : unit | Question_spec.fill_of fill === (if fill = 0Z then In_shapes__Shape_spec.Odd else if fill = 1Z then In_shapes__Shape_spec.Round else In_shapes__Shape_spec.Side)} = Question_spec.fill_of_def fill
let (question_spec_shape_of @ total) (o : Land_spec.outline) : {ok : unit | Question_spec.shape_of o === (match o with [] -> [] | p :: s -> Question_spec.part_of p :: Question_spec.shape_of s)} = Question_spec.shape_of_def o
let (edge_spec_length @ total) (l : Edge_spec.arrow list) : {ok : unit | Edge_spec.length l === (match l with [] -> 0Z | _ :: rest -> 1Z + Edge_spec.length rest)} = Edge_spec.length_def l
let (plain_size @ total) (a : t option list) : {ok : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (land_spec_land_fits @ total) (o : Land_spec.outline) : {ok : unit | Land_spec.land_fits o === (match o with [] -> true | p :: s -> Land_spec.part_fits p && Land_spec.land_fits s)} = Land_spec.land_fits_def o
let (land_spec_land_size @ total) (o : Land_spec.outline) : {ok : unit | Land_spec.land_size o === (match o with [] -> 0Z | p :: s -> 1Z + Land_spec.part_size p + Land_spec.land_size s)} = Land_spec.land_size_def o
let (plain_alone @ total) (a : t option list) (why : t) : {ok : unit | Plain.alone a why === (Plain.size a = 1Z && Plain.gives a 0Z why)} = Plain.alone_def a why
let (shape_spec_crosses @ total) (e : In_shapes__Shape_spec.edge) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.crosses e x y === (if y < e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y then (if y < e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y then false else In_shapes__Shape_spec.left e x y < 0Z) else if y < e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y then 0Z < In_shapes__Shape_spec.left e x y else false)} = In_shapes__Shape_spec.crosses_def e x y
let (shape_spec_climb @ total) (e : In_shapes__Shape_spec.edge) : {ok : unit | In_shapes__Shape_spec.climb e === (if e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y < e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y then 1Z else -1Z)} = In_shapes__Shape_spec.climb_def e
let (shape_spec_on_edge @ total) (e : In_shapes__Shape_spec.edge) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.on_edge e x y === (In_shapes__Shape_spec.left e x y = 0Z && In_shapes__Shape_spec.least e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x <= x && x <= In_shapes__Shape_spec.most e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x && In_shapes__Shape_spec.least e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y <= y && y <= In_shapes__Shape_spec.most e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y)} = In_shapes__Shape_spec.on_edge_def e x y
let (shape_spec_is_filled @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.is_filled fill o x y === (match fill with In_shapes__Shape_spec.Odd -> In_shapes__Shape_spec.in_outline o x y | In_shapes__Shape_spec.Round -> In_shapes__Shape_spec.in_round o x y | In_shapes__Shape_spec.Side -> 1Z <= In_shapes__Shape_spec.side_sum o x y)} = In_shapes__Shape_spec.is_filled_def fill o x y
let (shape_spec_outline_times @ total) (n : t) (o : In_shapes__Shape_spec.outline) : {ok : unit | In_shapes__Shape_spec.outline_times n o === (match o with [] -> [] | p :: rest -> In_shapes__Shape_spec.part_times n p :: In_shapes__Shape_spec.outline_times n rest)} = In_shapes__Shape_spec.outline_times_def n o
let (area_spec_divisor @ total) (a : t) (b : t) : {ok : unit | Area_spec.divisor a b === (if 0Z < b then Area_spec.divisor b (a mod b) else a)} = Area_spec.divisor_def a b
let (edge_spec_not_after @ total) (a : Edge_spec.arrow) (b : Edge_spec.arrow) : {ok : unit | Edge_spec.not_after a b === (let p = a.Edge_spec.from_ in let q = b.Edge_spec.from_ in let r = a.Edge_spec.to_ in let s = b.Edge_spec.to_ in
  if Edge_spec.is_less p.Edge_spec.py q.Edge_spec.py then true else if Edge_spec.is_less q.Edge_spec.py p.Edge_spec.py then false
  else if Edge_spec.is_less p.Edge_spec.px q.Edge_spec.px then true else if Edge_spec.is_less q.Edge_spec.px p.Edge_spec.px then false
  else if Edge_spec.is_less r.Edge_spec.py s.Edge_spec.py then true else if Edge_spec.is_less s.Edge_spec.py r.Edge_spec.py then false
  else not (Edge_spec.is_less s.Edge_spec.px r.Edge_spec.px))} = Edge_spec.not_after_def a b
let (asked_form_put_lands @ total) (n : Land_spec.outline option list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_lands n l === (match n with [] -> l | o :: r -> Land_spec.put_land o (Asked_form.put_lands r l))} = Asked_form.put_lands_def n l
let (plain_out @ total) (a : t option list) (i : t) : {ok : unit | Plain.out a i === (match a with [] -> None | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (question_spec_part_of @ total) (p : Land_spec.part) : {ok : unit | Question_spec.part_of p === (match p with [] -> [] | r :: s -> Question_spec.ring_of r :: Question_spec.part_of s)} = Question_spec.part_of_def p
let (land_spec_part_fits @ total) (p : Land_spec.part) : {ok : unit | Land_spec.part_fits p === (match p with [] -> true | r :: s -> Land_spec.ring_fits r && Land_spec.part_fits s)} = Land_spec.part_fits_def p
let (land_spec_part_size @ total) (p : Land_spec.part) : {ok : unit | Land_spec.part_size p === (match p with [] -> 0Z | r :: s -> 1Z + Land_spec.many r + Land_spec.part_size s)} = Land_spec.part_size_def p
let (shape_spec_left @ total) (e : In_shapes__Shape_spec.edge) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.left e x y === ((e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x) * (y - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y) - (e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y) * (x - e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x))} = In_shapes__Shape_spec.left_def e x y
let (shape_spec_least @ total) (p : t) (q : t) : {ok : unit | In_shapes__Shape_spec.least p q === (if q < p then q else p)} = In_shapes__Shape_spec.least_def p q
let (shape_spec_most @ total) (p : t) (q : t) : {ok : unit | In_shapes__Shape_spec.most p q === (if p < q then q else p)} = In_shapes__Shape_spec.most_def p q
let (shape_spec_in_outline @ total) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.in_outline o x y === (match o with [] -> false | p :: rest -> In_shapes__Shape_spec.in_part p x y || In_shapes__Shape_spec.in_outline rest x y)} = In_shapes__Shape_spec.in_outline_def o x y
let (shape_spec_in_round @ total) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.in_round o x y === (match o with [] -> false | p :: rest -> (match p with [] -> false | r :: holes -> In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y <> 0Z && In_shapes__Shape_spec.still holes x y) || In_shapes__Shape_spec.in_round rest x y)} = In_shapes__Shape_spec.in_round_def o x y
let (shape_spec_side_sum @ total) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.side_sum o x y === (match o with [] -> 0Z | p :: rest -> (match p with [] -> 0Z | r :: holes -> In_shapes__Shape_spec.direction r * In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y - In_shapes__Shape_spec.holes_sum holes x y) + In_shapes__Shape_spec.side_sum rest x y)} = In_shapes__Shape_spec.side_sum_def o x y
let (shape_spec_part_times @ total) (n : t) (p : In_shapes__Shape_spec.part) : {ok : unit | In_shapes__Shape_spec.part_times n p === (match p with [] -> [] | r :: rest -> In_shapes__Shape_spec.ring_times n r :: In_shapes__Shape_spec.part_times n rest)} = In_shapes__Shape_spec.part_times_def n p
let (edge_spec_is_less @ total) (a : Area_spec.fraction) (b : Area_spec.fraction) : {ok : unit | Edge_spec.is_less a b === (a.Area_spec.n * b.Area_spec.d < b.Area_spec.n * a.Area_spec.d)} = Edge_spec.is_less_def a b
let (land_spec_put_land @ total) (o : Land_spec.outline option) (l : Word_spec.word list) : {ok : unit | Land_spec.put_land o l === (match o with None -> Word_spec.Word None :: l | Some o -> Land_spec.put_outline o l)} = Land_spec.put_land_def o l
let (question_spec_ring_of @ total) (r : Land_spec.ring) : {ok : unit | Question_spec.ring_of r === (match r with [] -> [] | c :: s -> Question_spec.corner_of c :: Question_spec.ring_of s)} = Question_spec.ring_of_def r
let (land_spec_ring_fits @ total) (r : Land_spec.ring) : {ok : unit | Land_spec.ring_fits r === (match r with [] -> true | c :: s -> Land_spec.is_place c && Land_spec.ring_fits s)} = Land_spec.ring_fits_def r
let (shape_spec_in_part @ total) (p : In_shapes__Shape_spec.part) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.in_part p x y === (match p with [] -> false | r :: rest -> In_shapes__Shape_spec.differ (In_shapes__Shape_spec.odd_crossed (In_shapes__Shape_spec.ring_edges r) x y) (In_shapes__Shape_spec.in_part rest x y))} = In_shapes__Shape_spec.in_part_def p x y
let (shape_spec_turns @ total) (l : In_shapes__Shape_spec.edge list) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.turns l x y === (match l with [] -> 0Z | e :: rest -> In_shapes__Shape_spec.turns rest x y + (if In_shapes__Shape_spec.crosses e x y then In_shapes__Shape_spec.climb e else 0Z))} = In_shapes__Shape_spec.turns_def l x y
let (shape_spec_ring_edges @ total) (r : In_shapes__Shape_spec.ring) : {ok : unit | In_shapes__Shape_spec.ring_edges r === (match r with [] -> [] | c :: rest -> In_shapes__Shape_spec.path c c rest)} = In_shapes__Shape_spec.ring_edges_def r
let (shape_spec_still @ total) (holes : In_shapes__Shape_spec.part) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.still holes x y === (match holes with [] -> true | r :: rest -> In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y = 0Z && In_shapes__Shape_spec.still rest x y)} = In_shapes__Shape_spec.still_def holes x y
let (shape_spec_direction @ total) (r : In_shapes__Shape_spec.ring) : {ok : unit | In_shapes__Shape_spec.direction r === (if 0Z < In_shapes__Shape_spec.circling (In_shapes__Shape_spec.ring_edges r) then 1Z else -1Z)} = In_shapes__Shape_spec.direction_def r
let (shape_spec_holes_sum @ total) (holes : In_shapes__Shape_spec.part) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.holes_sum holes x y === (match holes with [] -> 0Z | r :: rest -> In_shapes__Shape_spec.direction r * In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y + In_shapes__Shape_spec.holes_sum rest x y)} = In_shapes__Shape_spec.holes_sum_def holes x y
let (shape_spec_ring_times @ total) (n : t) (r : In_shapes__Shape_spec.ring) : {ok : unit | In_shapes__Shape_spec.ring_times n r === (match r with [] -> [] | c :: rest -> In_shapes__Shape_spec.corner_times n c :: In_shapes__Shape_spec.ring_times n rest)} = In_shapes__Shape_spec.ring_times_def n r
let (land_spec_put_outline @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_outline o l === (Word_spec.Word (Some (Land_spec.many o)) :: Land_spec.put_parts o l)} = Land_spec.put_outline_def o l
let (question_spec_corner_of @ total) (c : Area_spec.corner) : {ok : unit | Question_spec.corner_of c === ({ In_shapes__Shape_spec.x = c.Area_spec.x; y = c.Area_spec.y })} = Question_spec.corner_of_def c
let (land_spec_is_place @ total) (c : Area_spec.corner) : {ok : unit | Land_spec.is_place c === (Land_spec.in_ (-180_000_000_000_000_000Z) c.Area_spec.x 180_000_000_000_000_000Z && Land_spec.in_ (-60_000_000_000_000_000Z) c.Area_spec.y 60_000_000_000_000_000Z)} = Land_spec.is_place_def c
let (shape_spec_differ @ total) (p : bool) (q : bool) : {ok : unit | In_shapes__Shape_spec.differ p q === (if p then not q else q)} = In_shapes__Shape_spec.differ_def p q
let (shape_spec_odd_crossed @ total) (l : In_shapes__Shape_spec.edge list) (x : t) (y : t) : {ok : unit | In_shapes__Shape_spec.odd_crossed l x y === (match l with [] -> false | e :: rest -> In_shapes__Shape_spec.differ (In_shapes__Shape_spec.crosses e x y) (In_shapes__Shape_spec.odd_crossed rest x y))} = In_shapes__Shape_spec.odd_crossed_def l x y
let (shape_spec_path @ total) (first : In_shapes__Shape_spec.corner) (from : In_shapes__Shape_spec.corner) (later : In_shapes__Shape_spec.ring) : {ok : unit | In_shapes__Shape_spec.path first from later === (match later with [] -> [ { In_shapes__Shape_spec.a = from; In_shapes__Shape_spec.b = first } ] | c :: rest -> { In_shapes__Shape_spec.a = from; In_shapes__Shape_spec.b = c } :: In_shapes__Shape_spec.path first c rest)} = In_shapes__Shape_spec.path_def first from later
let (shape_spec_circling @ total) (l : In_shapes__Shape_spec.edge list) : {ok : unit | In_shapes__Shape_spec.circling l === (match l with [] -> 0Z | e :: rest -> In_shapes__Shape_spec.circling rest + (e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.x * e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y - e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.x * e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y))} = In_shapes__Shape_spec.circling_def l
let (shape_spec_corner_times @ total) (n : t) (c : In_shapes__Shape_spec.corner) : {ok : unit | In_shapes__Shape_spec.corner_times n c === ({ In_shapes__Shape_spec.x = n * c.In_shapes__Shape_spec.x; In_shapes__Shape_spec.y = n * c.In_shapes__Shape_spec.y })} = In_shapes__Shape_spec.corner_times_def n c
let (land_spec_put_parts @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_parts o l === (match o with [] -> l | p :: s -> Word_spec.Word (Some (Land_spec.many p)) :: Land_spec.put_rings p (Land_spec.put_parts s l))} = Land_spec.put_parts_def o l
let (land_spec_in_ @ total) (low : t) (v : t) (high : t) : {ok : unit | Land_spec.in_ low v high === (low <= v && v <= high)} = Land_spec.in__def low v high
let (land_spec_put_rings @ total) (p : Land_spec.part) (l : Word_spec.word list) : {ok : unit | Land_spec.put_rings p l === (match p with [] -> l | r :: s -> Word_spec.Word (Some (Land_spec.many r)) :: Land_spec.put_corners r (Land_spec.put_rings s l))} = Land_spec.put_rings_def p l
let (land_spec_put_corners @ total) (r : Land_spec.ring) (l : Word_spec.word list) : {ok : unit | Land_spec.put_corners r l === (match r with [] -> l | c :: s -> Word_spec.Word (Some c.Area_spec.x) :: Word_spec.Word (Some c.Area_spec.y) :: Land_spec.put_corners s l)} = Land_spec.put_corners_def r l
END
cat > $out/letters.ml <<'END'
let (answers_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.answers l === (match l with [] -> [] | t :: later -> Text_spec.answer_line t :: Text_spec.answers later)} = Text_spec.answers_def l
let (lines_from_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.lines_from b i === (if 0 <= i && i < Iarray.length b then begin
      let e : int = Text_spec.line_end b i in
      Text_spec.chars b i e :: (if i <= e && e < Iarray.length b then Text_spec.lines_from b (e + 1) else [])
      end else [])} = Text_spec.lines_from_def b i
let (output_is @ total) (b : Text_spec.characters) : {ok : unit | Text_spec.output b === (Text_spec.answers (Text_spec.lines_from b 0))} = Text_spec.output_def b
let (answer_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.answer_line t === (Text_spec.line_text (Question_spec.reply (Text_spec.words_of (Text_spec.cut t))))} = Text_spec.answer_line_def t
let (line_end_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.line_end b i === (if 0 <= i && i < Iarray.length b && Text_spec.at b i <> 10 then Text_spec.line_end b (i + 1) else i)} = Text_spec.line_end_def b i
let (chars_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_spec.chars b i stop === (if 0 <= i && i < stop then Text_spec.at b i :: Text_spec.chars b (i + 1) stop else [])} = Text_spec.chars_def b i stop
let (line_text_is @ total) (l : Bigint.t option list) : {ok : unit | Text_spec.line_text l === (match l with [] -> [ 10 ] | v :: later -> (match later with [] -> Text_spec.value_text v [ 10 ] | _ -> Text_spec.value_text v (32 :: Text_spec.line_text later)))} = Text_spec.line_text_def l
let (words_of_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.words_of l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_spec.words_of later | _ -> Text_spec.word_in w :: Text_spec.words_of later))} = Text_spec.words_of_def l
let (cut_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.cut t === (match t with [] -> [ [] ] | c :: later -> (match Text_spec.cut later with [] -> [] | w :: more -> if Text_spec.blank c then [] :: w :: more else (c :: w) :: more))} = Text_spec.cut_def t
let (at_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
let (value_text_is @ total) (v : Bigint.t option) (rest : Text_spec.text) : {ok : unit | Text_spec.value_text v rest === (match v with None -> 77 :: rest | Some v -> Text_spec.written v rest)} = Text_spec.value_text_def v rest
let (word_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.word_in w === (match w with [ 77 ] -> Word_spec.Word None | _ -> (match Text_spec.number_in w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd))} = Text_spec.word_in_def w
let (blank_is @ total) (c : int) : {ok : unit | Text_spec.blank c === (c = 32 || c = 9 || c = 13)} = Text_spec.blank_def c
let (written_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.written v rest === (if Bigint.( < ) v 0Z then 45 :: Text_spec.digits (Bigint.neg v) rest else Text_spec.digits v rest)} = Text_spec.written_def v rest
let (number_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.number_in w === (match w with
      | [] -> None
      | c :: later -> if c = 45 then (match later with [] -> None | _ -> (match Text_spec.digits_from 0Z later with Some v -> Some (Bigint.sub 0Z v) | None -> None)) else Text_spec.digits_from 0Z w)} = Text_spec.number_in_def w
let (digits_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.digits v rest === (if Bigint.( < ) v 10Z then Text_spec.last_digit v :: rest else Text_spec.digits (Bigint.div v 10Z) (Text_spec.last_digit v :: rest))} = Text_spec.digits_def v rest
let (digits_from_is @ total) (v : Bigint.t) (w : Text_spec.text) : {ok : unit | Text_spec.digits_from v w === (match w with [] -> Some v | c :: later -> if Text_spec.is_digit c then Text_spec.digits_from (Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c)) later else None)} = Text_spec.digits_from_def v w
let (last_digit_is @ total) (v : Bigint.t) : {ok : unit | Text_spec.last_digit v === (48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0))} = Text_spec.last_digit_def v
let (is_digit_is @ total) (c : int) : {ok : unit | Text_spec.is_digit c === (48 <= c && c <= 57)} = Text_spec.is_digit_def c
let (digit_is @ total) (c : int) : {ok : unit | Text_spec.digit c === (Bigint.of_int (c - 48))} = Text_spec.digit_def c
let (cut_into_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {ok : unit | Text_laws.cut_into b l === ((Text_laws.no_feeds l && Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b)))} = Text_laws.cut_into_def b l
let (is_cut_is @ total) (t : Text_spec.text) (l : Text_spec.text list) : {ok : unit | Text_laws.is_cut t l === (match l with
      | [] -> false
      | w :: more ->
      Text_laws.solid w
      && (match Text_laws.after t w with
      | None -> false
      | Some [] -> (match more with [] -> true | _ -> false)
      | Some (c :: later) -> (match Text_laws.sort_of c with Text_laws.Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (no_feeds_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (glued_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later -> Text_laws.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (bytes_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (stop_of_is @ total) (b : Text_spec.characters) : {ok : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (solid_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with Text_laws.Between -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_is @ total) (t : Text_spec.text) (w : Text_spec.text) : {ok : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more -> (match t with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (sort_of_is @ total) (c : int) : {ok : unit | Text_laws.sort_of c === (match c with
      | 32 | 9 | 13 -> Text_laws.Between | 10 -> Feed | 45 -> Text_laws.Minus
      | 48 -> Digit 0Z | 49 -> Digit 1Z | 50 -> Digit 2Z | 51 -> Digit 3Z | 52 -> Digit 4Z | 53 -> Digit 5Z | 54 -> Digit 6Z | 55 -> Digit 7Z | 56 -> Digit 8Z | 57 -> Digit 9Z
      | _ -> Text_laws.Other)} = Text_laws.sort_of_def c
let (no_feed_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (append_is @ total) (a : Text_spec.text) (b : Text_spec.text) : {ok : unit | Text_laws.append a b === (match a with [] -> b | c :: later -> c :: Text_laws.append later b)} = Text_laws.append_def a b
let (said_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.said l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_laws.said later | _ -> Text_laws.meaning w :: Text_laws.said later))} = Text_laws.said_def l
let (bare_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c :: Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later with [] -> c = 10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
let (neat_is @ total) (place : int) (t : Text_spec.text) : {ok : unit | Text_laws.neat place t === (match t with
      | [ 10 ] -> 2 <= place
      | 32 :: rest -> 2 <= place && Text_laws.neat 0 rest
      | 45 :: rest -> place = 0 && Text_laws.neat 1 rest
      | 77 :: rest -> place = 0 && Text_laws.neat 4 rest
      | 48 :: rest -> place <> 1 && place <> 3 && place <> 4 && Text_laws.neat (if place = 0 then 3 else 2) rest
      | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && place <> 4 && Text_laws.neat 2 rest
      | _ -> false)} = Text_laws.neat_def place t
let (meaning_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.meaning w === (if Text_laws.is_letter w then Word_spec.Word None else match Text_laws.stands_for w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd)} = Text_laws.meaning_def w
let (is_letter_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.is_letter w === (match w with c :: later -> c = 77 && (match later with [] -> true | _ -> false) | [] -> false)} = Text_laws.is_letter_def w
let (stands_for_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.stands_for w === (match w with
      | [] -> None
      | [ _ ] -> Text_laws.value w
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} = Text_laws.stands_for_def w
let (value_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.value w === (match w with
      | [] -> Some 0Z
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
let (places_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places later) 10Z)} = Text_laws.places_def w
let (spoken_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.spoken l === (match l with [] -> [] | v :: later -> (match later with [] -> Text_spec.value_text v [] | _ -> Text_spec.value_text v (32 :: Text_laws.spoken later)))} = Text_laws.spoken_def l
let (whole_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.whole l === (match l with [] -> [] | v :: later -> Word_spec.Word v :: Text_laws.whole later)} = Text_laws.whole_def l
let (is_line_of_is @ total) (l : Bigint.t option list) (out : Text_spec.text) : {ok : unit | Text_laws.is_line_of l out === ((Text_laws.neat 0 out && Text_laws.one_line out && Text_laws.said (Text_spec.cut (Text_laws.bare out)) === Text_laws.whole l))} = Text_laws.is_line_of_def l out
let (all_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_right l out === ((
      match l, out with [], [] -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false))} = Whole_laws.all_right_def l out
let (line_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) : {ok : unit | Whole_laws.line_right t out === ((
      let l = Text_laws.said (Text_spec.cut t) in let a = Text_laws.said (Text_spec.cut (Text_laws.bare out)) in
      Text_laws.one_line out && Text_laws.neat 0 out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Whole_laws.all_there a && Rule_plain.right l (Whole_laws.kept a)))} = Whole_laws.line_right_def t out
let (all_there_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.all_there l === (match l with [] -> true | w :: later -> (match w with Word_spec.Word _ -> Whole_laws.all_there later | Word_spec.Odd -> false))} = Whole_laws.all_there_def l
let (kept_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.kept l === (match l with [] -> [] | w :: later -> (match w with Word_spec.Word v -> v :: Whole_laws.kept later | Word_spec.Odd -> Whole_laws.kept later))} = Whole_laws.kept_def l
let (all_says_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_says b l out === ((out === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l out))} = Whole_laws.all_says_def b l out
END
cat > $out/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
open Bigint
(* A square, which has six things, and as many of them as one likes. *)
let (square_ @ total) (u : unit) : {o : Land_spec.outline | Land_spec.land_size o = 6Z && Land_spec.land_fits o} =
  let a = { Area_spec.x = 0Z; y = 0Z } in let b = { Area_spec.x = 2Z; y = 0Z } in let d = { Area_spec.x = 2Z; y = 2Z } in let e = { Area_spec.x = 0Z; y = 2Z } in
  let l3 = [ e ] in let l2 = d :: l3 in let l1 = b :: l2 in let r = a :: l1 in let p = [ r ] in let o = [ p ] in
  ghost_ (let none : Land_spec.ring = [] in Land_spec.land_size_def o; Land_spec.land_size_def []; Land_spec.part_size_def p; Land_spec.part_size_def []; Land_spec.many_def r; Land_spec.many_def l1; Land_spec.many_def l2; Land_spec.many_def l3; Land_spec.many_def none;
    Land_spec.land_fits_def o; Land_spec.land_fits_def []; Land_spec.part_fits_def p; Land_spec.part_fits_def []; Land_spec.ring_fits_def r; Land_spec.ring_fits_def l1; Land_spec.ring_fits_def l2; Land_spec.ring_fits_def l3; Land_spec.ring_fits_def none;
    Land_spec.is_place_def a; Land_spec.is_place_def b; Land_spec.is_place_def d; Land_spec.is_place_def e;
    Land_spec.in__def (-180_000_000_000_000_000Z) 0Z 180_000_000_000_000_000Z; Land_spec.in__def (-180_000_000_000_000_000Z) 2Z 180_000_000_000_000_000Z; Land_spec.in__def (-60_000_000_000_000_000Z) 0Z 60_000_000_000_000_000Z; Land_spec.in__def (-60_000_000_000_000_000Z) 2Z 60_000_000_000_000_000Z); o
let rec (squares @ total) (n : {n : t | 0Z <= n}) : {l : Land_spec.outline option list | Land_spec.many l = n && Rule_plain.things_in l = 6Z * n && not (Rule_plain.some_outside l)} =
  if 0Z < n then begin let r = squares (n - 1Z) in let l = Some (square_ ()) :: r in ghost_ (Land_spec.many_def l; Rule_plain.things_in_def l; Rule_plain.some_outside_def l); l end
  else begin let l : Land_spec.outline option list = [] in ghost_ (Land_spec.many_def l; Rule_plain.things_in_def l; Rule_plain.some_outside_def l); l end
[@@decreases n]
(* A question that is not refused, for each [fill] and each number of outlines that the rule allows. *)
let (met_questions @ total) (fill : {f : t | 0Z <= f && f <= 2Z}) (n : {n : t | 0Z <= n && n <= 1_000_000Z}) :
    {q : Asked_form.question | q.Asked_form.fill = fill && Land_spec.many q.Asked_form.lands = n && Rule_plain.why_refused q = 0Z && Plain.out (Question_spec.reply (Asked_form.asked q)) 0Z === Some 0Z} =
  let q = { Asked_form.fill; lands = squares n } in ghost_ (Rule_plain.why_refused_def q; Answer_laws.reply_is q); q
(* A shape with a point inside, for each [fill]: the square between (0, 0) and (2, 2), and its middle. *)
let (middle @ total) (u : unit) : {w : Edge_plain.location | w.In_shapes__Sort_laws.x_ = 1Z && w.In_shapes__Sort_laws.y_ = 1Z && w.In_shapes__Sort_laws.n_ = 1Z} = { In_shapes__Sort_laws.x_ = 1Z; y_ = 1Z; n_ = 1Z }
let (met_inside @ total) (fill : In_shapes__Shape_spec.fill) : {o : In_shapes__Shape_spec.outline | Edge_plain.is_in_shape fill o (middle ())} =
  let a = { In_shapes__Shape_spec.x = 0Z; y = 0Z } in let b = { In_shapes__Shape_spec.x = 2Z; y = 0Z } in let c = { In_shapes__Shape_spec.x = 2Z; y = 2Z } in let d = { In_shapes__Shape_spec.x = 0Z; y = 2Z } in
  let l3 = [ d ] in let l2 = c :: l3 in let l1 = b :: l2 in let r = a :: l1 in let p = [ r ] in let o = [ p ] in
  ghost_ (
    let e1 = { In_shapes__Shape_spec.a; b } in let e2 = { In_shapes__Shape_spec.a = b; b = c } in let e3 = { In_shapes__Shape_spec.a = c; b = d } in let e4 = { In_shapes__Shape_spec.a = d; b = a } in
    let k4 = [ e4 ] in let k3 = e3 :: k4 in let k2 = e2 :: k3 in let k1 = e1 :: k2 in
    Edge_plain.is_in_shape_def fill o (middle ());
    In_shapes__Shape_spec.outline_times_def 1Z o; In_shapes__Shape_spec.outline_times_def 1Z []; In_shapes__Shape_spec.part_times_def 1Z p; In_shapes__Shape_spec.part_times_def 1Z [];
    In_shapes__Shape_spec.ring_times_def 1Z r; In_shapes__Shape_spec.ring_times_def 1Z l1; In_shapes__Shape_spec.ring_times_def 1Z l2; In_shapes__Shape_spec.ring_times_def 1Z l3; In_shapes__Shape_spec.ring_times_def 1Z [];
    In_shapes__Shape_spec.ring_edges_def r; In_shapes__Shape_spec.path_def a a l1; In_shapes__Shape_spec.path_def a b l2; In_shapes__Shape_spec.path_def a c l3; In_shapes__Shape_spec.path_def a d [];
    let _ : {u : unit | In_shapes__Shape_spec.outline_times 1Z o === o && In_shapes__Shape_spec.ring_edges r === k1} = () in
    let side (e : In_shapes__Shape_spec.edge) : {u : unit | In_shapes__Shape_spec.crosses e 1Z 1Z === (if 1Z < e.In_shapes__Shape_spec.a.In_shapes__Shape_spec.y then (if 1Z < e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y then false else In_shapes__Shape_spec.left e 1Z 1Z < 0Z) else if 1Z < e.In_shapes__Shape_spec.b.In_shapes__Shape_spec.y then 0Z < In_shapes__Shape_spec.left e 1Z 1Z else false)} =
      In_shapes__Shape_spec.crosses_def e 1Z 1Z in
    side e1; side e2; side e3; side e4; In_shapes__Shape_spec.left_def e1 1Z 1Z; In_shapes__Shape_spec.left_def e2 1Z 1Z; In_shapes__Shape_spec.left_def e3 1Z 1Z; In_shapes__Shape_spec.left_def e4 1Z 1Z;
    let none : In_shapes__Shape_spec.edge list = [] in
    In_shapes__Shape_spec.is_filled_def fill o 1Z 1Z;
    match fill with
    | In_shapes__Shape_spec.Odd -> In_shapes__Shape_spec.in_outline_def o 1Z 1Z; In_shapes__Shape_spec.in_part_def p 1Z 1Z; In_shapes__Shape_spec.in_part_def [] 1Z 1Z; In_shapes__Shape_spec.odd_crossed_def k1 1Z 1Z; In_shapes__Shape_spec.odd_crossed_def k2 1Z 1Z; In_shapes__Shape_spec.odd_crossed_def k3 1Z 1Z; In_shapes__Shape_spec.odd_crossed_def k4 1Z 1Z; In_shapes__Shape_spec.odd_crossed_def none 1Z 1Z
    | _ ->
      In_shapes__Shape_spec.turns_def k1 1Z 1Z; In_shapes__Shape_spec.turns_def k2 1Z 1Z; In_shapes__Shape_spec.turns_def k3 1Z 1Z; In_shapes__Shape_spec.turns_def k4 1Z 1Z; In_shapes__Shape_spec.turns_def none 1Z 1Z; In_shapes__Shape_spec.climb_def e2;
      In_shapes__Shape_spec.in_round_def o 1Z 1Z; In_shapes__Shape_spec.still_def [] 1Z 1Z; In_shapes__Shape_spec.side_sum_def o 1Z 1Z; In_shapes__Shape_spec.side_sum_def [] 1Z 1Z; In_shapes__Shape_spec.holes_sum_def [] 1Z 1Z;
      In_shapes__Shape_spec.direction_def r; In_shapes__Shape_spec.circling_def k1; In_shapes__Shape_spec.circling_def k2; In_shapes__Shape_spec.circling_def k3; In_shapes__Shape_spec.circling_def k4; In_shapes__Shape_spec.circling_def none); o
(* An outline of which there are edges with the numbers 0 and [j], the second going on where the first ends, for each [fill]. *)
type two_edges = { shape : In_shapes__Shape_spec.outline; first : Edge_spec.arrow; j : t; next : Edge_spec.arrow }
let (met_edges @ total) (fill : In_shapes__Shape_spec.fill) :
    {r : two_edges | let l = Edge_spec.repaired fill r.shape in r.j <> 0Z && Edge_plain.edge_at l 0Z === Some r.first && Edge_plain.edge_at l r.j === Some r.next && Edge_plain.begins_at r.next (Edge_plain.spot_of r.first.Edge_spec.to_)} =
  let o = met_inside fill in let l = Edge_spec.repaired fill o in ghost_ (Answer_laws.nothing_inside fill o (middle ()); Edge_plain.edge_at_def l 0Z);
  match l with
  | a :: _ -> let j = Answer_laws.goes_on fill o 0Z a in (match Edge_plain.edge_at l j with Some b -> { shape = o; first = a; j; next = b } | None -> { shape = o; first = a; j; next = a })
  | [] -> let z = { Area_spec.n = 0Z; d = 1Z } in let p = { Edge_spec.px = z; py = z } in let a = { Edge_spec.from_ = p; to_ = p } in { shape = o; first = a; j = 1Z; next = a }
END
voxc=$native/areas/voxc; strict="-O3 -w +228-222-226 -warn-error +228"; written="contract.ml readers.ml words.ml letters.ml premises.ml"
# For each group a file with a line `module Name = In_shapes__Name` for each of its files. It is opened for them when they are compiled, so the name of a file in a
# text of the group means the file of the group.
for g in $groups; do
  f=i${g#I}.ml; for m in $files; do case $m in $g:*) b=$(capital ${m##*/}); echo "module $b = ${g}__$b" ;; esac; done > $out/$f; (cd $out; $voxc -w -49 -no-alias-deps -c $f); done
# Warning 228 names a trusted step: here it is an error, but for the shared files of native/zones, whose steps trusted.py allows. Slow calls of ghost functions (222)
# and names that only a proof uses (226) are no mistake.
own=(); shared=()
for m in $files; do
  b=$(name $m); cp "$(place $m)" $out/$b.ml; set_=(); case $m in In_*:*) set_=(-w -49 -no-alias-deps -open ${m%%:*} -o $b.cmx) ;; esac
  case ${m#In_*:} in
    vox/*) cp $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 "${set_[@]}" -c $b.ml) ;;
    ground/*|overlaps/*|shapes/*) shared+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
    *) own+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
  esac
done
cp repaired_outlines/run.ml $out/; cd $out; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. The names at the end are those that it uses without one: the contract holds them by laws of their own.
"$python" -I -B $native/repaired_outlines/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- rule_plain.ml edge_plain.ml answer_plain.ml -- \
  area_spec.ml asked_form.ml edge_spec.ml in_shapes__Shape_spec.ml land_spec.ml plain.ml question_spec.ml text_laws.ml text_spec.ml whole_laws.ml -- \
  Question_spec.reply Reading.question_in Land_spec.many Edge_spec.repaired
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py, runner_test.py and long_lines.py did not run"; finish; }
# What stands in front of text_laws is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for g in $groups; do echo i${g#I}.cmx; done; for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "$(name $m).cmx"; done)); $voxc $strict "${cmx[@]}" run.ml -o repaired_outlines
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test long_lines; do "$python" -I -B -X pycache_prefix=$out/none $native/repaired_outlines/$t.py $out; done
if [ -e $native/repaired_outlines/against_reference.py ] && [ -d $native/../reference/repaired_outlines ]; then "$python" -I -B -X pycache_prefix=$out/none $native/repaired_outlines/against_reference.py 4 300; fi
finish
