#!/bin/bash -p
# Checks everything, links the runner to native/build/image_labels/image_labels, and tests it. order.txt has the files in their order: vox/ is the array library of
# Vox, zones/ is native/zones, watershed_texts/ is native/watershed_texts, images/ is native/images, and the others are in this folder.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/image_labels; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec images/window_spec images/figure_spec images/class_spec images/value_spec row_spec vote_spec step_spec centre_spec water_spec tree_spec image_spec year_spec question_spec watershed_texts/text_spec watershed_texts/plain watershed_texts/place_laws index watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/text_laws images/common_plain images/window_plain images/class_plain images/common_laws images/window_laws images/class_laws row_plain vote_plain step_plain centre_plain water_plain tree_plain image_plain year_plain rule_plain row_laws vote_laws step_laws centre_laws water_laws tree_laws image_laws year_laws rule_laws watershed_texts/whole_laws watershed_texts/same_laws heart_laws"
[ "$(tr '\n' ' ' < image_labels/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/image_labels/'; grep -E '^(zones|watershed_texts|images)/' image_labels/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / image_labels/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo __pycache__)
strange=$(ls -A image_labels | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in image_labels images watershed_texts zones areas trusted.py $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#image_labels/#' image_labels/order.txt) image_labels/run.ml image_labels/{marks,model,examples,effects,runner_test,breaks}.py $(ls image_labels/against_reference.py 2>/dev/null || true); do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden, and for
# classes of OCaml, whose word stands in many comments here.
twice=$(sed 's#.*/##' image_labels/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat image_labels/order.txt) run contract laws words letters premises met; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / image_labels/order.txt) run; do f=image_labels/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' image_labels/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 image_labels/run.ml)
[ "${run_sum%% *}" = 9213db5a5cedfe93d8c79d40927709db837803be80e6d867433ee172893f66ab ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# The files that come from native/watershed_texts and from native/images are used as they are there: these are the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of another folder has changed: $file $sum"; exit 1; }; done <<END
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
f476100bd23818af1f997dbdc71b82d8f32e9d4999cb4b2f15b0974006ec07bc images/window_spec.ml
a6434e92c9a82651651dc2c3c59665fc9c7e13fedfa01a868ebcc198df2c3457 images/figure_spec.ml
3e69feced45eb99b542c5bb08fb20489d8bda2d1dd00111d8898ada52270afd8 images/class_spec.ml
6d759319c9a042fb0f1f6983e35e83ae7d277824836404c4ca61372674b338b5 images/value_spec.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
862d9b8dc7af800484441f0337f4e042ca999c701ea348c11d0b411b6dc87f31 images/common_plain.ml
2096b581f55cde31cbc61440ff355deb86d7aa7f62abad3da17ed5546a02e1e0 images/window_plain.ml
d58aea1e2ba9a305971b5500b35d9ec24dc516cf99c41423b9ec0f54bd5810c3 images/class_plain.ml
94ea5018aad26b8cf58bc1a610eb3ee8daa4163f5f14872a81828cb7047a9f06 images/common_laws.ml
e5ad7418e0f2392504dc771d8a9245236f55c5d7b98418d574ff2664a080cc51 images/window_laws.ml
95c9e497dc6b217e4c1733e49df9a1bf16e76c72d988c05d9deac718a0975b52 images/class_laws.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
END
# The tests and marks.py end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run here, and its
# checksum says that it is the text that was run.
while read -r known file; do sum=$(shasum -a 256 "image_labels/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
b65382deac45c99f99707b5999ac3073090eeb3a8070f3a7dd7e74f573bb5e35 examples.py
a81eae922f73d8930db25a46be59aaa146795bc5f8ad10b9eb9482f1d41dd606 effects.py
2707d052b620d9afdf14cd5c13b21f04c9b358d6dd61deeebbdd10b9c9e9f7c4 runner_test.py
858f478fb3cff89ceb53867436e0190074f44e83fe9482cd76e764ec1d54abd5 model.py
6cb59a7f8a3cb31a641a494e6ec311a5d8080994f287e5077d71cc29bbf7c641 marks.py
2343cdccdebc367894faeab18191954df9eba8adc6295e18b2de7f1b7dd639f9 breaks.py
END
# against_reference.py compares the program with one of another author in reference/image_labels. When it is in this folder it has to be the text with this
# checksum.
reference=46e931fa9148e84d43e529ccde8b1dfd4afccf44b125f5a9d09f9d7e0cd92b70
if [ -e image_labels/against_reference.py ]; then sum=$(shasum -a 256 image_labels/against_reference.py | cut -d ' ' -f 1); [ "$sum" = "$reference" ] || { echo "against_reference.py is another one: $sum"; exit 1; }; fi
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' image_labels/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws that a reader of the
# figures expects. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/image_labels/contract.ml <<'END'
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
END
cat > build/image_labels/laws.ml <<'END'
(* The laws that a reader of the labels expects. Each name of a file is in full, and only the numbers are opened, so that nothing in the files of the proof can stand
   for something else here. *)
open Bigint
(* The types of these laws. Each value of them can be made of any parts. *)
let (step_made @ total) (among : t list) (figure : t) (test : t) (limit : t) (to_ : t) (drop : bool) : Step_spec.step = { Step_spec.among; figure; test; limit; to_; drop }
let (centre_made @ total) (kind : t) (at_dates : t option list) : Centre_spec.centre = { Centre_spec.kind; at_dates }
(* The words of the laws. *)
let (swap_is @ total) (l : t option list) (i : t) : {ok : unit | Heart_laws.swap l i === (match l with x :: later -> (match later with y :: rest -> if i <= 0Z then y :: x :: rest else x :: Heart_laws.swap later (i - 1Z) | [] -> l) | [] -> l)} = Heart_laws.swap_def l i
let (swaps_is @ total) (l : t option list) (places : t list) : {ok : unit | Heart_laws.swaps l places === (match places with [] -> l | i :: more -> Heart_laws.swaps (Heart_laws.swap l i) more)} = Heart_laws.swaps_def l places
let (vote_words_is @ total) (l : t option list) (rest : Word_spec.word list) : {ok : unit | Heart_laws.vote_words l rest === (match l with [] -> rest | v :: more -> Word_spec.Word v :: Heart_laws.vote_words more rest)} = Heart_laws.vote_words_def l rest
let (count_line_is @ total) (gap : t) (votes : t option list) (needs : Word_spec.word list) : {ok : unit | Heart_laws.count_line gap votes needs === (let n = Figure_spec.all_of votes in Word_spec.Word (Some 2Z) :: Word_spec.Word (Some gap) :: Word_spec.Word (Some n) :: Word_spec.Word (Some (Cell_spec.words needs)) :: Heart_laws.vote_words votes needs)} = Heart_laws.count_line_def gap votes needs
let (with_yes_is @ total) (l : t option list) (i : t) : {ok : unit | Heart_laws.with_yes l i === (match l with [] -> [] | v :: rest -> if i <= 0Z then Some 1Z :: rest else v :: Heart_laws.with_yes rest (i - 1Z))} = Heart_laws.with_yes_def l i
let (vote_at_is @ total) (l : t option list) (i : t) : {ok : unit | Heart_laws.vote_at l i === (match l with [] -> Some 1Z | v :: rest -> if i <= 0Z then v else Heart_laws.vote_at rest (i - 1Z))} = Heart_laws.vote_at_def l i
let (rises_slowly_is @ total) (needs : t list) : {ok : unit | Heart_laws.rises_slowly needs === (match needs with a :: later -> (match later with b :: _ -> b <= a + 1Z && Heart_laws.rises_slowly later | [] -> true) | [] -> true)} = Heart_laws.rises_slowly_def needs
let (none_below_is @ total) (low : t) (l : t list) : {ok : unit | Heart_laws.none_below low l === (match l with [] -> true | v :: rest -> low <= v && Heart_laws.none_below low rest)} = Heart_laws.none_below_def low l
let (filled_is @ total) (v : t) (l : t option list) : {ok : unit | Heart_laws.filled v l === (match l with [] -> [] | x :: rest -> (match x with None -> Some v | Some _ -> x) :: Heart_laws.filled v rest)} = Heart_laws.filled_def v l
let (joined_is @ total) (a : t option list) (b : t option list) : {ok : unit | Heart_laws.joined a b === (match a with [] -> b | v :: rest -> v :: Heart_laws.joined rest b)} = Heart_laws.joined_def a b
let (steps_joined_is @ total) (a : Step_spec.step list) (b : Step_spec.step list) : {ok : unit | Heart_laws.steps_joined a b === (match a with [] -> b | s :: rest -> s :: Heart_laws.steps_joined rest b)} = Heart_laws.steps_joined_def a b
let (how_many_is @ total) (l : Step_spec.step list) : {ok : unit | Heart_laws.how_many l === (match l with [] -> 0Z | _ :: rest -> 1Z + Heart_laws.how_many rest)} = Heart_laws.how_many_def l
let (centre_number_is @ total) (l : Centre_spec.centre list) (k : t) : {ok : unit | Heart_laws.centre_number l k === (match l with [] -> None | c :: rest -> if k <= 1Z then Some c else Heart_laws.centre_number rest (k - 1Z))} = Heart_laws.centre_number_def l k
let (only_known_is @ total) (series : t option list) (values : t option list) : {ok : unit | Heart_laws.only_known series values === (match series, values with x :: later, v :: rest -> (match x with None -> None | Some _ -> v) :: Heart_laws.only_known later rest | _ -> values)} = Heart_laws.only_known_def series values
let (all_only_known_is @ total) (series : t option list) (l : Centre_spec.centre list) : {ok : unit | Heart_laws.all_only_known series l === (match l with [] -> [] | c :: rest -> { Centre_spec.kind = c.Centre_spec.kind; Centre_spec.at_dates = Heart_laws.only_known series c.Centre_spec.at_dates } :: Heart_laws.all_only_known series rest)} = Heart_laws.all_only_known_def series l
let (above_is @ total) (v : t option) (limit : t) : {ok : unit | Heart_laws.above v limit === (match v with Some v -> limit < v | None -> false)} = Heart_laws.above_def v limit
let (under_is @ total) (v : t option) (limit : t) : {ok : unit | Heart_laws.under v limit === (match v with Some v -> v < limit | None -> false)} = Heart_laws.under_def v limit
let (is_it_is @ total) (v : t option) (w : t) : {ok : unit | Heart_laws.is_it v w === (match v with Some v -> v = w | None -> false)} = Heart_laws.is_it_def v w
let (within_is @ total) (low : t) (v : t option) (high : t) : {ok : unit | Heart_laws.within low v high === (match v with Some v -> low <= v && v <= high | None -> false)} = Heart_laws.within_def low v high
let (known_is @ total) (v : t option) : {ok : unit | Heart_laws.known v === (match v with Some _ -> true | None -> false)} = Heart_laws.known_def v
let (step_words_is @ total) (among : t) (figure : t) (test : t) (limit : t) (to_ : t) (gap : t) (rest : Word_spec.word list) : {ok : unit | Heart_laws.step_words among figure test limit to_ gap rest === (let n (v : t) = Word_spec.Word (Some v) in n 1Z :: n among :: n figure :: n test :: n limit :: n to_ :: n gap :: rest)} = Heart_laws.step_words_def among figure test limit to_ gap rest
let (image_line_is @ total) (y : t) (zone : t) (cloud : t) (m : t) (s : t) (i : t) (start : t option) (rest : Word_spec.word list) : {ok : unit | Heart_laws.image_line y zone cloud m s i start rest === (let n (v : t) = Word_spec.Word (Some v) in n 7Z :: n y :: n zone :: n cloud :: n 0Z :: n m :: n s :: n i :: Word_spec.Word start :: rest)} = Heart_laws.image_line_def y zone cloud m s i start rest
let (built_line_is @ total) (y : t) (zone : t) (s : t) (i : t) (images : Word_spec.word list) : {ok : unit | Heart_laws.built_line y zone s i images === (Heart_laws.image_line y zone 10_000_000Z 3Z s i (Some 0Z) (Heart_laws.step_words 0Z 1Z 4Z 6Z 1Z 1Z (Heart_laws.step_words 1Z 2Z 2Z 250_000Z 0Z 0Z (Heart_laws.step_words 1Z 3Z 2Z 500_000Z 0Z 0Z images))))} = Heart_laws.built_line_def y zone s i images
let (bare_line_is @ total) (y : t) (zone : t) (s : t) (i : t) (images : Word_spec.word list) : {ok : unit | Heart_laws.bare_line y zone s i images === (Heart_laws.image_line y zone 10_000_000Z 1Z s i (Some 0Z) (Heart_laws.step_words 0Z 1Z 4Z 7Z 7Z 1Z images))} = Heart_laws.bare_line_def y zone s i images

(* {1 Votes}  The order of the votes changes no answer, for whole lines and with every [gap]; only the numbers of yes, no and missing do. *)
let (order_of_votes @ total) (gap : t) (votes : t option list) (needs : Word_spec.word list) (places : t list) :
    {u : unit | Question_spec.reply (Heart_laws.count_line gap (Heart_laws.swaps votes places) needs) === Question_spec.reply (Heart_laws.count_line gap votes needs)} = Heart_laws.order_line gap votes needs places
let (only_numbers @ total) (gap : t) (needs : t list) (a : t option list) (b : {b : t option list | Vote_spec.yes_of a = Vote_spec.yes_of b && Vote_spec.no_of a = Vote_spec.no_of b && Vote_spec.missing_of a = Vote_spec.missing_of b}) :
    {u : unit | Vote_spec.counted gap needs a === Vote_spec.counted gap needs b} = Heart_laws.only_numbers gap needs a b
(* One more yes never takes a label away: where a no becomes a yes always, and where a missing vote does but for skip with needs that rise by more than one. *)
let (more_yes_keeps @ total) (gap : {g : t | 0Z <= g && g <= 3Z}) (needs : {l : t list | Heart_laws.none_below 0Z l}) (votes : {l : t option list | (Vote_spec.counted gap needs l).Vote_spec.vote === Some 1Z})
    (i : {i : t | gap <> 1Z || Heart_laws.rises_slowly needs || (match Heart_laws.vote_at votes i with None -> false | Some _ -> true)}) :
    {u : unit | (Vote_spec.counted gap needs (Heart_laws.with_yes votes i)).Vote_spec.vote === Some 1Z} = Heart_laws.more_yes_keeps gap needs votes i
let (more_yes_can_lose @ total) () : {u : unit | (Vote_spec.counted 1Z [ 1Z; 3Z ] [ Some 1Z; None ]).Vote_spec.vote === Some 1Z && (Vote_spec.counted 1Z [ 1Z; 3Z ] [ Some 1Z; Some 1Z ]).Vote_spec.vote === Some 0Z} = Heart_laws.more_yes_can_lose ()
let (yes_is_enough @ total) (gap : t) (needs : t list) (votes : {l : t option list | (Vote_spec.counted gap needs l).Vote_spec.vote === Some 1Z}) :
    {u : unit | match (Vote_spec.counted gap needs votes).Vote_spec.need with None -> false | Some k -> k <= Vote_spec.yes_of votes} = Heart_laws.yes_is_enough gap needs votes
(* With sure there is an answer exactly when it is the same for all missing votes as yes and all as no, and then it is this one. *)
let (sure_is_sure @ total) (needs : t list) (votes : {l : t option list | match l with [] -> false | _ :: _ -> true}) :
    {u : unit | let most = (Vote_spec.counted 0Z needs (Heart_laws.filled 1Z votes)).Vote_spec.vote in let least = (Vote_spec.counted 0Z needs (Heart_laws.filled 0Z votes)).Vote_spec.vote in
      (Vote_spec.counted 2Z needs votes).Vote_spec.vote === (if most === least then most else None)} = Heart_laws.sure_is_sure needs votes
let (season_is @ total) (gap : {g : t | 0Z <= g && g <= 3Z}) (need : {n : t | 1Z <= n}) (a : t option) (b : t option) (c : t option) (d : t option) :
    {u : unit | let votes = [ a; b; c; d ] in let yes = Vote_spec.yes_of votes in let missing = Vote_spec.missing_of votes in let v = Water_spec.season gap need votes in
      if gap = 0Z then v === Some (if need <= yes then 1Z else 0Z)
      else if gap = 1Z then v === (if missing = 4Z then None else Some (if need <= yes then 1Z else 0Z))
      else if gap = 2Z then v === (if need <= yes then Some 1Z else if yes + missing < need then Some 0Z else None)
      else v === (if missing <> 0Z then None else Some (if need <= yes then 1Z else 0Z))} = Heart_laws.season_is gap need a b c d

(* {1 Steps}  The steps [b] behind the steps [a] find the label that those have left. Each step is done once, so it has one state and one distance. *)
let (one_after_the_other @ total) (figures : t option list) (label : t option) (last : t) (i : t) (a : Step_spec.step list) (b : Step_spec.step list) :
    {u : unit | let c = Step_spec.course_of figures label last i a in let d = Step_spec.course_of figures c.Step_spec.label c.Step_spec.last (i + Heart_laws.how_many a) b in
      Step_spec.course_of figures label last i (Heart_laws.steps_joined a b) === { Step_spec.label = d.Step_spec.label; last = d.Step_spec.last; states = Heart_laws.joined c.Step_spec.states d.Step_spec.states }} = Heart_laws.one_after_the_other figures label last i a b
let (once_each @ total) (figures : t option list) (label : t option) (last : t) (i : t) (l : Step_spec.step list) : {u : unit | Figure_spec.all_of (Step_spec.course_of figures label last i l).Step_spec.states = 2Z * Heart_laws.how_many l} = Heart_laws.once_each figures label last i l
(* A missing figure is no number: the step does not act, has no distance, and leaves the label or takes it away, as its gap says. *)
let (missing_never_acts @ total) (label : t option) (s : Step_spec.step) :
    {u : unit | let state = Step_spec.state_of label None s in state <> 1Z && state <> 2Z && Step_spec.distance_of None state s === None && (Step_spec.label_after label state s === label || (s.Step_spec.drop && Step_spec.label_after label state s === None))} = Heart_laws.missing_never_acts label s
let (not_asked_stays @ total) (label : t) (v : t option) (s : {s : Step_spec.step | not (Class_spec.is_among label s.Step_spec.among)}) :
    {u : unit | Step_spec.state_of (Some label) v s = 0Z && Step_spec.label_after (Some label) 0Z s === Some label} = Heart_laws.not_asked_stays label v s

(* {1 The nearest centre}  [place] is the number of the first of [l]. The centre that is found is in use, and has the class and the distance that are said. *)
let (nearest_place @ total) (series : t option list) (leave : t list) (place : t) (l : Centre_spec.centre list) :
    {u : unit | match Centre_spec.nearest_in series leave place l with
      | None -> true
      | Some f -> place <= f.Centre_spec.at_place && (match Heart_laws.centre_number l (f.Centre_spec.at_place - place + 1Z) with
          | Some c -> Centre_spec.in_use series leave c && c.Centre_spec.kind = f.Centre_spec.its_kind && Centre_spec.squares_of series c.Centre_spec.at_dates = f.Centre_spec.far
          | None -> false)} = Heart_laws.nearest_place series leave place l
(* No centre in use is nearer, and one that is as near does not stand in front of it. When none is found, none is in use. *)
let (none_is_nearer @ total) (series : t option list) (leave : t list) (place : t) (l : Centre_spec.centre list) (k : {k : t | 1Z <= k}) :
    {u : unit | match Centre_spec.nearest_in series leave place l, Heart_laws.centre_number l k with
      | None, Some c -> not (Centre_spec.in_use series leave c)
      | Some f, Some c -> not (Centre_spec.in_use series leave c) || f.Centre_spec.far < Centre_spec.squares_of series c.Centre_spec.at_dates || (f.Centre_spec.far = Centre_spec.squares_of series c.Centre_spec.at_dates && f.Centre_spec.at_place <= place + k - 1Z)
      | _, None -> true} = Heart_laws.none_is_nearer series leave place l k
(* The numbers of a centre on dates without one in the series can be taken away. *)
let (other_dates_never_count @ total) (series : t option list) (leave : t list) (place : t) (l : Centre_spec.centre list) :
    {u : unit | Centre_spec.nearest_in series leave place (Heart_laws.all_only_known series l) === Centre_spec.nearest_in series leave place l} = Heart_laws.other_dates_never_count series leave place l
let (distance_between @ total) (series : {l : t option list | Centre_spec.all_near l}) (values : {l : t option list | Centre_spec.all_near l}) :
    {u : unit | 0Z <= Centre_spec.squares_of series values && Centre_spec.squares_of series values <= 4_000_000_000_000Z * Figure_spec.long_ (Figure_spec.known_values series)} = Heart_laws.distance_between series values

(* {1 Ties of images}  As many values of the radar below -16 dB as others: no water. No class with more images than water: water. *)
let (radar_tie @ total) (l : Word_spec.word list) (s : Class_plain.span) (p : t) (n : t) (v : {v : t option | Image_plain.radar_say l s p n v && Image_plain.waves l s p n <> 0Z && Image_plain.waves l s p n = 2Z * Image_plain.low_waves l s p n}) : {u : unit | v === Some 0Z} = Heart_laws.radar_tie l s p n v
let (world_tie @ total) (s : Class_plain.span) (w : {w : Word_spec.word list | Class_plain.support s 0Z w = Class_plain.most s w w && Class_plain.voters s w <> 0Z && Window_plain.number_in_window s.Class_plain.from_ s.Class_plain.behind_ s.Class_plain.zone_ w <> 0Z}) (v : {v : t option | Image_plain.wet_say s w v}) :
    {u : unit | v === Some 1Z} = Heart_laws.world_tie s w v
(* An image of Sentinel-2 counts when its share of clouds is below [cloud] and neither bit 10 nor bit 11 of QA60 is set. A missing share, or a missing QA60, leaves it out. *)
let (counts_by_bits @ total) (cloud : t) (x : Image_spec.scene) :
    {u : unit | Image_spec.is_seen cloud x === (match x.Image_spec.share, x.Image_spec.marks with Some c, Some q -> c < cloud && 0Z <= q && (q / 1_024Z) mod 2Z = 0Z && (q / 2_048Z) mod 2Z = 0Z | _ -> false)} = Heart_laws.seen_by_bits cloud x
let (seen_only_is @ total) (cloud : t) (l : Image_spec.scene list) : {ok : unit | Heart_laws.seen_only cloud l === (match l with [] -> [] | x :: rest -> if Image_spec.is_seen cloud x then x :: Heart_laws.seen_only cloud rest else Heart_laws.seen_only cloud rest)} = Heart_laws.seen_only_def cloud l
let (unseen_never_count @ total) (wet : bool) (cloud : t) (zone : t) (w : Window_spec.window) (l : Image_spec.scene list) :
    {u : unit | Image_spec.top_index wet cloud zone w (Heart_laws.seen_only cloud l) === Image_spec.top_index wet cloud zone w l} = Heart_laws.unseen_never_count wet cloud zone w l
(* The largest index is the figure of section 3 of rule_1.md: the largest, without a limit, by a scale of 1, and missing where no value is. *)
let (largest_is_the_figure @ total) (l : t option list) :
    {u : unit | let q = { Figure_spec.what = 3Z; p = 0Z; above = Figure_spec.Free; no_image = 0Z; no_value = 0Z; none_kept = 0Z; a = 1Z; b = 1Z } in let known = Figure_spec.known_values l in
      match Figure_spec.figure_put q (Figure_spec.all_of l) (Figure_spec.long_ known) (Figure_spec.kept_values Figure_spec.Free known) [] with v :: _ -> v === Image_spec.top_of l | [] -> false} = Heart_laws.largest_is_the_figure l

(* {1 The tables of rule_4.md, one sentence for each entry}  For any images the line is refused, or its label follows in this way from the figures that stand in front of
   it. 88, built-up: the most frequent class is 6, the wet index is not above 0.25 and green not above 0.5. *)
let (entry_88 @ total) (y : t) (zone : t) (s : t) (i : t) (images : Word_spec.word list) :
    {u : unit | match Question_spec.reply (Heart_laws.built_line y zone s i images) with
      | _ :: usual :: wet :: green :: label :: _ -> label === (if usual === None then None else if Heart_laws.is_it usual 6Z && not (Heart_laws.above wet 250_000Z) && not (Heart_laws.above green 500_000Z) then Some 1Z else Some 0Z)
      | [ Some why ] -> why <> 0Z
      | _ -> false} = Heart_laws.entry_88 y zone s i images
(* 89, barren: it is 7. *)
let (entry_89 @ total) (y : t) (zone : t) (s : t) (i : t) (images : Word_spec.word list) :
    {u : unit | match Question_spec.reply (Heart_laws.bare_line y zone s i images) with
      | _ :: usual :: _ :: _ :: label :: _ -> label === (if usual === None then None else if Heart_laws.is_it usual 7Z then Some 7Z else Some 0Z)
      | [ Some why ] -> why <> 0Z
      | _ -> false} = Heart_laws.entry_89 y zone s i images
(* 90, shrubs, for a label of the land cover that is given: 8 is 12 where the most frequent class is 5, and any other label stays. The words are written out. *)
let (entry_90 @ total) (y : t) (zone : t) (s : t) (i : t) (start : t option) (images : Word_spec.word list) :
    {u : unit | match Question_spec.reply
        (Word_spec.Word (Some 7Z) :: Word_spec.Word (Some y) :: Word_spec.Word (Some zone) :: Word_spec.Word (Some 10_000_000Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some s) :: Word_spec.Word (Some i) :: Word_spec.Word start :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 8Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 4Z) :: Word_spec.Word (Some 5Z) :: Word_spec.Word (Some 12Z) :: Word_spec.Word (Some 0Z) :: images) with
      | _ :: usual :: _ :: _ :: label :: _ -> label === (if Heart_laws.is_it start 8Z && Heart_laws.is_it usual 5Z then Some 12Z else start)
      | [ Some why ] -> why <> 0Z
      | _ -> false} =
  let rest = Heart_laws.step_words 8Z 1Z 4Z 5Z 12Z 0Z images in Heart_laws.step_words_def 8Z 1Z 4Z 5Z 12Z 0Z images; Heart_laws.image_line_def y zone 10_000_000Z 1Z s i start rest; Heart_laws.shrub_line_def y zone s i start images; Heart_laws.entry_90 y zone s i start images
(* 91 and 92, water: the last season with water says it, and an index below 0.15 takes it away. *)
let (entry_91_92 @ total) (gap : t) (dry : t) (rest : Word_spec.word list) :
    {u : unit | match Question_spec.reply (Word_spec.Word (Some 8Z) :: Word_spec.Word (Some gap) :: Word_spec.Word (Some dry) :: rest) with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: index :: kharif :: rabi :: zaid :: label :: _ ->
        let wet = if Heart_laws.is_it zaid 1Z then 4Z else if Heart_laws.is_it rabi 1Z then 3Z else if Heart_laws.is_it kharif 1Z then 2Z else 0Z in
        label === (if dry = 1Z && kharif === None then None else Some (if Heart_laws.under index 150_000Z then 0Z else wet))
      | [ Some why ] -> why <> 0Z
      | _ -> false} = Heart_laws.entry_91_92 gap dry rest
(* 92 with the choices of the code, skip and drop, from the votes of the months: two months of March to June give 4, else two of November to February 3, else three of July
   to October 2; an index below 0.15 gives 0; and without any month of the radar there is no label. *)
let (entry_92 @ total) (rest : Word_spec.word list) :
    {u : unit | match Question_spec.reply (Word_spec.Word (Some 8Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 1Z) :: rest) with
      | _ :: jul :: aug :: sep :: oct :: nov :: dec :: jan :: feb :: mar :: apr :: may :: jun :: index :: _ :: _ :: _ :: label :: _ ->
        label === (if Vote_spec.missing_of [ jul; aug; sep; oct ] = 4Z then None else Some (if Heart_laws.under index 150_000Z then 0Z else if 2Z <= Vote_spec.yes_of [ mar; apr; may; jun ] then 4Z else if 2Z <= Vote_spec.yes_of [ nov; dec; jan; feb ] then 3Z else if 3Z <= Vote_spec.yes_of [ jul; aug; sep; oct ] then 2Z else 0Z))
      | [ Some why ] -> why <> 0Z
      | _ -> false} =
  Heart_laws.entry_92 rest;
  match Question_spec.reply (Word_spec.Word (Some 8Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 1Z) :: rest) with
  | _ :: jul :: aug :: sep :: oct :: nov :: dec :: jan :: feb :: mar :: apr :: may :: jun :: index :: _ -> Heart_laws.water_by_months_def [ jul; aug; sep; oct ] [ nov; dec; jan; feb ] [ mar; apr; may; jun ] index
  | _ -> ()
(* 91 is the same for a line without scenes: the index is missing, and the last step takes nothing away. *)
let (entry_91 @ total) (y : t) (zone : t) (cloud : t) (r : t) (i : t) (images : Word_spec.word list) :
    {u : unit | match Question_spec.reply
        (Word_spec.Word (Some 8Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some y) :: Word_spec.Word (Some zone) :: Word_spec.Word (Some cloud) :: Word_spec.Word (Some r) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some i) :: images) with
      | _ :: jul :: aug :: sep :: oct :: nov :: dec :: jan :: feb :: mar :: apr :: may :: jun :: index :: _ :: _ :: _ :: label :: _ ->
        index === None && label === (if Vote_spec.missing_of [ jul; aug; sep; oct ] = 4Z then None else Some (if 2Z <= Vote_spec.yes_of [ mar; apr; may; jun ] then 4Z else if 2Z <= Vote_spec.yes_of [ nov; dec; jan; feb ] then 3Z else if 3Z <= Vote_spec.yes_of [ jul; aug; sep; oct ] then 2Z else 0Z))
      | [ Some why ] -> why <> 0Z
      | _ -> false} = Heart_laws.entry_91 y zone cloud r i images; Heart_laws.no_scene 1Z 1Z y zone cloud r i images
(* 171, trees. The line of question 9 with what the code has in the year [y]: last 2022, from_world 2000, from_sat 2017, the needs 1, 1 and 2 before 2015 and 1, 2 and 2 from then on,
   bands all, gap no. Dynamic World votes in every year, and 2015 only decides how many have to say yes. *)
let[@def] line_171 (y : t) (glc0 : t option) (glc1 : t option) (sat : t option) (zone : t) (i : t) (images : Word_spec.word list) : Word_spec.word list =
  let n (v : t) = Word_spec.Word (Some v) in
  n 9Z :: n y :: Word_spec.Word glc0 :: Word_spec.Word glc1 :: Word_spec.Word sat :: n 2_022Z :: n 2_000Z :: n 2_017Z :: n 1Z :: n (if y < 2_015Z then 1Z else 2Z) :: n 2Z :: n 3Z :: n 0Z :: n zone :: n i :: images
(* The label of this line, for every year. GLC says trees when one of its classes is from 51 to 92 and none is missing, and in 2022 it has one class only. Dynamic World says so with 1,
   and IndiaSat with 6 or 13. Before 2015 one yes is enough, also that of Dynamic World, and from then on two are needed. *)
let (entry_171 @ total) (y : t) (glc0 : t option) (glc1 : t option) (sat : t option) (zone : t) (i : t) (images : Word_spec.word list) :
    {u : unit | match Question_spec.reply (line_171 y glc0 glc1 sat zone i images) with
      | _ :: world :: _ :: _ :: _ :: label :: _ ->
        let glc = if y = 2_022Z then Heart_laws.within 51Z glc0 92Z else y < 2_022Z && (Heart_laws.within 51Z glc0 92Z || Heart_laws.within 51Z glc1 92Z) && Heart_laws.known glc0 && Heart_laws.known glc1 in
        let yes = (if glc then 1Z else 0Z) + (if Heart_laws.is_it world 1Z then 1Z else 0Z) + (if 2_017Z <= y && (Heart_laws.is_it sat 6Z || Heart_laws.is_it sat 13Z) then 1Z else 0Z) in
        label === Some (if (if y < 2_015Z then 1Z else 2Z) <= yes then 1Z else 0Z)
      | [ Some why ] -> why <> 0Z
      | _ -> false} =
  line_171_def y glc0 glc1 sat zone i images; Heart_laws.second_need_def y; Heart_laws.trees_line_def y glc0 glc1 sat zone i images; Heart_laws.entry_171 y glc0 glc1 sat zone i images; Heart_laws.glc_trees_def y glc0 glc1;
  match Question_spec.reply (Heart_laws.trees_line y glc0 glc1 sat zone i images) with _ :: world :: _ -> Heart_laws.trees_by_classes_def y glc0 glc1 sat world | _ -> ()
(* 87, crops and trees, for a label and a slope that are given: 5 crops, 6 trees, 7 barren. *)
let (entry_87 @ total) (start : t) (usual : t option) (wet : t option) (green : t option) (slope : t option) :
    {u : unit | let steep = not (slope === None) && not (Heart_laws.under slope 30_000_000Z) in
      let one (among : t) (figure : t) (test : t) (limit : t) (to_ : t) = { Step_spec.among = [ among ]; figure; test; limit; to_; drop = false } in
      match Step_spec.steps_answer (Some start) [ usual; wet; green; slope ] [ one 5Z 4Z 3Z 30_000_000Z 6Z; one 5Z 3Z 0Z 150_000Z 7Z; one 6Z 3Z 0Z 300_000Z 7Z ] with
      | label :: _ -> label === Some (
          if start = 6Z || (start = 5Z && steep) then (if Heart_laws.under green 300_000Z then 7Z else 6Z) else if start = 5Z then (if Heart_laws.under green 150_000Z then 7Z else 5Z) else start)
      | [] -> false} =
  Heart_laws.crop_steps_def (); Heart_laws.end_label_def (Some start) [ usual; wet; green; slope ] (Heart_laws.crop_steps ()); Heart_laws.crop_or_tree start usual wet green slope
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the places of the numbers and the order of the refusals are
# here. So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. Only Bigint is opened, for the signs of arithmetic, and no file of the proof gives another thing one of its names.
cat > build/image_labels/words.ml <<'END'
open Bigint
let (amount_is @ total) (l : Word_spec.word list) : {ok : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)} = Plain.amount_def l
let (word_at_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.word_at l i === (match l with [] -> Word_spec.Odd | w :: rest -> if i <= 0Z then w else Plain.word_at rest (i - 1Z))} = Plain.word_at_def l i
let (is_number_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.is_number l i === (match Plain.word_at l i with Word_spec.Word (Some _) -> true | _ -> false)} = Plain.is_number_def l i
let (is_mark_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.is_mark l i === (match Plain.word_at l i with Word_spec.Word None -> true | _ -> false)} = Plain.is_mark_def l i
let (number_at_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.number_at l i === (match Plain.word_at l i with Word_spec.Word (Some v) -> v | _ -> 0Z)} = Plain.number_at_def l i
let (outside_is @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain.outside low v high === (v < low || high < v)} = Plain.outside_def low v high
let (bad_argument_is @ total) (l : Word_spec.word list) (i : t) (low : t) (high : t) : {ok : unit | Plain.bad_argument l i low high === (not (Plain.is_number l i) || Plain.outside low (Plain.number_at l i) high)} = Plain.bad_argument_def l i low high
let (size_is @ total) (a : t option list) : {ok : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (out_is @ total) (a : t option list) (i : t) : {ok : unit | Plain.out a i === (match a with [] -> None | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (gives_is @ total) (a : t option list) (o : t) (v : t) : {ok : unit | Plain.gives a o v === (match Plain.out a o with Some w -> w = v | None -> false)} = Plain.gives_def a o v
let (is_none_is @ total) (a : t option list) (o : t) : {ok : unit | Plain.is_none a o === (match Plain.out a o with Some _ -> false | None -> true)} = Plain.is_none_def a o
let (is_figure_is @ total) (a : t option list) (o : t) (reason : t) (v : t) : {ok : unit | Plain.is_figure a o reason v === (Plain.gives a (o + 1Z) reason && (if reason = 0Z then Plain.gives a o v else Plain.is_none a o))} = Plain.is_figure_def a o reason v
let (is_nearest_is @ total) (p : t) (q : t) (r : t) : {ok : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (is_quotient_is @ total) (a : t option list) (o : t) (reason : t) (p : t) (q : t) : {ok : unit | Plain.is_quotient a o reason p q === (Plain.gives a (o + 1Z) reason && (match Plain.out a o with None -> reason <> 0Z | Some r -> reason = 0Z && Plain.is_nearest p q r))} = Plain.is_quotient_def a o reason p q
let (why_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Plain.why l p === (Plain.number_at l (p + 1Z))} = Plain.why_def l p
let (bad_cell_is @ total) (l : Word_spec.word list) (p : t) (low : t) (high : t) : {ok : unit | Plain.bad_cell l p low high === (Plain.bad_argument l (p + 1Z) 0Z 5Z || (if Plain.is_mark l p then Plain.why l p = 0Z else Plain.why l p <> 0Z || Plain.bad_argument l p low high))} = Plain.bad_cell_def l p low high
let (some_bad_is @ total) (l : Word_spec.word list) (p : t) (stop : t) (low : t) (high : t) : {ok : unit | Plain.some_bad l p stop low high === (p < stop && (Plain.bad_cell l p low high || Plain.some_bad l (p + 2Z) stop low high))} = Plain.some_bad_def l p stop low high
let (first_why_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.first_why l p stop === (if stop <= p then 0Z else if Plain.why l p <> 0Z then Plain.why l p else Plain.first_why l (p + 2Z) stop)} = Plain.first_why_def l p stop
let (known_count_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.known_count l p stop === (if stop <= p then 0Z else Plain.known_count l (p + 2Z) stop + (if Plain.why l p = 0Z then 1Z else 0Z))} = Plain.known_count_def l p stop
let (known_total_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.known_total l p stop === (if stop <= p then 0Z else Plain.known_total l (p + 2Z) stop + (if Plain.why l p = 0Z then Plain.number_at l p else 0Z))} = Plain.known_total_def l p stop
let (or_else_is @ total) (r : t) (s : t) : {ok : unit | Plain.or_else r s === (if r = 0Z then s else r)} = Plain.or_else_def r s
let (no_answer_if_is @ total) (b : bool) : {ok : unit | Plain.no_answer_if b === (if b then 5Z else 0Z)} = Plain.no_answer_if_def b
let (why_list_is @ total) (l : Word_spec.word list) (gaps : t) (p : t) (stop : t) : {ok : unit | Plain.why_list l gaps p stop === (if stop <= p then 5Z else if gaps = 1Z && 1Z <= Plain.known_count l p stop then 0Z else Plain.first_why l p stop)} = Plain.why_list_def l gaps p stop
let (satisfies_is @ total) (op : t) (x : t) (y : t) : {ok : unit | Plain.satisfies op x y === (if x < y then op = 2Z || op = 4Z || op = 6Z else if y < x then op = 2Z || op = 3Z || op = 5Z else op = 1Z || op = 5Z || op = 6Z)} = Plain.satisfies_def op x y
let (flag_is @ total) (b : bool) : {ok : unit | Plain.flag b === (if b then 1Z else 0Z)} = Plain.flag_def b
let (alone_is @ total) (a : t option list) (why : t) : {ok : unit | Plain.alone a why === (Plain.size a = 1Z && Plain.gives a 0Z why)} = Plain.alone_def a why
let (settled_is @ total) (is_question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : t option list) : {ok : unit | Plain.settled is_question argument length range says a === (if not is_question then Plain.alone a 2Z else if argument then Plain.alone a 11Z else if length then Plain.alone a 12Z else if range then Plain.alone a 13Z else Plain.gives a 0Z 0Z && says)} = Plain.settled_def is_question argument length range says a
let (value_is @ total) (a : t option list) (o : t) : {ok : unit | Plain.value a o === (match Plain.out a o with Some v -> v | None -> 0Z)} = Plain.value_def a o
let (is_figure_that_is @ total) (a : t option list) (o : t) (reason : t) (says : bool) : {ok : unit | Plain.is_figure_that a o reason says === (Plain.gives a (o + 1Z) reason && (if reason = 0Z then not (Plain.is_none a o) && says else Plain.is_none a o))} = Plain.is_figure_that_def a o reason says
let (first_reason_is @ total) (l : Common_plain.check list) : {ok : unit | Common_plain.first_reason l === (match l with [] -> 0Z | c :: rest -> if c.Common_plain.holds_ then c.Common_plain.code else Common_plain.first_reason rest)} = Common_plain.first_reason_def l
let (ends_right_is @ total) (question : bool) (reasons : Common_plain.check list) (says : bool) (a : t option list) : {ok : unit | Common_plain.ends_right question reasons says a === (if not question then Plain.alone a 2Z else if Common_plain.first_reason reasons <> 0Z then Plain.alone a (Common_plain.first_reason reasons) else Plain.gives a 0Z 0Z && says)} = Common_plain.ends_right_def question reasons says a
let (words_from_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Common_plain.words_from l i === (if i <= 0Z then l else match l with [] -> [] | _ :: rest -> Common_plain.words_from rest (i - 1Z))} = Common_plain.words_from_def l i
let (all_numbers_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Common_plain.all_numbers l i n === (n <= 0Z || (Plain.is_number l i && Common_plain.all_numbers l (i + 1Z) (n - 1Z)))} = Common_plain.all_numbers_def l i n
let (month_long_is @ total) (k : t) : {ok : unit | Common_plain.month_long k === (let m = k mod 12Z in
  if m = 1Z then (let y = k / 12Z in if y mod 100Z = 0Z then (if y mod 400Z = 0Z then 29Z else 28Z) else if y mod 4Z = 0Z then 29Z else 28Z)
  else if m = 3Z || m = 5Z || m = 8Z || m = 10Z then 30Z else 31Z)} = Common_plain.month_long_def k
let (month_first_is @ total) (k : t) : {ok : unit | Common_plain.month_first k === (if k <= 23_640Z then 0Z else Common_plain.month_first (k - 1Z) + Common_plain.month_long (k - 1Z))} = Common_plain.month_first_def k
let (local_day_is @ total) (zone : t) (time : t) : {ok : unit | Common_plain.local_day zone time === ((time + zone * 60_000Z) / 86_400_000Z)} = Common_plain.local_day_def zone time
let (falls_in_is @ total) (from : t) (behind : t) (zone : t) (time : t) : {ok : unit | Common_plain.falls_in from behind zone time === (not (Plain.outside from (Common_plain.local_day zone time) (behind - 1Z)))} = Common_plain.falls_in_def from behind zone time
let (no_window_is @ total) (from : t) (behind : t) : {ok : unit | Common_plain.no_window from behind === (Plain.outside 0Z from 84_005Z || Plain.outside 0Z behind 84_005Z || behind < from)} = Common_plain.no_window_def from behind
let (no_zone_is @ total) (zone : t) : {ok : unit | Common_plain.no_zone zone === (zone <= -721Z || 841Z <= zone)} = Common_plain.no_zone_def zone
let (windows_question_is @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.windows_question l === (let way = Plain.number_at l 1Z in let v (i : t) = Plain.number_at l i in
  Plain.amount l = 8Z && Common_plain.all_numbers l 1Z 7Z && not (Plain.outside 0Z way 3Z)
  && (way = 3Z || (v 5Z = 0Z && v 6Z = 0Z)) && (way = 1Z || way = 3Z || v 4Z = 0Z) && (way <> 2Z || v 3Z = 0Z) && not (Plain.outside 0Z (v 6Z) 2Z))} = Window_plain.windows_question_def l
let (some_late_is @ total) (at : t) (last : t) (step : t) (length : t) : {ok : unit | Window_plain.some_late at last step length === (at <= last && 1Z <= step && (84_005Z < at + length || Window_plain.some_late (at + step) last step length))} = Window_plain.some_late_def at last step length
let (windows_window_is @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.windows_window l === (let way = Plain.number_at l 1Z in let v (i : t) = Plain.number_at l i in
  if way = 0Z then Common_plain.no_window (v 2Z) (v 3Z)
  else if way = 1Z then Plain.outside 1_970Z (v 2Z) 2_199Z || Plain.outside 1Z (v 3Z) 12Z || (1Z <= v 4Z && 26_399Z <= 12Z * v 2Z + v 3Z + v 4Z - 2Z)
  else if way = 2Z then Plain.outside 1_970Z (v 2Z) 2_198Z
  else Common_plain.no_window (v 2Z) (v 3Z) || Plain.outside 1Z (v 4Z) 366Z || Plain.outside 1Z (v 5Z) 366Z || (v 6Z = 1Z && Window_plain.some_late (v 2Z) (v 3Z) (v 4Z) (v 5Z)))} = Window_plain.windows_window_def l
let (windows_size_is @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.windows_size l === (let way = Plain.number_at l 1Z in (way = 1Z && Plain.outside 1Z (Plain.number_at l 4Z) 1_000Z) || (way = 3Z && Plain.number_at l 2Z + 1_000Z * Plain.number_at l 4Z <= Plain.number_at l 3Z))} = Window_plain.windows_size_def l
let (months_say_is @ total) (k : t) (n : t) (a : t option list) (o : t) : {ok : unit | Window_plain.months_say k n a o === (n <= 0Z || (Plain.gives a o (Common_plain.month_first k) && Plain.gives a (o + 1Z) (Common_plain.month_first k + Common_plain.month_long k) && Window_plain.months_say (k + 1Z) (n - 1Z) a (o + 2Z)))} = Window_plain.months_say_def k n a o
let (steps_say_is @ total) (l : Word_spec.word list) (i : t) (n : t) (a : t option list) : {ok : unit | Window_plain.steps_say l i n a === (let from = Plain.number_at l 2Z + i * Plain.number_at l 4Z in let stop = from + Plain.number_at l 5Z in
  n <= i || (Plain.gives a (2Z + 2Z * i) from && (Plain.gives a (3Z + 2Z * i) (if Plain.number_at l 6Z = 0Z && Plain.number_at l 3Z < stop then Plain.number_at l 3Z else stop) && Window_plain.steps_say l (i + 1Z) n a)))} = Window_plain.steps_say_def l i n a
let (windows_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.windows_say l a === (let way = Plain.number_at l 1Z in let v (i : t) = Plain.number_at l i in let n = Plain.value a 1Z in
  Plain.gives a 1Z n && Plain.size a = 2Z + 2Z * n
  && (if way = 0Z then n = 1Z && Plain.gives a 2Z (v 2Z) && Plain.gives a 3Z (v 3Z)
      else if way = 1Z then n = v 4Z && Window_plain.months_say (12Z * v 2Z + v 3Z - 1Z) n a 2Z
      else if way = 2Z then n = 1Z && Plain.gives a 2Z (Common_plain.month_first (12Z * v 2Z + 6Z)) && Plain.gives a 3Z (Common_plain.month_first (12Z * v 2Z + 6Z) + (if Common_plain.month_long (12Z * v 2Z + 13Z) = 29Z then 366Z else 365Z))
      else
        let room = v 3Z - v 2Z - (if v 6Z = 2Z then v 5Z else 0Z) in   
        0Z <= n && room < n * v 4Z && (n = 0Z || (n - 1Z) * v 4Z <= room) && Window_plain.steps_say l 0Z n a))} = Window_plain.windows_say_def l a
let (windows_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.windows_right l a === (Common_plain.ends_right (Window_plain.windows_question l) [ { Common_plain.code = 11Z; Common_plain.holds_ = Window_plain.windows_window l }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone (Plain.number_at l 7Z) }; { Common_plain.code = 13Z; Common_plain.holds_ = Window_plain.windows_size l } ] (Window_plain.windows_say l a) a)} = Window_plain.windows_right_def l a
let (are_pairs_is @ total) (w : Word_spec.word list) : {ok : unit | Window_plain.are_pairs w === (match w with [] -> true | time :: rest -> (match time, rest with Word_spec.Word (Some _), Word_spec.Word _ :: more -> Window_plain.are_pairs more | _ -> false))} = Window_plain.are_pairs_def w
let (odd_time_is @ total) (w : Word_spec.word list) : {ok : unit | Window_plain.odd_time w === (match w with Word_spec.Word (Some time) :: _ :: rest -> Plain.outside 0Z time 10_000_000_000_000Z || Window_plain.odd_time rest | _ -> false)} = Window_plain.odd_time_def w
let (number_in_window_is @ total) (from : t) (behind : t) (zone : t) (w : Word_spec.word list) : {ok : unit | Window_plain.number_in_window from behind zone w === (match w with Word_spec.Word (Some time) :: _ :: rest -> Window_plain.number_in_window from behind zone rest + Plain.flag (Common_plain.falls_in from behind zone time) | _ -> 0Z)} = Window_plain.number_in_window_def from behind zone w
let (same_value_is @ total) (v : t option) (w : t option) : {ok : unit | Window_plain.same_value v w === (match v, w with None, None -> true | Some v, Some w -> v = w | _ -> false)} = Window_plain.same_value_def v w
let (stand_in_is @ total) (from : t) (behind : t) (zone : t) (w : Word_spec.word list) (r : t option list) : {ok : unit | Window_plain.stand_in from behind zone w r === (match w with
  | Word_spec.Word (Some time) :: Word_spec.Word v :: rest ->
    if Common_plain.falls_in from behind zone time then (match r with Some t :: x :: more -> t = time && Window_plain.same_value x v && Window_plain.stand_in from behind zone rest more | _ -> false) else Window_plain.stand_in from behind zone rest r
  | _ -> (match r with [] -> true | _ -> false))} = Window_plain.stand_in_def from behind zone w r
let (images_question_is @ total) (l : Word_spec.word list) : {ok : unit | Window_plain.images_question l === (Common_plain.all_numbers l 1Z 4Z && Plain.amount l = 5Z + 2Z * Plain.number_at l 4Z && Window_plain.are_pairs (Common_plain.words_from l 5Z))} = Window_plain.images_question_def l
let (images_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.images_say l a === (let from = Plain.number_at l 1Z in let behind = Plain.number_at l 2Z in let zone = Plain.number_at l 3Z in let w = Common_plain.words_from l 5Z in
  match a with _ :: n :: r -> Window_plain.same_value n (Some (Window_plain.number_in_window from behind zone w)) && Window_plain.stand_in from behind zone w r | _ -> false)} = Window_plain.images_say_def l a
let (images_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Window_plain.images_right l a === (Common_plain.ends_right (Window_plain.images_question l)
    [ { Common_plain.code = 11Z; Common_plain.holds_ = Common_plain.no_window (Plain.number_at l 1Z) (Plain.number_at l 2Z) }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone (Plain.number_at l 3Z) }; { Common_plain.code = 13Z; Common_plain.holds_ = 100_001Z <= Plain.number_at l 4Z }; { Common_plain.code = 14Z; Common_plain.holds_ = Window_plain.odd_time (Common_plain.words_from l 5Z) } ]
    (Window_plain.images_say l a) a)} = Window_plain.images_right_def l a
let (votes_at_is @ total) (s : Class_plain.span) (time : t) : {ok : unit | Class_plain.votes_at s time === (Common_plain.falls_in s.Class_plain.from_ s.Class_plain.behind_ s.Class_plain.zone_ time)} = Class_plain.votes_at_def s time
let (voters_is @ total) (s : Class_plain.span) (w : Word_spec.word list) : {ok : unit | Class_plain.voters s w === (match w with [] | [ _ ] -> 0Z | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some _) -> Class_plain.voters s rest + Plain.flag (Class_plain.votes_at s time) | _ -> Class_plain.voters s rest))} = Class_plain.voters_def s w
let (support_is @ total) (s : Class_plain.span) (c : t) (w : Word_spec.word list) : {ok : unit | Class_plain.support s c w === (match w with [] | [ _ ] -> 0Z | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some d) -> Class_plain.support s c rest + Plain.flag (Class_plain.votes_at s time && d = c) | _ -> Class_plain.support s c rest))} = Class_plain.support_def s c w
let (most_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (w : Word_spec.word list) : {ok : unit | Class_plain.most s all w === (match w with
  | [] | [ _ ] -> 0Z
  | time :: v :: rest -> let m = Class_plain.most s all rest in (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some c) -> if Class_plain.votes_at s time && m < Class_plain.support s c all then Class_plain.support s c all else m | _ -> m))} = Class_plain.most_def s all w
let (leading_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (m : t) (w : Word_spec.word list) : {ok : unit | Class_plain.leading s all m w === (match w with [] | [ _ ] -> 0Z | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some c) -> Class_plain.leading s all m rest + Plain.flag (Class_plain.votes_at s time && Class_plain.support s c all = m && Class_plain.support s c rest = 0Z) | _ -> Class_plain.leading s all m rest))} = Class_plain.leading_def s all m w
let (some_lower_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (m : t) (c : t) (w : Word_spec.word list) : {ok : unit | Class_plain.some_lower s all m c w === (match w with [] | [ _ ] -> false | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some d) -> Class_plain.votes_at s time && Class_plain.support s d all = m && d < c | _ -> false) || Class_plain.some_lower s all m c rest)} = Class_plain.some_lower_def s all m c w
let (some_later_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (m : t) (at : t) (c : t) (w : Word_spec.word list) : {ok : unit | Class_plain.some_later s all m at c w === (match w with
  | [] | [ _ ] -> false
  | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some d) -> Class_plain.votes_at s time && Class_plain.support s d all = m && (at < time || (at = time && d < c)) | _ -> false) || Class_plain.some_later s all m at c rest)} = Class_plain.some_later_def s all m at c w
let (said_last_is @ total) (s : Class_plain.span) (all : Word_spec.word list) (m : t) (c : t) (w : Word_spec.word list) : {ok : unit | Class_plain.said_last s all m c w === (match w with [] | [ _ ] -> false | time :: v :: rest -> (match time, v with Word_spec.Word (Some time), Word_spec.Word (Some d) -> Class_plain.votes_at s time && d = c && not (Class_plain.some_later s all m time c all) | _ -> false) || Class_plain.said_last s all m c rest)} = Class_plain.said_last_def s all m c w
let (shows_is @ total) (v : t option) (w : t) : {ok : unit | Class_plain.shows v w === (match v with Some v -> v = w | None -> false)} = Class_plain.shows_def v w
let (odd_class_is @ total) (w : Word_spec.word list) : {ok : unit | Class_plain.odd_class w === (match w with [] | [ _ ] -> false | _ :: v :: rest -> (match v with Word_spec.Word (Some c) -> Plain.outside 0Z c 255Z | _ -> false) || Class_plain.odd_class rest)} = Class_plain.odd_class_def w
let (class_question_is @ total) (l : Word_spec.word list) : {ok : unit | Class_plain.class_question l === (Common_plain.all_numbers l 1Z 5Z && not (Plain.outside 0Z (Plain.number_at l 4Z) 2Z) && Plain.amount l = 6Z + 2Z * Plain.number_at l 5Z && Window_plain.are_pairs (Common_plain.words_from l 6Z))} = Class_plain.class_question_def l
let (class_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Class_plain.class_checks l === ([ { Common_plain.code = 11Z; Common_plain.holds_ = Common_plain.no_window (Plain.number_at l 1Z) (Plain.number_at l 2Z) }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone (Plain.number_at l 3Z) }; { Common_plain.code = 13Z; Common_plain.holds_ = 100_001Z <= Plain.number_at l 5Z };
    { Common_plain.code = 14Z; Common_plain.holds_ = Window_plain.odd_time (Common_plain.words_from l 6Z) }; { Common_plain.code = 18Z; Common_plain.holds_ = Class_plain.odd_class (Common_plain.words_from l 6Z) } ])} = Class_plain.class_checks_def l
let (class_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Class_plain.class_say l a === (let w = Common_plain.words_from l 6Z in let tie = Plain.number_at l 4Z in let s = { Class_plain.from_ = Plain.number_at l 1Z; Class_plain.behind_ = Plain.number_at l 2Z; Class_plain.zone_ = Plain.number_at l 3Z } in
  let n = Window_plain.number_in_window s.Class_plain.from_ s.Class_plain.behind_ s.Class_plain.zone_ w in let k = Class_plain.voters s w in let m = Class_plain.most s w w in let several = Class_plain.leading s w m w in
  match a with
  | [ _; c; why; votes; known; lead ] ->
    let reason = if n = 0Z then 1Z else if k = 0Z then 2Z else if 2Z <= several && tie = 2Z then 3Z else 0Z in
    Class_plain.shows why reason && Class_plain.shows votes m && Class_plain.shows known k && Class_plain.shows lead several
    && (match c with None -> reason <> 0Z | Some c -> reason = 0Z && Class_plain.support s c w = m && (if tie = 1Z then Class_plain.said_last s w m c w else not (Class_plain.some_lower s w m c w)))
  | _ -> false)} = Class_plain.class_say_def l a
let (class_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Class_plain.class_right l a === (Common_plain.ends_right (Class_plain.class_question l) (Class_plain.class_checks l) (Class_plain.class_say l a) a)} = Class_plain.class_right_def l a
let (is_word_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Row_plain.is_word l i === (Plain.is_number l i || Plain.is_mark l i)} = Row_plain.is_word_def l i
let (all_words_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Row_plain.all_words l i n === (n <= 0Z || (Row_plain.is_word l i && Row_plain.all_words l (i + 1Z) (n - 1Z)))} = Row_plain.all_words_def l i n
let (wrong_at_is @ total) (l : Word_spec.word list) (i : t) (low : t) (high : t) : {ok : unit | Row_plain.wrong_at l i low high === (Plain.is_number l i && Plain.outside low (Plain.number_at l i) high)} = Row_plain.wrong_at_def l i low high
let (some_wrong_is @ total) (l : Word_spec.word list) (i : t) (n : t) (low : t) (high : t) : {ok : unit | Row_plain.some_wrong l i n low high === (1Z <= n && (Row_plain.wrong_at l i low high || Row_plain.some_wrong l (i + 1Z) (n - 1Z) low high))} = Row_plain.some_wrong_def l i n low high
let (value_at_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Row_plain.value_at l i === (if Plain.is_number l i then Some (Plain.number_at l i) else None)} = Row_plain.value_at_def l i
let (values_at_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Row_plain.values_at l i n === (if n <= 0Z then [] else Row_plain.value_at l i :: Row_plain.values_at l (i + 1Z) (n - 1Z))} = Row_plain.values_at_def l i n
let (one_of_is @ total) (l : Word_spec.word list) (i : t) (n : t) (v : t) : {ok : unit | Row_plain.one_of l i n v === (1Z <= n && (Plain.number_at l i = v || Row_plain.one_of l (i + 1Z) (n - 1Z) v))} = Row_plain.one_of_def l i n v
let (is_gone_is @ total) (v : t option) : {ok : unit | Row_plain.is_gone v === (match v with Some _ -> false | None -> true)} = Row_plain.is_gone_def v
let (is_value_is @ total) (v : t option) (w : t) : {ok : unit | Row_plain.is_value v w === (match v with Some v -> v = w | None -> false)} = Row_plain.is_value_def v w
let (is_same_is @ total) (v : t option) (w : t option) : {ok : unit | Row_plain.is_same v w === (match w with Some w -> Row_plain.is_value v w | None -> Row_plain.is_gone v)} = Row_plain.is_same_def v w
let (in_a_range_is @ total) (l : Word_spec.word list) (i : t) (n : t) (v : t) : {ok : unit | Vote_plain.in_a_range l i n v === (1Z <= n && ((Plain.number_at l i <= v && v <= Plain.number_at l (i + 1Z)) || Vote_plain.in_a_range l (i + 2Z) (n - 1Z) v))} = Vote_plain.in_a_range_def l i n v
let (bad_range_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Vote_plain.bad_range l i n === (1Z <= n && (Plain.number_at l i < -1_000_000_000_000Z || 1_000_000_000_000Z < Plain.number_at l (i + 1Z) || Plain.number_at l (i + 1Z) < Plain.number_at l i || Vote_plain.bad_range l (i + 2Z) (n - 1Z)))} = Vote_plain.bad_range_def l i n
let (vote_question_is @ total) (l : Word_spec.word list) : {ok : unit | Vote_plain.vote_question l === (Row_plain.is_word l 1Z && Plain.is_number l 2Z && 0Z <= Plain.number_at l 2Z && Plain.amount l = 3Z + 2Z * Plain.number_at l 2Z && Common_plain.all_numbers l 3Z (2Z * Plain.number_at l 2Z))} = Vote_plain.vote_question_def l
let (vote_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Vote_plain.vote_checks l === ([ { Common_plain.code = 13Z; Common_plain.holds_ = Plain.outside 1Z (Plain.number_at l 2Z) 20Z }; { Common_plain.code = 24Z; Common_plain.holds_ = Vote_plain.bad_range l 3Z (Plain.number_at l 2Z) }; { Common_plain.code = 15Z; Common_plain.holds_ = Row_plain.wrong_at l 1Z (-1_000_000_000_000Z) 1_000_000_000_000Z } ])} = Vote_plain.vote_checks_def l
let (vote_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Vote_plain.vote_say l a === (match a with [ _; v ] -> (match v with None -> Plain.is_mark l 1Z | Some v -> Plain.is_number l 1Z && v = Plain.flag (Vote_plain.in_a_range l 3Z (Plain.number_at l 2Z) (Plain.number_at l 1Z))) | _ -> false)} = Vote_plain.vote_say_def l a
let (vote_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Vote_plain.vote_right l a === (Common_plain.ends_right (Vote_plain.vote_question l) (Vote_plain.vote_checks l) (Vote_plain.vote_say l a) a)} = Vote_plain.vote_right_def l a
let (votes_like_is @ total) (votes : t option list) (v : t) : {ok : unit | Vote_plain.votes_like votes v === (match votes with [] -> 0Z | w :: rest -> Vote_plain.votes_like rest v + Plain.flag (Row_plain.is_value w v))} = Vote_plain.votes_like_def votes v
let (votes_gone_is @ total) (votes : t option list) : {ok : unit | Vote_plain.votes_gone votes === (match votes with [] -> 0Z | w :: rest -> Vote_plain.votes_gone rest + Plain.flag (Row_plain.is_gone w))} = Vote_plain.votes_gone_def votes
let (turnout_is @ total) (gap : t) (votes : t option list) : {ok : unit | Vote_plain.turnout gap votes === (if gap = 1Z then Plain.size votes - Vote_plain.votes_gone votes else Plain.size votes)} = Vote_plain.turnout_def gap votes
let (why_open_is @ total) (gap : t) (votes : t option list) (need : t) : {ok : unit | Vote_plain.why_open gap votes need === (if Plain.size votes = 0Z then 1Z
  else if gap = 1Z then (if Vote_plain.votes_gone votes = Plain.size votes then 2Z else 0Z)
  else if gap = 2Z then (if need <= Vote_plain.votes_like votes 1Z || Vote_plain.votes_like votes 1Z + Vote_plain.votes_gone votes < need then 0Z else 4Z)
  else if gap = 3Z && Vote_plain.votes_gone votes <> 0Z then 3Z
  else 0Z)} = Vote_plain.why_open_def gap votes need
let (verdict_is @ total) (gap : t) (votes : t option list) (need : t) (v : t option) : {ok : unit | Vote_plain.verdict gap votes need v === (if Vote_plain.why_open gap votes need <> 0Z then Row_plain.is_gone v else Row_plain.is_value v (Plain.flag (need <= Vote_plain.votes_like votes 1Z)))} = Vote_plain.verdict_def gap votes need v
let (counted_say_is @ total) (gap : t) (votes : t option list) (need : t) (r : t option list) : {ok : unit | Vote_plain.counted_say gap votes need r === (match r with
  | [ v; why; yes; no; missing; needed ] ->
    Vote_plain.verdict gap votes need v && Row_plain.is_value why (Vote_plain.why_open gap votes need) && Row_plain.is_value yes (Vote_plain.votes_like votes 1Z) && Row_plain.is_value no (Vote_plain.votes_like votes 0Z) && Row_plain.is_value missing (Vote_plain.votes_gone votes)
    && (if Vote_plain.turnout gap votes = 0Z then Row_plain.is_gone needed else Row_plain.is_value needed need)
  | _ -> false)} = Vote_plain.counted_say_def gap votes need r
let (counted_question_is @ total) (l : Word_spec.word list) : {ok : unit | Vote_plain.counted_question l === (let n = Plain.number_at l 2Z in let k = Plain.number_at l 3Z in
  Common_plain.all_numbers l 1Z 3Z && not (Plain.outside 0Z (Plain.number_at l 1Z) 3Z) && 0Z <= n && 0Z <= k && Plain.amount l = 4Z + n + k && Row_plain.all_words l 4Z n && Common_plain.all_numbers l (4Z + n) k)} = Vote_plain.counted_question_def l
let (counted_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Vote_plain.counted_checks l === (let n = Plain.number_at l 2Z in
  [ { Common_plain.code = 13Z; Common_plain.holds_ = 101Z <= n || Plain.number_at l 3Z <> n }; { Common_plain.code = 25Z; Common_plain.holds_ = Row_plain.some_wrong l (4Z + n) (Plain.number_at l 3Z) 1Z 100Z }; { Common_plain.code = 26Z; Common_plain.holds_ = Row_plain.some_wrong l 4Z n 0Z 1Z } ])} = Vote_plain.counted_checks_def l
let (counted_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Vote_plain.counted_right l a === (let n = Plain.number_at l 2Z in let gap = Plain.number_at l 1Z in let votes = Row_plain.values_at l 4Z n in
  Common_plain.ends_right (Vote_plain.counted_question l) (Vote_plain.counted_checks l) (match a with [] -> false | _ :: r -> Vote_plain.counted_say gap votes (Plain.number_at l (3Z + n + Vote_plain.turnout gap votes)) r) a)} = Vote_plain.counted_right_def l a
let (agrees_is @ total) (sign : t) (x : t) (y : t) : {ok : unit | Step_plain.agrees sign x y === (if x < y then sign = 0Z || sign = 1Z else if y < x then sign = 2Z || sign = 3Z else sign = 1Z || sign = 3Z || sign = 4Z)} = Step_plain.agrees_def sign x y
let (state_right_is @ total) (label : t option) (x : Step_plain.turn) (state : t) : {ok : unit | Step_plain.state_right label x state === (if Row_plain.is_gone label then state = 5Z
  else if not x.Step_plain.asked then state = 0Z
  else match x.Step_plain.seen with None -> state = (if x.Step_plain.drops then 4Z else 3Z) | Some v -> state = 1Z + Plain.flag (Step_plain.agrees x.Step_plain.sign v x.Step_plain.bound))} = Step_plain.state_right_def label x state
let (distance_right_is @ total) (x : Step_plain.turn) (state : t) (d : t option) : {ok : unit | Step_plain.distance_right x state d === (match d with None -> state <> 1Z && state <> 2Z | Some d -> (state = 1Z || state = 2Z) && Row_plain.is_value x.Step_plain.seen (x.Step_plain.bound + d))} = Step_plain.distance_right_def x state d
let (label_then_is @ total) (label : t option) (x : Step_plain.turn) (state : t) : {ok : unit | Step_plain.label_then label x state === (if state = 2Z then Some x.Step_plain.new_ else if state = 4Z then None else label)} = Step_plain.label_then_def label x state
let (turn_at_is @ total) (l : Word_spec.word list) (p : t) (figures : t option list) (label : t option) : {ok : unit | Step_plain.turn_at l p figures label === (let k = Plain.number_at l p in let q = p + k in
  { Step_plain.asked = (match label with Some v -> Row_plain.one_of l (p + 1Z) k v | None -> false); Step_plain.seen = Plain.out figures (Plain.number_at l (q + 1Z) - 1Z); Step_plain.sign = Plain.number_at l (q + 2Z); Step_plain.bound = Plain.number_at l (q + 3Z);
    Step_plain.new_ = Plain.number_at l (q + 4Z); Step_plain.drops = Plain.number_at l (q + 5Z) = 1Z })} = Step_plain.turn_at_def l p figures label
let (place_behind_is @ total) (l : Word_spec.word list) (p : t) (m : t) : {ok : unit | Step_plain.place_behind l p m === (if m <= 0Z then p else Step_plain.place_behind l (p + Plain.number_at l p + 6Z) (m - 1Z))} = Step_plain.place_behind_def l p m
let (steps_there_is @ total) (l : Word_spec.word list) (p : t) (m : t) : {ok : unit | Step_plain.steps_there l p m === (let k = Plain.number_at l p in m <= 0Z || (0Z <= k && Common_plain.all_numbers l p (k + 6Z) && not (Plain.outside 0Z (Plain.number_at l (p + k + 2Z)) 4Z) && not (Plain.outside 0Z (Plain.number_at l (p + k + 5Z)) 1Z) && Step_plain.steps_there l (p + k + 6Z) (m - 1Z)))} = Step_plain.steps_there_def l p m
let (odd_step_is @ total) (l : Word_spec.word list) (p : t) (m : t) (figures : t) : {ok : unit | Step_plain.odd_step l p m figures === (let k = Plain.number_at l p in
  1Z <= m
  && (Plain.outside 1Z k 256Z || Row_plain.some_wrong l (p + 1Z) k 0Z 255Z || Plain.outside 1Z (Plain.number_at l (p + k + 1Z)) figures || Plain.outside (-1_000_000_000_000Z) (Plain.number_at l (p + k + 3Z)) 1_000_000_000_000Z
      || Plain.outside 0Z (Plain.number_at l (p + k + 4Z)) 255Z || Step_plain.odd_step l (p + k + 6Z) (m - 1Z) figures))} = Step_plain.odd_step_def l p m figures
let (steps_say_is_2 @ total) (l : Word_spec.word list) (p : t) (m : t) (figures : t option list) (i : t) (label : t option) (last : t) (label_ : t option) (last_ : t) (r : t option list) : {ok : unit | Step_plain.steps_say l p m figures i label last label_ last_ r === (if m <= 0Z then (match r with [] -> Row_plain.is_same label_ label && last_ = last | _ :: _ -> false)
  else
    match r with
    | Some state :: d :: more ->
      let x = Step_plain.turn_at l p figures label in
      Step_plain.state_right label x state && Step_plain.distance_right x state d
      && Step_plain.steps_say l (p + Plain.number_at l p + 6Z) (m - 1Z) figures (i + 1Z) (Step_plain.label_then label x state) (if state = 2Z || state = 4Z then i else last) label_ last_ more
    | _ -> false)} = Step_plain.steps_say_def l p m figures i label last label_ last_ r
let (course_say_is @ total) (l : Word_spec.word list) (p : t) (m : t) (figures : t option list) (start : t option) (r : t option list) : {ok : unit | Step_plain.course_say l p m figures start r === (match r with label :: Some last :: states -> Step_plain.steps_say l p m figures 1Z start 0Z label last states | _ -> false)} = Step_plain.course_say_def l p m figures start r
let (steps_question_is @ total) (l : Word_spec.word list) : {ok : unit | Step_plain.steps_question l === (let n = Plain.number_at l 2Z in let m = Plain.number_at l 3Z in
  Row_plain.is_word l 1Z && Plain.is_number l 2Z && Plain.is_number l 3Z && 0Z <= n && 0Z <= m && Row_plain.all_words l 4Z n && Step_plain.steps_there l (4Z + n) m && Plain.amount l = Step_plain.place_behind l (4Z + n) m)} = Step_plain.steps_question_def l
let (steps_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Step_plain.steps_checks l === (let n = Plain.number_at l 2Z in let m = Plain.number_at l 3Z in
  [ { Common_plain.code = 13Z; Common_plain.holds_ = 101Z <= n || 101Z <= m }; { Common_plain.code = 27Z; Common_plain.holds_ = Row_plain.wrong_at l 1Z 0Z 255Z }; { Common_plain.code = 28Z; Common_plain.holds_ = Row_plain.some_wrong l 4Z n (-1_000_000_000_000Z) 1_000_000_000_000Z };
    { Common_plain.code = 29Z; Common_plain.holds_ = Step_plain.odd_step l (4Z + n) m n } ])} = Step_plain.steps_checks_def l
let (steps_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Step_plain.steps_right l a === (let n = Plain.number_at l 2Z in Common_plain.ends_right (Step_plain.steps_question l) (Step_plain.steps_checks l) (match a with [] -> false | _ :: r -> Step_plain.course_say l (4Z + n) (Plain.number_at l 3Z) (Row_plain.values_at l 4Z n) (Row_plain.value_at l 1Z) r) a)} = Step_plain.steps_right_def l a
let (known_in_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Centre_plain.known_in l i n === (if n <= 0Z then 0Z else Centre_plain.known_in l (i + 1Z) (n - 1Z) + Plain.flag (Plain.is_number l i))} = Centre_plain.known_in_def l i n
let (no_hole_is @ total) (l : Word_spec.word list) (i : t) (p : t) (n : t) : {ok : unit | Centre_plain.no_hole l i p n === (n <= 0Z || ((not (Plain.is_number l i) || Plain.is_number l p) && Centre_plain.no_hole l (i + 1Z) (p + 1Z) (n - 1Z)))} = Centre_plain.no_hole_def l i p n
let (apart_by_is @ total) (l : Word_spec.word list) (i : t) (p : t) (n : t) : {ok : unit | Centre_plain.apart_by l i p n === (if n <= 0Z then 0Z else Centre_plain.apart_by l (i + 1Z) (p + 1Z) (n - 1Z) + (if Plain.is_number l i && Plain.is_number l p then (Plain.number_at l p - Plain.number_at l i) * (Plain.number_at l p - Plain.number_at l i) else 0Z))} = Centre_plain.apart_by_def l i p n
let (usable_is @ total) (l : Word_spec.word list) (but : t option) (p : t) : {ok : unit | Centre_plain.usable l but p === (let n = Plain.number_at l 1Z in Plain.is_number l p && not (Row_plain.one_of l (5Z + n) (Plain.number_at l 3Z) (Plain.number_at l p)) && not (Row_plain.is_value but (Plain.number_at l p)) && Centre_plain.no_hole l 5Z (p + 1Z) n)} = Centre_plain.usable_def l but p
let (far_from_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Centre_plain.far_from l p === (Centre_plain.apart_by l 5Z (p + 1Z) (Plain.number_at l 1Z))} = Centre_plain.far_from_def l p
let (none_usable_is @ total) (l : Word_spec.word list) (but : t option) (p : t) (m : t) : {ok : unit | Centre_plain.none_usable l but p m === (m <= 0Z || (not (Centre_plain.usable l but p) && Centre_plain.none_usable l but (p + Plain.number_at l 1Z + 1Z) (m - 1Z)))} = Centre_plain.none_usable_def l but p m
let (none_nearer_is @ total) (l : Word_spec.word list) (but : t option) (d : t) (p : t) (m : t) : {ok : unit | Centre_plain.none_nearer l but d p m === (m <= 0Z || ((not (Centre_plain.usable l but p) || d <= Centre_plain.far_from l p) && Centre_plain.none_nearer l but d (p + Plain.number_at l 1Z + 1Z) (m - 1Z)))} = Centre_plain.none_nearer_def l but d p m
let (first_so_far_is @ total) (l : Word_spec.word list) (but : t option) (d : t) (p : t) (m : t) (i : t) (c : t) (q : t option) : {ok : unit | Centre_plain.first_so_far l but d p m i c q === (1Z <= m
  && (if Centre_plain.usable l but p && Centre_plain.far_from l p = d then Plain.number_at l p = c && (match q with Some q -> q = i | None -> true) else Centre_plain.first_so_far l but d (p + Plain.number_at l 1Z + 1Z) (m - 1Z) (i + 1Z) c q))} = Centre_plain.first_so_far_def l but d p m i c q
let (centres_there_is @ total) (l : Word_spec.word list) (p : t) (m : t) : {ok : unit | Centre_plain.centres_there l p m === (let n = Plain.number_at l 1Z in if m <= 0Z then Plain.amount l = p else Plain.is_number l p && Row_plain.all_words l (p + 1Z) n && Centre_plain.centres_there l (p + n + 1Z) (m - 1Z))} = Centre_plain.centres_there_def l p m
let (odd_kind_is @ total) (l : Word_spec.word list) (p : t) (m : t) : {ok : unit | Centre_plain.odd_kind l p m === (1Z <= m && (Plain.outside 0Z (Plain.number_at l p) 255Z || Centre_plain.odd_kind l (p + Plain.number_at l 1Z + 1Z) (m - 1Z)))} = Centre_plain.odd_kind_def l p m
let (odd_values_is @ total) (l : Word_spec.word list) (p : t) (m : t) : {ok : unit | Centre_plain.odd_values l p m === (1Z <= m && (Row_plain.some_wrong l (p + 1Z) (Plain.number_at l 1Z) (-1_000_000Z) 1_000_000Z || Centre_plain.odd_values l (p + Plain.number_at l 1Z + 1Z) (m - 1Z)))} = Centre_plain.odd_values_def l p m
let (first_centre_is @ total) (l : Word_spec.word list) : {ok : unit | Centre_plain.first_centre l === (5Z + Plain.number_at l 1Z + Plain.number_at l 3Z)} = Centre_plain.first_centre_def l
let (nearest_question_is @ total) (l : Word_spec.word list) : {ok : unit | Centre_plain.nearest_question l === (let n = Plain.number_at l 1Z in let j = Plain.number_at l 3Z in
  Common_plain.all_numbers l 1Z 4Z && 0Z <= n && 0Z <= Plain.number_at l 2Z && 0Z <= j && Row_plain.all_words l 5Z n && Common_plain.all_numbers l (5Z + n) j && Centre_plain.centres_there l (Centre_plain.first_centre l) (Plain.number_at l 2Z))} = Centre_plain.nearest_question_def l
let (nearest_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Centre_plain.nearest_checks l === (let n = Plain.number_at l 1Z in let m = Plain.number_at l 2Z in let j = Plain.number_at l 3Z in let p = Centre_plain.first_centre l in
  [ { Common_plain.code = 13Z; Common_plain.holds_ = Plain.outside 1Z n 1_000Z || 1_001Z <= m || 257Z <= j }; { Common_plain.code = 18Z; Common_plain.holds_ = Row_plain.some_wrong l (5Z + n) j 0Z 255Z || Centre_plain.odd_kind l p m };
    { Common_plain.code = 15Z; Common_plain.holds_ = Row_plain.some_wrong l 5Z n (-1_000_000Z) 1_000_000Z || Centre_plain.odd_values l p m }; { Common_plain.code = 20Z; Common_plain.holds_ = Plain.outside 1Z (Plain.number_at l 4Z) n } ])} = Centre_plain.nearest_checks_def l
let (nearest_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Centre_plain.nearest_say l a === (let k = Centre_plain.known_in l 5Z (Plain.number_at l 1Z) in let p = Centre_plain.first_centre l in let m = Plain.number_at l 2Z in
  match a with
  | [ _; c; why; place; d; next; next_d; dates ] ->
    Row_plain.is_value dates k
    && (if k < Plain.number_at l 4Z || Centre_plain.none_usable l None p m then Row_plain.is_value why (if k < Plain.number_at l 4Z then 1Z else 2Z) && Row_plain.is_gone c && Row_plain.is_gone place && Row_plain.is_gone d && Row_plain.is_gone next && Row_plain.is_gone next_d
        else
          Row_plain.is_value why 0Z
          && (match c, place, d with
              | Some c_, Some _, Some d ->
                Centre_plain.none_nearer l None d p m && Centre_plain.first_so_far l None d p m 1Z c_ place
                && (match next, next_d with
                    | None, None -> Centre_plain.none_usable l c p m
                    | Some e, Some f -> Centre_plain.none_nearer l c f p m && Centre_plain.first_so_far l c f p m 1Z e None
                    | _ -> false)
              | _ -> false))
  | _ -> false)} = Centre_plain.nearest_say_def l a
let (nearest_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Centre_plain.nearest_right l a === (Common_plain.ends_right (Centre_plain.nearest_question l) (Centre_plain.nearest_checks l) (Centre_plain.nearest_say l a) a)} = Centre_plain.nearest_right_def l a
let (water_words_is @ total) (dry : t) : {ok : unit | Water_plain.water_words dry === (let n (v : t) = Word_spec.Word (Some v) in
  [ n 1Z; n 0Z; n 1Z; n 4Z; n 1Z; n 2Z; n dry; n 2Z; n 0Z; n 2Z; n 2Z; n 4Z; n 1Z; n 3Z; n 0Z; n 3Z; n 0Z; n 2Z; n 3Z; n 3Z; n 4Z; n 1Z; n 4Z; n 0Z; n 3Z; n 2Z; n 3Z; n 4Z; n 4Z; n 0Z; n 150_000Z; n 0Z; n 0Z ])} = Water_plain.water_words_def dry
let (water_say_is @ total) (gap : t) (dry : t) (index : t option) (first : t option list) (second : t option list) (third : t option list) (r : t option list) : {ok : unit | Water_plain.water_say gap dry index first second third r === (match r with
  | kharif :: rabi :: zaid :: more ->
    Vote_plain.verdict gap first 3Z kharif && Vote_plain.verdict gap second 2Z rabi && Vote_plain.verdict gap third 2Z zaid && Step_plain.course_say (Water_plain.water_words dry) 0Z 4Z [ kharif; rabi; zaid; index ] (Some 0Z) more
  | _ -> false)} = Water_plain.water_say_def gap dry index first second third r
let (water_question_is @ total) (l : Word_spec.word list) : {ok : unit | Water_plain.water_question l === (Plain.amount l = 16Z && Plain.is_number l 1Z && Plain.is_number l 2Z && Row_plain.is_word l 3Z && Row_plain.all_words l 4Z 12Z && not (Plain.outside 0Z (Plain.number_at l 1Z) 3Z) && not (Plain.outside 0Z (Plain.number_at l 2Z) 1Z))} = Water_plain.water_question_def l
let (water_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Water_plain.water_checks l === ([ { Common_plain.code = 26Z; Common_plain.holds_ = Row_plain.some_wrong l 4Z 12Z 0Z 1Z }; { Common_plain.code = 28Z; Common_plain.holds_ = Row_plain.wrong_at l 3Z (-1_000_000_000_000Z) 1_000_000_000_000Z } ])} = Water_plain.water_checks_def l
let (water_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Water_plain.water_right l a === (Common_plain.ends_right (Water_plain.water_question l) (Water_plain.water_checks l)
    (match a with [] -> false | _ :: r -> Water_plain.water_say (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Row_plain.value_at l 3Z) (Row_plain.values_at l 4Z 4Z) (Row_plain.values_at l 8Z 4Z) (Row_plain.values_at l 12Z 4Z) r) a)} = Water_plain.water_right_def l a
let (votes_for_trees_is @ total) (v : t option) (low : t) (high : t) (other : t) : {ok : unit | Tree_plain.votes_for_trees v low high other === (match v with None -> None | Some v -> Some (Plain.flag (v = other || not (Plain.outside low v high))))} = Tree_plain.votes_for_trees_def v low high other
let (glc_there_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.glc_there l === (let one = Tree_plain.votes_for_trees (Row_plain.value_at l 2Z) 51Z 92Z 51Z in let two = Tree_plain.votes_for_trees (Row_plain.value_at l 3Z) 51Z 92Z 51Z in
  if Plain.number_at l 5Z < Plain.number_at l 1Z then [] else if Plain.number_at l 5Z = Plain.number_at l 1Z then [ one ] else [ one; two ])} = Tree_plain.glc_there_def l
let (taking_part_is @ total) (votes : t option list) : {ok : unit | Tree_plain.taking_part votes === (match votes with [] -> [] | v :: rest -> if Row_plain.is_value v 2Z then Tree_plain.taking_part rest else v :: Tree_plain.taking_part rest)} = Tree_plain.taking_part_def votes
let (trees_say_is @ total) (l : Word_spec.word list) (world : t option) (r : t option list) : {ok : unit | Tree_plain.trees_say l world r === (match r with
  | glc :: two :: three :: more ->
    (match Tree_plain.glc_there l with [] -> Row_plain.is_value glc 2Z | _ :: _ -> Vote_plain.verdict (Plain.number_at l 11Z) (Tree_plain.glc_there l) 1Z glc)
    && Row_plain.is_same two (if Plain.number_at l 1Z < Plain.number_at l 6Z then Some 2Z else Tree_plain.votes_for_trees world 1Z 1Z 1Z)
    && Row_plain.is_same three (if Plain.number_at l 1Z < Plain.number_at l 7Z then Some 2Z else Tree_plain.votes_for_trees (Row_plain.value_at l 4Z) 6Z 6Z 13Z)
    && (let votes = Tree_plain.taking_part [ glc; two; three ] in Vote_plain.counted_say (Plain.number_at l 12Z) votes (Plain.number_at l (7Z + Vote_plain.turnout (Plain.number_at l 12Z) votes)) more)
  | _ -> false)} = Tree_plain.trees_say_def l world r
let (trees_words_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.trees_words l === (Plain.is_number l 1Z && Row_plain.all_words l 2Z 3Z && Common_plain.all_numbers l 5Z 8Z && not (Plain.outside 0Z (Plain.number_at l 11Z) 3Z) && not (Plain.outside 0Z (Plain.number_at l 12Z) 3Z))} = Tree_plain.trees_words_def l
let (some_year_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.some_year l === (Plain.outside 2_000Z (Plain.number_at l 1Z) 2_199Z || Row_plain.some_wrong l 5Z 3Z 2_000Z 2_200Z)} = Tree_plain.some_year_def l
let (trees_question_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.trees_question l === (Plain.amount l = 14Z && Tree_plain.trees_words l && Row_plain.is_word l 13Z)} = Tree_plain.trees_question_def l
let (trees_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Tree_plain.trees_checks l === ([ { Common_plain.code = 30Z; Common_plain.holds_ = Tree_plain.some_year l }; { Common_plain.code = 18Z; Common_plain.holds_ = Row_plain.some_wrong l 2Z 3Z 0Z 255Z || Row_plain.wrong_at l 13Z 0Z 255Z }; { Common_plain.code = 25Z; Common_plain.holds_ = Row_plain.some_wrong l 8Z 3Z 1Z 3Z } ])} = Tree_plain.trees_checks_def l
let (trees_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Tree_plain.trees_right l a === (Common_plain.ends_right (Tree_plain.trees_question l) (Tree_plain.trees_checks l) (match a with [] -> false | _ :: r -> Tree_plain.trees_say l (Row_plain.value_at l 13Z) r) a)} = Tree_plain.trees_right_def l a
let (all_but_last_is @ total) (zone : t) (k : t) (m : t) : {ok : unit | Image_plain.all_but_last zone k m === ({ from_ = Common_plain.month_first k; behind_ = Common_plain.month_first m - 1Z; zone_ = zone })} = Image_plain.all_but_last_def zone k m
let (july_is @ total) (y : t) : {ok : unit | Image_plain.july y === (12Z * y + 6Z)} = Image_plain.july_def y
let (plus_place_is @ total) (wet : bool) (p : t) : {ok : unit | Image_plain.plus_place wet p === (if wet then p + 3Z else p + 5Z)} = Image_plain.plus_place_def wet p
let (minus_place_is @ total) (wet : bool) (p : t) : {ok : unit | Image_plain.minus_place wet p === (if wet then p + 5Z else p + 4Z)} = Image_plain.minus_place_def wet p
let (below_4096_is @ total) (q : t) : {ok : unit | Image_plain.below_4096 q === (if q < 4_096Z then q else Image_plain.below_4096 (q - 4_096Z))} = Image_plain.below_4096_def q
let (clear_at_is @ total) (l : Word_spec.word list) (cloud : t) (p : t) : {ok : unit | Image_plain.clear_at l cloud p === (
  Plain.is_number l (p + 1Z) && Plain.number_at l (p + 1Z) < cloud && Plain.is_number l (p + 2Z) && 0Z <= Plain.number_at l (p + 2Z) && Image_plain.below_4096 (Plain.number_at l (p + 2Z)) < 1_024Z)} = Image_plain.clear_at_def l cloud p
let (has_index_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (p : t) : {ok : unit | Image_plain.has_index l wet cloud s p === (let i = Image_plain.plus_place wet p in let j = Image_plain.minus_place wet p in Class_plain.votes_at s (Plain.number_at l p) && Image_plain.clear_at l cloud p && Plain.is_number l i && Plain.is_number l j && 0Z <= Plain.number_at l i && 0Z <= Plain.number_at l j)} = Image_plain.has_index_def l wet cloud s p
let (index_up_to_is @ total) (l : Word_spec.word list) (wet : bool) (p : t) (r : t) : {ok : unit | Image_plain.index_up_to l wet p r === (let x = Plain.number_at l (Image_plain.plus_place wet p) in let y = Plain.number_at l (Image_plain.minus_place wet p) in if x + y = 0Z then 0Z <= r else 2Z * (1_000_000Z * (x - y)) < (2Z * r + 1Z) * (x + y))} = Image_plain.index_up_to_def l wet p r
let (index_is_is @ total) (l : Word_spec.word list) (wet : bool) (p : t) (r : t) : {ok : unit | Image_plain.index_is l wet p r === (let x = Plain.number_at l (Image_plain.plus_place wet p) in let y = Plain.number_at l (Image_plain.minus_place wet p) in if x + y = 0Z then r = 0Z else Plain.is_nearest (1_000_000Z * (x - y)) (x + y) r)} = Image_plain.index_is_def l wet p r
let (no_index_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (p : t) (n : t) : {ok : unit | Image_plain.no_index l wet cloud s p n === (n <= 0Z || (not (Image_plain.has_index l wet cloud s p) && Image_plain.no_index l wet cloud s (p + 6Z) (n - 1Z)))} = Image_plain.no_index_def l wet cloud s p n
let (none_higher_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (r : t) (p : t) (n : t) : {ok : unit | Image_plain.none_higher l wet cloud s r p n === (n <= 0Z || ((not (Image_plain.has_index l wet cloud s p) || Image_plain.index_up_to l wet p r) && Image_plain.none_higher l wet cloud s r (p + 6Z) (n - 1Z)))} = Image_plain.none_higher_def l wet cloud s r p n
let (one_as_high_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (r : t) (p : t) (n : t) : {ok : unit | Image_plain.one_as_high l wet cloud s r p n === (1Z <= n && ((Image_plain.has_index l wet cloud s p && Image_plain.index_is l wet p r) || Image_plain.one_as_high l wet cloud s r (p + 6Z) (n - 1Z)))} = Image_plain.one_as_high_def l wet cloud s r p n
let (top_say_is @ total) (l : Word_spec.word list) (wet : bool) (cloud : t) (s : Class_plain.span) (p : t) (n : t) (v : t option) : {ok : unit | Image_plain.top_say l wet cloud s p n v === (match v with None -> Image_plain.no_index l wet cloud s p n | Some r -> Image_plain.none_higher l wet cloud s r p n && Image_plain.one_as_high l wet cloud s r p n)} = Image_plain.top_say_def l wet cloud s p n v
let (waves_is @ total) (l : Word_spec.word list) (s : Class_plain.span) (p : t) (n : t) : {ok : unit | Image_plain.waves l s p n === (if n <= 0Z then 0Z else Image_plain.waves l s (p + 2Z) (n - 1Z) + Plain.flag (Class_plain.votes_at s (Plain.number_at l p) && Plain.is_number l (p + 1Z)))} = Image_plain.waves_def l s p n
let (low_waves_is @ total) (l : Word_spec.word list) (s : Class_plain.span) (p : t) (n : t) : {ok : unit | Image_plain.low_waves l s p n === (if n <= 0Z then 0Z else Image_plain.low_waves l s (p + 2Z) (n - 1Z) + Plain.flag (Class_plain.votes_at s (Plain.number_at l p) && Plain.is_number l (p + 1Z) && Plain.number_at l (p + 1Z) < -16_000_000Z))} = Image_plain.low_waves_def l s p n
let (radar_say_is @ total) (l : Word_spec.word list) (s : Class_plain.span) (p : t) (n : t) (v : t option) : {ok : unit | Image_plain.radar_say l s p n v === (let all = Image_plain.waves l s p n in match v with None -> all = 0Z | Some v -> all <> 0Z && v = Plain.flag (all < 2Z * Image_plain.low_waves l s p n))} = Image_plain.radar_say_def l s p n v
let (usual_say_is @ total) (s : Class_plain.span) (w : Word_spec.word list) (v : t option) : {ok : unit | Image_plain.usual_say s w v === (match v with
  | None -> Class_plain.voters s w = 0Z
  | Some c -> let m = Class_plain.support s c w in Class_plain.voters s w <> 0Z && m = Class_plain.most s w w && not (Class_plain.some_lower s w m c w))} = Image_plain.usual_say_def s w v
let (wet_say_is @ total) (s : Class_plain.span) (w : Word_spec.word list) (v : t option) : {ok : unit | Image_plain.wet_say s w v === (if Window_plain.number_in_window s.from_ s.behind_ s.zone_ w = 0Z then Row_plain.is_value v 0Z
  else if Class_plain.voters s w = 0Z then Row_plain.is_gone v
  else Row_plain.is_value v (Plain.flag (Class_plain.support s 0Z w = Class_plain.most s w w)))} = Image_plain.wet_say_def s w v
let (all_timed_is @ total) (l : Word_spec.word list) (p : t) (n : t) (values : t) : {ok : unit | Image_plain.all_timed l p n values === (n <= 0Z || (Plain.is_number l p && Row_plain.all_words l (p + 1Z) values && Image_plain.all_timed l (p + values + 1Z) (n - 1Z) values))} = Image_plain.all_timed_def l p n values
let (odd_timed_is @ total) (l : Word_spec.word list) (p : t) (n : t) (values : t) : {ok : unit | Image_plain.odd_timed l p n values === (1Z <= n && (Plain.outside 0Z (Plain.number_at l p) 10_000_000_000_000Z || Image_plain.odd_timed l (p + values + 1Z) (n - 1Z) values))} = Image_plain.odd_timed_def l p n values
let (odd_values_is_2 @ total) (l : Word_spec.word list) (p : t) (n : t) (values : t) (most : t) : {ok : unit | Image_plain.odd_values l p n values most === (1Z <= n && (Row_plain.some_wrong l (p + 1Z) values (0Z - most) most || Image_plain.odd_values l (p + values + 1Z) (n - 1Z) values most))} = Image_plain.odd_values_def l p n values most
let (odd_scenes_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Image_plain.odd_scenes l p n === (
  1Z <= n && (Row_plain.wrong_at l (p + 1Z) 0Z 100_000_000Z || Row_plain.wrong_at l (p + 2Z) 0Z 65_535Z || Row_plain.some_wrong l (p + 3Z) 3Z (-1_000_000_000Z) 1_000_000_000Z || Image_plain.odd_scenes l (p + 6Z) (n - 1Z)))} = Image_plain.odd_scenes_def l p n
let (images_there_is @ total) (l : Word_spec.word list) (p : t) (r : t) (n : t) (i : t) : {ok : unit | Image_plain.images_there l p r n i === (0Z <= r && 0Z <= n && 0Z <= i && Plain.amount l = p + 2Z * r + 6Z * n + 2Z * i && Image_plain.all_timed l p r 1Z && Image_plain.all_timed l (p + 2Z * r) n 5Z && Window_plain.are_pairs (Common_plain.words_from l (p + 2Z * r + 6Z * n)))} = Image_plain.images_there_def l p r n i
let (images_checks_is @ total) (l : Word_spec.word list) (y : t) (zone : t) (cloud : t) (p : t) (r : t) (n : t) (i : t) : {ok : unit | Image_plain.images_checks l y zone cloud p r n i === (let w = Common_plain.words_from l (p + 2Z * r + 6Z * n) in
  [ { Common_plain.code = 30Z; Common_plain.holds_ = Plain.outside 1_970Z y 2_199Z }; { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone zone }; { Common_plain.code = 13Z; Common_plain.holds_ = 100_001Z <= r || 10_001Z <= n || 100_001Z <= i };
    { Common_plain.code = 14Z; Common_plain.holds_ = Image_plain.odd_timed l p r 1Z || Image_plain.odd_timed l (p + 2Z * r) n 5Z || Window_plain.odd_time w };
    { Common_plain.code = 15Z; Common_plain.holds_ = Plain.outside 0Z cloud 100_000_000Z || Image_plain.odd_values l p r 1Z 1_000_000_000_000Z || Image_plain.odd_scenes l (p + 2Z * r) n }; { Common_plain.code = 18Z; Common_plain.holds_ = Class_plain.odd_class w } ])} = Image_plain.images_checks_def l y zone cloud p r n i
let (label_images_is @ total) (l : Word_spec.word list) : {ok : unit | Year_plain.label_images l === (Step_plain.place_behind l (9Z + Plain.number_at l 4Z) (Plain.number_at l 5Z))} = Year_plain.label_images_def l
let (label_question_is @ total) (l : Word_spec.word list) : {ok : unit | Year_plain.label_question l === (let n = Plain.number_at l 4Z in let m = Plain.number_at l 5Z in
  Common_plain.all_numbers l 1Z 7Z && Row_plain.is_word l 8Z && 0Z <= n && 0Z <= m && Row_plain.all_words l 9Z n && Step_plain.steps_there l (9Z + n) m && Image_plain.images_there l (Year_plain.label_images l) 0Z (Plain.number_at l 6Z) (Plain.number_at l 7Z))} = Year_plain.label_question_def l
let (label_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Year_plain.label_checks l === (let n = Plain.number_at l 4Z in let m = Plain.number_at l 5Z in let why = Common_plain.first_reason (Image_plain.images_checks l (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z) (Year_plain.label_images l) 0Z (Plain.number_at l 6Z) (Plain.number_at l 7Z)) in
  [ { Common_plain.code = 13Z; Common_plain.holds_ = 98Z <= n || 101Z <= m }; { Common_plain.code = 27Z; Common_plain.holds_ = Row_plain.wrong_at l 8Z 0Z 255Z }; { Common_plain.code = 28Z; Common_plain.holds_ = Row_plain.some_wrong l 9Z n (-1_000_000_000_000Z) 1_000_000_000_000Z };
    { Common_plain.code = 29Z; Common_plain.holds_ = Step_plain.odd_step l (9Z + n) m (n + 3Z) }; { Common_plain.code = why; Common_plain.holds_ = why <> 0Z } ])} = Year_plain.label_checks_def l
let (label_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Year_plain.label_say l a === (let n = Plain.number_at l 4Z in let k = Image_plain.july (Plain.number_at l 1Z) in let s = Image_plain.all_but_last (Plain.number_at l 2Z) k (k + 12Z) in let p = Year_plain.label_images l in let many = Plain.number_at l 6Z in let cloud = Plain.number_at l 3Z in
  match a with
  | _ :: usual :: wet :: green :: r ->
    Image_plain.usual_say s (Common_plain.words_from l (p + 6Z * many)) usual && Image_plain.top_say l true cloud s p many wet && Image_plain.top_say l false cloud s p many green
    && Step_plain.course_say l (9Z + n) (Plain.number_at l 5Z) (usual :: wet :: green :: Row_plain.values_at l 9Z n) (Row_plain.value_at l 8Z) r
  | _ -> false)} = Year_plain.label_say_def l a
let (label_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Year_plain.label_right l a === (Common_plain.ends_right (Year_plain.label_question l) (Year_plain.label_checks l) (Year_plain.label_say l a) a)} = Year_plain.label_right_def l a
let (water_images_question_is @ total) (l : Word_spec.word list) : {ok : unit | Year_plain.water_images_question l === (Common_plain.all_numbers l 1Z 8Z && not (Plain.outside 0Z (Plain.number_at l 1Z) 3Z) && not (Plain.outside 0Z (Plain.number_at l 2Z) 1Z) && Image_plain.images_there l 9Z (Plain.number_at l 6Z) (Plain.number_at l 7Z) (Plain.number_at l 8Z))} = Year_plain.water_images_question_def l
let (radar_months_is @ total) (l : Word_spec.word list) (zone : t) (k : t) (votes : t option list) : {ok : unit | Year_plain.radar_months l zone k votes === (match votes with [] -> true | v :: rest -> Image_plain.radar_say l (Image_plain.all_but_last zone k (k + 1Z)) 9Z (Plain.number_at l 6Z) v && Year_plain.radar_months l zone (k + 1Z) rest)} = Year_plain.radar_months_def l zone k votes
let (wet_months_is @ total) (w : Word_spec.word list) (zone : t) (k : t) (votes : t option list) : {ok : unit | Year_plain.wet_months w zone k votes === (match votes with [] -> true | v :: rest -> Image_plain.wet_say (Image_plain.all_but_last zone k (k + 1Z)) w v && Year_plain.wet_months w zone (k + 1Z) rest)} = Year_plain.wet_months_def w zone k votes
let (water_images_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Year_plain.water_images_say l a === (let zone = Plain.number_at l 4Z in let k = Image_plain.july (Plain.number_at l 3Z) in let p = 9Z + 2Z * Plain.number_at l 6Z in let w = Common_plain.words_from l (p + 6Z * Plain.number_at l 7Z) in
  match a with
  | _ :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: index :: r ->
    Year_plain.radar_months l zone k [ v1; v2; v3; v4 ] && Year_plain.wet_months w zone (k + 4Z) [ v5; v6; v7; v8 ] && Year_plain.wet_months w zone (k + 8Z) [ v9; v10; v11; v12 ]
    && Image_plain.top_say l true (Plain.number_at l 5Z) (Image_plain.all_but_last zone k (k + 12Z)) p (Plain.number_at l 7Z) index
    && Water_plain.water_say (Plain.number_at l 1Z) (Plain.number_at l 2Z) index [ v1; v2; v3; v4 ] [ v5; v6; v7; v8 ] [ v9; v10; v11; v12 ] r
  | _ -> false)} = Year_plain.water_images_say_def l a
let (water_images_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Year_plain.water_images_right l a === (Common_plain.ends_right (Year_plain.water_images_question l) (Image_plain.images_checks l (Plain.number_at l 3Z) (Plain.number_at l 4Z) (Plain.number_at l 5Z) 9Z (Plain.number_at l 6Z) (Plain.number_at l 7Z) (Plain.number_at l 8Z)) (Year_plain.water_images_say l a) a)} = Year_plain.water_images_right_def l a
let (trees_images_question_is @ total) (l : Word_spec.word list) : {ok : unit | Year_plain.trees_images_question l === (Tree_plain.trees_words l && Plain.is_number l 13Z && Plain.is_number l 14Z && Image_plain.images_there l 15Z 0Z 0Z (Plain.number_at l 14Z))} = Year_plain.trees_images_question_def l
let (trees_images_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Year_plain.trees_images_checks l === (let why = Common_plain.first_reason (Image_plain.images_checks l (Plain.number_at l 1Z) (Plain.number_at l 13Z) 0Z 15Z 0Z 0Z (Plain.number_at l 14Z)) in
  [ { Common_plain.code = 30Z; Common_plain.holds_ = Tree_plain.some_year l }; { Common_plain.code = 18Z; Common_plain.holds_ = Row_plain.some_wrong l 2Z 3Z 0Z 255Z }; { Common_plain.code = 25Z; Common_plain.holds_ = Row_plain.some_wrong l 8Z 3Z 1Z 3Z }; { Common_plain.code = why; Common_plain.holds_ = why <> 0Z } ])} = Year_plain.trees_images_checks_def l
let (trees_images_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Year_plain.trees_images_say l a === (let k = Image_plain.july (Plain.number_at l 1Z) in
  match a with
  | _ :: world :: r -> Image_plain.usual_say { Class_plain.from_ = Common_plain.month_first k; behind_ = Common_plain.month_first (k + 12Z); zone_ = Plain.number_at l 13Z } (Common_plain.words_from l 15Z) world && Tree_plain.trees_say l world r
  | _ -> false)} = Year_plain.trees_images_say_def l a
let (trees_images_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Year_plain.trees_images_right l a === (Common_plain.ends_right (Year_plain.trees_images_question l) (Year_plain.trees_images_checks l) (Year_plain.trees_images_say l a) a)} = Year_plain.trees_images_right_def l a
let (right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (let k = Plain.number_at l 0Z in
  if k = 1Z then Vote_plain.vote_right l a
  else if k = 2Z then Vote_plain.counted_right l a
  else if k = 3Z then Step_plain.steps_right l a
  else if k = 4Z then Centre_plain.nearest_right l a
  else if k = 5Z then Water_plain.water_right l a
  else if k = 6Z then Tree_plain.trees_right l a
  else if k = 7Z then Year_plain.label_right l a
  else if k = 8Z then Year_plain.water_images_right l a
  else if k = 9Z then Year_plain.trees_images_right l a
  else Plain.alone a 2Z)} = Rule_plain.right_def l a
END
# The same for the characters: how a line is cut into words, what a word means, and how a value has to be written.
cat > build/image_labels/letters.ml <<'END'
let (at_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
let (line_end_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.line_end b i === (if 0 <= i && i < Iarray.length b && Text_spec.at b i <> 10 then Text_spec.line_end b (i + 1) else i)} = Text_spec.line_end_def b i
let (chars_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_spec.chars b i stop === (if 0 <= i && i < stop then Text_spec.at b i :: Text_spec.chars b (i + 1) stop else [])} = Text_spec.chars_def b i stop
let (lines_from_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Text_spec.lines_from b i === (if 0 <= i && i < Iarray.length b then begin
      let e : int = Text_spec.line_end b i in
      Text_spec.chars b i e :: (if i <= e && e < Iarray.length b then Text_spec.lines_from b (e + 1) else [])
      end else [])} = Text_spec.lines_from_def b i
let (blank_is @ total) (c : int) : {ok : unit | Text_spec.blank c === (c = 32 || c = 9 || c = 13)} = Text_spec.blank_def c
let (cut_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.cut t === (match t with [] -> [ [] ] | c :: later -> (match Text_spec.cut later with [] -> [] | w :: more -> if Text_spec.blank c then [] :: w :: more else (c :: w) :: more))} = Text_spec.cut_def t
let (is_digit_is @ total) (c : int) : {ok : unit | Text_spec.is_digit c === (48 <= c && c <= 57)} = Text_spec.is_digit_def c
let (digit_is @ total) (c : int) : {ok : unit | Text_spec.digit c === (Bigint.of_int (c - 48))} = Text_spec.digit_def c
let (digits_from_is @ total) (v : Bigint.t) (w : Text_spec.text) : {ok : unit | Text_spec.digits_from v w === (match w with [] -> Some v | c :: later -> if Text_spec.is_digit c then Text_spec.digits_from (Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c)) later else None)} = Text_spec.digits_from_def v w
let (number_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.number_in w === (match w with
      | [] -> None
      | c :: later -> if c = 45 then (match later with [] -> None | _ -> (match Text_spec.digits_from 0Z later with Some v -> Some (Bigint.sub 0Z v) | None -> None)) else Text_spec.digits_from 0Z w)} = Text_spec.number_in_def w
let (word_in_is @ total) (w : Text_spec.text) : {ok : unit | Text_spec.word_in w === (match w with [ 77 ] -> Word_spec.Word None | _ -> (match Text_spec.number_in w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd))} = Text_spec.word_in_def w
let (words_of_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.words_of l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_spec.words_of later | _ -> Text_spec.word_in w :: Text_spec.words_of later))} = Text_spec.words_of_def l
let (last_digit_is @ total) (v : Bigint.t) : {ok : unit | Text_spec.last_digit v === (48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0))} = Text_spec.last_digit_def v
let (digits_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.digits v rest === (if Bigint.( < ) v 10Z then Text_spec.last_digit v :: rest else Text_spec.digits (Bigint.div v 10Z) (Text_spec.last_digit v :: rest))} = Text_spec.digits_def v rest
let (written_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {ok : unit | Text_spec.written v rest === (if Bigint.( < ) v 0Z then 45 :: Text_spec.digits (Bigint.neg v) rest else Text_spec.digits v rest)} = Text_spec.written_def v rest
let (value_text_is @ total) (v : Bigint.t option) (rest : Text_spec.text) : {ok : unit | Text_spec.value_text v rest === (match v with None -> 77 :: rest | Some v -> Text_spec.written v rest)} = Text_spec.value_text_def v rest
let (line_text_is @ total) (l : Bigint.t option list) : {ok : unit | Text_spec.line_text l === (match l with [] -> [ 10 ] | v :: later -> (match later with [] -> Text_spec.value_text v [ 10 ] | _ -> Text_spec.value_text v (32 :: Text_spec.line_text later)))} = Text_spec.line_text_def l
let (answer_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_spec.answer_line t === (Text_spec.line_text (Question_spec.reply (Text_spec.words_of (Text_spec.cut t))))} = Text_spec.answer_line_def t
let (answers_is @ total) (l : Text_spec.text list) : {ok : unit | Text_spec.answers l === (match l with [] -> [] | t :: later -> Text_spec.answer_line t :: Text_spec.answers later)} = Text_spec.answers_def l
let (output_is @ total) (b : Text_spec.characters) : {ok : unit | Text_spec.output b === (Text_spec.answers (Text_spec.lines_from b 0))} = Text_spec.output_def b
let (sort_of_is @ total) (c : int) : {ok : unit | Text_laws.sort_of c === (match c with
      | 32 | 9 | 13 -> Text_laws.Between | 10 -> Feed | 45 -> Text_laws.Minus
      | 48 -> Digit 0Z | 49 -> Digit 1Z | 50 -> Digit 2Z | 51 -> Digit 3Z | 52 -> Digit 4Z | 53 -> Digit 5Z | 54 -> Digit 6Z | 55 -> Digit 7Z | 56 -> Digit 8Z | 57 -> Digit 9Z
      | _ -> Text_laws.Other)} = Text_laws.sort_of_def c
let (bytes_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (append_is @ total) (a : Text_spec.text) (b : Text_spec.text) : {ok : unit | Text_laws.append a b === (match a with [] -> b | c :: later -> c :: Text_laws.append later b)} = Text_laws.append_def a b
let (glued_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later -> Text_laws.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (no_feeds_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_is @ total) (b : Text_spec.characters) : {ok : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {ok : unit | Text_laws.cut_into b l === ((Text_laws.no_feeds l && Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b)))} = Text_laws.cut_into_def b l
let (solid_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with Text_laws.Between -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_is @ total) (t : Text_spec.text) (w : Text_spec.text) : {ok : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more -> (match t with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (is_cut_is @ total) (t : Text_spec.text) (l : Text_spec.text list) : {ok : unit | Text_laws.is_cut t l === (match l with
      | [] -> false
      | w :: more ->
      Text_laws.solid w
      && (match Text_laws.after t w with
      | None -> false
      | Some [] -> (match more with [] -> true | _ -> false)
      | Some (c :: later) -> (match Text_laws.sort_of c with Text_laws.Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (places_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places later) 10Z)} = Text_laws.places_def w
let (value_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.value w === (match w with
      | [] -> Some 0Z
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
let (stands_for_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.stands_for w === (match w with
      | [] -> None
      | [ _ ] -> Text_laws.value w
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} = Text_laws.stands_for_def w
let (is_letter_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.is_letter w === (match w with c :: later -> c = 77 && (match later with [] -> true | _ -> false) | [] -> false)} = Text_laws.is_letter_def w
let (meaning_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.meaning w === (if Text_laws.is_letter w then Word_spec.Word None else match Text_laws.stands_for w with Some v -> Word_spec.Word (Some v) | None -> Word_spec.Odd)} = Text_laws.meaning_def w
let (said_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.said l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_laws.said later | _ -> Text_laws.meaning w :: Text_laws.said later))} = Text_laws.said_def l
let (spoken_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.spoken l === (match l with [] -> [] | v :: later -> (match later with [] -> Text_spec.value_text v [] | _ -> Text_spec.value_text v (32 :: Text_laws.spoken later)))} = Text_laws.spoken_def l
let (whole_is @ total) (l : Bigint.t option list) : {ok : unit | Text_laws.whole l === (match l with [] -> [] | v :: later -> Word_spec.Word v :: Text_laws.whole later)} = Text_laws.whole_def l
let (neat_is @ total) (place : int) (t : Text_spec.text) : {ok : unit | Text_laws.neat place t === (match t with
      | [ 10 ] -> 2 <= place
      | 32 :: rest -> 2 <= place && Text_laws.neat 0 rest
      | 45 :: rest -> place = 0 && Text_laws.neat 1 rest
      | 77 :: rest -> place = 0 && Text_laws.neat 4 rest
      | 48 :: rest -> place <> 1 && place <> 3 && place <> 4 && Text_laws.neat (if place = 0 then 3 else 2) rest
      | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && place <> 4 && Text_laws.neat 2 rest
      | _ -> false)} = Text_laws.neat_def place t
let (bare_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c :: Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_is @ total) (t : Text_spec.text) : {ok : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later with [] -> c = 10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
let (is_line_of_is @ total) (l : Bigint.t option list) (out : Text_spec.text) : {ok : unit | Text_laws.is_line_of l out === ((Text_laws.neat 0 out && Text_laws.one_line out && Text_laws.said (Text_spec.cut (Text_laws.bare out)) === Text_laws.whole l))} = Text_laws.is_line_of_def l out
let (kept_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.kept l === (match l with [] -> [] | w :: later -> (match w with Word_spec.Word v -> v :: Whole_laws.kept later | Word_spec.Odd -> Whole_laws.kept later))} = Whole_laws.kept_def l
let (all_there_is @ total) (l : Word_spec.word list) : {ok : unit | Whole_laws.all_there l === (match l with [] -> true | w :: later -> (match w with Word_spec.Word _ -> Whole_laws.all_there later | Word_spec.Odd -> false))} = Whole_laws.all_there_def l
let (line_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) : {ok : unit | Whole_laws.line_right t out === ((
      let l = Text_laws.said (Text_spec.cut t) in let a = Text_laws.said (Text_spec.cut (Text_laws.bare out)) in
      Text_laws.one_line out && Text_laws.neat 0 out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Whole_laws.all_there a && Rule_plain.right l (Whole_laws.kept a)))} = Whole_laws.line_right_def t out
let (all_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_right l out === ((
      match l, out with [], [] -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false))} = Whole_laws.all_right_def l out
let (all_says_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) (out : Text_spec.text list) : {ok : unit | Whole_laws.all_says b l out === ((out === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l out))} = Whole_laws.all_says_def b l out
END
# A law for inputs that do not exist says nothing. Here are inputs of any size for each condition that a law above has.
cat > build/image_labels/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
(* For each input there are lines into which it can be cut, and for each line there are words. *)
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
(* For each list of words there are right values. *)
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
(* A place for each number from 0 to the length of an input, also for an empty one. *)
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
END
cat > build/image_labels/met.ml <<'END'
(* Values of any size for each condition of the laws of laws.ml. *)
open Bigint
(* [n] times one value, for votes, needs, series and centres. *)
let rec (times_figure @ total) (v : t option) (n : {n : t | 0Z <= n}) : t option list = if n <= 0Z then [] else v :: times_figure v (n - 1Z)
[@@decreases n]
let rec (times_ @ total) (v : t) (n : {n : t | 0Z <= n}) : t list = if n <= 0Z then [] else v :: times_ v (n - 1Z)
[@@decreases n]
(* So many yes votes that one of them is enough have the label, with every [gap]. *)
let rec (met_all_yes @ total) (n : {n : t | 1Z <= n}) : {l : t option list | Vote_spec.yes_of l = n && Vote_spec.no_of l = 0Z && Vote_spec.missing_of l = 0Z} =
  let l = if n = 1Z then [ Some 1Z ] else Some 1Z :: met_all_yes (n - 1Z) in ghost_ (Vote_spec.yes_of_def l; Vote_spec.no_of_def l; Vote_spec.missing_of_def l; Vote_spec.yes_of_def []; Vote_spec.no_of_def []; Vote_spec.missing_of_def []); l
[@@decreases n]
let rec (met_needs @ total) (n : {n : t | 1Z <= n}) : {l : t list | Figure_spec.number_in l n = 1Z && Heart_laws.none_below 0Z l && Heart_laws.rises_slowly l && (match l with v :: _ -> v = 1Z | [] -> false)} =
  let l = if n = 1Z then [ 1Z ] else 1Z :: met_needs (n - 1Z) in ghost_ (Figure_spec.number_in_def l n; Heart_laws.none_below_def 0Z l; Heart_laws.none_below_def 0Z []; Heart_laws.rises_slowly_def l); l
[@@decreases n]
let (met_label @ total) (gap : {g : t | 0Z <= g && g <= 3Z}) (n : {n : t | 1Z <= n}) : {u : unit | (Vote_spec.counted gap (met_needs n) (met_all_yes n)).Vote_spec.vote === Some 1Z} =
  let l = met_all_yes n in let needs = met_needs n in Vote_spec.counted_def gap needs l; Vote_spec.decide_def gap needs n 0Z 0Z
let (met_no @ total) () : {u : unit | Heart_laws.vote_at [ Some 1Z; Some 0Z ] 1Z === Some 0Z && (Vote_spec.counted 1Z [ 1Z; 1Z ] [ Some 1Z; Some 0Z ]).Vote_spec.vote === Some 1Z} =
  let l = [ Some 1Z; Some 0Z ] in Heart_laws.vote_at_def l 1Z; Heart_laws.vote_at_def [ Some 0Z ] 0Z; Vote_spec.counted_def 1Z [ 1Z; 1Z ] l; Heart_laws.first_vote (Some 1Z) [ Some 0Z ]; Heart_laws.first_vote (Some 0Z) []; Vote_spec.yes_of_def []; Vote_spec.no_of_def []; Vote_spec.missing_of_def [];
  Vote_spec.yes_of_def [ Some 1Z ]; Vote_spec.no_of_def [ Some 1Z ]; Vote_spec.missing_of_def [ Some 1Z ]; Vote_spec.yes_of_def [ Some 0Z ]; Vote_spec.no_of_def [ Some 0Z ]; Vote_spec.missing_of_def [ Some 0Z ]; Vote_spec.decide_def 1Z [ 1Z; 1Z ] 1Z 1Z 0Z; Figure_spec.number_in_def [ 1Z; 1Z ] 2Z; Figure_spec.number_in_def [ 1Z ] 1Z
(* A series or a centre of [n] dates, with a value or without one. *)
let rec (met_series @ total) (v : {v : t option | match v with Some v -> -1_000_000Z <= v && v <= 1_000_000Z | None -> true}) (n : {n : t | 0Z <= n}) : {l : t option list | Centre_spec.all_near l && Figure_spec.all_of l = n} =
  let l = if n = 0Z then [] else v :: met_series v (n - 1Z) in
  ghost_ (Centre_spec.all_near_def l; Row_spec.all_between_def (-1_000_000Z) 1_000_000Z l; Row_spec.is_between_def (-1_000_000Z) 1_000_000Z v; (match v with Some v -> Window_spec.from_to_def (-1_000_000Z) v 1_000_000Z | None -> ()); Figure_spec.all_of_def l; match l with [] -> () | _ :: r -> Centre_spec.all_near_def r); l
[@@decreases n]
let (met_step @ total) (label : t) (other : {x : t | x <> label}) (figure : t) (test : t) (limit : t) (to_ : t) (drop : bool) : {s : Step_spec.step | not (Class_spec.is_among label s.Step_spec.among)} =
  ghost_ (Class_spec.is_among_def label [ other ]; Class_spec.is_among_def label []); { Step_spec.among = [ other ]; figure; test; limit; to_; drop }
(* Two images of one moment, of which one says water: a tie, in the span of day 0. *)
let[@def] two_images (a : t) (b : t) : Word_spec.word list = [ Word_spec.Word (Some 0Z); Word_spec.Word (Some a); Word_spec.Word (Some 0Z); Word_spec.Word (Some b) ]
let (met_day @ total) () : {u : unit | Class_plain.votes_at { Class_plain.from_ = 0Z; behind_ = 1Z; zone_ = 0Z } 0Z} = Class_plain.votes_at_def { Class_plain.from_ = 0Z; behind_ = 1Z; zone_ = 0Z } 0Z; Common_plain.falls_in_def 0Z 1Z 0Z 0Z; Common_plain.local_day_def 0Z 0Z; Plain.outside_def 0Z 0Z 0Z
let (met_radar_tie @ total) () : {u : unit | let s = { Class_plain.from_ = 0Z; behind_ = 1Z; zone_ = 0Z } in let l = two_images (-16_000_001Z) 0Z in Image_plain.radar_say l s 0Z 2Z (Some 0Z) && Image_plain.waves l s 0Z 2Z = 2Z && Image_plain.low_waves l s 0Z 2Z = 1Z} =
  let s = { Class_plain.from_ = 0Z; behind_ = 1Z; zone_ = 0Z } in let l = two_images (-16_000_001Z) 0Z in two_images_def (-16_000_001Z) 0Z; met_day (); Image_plain.radar_say_def l s 0Z 2Z (Some 0Z);
  let at (i : {i : t | 0Z <= i && i <= 3Z}) : {u : unit | Plain.is_number l i && Plain.number_at l i = (if i = 1Z then -16_000_001Z else 0Z)} =
    Plain.is_number_def l i; Plain.number_at_def l i; Plain.word_at_def l i; Plain.word_at_def [ Word_spec.Word (Some (-16_000_001Z)); Word_spec.Word (Some 0Z); Word_spec.Word (Some 0Z) ] (i - 1Z); Plain.word_at_def [ Word_spec.Word (Some 0Z); Word_spec.Word (Some 0Z) ] (i - 2Z); Plain.word_at_def [ Word_spec.Word (Some 0Z) ] (i - 3Z) in
  at 0Z; at 1Z; at 2Z; at 3Z; Plain.flag_def true; Plain.flag_def false; Image_plain.waves_def l s 0Z 2Z; Image_plain.waves_def l s 2Z 1Z; Image_plain.waves_def l s 4Z 0Z; Image_plain.low_waves_def l s 0Z 2Z; Image_plain.low_waves_def l s 2Z 1Z; Image_plain.low_waves_def l s 4Z 0Z
let (met_world_tie @ total) (c : {c : t | c <> 0Z}) :
    {u : unit | let s = { Class_plain.from_ = 0Z; behind_ = 1Z; zone_ = 0Z } in let w = two_images 0Z c in Image_plain.wet_say s w (Some 1Z) && Class_plain.support s 0Z w = Class_plain.most s w w && Class_plain.voters s w = 2Z && Window_plain.number_in_window 0Z 1Z 0Z w = 2Z && Class_plain.support s c w = 1Z} =
  let s = { Class_plain.from_ = 0Z; behind_ = 1Z; zone_ = 0Z } in let w = two_images 0Z c in two_images_def 0Z c; met_day (); Class_plain.votes_at_def s 0Z; let r = [ Word_spec.Word (Some 0Z); Word_spec.Word (Some c) ] in Plain.flag_def true; Plain.flag_def false;
  Class_plain.support_def s 0Z w; Class_plain.support_def s 0Z r; Class_plain.support_def s 0Z []; Class_plain.support_def s c w; Class_plain.support_def s c r; Class_plain.support_def s c []; Class_plain.voters_def s w; Class_plain.voters_def s r; Class_plain.voters_def s [];
  Class_plain.most_def s w w; Class_plain.most_def s w r; Class_plain.most_def s w []; Window_plain.number_in_window_def 0Z 1Z 0Z w; Window_plain.number_in_window_def 0Z 1Z 0Z r; Window_plain.number_in_window_def 0Z 1Z 0Z []; Image_plain.wet_say_def s w (Some 1Z); Row_plain.is_value_def (Some 1Z) 1Z
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat image_labels/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/* | images/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp image_labels/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp image_labels/run.ml $out/; cd $out; written="contract.ml laws.ml words.ml letters.ml premises.ml met.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Question_spec.reply is the one name of the definition that they use without one: [right_values] and [no_other_values] hold it.
"$python" -I -B $native/image_labels/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml *_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml -- Question_spec.reply
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only what stands in front of text_laws in order.txt is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o image_labels
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/image_labels/$t.py $out/image_labels; done
if [ -e $native/image_labels/against_reference.py ] && [ -d $native/../reference/image_labels ]; then "$python" -I -B -X pycache_prefix=$out/none $native/image_labels/against_reference.py 4 50
else echo "no program of another author was compared"; fi
finish
