#!/bin/bash -p
# Checks everything, links the runner to native/build/image_values/image_values, and tests it. order.txt has the files in their order: vox/ is
# the array library of Vox, zones/ is native/zones, watershed_texts/ is native/watershed_texts, images/ is
# native/images, and the others are in this folder. The theorems on the hyperbolic tangent are checked by lean/check.py, a step of its own.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/image_values; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec images/window_spec images/figure_spec images/value_spec tanh_spec root_plain asked_spec pixel_spec question_spec index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/plain watershed_texts/place_laws images/common_plain images/window_plain images/value_plain images/common_laws images/window_laws images/value_laws plain_values rule_plain bit_laws reading_laws band_laws answer_laws rule_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws heart_laws"
[ "$(tr '\n' ' ' < image_values/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py, said.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run here,
# and is held in the same way.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
63381d2231e9ce164bbe4b1d5253c366e2fecd8f6e60c018905ccdbced79a369 said.py
aa787b94cafbe51f2433588294026cf9e42514c90c8e08746a6a4b11be4fbd5f image_values/marks.py
5186b1aaf190a1263e9f9040fb53253b61389f5a19e2f9b95f7c09557c3bc4b9 image_values/model.py
74a7917953c9e8307bdde37ac1fcf7a2d7d838d8e95390739bae77c6382bddc1 image_values/examples.py
24392a6789737a41fd25bc828f8185943ed0daf62412177ad43ffb4ab3148087 image_values/effects.py
6ee923b1012ac1e5e5972927a9f0b544b9636a1edb20982854f8c93fc3b9b94d image_values/runner_test.py
fbcee6504be4cf71ff90f0737112f042520efcdba12d911f8d4554618c1c1412 image_values/against_reference.py
32b22ea37f92b5376e9e177b8a46bc0290720c7f5953c884500f9174cc1c1503 image_values/breaks.py
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/image_values/'; grep -E '^(zones|watershed_texts|images)/' image_values/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / image_values/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo said.txt; echo README.md; echo lean; echo __pycache__)
strange=$(ls -A image_values | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
strange=$(ls -A image_values/lean | grep -v -x -F -e Asked.lean -e Tanh.lean -e Results.lean -e Said.txt -e translate.py -e check.py -e __pycache__ || true); [ -z "$strange" ] || { echo "a file in lean that build.sh does not know: $strange"; exit 1; }
for f in image_values image_values/lean images watershed_texts zones areas trusted.py said.py $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#image_values/#' image_values/order.txt) image_values/run.ml image_values/said.txt image_values/{marks,model,examples,effects,runner_test,against_reference,breaks}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden, and for
# classes of OCaml, whose word stands in many comments here.
twice=$(sed 's#.*/##' image_values/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat image_values/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / image_values/order.txt) run; do f=image_values/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' image_values/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 image_values/run.ml)
[ "${run_sum%% *}" = 944bb5333d3f7e9c6b7e993bfc0646e85e1e49f17dabe4cb350c89cab2c80164 ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# The files that come from native/watershed_texts and native/images are used as they are there, and lean/check.py uses the two of native/lean: these are the texts
# that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of another folder has changed: $file $sum"; exit 1; }; done <<END
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
f476100bd23818af1f997dbdc71b82d8f32e9d4999cb4b2f15b0974006ec07bc images/window_spec.ml
a6434e92c9a82651651dc2c3c59665fc9c7e13fedfa01a868ebcc198df2c3457 images/figure_spec.ml
6d759319c9a042fb0f1f6983e35e83ae7d277824836404c4ca61372674b338b5 images/value_spec.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
862d9b8dc7af800484441f0337f4e042ca999c701ea348c11d0b411b6dc87f31 images/common_plain.ml
2096b581f55cde31cbc61440ff355deb86d7aa7f62abad3da17ed5546a02e1e0 images/window_plain.ml
f8c7cb9b65e20902b032ff448badf8fff4e3f708d4884bb472f5f8d716313651 images/value_plain.ml
94ea5018aad26b8cf58bc1a610eb3ee8daa4163f5f14872a81828cb7047a9f06 images/common_laws.ml
e5ad7418e0f2392504dc771d8a9245236f55c5d7b98418d574ff2664a080cc51 images/window_laws.ml
0807e4dfe647076f1a51cc240aa5674fc94f3d63a1cededd33a0ad6448ae88ca images/value_laws.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
be57340803a9638287572715381f6d4398b5c4096b4080c5a859390083b57411 lean/look.py
a4f1fd9a12ea1cb9c8664832158c128e326da6613407a404b391c5b953c877fc lean/Look.lean
END
# What Lean proves speaks of the text of these two files: lean/check.py translates them. It needs Mathlib and is a step of its own, so here stand the
# checksums of the texts for which it ended without an error: the two files, the statements and proofs, and the translation.
while read -r known file; do sum=$(shasum -a 256 "image_values/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is not the text that Lean checked: $sum"; exit 1; }; done <<END
475f941c7e1426e607c559a1545e623a6a1c830df6cc563f47f19728184e1177 tanh_spec.ml
5eba49e03468c8f0f4327a4494f50e8e79d5ae3cdab6f864ff7eef0f04fb1c68 root_plain.ml
603138f56654da1e9cca99de0e4ad2f4a7a99df48ea8b38c6153562c760e430e lean/Asked.lean
2b192d830c33f8f373f95501de0a0f5bc07bab8c5cdbd95d285b7ad5e7788c56 lean/Tanh.lean
0a50e1e445509a4b1af8ea4eaf1f564329a4dde2e1e4c2cc57cdf3033a452669 lean/Results.lean
d066df6f36cd7b237cae594769193ef97f9b1ba960e4a8a4fb9c32cb360c3907 lean/Said.txt
5b6394cf0f5032b1ae2cbe3e267f41e53145154f0127831f925858cc60e5093e lean/translate.py
9eebcd462977f0855c4c30174d88cfa2974782939dda7182613e4c3250d24b93 lean/check.py
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' image_values/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws that a reader of the
# figures expects. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/image_values/contract.ml <<'END'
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

(* The types of the laws below. Each can be made of any parts. *)
let (test_of @ total) (quality : Bigint.t option) (mask : Bigint.t) (allowed : Bigint.t list) : Asked_spec.test = { Asked_spec.quality; mask; allowed }
let (line_of @ total) (back : bool) (m : Bigint.t) (c : Bigint.t) (d : Bigint.t) : Asked_spec.line = { Asked_spec.back; m; c; d }
let (limits_of @ total) (lo : Bigint.t) (hi : Bigint.t) (below_by : Bigint.t) : Asked_spec.limits = { Asked_spec.lo; hi; below_by }
let (band_of @ total) (x : Bigint.t option) (lines : Asked_spec.line list) (limits : Asked_spec.limits option) : Asked_spec.band = { Asked_spec.x; lines; limits }
let (weighted_of @ total) (w : Bigint.t) (of_band : Asked_spec.band) : Asked_spec.weighted = { Asked_spec.w; of_band }
let (scale_of @ total) (a : Bigint.t) (b : Bigint.t) : Asked_spec.scale = { Asked_spec.a; b }
let (kind_of @ total) (k : Asked_spec.kind) : bool = match k with Asked_spec.Difference | Asked_spec.Soil | Asked_spec.Modified | Asked_spec.Kernel -> true
let (index_of @ total) (kind : Asked_spec.kind) (strict : bool) (zeroed : bool) (index_scale : Asked_spec.scale) (index_tests : Asked_spec.test list) (p : Asked_spec.band) (q : Asked_spec.band) : Asked_spec.index =
  { Asked_spec.kind; strict; zeroed; index_scale; index_tests; p; q }
let (sum_of @ total) (sum_strict : bool) (sum_scale : Asked_spec.scale) (plus : Bigint.t) (over_all : Bigint.t) (sum_tests : Asked_spec.test list) (bands : Asked_spec.weighted list) : Asked_spec.sum =
  { Asked_spec.sum_strict; sum_scale; plus; over_all; sum_tests; bands }
let (question_of @ total) (n : Asked_spec.question) : bool = match n with Asked_spec.Clear _ | Asked_spec.Value (_, _) | Asked_spec.Pair _ | Asked_spec.Sum _ -> true

(* The format: a line that is written for a question is read as this one, and a line in which a question is read is written for it. So each line has one
   question at most, and one that is written for none has none. *)
let (written_is_read @ total) (n : Asked_spec.question) : {u : unit | Asked_spec.reading (Asked_spec.written n) === Some n} = Reading_laws.written_is_read n
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Asked_spec.reading l with Some n -> l === Asked_spec.written n | None -> true} = Reading_laws.read_is_written l
(* What is given for the words of a question is right for it, and nothing else is. *)
let (right_for_it @ total) (n : Asked_spec.question) : {u : unit | Heart_laws.reply_to n === Question_spec.reply (Asked_spec.written n) && Plain_values.right_for n (Heart_laws.reply_to n)} =
  Heart_laws.reply_to_def n; Heart_laws.replied n; Answer_laws.answer_right n
let (no_other_for_it @ total) (n : Asked_spec.question) (a : {a : Bigint.t option list | Plain_values.right_for n a}) : {u : unit | a === Heart_laws.reply_to n} = Heart_laws.replied n; Answer_laws.answer_right n; Answer_laws.answer_one n a (Heart_laws.reply_to n)

(* A pixel that is not clear has no index and no sum. The reason is that of its tests, 1 or 2. *)
let (not_clear_no_index @ total) (i : {i : Asked_spec.index | Heart_laws.is_asked (Asked_spec.Pair i) && not (Plain_values.state i.Asked_spec.index_tests === 0Z)}) :
    {u : unit | let a = Heart_laws.reply_to (Asked_spec.Pair i) in Heart_laws.value_in a === None && Heart_laws.reason_in a === Plain_values.state i.Asked_spec.index_tests} = Heart_laws.replied (Asked_spec.Pair i); Heart_laws.cloudy_index i
let (not_clear_no_sum @ total) (s : {s : Asked_spec.sum | Heart_laws.is_asked (Asked_spec.Sum s) && not (Plain_values.state s.Asked_spec.sum_tests === 0Z)}) :
    {u : unit | let a = Heart_laws.reply_to (Asked_spec.Sum s) in Heart_laws.value_in a === None && Heart_laws.reason_in a === Plain_values.state s.Asked_spec.sum_tests} = Heart_laws.replied (Asked_spec.Sum s); Heart_laws.cloudy_sum s
(* With a missing band there is no number, whatever the other bands, the weights and the arguments are. The reason is 3 when the pixel is clear. *)
let (missing_no_index @ total) (i : {i : Asked_spec.index | Heart_laws.is_asked (Asked_spec.Pair i) && (i.Asked_spec.p.Asked_spec.x === None || i.Asked_spec.q.Asked_spec.x === None)}) :
    {u : unit | let a = Heart_laws.reply_to (Asked_spec.Pair i) in let c = Plain_values.state i.Asked_spec.index_tests in Heart_laws.value_in a === None && Heart_laws.reason_in a === (if c === 0Z then 3Z else c)} = Heart_laws.replied (Asked_spec.Pair i); Heart_laws.missing_index i
let (missing_no_sum @ total) (s : {s : Asked_spec.sum | Heart_laws.is_asked (Asked_spec.Sum s) && Heart_laws.one_missing s.Asked_spec.bands}) :
    {u : unit | let a = Heart_laws.reply_to (Asked_spec.Sum s) in let c = Plain_values.state s.Asked_spec.sum_tests in Heart_laws.value_in a === None && Heart_laws.reason_in a === (if c === 0Z then 3Z else c)} = Heart_laws.replied (Asked_spec.Sum s); Heart_laws.missing_sum s
let (missing_no_value @ total) (s : Asked_spec.scale) (v : {v : Asked_spec.band | Heart_laws.is_asked (Asked_spec.Value (s, v)) && v.Asked_spec.x === None}) :
    {u : unit | let a = Heart_laws.reply_to (Asked_spec.Value (s, v)) in Heart_laws.value_in a === None && Heart_laws.reason_in a === 3Z} = Heart_laws.replied (Asked_spec.Value (s, v)); Heart_laws.missing_value s v
(* Tests [m] with more bits in their masks than [l], all with 0 alone as allowed: a pixel that is not clear by [l] is not clear by [m]. *)
let (more_bits_not_clearer @ total) (l : Asked_spec.test list) (m : {m : Asked_spec.test list | Heart_laws.wider l m && not (Plain_values.state l === 0Z)}) : {u : unit | not (Plain_values.state m === 0Z)} = Heart_laws.wider_not_clearer l m
(* A normalized difference with [below] = none is from -a/b to a/b, both rounded. *)
let (index_within @ total) (i : {i : Asked_spec.index | Heart_laws.is_asked (Asked_spec.Pair i) && i.Asked_spec.kind === Asked_spec.Difference && i.Asked_spec.strict && Heart_laws.reason_in (Heart_laws.reply_to (Asked_spec.Pair i)) === 0Z})
    (low : {r : Bigint.t | Plain.is_nearest (Bigint.( - ) 0Z i.Asked_spec.index_scale.Asked_spec.a) i.Asked_spec.index_scale.Asked_spec.b r}) (high : {r : Bigint.t | Plain.is_nearest i.Asked_spec.index_scale.Asked_spec.a i.Asked_spec.index_scale.Asked_spec.b r}) :
    {u : unit | match Heart_laws.value_in (Heart_laws.reply_to (Asked_spec.Pair i)) with Some v -> Bigint.( <= ) low v && Bigint.( <= ) v high | None -> false} =
  ghost_ (Heart_laws.replied (Asked_spec.Pair i); Heart_laws.difference_within i; Heart_laws.bounds_are i low high)
(* A line and the same line back, or back and then forth, among the lines of a band: the value is the same fraction before it is rounded, and the same number after. *)
let (forth_and_back @ total) (s : Asked_spec.scale) (x : Bigint.t option) (n : Asked_spec.limits option) (first_ : Asked_spec.line list) (k : Asked_spec.line)
    (rest : {r : Asked_spec.line list | Heart_laws.is_asked (Asked_spec.Value (s, { Asked_spec.x; lines = Heart_laws.with_both first_ k r; limits = n })) && Heart_laws.is_asked (Asked_spec.Value (s, { Asked_spec.x; lines = Heart_laws.without first_ r; limits = n }))}) :
    {u : unit | let v = { Asked_spec.x; lines = Heart_laws.with_both first_ k rest; limits = n } in let w = { Asked_spec.x; lines = Heart_laws.without first_ rest; limits = n } in
      Heart_laws.reply_to (Asked_spec.Value (s, v)) === Heart_laws.reply_to (Asked_spec.Value (s, w)) && Bigint.( * ) (Plain_values.above v) (Plain_values.under w) === Bigint.( * ) (Plain_values.above w) (Plain_values.under v)} =
  Heart_laws.undone_answer s x n first_ k rest; Heart_laws.replied (Asked_spec.Value (s, { Asked_spec.x; lines = Heart_laws.with_both first_ k rest; limits = n })); Heart_laws.replied (Asked_spec.Value (s, { Asked_spec.x; lines = Heart_laws.without first_ rest; limits = n }))
(* The root that the program works with. *)
let (root_is @ total) (s : {s : Bigint.t | Bigint.( <= ) 0Z s}) : {u : unit | let r = Pixel_spec.root s in Bigint.( <= ) 0Z r && Bigint.( <= ) s (Bigint.( * ) r r) && (r === 0Z || Bigint.( < ) (Bigint.( * ) (Bigint.( - ) r 1Z) (Bigint.( - ) r 1Z)) s)} = Heart_laws.root_between_squares s
(* What the program gives for [kernel] and [modified] meets the premises of the theorems in lean/Asked.lean, with n / m = (p - q) / (p + q) for the first. *)
let (for_lean @ total) (i : {i : Asked_spec.index | Heart_laws.is_asked (Asked_spec.Pair i)}) :
    {u : unit | let a = Heart_laws.reply_to (Asked_spec.Pair i) in match i.Asked_spec.kind, Heart_laws.value_in a with
      | Asked_spec.Kernel, Some k -> Heart_laws.reason_in a === 6Z || Heart_laws.is_kernel i k
      | Asked_spec.Kernel, None -> not (Heart_laws.reason_in a === 8Z) || Heart_laws.is_undecided i
      | Asked_spec.Modified, Some k -> Heart_laws.is_rooted i k
      | _ -> true} = ghost_ (Heart_laws.replied (Asked_spec.Pair i); Heart_laws.for_lean i)
(* The words [less], [plus_], [wide], [both_low] and [square] are those of root_plain.ml, for the values p / s and q / r with s and r above 0. The theorem
   bands_right of lean/Asked.lean says which fractions they are: (p - q) / (p + q), 2 p + 1 and S of the rule. *)
let (of_two_bands @ total) (i : {i : Asked_spec.index | Heart_laws.is_asked (Asked_spec.Pair i)}) :
    {u : unit | let v = i.Asked_spec.p in let w = i.Asked_spec.q in let p = Plain_values.above v in let s = Plain_values.under v in let q = Plain_values.above w in let r = Plain_values.under w in
      Bigint.( < ) 0Z s && Bigint.( < ) 0Z r && Plain_values.less v w === Root_plain.top_less p s q r && Plain_values.plus_ v w === Root_plain.top_plus p s q r && Plain_values.wide v w === Root_plain.top_wide p s r
      && Plain_values.both_low v w === Root_plain.low_both s r && Plain_values.square v w === Root_plain.top_square p s q r} = Heart_laws.of_two_bands i
(* NDVI and the others of entry 80 from whole numbers in one unit: the value that native/images proves for its question 6. *)
let (as_in_images @ total) (zeroed : bool) (x : Bigint.t option) (y : {y : Bigint.t option | Heart_laws.is_asked (Heart_laws.stored Asked_spec.Difference zeroed x y)}) :
    {u : unit | Heart_laws.value_in (Heart_laws.reply_to (Heart_laws.stored Asked_spec.Difference zeroed x y)) === Value_spec.difference (if zeroed then 1Z else 0Z) x y} =
  Heart_laws.replied (Heart_laws.stored Asked_spec.Difference zeroed x y); Heart_laws.as_in_images zeroed x y
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the places of the numbers and the order of the refusals are
# here. So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. tanh_spec.ml
# and root_plain.ml are what Lean speaks of. Only Bigint is opened, for the signs of arithmetic, and no file of the proof gives another thing one of its names.
cat > build/image_values/words.ml <<'END'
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
let (unit60_is @ total) (u : unit) : {ok : unit | Tanh_spec.unit60 () === (1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Tanh_spec.unit60_def ()
let (low_sum_is @ total) (u : t) (j : t) (n : t) : {ok : unit | Tanh_spec.low_sum u j n === (if n <= 0Z then Tanh_spec.unit60 () else Tanh_spec.unit60 () + u * Tanh_spec.low_sum u (j + 1Z) (n - 1Z) / (j * Tanh_spec.unit60 ()))} = Tanh_spec.low_sum_def u j n
let (high_sum_is @ total) (u : t) (j : t) (n : t) : {ok : unit | Tanh_spec.high_sum u j n === (if n <= 0Z then 2Z * Tanh_spec.unit60 () else Tanh_spec.unit60 () + u * Tanh_spec.high_sum u (j + 1Z) (n - 1Z) / (j * Tanh_spec.unit60 ()) + 1Z)} = Tanh_spec.high_sum_def u j n
let (low_power_is @ total) (h : t) (n : t) : {ok : unit | Tanh_spec.low_power h n === (if n <= 0Z then h else Tanh_spec.low_power (h * h / Tanh_spec.unit60 ()) (n - 1Z))} = Tanh_spec.low_power_def h n
let (high_power_is @ total) (h : t) (n : t) : {ok : unit | Tanh_spec.high_power h n === (if n <= 0Z then h else Tanh_spec.high_power (h * h / Tanh_spec.unit60 () + 1Z) (n - 1Z))} = Tanh_spec.high_power_def h n
let (part_is @ total) (n : t) (m : t) : {ok : unit | Tanh_spec.part n m === (n * n * Tanh_spec.unit60 () / (16Z * (m * m)))} = Tanh_spec.part_def n m
let (low_exp_is @ total) (n : t) (m : t) : {ok : unit | Tanh_spec.low_exp n m === (Tanh_spec.low_power (Tanh_spec.low_sum (Tanh_spec.part n m) 1Z 60Z) 5Z)} = Tanh_spec.low_exp_def n m
let (high_exp_is @ total) (n : t) (m : t) : {ok : unit | Tanh_spec.high_exp n m === (Tanh_spec.high_power (Tanh_spec.high_sum (Tanh_spec.part n m + 1Z) 1Z 60Z) 5Z)} = Tanh_spec.high_exp_def n m
let (figure_from_is @ total) (h : t) (a : t) (b : t) : {ok : unit | Tanh_spec.figure_from h a b === ((2Z * (a * (h - Tanh_spec.unit60 ())) + b * (h + Tanh_spec.unit60 ())) / (2Z * (b * (h + Tanh_spec.unit60 ()))))} = Tanh_spec.figure_from_def h a b
let (far_is @ total) (n : t) (m : t) : {ok : unit | Tanh_spec.far n m === (16Z * (m * m) <= n * n)} = Tanh_spec.far_def n m
let (far_figure_is @ total) (a : t) (b : t) : {ok : unit | Tanh_spec.far_figure a b === ((2Z * a + b - 1Z) / (2Z * b))} = Tanh_spec.far_figure_def a b
let (low_figure_is @ total) (n : t) (m : t) (a : t) (b : t) : {ok : unit | Tanh_spec.low_figure n m a b === (if Tanh_spec.far n m then Tanh_spec.far_figure a b else Tanh_spec.figure_from (Tanh_spec.low_exp n m) a b)} = Tanh_spec.low_figure_def n m a b
let (high_figure_is @ total) (n : t) (m : t) (a : t) (b : t) : {ok : unit | Tanh_spec.high_figure n m a b === (if Tanh_spec.far n m then Tanh_spec.far_figure a b else Tanh_spec.figure_from (Tanh_spec.high_exp n m) a b)} = Tanh_spec.high_figure_def n m a b
let (turn_is @ total) (a : t) (b : t) (d : t) (g : t) (k : t) : {ok : unit | Root_plain.turn a b d g k === (a * d - (2Z * k - 1Z) * (b * g))} = Root_plain.turn_def a b d g k
let (up_to_is @ total) (a : t) (b : t) (d : t) (g : t) (u : t) (k : t) : {ok : unit | Root_plain.up_to a b d g u k === (0Z <= Root_plain.turn a b d g k && a * a * u <= Root_plain.turn a b d g k * Root_plain.turn a b d g k)} = Root_plain.up_to_def a b d g u k
let (is_largest_is @ total) (a : t) (b : t) (d : t) (g : t) (u : t) (k : t) : {ok : unit | Root_plain.is_largest a b d g u k === (Root_plain.up_to a b d g u k && not (Root_plain.up_to a b d g u (k + 1Z)))} = Root_plain.is_largest_def a b d g u k
let (top_less_is @ total) (p : t) (s : t) (q : t) (r : t) : {ok : unit | Root_plain.top_less p s q r === (p * r - q * s)} = Root_plain.top_less_def p s q r
let (top_plus_is @ total) (p : t) (s : t) (q : t) (r : t) : {ok : unit | Root_plain.top_plus p s q r === (p * r + q * s)} = Root_plain.top_plus_def p s q r
let (top_wide_is @ total) (p : t) (s : t) (r : t) : {ok : unit | Root_plain.top_wide p s r === ((2Z * p + s) * r)} = Root_plain.top_wide_def p s r
let (low_both_is @ total) (s : t) (r : t) : {ok : unit | Root_plain.low_both s r === (s * r)} = Root_plain.low_both_def s r
let (top_square_is @ total) (p : t) (s : t) (q : t) (r : t) : {ok : unit | Root_plain.top_square p s q r === (Root_plain.top_wide p s r * Root_plain.top_wide p s r - 8Z * (Root_plain.top_less p s q r * Root_plain.low_both s r))} = Root_plain.top_square_def p s q r
let (flag_word_is @ total) (b : bool) : {ok : unit | Asked_spec.flag_word b === (Word_spec.Word (Some (if b then 1Z else 0Z)))} = Asked_spec.flag_word_def b
let (kind_word_is @ total) (k : Asked_spec.kind) : {ok : unit | Asked_spec.kind_word k === (Word_spec.Word (Some (match k with Asked_spec.Difference -> 1Z | Asked_spec.Soil -> 2Z | Asked_spec.Modified -> 3Z | Asked_spec.Kernel -> 4Z)))} = Asked_spec.kind_word_def k
let (many_numbers_is @ total) (l : t list) : {ok : unit | Asked_spec.many_numbers l === (match l with [] -> 0Z | _ :: r -> 1Z + Asked_spec.many_numbers r)} = Asked_spec.many_numbers_def l
let (many_tests_is @ total) (l : Asked_spec.test list) : {ok : unit | Asked_spec.many_tests l === (match l with [] -> 0Z | _ :: r -> 1Z + Asked_spec.many_tests r)} = Asked_spec.many_tests_def l
let (many_lines_is @ total) (l : Asked_spec.line list) : {ok : unit | Asked_spec.many_lines l === (match l with [] -> 0Z | _ :: r -> 1Z + Asked_spec.many_lines r)} = Asked_spec.many_lines_def l
let (many_bands_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Asked_spec.many_bands l === (match l with [] -> 0Z | _ :: r -> 1Z + Asked_spec.many_bands r)} = Asked_spec.many_bands_def l
let (put_numbers_is @ total) (n : t list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_numbers n l === (match n with [] -> l | v :: r -> Word_spec.Word (Some v) :: Asked_spec.put_numbers r l)} = Asked_spec.put_numbers_def n l
let (put_tests_is @ total) (n : Asked_spec.test list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_tests n l === (match n with [] -> l | t :: r -> Word_spec.Word t.Asked_spec.quality :: Word_spec.Word (Some t.Asked_spec.mask) :: Word_spec.Word (Some (Asked_spec.many_numbers t.Asked_spec.allowed)) :: Asked_spec.put_numbers t.Asked_spec.allowed (Asked_spec.put_tests r l))} = Asked_spec.put_tests_def n l
let (put_lines_is @ total) (n : Asked_spec.line list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_lines n l === (match n with [] -> l | t :: r -> Asked_spec.flag_word t.Asked_spec.back :: Word_spec.Word (Some t.Asked_spec.m) :: Word_spec.Word (Some t.Asked_spec.c) :: Word_spec.Word (Some t.Asked_spec.d) :: Asked_spec.put_lines r l)} = Asked_spec.put_lines_def n l
let (put_limits_is @ total) (n : Asked_spec.limits option) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_limits n l === (match n with None -> Word_spec.Word (Some 0Z) :: l | Some t -> Word_spec.Word (Some 1Z) :: Word_spec.Word (Some t.Asked_spec.lo) :: Word_spec.Word (Some t.Asked_spec.hi) :: Word_spec.Word (Some t.Asked_spec.below_by) :: l)} = Asked_spec.put_limits_def n l
let (put_band_is @ total) (n : Asked_spec.band) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_band n l === (Word_spec.Word n.Asked_spec.x :: Word_spec.Word (Some (Asked_spec.many_lines n.Asked_spec.lines)) :: Asked_spec.put_lines n.Asked_spec.lines (Asked_spec.put_limits n.Asked_spec.limits l))} = Asked_spec.put_band_def n l
let (put_bands_is @ total) (n : Asked_spec.weighted list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_bands n l === (match n with [] -> l | t :: r -> Word_spec.Word (Some t.Asked_spec.w) :: Asked_spec.put_band t.Asked_spec.of_band (Asked_spec.put_bands r l))} = Asked_spec.put_bands_def n l
let (put_scale_is @ total) (n : Asked_spec.scale) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_scale n l === (Word_spec.Word (Some n.Asked_spec.a) :: Word_spec.Word (Some n.Asked_spec.b) :: l)} = Asked_spec.put_scale_def n l
let (put_all_tests_is @ total) (n : Asked_spec.test list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_all_tests n l === (Word_spec.Word (Some (Asked_spec.many_tests n)) :: Asked_spec.put_tests n l)} = Asked_spec.put_all_tests_def n l
let (written_is @ total) (n : Asked_spec.question) : {ok : unit | Asked_spec.written n === (match n with
  | Asked_spec.Clear t -> Word_spec.Word (Some 1Z) :: Asked_spec.put_all_tests t []
  | Asked_spec.Value (s, v) -> Word_spec.Word (Some 2Z) :: Asked_spec.put_scale s (Asked_spec.put_band v [])
  | Asked_spec.Pair i -> Word_spec.Word (Some 3Z) :: Asked_spec.kind_word i.Asked_spec.kind :: Asked_spec.flag_word (not i.Asked_spec.strict) :: Asked_spec.flag_word i.Asked_spec.zeroed :: Asked_spec.put_scale i.Asked_spec.index_scale (Asked_spec.put_all_tests i.Asked_spec.index_tests (Asked_spec.put_band i.Asked_spec.p (Asked_spec.put_band i.Asked_spec.q [])))
  | Asked_spec.Sum s -> Word_spec.Word (Some 4Z) :: Asked_spec.flag_word (not s.Asked_spec.sum_strict) :: Asked_spec.put_scale s.Asked_spec.sum_scale (Word_spec.Word (Some s.Asked_spec.plus) :: Word_spec.Word (Some s.Asked_spec.over_all) :: Asked_spec.put_all_tests s.Asked_spec.sum_tests (Word_spec.Word (Some (Asked_spec.many_bands s.Asked_spec.bands)) :: Asked_spec.put_bands s.Asked_spec.bands [])))} = Asked_spec.written_def n
let (flag_in_is @ total) (w : Word_spec.word) : {ok : unit | Asked_spec.flag_in w === (match w with Word_spec.Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None)} = Asked_spec.flag_in_def w
let (kind_in_is @ total) (w : Word_spec.word) : {ok : unit | Asked_spec.kind_in w === (match w with Word_spec.Word (Some v) -> if v = 1Z then Some Asked_spec.Difference else if v = 2Z then Some Asked_spec.Soil else if v = 3Z then Some Asked_spec.Modified else if v = 4Z then Some Asked_spec.Kernel else None | _ -> None)} = Asked_spec.kind_in_def w
let (take_numbers_is @ total) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_numbers n l === (if n = 0Z then Some { Asked_spec.numbers_ = []; Asked_spec.behind_numbers = l }
  else match l with
    | Word_spec.Word (Some v) :: r -> (match Asked_spec.take_numbers (n - 1Z) r with Some g -> Some { Asked_spec.numbers_ = v :: g.Asked_spec.numbers_; Asked_spec.behind_numbers = g.Asked_spec.behind_numbers } | None -> None)
    | _ -> None)} = Asked_spec.take_numbers_def n l
let (take_tests_is @ total) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_tests n l === (if n <= 0Z then (if n = 0Z then Some { Asked_spec.tests_ = []; Asked_spec.behind_tests = l } else None)
  else match l with
    | Word_spec.Word quality :: Word_spec.Word (Some mask) :: Word_spec.Word (Some k) :: r ->
      (match Asked_spec.take_numbers k r with
        | Some g -> (match Asked_spec.take_tests (n - 1Z) g.Asked_spec.behind_numbers with Some h -> Some { Asked_spec.tests_ = { Asked_spec.quality; Asked_spec.mask; Asked_spec.allowed = g.Asked_spec.numbers_ } :: h.Asked_spec.tests_; Asked_spec.behind_tests = h.Asked_spec.behind_tests } | None -> None)
        | None -> None)
    | _ -> None)} = Asked_spec.take_tests_def n l
let (take_lines_is @ total) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_lines n l === (if n = 0Z then Some { Asked_spec.lines_ = []; Asked_spec.behind_lines = l }
  else match l with
    | f :: Word_spec.Word (Some m) :: Word_spec.Word (Some c) :: Word_spec.Word (Some d) :: r ->
      (match Asked_spec.flag_in f, Asked_spec.take_lines (n - 1Z) r with Some back, Some g -> Some { Asked_spec.lines_ = { Asked_spec.back; Asked_spec.m; Asked_spec.c; Asked_spec.d } :: g.Asked_spec.lines_; Asked_spec.behind_lines = g.Asked_spec.behind_lines } | _ -> None)
    | _ -> None)} = Asked_spec.take_lines_def n l
let (take_limits_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_limits l === (match l with
  | f :: r ->
    (match Asked_spec.flag_in f with
      | Some false -> Some { Asked_spec.limits_ = None; Asked_spec.behind_limits = r }
      | Some true -> (match r with Word_spec.Word (Some lo) :: Word_spec.Word (Some hi) :: Word_spec.Word (Some below_by) :: r -> Some { Asked_spec.limits_ = Some { Asked_spec.lo; Asked_spec.hi; Asked_spec.below_by }; Asked_spec.behind_limits = r } | _ -> None)
      | None -> None)
  | [] -> None)} = Asked_spec.take_limits_def l
let (take_band_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_band l === (match l with
  | Word_spec.Word x :: Word_spec.Word (Some n) :: r ->
    (match Asked_spec.take_lines n r with
      | Some g -> (match Asked_spec.take_limits g.Asked_spec.behind_lines with Some h -> Some { Asked_spec.band_ = { Asked_spec.x; Asked_spec.lines = g.Asked_spec.lines_; Asked_spec.limits = h.Asked_spec.limits_ }; Asked_spec.behind_band = h.Asked_spec.behind_limits } | None -> None)
      | None -> None)
  | _ -> None)} = Asked_spec.take_band_def l
let (take_bands_is @ total) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_bands n l === (if n <= 0Z then (if n = 0Z then Some { Asked_spec.bands_ = []; Asked_spec.behind_bands = l } else None)
  else match l with
    | Word_spec.Word (Some w) :: r ->
      (match Asked_spec.take_band r with
        | Some g -> (match Asked_spec.take_bands (n - 1Z) g.Asked_spec.behind_band with Some h -> Some { Asked_spec.bands_ = { Asked_spec.w; Asked_spec.of_band = g.Asked_spec.band_ } :: h.Asked_spec.bands_; Asked_spec.behind_bands = h.Asked_spec.behind_bands } | None -> None)
        | None -> None)
    | _ -> None)} = Asked_spec.take_bands_def n l
let (take_all_tests_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_all_tests l === (match l with Word_spec.Word (Some n) :: r -> Asked_spec.take_tests n r | _ -> None)} = Asked_spec.take_all_tests_def l
let (reading_index_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.reading_index l === (match l with
  | k :: u :: z :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: r ->
    (match Asked_spec.kind_in k, Asked_spec.flag_in u, Asked_spec.flag_in z, Asked_spec.take_all_tests r with
      | Some kind, Some use, Some zeroed, Some g ->
        (match Asked_spec.take_band g.Asked_spec.behind_tests with
          | Some p -> (match Asked_spec.take_band p.Asked_spec.behind_band with
              | Some q -> (match q.Asked_spec.behind_band with [] -> Some (Asked_spec.Pair { Asked_spec.kind; Asked_spec.strict = not use; Asked_spec.zeroed; Asked_spec.index_scale = { Asked_spec.a; Asked_spec.b }; Asked_spec.index_tests = g.Asked_spec.tests_; Asked_spec.p = p.Asked_spec.band_; Asked_spec.q = q.Asked_spec.band_ }) | _ :: _ -> None)
              | None -> None)
          | None -> None)
      | _ -> None)
  | _ -> None)} = Asked_spec.reading_index_def l
let (reading_sum_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.reading_sum l === (match l with
  | u :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: Word_spec.Word (Some plus) :: Word_spec.Word (Some over_all) :: r ->
    (match Asked_spec.flag_in u, Asked_spec.take_all_tests r with
      | Some use, Some g ->
        (match g.Asked_spec.behind_tests with
          | Word_spec.Word (Some n) :: r -> (match Asked_spec.take_bands n r with
              | Some h -> (match h.Asked_spec.behind_bands with [] -> Some (Asked_spec.Sum { Asked_spec.sum_strict = not use; Asked_spec.sum_scale = { Asked_spec.a; Asked_spec.b }; Asked_spec.plus; Asked_spec.over_all; Asked_spec.sum_tests = g.Asked_spec.tests_; Asked_spec.bands = h.Asked_spec.bands_ }) | _ :: _ -> None)
              | None -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None)} = Asked_spec.reading_sum_def l
let (reading_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.reading l === (match l with
  | Word_spec.Word (Some k) :: r ->
    if k = 1Z then (match Asked_spec.take_all_tests r with Some g -> (match g.Asked_spec.behind_tests with [] -> Some (Asked_spec.Clear g.Asked_spec.tests_) | _ :: _ -> None) | None -> None)
    else if k = 2Z then
      (match r with
        | Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: r -> (match Asked_spec.take_band r with Some g -> (match g.Asked_spec.behind_band with [] -> Some (Asked_spec.Value ({ Asked_spec.a; Asked_spec.b }, g.Asked_spec.band_)) | _ :: _ -> None) | None -> None)
        | _ -> None)
    else if k = 3Z then Asked_spec.reading_index r
    else if k = 4Z then Asked_spec.reading_sum r
    else None
  | _ -> None)} = Asked_spec.reading_def l
let (odd_is @ total) (v : t) : {ok : unit | Plain_values.odd v === (v mod 2Z = 1Z)} = Plain_values.odd_def v
let (bits_of_both_is @ total) (v : t) (w : t) (r : t) (n : t) : {ok : unit | Plain_values.bits_of_both v w r n === (n <= 0Z || ((if Plain_values.odd v && Plain_values.odd w then Plain_values.odd r else not (Plain_values.odd r)) && Plain_values.bits_of_both (v / 2Z) (w / 2Z) (r / 2Z) (n - 1Z)))} = Plain_values.bits_of_both_def v w r n
let (is_part_is @ total) (k : Asked_spec.test) (r : t option) : {ok : unit | Plain_values.is_part k r === (match k.Asked_spec.quality, r with None, None -> true | Some v, Some r -> 0Z <= r && r < 65_536Z && Plain_values.bits_of_both v k.Asked_spec.mask r 16Z | _ -> false)} = Plain_values.is_part_def k r
let (are_parts_is @ total) (l : Asked_spec.test list) (r : t option list) : {ok : unit | Plain_values.are_parts l r === (match l, r with [], [] -> true | k :: l, v :: r -> Plain_values.is_part k v && Plain_values.are_parts l r | _ -> false)} = Plain_values.are_parts_def l r
let (has_part_is @ total) (k : Asked_spec.test) (l : t list) : {ok : unit | Plain_values.has_part k l === (match l with [] -> false | u :: r -> Plain_values.has_part k r || Plain_values.is_part k (Some u))} = Plain_values.has_part_def k l
let (is_unknown_is @ total) (k : Asked_spec.test) : {ok : unit | Plain_values.is_unknown k === (match k.Asked_spec.quality with None -> true | Some _ -> false)} = Plain_values.is_unknown_def k
let (some_unknown_is @ total) (l : Asked_spec.test list) : {ok : unit | Plain_values.some_unknown l === (match l with [] -> false | k :: r -> Plain_values.some_unknown r || Plain_values.is_unknown k)} = Plain_values.some_unknown_def l
let (some_forbidden_is @ total) (l : Asked_spec.test list) : {ok : unit | Plain_values.some_forbidden l === (match l with [] -> false | k :: r -> Plain_values.some_forbidden r || (not (Plain_values.is_unknown k) && not (Plain_values.has_part k k.Asked_spec.allowed)))} = Plain_values.some_forbidden_def l
let (state_is @ total) (l : Asked_spec.test list) : {ok : unit | Plain_values.state l === (if Plain_values.some_unknown l then 1Z else if Plain_values.some_forbidden l then 2Z else 0Z)} = Plain_values.state_def l
let (times_is @ total) (k : Asked_spec.line) : {ok : unit | Plain_values.times k === (if k.Asked_spec.back then k.Asked_spec.d else k.Asked_spec.m)} = Plain_values.times_def k
let (more_is @ total) (k : Asked_spec.line) : {ok : unit | Plain_values.more k === (if k.Asked_spec.back then 0Z - k.Asked_spec.c else k.Asked_spec.c)} = Plain_values.more_def k
let (by_is @ total) (k : Asked_spec.line) : {ok : unit | Plain_values.by k === (if k.Asked_spec.back then k.Asked_spec.m else k.Asked_spec.d)} = Plain_values.by_def k
let (slope_is @ total) (l : Asked_spec.line list) : {ok : unit | Plain_values.slope l === (match l with [] -> 1Z | k :: r -> Plain_values.times k * Plain_values.slope r)} = Plain_values.slope_def l
let (base_is @ total) (l : Asked_spec.line list) : {ok : unit | Plain_values.base l === (match l with [] -> 1Z | k :: r -> Plain_values.by k * Plain_values.base r)} = Plain_values.base_def l
let (shift_is @ total) (l : Asked_spec.line list) : {ok : unit | Plain_values.shift l === (match l with [] -> 0Z | k :: r -> Plain_values.more k * Plain_values.slope r + Plain_values.by k * Plain_values.shift r)} = Plain_values.shift_def l
let (above_is @ total) (v : Asked_spec.band) : {ok : unit | Plain_values.above v === (match v.Asked_spec.x with None -> 0Z | Some x -> Plain_values.slope v.Asked_spec.lines * x + Plain_values.shift v.Asked_spec.lines)} = Plain_values.above_def v
let (under_is @ total) (v : Asked_spec.band) : {ok : unit | Plain_values.under v === (Plain_values.base v.Asked_spec.lines)} = Plain_values.under_def v
let (too_low_is @ total) (v : Asked_spec.band) : {ok : unit | Plain_values.too_low v === (match v.Asked_spec.limits with None -> false | Some n -> Plain_values.above v * n.Asked_spec.below_by < n.Asked_spec.lo * Plain_values.under v)} = Plain_values.too_low_def v
let (too_high_is @ total) (v : Asked_spec.band) : {ok : unit | Plain_values.too_high v === (match v.Asked_spec.limits with None -> false | Some n -> n.Asked_spec.hi * Plain_values.under v < Plain_values.above v * n.Asked_spec.below_by)} = Plain_values.too_high_def v
let (no_value_is @ total) (v : Asked_spec.band) : {ok : unit | Plain_values.no_value v === (match v.Asked_spec.x with None -> true | Some _ -> false)} = Plain_values.no_value_def v
let (no_place_is @ total) (v : Asked_spec.band) : {ok : unit | Plain_values.no_place v === (not (Plain_values.no_value v) && (Plain_values.too_low v || Plain_values.too_high v))} = Plain_values.no_place_def v
let (is_rounded_is @ total) (top : t) (low : t) (s : Asked_spec.scale) (v : t) : {ok : unit | Plain_values.is_rounded top low s v === (Plain.is_nearest (s.Asked_spec.a * (top * low)) (s.Asked_spec.b * (low * low)) v)} = Plain_values.is_rounded_def top low s v
let (says_value_is @ total) (a : t option list) (v : t) : {ok : unit | Plain_values.says_value a v === (match a with [ _; Some w; Some why ] -> why = 0Z && w = v | _ -> false)} = Plain_values.says_value_def a v
let (says_none_is @ total) (a : t option list) (reason : t) : {ok : unit | Plain_values.says_none a reason === (match a with [ _; None; Some why ] -> why = reason | _ -> false)} = Plain_values.says_none_def a reason
let (says_rounded_is @ total) (a : t option list) (top : t) (low : t) (s : Asked_spec.scale) : {ok : unit | Plain_values.says_rounded a top low s === (match a with [ _; Some w; Some why ] -> why = 0Z && Plain_values.is_rounded top low s w | _ -> false)} = Plain_values.says_rounded_def a top low s
let (says_by_zero_is @ total) (a : t option list) (zeroed : bool) : {ok : unit | Plain_values.says_by_zero a zeroed === (match a with [ _; v; Some why ] -> why = 6Z && (match v with Some w -> zeroed && w = 0Z | None -> not zeroed) | _ -> false)} = Plain_values.says_by_zero_def a zeroed
let (less_is @ total) (p : Asked_spec.band) (q : Asked_spec.band) : {ok : unit | Plain_values.less p q === (Plain_values.above p * Plain_values.under q - Plain_values.above q * Plain_values.under p)} = Plain_values.less_def p q
let (plus_is @ total) (p : Asked_spec.band) (q : Asked_spec.band) : {ok : unit | Plain_values.plus_ p q === (Plain_values.above p * Plain_values.under q + Plain_values.above q * Plain_values.under p)} = Plain_values.plus__def p q
let (wide_is @ total) (p : Asked_spec.band) (q : Asked_spec.band) : {ok : unit | Plain_values.wide p q === ((2Z * Plain_values.above p + Plain_values.under p) * Plain_values.under q)} = Plain_values.wide_def p q
let (both_low_is @ total) (p : Asked_spec.band) (q : Asked_spec.band) : {ok : unit | Plain_values.both_low p q === (Plain_values.under p * Plain_values.under q)} = Plain_values.both_low_def p q
let (square_is @ total) (p : Asked_spec.band) (q : Asked_spec.band) : {ok : unit | Plain_values.square p q === (Plain_values.wide p q * Plain_values.wide p q - 8Z * (Plain_values.less p q * Plain_values.both_low p q))} = Plain_values.square_def p q
let (index_said_is @ total) (i : Asked_spec.index) (a : t option list) : {ok : unit | Plain_values.index_said i a === (let p = i.Asked_spec.p in let q = i.Asked_spec.q in let s = i.Asked_spec.index_scale in
  match i.Asked_spec.kind with
  | Asked_spec.Difference -> if Plain_values.plus_ p q = 0Z then Plain_values.says_by_zero a i.Asked_spec.zeroed else Plain_values.says_rounded a (Plain_values.less p q) (Plain_values.plus_ p q) s
  | Asked_spec.Soil -> let low = 2Z * Plain_values.plus_ p q + Plain_values.under p * Plain_values.under q in if low = 0Z then Plain_values.says_by_zero a i.Asked_spec.zeroed else Plain_values.says_rounded a (3Z * Plain_values.less p q) low s
  | Asked_spec.Modified -> if Plain_values.square p q < 0Z then Plain_values.says_none a 7Z else (match a with [ _; Some k; Some why ] -> why = 0Z && Root_plain.is_largest s.Asked_spec.a s.Asked_spec.b (Plain_values.wide p q) (Plain_values.both_low p q) (Plain_values.square p q) k | _ -> false)
  | Asked_spec.Kernel ->
    if Plain_values.plus_ p q = 0Z then Plain_values.says_by_zero a i.Asked_spec.zeroed
    else (let first = Tanh_spec.low_figure (Plain_values.less p q) (Plain_values.plus_ p q) s.Asked_spec.a s.Asked_spec.b in let last = Tanh_spec.high_figure (Plain_values.less p q) (Plain_values.plus_ p q) s.Asked_spec.a s.Asked_spec.b in
      if first = last then Plain_values.says_value a first else Plain_values.says_none a 8Z))} = Plain_values.index_said_def i a
let (some_no_value_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.some_no_value l === (match l with [] -> false | k :: r -> Plain_values.some_no_value r || Plain_values.no_value k.Asked_spec.of_band)} = Plain_values.some_no_value_def l
let (some_no_place_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.some_no_place l === (match l with [] -> false | k :: r -> Plain_values.some_no_place r || Plain_values.no_place k.Asked_spec.of_band)} = Plain_values.some_no_place_def l
let (some_below_zero_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.some_below_zero l === (match l with [] -> false | k :: r -> Plain_values.some_below_zero r || Plain_values.above k.Asked_spec.of_band < 0Z)} = Plain_values.some_below_zero_def l
let (unless_is @ total) (why : t) (l : Asked_spec.weighted list) (strict : bool) (says : bool) (a : t option list) : {ok : unit | Plain_values.unless why l strict says a === (if why <> 0Z then Plain_values.says_none a why else if Plain_values.some_no_value l then Plain_values.says_none a 3Z else if Plain_values.some_no_place l then Plain_values.says_none a 4Z else if strict && Plain_values.some_below_zero l then Plain_values.says_none a 5Z else says)} = Plain_values.unless_def why l strict says a
let (sum_low_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.sum_low l === (match l with [] -> 1Z | k :: r -> Plain_values.under k.Asked_spec.of_band * Plain_values.sum_low r)} = Plain_values.sum_low_def l
let (sum_top_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.sum_top l === (match l with [] -> 0Z | k :: r -> k.Asked_spec.w * Plain_values.above k.Asked_spec.of_band * Plain_values.sum_low r + Plain_values.under k.Asked_spec.of_band * Plain_values.sum_top r)} = Plain_values.sum_top_def l
let (off_is @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain_values.off low v high === (v < low || high < v)} = Plain_values.off_def low v high
let (some_off_is @ total) (l : t list) : {ok : unit | Plain_values.some_off l === (match l with [] -> false | v :: r -> Plain_values.some_off r || Plain_values.off 0Z v 65_535Z)} = Plain_values.some_off_def l
let (bad_length_is @ total) (l : Asked_spec.test list) : {ok : unit | Plain_values.bad_length l === (match l with [] -> false | k :: r -> Plain_values.bad_length r || Plain_values.off 1Z (Asked_spec.many_numbers k.Asked_spec.allowed) 16Z)} = Plain_values.bad_length_def l
let (bad_test_is @ total) (l : Asked_spec.test list) : {ok : unit | Plain_values.bad_test l === (match l with [] -> false | k :: r -> Plain_values.bad_test r || (match k.Asked_spec.quality with Some v -> Plain_values.off 0Z v 65_535Z | None -> false) || Plain_values.off 0Z k.Asked_spec.mask 65_535Z || Plain_values.some_off k.Asked_spec.allowed)} = Plain_values.bad_test_def l
let (bad_line_is @ total) (l : Asked_spec.line list) : {ok : unit | Plain_values.bad_line l === (match l with [] -> false | k :: r -> Plain_values.bad_line r || Plain_values.off 1Z k.Asked_spec.m 1_000_000_000Z || Plain_values.off 1Z k.Asked_spec.d 1_000_000_000Z || Plain_values.off (-1_000_000_000_000Z) k.Asked_spec.c 1_000_000_000_000Z)} = Plain_values.bad_line_def l
let (bad_limits_is @ total) (n : Asked_spec.limits option) : {ok : unit | Plain_values.bad_limits n === (match n with None -> false | Some n -> n.Asked_spec.hi < n.Asked_spec.lo || Plain_values.off (-1_000_000_000_000Z) n.Asked_spec.lo 1_000_000_000_000Z || Plain_values.off (-1_000_000_000_000Z) n.Asked_spec.hi 1_000_000_000_000Z || Plain_values.off 1Z n.Asked_spec.below_by 1_000_000_000Z)} = Plain_values.bad_limits_def n
let (bad_scale_is @ total) (s : Asked_spec.scale) : {ok : unit | Plain_values.bad_scale s === (Plain_values.off 1Z s.Asked_spec.a 1_000_000_000Z || Plain_values.off 1Z s.Asked_spec.b 1_000_000_000Z)} = Plain_values.bad_scale_def s
let (too_many_lines_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.too_many_lines l === (match l with [] -> false | k :: r -> Plain_values.too_many_lines r || 4Z <= Asked_spec.many_lines k.Asked_spec.of_band.Asked_spec.lines)} = Plain_values.too_many_lines_def l
let (bad_value_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.bad_value l === (match l with [] -> false | k :: r -> Plain_values.bad_value r || (match k.Asked_spec.of_band.Asked_spec.x with Some v -> Plain_values.off (-1_000_000_000Z) v 1_000_000_000Z | None -> false))} = Plain_values.bad_value_def l
let (some_bad_line_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.some_bad_line l === (match l with [] -> false | k :: r -> Plain_values.some_bad_line r || Plain_values.bad_line k.Asked_spec.of_band.Asked_spec.lines)} = Plain_values.some_bad_line_def l
let (some_bad_limits_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.some_bad_limits l === (match l with [] -> false | k :: r -> Plain_values.some_bad_limits r || Plain_values.bad_limits k.Asked_spec.of_band.Asked_spec.limits)} = Plain_values.some_bad_limits_def l
let (bad_weight_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Plain_values.bad_weight l === (match l with [] -> false | k :: r -> Plain_values.bad_weight r || Plain_values.off (-1_000_000_000Z) k.Asked_spec.w 1_000_000_000Z)} = Plain_values.bad_weight_def l
let (checks_is @ total) (size_ : bool) (tests : Asked_spec.test list) (l : Asked_spec.weighted list) (weight : bool) (scale_ : bool) : {ok : unit | Plain_values.checks size_ tests l weight scale_ === ([ { Common_plain.code = 11Z; Common_plain.holds_ = size_ || 5Z <= Asked_spec.many_tests tests || Plain_values.bad_length tests || Plain_values.too_many_lines l }; { Common_plain.code = 12Z; Common_plain.holds_ = Plain_values.bad_test tests }; { Common_plain.code = 13Z; Common_plain.holds_ = Plain_values.bad_value l };
    { Common_plain.code = 14Z; Common_plain.holds_ = Plain_values.some_bad_line l }; { Common_plain.code = 15Z; Common_plain.holds_ = Plain_values.some_bad_limits l }; { Common_plain.code = 16Z; Common_plain.holds_ = weight }; { Common_plain.code = 17Z; Common_plain.holds_ = scale_ } ])} = Plain_values.checks_def size_ tests l weight scale_
let (one_band_is @ total) (v : Asked_spec.band) : {ok : unit | Plain_values.one_band v === ({ Asked_spec.w = 1Z; Asked_spec.of_band = v })} = Plain_values.one_band_def v
let (checks_of_is @ total) (n : Asked_spec.question) : {ok : unit | Plain_values.checks_of n === (match n with
  | Asked_spec.Clear t -> Plain_values.checks false t [] false false
  | Asked_spec.Value (s, v) -> Plain_values.checks false [] [ Plain_values.one_band v ] false (Plain_values.bad_scale s)
  | Asked_spec.Pair i -> Plain_values.checks false i.Asked_spec.index_tests [ Plain_values.one_band i.Asked_spec.p; Plain_values.one_band i.Asked_spec.q ] false (Plain_values.bad_scale i.Asked_spec.index_scale)
  | Asked_spec.Sum s -> Plain_values.checks (Plain_values.off 1Z (Asked_spec.many_bands s.Asked_spec.bands) 8Z) s.Asked_spec.sum_tests s.Asked_spec.bands (Plain_values.bad_weight s.Asked_spec.bands || Plain_values.off (-1_000_000_000_000Z) s.Asked_spec.plus 1_000_000_000_000Z || Plain_values.off 1Z s.Asked_spec.over_all 1_000_000_000Z) (Plain_values.bad_scale s.Asked_spec.sum_scale))} = Plain_values.checks_of_def n
let (says_clear_is @ total) (l : Asked_spec.test list) (a : t option list) : {ok : unit | Plain_values.says_clear l a === (match a with _ :: Some why :: r -> Plain_values.are_parts l r && why = Plain_values.state l | _ -> false)} = Plain_values.says_clear_def l a
let (says_is @ total) (n : Asked_spec.question) (a : t option list) : {ok : unit | Plain_values.says n a === (match n with
  | Asked_spec.Clear t -> Plain_values.says_clear t a
  | Asked_spec.Value (s, v) -> Plain_values.unless 0Z [ Plain_values.one_band v ] false (Plain_values.says_rounded a (Plain_values.above v) (Plain_values.under v) s) a
  | Asked_spec.Pair i -> Plain_values.unless (Plain_values.state i.Asked_spec.index_tests) [ Plain_values.one_band i.Asked_spec.p; Plain_values.one_band i.Asked_spec.q ] i.Asked_spec.strict (Plain_values.index_said i a) a
  | Asked_spec.Sum s -> Plain_values.unless (Plain_values.state s.Asked_spec.sum_tests) s.Asked_spec.bands s.Asked_spec.sum_strict (Plain_values.says_rounded a (Plain_values.sum_top s.Asked_spec.bands + s.Asked_spec.plus * Plain_values.sum_low s.Asked_spec.bands) (s.Asked_spec.over_all * Plain_values.sum_low s.Asked_spec.bands) s.Asked_spec.sum_scale) a)} = Plain_values.says_def n a
let (right_for_is @ total) (n : Asked_spec.question) (a : t option list) : {ok : unit | Plain_values.right_for n a === (Common_plain.ends_right true (Plain_values.checks_of n) (Plain_values.says n a) a)} = Plain_values.right_for_def n a
let (right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Asked_spec.reading l with None -> Plain.alone a 2Z | Some n -> Plain_values.right_for n a)} = Rule_plain.right_def l a
let (power_is @ total) (n : t) : {ok : unit | Bit_laws.power n === (if n <= 0Z then 1Z else 2Z * Bit_laws.power (n - 1Z))} = Bit_laws.power_def n
let (holds_bits_is @ total) (m : t) (w : t) (n : t) : {ok : unit | Bit_laws.holds_bits m w n === (n <= 0Z || ((not (Plain_values.odd m) || Plain_values.odd w) && Bit_laws.holds_bits (m / 2Z) (w / 2Z) (n - 1Z)))} = Bit_laws.holds_bits_def m w n
let (value_in_is @ total) (a : t option list) : {ok : unit | Heart_laws.value_in a === (match a with [ _; v; _ ] -> v | _ -> None)} = Heart_laws.value_in_def a
let (reason_in_is @ total) (a : t option list) : {ok : unit | Heart_laws.reason_in a === (match a with [ _; _; Some why ] -> why | _ -> -1Z)} = Heart_laws.reason_in_def a
let (is_asked_is @ total) (n : Asked_spec.question) : {ok : unit | Heart_laws.is_asked n === (Common_plain.first_reason (Plain_values.checks_of n) = 0Z)} = Heart_laws.is_asked_def n
let (one_missing_is @ total) (l : Asked_spec.weighted list) : {ok : unit | Heart_laws.one_missing l === (match l with [] -> false | k :: r -> (match k.Asked_spec.of_band.Asked_spec.x with None -> true | Some _ -> false) || Heart_laws.one_missing r)} = Heart_laws.one_missing_def l
let (wider_is @ total) (l : Asked_spec.test list) (m : Asked_spec.test list) : {ok : unit | Heart_laws.wider l m === ((
  match l, m with [], [] -> true | j :: l, k :: m -> j.Asked_spec.quality === k.Asked_spec.quality && j.Asked_spec.allowed === [ 0Z ] && k.Asked_spec.allowed === [ 0Z ] && Bit_laws.holds_bits j.Asked_spec.mask k.Asked_spec.mask 16Z && Heart_laws.wider l m | _ -> false))} = Heart_laws.wider_def l m
let (with_both_is @ total) (first : Asked_spec.line list) (k : Asked_spec.line) (rest : Asked_spec.line list) : {ok : unit | Heart_laws.with_both first k rest === (match first with [] -> k :: { Asked_spec.back = not k.Asked_spec.back; Asked_spec.m = k.Asked_spec.m; Asked_spec.c = k.Asked_spec.c; Asked_spec.d = k.Asked_spec.d } :: rest | j :: r -> j :: Heart_laws.with_both r k rest)} = Heart_laws.with_both_def first k rest
let (without_is @ total) (first : Asked_spec.line list) (rest : Asked_spec.line list) : {ok : unit | Heart_laws.without first rest === (match first with [] -> rest | j :: r -> j :: Heart_laws.without r rest)} = Heart_laws.without_def first rest
let (stored_is @ total) (kind : Asked_spec.kind) (zeroed : bool) (x : t option) (y : t option) : {ok : unit | Heart_laws.stored kind zeroed x y === (Asked_spec.Pair { Asked_spec.kind; Asked_spec.strict = true; Asked_spec.zeroed; Asked_spec.index_scale = { Asked_spec.a = 1_000_000Z; Asked_spec.b = 1Z }; Asked_spec.index_tests = []; Asked_spec.p = { Asked_spec.x; Asked_spec.lines = []; Asked_spec.limits = None }; Asked_spec.q = { Asked_spec.x = y; Asked_spec.lines = []; Asked_spec.limits = None } })} = Heart_laws.stored_def kind zeroed x y
let (is_kernel_is @ total) (i : Asked_spec.index) (k : t) : {ok : unit | Heart_laws.is_kernel i k === (let s = i.Asked_spec.index_scale in let top = Plain_values.less i.Asked_spec.p i.Asked_spec.q in let low = Plain_values.plus_ i.Asked_spec.p i.Asked_spec.q in
  low <> 0Z && 1Z <= s.Asked_spec.a && s.Asked_spec.a <= 1_000_000_000Z && 1Z <= s.Asked_spec.b && s.Asked_spec.b <= 1_000_000_000Z && k = Tanh_spec.low_figure top low s.Asked_spec.a s.Asked_spec.b && k = Tanh_spec.high_figure top low s.Asked_spec.a s.Asked_spec.b)} = Heart_laws.is_kernel_def i k
let (is_undecided_is @ total) (i : Asked_spec.index) : {ok : unit | Heart_laws.is_undecided i === (let s = i.Asked_spec.index_scale in let top = Plain_values.less i.Asked_spec.p i.Asked_spec.q in let low = Plain_values.plus_ i.Asked_spec.p i.Asked_spec.q in
  low <> 0Z && 1Z <= s.Asked_spec.a && s.Asked_spec.a <= 1_000_000_000Z && 1Z <= s.Asked_spec.b && s.Asked_spec.b <= 1_000_000_000Z && Tanh_spec.low_figure top low s.Asked_spec.a s.Asked_spec.b <> Tanh_spec.high_figure top low s.Asked_spec.a s.Asked_spec.b)} = Heart_laws.is_undecided_def i
let (is_rooted_is @ total) (i : Asked_spec.index) (k : t) : {ok : unit | Heart_laws.is_rooted i k === (let s = i.Asked_spec.index_scale in let g = Plain_values.both_low i.Asked_spec.p i.Asked_spec.q in
  0Z < s.Asked_spec.a && 0Z < s.Asked_spec.b && 0Z < g && 0Z <= Plain_values.square i.Asked_spec.p i.Asked_spec.q && Root_plain.is_largest s.Asked_spec.a s.Asked_spec.b (Plain_values.wide i.Asked_spec.p i.Asked_spec.q) g (Plain_values.square i.Asked_spec.p i.Asked_spec.q) k)} = Heart_laws.is_rooted_def i k
let (reply_to_is @ total) (n : Asked_spec.question) : {ok : unit | Heart_laws.reply_to n === (Question_spec.reply (Asked_spec.written n))} = Heart_laws.reply_to_def n
END
# The same for the characters: how a line is cut into words, what a word means, and how a value has to be written.
cat > build/image_values/letters.ml <<'END'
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
cat > build/image_values/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }

(* A question that is not refused, for each kind and scale of the ranges, with a quality number, a test that it passes or not, limits, and lines both ways.
   [x] and [y] can be any numbers of their range, or missing. *)
let (test_with @ total) (quality : Bigint.t option) : {r : Asked_spec.test | r === ({ Asked_spec.quality; mask = 24Z; allowed = [ 0Z ] })} = { Asked_spec.quality; mask = 24Z; allowed = [ 0Z ] }
let (line_with @ total) (back : bool) : {r : Asked_spec.line | r === ({ Asked_spec.back; m = 275Z; c = -2_000_000Z; d = 10_000_000Z })} = { Asked_spec.back; m = 275Z; c = -2_000_000Z; d = 10_000_000Z }
let (band_with @ total) (x : Bigint.t option) : {r : Asked_spec.band | r === ({ Asked_spec.x; lines = [ line_with false; line_with true ]; limits = Some { Asked_spec.lo = 0Z; hi = 1_000_000_000Z; below_by = 1Z } })} = { Asked_spec.x; lines = [ line_with false; line_with true ]; limits = Some { Asked_spec.lo = 0Z; hi = 1_000_000_000Z; below_by = 1Z } }
let (in_range @ total) (v : Bigint.t option) (m : Bigint.t) : {r : bool | r === (match v with None -> true | Some v -> Bigint.( <= ) (Bigint.( - ) 0Z m) v && Bigint.( <= ) v m)} = match v with None -> true | Some v -> Bigint.( <= ) (Bigint.( - ) 0Z m) v && Bigint.( <= ) v m
let (met_test @ total) (quality : {q : Bigint.t option | match q with None -> true | Some v -> Bigint.( <= ) 0Z v && Bigint.( <= ) v 65_535Z}) : {u : unit | let l = [ test_with quality ] in not (Plain_values.bad_test l) && not (Plain_values.bad_length l) && Asked_spec.many_tests l === 1Z} =
  let l = [ test_with quality ] in Plain_values.bad_test_def l; Plain_values.bad_test_def []; Plain_values.bad_length_def l; Plain_values.bad_length_def []; Asked_spec.many_tests_def l; Asked_spec.many_tests_def [];
  Asked_spec.many_numbers_def [ 0Z ]; Asked_spec.many_numbers_def []; Plain_values.some_off_def [ 0Z ]; Plain_values.some_off_def []; Plain_values.off_def 0Z 0Z 65_535Z; Plain_values.off_def 0Z 24Z 65_535Z; Plain_values.off_def 1Z 1Z 16Z;
  match quality with Some v -> Plain_values.off_def 0Z v 65_535Z | None -> ()
let (met_two_lines @ total) (u : unit) : {u : unit | let l = [ line_with false; line_with true ] in Asked_spec.many_lines l === 2Z && not (Plain_values.bad_line l)} =
  let l = [ line_with false; line_with true ] in Asked_spec.many_lines_def l; Asked_spec.many_lines_def [ line_with true ]; Asked_spec.many_lines_def []; Plain_values.bad_line_def l; Plain_values.bad_line_def [ line_with true ]; Plain_values.bad_line_def [];
  Plain_values.off_def 1Z 275Z 1_000_000_000Z; Plain_values.off_def 1Z 10_000_000Z 1_000_000_000Z; Plain_values.off_def (-1_000_000_000_000Z) (-2_000_000Z) 1_000_000_000_000Z
let (met_limits @ total) (u : unit) : {u : unit | not (Plain_values.bad_limits (Some { Asked_spec.lo = 0Z; hi = 1_000_000_000Z; below_by = 1Z }))} =
  Plain_values.bad_limits_def (Some { Asked_spec.lo = 0Z; hi = 1_000_000_000Z; below_by = 1Z }); Plain_values.off_def (-1_000_000_000_000Z) 0Z 1_000_000_000_000Z; Plain_values.off_def (-1_000_000_000_000Z) 1_000_000_000Z 1_000_000_000_000Z; Plain_values.off_def 1Z 1Z 1_000_000_000Z
let (is_sound_list @ total) (l : Asked_spec.weighted list) : {r : bool | r === (not (Plain_values.too_many_lines l) && not (Plain_values.bad_value l) && not (Plain_values.some_bad_line l) && not (Plain_values.some_bad_limits l))} = not (Plain_values.too_many_lines l) && not (Plain_values.bad_value l) && not (Plain_values.some_bad_line l) && not (Plain_values.some_bad_limits l)
let (met_none @ total) (u : unit) : {u : unit | is_sound_list []} = Plain_values.too_many_lines_def []; Plain_values.bad_value_def []; Plain_values.some_bad_line_def []; Plain_values.some_bad_limits_def []
let (met_more @ total) (w : Bigint.t) (x : {x : Bigint.t option | in_range x 1_000_000_000Z}) (l : {l : Asked_spec.weighted list | is_sound_list l}) : {u : unit | is_sound_list ({ Asked_spec.w; of_band = band_with x } :: l)} =
  let m = { Asked_spec.w; of_band = band_with x } :: l in met_two_lines (); met_limits (); Plain_values.too_many_lines_def m; Plain_values.bad_value_def m; Plain_values.some_bad_line_def m; Plain_values.some_bad_limits_def m;
  match x with Some v -> Plain_values.off_def (-1_000_000_000Z) v 1_000_000_000Z | None -> ()
let (met_checks @ total) (tests : {l : Asked_spec.test list | not (Plain_values.bad_test l) && not (Plain_values.bad_length l) && Bigint.( <= ) (Asked_spec.many_tests l) 4Z}) (l : {l : Asked_spec.weighted list | is_sound_list l})
    (s : {s : Asked_spec.scale | not (Plain_values.bad_scale s)}) : {u : unit | Common_plain.first_reason (Plain_values.checks false tests l false (Plain_values.bad_scale s)) === 0Z} =
  Plain_values.checks_def false tests l false (Plain_values.bad_scale s);
  match Plain_values.checks false tests l false (Plain_values.bad_scale s) with
  | [ a; b; c; d; e; f; g ] -> Common_plain.first_reason_def [ a; b; c; d; e; f; g ]; Common_plain.first_reason_def [ b; c; d; e; f; g ]; Common_plain.first_reason_def [ c; d; e; f; g ]; Common_plain.first_reason_def [ d; e; f; g ];
    Common_plain.first_reason_def [ e; f; g ]; Common_plain.first_reason_def [ f; g ]; Common_plain.first_reason_def [ g ]; Common_plain.first_reason_def []
  | _ -> ()
let (met_index @ total) (kind : Asked_spec.kind) (strict : bool) (zeroed : bool) (index_scale : {s : Asked_spec.scale | not (Plain_values.bad_scale s)}) (quality : {q : Bigint.t option | match q with None -> true | Some v -> Bigint.( <= ) 0Z v && Bigint.( <= ) v 65_535Z})
    (x : {x : Bigint.t option | in_range x 1_000_000_000Z}) (y : {y : Bigint.t option | in_range y 1_000_000_000Z}) :
    {u : unit | Heart_laws.is_asked (Asked_spec.Pair { Asked_spec.kind; strict; zeroed; index_scale; index_tests = [ test_with quality ]; p = band_with x; q = band_with y })} =
  let i = { Asked_spec.kind; strict; zeroed; index_scale; index_tests = [ test_with quality ]; p = band_with x; q = band_with y } in
  Heart_laws.is_asked_def (Asked_spec.Pair i); Plain_values.checks_of_def (Asked_spec.Pair i); Plain_values.one_band_def (band_with x); Plain_values.one_band_def (band_with y);
  met_test quality; met_none (); met_more 1Z y []; met_more 1Z x [ { Asked_spec.w = 1Z; of_band = band_with y } ]; met_checks [ test_with quality ] [ { Asked_spec.w = 1Z; of_band = band_with x }; { Asked_spec.w = 1Z; of_band = band_with y } ] index_scale
let (met_value @ total) (s : {s : Asked_spec.scale | not (Plain_values.bad_scale s)}) (x : {x : Bigint.t option | in_range x 1_000_000_000Z}) : {u : unit | Heart_laws.is_asked (Asked_spec.Value (s, band_with x))} =
  let n = Asked_spec.Value (s, band_with x) in Heart_laws.is_asked_def n; Plain_values.checks_of_def n; Plain_values.one_band_def (band_with x); met_none (); met_more 1Z x []; Plain_values.bad_test_def []; Plain_values.bad_length_def []; Asked_spec.many_tests_def [];
  met_checks [] [ { Asked_spec.w = 1Z; of_band = band_with x } ] s
(* The lines of [band_with] are a line and the same line back, without any others in front or behind. *)
let (met_both @ total) (u : unit) : {u : unit | Heart_laws.with_both [] (line_with false) [] === [ line_with false; line_with true ] && Heart_laws.without [] [] === []} = Heart_laws.with_both_def [] (line_with false) []; Heart_laws.without_def [] []
(* A sum of one band. *)
let (met_sum @ total) (sum_strict : bool) (sum_scale : {s : Asked_spec.scale | not (Plain_values.bad_scale s)}) (quality : {q : Bigint.t option | match q with None -> true | Some v -> Bigint.( <= ) 0Z v && Bigint.( <= ) v 65_535Z}) (x : {x : Bigint.t option | in_range x 1_000_000_000Z}) :
    {u : unit | Heart_laws.is_asked (Asked_spec.Sum { Asked_spec.sum_strict; sum_scale; plus = 0Z; over_all = 1Z; sum_tests = [ test_with quality ]; bands = [ { Asked_spec.w = 1Z; of_band = band_with x } ] })} =
  let l = [ { Asked_spec.w = 1Z; of_band = band_with x } ] in let s = { Asked_spec.sum_strict; sum_scale; plus = 0Z; over_all = 1Z; sum_tests = [ test_with quality ]; bands = l } in
  Heart_laws.is_asked_def (Asked_spec.Sum s); Plain_values.checks_of_def (Asked_spec.Sum s); met_test quality; met_none (); met_more 1Z x []; Asked_spec.many_bands_def l; Asked_spec.many_bands_def []; Plain_values.off_def 1Z 1Z 8Z;
  Plain_values.bad_weight_def l; Plain_values.bad_weight_def []; Plain_values.off_def (-1_000_000_000Z) 1Z 1_000_000_000Z; Plain_values.off_def (-1_000_000_000_000Z) 0Z 1_000_000_000_000Z; Plain_values.off_def 1Z 1Z 1_000_000_000Z;
  met_checks [ test_with quality ] l sum_scale
(* Two tests of the law of more bits: a mask without bits, and one with bit 0. *)
let rec (met_no_bits @ total) (m : {m : Bigint.t | m === 0Z}) (w : {w : Bigint.t | w === 0Z}) (n : Bigint.t) : {u : unit | Bit_laws.holds_bits m w n} =
  Bit_laws.holds_bits_def m w n; Plain_values.odd_def m; if Bigint.( <= ) n 0Z then () else met_no_bits 0Z 0Z (Bigint.( - ) n 1Z)
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let (met_wider @ total) (u : unit) :
    {u : unit | let l = [ { Asked_spec.quality = None; mask = 0Z; allowed = [ 0Z ] } ] in let m = [ { Asked_spec.quality = None; mask = 1Z; allowed = [ 0Z ] } ] in Heart_laws.wider l m && Plain_values.state l === 1Z} =
  let l = [ { Asked_spec.quality = None; mask = 0Z; allowed = [ 0Z ] } ] in let m = [ { Asked_spec.quality = None; mask = 1Z; allowed = [ 0Z ] } ] in
  Heart_laws.wider_def l m; Heart_laws.wider_def [] []; met_no_bits 0Z 0Z 15Z; Bit_laws.holds_bits_def 0Z 1Z 16Z; Plain_values.odd_def 0Z; Plain_values.odd_def 1Z; Plain_values.state_def l; Plain_values.some_unknown_def l; Plain_values.some_unknown_def []; Plain_values.is_unknown_def { Asked_spec.quality = None; mask = 0Z; allowed = [ 0Z ] }
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat image_values/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/*|images/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp image_values/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp image_values/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Question_spec.reply is the one name of the definition that they use without one: [right_values] and [no_other_values] hold it.
told="Question_spec.reply"
"$python" -I -B $native/image_values/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml common_plain.ml root_plain.ml plain_values.ml rule_plain.ml tanh_spec.ml -- text_spec.ml text_laws.ml whole_laws.ml asked_spec.ml bit_laws.ml heart_laws.ml -- $told
# said.txt is what the compiler reads in the statements of contract.ml, with the types and words that they reach. It was read, and has to stay as it is.
# program.ml is among the files with statements, as run.ml asks `Program.next` for each line: its type says what that gives.
"$python" -I -B $native/said.py $native/image_values/said.txt "${own[@]}" "${shared[@]}" -- contract.ml premises.ml program.ml -- words.ml letters.ml -- $told -- Bigint Iarray Iarray.Refined Int.Refined Vox_iarray Vox_string_view -- contract.ml program.ml
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only what stands in front of text_laws in order.txt is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o image_values
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/image_values/$t.py $out/image_values; done
# A few questions against the program that another author wrote from the words of the rule.
if [ -d $native/../reference/image_values ]; then "$python" -I -B -X pycache_prefix=$out/none $native/image_values/against_reference.py 4 50
else echo "no program of another author was compared"; fi
finish
