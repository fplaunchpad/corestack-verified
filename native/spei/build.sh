#!/bin/bash -p
# Checks everything, links the runner to native/build/spei/spei, and tests it. order.txt has the files in their order: vox/ is
# the array library of Vox, zones/ is native/zones, watershed_texts/ is native/watershed_texts, images/ is
# native/images, and the others are in this folder.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/spei; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec images/window_spec asked_spec range_spec curve_spec table_spec curve_of_spec index_spec question_spec index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/plain watershed_texts/place_laws images/common_plain images/common_laws reading_laws plain_range plain_curve plain_month plain_index rule_plain pair_laws sum_laws index_laws list_laws range_laws rule_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws"
[ "$(tr '\n' ' ' < spei/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py, said.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run
# here, and is held in the same way.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
63381d2231e9ce164bbe4b1d5253c366e2fecd8f6e60c018905ccdbced79a369 said.py
aa787b94cafbe51f2433588294026cf9e42514c90c8e08746a6a4b11be4fbd5f spei/marks.py
8e3a833693ff0b7b7db6b309e13330d4af3f9bea4d5020b3021b3c4442da506c spei/model.py
803243a6e3dd3db40a0f74b6f1e09704f66d6eedfc7a4605e758485656308178 spei/examples.py
b9fcadd0057b24dc0a43cd94075357f34fb55a0ce271e5471d04bc7b8bd0c818 spei/effects.py
6d714127e0fbf76bab228cfbff9247b8833a8c59331714db79a3fb655926bb95 spei/runner_test.py
da7d72fe8e548643c207456cf40322f47676d8e41dbe168c12cd1b5613a3a082 spei/long_lines.py
6cace7ee93c70a7e0d1fa6f3064a946d6a16490de2f9e8467e8b1e3b75b93b80 spei/breaks.py
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/spei/'; grep -E '^(zones|watershed_texts|images)/' spei/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / spei/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples long_lines marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo said.txt; echo README.md; echo lean; echo __pycache__)
strange=$(ls -A spei | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
strange=$(ls -A spei/lean | grep -v -x -F -e "$(printf '%s\n' Asked.lean Numbers.lean Parts.lean Sine.lean Normal.lean Edge.lean Curve.lean Table.lean Results.lean Said.txt translate.py check.py __pycache__)" || true); [ -z "$strange" ] || { echo "a file in lean that build.sh does not know: $strange"; exit 1; }
for f in spei spei/lean images watershed_texts zones areas trusted.py said.py $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#spei/#' spei/order.txt) spei/run.ml spei/said.txt spei/{marks,model,examples,effects,runner_test,long_lines,breaks}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden, and for
# classes of OCaml, whose word stands in many comments here.
twice=$(sed 's#.*/##' spei/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat spei/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / spei/order.txt) run; do f=spei/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' spei/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 spei/run.ml)
[ "${run_sum%% *}" = 36cb5096c4111fed2f6b820ba3d0e6611c97c26a4ec9517dfd205bb6e0a50c3b ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# The files that come from native/watershed_texts and native/images are used as they are there, and lean/check.py uses the two of native/lean: these are the texts
# that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of another folder has changed: $file $sum"; exit 1; }; done <<END
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
f476100bd23818af1f997dbdc71b82d8f32e9d4999cb4b2f15b0974006ec07bc images/window_spec.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
862d9b8dc7af800484441f0337f4e042ca999c701ea348c11d0b411b6dc87f31 images/common_plain.ml
94ea5018aad26b8cf58bc1a610eb3ee8daa4163f5f14872a81828cb7047a9f06 images/common_laws.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
be57340803a9638287572715381f6d4398b5c4096b4080c5a859390083b57411 lean/look.py
a4f1fd9a12ea1cb9c8664832158c128e326da6613407a404b391c5b953c877fc lean/Look.lean
END
# The second program by another author is compared by against_reference.py. The build does not run it. It may be here with the one text that was read, whose
# checksum stands behind [reference=], and with no other.
reference=fb277a917a0514389bcf3c10dbe61d90295230276a4f56612b07523afb47decd
if [ -e spei/against_reference.py ] || [ -L spei/against_reference.py ]; then
  sum=$(shasum -a 256 spei/against_reference.py | cut -d ' ' -f 1); [ -n "$reference" ] && [ ! -L spei/against_reference.py ] && [ "$sum" = "$reference" ] || { echo "against_reference.py is another one: $sum"; exit 1; }; fi
# What Lean proves speaks of the text of these three files: lean/check.py translates them. It needs Mathlib and is a step of its own, so here stand the
# checksums of the texts for which it ended without an error: the three files, the statements and proofs, and the translation.
while read -r known file; do sum=$(shasum -a 256 "spei/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is not the text that Lean checked: $sum"; exit 1; }; done <<END
5da84543d1df1b88d293e0c9c874107c3f222794fe052e68d0fee6798eaf9fbf curve_spec.ml
3bd380153e72cbe335438c336875780c2e9eefe4bc84c5223e3f78952438f22c table_spec.ml
8d396613aa4ec6518efcfaec48bc4c680c57beac6f639a7ed0af6720591e0915 plain_month.ml
786f3d1fb0869747e7ff03e4aa8352ed4b70ac1d9726e0dc4bc545137d3f94c7 lean/Asked.lean
291c61e14b82288117bfe3029df8d0cc382c61f4e03c374b82744bf8a7c985a5 lean/Numbers.lean
023b048e389e78a809397d105652b5d958b9cc3e170bd4fb2809cdb413f79169 lean/Parts.lean
eda356129bfda8666b93a727ebcf4fc387c17ec658d04ce2a5c741a5a6a9f283 lean/Sine.lean
17fee52f674140dd2fae2f6911b2f6fd541b5553b6b1f4631be3ee28c2220278 lean/Normal.lean
3b3c6727ebe4d0d47b0536a07e3a958df622eab409a2dee9177c5344f81ddefb lean/Edge.lean
e51fbc485484534d9935f190947ee6f46a06d218723a129b60cf5be8f18ae2bb lean/Curve.lean
1df19fe8115fee7453daa7e9bb60ee201833c8bacf8864f697b945c6d4b65a2c lean/Table.lean
6220548d1bae7000cced25ca37c24b7a2281a3714e9c799660875046b469eb33 lean/Results.lean
a40bca5d5259d002c50fa54cc78444c2ba678d66fd83e1f824042b8fd5c21f84 lean/Said.txt
91a2f37e12ed88b00aec93f63465e86799c64c2b7df143b7e046de512c0aae1e lean/translate.py
63cd850ac8ff6bb168e573362db9d8a5a14d9aca3ee1cacea06857203f08e473 lean/check.py
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' spei/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws
# that join the two ways of the rule to its three means, and what the statements in Lean ask for. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/spei/contract.ml <<'END'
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
let (scale_of @ total) (a : Bigint.t) (b : Bigint.t) : Asked_spec.scale = { Asked_spec.a; b }
let (question_of @ total) (first : Bigint.t) (since : Bigint.t) (until : Bigint.t) (least : Bigint.t) (scale : Asked_spec.scale) (far : Bigint.t) (balance : Bigint.t option list) : Asked_spec.question = { Asked_spec.first; since; until; least; scale; far; balance }

(* The format: a line that is written for a question is read as this one, and a line in which a question is read is written for it. *)
let (written_is_read @ total) (q : Asked_spec.question) : {u : unit | Asked_spec.reading (Asked_spec.written q) === Some q} = Reading_laws.written_is_read q
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Asked_spec.reading l with Some q -> l === Asked_spec.written q | None -> true} = Reading_laws.read_is_written l
(* What is given for the words of a question is right for it, and nothing else is. *)
let (right_for_it @ total) (q : Asked_spec.question) : {u : unit | Rule_plain.right_for q (Question_spec.reply (Asked_spec.written q))} = Reading_laws.written_is_read q; Question_spec.reply_def (Asked_spec.written q); Rule_laws.answer_right q
let (no_other_for_it @ total) (q : Asked_spec.question) (a : {a : Bigint.t option list | Rule_plain.right_for q a}) : {u : unit | a === Question_spec.reply (Asked_spec.written q)} = Reading_laws.written_is_read q; Question_spec.reply_def (Asked_spec.written q); Rule_laws.answer_right q; Rule_laws.answer_one q a (Question_spec.answer q)

(* {1 The three means}  The sorted list of any list [l] rises, and each value [v] stands in it as often as in [l], so it is the same list in order. Its number of sums, its total, its pairs
   and its threes are those of [l]. *)
let (one_rising @ total) (l : Bigint.t list) (v : Bigint.t) : {u : unit | let s = Curve_of_spec.sorted l in Plain_curve.rises s && Plain_curve.like v s = Plain_curve.like v l
      && Plain_range.amount_of s = Plain_range.amount_of l && Plain_month.sum_all s = Plain_month.sum_all l && Plain_month.pairs s = Plain_month.pairs l && Plain_month.threes s = Plain_month.threes l} = Pair_laws.one_rising l v
(* On a rising list they are what the rule has with b0, b1 and b2, each times m (m - 1) or m (m - 1) (m - 2). *)
let (by_the_list @ total) (l : {l : Bigint.t list | Plain_curve.rises l}) :
    {u : unit | let m = Plain_range.amount_of l in let b0 = Plain_month.sum_all l in let b1 = Plain_curve.place_sum 0Z l in let b2 = Plain_curve.places_sum 0Z l in
      Plain_month.pairs l = Bigint.( - ) (Bigint.( * ) 2Z b1) (Bigint.( * ) (Bigint.( - ) m 1Z) b0)
      && Bigint.( * ) 2Z (Plain_month.threes l) = Bigint.( + ) (Bigint.( - ) (Bigint.( * ) 6Z b2) (Bigint.( * ) (Bigint.( * ) 6Z (Bigint.( - ) m 2Z)) b1)) (Bigint.( * ) (Bigint.( * ) (Bigint.( - ) m 1Z) (Bigint.( - ) m 2Z)) b0)} = Pair_laws.by_the_list l
(* t is from -1 to 1, and is one of both exactly when all but one are equal. L2 is 0 exactly when all are. *)
let (t_within @ total) (l : Bigint.t list) : {u : unit | let b = Bigint.( * ) 2Z (Plain_month.threes l) in let most = Bigint.( * ) (Bigint.( - ) (Plain_range.amount_of l) 2Z) (Plain_month.pairs l) in Bigint.( <= ) (Bigint.( - ) 0Z most) b && Bigint.( <= ) b most} = Pair_laws.never_beyond l
let (t_at_ends @ total) (l : {l : Bigint.t list | Bigint.( <= ) 3Z (Plain_range.amount_of l) && not (Plain_curve.all_equal l)}) :
    {u : unit | let b = Bigint.( * ) 2Z (Plain_month.threes l) in let most = Bigint.( * ) (Bigint.( - ) (Plain_range.amount_of l) 2Z) (Plain_month.pairs l) in Plain_curve.all_but_one l === (b = most || b = Bigint.( - ) 0Z most)} = Pair_laws.ends_are l
let (none_apart @ total) (l : Bigint.t list) : {u : unit | Bigint.( <= ) 0Z (Plain_month.pairs l) && (Plain_month.pairs l = 0Z) === Plain_curve.all_equal l} = Pair_laws.pairs_up l

(* {1 For Lean}  The list and the sum of each month with an index, or with reason 5, meet the two premises of the theorems of lean/Asked.lean, which are in
   plain_month.ml like what the theorems are about. So Asked.index_right and Asked.open_right hold for each of them. *)
let (for_lean @ total) (q : {q : Asked_spec.question | Common_plain.first_reason (Plain_range.checks_of q) = 0Z}) (k : {k : Bigint.t | k = 1Z || k = 3Z || k = 12Z}) (i : {i : Bigint.t | Plain_index.reason q k i = 0Z || Plain_index.reason q k i = 5Z}) :
    {u : unit | Plain_month.has_curve (Plain_curve.reference q k (Bigint.( mod ) i 12Z)) (Plain_curve.run q.Asked_spec.balance i k) && Plain_month.is_scale q.Asked_spec.scale.Asked_spec.a q.Asked_spec.scale.Asked_spec.b q.Asked_spec.far} =
  Range_laws.refused_is q; Index_laws.is_sound_def q; Index_laws.is_span_def k; Plain_index.reason_def q k i; Index_laws.is_drawn_def q k i; Index_laws.premises_met q k i;
  Plain_month.is_scale_def q.Asked_spec.scale.Asked_spec.a q.Asked_spec.scale.Asked_spec.b q.Asked_spec.far
(* There is an index whenever the rule asks for one: with reason 5 the bounds do not decide. By Asked.open_right r is then above 0, and one of the edges from -far to
   far + 1 is within 10^-14 of E. *)
let (only_when_open @ total) (q : Asked_spec.question) (k : Bigint.t) (i : {i : Bigint.t | Plain_index.reason q k i = 5Z}) :
    {u : unit | Plain_month.is_undecided q.Asked_spec.scale.Asked_spec.a q.Asked_spec.scale.Asked_spec.b q.Asked_spec.far (Plain_curve.reference q k (Bigint.( mod ) i 12Z)) (Plain_curve.run q.Asked_spec.balance i k)} = Plain_index.reason_def q k i
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the places of the numbers and the order of the refusals are
# here. So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. The format and the words of
# the laws above have theirs too. Only Bigint is opened, for the signs of arithmetic, and no file of the proof gives another thing one of its names.
cat > build/spei/words.ml <<'END'
open Bigint
let (plain_amount @ total) (l : Word_spec.word list) : {ok : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)} = Plain.amount_def l
let (plain_word_at @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.word_at l i === (match l with [] -> Word_spec.Odd | w :: rest -> if i <= 0Z then w else Plain.word_at rest (i - 1Z))} = Plain.word_at_def l i
let (plain_is_number @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.is_number l i === (match Plain.word_at l i with Word_spec.Word (Some _) -> true | _ -> false)} = Plain.is_number_def l i
let (plain_is_mark @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.is_mark l i === (match Plain.word_at l i with Word_spec.Word None -> true | _ -> false)} = Plain.is_mark_def l i
let (plain_number_at @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Plain.number_at l i === (match Plain.word_at l i with Word_spec.Word (Some v) -> v | _ -> 0Z)} = Plain.number_at_def l i
let (plain_outside @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain.outside low v high === (v < low || high < v)} = Plain.outside_def low v high
let (plain_bad_argument @ total) (l : Word_spec.word list) (i : t) (low : t) (high : t) : {ok : unit | Plain.bad_argument l i low high === (not (Plain.is_number l i) || Plain.outside low (Plain.number_at l i) high)} = Plain.bad_argument_def l i low high
let (plain_size @ total) (a : t option list) : {ok : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (plain_out @ total) (a : t option list) (i : t) : {ok : unit | Plain.out a i === (match a with [] -> None | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (plain_gives @ total) (a : t option list) (o : t) (v : t) : {ok : unit | Plain.gives a o v === (match Plain.out a o with Some w -> w = v | None -> false)} = Plain.gives_def a o v
let (plain_is_none @ total) (a : t option list) (o : t) : {ok : unit | Plain.is_none a o === (match Plain.out a o with Some _ -> false | None -> true)} = Plain.is_none_def a o
let (plain_is_figure @ total) (a : t option list) (o : t) (reason : t) (v : t) : {ok : unit | Plain.is_figure a o reason v === (Plain.gives a (o + 1Z) reason && (if reason = 0Z then Plain.gives a o v else Plain.is_none a o))} = Plain.is_figure_def a o reason v
let (plain_is_nearest @ total) (p : t) (q : t) (r : t) : {ok : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (plain_is_quotient @ total) (a : t option list) (o : t) (reason : t) (p : t) (q : t) : {ok : unit | Plain.is_quotient a o reason p q === (Plain.gives a (o + 1Z) reason && (match Plain.out a o with None -> reason <> 0Z | Some r -> reason = 0Z && Plain.is_nearest p q r))} = Plain.is_quotient_def a o reason p q
let (plain_why @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Plain.why l p === (Plain.number_at l (p + 1Z))} = Plain.why_def l p
let (plain_bad_cell @ total) (l : Word_spec.word list) (p : t) (low : t) (high : t) : {ok : unit | Plain.bad_cell l p low high === (Plain.bad_argument l (p + 1Z) 0Z 5Z || (if Plain.is_mark l p then Plain.why l p = 0Z else Plain.why l p <> 0Z || Plain.bad_argument l p low high))} = Plain.bad_cell_def l p low high
let (plain_some_bad @ total) (l : Word_spec.word list) (p : t) (stop : t) (low : t) (high : t) : {ok : unit | Plain.some_bad l p stop low high === (p < stop && (Plain.bad_cell l p low high || Plain.some_bad l (p + 2Z) stop low high))} = Plain.some_bad_def l p stop low high
let (plain_first_why @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.first_why l p stop === (if stop <= p then 0Z else if Plain.why l p <> 0Z then Plain.why l p else Plain.first_why l (p + 2Z) stop)} = Plain.first_why_def l p stop
let (plain_known_count @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.known_count l p stop === (if stop <= p then 0Z else Plain.known_count l (p + 2Z) stop + (if Plain.why l p = 0Z then 1Z else 0Z))} = Plain.known_count_def l p stop
let (plain_known_total @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Plain.known_total l p stop === (if stop <= p then 0Z else Plain.known_total l (p + 2Z) stop + (if Plain.why l p = 0Z then Plain.number_at l p else 0Z))} = Plain.known_total_def l p stop
let (plain_or_else @ total) (r : t) (s : t) : {ok : unit | Plain.or_else r s === (if r = 0Z then s else r)} = Plain.or_else_def r s
let (plain_no_answer_if @ total) (b : bool) : {ok : unit | Plain.no_answer_if b === (if b then 5Z else 0Z)} = Plain.no_answer_if_def b
let (plain_why_list @ total) (l : Word_spec.word list) (gaps : t) (p : t) (stop : t) : {ok : unit | Plain.why_list l gaps p stop === (if stop <= p then 5Z else if gaps = 1Z && 1Z <= Plain.known_count l p stop then 0Z else Plain.first_why l p stop)} = Plain.why_list_def l gaps p stop
let (plain_satisfies @ total) (op : t) (x : t) (y : t) : {ok : unit | Plain.satisfies op x y === (if x < y then op = 2Z || op = 4Z || op = 6Z else if y < x then op = 2Z || op = 3Z || op = 5Z else op = 1Z || op = 5Z || op = 6Z)} = Plain.satisfies_def op x y
let (plain_flag @ total) (b : bool) : {ok : unit | Plain.flag b === (if b then 1Z else 0Z)} = Plain.flag_def b
let (plain_alone @ total) (a : t option list) (why : t) : {ok : unit | Plain.alone a why === (Plain.size a = 1Z && Plain.gives a 0Z why)} = Plain.alone_def a why
let (plain_settled @ total) (is_question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : t option list) : {ok : unit | Plain.settled is_question argument length range says a === (if not is_question then Plain.alone a 2Z else if argument then Plain.alone a 11Z else if length then Plain.alone a 12Z else if range then Plain.alone a 13Z else Plain.gives a 0Z 0Z && says)} = Plain.settled_def is_question argument length range says a
let (plain_value @ total) (a : t option list) (o : t) : {ok : unit | Plain.value a o === (match Plain.out a o with Some v -> v | None -> 0Z)} = Plain.value_def a o
let (plain_is_figure_that @ total) (a : t option list) (o : t) (reason : t) (says : bool) : {ok : unit | Plain.is_figure_that a o reason says === (Plain.gives a (o + 1Z) reason && (if reason = 0Z then not (Plain.is_none a o) && says else Plain.is_none a o))} = Plain.is_figure_that_def a o reason says
let (common_plain_first_reason @ total) (l : Common_plain.check list) : {ok : unit | Common_plain.first_reason l === (match l with [] -> 0Z | c :: rest -> if c.Common_plain.holds_ then c.Common_plain.code else Common_plain.first_reason rest)} = Common_plain.first_reason_def l
let (common_plain_ends_right @ total) (question : bool) (reasons : Common_plain.check list) (says : bool) (a : t option list) : {ok : unit | Common_plain.ends_right question reasons says a === (if not question then Plain.alone a 2Z else if Common_plain.first_reason reasons <> 0Z then Plain.alone a (Common_plain.first_reason reasons) else Plain.gives a 0Z 0Z && says)} = Common_plain.ends_right_def question reasons says a
let (common_plain_words_from @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Common_plain.words_from l i === (if i <= 0Z then l else match l with [] -> [] | _ :: rest -> Common_plain.words_from rest (i - 1Z))} = Common_plain.words_from_def l i
let (common_plain_all_numbers @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Common_plain.all_numbers l i n === (n <= 0Z || (Plain.is_number l i && Common_plain.all_numbers l (i + 1Z) (n - 1Z)))} = Common_plain.all_numbers_def l i n
let (common_plain_month_long @ total) (k : t) : {ok : unit | Common_plain.month_long k === (let m = k mod 12Z in if m = 1Z then (let y = k / 12Z in if y mod 100Z = 0Z then (if y mod 400Z = 0Z then 29Z else 28Z) else if y mod 4Z = 0Z then 29Z else 28Z) else if m = 3Z || m = 5Z || m = 8Z || m = 10Z then 30Z else 31Z)} = Common_plain.month_long_def k
let (common_plain_month_first @ total) (k : t) : {ok : unit | Common_plain.month_first k === (if k <= 23_640Z then 0Z else Common_plain.month_first (k - 1Z) + Common_plain.month_long (k - 1Z))} = Common_plain.month_first_def k
let (common_plain_local_day @ total) (zone : t) (time : t) : {ok : unit | Common_plain.local_day zone time === ((time + zone * 60_000Z) / 86_400_000Z)} = Common_plain.local_day_def zone time
let (common_plain_falls_in @ total) (from : t) (behind : t) (zone : t) (time : t) : {ok : unit | Common_plain.falls_in from behind zone time === (not (Plain.outside from (Common_plain.local_day zone time) (behind - 1Z)))} = Common_plain.falls_in_def from behind zone time
let (common_plain_no_window @ total) (from : t) (behind : t) : {ok : unit | Common_plain.no_window from behind === (Plain.outside 0Z from 84_005Z || Plain.outside 0Z behind 84_005Z || behind < from)} = Common_plain.no_window_def from behind
let (common_plain_no_zone @ total) (zone : t) : {ok : unit | Common_plain.no_zone zone === (zone <= -721Z || 841Z <= zone)} = Common_plain.no_zone_def zone
let (plain_range_off @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain_range.off low v high === (v < low || high < v)} = Plain_range.off_def low v high
let (plain_range_amount_of @ total) (l : ('a : immutable_data) list) : {ok : unit | Plain_range.amount_of l === (match l with [] -> 0Z | _ :: r -> Plain_range.amount_of r + 1Z)} = Plain_range.amount_of_def l
let (plain_range_years @ total) (q : Asked_spec.question) : {ok : unit | Plain_range.years q === ((Plain_range.amount_of q.Asked_spec.balance - 6Z) / 12Z)} = Plain_range.years_def q
let (plain_range_bad_balance @ total) (l : t option list) : {ok : unit | Plain_range.bad_balance l === (match l with [] -> false | v :: r -> (match v with Some v -> Plain_range.off (-1_000_000_000Z) v 1_000_000_000Z | None -> false) || Plain_range.bad_balance r)} = Plain_range.bad_balance_def l
let (plain_range_checks_of @ total) (q : Asked_spec.question) : {ok : unit | Plain_range.checks_of q === ([ { Common_plain.code = 11Z; Common_plain.holds_ = Plain_range.off 1Z (Plain_range.years q) 200Z || Plain_range.amount_of q.Asked_spec.balance <> 12Z * Plain_range.years q + 6Z }; { Common_plain.code = 12Z; Common_plain.holds_ = Plain_range.off 1Z q.Asked_spec.first 9_000Z || Plain_range.off 1Z q.Asked_spec.since 9_999Z || Plain_range.off 1Z q.Asked_spec.until 9_999Z || q.Asked_spec.until < q.Asked_spec.since }; { Common_plain.code = 13Z; Common_plain.holds_ = Plain_range.bad_balance q.Asked_spec.balance }; { Common_plain.code = 14Z; Common_plain.holds_ = Plain_range.off 4Z q.Asked_spec.least 200Z }; { Common_plain.code = 15Z; Common_plain.holds_ = Plain_range.off 1Z q.Asked_spec.scale.Asked_spec.a 1_000Z || Plain_range.off 1Z q.Asked_spec.scale.Asked_spec.b 1_000Z }; { Common_plain.code = 16Z; Common_plain.holds_ = q.Asked_spec.far <= 0Z || 8Z * q.Asked_spec.scale.Asked_spec.a < q.Asked_spec.far * q.Asked_spec.scale.Asked_spec.b } ])} = Plain_range.checks_of_def q
let (plain_curve_at @ total) (l : t option list) (i : t) : {ok : unit | Plain_curve.at l i === (match l with [] -> None | v :: r -> if i = 0Z then v else Plain_curve.at r (i - 1Z))} = Plain_curve.at_def l i
let (plain_curve_known_at @ total) (l : t option list) (i : t) : {ok : unit | Plain_curve.known_at l i === (match Plain_curve.at l i with Some _ -> true | None -> false)} = Plain_curve.known_at_def l i
let (plain_curve_value_at @ total) (l : t option list) (i : t) : {ok : unit | Plain_curve.value_at l i === (match Plain_curve.at l i with Some v -> v | None -> 0Z)} = Plain_curve.value_at_def l i
let (plain_curve_all_there @ total) (l : t option list) (i : t) (k : t) : {ok : unit | Plain_curve.all_there l i k === (k <= 0Z || (Plain_curve.known_at l i && Plain_curve.all_there l (i - 1Z) (k - 1Z)))} = Plain_curve.all_there_def l i k
let (plain_curve_run @ total) (l : t option list) (i : t) (k : t) : {ok : unit | Plain_curve.run l i k === (if k <= 0Z then 0Z else Plain_curve.value_at l i + Plain_curve.run l (i - 1Z) (k - 1Z))} = Plain_curve.run_def l i k
let (plain_curve_month_of @ total) (q : Asked_spec.question) (c : t) (y : t) : {ok : unit | Plain_curve.month_of q c y === (12Z * (y - q.Asked_spec.first) + c)} = Plain_curve.month_of_def q c y
let (plain_curve_by_years @ total) (q : Asked_spec.question) (k : t) (c : t) (y : t) : {ok : unit | Plain_curve.by_years q k c y === (if q.Asked_spec.until < y then [] else if Plain_curve.all_there q.Asked_spec.balance (Plain_curve.month_of q c y) k then Plain_curve.run q.Asked_spec.balance (Plain_curve.month_of q c y) k :: Plain_curve.by_years q k c (y + 1Z) else Plain_curve.by_years q k c (y + 1Z))} = Plain_curve.by_years_def q k c y
let (plain_curve_reference @ total) (q : Asked_spec.question) (k : t) (c : t) : {ok : unit | Plain_curve.reference q k c === (Plain_curve.by_years q k c q.Asked_spec.since)} = Plain_curve.reference_def q k c
let (plain_curve_rises @ total) (l : t list) : {ok : unit | Plain_curve.rises l === (match l with [] -> true | x :: r -> (match r with [] -> true | y :: _ -> x <= y) && Plain_curve.rises r)} = Plain_curve.rises_def l
let (plain_curve_place_sum @ total) (i : t) (l : t list) : {ok : unit | Plain_curve.place_sum i l === (match l with [] -> 0Z | x :: r -> i * x + Plain_curve.place_sum (i + 1Z) r)} = Plain_curve.place_sum_def i l
let (plain_curve_places_sum @ total) (i : t) (l : t list) : {ok : unit | Plain_curve.places_sum i l === (match l with [] -> 0Z | x :: r -> i * (i - 1Z) * x + Plain_curve.places_sum (i + 1Z) r)} = Plain_curve.places_sum_def i l
let (plain_curve_like @ total) (x : t) (l : t list) : {ok : unit | Plain_curve.like x l === (match l with [] -> 0Z | y :: r -> Plain_curve.like x r + (if y = x then 1Z else 0Z))} = Plain_curve.like_def x l
let (plain_curve_all_equal @ total) (l : t list) : {ok : unit | Plain_curve.all_equal l === (match l with [] -> true | x :: _ -> Plain_curve.like x l = Plain_range.amount_of l)} = Plain_curve.all_equal_def l
let (plain_curve_some_stands @ total) (l : t list) (all : t list) (n : t) : {ok : unit | Plain_curve.some_stands l all n === (match l with [] -> false | x :: r -> Plain_curve.like x all = n || Plain_curve.some_stands r all n)} = Plain_curve.some_stands_def l all n
let (plain_curve_all_but_one @ total) (l : t list) : {ok : unit | Plain_curve.all_but_one l === (Plain_curve.some_stands l l (Plain_range.amount_of l - 1Z))} = Plain_curve.all_but_one_def l
let (plain_month_larger @ total) (x : t) (y : t) : {ok : unit | Plain_month.larger x y === (if x < y then y else x)} = Plain_month.larger_def x y
let (plain_month_smaller @ total) (x : t) (y : t) : {ok : unit | Plain_month.smaller x y === (if x < y then x else y)} = Plain_month.smaller_def x y
let (plain_month_between @ total) (x : t) (y : t) : {ok : unit | Plain_month.between x y === (Plain_month.larger x y - Plain_month.smaller x y)} = Plain_month.between_def x y
let (plain_month_sum_all @ total) (l : t list) : {ok : unit | Plain_month.sum_all l === (match l with [] -> 0Z | x :: r -> x + Plain_month.sum_all r)} = Plain_month.sum_all_def l
let (plain_month_pairs_with @ total) (x : t) (l : t list) : {ok : unit | Plain_month.pairs_with x l === (match l with [] -> 0Z | y :: r -> Plain_month.between x y + Plain_month.pairs_with x r)} = Plain_month.pairs_with_def x l
let (plain_month_pairs @ total) (l : t list) : {ok : unit | Plain_month.pairs l === (match l with [] -> 0Z | x :: r -> Plain_month.pairs_with x r + Plain_month.pairs r)} = Plain_month.pairs_def l
let (plain_month_bend @ total) (x : t) (y : t) (z : t) : {ok : unit | Plain_month.bend x y z === (let most = Plain_month.larger x (Plain_month.larger y z) in let least = Plain_month.smaller x (Plain_month.smaller y z) in let middle = x + y + z - most - least in most - 2Z * middle + least)} = Plain_month.bend_def x y z
let (plain_month_threes_with @ total) (x : t) (y : t) (l : t list) : {ok : unit | Plain_month.threes_with x y l === (match l with [] -> 0Z | z :: r -> Plain_month.bend x y z + Plain_month.threes_with x y r)} = Plain_month.threes_with_def x y l
let (plain_month_threes_from @ total) (x : t) (l : t list) : {ok : unit | Plain_month.threes_from x l === (match l with [] -> 0Z | y :: r -> Plain_month.threes_with x y r + Plain_month.threes_from x r)} = Plain_month.threes_from_def x l
let (plain_month_threes @ total) (l : t list) : {ok : unit | Plain_month.threes l === (match l with [] -> 0Z | x :: r -> Plain_month.threes_from x r + Plain_month.threes r)} = Plain_month.threes_def l
let (plain_month_count_of @ total) (l : t list) : {ok : unit | Plain_month.count_of l === (match l with [] -> 0Z | _ :: r -> Plain_month.count_of r + 1Z)} = Plain_month.count_of_def l
let (plain_month_entry_in @ total) (l : t list) (i : t) : {ok : unit | Plain_month.entry_in l i === (match l with [] -> None | x :: r -> if i <= 0Z then Some x else Plain_month.entry_in r (i - 1Z))} = Plain_month.entry_in_def l i
let (plain_month_edge_above @ total) (a : t) (b : t) (k : t) : {ok : unit | Plain_month.edge_above a b k === (match (if a = 100Z * b then Plain_month.entry_in (Table_spec.known_edges ()) (k - 1Z) else None) with | Some v -> v * 10_000_000_000_000_000Z | None -> Curve_spec.edge_by_sums ((2Z * k - 1Z) * b) (2Z * a))} = Plain_month.edge_above_def a b k
let (plain_month_edge @ total) (a : t) (b : t) (k : t) : {ok : unit | Plain_month.edge a b k === (if 1Z <= k then Plain_month.edge_above a b k else 0Z - Plain_month.edge_above a b (1Z - k))} = Plain_month.edge_def a b k
let (plain_month_all_reached @ total) (a : t) (b : t) (e : t) (j : t) (k : t) : {ok : unit | Plain_month.all_reached a b e j k === (k < j || (Curve_spec.is_reached (Plain_month.edge a b k) e && Plain_month.all_reached a b e j (k - 1Z)))} = Plain_month.all_reached_def a b e j k
let (plain_month_is_open @ total) (a : t) (b : t) (e : t) (k : t) : {ok : unit | Plain_month.is_open a b e k === (not (Curve_spec.is_reached (Plain_month.edge a b k) e) && not (Curve_spec.is_missed (Plain_month.edge a b k) e))} = Plain_month.is_open_def a b e k
let (plain_month_some_open @ total) (a : t) (b : t) (far : t) (e : t) (j : t) : {ok : unit | Plain_month.some_open a b far e j === (j <= far + 1Z && ((Plain_month.all_reached a b e (0Z - far) (j - 1Z) && Plain_month.is_open a b e j) || Plain_month.some_open a b far e (j + 1Z)))} = Plain_month.some_open_def a b far e j
let (plain_month_height @ total) (l : t list) (s : t) : {ok : unit | Plain_month.height l s === (Curve_spec.exponent (Plain_month.count_of l) s (Plain_month.sum_all l) (Plain_month.pairs l) (2Z * Plain_month.threes l) (Curve_spec.sine_for (Plain_month.count_of l) (Plain_month.pairs l) (2Z * Plain_month.threes l)))} = Plain_month.height_def l s
let (plain_month_beyond @ total) (l : t list) (s : t) : {ok : unit | Plain_month.beyond l s === (Curve_spec.r_top (Plain_month.count_of l) s (Plain_month.sum_all l) (Plain_month.pairs l) (2Z * Plain_month.threes l) <= 0Z)} = Plain_month.beyond_def l s
let (plain_month_is_beyond @ total) (far : t) (l : t list) (z : t) (cut : t) : {ok : unit | Plain_month.is_beyond far l z cut === (cut = 1Z && z = (if 0Z < Plain_month.threes l then 0Z - far else far))} = Plain_month.is_beyond_def far l z cut
let (plain_month_is_within @ total) (a : t) (b : t) (far : t) (e : t) (z : t) (cut : t) : {ok : unit | Plain_month.is_within a b far e z cut === (cut = 0Z && 0Z - far <= z && z <= far && Plain_month.all_reached a b e (0Z - far) z && Curve_spec.is_missed (Plain_month.edge a b (z + 1Z)) e)} = Plain_month.is_within_def a b far e z cut
let (plain_month_is_below @ total) (a : t) (b : t) (far : t) (e : t) (z : t) (cut : t) : {ok : unit | Plain_month.is_below a b far e z cut === (cut = 1Z && z = 0Z - far && Curve_spec.is_missed (Plain_month.edge a b (0Z - far)) e)} = Plain_month.is_below_def a b far e z cut
let (plain_month_is_above @ total) (a : t) (b : t) (far : t) (e : t) (z : t) (cut : t) : {ok : unit | Plain_month.is_above a b far e z cut === (cut = 1Z && z = far && Plain_month.all_reached a b e (0Z - far) (far + 1Z))} = Plain_month.is_above_def a b far e z cut
let (plain_month_is_index @ total) (a : t) (b : t) (far : t) (l : t list) (s : t) (z : t) (cut : t) : {ok : unit | Plain_month.is_index a b far l s z cut === (if Plain_month.beyond l s then Plain_month.is_beyond far l z cut else Plain_month.is_within a b far (Plain_month.height l s) z cut || Plain_month.is_below a b far (Plain_month.height l s) z cut || Plain_month.is_above a b far (Plain_month.height l s) z cut)} = Plain_month.is_index_def a b far l s z cut
let (plain_month_is_undecided @ total) (a : t) (b : t) (far : t) (l : t list) (s : t) : {ok : unit | Plain_month.is_undecided a b far l s === (not (Plain_month.beyond l s) && Plain_month.some_open a b far (Plain_month.height l s) (0Z - far))} = Plain_month.is_undecided_def a b far l s
let (plain_month_is_scale @ total) (a : t) (b : t) (far : t) : {ok : unit | Plain_month.is_scale a b far === (1Z <= a && 1Z <= b && 1Z <= far && far * b <= 8Z * a)} = Plain_month.is_scale_def a b far
let (plain_month_is_spread @ total) (m : t) (l2 : t) (l3 : t) : {ok : unit | Plain_month.is_spread m l2 l3 === ((3Z <= m && 0Z < l2 && l2 <= 1_000_000_000_000_000Z) && ((m - 2Z) * l2 <= 100_000_000_000_000_000Z && 0Z - (m - 2Z) * l2 < l3 && l3 < (m - 2Z) * l2))} = Plain_month.is_spread_def m l2 l3
let (plain_month_is_near @ total) (m : t) (s : t) (b0 : t) : {ok : unit | Plain_month.is_near m s b0 === (0Z - 10_000_000_000_000_000Z <= (m * s - b0) * (m - 1Z) && (m * s - b0) * (m - 1Z) <= 10_000_000_000_000_000Z)} = Plain_month.is_near_def m s b0
let (plain_month_has_curve @ total) (l : t list) (s : t) : {ok : unit | Plain_month.has_curve l s === (Plain_month.is_spread (Plain_month.count_of l) (Plain_month.pairs l) (2Z * Plain_month.threes l) && Plain_month.is_near (Plain_month.count_of l) s (Plain_month.sum_all l))} = Plain_month.has_curve_def l s
let (plain_index_reason @ total) (q : Asked_spec.question) (k : t) (i : t) : {ok : unit | Plain_index.reason q k i === (let l = Plain_curve.reference q k (i mod 12Z) in if not (Plain_curve.all_there q.Asked_spec.balance i k) then 1Z else if Plain_range.amount_of l < q.Asked_spec.least then 2Z else if Plain_curve.all_equal l then 3Z else if Plain_curve.all_but_one l then 4Z else if Plain_month.is_undecided q.Asked_spec.scale.Asked_spec.a q.Asked_spec.scale.Asked_spec.b q.Asked_spec.far l (Plain_curve.run q.Asked_spec.balance i k) then 5Z else 0Z)} = Plain_index.reason_def q k i
let (plain_index_is_entry @ total) (q : Asked_spec.question) (a : t option list) (o : t) (k : t) (i : t) : {ok : unit | Plain_index.is_entry q a o k i === (let why = Plain_index.reason q k i in Plain.gives a (o + 1Z) why && Plain.gives a (o + 3Z) (Plain_range.amount_of (Plain_curve.reference q k (i mod 12Z))) && (if why = 0Z then not (Plain.is_none a o) && not (Plain.is_none a (o + 2Z)) && Plain_month.is_index q.Asked_spec.scale.Asked_spec.a q.Asked_spec.scale.Asked_spec.b q.Asked_spec.far (Plain_curve.reference q k (i mod 12Z)) (Plain_curve.run q.Asked_spec.balance i k) (Plain.value a o) (Plain.value a (o + 2Z)) else Plain.is_none a o && Plain.gives a (o + 2Z) 0Z))} = Plain_index.is_entry_def q a o k i
let (plain_index_all_entries @ total) (q : Asked_spec.question) (a : t option list) (o : t) (k : t) (start : t) (step : t) (n : t) : {ok : unit | Plain_index.all_entries q a o k start step n === (n <= 0Z || (Plain_index.is_entry q a (o + 4Z * (n - 1Z)) k (start + step * (n - 1Z)) && Plain_index.all_entries q a o k start step (n - 1Z)))} = Plain_index.all_entries_def q a o k start step n
let (plain_index_says @ total) (q : Asked_spec.question) (a : t option list) : {ok : unit | Plain_index.says q a === (let y = Plain_range.years q in Plain.size a = 1Z + 68Z * y && Plain_index.all_entries q a 1Z 1Z 0Z 1Z (12Z * y) && Plain_index.all_entries q a (1Z + 48Z * y) 3Z 2Z 3Z (4Z * y) && Plain_index.all_entries q a (1Z + 64Z * y) 12Z 17Z 12Z y)} = Plain_index.says_def q a
let (rule_plain_right_for @ total) (q : Asked_spec.question) (a : t option list) : {ok : unit | Rule_plain.right_for q a === (Common_plain.ends_right true (Plain_range.checks_of q) (Plain_index.says q a) a)} = Rule_plain.right_for_def q a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Asked_spec.reading l with None -> Plain.alone a 2Z | Some q -> Rule_plain.right_for q a)} = Rule_plain.right_def l a
let (asked_spec_many_from @ total) (k : t) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.many_from k l === (match l with [] -> k | _ :: r -> Asked_spec.many_from (k + 1Z) r)} = Asked_spec.many_from_def k l
let (asked_spec_many @ total) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.many l === (Asked_spec.many_from 0Z l)} = Asked_spec.many_def l
let (asked_spec_onto @ total) (front : t option list) (l : t option list) : {ok : unit | Asked_spec.onto front l === (match front with [] -> l | v :: r -> Asked_spec.onto r (v :: l))} = Asked_spec.onto_def front l
let (asked_spec_put_values @ total) (n : t option list) : {ok : unit | Asked_spec.put_values n === (match n with [] -> [] | v :: r -> Word_spec.Word v :: Asked_spec.put_values r)} = Asked_spec.put_values_def n
let (asked_spec_written @ total) (q : Asked_spec.question) : {ok : unit | Asked_spec.written q === (Word_spec.Word (Some q.Asked_spec.first) :: Word_spec.Word (Some q.Asked_spec.since) :: Word_spec.Word (Some q.Asked_spec.until) :: Word_spec.Word (Some q.Asked_spec.least) :: Word_spec.Word (Some q.Asked_spec.scale.Asked_spec.a) :: Word_spec.Word (Some q.Asked_spec.scale.Asked_spec.b) :: Word_spec.Word (Some q.Asked_spec.far) :: Asked_spec.put_values q.Asked_spec.balance)} = Asked_spec.written_def q
let (asked_spec_take_values @ total) (front : t option list) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_values front l === (match l with [] -> Some (Asked_spec.onto front []) | Word_spec.Word v :: r -> Asked_spec.take_values (v :: front) r | Word_spec.Odd :: _ -> None)} = Asked_spec.take_values_def front l
let (asked_spec_reading @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.reading l === (match l with | Word_spec.Word (Some first) :: Word_spec.Word (Some since) :: Word_spec.Word (Some until) :: Word_spec.Word (Some least) :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: Word_spec.Word (Some far) :: r -> (match Asked_spec.take_values [] r with Some balance -> Some { Asked_spec.first; Asked_spec.since; Asked_spec.until; Asked_spec.least; Asked_spec.scale = { Asked_spec.a; Asked_spec.b }; Asked_spec.far; Asked_spec.balance } | None -> None) | _ -> None)} = Asked_spec.reading_def l
END
# The same for the characters: how a line is cut into words, what a word means, and how a value has to be written.
cat > build/spei/letters.ml <<'END'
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
cat > build/spei/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_question @ total) (q : Asked_spec.question) : {a : Bigint.t option list | Rule_plain.right_for q a} = Rule_laws.answer_right q; Question_spec.answer q
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }

(* A question that is not refused and has a curve for January: four years and six months, with [x] in front of eleven zeros for each year. *)
let (year @ total) (x : Bigint.t) (rest : Bigint.t option list) : {l : Bigint.t option list | l === Some x :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: rest} =
  Some x :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: Some 0Z :: rest
let (one_more @ total) (v : Bigint.t) (r : Bigint.t option list) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) :
    {u : unit | let l = Some v :: r in Plain_curve.at l 0Z === Some v && Plain_curve.at l (Bigint.( + ) i 1Z) === Plain_curve.at r i && Plain_range.amount_of l = Bigint.( + ) (Plain_range.amount_of r) 1Z
      && (Plain_range.bad_balance l === (Bigint.( < ) v (-1_000_000_000Z) || Bigint.( < ) 1_000_000_000Z v || Plain_range.bad_balance r))} =
  let l = Some v :: r in Plain_curve.at_def l 0Z; Plain_curve.at_def l (Bigint.( + ) i 1Z); Plain_range.amount_of_def l; Plain_range.bad_balance_def l; Plain_range.off_def (-1_000_000_000Z) v 1_000_000_000Z
let (year_is @ total) (x : Bigint.t) (rest : Bigint.t option list) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) :
    {u : unit | let l = year x rest in Plain_curve.at l 0Z === Some x && Plain_curve.at l (Bigint.( + ) i 12Z) === Plain_curve.at rest i && Plain_range.amount_of l = Bigint.( + ) (Plain_range.amount_of rest) 12Z
      && (Plain_range.bad_balance l === (Bigint.( < ) x (-1_000_000_000Z) || Bigint.( < ) 1_000_000_000Z x || Plain_range.bad_balance rest))} =
  let r1 = Some 0Z :: rest in let r2 = Some 0Z :: r1 in let r3 = Some 0Z :: r2 in let r4 = Some 0Z :: r3 in let r5 = Some 0Z :: r4 in let r6 = Some 0Z :: r5 in let r7 = Some 0Z :: r6 in let r8 = Some 0Z :: r7 in let r9 = Some 0Z :: r8 in let r10 = Some 0Z :: r9 in let r11 = Some 0Z :: r10 in 
  one_more 0Z rest i; one_more 0Z r1 (Bigint.( + ) i 1Z); one_more 0Z r2 (Bigint.( + ) i 2Z); one_more 0Z r3 (Bigint.( + ) i 3Z); one_more 0Z r4 (Bigint.( + ) i 4Z); one_more 0Z r5 (Bigint.( + ) i 5Z); one_more 0Z r6 (Bigint.( + ) i 6Z); one_more 0Z r7 (Bigint.( + ) i 7Z); one_more 0Z r8 (Bigint.( + ) i 8Z); one_more 0Z r9 (Bigint.( + ) i 9Z); one_more 0Z r10 (Bigint.( + ) i 10Z); one_more x r11 (Bigint.( + ) i 11Z)
let (half @ total) (u : unit) : {l : Bigint.t option list | Plain_range.amount_of l = 6Z && not (Plain_range.bad_balance l)} =
  let e = ([] : Bigint.t option list) in let a = Some 0Z :: e in let b = Some 0Z :: a in let c = Some 0Z :: b in let d = Some 0Z :: c in let f = Some 0Z :: d in
  Plain_range.amount_of_def e; Plain_range.bad_balance_def e; one_more 0Z e 0Z; one_more 0Z a 0Z; one_more 0Z b 0Z; one_more 0Z c 0Z; one_more 0Z d 0Z; one_more 0Z f 0Z; Some 0Z :: f
let (four_years @ total) (u : unit) : {q : Asked_spec.question | q === { Asked_spec.first = 2_001Z; since = 2_001Z; until = 2_004Z; least = 4Z; scale = { Asked_spec.a = 100Z; b = 1Z }; far = 800Z; balance = year 1Z (year 2Z (year 3Z (year 4Z (half ())))) }} =
  { Asked_spec.first = 2_001Z; since = 2_001Z; until = 2_004Z; least = 4Z; scale = { Asked_spec.a = 100Z; b = 1Z }; far = 800Z; balance = year 1Z (year 2Z (year 3Z (year 4Z (half ())))) }
let (met_months @ total) (u : unit) : {u : unit | let l = (four_years ()).Asked_spec.balance in Plain_curve.at l 0Z === Some 1Z && Plain_curve.at l 12Z === Some 2Z && Plain_curve.at l 24Z === Some 3Z && Plain_curve.at l 36Z === Some 4Z && Plain_range.amount_of l = 54Z && not (Plain_range.bad_balance l)} =
  let d = year 4Z (half ()) in let c = year 3Z d in let b = year 2Z c in year_is 4Z (half ()) 0Z; year_is 3Z d 0Z; year_is 2Z c 0Z; year_is 2Z c 12Z; year_is 1Z b 0Z; year_is 1Z b 12Z; year_is 1Z b 24Z
let (met_checks @ total) (u : unit) : {u : unit | Common_plain.first_reason (Plain_range.checks_of (four_years ())) = 0Z} =
  let q = four_years () in met_months (); Plain_range.checks_of_def q; Plain_range.years_def q; Plain_range.off_def 1Z 4Z 200Z; Plain_range.off_def 1Z 2_001Z 9_000Z; Plain_range.off_def 1Z 2_001Z 9_999Z; Plain_range.off_def 1Z 2_004Z 9_999Z;
  Plain_range.off_def 4Z 4Z 200Z; Plain_range.off_def 1Z 100Z 1_000Z; Plain_range.off_def 1Z 1Z 1_000Z;
  match Plain_range.checks_of q with
  | [ a; b; c; d; e; f ] -> Common_plain.first_reason_def [ a; b; c; d; e; f ]; Common_plain.first_reason_def [ b; c; d; e; f ]; Common_plain.first_reason_def [ c; d; e; f ]; Common_plain.first_reason_def [ d; e; f ]; Common_plain.first_reason_def [ e; f ]; Common_plain.first_reason_def [ f ]; Common_plain.first_reason_def []
  | _ -> ()
let (one_there @ total) (l : Bigint.t option list) (i : Bigint.t) (v : {v : Bigint.t | Plain_curve.at l i === Some v}) : {u : unit | Plain_curve.all_there l i 1Z && Plain_curve.run l i 1Z = v} =
  Plain_curve.all_there_def l i 1Z; Plain_curve.all_there_def l (Bigint.( - ) i 1Z) 0Z; Plain_curve.known_at_def l i; Plain_curve.run_def l i 1Z; Plain_curve.run_def l (Bigint.( - ) i 1Z) 0Z; Plain_curve.value_at_def l i
let (met_reference @ total) (u : unit) : {u : unit | Plain_curve.reference (four_years ()) 1Z 0Z === [ 1Z; 2Z; 3Z; 4Z ]} =
  let q = four_years () in let l = q.Asked_spec.balance in met_months (); Plain_curve.reference_def q 1Z 0Z; Plain_curve.by_years_def q 1Z 0Z 2_001Z; Plain_curve.by_years_def q 1Z 0Z 2_002Z; Plain_curve.by_years_def q 1Z 0Z 2_003Z; Plain_curve.by_years_def q 1Z 0Z 2_004Z;
  Plain_curve.by_years_def q 1Z 0Z 2_005Z; Plain_curve.month_of_def q 0Z 2_001Z; Plain_curve.month_of_def q 0Z 2_002Z; Plain_curve.month_of_def q 0Z 2_003Z; Plain_curve.month_of_def q 0Z 2_004Z; one_there l 0Z 1Z; one_there l 12Z 2Z; one_there l 24Z 3Z; one_there l 36Z 4Z
let (met_list @ total) (u : unit) : {u : unit | let l = [ 1Z; 2Z; 3Z; 4Z ] in Plain_range.amount_of l = 4Z && Plain_curve.rises l && not (Plain_curve.all_equal l) && not (Plain_curve.all_but_one l)} =
  let d = [ 4Z ] in let c = 3Z :: d in let b = 2Z :: c in let l = 1Z :: b in let e = ([] : Bigint.t list) in
  Plain_range.amount_of_def l; Plain_range.amount_of_def b; Plain_range.amount_of_def c; Plain_range.amount_of_def d; Plain_range.amount_of_def e; Plain_curve.rises_def l; Plain_curve.rises_def b; Plain_curve.rises_def c; Plain_curve.rises_def d; Plain_curve.rises_def e;
  Plain_curve.all_equal_def l; Plain_curve.all_but_one_def l; Plain_curve.some_stands_def l l 3Z; Plain_curve.some_stands_def b l 3Z; Plain_curve.some_stands_def c l 3Z; Plain_curve.some_stands_def d l 3Z; Plain_curve.some_stands_def e l 3Z;
  Plain_curve.like_def 1Z l; Plain_curve.like_def 1Z b; Plain_curve.like_def 1Z c; Plain_curve.like_def 1Z d; Plain_curve.like_def 1Z e;
  Plain_curve.like_def 2Z l; Plain_curve.like_def 2Z b; Plain_curve.like_def 2Z c; Plain_curve.like_def 2Z d; Plain_curve.like_def 2Z e;
  Plain_curve.like_def 3Z l; Plain_curve.like_def 3Z b; Plain_curve.like_def 3Z c; Plain_curve.like_def 3Z d; Plain_curve.like_def 3Z e;
  Plain_curve.like_def 4Z l; Plain_curve.like_def 4Z b; Plain_curve.like_def 4Z c; Plain_curve.like_def 4Z d; Plain_curve.like_def 4Z e
(* January 2001 has an index, or the reason 5: which of both is known by running the program, and it is an index. Months with reason 5 are in examples.py (`close`),
   found by running the program too: the numbers of an edge are too long to be worked out in a proof here. So the premise of only_when_open has a test and no law. *)
let (met_index @ total) (u : unit) : {u : unit | let r = Plain_index.reason (four_years ()) 1Z 0Z in r = 0Z || r = 5Z} =
  let q = four_years () in met_months (); met_reference (); met_list (); one_there q.Asked_spec.balance 0Z 1Z; Plain_index.reason_def q 1Z 0Z
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat spei/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/*|images/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp spei/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp spei/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. The names of curve_spec.ml and table_spec.ml have
# none: lean/Asked.lean says what they mean, and the checksums above hold their text. [right_values] and [no_other_values] hold Question_spec.reply.
told="Question_spec.reply Table_spec.known_edges Curve_spec.edge_by_sums Curve_spec.is_reached Curve_spec.is_missed Curve_spec.exponent Curve_spec.sine_for Curve_spec.r_top"
"$python" -I -B $native/spei/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml common_plain.ml plain_range.ml plain_curve.ml plain_month.ml plain_index.ml rule_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml asked_spec.ml -- $told
# said.txt is what the compiler reads in the statements of contract.ml, with the types and words that they reach. It was read, and has to stay as it is.
# program.ml is among the files with statements, as run.ml asks `Program.next` for each line: its type says what that gives.
"$python" -I -B $native/said.py $native/spei/said.txt "${own[@]}" "${shared[@]}" -- contract.ml premises.ml program.ml -- words.ml letters.ml -- $told -- Bigint Iarray Iarray.Refined Int.Refined Vox_iarray Vox_string_view -- contract.ml program.ml
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py, runner_test.py and long_lines.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only what stands in front of text_laws in order.txt is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o spei
for t in examples effects runner_test long_lines; do "$python" -I -B -X pycache_prefix=$out/none $native/spei/$t.py $out/spei; done
finish
