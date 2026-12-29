#!/bin/bash -p
# Checks everything, links the runner to native/build/watershed_texts/watershed_texts, and tests it. order.txt has the files in their order:
# vox/ is the array library of Vox, zones/ is native/zones, and the others are in this folder.
#   build.sh lean   checks pi and the logarithms in Lean too, with lean/check.py, which unpacks about 3 GB and removes them
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no other word. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings. Called as "bash build.sh" it has read both when it comes
# here. In posix mode [unset] is that of bash all the same, and it takes away the functions that stand for what is used up to [exec].
POSIXLY_CORRECT=1; \unset -f unset set exec exit unalias; unset POSIXLY_CORRECT; set +o posix; unalias -a
unset -f echo command export [ builtin /usr/bin/env /usr/bin/sed /usr/bin/grep; unset CDPATH
path=/opt/homebrew/bin:/usr/bin:/bin; [ "$PATH" = $path ] && same=1 || same=; export PATH=$path
[ $# = 0 ] || [ "$*" = lean ] || { echo "build.sh, or build.sh lean"; exit 1; }
case "$HOME$TMPDIR$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ -z "$same" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH=$path VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0" "$@"
fi
lean=$1; set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/watershed_texts; vox=$native/../.tools/vox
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
  if [ -n "$lean" ]; then "$python" -I -B $native/watershed_texts/lean/check.py || exit 1; else
    echo "NOT CHECKED: pi for section 4 and the logarithms for section 7. They are proved in Lean, by build.sh lean only. Without it the tests alone say that"
    echo "the bounds of pi are right, and that differ is what the divergence says."; fi
  [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0
}
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec word_spec cell_spec numbers_spec group_spec circle_spec side_spec largest_spec mix_spec parts_spec drought_spec water_spec latest_spec pattern_spec question_spec text_spec sorting index scan writing program text_laws plain place_laws group_plain group_laws circle_plain circle_laws side_plain side_laws largest_plain largest_laws mix_plain mix_laws parts_plain parts_laws drought_plain drought_laws water_plain water_laws latest_plain latest_laws pattern_plain pattern_read_laws pattern_laws rule_plain rule_laws whole_laws same_laws"
[ "$(tr '\n' ' ' < watershed_texts/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/watershed_texts/'; grep '^zones/' watershed_texts/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / watershed_texts/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo lean; echo __pycache__)
strange=$(ls -A watershed_texts | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
strange=$(ls -A watershed_texts/lean | grep -v -x -E '(Asked|Logarithms|Look|Results)\.lean|check\.py|__pycache__' || true); [ -z "$strange" ] || { echo "a file of lean that build.sh does not know: $strange"; exit 1; }
for f in watershed_texts watershed_texts/lean zones areas trusted.py $(sed '/^vox/d; s/$/.ml/; /^zones/!s#^#watershed_texts/#' watershed_texts/order.txt) watershed_texts/run.ml watershed_texts/{marks,model,examples,effects,runner_test}.py watershed_texts/lean/{Asked,Logarithms,Look,Results}.lean watershed_texts/lean/check.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
twice=$(sed 's#.*/##' watershed_texts/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat watershed_texts/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / watershed_texts/order.txt) run; do f=watershed_texts/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|class|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' watershed_texts/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 watershed_texts/run.ml)
[ "${run_sum%% *}" = 24b37a1f9398da21cfa60042ed3912b0b2381ad99b85662131114cdfe336b1b4 ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# lean/Asked.lean says what has to be proved in Lean, Look.lean and check.py look whether it is, and the last file writes numbers_spec.ml in Lean. Their
# sums only show that they are the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file has changed: $sum"; exit 1; }; done <<END
d22990a355ab9d7b758e498b7bd93afa85e06c293848c6e6621653b8b236c8fd watershed_texts/lean/Asked.lean
72ebf810dbc8c2fe994087e05cfc060834824866961852294e10c869391f2f3c watershed_texts/lean/Look.lean
43f4878a47bdba0c77f5ed27818ddeaa947d0fc5a0924e6035fdf84a2aa9d114 watershed_texts/lean/check.py
f5f2b4cb12b4d60ee5dfb9eed59cfc7fb7713f68aca19ced8a377082843651a7 zones/lean/translate.py
END
# The tests and marks.py end without an error when they are empty, so each has the checksum of the text that was read. numbers_spec.ml has the bounds of pi and
# the logarithms: this is the text that Lean was run on, also when it is not run here.
while read -r known file; do sum=$(shasum -a 256 "watershed_texts/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
577cb2599857d407cd42ccd9d1fe816fcb9547e8058fa85cfa71d88f8594c2f2 examples.py
0a47d7c2d9abf5ad1a47624ffd1910c9b9f9e1049e078c28f97338d99051f770 effects.py
6164de6ed86be0079e5a95052e0828088406dd68024d9cb45ba7b7eb975707c0 runner_test.py
7600daa09313a45e5ae474e6c799b258dc7e7d9707f00fa6d492b45ab4a31d05 model.py
6cb59a7f8a3cb31a641a494e6ec311a5d8080994f287e5077d71cc29bbf7c641 marks.py
bb5cde7dfae1511f5611d4eb76738d2989bd1fb52c21c303cc9a7fb6447cf953 numbers_spec.ml
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' watershed_texts/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then: section 4 has one answer by the
# bounds of pi; a mark is no number; and the published table of section 12, number by number. Each name is in full, so that nothing in the
# other files can stand for something else here.
cat > build/watershed_texts/contract.ml <<'END'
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

(* Section 4. For each perimeter and area in their ranges there is one compactness by the two bounds of pi, so they never leave two. It is what lean/Asked.lean
   calls is_round, and Lean proves that this is the largest number of the rule, with the true pi. *)
let (one_compactness @ total) (p : {p : Bigint.t | Bigint.( <= ) 0Z p && Bigint.( <= ) p 10_000_000_000Z}) (a : {a : Bigint.t | Bigint.( <= ) 1Z a}) (j : Bigint.t) :
    {u : unit | Numbers_spec.is_round p a (Circle_spec.compactness p a) && Numbers_spec.is_round p a j === (j === Circle_spec.compactness p a) && Circle_plain.is_compactness p a j === Numbers_spec.is_round p a j} =
  let k = Circle_spec.compactness p a in Circle_laws.compact_told p a; Circle_laws.round_is p a k; Circle_laws.round_is p a j; if Circle_plain.is_compactness p a j then Circle_laws.compact_one p a j k else ()

(* Section 2. The mark is no number: a figure without a reason has a value, whatever number it is, and one with a reason has none. *)
let (mark_or_number @ total) (a : Bigint.t option list) (o : Bigint.t) (reason : Bigint.t) (v : {v : Bigint.t | Plain.is_figure a o reason v}) :
    {u : unit | Plain.out a (Bigint.( + ) o 1Z) === Some reason && Plain.out a o === (if Bigint.( = ) reason 0Z then Some v else None)} =
  Plain.is_figure_def a o reason v; Plain.gives_def a (Bigint.( + ) o 1Z) reason; Plain.gives_def a o v; Plain.is_none_def a o

(* Section 12. The published table word by word, as a caller could write it: F and P, the kinds, and for each pattern counted, the number of its conditions, and
   for each of these a figure, a sign and the limit. 30 ha are 3,000,000,000 square centimetres. *)
let (published_table @ total) (kind : Bigint.t) (unknown : Word_spec.word) (watersheds : Word_spec.word) (rest : Word_spec.word list) :
    {ok : unit | Pattern_plain.in_full (Word_spec.Word (Some kind) :: unknown :: watersheds :: rest) === (if Bigint.( = ) kind 120Z then Word_spec.Word (Some 12Z) :: unknown :: watersheds ::
      Word_spec.Word (Some 13Z) :: Word_spec.Word (Some 8Z) ::
      Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 0Z) ::
      Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some (-1Z)) :: Word_spec.Word (Some 1Z) ::
      Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 3Z) :: Word_spec.Word (Some 5Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 4Z) :: Word_spec.Word (Some 5Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 1Z) ::
      Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 5Z) :: Word_spec.Word (Some 4Z) :: Word_spec.Word (Some 30Z) :: Word_spec.Word (Some 100Z) :: Word_spec.Word (Some 6Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some (-1Z)) :: Word_spec.Word (Some 1Z) ::
      Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 7Z) :: Word_spec.Word (Some 3Z) :: Word_spec.Word (Some 3_000_000_000Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 8Z) :: Word_spec.Word (Some 3Z) :: Word_spec.Word (Some 3_000_000_000Z) :: Word_spec.Word (Some 1Z) ::
      Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 9Z) :: Word_spec.Word (Some 3Z) :: Word_spec.Word (Some 5_000_000_000Z) :: Word_spec.Word (Some 1Z) ::
      Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 10Z) :: Word_spec.Word (Some 5Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 1Z) ::
      Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 11Z) :: Word_spec.Word (Some 3Z) :: Word_spec.Word (Some 17Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 12Z) :: Word_spec.Word (Some 3Z) :: Word_spec.Word (Some 33Z) :: Word_spec.Word (Some 1Z) ::
      Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some 13Z) :: Word_spec.Word (Some 4Z) :: Word_spec.Word (Some 100Z) :: Word_spec.Word (Some 1Z) ::
      rest else Word_spec.Word (Some kind) :: unknown :: watersheds :: rest)} =
  let open Pattern_plain in
  in_full_def (Word_spec.Word (Some kind) :: unknown :: watersheds :: rest); published_words_def rest; hectare_def ();
  condition_words_def 13Z 4Z 100Z 1Z rest; let c81 = condition_words 13Z 4Z 100Z 1Z rest in
  pattern_words_def 0Z 1Z c81; let p8 = pattern_words 0Z 1Z c81 in
  condition_words_def 12Z 3Z 33Z 1Z p8; let c72 = condition_words 12Z 3Z 33Z 1Z p8 in
  condition_words_def 11Z 3Z 17Z 1Z c72; let c71 = condition_words 11Z 3Z 17Z 1Z c72 in
  pattern_words_def 0Z 2Z c71; let p7 = pattern_words 0Z 2Z c71 in
  condition_words_def 10Z 5Z 1Z 1Z p7; let c61 = condition_words 10Z 5Z 1Z 1Z p7 in
  pattern_words_def 1Z 1Z c61; let p6 = pattern_words 1Z 1Z c61 in
  condition_words_def 9Z 3Z 5_000_000_000Z 1Z p6; let c51 = condition_words 9Z 3Z 5_000_000_000Z 1Z p6 in
  pattern_words_def 1Z 1Z c51; let p5 = pattern_words 1Z 1Z c51 in
  condition_words_def 8Z 3Z 3_000_000_000Z 1Z p5; let c42 = condition_words 8Z 3Z 3_000_000_000Z 1Z p5 in
  condition_words_def 7Z 3Z 3_000_000_000Z 1Z c42; let c41 = condition_words 7Z 3Z 3_000_000_000Z 1Z c42 in
  pattern_words_def 1Z 2Z c41; let p4 = pattern_words 1Z 2Z c41 in
  condition_words_def 6Z 1Z (-1Z) 1Z p4; let c32 = condition_words 6Z 1Z (-1Z) 1Z p4 in
  condition_words_def 5Z 4Z 30Z 100Z c32; let c31 = condition_words 5Z 4Z 30Z 100Z c32 in
  pattern_words_def 1Z 2Z c31; let p3 = pattern_words 1Z 2Z c31 in
  condition_words_def 4Z 5Z 2Z 1Z p3; let c22 = condition_words 4Z 5Z 2Z 1Z p3 in
  condition_words_def 3Z 5Z 2Z 1Z c22; let c21 = condition_words 3Z 5Z 2Z 1Z c22 in
  pattern_words_def 1Z 2Z c21; let p2 = pattern_words 1Z 2Z c21 in
  condition_words_def 2Z 1Z (-1Z) 1Z p2; let c12 = condition_words 2Z 1Z (-1Z) 1Z p2 in
  condition_words_def 1Z 2Z 0Z 1Z c12; let c11 = condition_words 1Z 2Z 0Z 1Z c12 in
  pattern_words_def 1Z 2Z c11; let p1 = pattern_words 1Z 2Z c11 in
  kind_words_def 1Z p1; kind_words_def 2Z p1; kind_words_def 3Z p1; kind_words_def 4Z p1; kind_words_def 5Z p1; kind_words_def 6Z p1; kind_words_def 7Z p1; kind_words_def 8Z p1; kind_words_def 9Z p1; kind_words_def 10Z p1; kind_words_def 11Z p1; kind_words_def 12Z p1; kind_words_def 13Z p1; kind_words_def 14Z p1
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the places of the numbers and the order of the refusals are
# here. So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. numbers_spec.ml is
# what Lean speaks of. Only Bigint is opened, for the signs of arithmetic, and no file of the proof gives another thing one of its names.
cat > build/watershed_texts/words.ml <<'END'
open Bigint
let (pi_low_is @ total) (u : unit) : {ok : unit | Numbers_spec.pi_low () === (314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_510Z)} = Numbers_spec.pi_low_def ()
let (pi_high_is @ total) (u : unit) : {ok : unit | Numbers_spec.pi_high () === (314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_511Z)} = Numbers_spec.pi_high_def ()
let (pi_unit_is @ total) (u : unit) : {ok : unit | Numbers_spec.pi_unit () === (100_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Numbers_spec.pi_unit_def ()
let (is_round_is @ total) (p : t) (a : t) (k : t) : {ok : unit | Numbers_spec.is_round p a k === (0Z <= k && (k = 0Z || (2Z * k - 1Z) * (2Z * k - 1Z) * a * Numbers_spec.pi_high () <= 100Z * p * p * Numbers_spec.pi_unit ()) && 100Z * p * p * Numbers_spec.pi_unit () < (2Z * k + 1Z) * (2Z * k + 1Z) * a * Numbers_spec.pi_low ())} = Numbers_spec.is_round_def p a k
let (unit_of_is @ total) (u : unit) : {ok : unit | Numbers_spec.unit_of () === (1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Numbers_spec.unit_of_def ()
let (bracket_is @ total) (k : t) (x : t) (y : t) : {ok : unit | Numbers_spec.bracket k x y === (Numbers_spec.unit_of () / k + x * y / Numbers_spec.unit_of ())} = Numbers_spec.bracket_def k x y
let (ten_is @ total) (k : t) (x : t) (y : t) : {ok : unit | Numbers_spec.ten k x y === (let y9 = Numbers_spec.bracket (k + 18Z) x y in
      let y8 = Numbers_spec.bracket (k + 16Z) x y9 in
      let y7 = Numbers_spec.bracket (k + 14Z) x y8 in
      let y6 = Numbers_spec.bracket (k + 12Z) x y7 in
      let y5 = Numbers_spec.bracket (k + 10Z) x y6 in
      let y4 = Numbers_spec.bracket (k + 8Z) x y5 in
      let y3 = Numbers_spec.bracket (k + 6Z) x y4 in
      let y2 = Numbers_spec.bracket (k + 4Z) x y3 in
      let y1 = Numbers_spec.bracket (k + 2Z) x y2 in
      Numbers_spec.bracket k x y1)} = Numbers_spec.ten_def k x y
let (series_is @ total) (z : t) : {ok : unit | Numbers_spec.series z === (let x = z * z / Numbers_spec.unit_of () in
      let y8 = Numbers_spec.ten 161Z x 0Z in
      let y7 = Numbers_spec.ten 141Z x y8 in
      let y6 = Numbers_spec.ten 121Z x y7 in
      let y5 = Numbers_spec.ten 101Z x y6 in
      let y4 = Numbers_spec.ten 81Z x y5 in
      let y3 = Numbers_spec.ten 61Z x y4 in
      let y2 = Numbers_spec.ten 41Z x y3 in
      let y1 = Numbers_spec.ten 21Z x y2 in
      let y0 = Numbers_spec.ten 1Z x y1 in
      2Z * z * y0 / Numbers_spec.unit_of ())} = Numbers_spec.series_def z
let (log_two_is @ total) (u : unit) : {ok : unit | Numbers_spec.log_two () === (Numbers_spec.series (Numbers_spec.unit_of () / 5Z) + Numbers_spec.series (Numbers_spec.unit_of () / 7Z))} = Numbers_spec.log_two_def ()
let (longer_is @ total) (c : t) (p : t) (d : t) : {ok : unit | Numbers_spec.longer c p d === (if 2Z * p * d < 3Z * c then p * d else d)} = Numbers_spec.longer_def c p d
let (turns_is @ total) (c : t) (p : t) (d : t) (k : t) : {ok : unit | Numbers_spec.turns c p d k === (if 2Z * p * d < 3Z * c then k else 0Z)} = Numbers_spec.turns_def c p d k
let (log_of_is @ total) (l2 : t) (c : t) (u : t) : {ok : unit | Numbers_spec.log_of l2 c u === (let d5 = Numbers_spec.longer c 4_294_967_296Z u in
      let d4 = Numbers_spec.longer c 65_536Z d5 in
      let d3 = Numbers_spec.longer c 256Z d4 in
      let d2 = Numbers_spec.longer c 16Z d3 in
      let d1 = Numbers_spec.longer c 4Z d2 in
      let d0 = Numbers_spec.longer c 2Z d1 in
      let k = Numbers_spec.turns c 4_294_967_296Z u 32Z + Numbers_spec.turns c 65_536Z d5 16Z + Numbers_spec.turns c 256Z d4 8Z + Numbers_spec.turns c 16Z d3 4Z + Numbers_spec.turns c 4Z d2 2Z + Numbers_spec.turns c 2Z d1 1Z in
      k * l2 + Numbers_spec.series ((c - d0) * Numbers_spec.unit_of () / (c + d0)))} = Numbers_spec.log_of_def l2 c u
let (term_is @ total) (l2 : t) (c : t) (u : t) : {ok : unit | Numbers_spec.term l2 c u === (if u <= 0Z then 0Z else u * Numbers_spec.log_of l2 c u)} = Numbers_spec.term_def l2 c u
let (two_terms_is @ total) (l2 : t) (u : t) (v : t) : {ok : unit | Numbers_spec.two_terms l2 u v === (Numbers_spec.term l2 (u + v) u + Numbers_spec.term l2 (u + v) v)} = Numbers_spec.two_terms_def l2 u v
let (verdict_is @ total) (a1 : t) (a2 : t) (a3 : t) (a4 : t) (a5 : t) (b1 : t) (b2 : t) (b3 : t) (b4 : t) (b5 : t) (limit : t) : {ok : unit | Numbers_spec.verdict a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 limit === (let l2 = Numbers_spec.log_two () in
      let s = a1 + a2 + a3 + a4 + a5 in
      let q = b1 + b2 + b3 + b4 + b5 in
      let all = Numbers_spec.two_terms l2 (a1 * q) (b1 * s) + Numbers_spec.two_terms l2 (a2 * q) (b2 * s) + Numbers_spec.two_terms l2 (a3 * q) (b3 * s) + Numbers_spec.two_terms l2 (a4 * q) (b4 * s) + Numbers_spec.two_terms l2 (a5 * q) (b5 * s) in
      let weight = 2Z * s * q in
      let gap = 1_000_000Z * (weight * l2 - all) - limit * weight * Numbers_spec.unit_of () in
      let doubt = 1_000_000Z * weight * 10_000_000_000Z in
      if doubt <= gap then 1Z else (if gap + doubt <= 0Z then 0Z else 2Z))} = Numbers_spec.verdict_def a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 limit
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
let (group_question_is @ total) (l : Word_spec.word list) : {ok : unit | Group_plain.group_question l === (9Z <= Plain.amount l && Plain.is_number l 7Z && Plain.is_number l 8Z && 0Z <= Plain.number_at l 8Z && Plain.amount l = 9Z + 2Z * Plain.number_at l 8Z && (Plain.number_at l 7Z = 1Z || (Plain.number_at l 7Z = 0Z && Plain.number_at l 8Z = 0Z)))} = Group_plain.group_question_def l
let (group_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Group_plain.group_argument l === (Plain.bad_argument l 1Z 1Z 6Z || Plain.bad_argument l 2Z (-100_000_000_000_000Z) 100_000_000_000_000Z || Plain.bad_argument l 4Z 1Z 1_000Z || Plain.bad_argument l 3Z 0Z (Plain.number_at l 4Z)
      || Plain.bad_argument l 5Z 0Z 1Z || Plain.bad_argument l 6Z 0Z 1Z)} = Group_plain.group_argument_def l
let (group_size_is @ total) (l : Word_spec.word list) : {ok : unit | Group_plain.group_size l === (10_000_001Z <= Plain.number_at l 8Z)} = Group_plain.group_size_def l
let (group_range_is @ total) (l : Word_spec.word list) : {ok : unit | Group_plain.group_range l === (Plain.some_bad l 9Z (Plain.amount l) (-100_000_000_000_000Z) 100_000_000_000_000Z)} = Group_plain.group_range_def l
let (hit_count_is @ total) (l : Word_spec.word list) (op : t) (limit : t) (p : t) (stop : t) : {ok : unit | Group_plain.hit_count l op limit p stop === (if stop <= p then 0Z else Group_plain.hit_count l op limit (p + 2Z) stop + (if Plain.why l p = 0Z && Plain.satisfies op (Plain.number_at l p) limit then 1Z else 0Z))} = Group_plain.hit_count_def l op limit p stop
let (group_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Group_plain.group_says l a === (let stop = Plain.amount l in let k = Plain.known_count l 9Z stop in let h = Group_plain.hit_count l (Plain.number_at l 1Z) (Plain.number_at l 2Z) 9Z stop in let reason = Plain.why_list l (Plain.number_at l 6Z) 9Z stop in
      Plain.size a = 11Z
      && (if Plain.number_at l 7Z = 0Z then Plain.is_figure a 1Z 1Z 0Z && Plain.is_figure a 3Z 1Z 0Z && Plain.is_figure a 5Z 1Z 0Z && Plain.is_figure a 7Z 1Z 0Z && Plain.is_figure a 9Z 1Z 0Z
      else
      Plain.is_figure a 1Z 0Z (Plain.number_at l 8Z) && Plain.is_figure a 3Z 0Z k && Plain.is_figure a 5Z 0Z h && Plain.is_quotient a 7Z reason (h * 1_000_000Z) k
      && Plain.is_figure a 9Z reason (Plain.flag (Plain.satisfies (if Plain.number_at l 5Z = 0Z then 5Z else 3Z) (h * Plain.number_at l 4Z) (Plain.number_at l 3Z * k)))))} = Group_plain.group_says_def l a
let (circle_question_is @ total) (l : Word_spec.word list) : {ok : unit | Circle_plain.circle_question l === (Plain.amount l = 5Z)} = Circle_plain.circle_question_def l
let (circle_range_is @ total) (l : Word_spec.word list) : {ok : unit | Circle_plain.circle_range l === (Plain.bad_cell l 1Z 0Z 10_000_000_000Z || Plain.bad_cell l 3Z 0Z 100_000_000_000_000Z)} = Circle_plain.circle_range_def l
let (below_is @ total) (u : unit) : {ok : unit | Circle_plain.below () === (314_159_265_358_979_323_846_264_338_327_950_288_419_716_939_937_510Z)} = Circle_plain.below_def ()
let (square_is @ total) (v : t) : {ok : unit | Circle_plain.square v === (v * v)} = Circle_plain.square_def v
let (surely_fits_is @ total) (p : t) (a : t) (k : t) : {ok : unit | Circle_plain.surely_fits p a k === (Circle_plain.square (2Z * k - 1Z) * a * (Circle_plain.below () + 1Z) <= 10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z * Circle_plain.square p)} = Circle_plain.surely_fits_def p a k
let (surely_not_is @ total) (p : t) (a : t) (k : t) : {ok : unit | Circle_plain.surely_not p a k === (10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z * Circle_plain.square p < Circle_plain.square (2Z * k - 1Z) * a * Circle_plain.below ())} = Circle_plain.surely_not_def p a k
let (is_compactness_is @ total) (p : t) (a : t) (k : t) : {ok : unit | Circle_plain.is_compactness p a k === (0Z <= k && (k = 0Z || Circle_plain.surely_fits p a k) && Circle_plain.surely_not p a (k + 1Z))} = Circle_plain.is_compactness_def p a k
let (circle_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Circle_plain.circle_says l a === (Plain.size a = 3Z && Plain.is_figure_that a 1Z (Plain.or_else (Plain.first_why l 1Z 5Z) (Plain.no_answer_if (Plain.number_at l 3Z = 0Z))) (Circle_plain.is_compactness (Plain.number_at l 1Z) (Plain.number_at l 3Z) (Plain.value a 1Z)))} = Circle_plain.circle_says_def l a
let (side_question_is @ total) (l : Word_spec.word list) : {ok : unit | Side_plain.side_question l === (Plain.amount l = 10Z)} = Side_plain.side_question_def l
let (side_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Side_plain.side_argument l === (Plain.bad_argument l 1Z 0Z 1Z)} = Side_plain.side_argument_def l
let (side_range_is @ total) (l : Word_spec.word list) : {ok : unit | Side_plain.side_range l === (Plain.bad_cell l 2Z (-180_000_000_000Z) 180_000_000_000Z || Plain.bad_cell l 6Z (-180_000_000_000Z) 180_000_000_000Z || Plain.bad_cell l 4Z (-90_000_000_000Z) 90_000_000_000Z || Plain.bad_cell l 8Z (-90_000_000_000Z) 90_000_000_000Z)} = Side_plain.side_range_def l
let (among_is @ total) (v : t) (i : t) (j : t) (k : t) : {ok : unit | Side_plain.among v i j k === (v = i || v = j || v = k)} = Side_plain.among_def v i j k
let (alike_is @ total) (b : bool) (c : bool) : {ok : unit | Side_plain.alike b c === (if b then c else not c)} = Side_plain.alike_def b c
let (is_side_is @ total) (l : Word_spec.word list) (v : t) : {ok : unit | Side_plain.is_side l v === (0Z <= v && v <= 8Z && Side_plain.alike (Side_plain.among v 8Z 1Z 2Z) (Plain.number_at l 4Z < Plain.number_at l 8Z) && Side_plain.alike (Side_plain.among v 4Z 5Z 6Z) (Plain.number_at l 8Z < Plain.number_at l 4Z)
      && Side_plain.alike (Side_plain.among v 2Z 3Z 4Z) (Plain.number_at l 2Z < Plain.number_at l 6Z) && Side_plain.alike (Side_plain.among v 6Z 7Z 8Z) (Plain.number_at l 6Z < Plain.number_at l 2Z))} = Side_plain.is_side_def l v
let (side_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Side_plain.side_says l a === (Plain.size a = 3Z && Plain.is_figure_that a 1Z (Plain.first_why l 2Z 10Z)
      (if Plain.number_at l 1Z = 0Z && (Plain.number_at l 2Z = Plain.number_at l 6Z || Plain.number_at l 4Z = Plain.number_at l 8Z) then Plain.value a 1Z = 0Z else Side_plain.is_side l (Plain.value a 1Z)))} = Side_plain.side_says_def l a
let (largest_question_is @ total) (l : Word_spec.word list) : {ok : unit | Largest_plain.largest_question l === (5Z <= Plain.amount l && Plain.is_number l 3Z && Plain.is_number l 4Z && 0Z <= Plain.number_at l 4Z && Plain.amount l = 5Z + 2Z * Plain.number_at l 4Z && (Plain.number_at l 3Z = 1Z || (Plain.number_at l 3Z = 0Z && Plain.number_at l 4Z = 0Z)))} = Largest_plain.largest_question_def l
let (largest_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Largest_plain.largest_argument l === (Plain.bad_argument l 1Z 0Z 100_000_000_000_000Z || Plain.bad_argument l 2Z 0Z 1_000_000Z)} = Largest_plain.largest_argument_def l
let (largest_size_is @ total) (l : Word_spec.word list) : {ok : unit | Largest_plain.largest_size l === (1_000_001Z <= Plain.number_at l 4Z)} = Largest_plain.largest_size_def l
let (largest_range_is @ total) (l : Word_spec.word list) : {ok : unit | Largest_plain.largest_range l === (Plain.some_bad l 5Z (Plain.amount l) 0Z 100_000_000_000_000Z)} = Largest_plain.largest_range_def l
let (is_ahead_is @ total) (l : Word_spec.word list) (r : t) (q : t) : {ok : unit | Largest_plain.is_ahead l r q === (Plain.why l r = 0Z && (Plain.number_at l q < Plain.number_at l r || (Plain.number_at l r = Plain.number_at l q && r < q)))} = Largest_plain.is_ahead_def l r q
let (ahead_is @ total) (l : Word_spec.word list) (q : t) (p : t) (stop : t) : {ok : unit | Largest_plain.ahead l q p stop === (if stop <= p then 0Z else Largest_plain.ahead l q (p + 2Z) stop + (if Largest_plain.is_ahead l p q then 1Z else 0Z))} = Largest_plain.ahead_def l q p stop
let (same_behind_is @ total) (l : Word_spec.word list) (q : t) (p : t) (stop : t) : {ok : unit | Largest_plain.same_behind l q p stop === (p < stop && ((q < p && Plain.why l p = 0Z && Plain.number_at l p = Plain.number_at l q) || Largest_plain.same_behind l q (p + 2Z) stop))} = Largest_plain.same_behind_def l q p stop
let (is_large_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Largest_plain.is_large l p === (Plain.why l p = 0Z && not (Plain.number_at l p < Plain.number_at l 1Z))} = Largest_plain.is_large_def l p
let (large_count_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Largest_plain.large_count l p stop === (if stop <= p then 0Z else Largest_plain.large_count l (p + 2Z) stop + (if Largest_plain.is_large l p then 1Z else 0Z))} = Largest_plain.large_count_def l p stop
let (is_chosen_is @ total) (l : Word_spec.word list) (j : t) (x : t) : {ok : unit | Largest_plain.is_chosen l j x === (1Z <= x && x <= Plain.number_at l 4Z && Largest_plain.is_large l (3Z + 2Z * x) && Largest_plain.ahead l (3Z + 2Z * x) 5Z (Plain.amount l) = j - 1Z)} = Largest_plain.is_chosen_def l j x
let (chosen_say_is @ total) (l : Word_spec.word list) (a : t option list) (j : t) (last : t) : {ok : unit | Largest_plain.chosen_say l a j last === (last < j || (not (Plain.is_none a (8Z + j)) && Largest_plain.is_chosen l j (Plain.value a (8Z + j)) && Largest_plain.chosen_say l a (j + 1Z) last))} = Largest_plain.chosen_say_def l a j last
let (smaller_is @ total) (v : t) (w : t) : {ok : unit | Largest_plain.smaller v w === (if v < w then v else w)} = Largest_plain.smaller_def v w
let (largest_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Largest_plain.largest_says l a === (let stop = Plain.amount l in let all = Largest_plain.large_count l 5Z stop in let last = Largest_plain.smaller (Plain.number_at l 2Z) all in
      if Plain.number_at l 3Z = 0Z then Plain.size a = 9Z && Plain.is_figure a 1Z 1Z 0Z && Plain.is_figure a 3Z 1Z 0Z && Plain.is_figure a 5Z 1Z 0Z && Plain.is_figure a 7Z 1Z 0Z
      else
      Plain.size a = 9Z + last && Plain.is_figure a 1Z 0Z (Plain.number_at l 4Z) && Plain.is_figure a 3Z 0Z all && Plain.is_figure a 5Z 0Z (Plain.number_at l 4Z - Plain.known_count l 5Z stop)
      && Plain.is_figure a 7Z 0Z (Plain.flag (1Z <= last && Largest_plain.same_behind l (3Z + 2Z * Plain.value a (8Z + last)) 5Z stop)) && Largest_plain.chosen_say l a 1Z last)} = Largest_plain.largest_says_def l a
let (mix_question_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.mix_question l === (5Z <= Plain.amount l && Plain.is_number l 3Z && Plain.is_number l 4Z && 0Z <= Plain.number_at l 3Z && 0Z <= Plain.number_at l 4Z && Plain.amount l = 5Z + 2Z * Plain.number_at l 3Z + 2Z * Plain.number_at l 4Z)} = Mix_plain.mix_question_def l
let (mix_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.mix_argument l === (Plain.bad_argument l 1Z 0Z 1Z || Plain.bad_argument l 2Z 0Z 1_000Z)} = Mix_plain.mix_argument_def l
let (mix_size_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.mix_size l === (not (Plain.number_at l 3Z = 5Z && Plain.number_at l 4Z = 5Z))} = Mix_plain.mix_size_def l
let (mix_range_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.mix_range l === (Plain.some_bad l 5Z (Plain.amount l) 0Z 1_000_000Z)} = Mix_plain.mix_range_def l
let (watershed_total_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.watershed_total l === (Plain.known_total l 5Z 15Z)} = Mix_plain.watershed_total_def l
let (tehsil_total_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.tehsil_total l === (Plain.known_total l 15Z 25Z)} = Mix_plain.tehsil_total_def l
let (threshold_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.threshold l === (if Plain.number_at l 1Z = 0Z then Plain.number_at l 2Z * Plain.number_at l 2Z else Plain.number_at l 2Z * 1_000Z)} = Mix_plain.threshold_def l
let (same_part_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Mix_plain.same_part l p === (Plain.number_at l p * Mix_plain.tehsil_total l = Plain.number_at l (p + 10Z) * Mix_plain.watershed_total l)} = Mix_plain.same_part_def l p
let (same_parts_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.same_parts l === (Mix_plain.same_part l 5Z && Mix_plain.same_part l 7Z && Mix_plain.same_part l 9Z && Mix_plain.same_part l 11Z && Mix_plain.same_part l 13Z)} = Mix_plain.same_parts_def l
let (differs_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.differs l === (if Mix_plain.threshold l = 0Z then Plain.flag (not (Mix_plain.same_parts l))
      else Numbers_spec.verdict (Plain.number_at l 5Z) (Plain.number_at l 7Z) (Plain.number_at l 9Z) (Plain.number_at l 11Z) (Plain.number_at l 13Z) (Plain.number_at l 15Z) (Plain.number_at l 17Z) (Plain.number_at l 19Z) (Plain.number_at l 21Z) (Plain.number_at l 23Z) (Mix_plain.threshold l))} = Mix_plain.differs_def l
let (differ_reason_is @ total) (l : Word_spec.word list) : {ok : unit | Mix_plain.differ_reason l === (Plain.or_else (Plain.or_else (Plain.first_why l 5Z 25Z) (Plain.no_answer_if (Mix_plain.watershed_total l = 0Z || Mix_plain.tehsil_total l = 0Z))) (if Mix_plain.differs l = 2Z then 6Z else 0Z))} = Mix_plain.differ_reason_def l
let (leads_over_is @ total) (l : Word_spec.word list) (r : t) (q : t) : {ok : unit | Mix_plain.leads_over l r q === (if Plain.number_at l q < Plain.number_at l r || (Plain.number_at l r = Plain.number_at l q && r < q) then 1Z else 0Z)} = Mix_plain.leads_over_def l r q
let (in_front_of_is @ total) (l : Word_spec.word list) (p : t) (q : t) : {ok : unit | Mix_plain.in_front_of l p q === (Mix_plain.leads_over l p q + Mix_plain.leads_over l (p + 2Z) q + Mix_plain.leads_over l (p + 4Z) q + Mix_plain.leads_over l (p + 6Z) q + Mix_plain.leads_over l (p + 8Z) q)} = Mix_plain.in_front_of_def l p q
let (is_ranked_is @ total) (l : Word_spec.word list) (p : t) (rank : t) (x : t) : {ok : unit | Mix_plain.is_ranked l p rank x === (1Z <= x && x <= 5Z && Mix_plain.in_front_of l p (p + 2Z * x - 2Z) = rank)} = Mix_plain.is_ranked_def l p rank x
let (equal_count_is @ total) (l : Word_spec.word list) (p : t) (v : t) : {ok : unit | Mix_plain.equal_count l p v === (Plain.flag (Plain.number_at l p = v) + Plain.flag (Plain.number_at l (p + 2Z) = v) + Plain.flag (Plain.number_at l (p + 4Z) = v) + Plain.flag (Plain.number_at l (p + 6Z) = v) + Plain.flag (Plain.number_at l (p + 8Z) = v))} = Mix_plain.equal_count_def l p v
let (leaders_say_is @ total) (l : Word_spec.word list) (a : t option list) (p : t) (o : t) : {ok : unit | Mix_plain.leaders_say l a p o === (let r = Plain.or_else (Plain.first_why l p (p + 10Z)) (Plain.no_answer_if (Plain.known_total l p (p + 10Z) = 0Z)) in
      Plain.is_figure_that a o r (Mix_plain.is_ranked l p 0Z (Plain.value a o)) && Plain.is_figure_that a (o + 2Z) r (Mix_plain.is_ranked l p 1Z (Plain.value a (o + 2Z)))
      && Plain.is_figure a (o + 4Z) r (Mix_plain.equal_count l p (Plain.number_at l (p + 2Z * Plain.value a o - 2Z))))} = Mix_plain.leaders_say_def l a p o
let (mix_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Mix_plain.mix_says l a === (Plain.size a = 15Z && Plain.is_figure a 1Z (Mix_plain.differ_reason l) (Mix_plain.differs l) && Mix_plain.leaders_say l a 5Z 3Z && Mix_plain.leaders_say l a 15Z 9Z)} = Mix_plain.mix_says_def l a
let (parts_question_is @ total) (l : Word_spec.word list) : {ok : unit | Parts_plain.parts_question l === (6Z <= Plain.amount l && Plain.is_number l 3Z && 0Z <= Plain.number_at l 3Z && Plain.amount l = 6Z + 2Z * Plain.number_at l 3Z)} = Parts_plain.parts_question_def l
let (parts_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Parts_plain.parts_argument l === (Plain.bad_argument l 1Z 1Z 6Z || Plain.bad_argument l 2Z 0Z 10_000_000_000_000_000Z)} = Parts_plain.parts_argument_def l
let (parts_size_is @ total) (l : Word_spec.word list) : {ok : unit | Parts_plain.parts_size l === (Plain.outside 1Z (Plain.number_at l 3Z) 100Z)} = Parts_plain.parts_size_def l
let (parts_range_is @ total) (l : Word_spec.word list) : {ok : unit | Parts_plain.parts_range l === (Plain.some_bad l 4Z (Plain.amount l) 0Z 100_000_000_000_000Z)} = Parts_plain.parts_range_def l
let (is_share_is @ total) (l : Word_spec.word list) (a : t option list) (o : t) (reason : t) (amount_ : t) : {ok : unit | Parts_plain.is_share l a o reason amount_ === (Plain.is_quotient a o (Plain.or_else reason (Plain.or_else (Plain.why l 4Z) (Plain.no_answer_if (Plain.number_at l 4Z = 0Z)))) (amount_ * 1_000_000Z) (Plain.number_at l 4Z))} = Parts_plain.is_share_def l a o reason amount_
let (shares_say_is @ total) (l : Word_spec.word list) (a : t option list) (p : t) (stop : t) (o : t) : {ok : unit | Parts_plain.shares_say l a p stop o === (stop <= p || (Parts_plain.is_share l a o (Plain.why l p) (Plain.number_at l p) && Parts_plain.shares_say l a (p + 2Z) stop (o + 2Z)))} = Parts_plain.shares_say_def l a p stop o
let (left_over_is @ total) (whole : t) (total : t) : {ok : unit | Parts_plain.left_over whole total === (if total < whole then whole - total else 0Z)} = Parts_plain.left_over_def whole total
let (parts_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Parts_plain.parts_says l a === (let stop = Plain.amount l in let total = Plain.known_total l 6Z stop in let whole = Plain.number_at l 4Z in let parts = Plain.first_why l 6Z stop in let both = Plain.or_else parts (Plain.why l 4Z) in
      Plain.size a = stop + 7Z && Plain.is_figure a 1Z parts total && Plain.is_figure a 3Z parts (Plain.flag (Plain.satisfies (Plain.number_at l 1Z) total (Plain.number_at l 2Z)))
      && Plain.is_figure a 5Z both (Parts_plain.left_over whole total) && Plain.is_figure a 7Z both (Plain.flag (whole < total)) && Parts_plain.shares_say l a 6Z stop 9Z
      && Parts_plain.is_share l a (stop + 3Z) parts total && Parts_plain.is_share l a (stop + 5Z) parts (Parts_plain.left_over whole total))} = Parts_plain.parts_says_def l a
let (drought_question_is @ total) (l : Word_spec.word list) : {ok : unit | Drought_plain.drought_question l === (8Z <= Plain.amount l && Plain.is_number l 7Z && 0Z <= Plain.number_at l 7Z && Plain.amount l = 8Z + 8Z * Plain.number_at l 7Z)} = Drought_plain.drought_question_def l
let (drought_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Drought_plain.drought_argument l === (Plain.bad_argument l 1Z 0Z 100Z || Plain.bad_argument l 2Z 0Z 1Z || Plain.bad_argument l 3Z 0Z 1Z || Plain.bad_argument l 4Z 0Z 100_000_000_000_000Z || Plain.bad_argument l 5Z 0Z 1Z || Plain.bad_argument l 6Z 0Z 1Z)} = Drought_plain.drought_argument_def l
let (drought_size_is @ total) (l : Word_spec.word list) : {ok : unit | Drought_plain.drought_size l === (201Z <= Plain.number_at l 7Z)} = Drought_plain.drought_size_def l
let (bad_year_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Drought_plain.bad_year l p === (Plain.bad_cell l p 0Z 100Z || Plain.bad_cell l (p + 2Z) 0Z 100Z || Plain.bad_cell l (p + 4Z) (-100_000_000_000_000Z) 100_000_000_000_000Z || Plain.bad_cell l (p + 6Z) (-100_000_000_000_000Z) 100_000_000_000_000Z)} = Drought_plain.bad_year_def l p
let (drought_range_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Drought_plain.drought_range l p stop === (p < stop && (Drought_plain.bad_year l p || Drought_plain.drought_range l (p + 8Z) stop))} = Drought_plain.drought_range_def l p stop
let (is_drought_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Drought_plain.is_drought l p === (Plain.satisfies (if Plain.number_at l 2Z = 0Z then 5Z else 3Z) (Plain.number_at l p + Plain.number_at l (p + 2Z)) (Plain.number_at l 1Z))} = Drought_plain.is_drought_def l p
let (group_at_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Drought_plain.group_at l p === (if Plain.why l p = 0Z && Plain.why l (p + 2Z) = 0Z then (if Drought_plain.is_drought l p then 0Z else 1Z) else 2Z)} = Drought_plain.group_at_def l p
let (year_count_is @ total) (l : Word_spec.word list) (g : t) (p : t) (stop : t) : {ok : unit | Drought_plain.year_count l g p stop === (if stop <= p then 0Z else Drought_plain.year_count l g (p + 8Z) stop + (if Drought_plain.group_at l p = g then 1Z else 0Z))} = Drought_plain.year_count_def l g p stop
let (first_week_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Drought_plain.first_week l p stop === (if stop <= p then 0Z else Plain.or_else (Plain.why l p) (Plain.or_else (Plain.why l (p + 2Z)) (Drought_plain.first_week l (p + 8Z) stop)))} = Drought_plain.first_week_def l p stop
let (lack_is @ total) (l : Word_spec.word list) (set : t) (p : t) : {ok : unit | Drought_plain.lack l set p === (if set = 1Z then Plain.why l (p + 4Z) else if set = 2Z then Plain.why l (p + 6Z) else Plain.or_else (Plain.why l (p + 4Z)) (Plain.why l (p + 6Z)))} = Drought_plain.lack_def l set p
let (uses_is @ total) (l : Word_spec.word list) (g : t) (set : t) (p : t) : {ok : unit | Drought_plain.uses l g set p === (Drought_plain.group_at l p = g && Drought_plain.lack l set p = 0Z)} = Drought_plain.uses_def l g set p
let (used_count_is @ total) (l : Word_spec.word list) (g : t) (set : t) (p : t) (stop : t) : {ok : unit | Drought_plain.used_count l g set p stop === (if stop <= p then 0Z else Drought_plain.used_count l g set (p + 8Z) stop + (if Drought_plain.uses l g set p then 1Z else 0Z))} = Drought_plain.used_count_def l g set p stop
let (first_lack_is @ total) (l : Word_spec.word list) (g : t) (set : t) (p : t) (stop : t) : {ok : unit | Drought_plain.first_lack l g set p stop === (if stop <= p then 0Z else Plain.or_else (if Drought_plain.group_at l p = g then Drought_plain.lack l set p else 0Z) (Drought_plain.first_lack l g set (p + 8Z) stop))} = Drought_plain.first_lack_def l g set p stop
let (total_is @ total) (l : Word_spec.word list) (g : t) (set : t) (column : t) (p : t) (stop : t) : {ok : unit | Drought_plain.total l g set column p stop === (if stop <= p then 0Z else Drought_plain.total l g set column (p + 8Z) stop + (if Drought_plain.uses l g set p then Plain.number_at l (p + column) else 0Z))} = Drought_plain.total_def l g set column p stop
let (has_part_is @ total) (l : Word_spec.word list) (g : t) (p : t) : {ok : unit | Drought_plain.has_part l g p === (Drought_plain.uses l g 3Z p && 1Z <= Plain.number_at l (p + 4Z))} = Drought_plain.has_part_def l g p
let (part_count_is @ total) (l : Word_spec.word list) (g : t) (p : t) (stop : t) : {ok : unit | Drought_plain.part_count l g p stop === (if stop <= p then 0Z else Drought_plain.part_count l g (p + 8Z) stop + (if Drought_plain.has_part l g p then 1Z else 0Z))} = Drought_plain.part_count_def l g p stop
let (shared_divisor_is @ total) (l : Word_spec.word list) (g : t) (p : t) (stop : t) : {ok : unit | Drought_plain.shared_divisor l g p stop === (if stop <= p then 1Z else (if Drought_plain.has_part l g p then Plain.number_at l (p + 4Z) else 1Z) * Drought_plain.shared_divisor l g (p + 8Z) stop)} = Drought_plain.shared_divisor_def l g p stop
let (part_total_is @ total) (l : Word_spec.word list) (g : t) (shared : t) (p : t) (stop : t) : {ok : unit | Drought_plain.part_total l g shared p stop === (if stop <= p then 0Z else Drought_plain.part_total l g shared (p + 8Z) stop + (if Drought_plain.has_part l g p then Plain.number_at l (p + 6Z) * (shared / Plain.number_at l (p + 4Z)) else 0Z))} = Drought_plain.part_total_def l g shared p stop
let (reason_of_is @ total) (l : Word_spec.word list) (g : t) (set : t) : {ok : unit | Drought_plain.reason_of l g set === (let stop = Plain.amount l in let week = Drought_plain.first_week l 8Z stop in
      if Plain.number_at l 3Z = 0Z && week <> 0Z then week else if Drought_plain.year_count l g 8Z stop = 0Z then 5Z else if Plain.number_at l 3Z = 1Z && 1Z <= Drought_plain.used_count l g set 8Z stop then 0Z else Drought_plain.first_lack l g set 8Z stop)} = Drought_plain.reason_of_def l g set
let (sign_of_is @ total) (v : t) : {ok : unit | Drought_plain.sign_of v === (if v = 0Z then 0Z else if v < 0Z then -1Z else 1Z)} = Drought_plain.sign_of_def v
let (part_says_is @ total) (l : Word_spec.word list) (a : t option list) (g : t) (o : t) : {ok : unit | Drought_plain.part_says l a g o === (let stop = Plain.amount l in let water = Drought_plain.total l g 3Z 4Z 8Z stop in let shared = Drought_plain.shared_divisor l g 8Z stop in let n = Drought_plain.part_count l g 8Z stop in
      if Plain.number_at l 5Z = 0Z then Plain.is_quotient a o (Plain.or_else (Drought_plain.reason_of l g 3Z) (Plain.no_answer_if (water <= 0Z))) (Drought_plain.total l g 3Z 6Z 8Z stop * 1_000_000Z) water
      else Plain.is_quotient a o (Plain.or_else (Drought_plain.reason_of l g 3Z) (Plain.no_answer_if (n = 0Z))) (Drought_plain.part_total l g shared 8Z stop * 1_000_000Z) (n * shared))} = Drought_plain.part_says_def l a g o
let (fall_is @ total) (l : Word_spec.word list) (g : t) : {ok : unit | Drought_plain.fall l g === (Drought_plain.total l g 3Z 4Z 8Z (Plain.amount l) - Drought_plain.total l g 3Z 6Z 8Z (Plain.amount l))} = Drought_plain.fall_def l g
let (drop_reason_is @ total) (l : Word_spec.word list) (g : t) : {ok : unit | Drought_plain.drop_reason l g === (Plain.or_else (Drought_plain.reason_of l g 3Z) (Plain.no_answer_if (Drought_plain.total l g 3Z 4Z 8Z (Plain.amount l) <= 0Z)))} = Drought_plain.drop_reason_def l g
let (group_figures_say_is @ total) (l : Word_spec.word list) (a : t option list) (g : t) (o : t) : {ok : unit | Drought_plain.group_figures_say l a g o === (let stop = Plain.amount l in let ka = Drought_plain.used_count l g 1Z 8Z stop in let kb = Drought_plain.used_count l g 2Z 8Z stop in let kab = Drought_plain.used_count l g 3Z 8Z stop in let all = Drought_plain.total l g 1Z 4Z 8Z stop in
      Plain.gives a o (Drought_plain.year_count l g 8Z stop) && Plain.is_quotient a (o + 1Z) (Drought_plain.reason_of l g 1Z) all ka && Plain.gives a (o + 3Z) ka && Plain.is_figure a (o + 4Z) (Drought_plain.reason_of l g 1Z) (Drought_plain.sign_of all) && Plain.gives a (o + 6Z) ka
      && Plain.is_quotient a (o + 7Z) (Drought_plain.reason_of l g 2Z) (Drought_plain.total l g 2Z 6Z 8Z stop) kb && Plain.gives a (o + 9Z) kb && Drought_plain.part_says l a g (o + 10Z) && Plain.gives a (o + 12Z) kab
      && Plain.is_quotient a (o + 13Z) (Drought_plain.drop_reason l g) (Drought_plain.fall l g * 1_000_000Z) (Drought_plain.total l g 3Z 4Z 8Z stop) && Plain.gives a (o + 15Z) kab)} = Drought_plain.group_figures_say_def l a g o
let (ahead_by_is @ total) (l : Word_spec.word list) : {ok : unit | Drought_plain.ahead_by l === (let stop = Plain.amount l in Drought_plain.total l 1Z 1Z 4Z 8Z stop * Drought_plain.used_count l 0Z 1Z 8Z stop - Drought_plain.total l 0Z 1Z 4Z 8Z stop * Drought_plain.used_count l 1Z 1Z 8Z stop)} = Drought_plain.ahead_by_def l
let (beside_say_is @ total) (l : Word_spec.word list) (a : t option list) (o : t) : {ok : unit | Drought_plain.beside_say l a o === (let stop = Plain.amount l in let nd = Drought_plain.used_count l 0Z 1Z 8Z stop in let no = Drought_plain.used_count l 1Z 1Z 8Z stop in let all = Drought_plain.total l 1Z 1Z 4Z 8Z stop in let r = Plain.or_else (Drought_plain.reason_of l 0Z 1Z) (Drought_plain.reason_of l 1Z 1Z) in
      Plain.is_quotient a o r (Drought_plain.ahead_by l) (nd * no) && Plain.is_figure a (o + 2Z) r (Plain.flag (Plain.number_at l 4Z * (nd * no) < Drought_plain.ahead_by l))
      && Plain.is_quotient a (o + 4Z) (Plain.or_else r (Plain.no_answer_if (all <= 0Z))) (Drought_plain.ahead_by l * 1_000_000Z) (all * nd)
      && (if Plain.number_at l 6Z = 0Z then Plain.is_figure a (o + 6Z) (Plain.or_else (Drought_plain.drop_reason l 0Z) (Drought_plain.drop_reason l 1Z)) (Drought_plain.sign_of (Drought_plain.fall l 0Z * Drought_plain.total l 1Z 3Z 4Z 8Z stop - Drought_plain.fall l 1Z * Drought_plain.total l 0Z 3Z 4Z 8Z stop))
      else Plain.is_figure a (o + 6Z) (Plain.or_else (Drought_plain.reason_of l 0Z 3Z) (Drought_plain.reason_of l 1Z 3Z)) (Drought_plain.sign_of (Drought_plain.fall l 0Z * Drought_plain.used_count l 1Z 3Z 8Z stop - Drought_plain.fall l 1Z * Drought_plain.used_count l 0Z 3Z 8Z stop))))} = Drought_plain.beside_say_def l a o
let (drought_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Drought_plain.drought_says l a === (Plain.size a = 42Z && Plain.gives a 1Z (Drought_plain.year_count l 2Z 8Z (Plain.amount l)) && Drought_plain.group_figures_say l a 0Z 2Z && Drought_plain.group_figures_say l a 1Z 18Z && Drought_plain.beside_say l a 34Z)} = Drought_plain.drought_says_def l a
let (water_question_is @ total) (l : Word_spec.word list) : {ok : unit | Water_plain.water_question l === (Plain.amount l = 11Z)} = Water_plain.water_question_def l
let (water_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Water_plain.water_argument l === (Plain.bad_argument l 1Z 0Z 1Z || Plain.bad_argument l 2Z 0Z 1Z)} = Water_plain.water_argument_def l
let (water_range_is @ total) (l : Word_spec.word list) : {ok : unit | Water_plain.water_range l === (Plain.bad_cell l 3Z (-100_000_000_000_000Z) 100_000_000_000_000Z || Plain.bad_cell l 5Z (-1Z) 1Z || Plain.bad_cell l 7Z 0Z 1Z || Plain.bad_cell l 9Z 0Z 4Z)} = Water_plain.water_range_def l
let (row_of_is @ total) (l : Word_spec.word list) : {ok : unit | Water_plain.row_of l === (if Plain.number_at l 3Z < 0Z then 3Z else if Plain.number_at l 3Z = 0Z && Plain.number_at l 1Z = 1Z then 2Z else 1Z)} = Water_plain.row_of_def l
let (column_of_is @ total) (l : Word_spec.word list) : {ok : unit | Water_plain.column_of l === (if Plain.number_at l 5Z < 0Z then 3Z else if Plain.number_at l 5Z = 0Z then (if Plain.number_at l 2Z = 1Z then 2Z else 3Z) else 1Z)} = Water_plain.column_of_def l
let (is_state_is @ total) (l : Word_spec.word list) (v : t) : {ok : unit | Water_plain.is_state l v === (v + 3Z = 3Z * Water_plain.row_of l + Water_plain.column_of l)} = Water_plain.is_state_def l v
let (water_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Water_plain.water_says l a === (let is_hard = Plain.why l 7Z = 0Z && Plain.number_at l 7Z = 0Z in
      Plain.size a = 5Z && Plain.is_figure_that a 1Z (Plain.or_else (Plain.why l 3Z) (Plain.why l 5Z)) (Water_plain.is_state l (Plain.value a 1Z))
      && Plain.is_figure a 3Z (if is_hard then 0Z else Plain.or_else (Plain.why l 7Z) (Plain.or_else (Plain.why l 9Z) (Plain.no_answer_if (4Z <= Plain.number_at l 9Z)))) (if is_hard then 0Z else 1Z + Plain.number_at l 9Z))} = Water_plain.water_says_def l a
let (cells_at_is @ total) (l : Word_spec.word list) (f : t) (y : t) : {ok : unit | Latest_plain.cells_at l f y === (8Z + 2Z * (((f - 1Z) * Plain.number_at l 6Z + y - 1Z) * Plain.number_at l 4Z))} = Latest_plain.cells_at_def l f y
let (sums_at_is @ total) (l : Word_spec.word list) : {ok : unit | Latest_plain.sums_at l === (8Z + 2Z * (Plain.number_at l 5Z * Plain.number_at l 6Z * Plain.number_at l 4Z))} = Latest_plain.sums_at_def l
let (sum_end_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Latest_plain.sum_end l p === (p + 1Z + Plain.number_at l p)} = Latest_plain.sum_end_def l p
let (sums_fit_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Latest_plain.sums_fit l p n === (if n <= 0Z then p = Plain.amount l else Plain.is_number l p && 0Z <= Plain.number_at l p && Latest_plain.sum_end l p <= Plain.amount l && Latest_plain.sums_fit l (Latest_plain.sum_end l p) (n - 1Z))} = Latest_plain.sums_fit_def l p n
let (again_is @ total) (l : Word_spec.word list) (column : t) (q : t) (stop : t) : {ok : unit | Latest_plain.again l column q stop === (q < stop && (Plain.number_at l q = column || Latest_plain.again l column (q + 1Z) stop))} = Latest_plain.again_def l column q stop
let (bad_columns_is @ total) (l : Word_spec.word list) (q : t) (stop : t) : {ok : unit | Latest_plain.bad_columns l q stop === (q < stop && (Plain.bad_argument l q 1Z (Plain.number_at l 5Z) || Latest_plain.again l (Plain.number_at l q) (q + 1Z) stop || Latest_plain.bad_columns l (q + 1Z) stop))} = Latest_plain.bad_columns_def l q stop
let (some_bad_sum_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Latest_plain.some_bad_sum l p n === (1Z <= n && (Latest_plain.bad_columns l (p + 1Z) (Latest_plain.sum_end l p) || Latest_plain.some_bad_sum l (Latest_plain.sum_end l p) (n - 1Z)))} = Latest_plain.some_bad_sum_def l p n
let (some_empty_sum_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Latest_plain.some_empty_sum l p n === (1Z <= n && (Plain.number_at l p = 0Z || Latest_plain.some_empty_sum l (Latest_plain.sum_end l p) (n - 1Z)))} = Latest_plain.some_empty_sum_def l p n
let (latest_question_is @ total) (l : Word_spec.word list) : {ok : unit | Latest_plain.latest_question l === (8Z <= Plain.amount l && Plain.is_number l 4Z && Plain.is_number l 5Z && Plain.is_number l 6Z && Plain.is_number l 7Z && 0Z <= Plain.number_at l 4Z && 0Z <= Plain.number_at l 5Z && 0Z <= Plain.number_at l 6Z && 0Z <= Plain.number_at l 7Z
      && Latest_plain.sums_at l <= Plain.amount l && Latest_plain.sums_fit l (Latest_plain.sums_at l) (Plain.number_at l 7Z))} = Latest_plain.latest_question_def l
let (latest_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Latest_plain.latest_argument l === (Plain.bad_argument l 1Z 1Z (Plain.number_at l 4Z) || Plain.bad_argument l 2Z 0Z 1Z || Plain.bad_argument l 3Z 0Z 1Z || Latest_plain.some_bad_sum l (Latest_plain.sums_at l) (Plain.number_at l 7Z))} = Latest_plain.latest_argument_def l
let (latest_size_is @ total) (l : Word_spec.word list) : {ok : unit | Latest_plain.latest_size l === (100_001Z <= Plain.number_at l 4Z || Plain.outside 1Z (Plain.number_at l 5Z) 20Z || Plain.outside 1Z (Plain.number_at l 6Z) 100Z || 21Z <= Plain.number_at l 7Z || Latest_plain.some_empty_sum l (Latest_plain.sums_at l) (Plain.number_at l 7Z))} = Latest_plain.latest_size_def l
let (latest_range_is @ total) (l : Word_spec.word list) : {ok : unit | Latest_plain.latest_range l === (Plain.some_bad l 8Z (Latest_plain.sums_at l) (-100_000_000_000_000Z) 100_000_000_000_000Z)} = Latest_plain.latest_range_def l
let (fills_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Latest_plain.fills l p === (Plain.why l p = 0Z && (Plain.number_at l 2Z = 1Z || Plain.number_at l p <> 0Z))} = Latest_plain.fills_def l p
let (some_fills_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Latest_plain.some_fills l p stop === (p < stop && (Latest_plain.fills l p || Latest_plain.some_fills l (p + 2Z) stop))} = Latest_plain.some_fills_def l p stop
let (is_filled_is @ total) (l : Word_spec.word list) (f : t) (y : t) : {ok : unit | Latest_plain.is_filled l f y === (Latest_plain.some_fills l (Latest_plain.cells_at l f y) (Latest_plain.cells_at l f y + 2Z * Plain.number_at l 4Z))} = Latest_plain.is_filled_def l f y
let (all_filled_is @ total) (l : Word_spec.word list) (y : t) (f : t) : {ok : unit | Latest_plain.all_filled l y f === (Plain.number_at l 5Z < f || (Latest_plain.is_filled l f y && Latest_plain.all_filled l y (f + 1Z)))} = Latest_plain.all_filled_def l y f
let (can_be_year_is @ total) (l : Word_spec.word list) (f : t) (y : t) : {ok : unit | Latest_plain.can_be_year l f y === (if Plain.number_at l 3Z = 0Z then Latest_plain.is_filled l f y else Latest_plain.all_filled l y 1Z)} = Latest_plain.can_be_year_def l f y
let (none_from_is @ total) (l : Word_spec.word list) (f : t) (y : t) : {ok : unit | Latest_plain.none_from l f y === (Plain.number_at l 6Z < y || (not (Latest_plain.can_be_year l f y) && Latest_plain.none_from l f (y + 1Z)))} = Latest_plain.none_from_def l f y
let (is_year_of_is @ total) (l : Word_spec.word list) (f : t) (y : t) : {ok : unit | Latest_plain.is_year_of l f y === (0Z <= y && y <= Plain.number_at l 6Z && (y = 0Z || Latest_plain.can_be_year l f y) && Latest_plain.none_from l f (y + 1Z))} = Latest_plain.is_year_of_def l f y
let (all_absent_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Latest_plain.all_absent l p stop === (stop <= p || (Plain.why l p = 1Z && Latest_plain.all_absent l (p + 2Z) stop))} = Latest_plain.all_absent_def l p stop
let (own_cell_is @ total) (l : Word_spec.word list) (f : t) (y : t) : {ok : unit | Latest_plain.own_cell l f y === (Latest_plain.cells_at l f y + 2Z * (Plain.number_at l 1Z - 1Z))} = Latest_plain.own_cell_def l f y
let (column_says_is @ total) (l : Word_spec.word list) (a : t option list) (f : t) : {ok : unit | Latest_plain.column_says l a f === (let y = Plain.value a (3Z * f - 2Z) in
      not (Plain.is_none a (3Z * f - 2Z)) && Latest_plain.is_year_of l f y
      && (if y = 0Z then Plain.is_figure a (3Z * f - 1Z) (if Latest_plain.all_absent l (Latest_plain.cells_at l f 1Z) (Latest_plain.cells_at l (f + 1Z) 1Z) then 1Z else 5Z) 0Z
      else Plain.is_figure a (3Z * f - 1Z) (Plain.why l (Latest_plain.own_cell l f y)) (Plain.number_at l (Latest_plain.own_cell l f y))))} = Latest_plain.column_says_def l a f
let (columns_say_is @ total) (l : Word_spec.word list) (a : t option list) (f : t) : {ok : unit | Latest_plain.columns_say l a f === (Plain.number_at l 5Z < f || (Latest_plain.column_says l a f && Latest_plain.columns_say l a (f + 1Z)))} = Latest_plain.columns_say_def l a f
let (sum_reason_is @ total) (l : Word_spec.word list) (a : t option list) (q : t) (stop : t) : {ok : unit | Latest_plain.sum_reason l a q stop === (if stop <= q then 0Z else Plain.or_else (Plain.value a (3Z * Plain.number_at l q)) (Latest_plain.sum_reason l a (q + 1Z) stop))} = Latest_plain.sum_reason_def l a q stop
let (sum_total_is @ total) (l : Word_spec.word list) (a : t option list) (q : t) (stop : t) : {ok : unit | Latest_plain.sum_total l a q stop === (if stop <= q then 0Z else Latest_plain.sum_total l a (q + 1Z) stop + Plain.value a (3Z * Plain.number_at l q - 1Z))} = Latest_plain.sum_total_def l a q stop
let (sums_say_is @ total) (l : Word_spec.word list) (a : t option list) (p : t) (n : t) (o : t) : {ok : unit | Latest_plain.sums_say l a p n o === (n <= 0Z || (Plain.is_figure a o (Latest_plain.sum_reason l a (p + 1Z) (Latest_plain.sum_end l p)) (Latest_plain.sum_total l a (p + 1Z) (Latest_plain.sum_end l p)) && Latest_plain.sums_say l a (Latest_plain.sum_end l p) (n - 1Z) (o + 2Z)))} = Latest_plain.sums_say_def l a p n o
let (latest_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Latest_plain.latest_says l a === (Plain.size a = 1Z + 3Z * Plain.number_at l 5Z + 2Z * Plain.number_at l 7Z && Latest_plain.columns_say l a 1Z && Latest_plain.sums_say l a (Latest_plain.sums_at l) (Plain.number_at l 7Z) (1Z + 3Z * Plain.number_at l 5Z))} = Latest_plain.latest_says_def l a
let (pattern_end_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Pattern_plain.pattern_end l p === (p + 2Z + 4Z * Plain.number_at l (p + 1Z))} = Pattern_plain.pattern_end_def l p
let (table_end_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Pattern_plain.table_end l p n === (if n <= 0Z then p else Pattern_plain.table_end l (Pattern_plain.pattern_end l p) (n - 1Z))} = Pattern_plain.table_end_def l p n
let (table_at_is @ total) (l : Word_spec.word list) : {ok : unit | Pattern_plain.table_at l === (5Z + Plain.number_at l 3Z)} = Pattern_plain.table_at_def l
let (watersheds_at_is @ total) (l : Word_spec.word list) : {ok : unit | Pattern_plain.watersheds_at l === (Pattern_plain.table_end l (Pattern_plain.table_at l) (Plain.number_at l 4Z))} = Pattern_plain.watersheds_at_def l
let (is_single_is @ total) (l : Word_spec.word list) (f : t) : {ok : unit | Pattern_plain.is_single l f === (Plain.number_at l (4Z + f) = 0Z)} = Pattern_plain.is_single_def l f
let (entry_end_is @ total) (l : Word_spec.word list) (f : t) (p : t) : {ok : unit | Pattern_plain.entry_end l f p === (if Pattern_plain.is_single l f then p + 3Z else if Plain.number_at l p = 0Z then p + 2Z else p + 2Z + 3Z * Plain.number_at l (p + 1Z))} = Pattern_plain.entry_end_def l f p
let (figure_at_is @ total) (l : Word_spec.word list) (f : t) (p : t) (g : t) : {ok : unit | Pattern_plain.figure_at l f p g === (if g <= f then p else Pattern_plain.figure_at l (f + 1Z) (Pattern_plain.entry_end l f p) g)} = Pattern_plain.figure_at_def l f p g
let (watershed_end_is @ total) (l : Word_spec.word list) (w : t) : {ok : unit | Pattern_plain.watershed_end l w === (Pattern_plain.figure_at l 1Z w (Plain.number_at l 3Z + 1Z))} = Pattern_plain.watershed_end_def l w
let (kinds_fit_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Pattern_plain.kinds_fit l p stop === (stop <= p || (Plain.is_number l p && (Plain.number_at l p = 0Z || Plain.number_at l p = 1Z) && Pattern_plain.kinds_fit l (p + 1Z) stop))} = Pattern_plain.kinds_fit_def l p stop
let (table_fits_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Pattern_plain.table_fits l p n === (n <= 0Z || (Plain.is_number l (p + 1Z) && 0Z <= Plain.number_at l (p + 1Z) && Pattern_plain.pattern_end l p <= Plain.amount l && Pattern_plain.table_fits l (Pattern_plain.pattern_end l p) (n - 1Z)))} = Pattern_plain.table_fits_def l p n
let (entry_fits_is @ total) (l : Word_spec.word list) (f : t) (p : t) : {ok : unit | Pattern_plain.entry_fits l f p === (Pattern_plain.entry_end l f p <= Plain.amount l && (Pattern_plain.is_single l f || (Plain.is_number l p && p + 2Z <= Plain.amount l && (Plain.number_at l p = 0Z || (Plain.number_at l p = 1Z && Plain.is_number l (p + 1Z) && 0Z <= Plain.number_at l (p + 1Z))))))} = Pattern_plain.entry_fits_def l f p
let (entries_fit_is @ total) (l : Word_spec.word list) (f : t) (p : t) : {ok : unit | Pattern_plain.entries_fit l f p === (Plain.number_at l 3Z < f || (Pattern_plain.entry_fits l f p && Pattern_plain.entries_fit l (f + 1Z) (Pattern_plain.entry_end l f p)))} = Pattern_plain.entries_fit_def l f p
let (watersheds_fit_is @ total) (l : Word_spec.word list) (w : t) (n : t) : {ok : unit | Pattern_plain.watersheds_fit l w n === (if n <= 0Z then w = Plain.amount l else Pattern_plain.entries_fit l 1Z w && Pattern_plain.watersheds_fit l (Pattern_plain.watershed_end l w) (n - 1Z))} = Pattern_plain.watersheds_fit_def l w n
let (pattern_question_is @ total) (l : Word_spec.word list) : {ok : unit | Pattern_plain.pattern_question l === (5Z <= Plain.amount l && Plain.is_number l 2Z && Plain.is_number l 3Z && Plain.is_number l 4Z && 0Z <= Plain.number_at l 2Z && 0Z <= Plain.number_at l 3Z && 0Z <= Plain.number_at l 4Z
      && Pattern_plain.kinds_fit l 5Z (Pattern_plain.table_at l) && Pattern_plain.table_fits l (Pattern_plain.table_at l) (Plain.number_at l 4Z) && Pattern_plain.watersheds_fit l (Pattern_plain.watersheds_at l) (Plain.number_at l 2Z))} = Pattern_plain.pattern_question_def l
let (hundred_to_is @ total) (n : t) : {ok : unit | Pattern_plain.hundred_to n === (if n <= 0Z then 1Z else Pattern_plain.hundred_to (n - 1Z) * 100Z)} = Pattern_plain.hundred_to_def n
let (greatest_is @ total) (u : unit) : {ok : unit | Pattern_plain.greatest () === (Pattern_plain.hundred_to 150Z)} = Pattern_plain.greatest_def ()
let (bad_fraction_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Pattern_plain.bad_fraction l p === (Plain.bad_argument l p (0Z - Pattern_plain.greatest ()) (Pattern_plain.greatest ()) || Plain.bad_argument l (p + 1Z) 1Z (Pattern_plain.greatest ()))} = Pattern_plain.bad_fraction_def l p
let (bad_conditions_is @ total) (l : Word_spec.word list) (c : t) (stop : t) : {ok : unit | Pattern_plain.bad_conditions l c stop === (c < stop && (Plain.bad_argument l c 1Z (Plain.number_at l 3Z) || Plain.bad_argument l (c + 1Z) 1Z 6Z || Pattern_plain.bad_fraction l (c + 2Z) || Pattern_plain.bad_conditions l (c + 4Z) stop))} = Pattern_plain.bad_conditions_def l c stop
let (bad_table_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Pattern_plain.bad_table l p n === (1Z <= n && (Plain.bad_argument l p 0Z 1Z || Pattern_plain.bad_conditions l (p + 2Z) (Pattern_plain.pattern_end l p) || Pattern_plain.bad_table l (Pattern_plain.pattern_end l p) (n - 1Z)))} = Pattern_plain.bad_table_def l p n
let (bad_lengths_is @ total) (l : Word_spec.word list) (p : t) (n : t) : {ok : unit | Pattern_plain.bad_lengths l p n === (1Z <= n && (Plain.outside 1Z (Plain.number_at l (p + 1Z)) 20Z || Pattern_plain.bad_lengths l (Pattern_plain.pattern_end l p) (n - 1Z)))} = Pattern_plain.bad_lengths_def l p n
let (long_lists_is @ total) (l : Word_spec.word list) (f : t) (p : t) : {ok : unit | Pattern_plain.long_lists l f p === (f <= Plain.number_at l 3Z && ((not (Pattern_plain.is_single l f) && Plain.number_at l p <> 0Z && 10_001Z <= Plain.number_at l (p + 1Z)) || Pattern_plain.long_lists l (f + 1Z) (Pattern_plain.entry_end l f p)))} = Pattern_plain.long_lists_def l f p
let (some_long_list_is @ total) (l : Word_spec.word list) (w : t) (n : t) : {ok : unit | Pattern_plain.some_long_list l w n === (1Z <= n && (Pattern_plain.long_lists l 1Z w || Pattern_plain.some_long_list l (Pattern_plain.watershed_end l w) (n - 1Z)))} = Pattern_plain.some_long_list_def l w n
let (bad_value_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Pattern_plain.bad_value l p === (Plain.bad_argument l (p + 2Z) 0Z 5Z || (if Plain.is_mark l p && Plain.is_mark l (p + 1Z) then Plain.number_at l (p + 2Z) = 0Z else Plain.number_at l (p + 2Z) <> 0Z || Pattern_plain.bad_fraction l p))} = Pattern_plain.bad_value_def l p
let (bad_values_is @ total) (l : Word_spec.word list) (p : t) (stop : t) : {ok : unit | Pattern_plain.bad_values l p stop === (p < stop && (Pattern_plain.bad_value l p || Pattern_plain.bad_values l (p + 3Z) stop))} = Pattern_plain.bad_values_def l p stop
let (bad_entry_is @ total) (l : Word_spec.word list) (f : t) (p : t) : {ok : unit | Pattern_plain.bad_entry l f p === (if Pattern_plain.is_single l f then Pattern_plain.bad_value l p else if Plain.number_at l p = 0Z then Plain.bad_argument l (p + 1Z) 1Z 5Z else Pattern_plain.bad_values l (p + 2Z) (Pattern_plain.entry_end l f p))} = Pattern_plain.bad_entry_def l f p
let (bad_entries_is @ total) (l : Word_spec.word list) (f : t) (p : t) : {ok : unit | Pattern_plain.bad_entries l f p === (f <= Plain.number_at l 3Z && (Pattern_plain.bad_entry l f p || Pattern_plain.bad_entries l (f + 1Z) (Pattern_plain.entry_end l f p)))} = Pattern_plain.bad_entries_def l f p
let (bad_watersheds_is @ total) (l : Word_spec.word list) (w : t) (n : t) : {ok : unit | Pattern_plain.bad_watersheds l w n === (1Z <= n && (Pattern_plain.bad_entries l 1Z w || Pattern_plain.bad_watersheds l (Pattern_plain.watershed_end l w) (n - 1Z)))} = Pattern_plain.bad_watersheds_def l w n
let (pattern_argument_is @ total) (l : Word_spec.word list) : {ok : unit | Pattern_plain.pattern_argument l === (Plain.bad_argument l 1Z 0Z 1Z || Pattern_plain.bad_table l (Pattern_plain.table_at l) (Plain.number_at l 4Z))} = Pattern_plain.pattern_argument_def l
let (pattern_size_is @ total) (l : Word_spec.word list) : {ok : unit | Pattern_plain.pattern_size l === (100_001Z <= Plain.number_at l 2Z || Plain.outside 1Z (Plain.number_at l 3Z) 1_000Z || 101Z <= Plain.number_at l 4Z || Pattern_plain.bad_lengths l (Pattern_plain.table_at l) (Plain.number_at l 4Z) || Pattern_plain.some_long_list l (Pattern_plain.watersheds_at l) (Plain.number_at l 2Z))} = Pattern_plain.pattern_size_def l
let (pattern_range_is @ total) (l : Word_spec.word list) : {ok : unit | Pattern_plain.pattern_range l === (Pattern_plain.bad_watersheds l (Pattern_plain.watersheds_at l) (Plain.number_at l 2Z))} = Pattern_plain.pattern_range_def l
let (meets_is @ total) (l : Word_spec.word list) (c : t) (v : t) : {ok : unit | Pattern_plain.meets l c v === (Plain.number_at l (v + 2Z) = 0Z && Plain.satisfies (Plain.number_at l (c + 1Z)) (Plain.number_at l v * Plain.number_at l (c + 3Z)) (Plain.number_at l (c + 2Z) * Plain.number_at l (v + 1Z)))} = Pattern_plain.meets_def l c v
let (some_meets_is @ total) (l : Word_spec.word list) (c : t) (v : t) (stop : t) : {ok : unit | Pattern_plain.some_meets l c v stop === (v < stop && (Pattern_plain.meets l c v || Pattern_plain.some_meets l c (v + 3Z) stop))} = Pattern_plain.some_meets_def l c v stop
let (first_mark_is @ total) (l : Word_spec.word list) (v : t) (stop : t) : {ok : unit | Pattern_plain.first_mark l v stop === (if stop <= v then 0Z else Plain.or_else (Plain.number_at l (v + 2Z)) (Pattern_plain.first_mark l (v + 3Z) stop))} = Pattern_plain.first_mark_def l v stop
let (looks_at_is @ total) (l : Word_spec.word list) (w : t) (c : t) : {ok : unit | Pattern_plain.looks_at l w c === (Pattern_plain.figure_at l 1Z w (Plain.number_at l c))} = Pattern_plain.looks_at_def l w c
let (is_met_is @ total) (l : Word_spec.word list) (w : t) (c : t) : {ok : unit | Pattern_plain.is_met l w c === (let p = Pattern_plain.looks_at l w c in if Pattern_plain.is_single l (Plain.number_at l c) then Pattern_plain.meets l c p else Plain.number_at l p = 1Z && Pattern_plain.some_meets l c (p + 2Z) (Pattern_plain.entry_end l (Plain.number_at l c) p))} = Pattern_plain.is_met_def l w c
let (open_reason_is @ total) (l : Word_spec.word list) (w : t) (c : t) : {ok : unit | Pattern_plain.open_reason l w c === (let p = Pattern_plain.looks_at l w c in
      if Pattern_plain.is_met l w c || Plain.number_at l 1Z = 1Z then 0Z
      else if Pattern_plain.is_single l (Plain.number_at l c) then Plain.number_at l (p + 2Z) else if Plain.number_at l p = 0Z then Plain.number_at l (p + 1Z) else Pattern_plain.first_mark l (p + 2Z) (Pattern_plain.entry_end l (Plain.number_at l c) p))} = Pattern_plain.open_reason_def l w c
let (met_count_is @ total) (l : Word_spec.word list) (w : t) (c : t) (stop : t) : {ok : unit | Pattern_plain.met_count l w c stop === (if stop <= c then 0Z else Pattern_plain.met_count l w (c + 4Z) stop + Plain.flag (Pattern_plain.is_met l w c))} = Pattern_plain.met_count_def l w c stop
let (one_is_wrong_is @ total) (l : Word_spec.word list) (w : t) (c : t) (stop : t) : {ok : unit | Pattern_plain.one_is_wrong l w c stop === (c < stop && ((not (Pattern_plain.is_met l w c) && Pattern_plain.open_reason l w c = 0Z) || Pattern_plain.one_is_wrong l w (c + 4Z) stop))} = Pattern_plain.one_is_wrong_def l w c stop
let (first_open_is @ total) (l : Word_spec.word list) (w : t) (c : t) (stop : t) : {ok : unit | Pattern_plain.first_open l w c stop === (if stop <= c then 0Z else Plain.or_else (Pattern_plain.open_reason l w c) (Pattern_plain.first_open l w (c + 4Z) stop))} = Pattern_plain.first_open_def l w c stop
let (is_wrong_is @ total) (l : Word_spec.word list) (w : t) (p : t) : {ok : unit | Pattern_plain.is_wrong l w p === (Pattern_plain.one_is_wrong l w (p + 2Z) (Pattern_plain.pattern_end l p))} = Pattern_plain.is_wrong_def l w p
let (pattern_reason_is @ total) (l : Word_spec.word list) (w : t) (p : t) : {ok : unit | Pattern_plain.pattern_reason l w p === (if Pattern_plain.is_wrong l w p then 0Z else Pattern_plain.first_open l w (p + 2Z) (Pattern_plain.pattern_end l p))} = Pattern_plain.pattern_reason_def l w p
let (holding_is @ total) (l : Word_spec.word list) (w : t) (p : t) (n : t) : {ok : unit | Pattern_plain.holding l w p n === (if n <= 0Z then 0Z else Plain.flag (Plain.number_at l p = 1Z && not (Pattern_plain.is_wrong l w p) && Pattern_plain.pattern_reason l w p = 0Z) + Pattern_plain.holding l w (Pattern_plain.pattern_end l p) (n - 1Z))} = Pattern_plain.holding_def l w p n
let (left_open_is @ total) (l : Word_spec.word list) (w : t) (p : t) (n : t) : {ok : unit | Pattern_plain.left_open l w p n === (if n <= 0Z then 0Z else Plain.flag (Plain.number_at l p = 1Z && Pattern_plain.pattern_reason l w p <> 0Z) + Pattern_plain.left_open l w (Pattern_plain.pattern_end l p) (n - 1Z))} = Pattern_plain.left_open_def l w p n
let (patterns_say_is @ total) (l : Word_spec.word list) (a : t option list) (w : t) (p : t) (n : t) (o : t) : {ok : unit | Pattern_plain.patterns_say l a w p n o === (n <= 0Z || (Plain.is_figure a o (Pattern_plain.pattern_reason l w p) (Plain.flag (not (Pattern_plain.is_wrong l w p))) && Plain.gives a (o + 2Z) (Pattern_plain.met_count l w (p + 2Z) (Pattern_plain.pattern_end l p)) && Pattern_plain.patterns_say l a w (Pattern_plain.pattern_end l p) (n - 1Z) (o + 3Z)))} = Pattern_plain.patterns_say_def l a w p n o
let (watershed_says_is @ total) (l : Word_spec.word list) (a : t option list) (w : t) (o : t) : {ok : unit | Pattern_plain.watershed_says l a w o === (let p = Pattern_plain.table_at l in let n = Plain.number_at l 4Z in Pattern_plain.patterns_say l a w p n o && Plain.gives a (o + 3Z * n) (Pattern_plain.holding l w p n) && Plain.gives a (o + 3Z * n + 1Z) (Pattern_plain.left_open l w p n))} = Pattern_plain.watershed_says_def l a w o
let (watersheds_say_is @ total) (l : Word_spec.word list) (a : t option list) (w : t) (n : t) (o : t) : {ok : unit | Pattern_plain.watersheds_say l a w n o === (n <= 0Z || (Pattern_plain.watershed_says l a w o && Pattern_plain.watersheds_say l a (Pattern_plain.watershed_end l w) (n - 1Z) (o + 3Z * Plain.number_at l 4Z + 2Z)))} = Pattern_plain.watersheds_say_def l a w n o
let (pattern_says_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Pattern_plain.pattern_says l a === (Plain.size a = 1Z + Plain.number_at l 2Z * (3Z * Plain.number_at l 4Z + 2Z) && Pattern_plain.watersheds_say l a (Pattern_plain.watersheds_at l) (Plain.number_at l 2Z) 1Z)} = Pattern_plain.pattern_says_def l a
let (hectare_is @ total) (u : unit) : {ok : unit | Pattern_plain.hectare () === (100Z * 1_000_000Z)} = Pattern_plain.hectare_def ()
let (condition_words_is @ total) (figure : t) (op : t) (up : t) (down : t) (rest : Word_spec.word list) : {ok : unit | Pattern_plain.condition_words figure op up down rest === (Word_spec.Word (Some figure) :: Word_spec.Word (Some op) :: Word_spec.Word (Some up) :: Word_spec.Word (Some down) :: rest)} = Pattern_plain.condition_words_def figure op up down rest
let (pattern_words_is @ total) (counted : t) (conditions : t) (rest : Word_spec.word list) : {ok : unit | Pattern_plain.pattern_words counted conditions rest === (Word_spec.Word (Some counted) :: Word_spec.Word (Some conditions) :: rest)} = Pattern_plain.pattern_words_def counted conditions rest
let (kind_words_is @ total) (f : t) (rest : Word_spec.word list) : {ok : unit | Pattern_plain.kind_words f rest === (if 13Z < f then rest else Word_spec.Word (Some (if f = 11Z || f = 12Z then 1Z else 0Z)) :: Pattern_plain.kind_words (f + 1Z) rest)} = Pattern_plain.kind_words_def f rest
let (published_words_is @ total) (rest : Word_spec.word list) : {ok : unit | Pattern_plain.published_words rest === (let few_works = Pattern_plain.pattern_words 0Z 1Z (Pattern_plain.condition_words 13Z 4Z 100Z 1Z rest) in
      let castes_and_tribes = Pattern_plain.pattern_words 0Z 2Z (Pattern_plain.condition_words 11Z 3Z 17Z 1Z (Pattern_plain.condition_words 12Z 3Z 33Z 1Z few_works)) in
      let mining = Pattern_plain.pattern_words 1Z 1Z (Pattern_plain.condition_words 10Z 5Z 1Z 1Z castes_and_tribes) in
      let forest_loss = Pattern_plain.pattern_words 1Z 1Z (Pattern_plain.condition_words 9Z 3Z (50Z * Pattern_plain.hectare ()) 1Z mining) in
      let low_yield = Pattern_plain.pattern_words 1Z 2Z (Pattern_plain.condition_words 7Z 3Z (30Z * Pattern_plain.hectare ()) 1Z (Pattern_plain.condition_words 8Z 3Z (30Z * Pattern_plain.hectare ()) 1Z forest_loss)) in
      let irrigation_risk = Pattern_plain.pattern_words 1Z 2Z (Pattern_plain.condition_words 5Z 4Z 30Z 100Z (Pattern_plain.condition_words 6Z 1Z (-1Z) 1Z low_yield)) in
      let drought = Pattern_plain.pattern_words 1Z 2Z (Pattern_plain.condition_words 3Z 5Z 2Z 1Z (Pattern_plain.condition_words 4Z 5Z 2Z 1Z irrigation_risk)) in
      let groundwater_stress = Pattern_plain.pattern_words 1Z 2Z (Pattern_plain.condition_words 1Z 2Z 0Z 1Z (Pattern_plain.condition_words 2Z 1Z (-1Z) 1Z drought)) in
      Word_spec.Word (Some 13Z) :: Word_spec.Word (Some 8Z) :: Pattern_plain.kind_words 1Z groundwater_stress)} = Pattern_plain.published_words_def rest
let (in_full_is @ total) (l : Word_spec.word list) : {ok : unit | Pattern_plain.in_full l === (match l with kind :: unknown :: watersheds :: rest -> (match kind with Word_spec.Word (Some k) when k = 120Z -> Word_spec.Word (Some 12Z) :: unknown :: watersheds :: Pattern_plain.published_words rest | _ -> l) | _ -> l)} = Pattern_plain.in_full_def l
let (right_in_is @ total) (kind : t) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right_in kind l a === (if kind = 3Z then Plain.settled (Group_plain.group_question l) (Group_plain.group_argument l) (Group_plain.group_size l) (Group_plain.group_range l) (Group_plain.group_says l a) a
      else if kind = 4Z then Plain.settled (Circle_plain.circle_question l) false false (Circle_plain.circle_range l) (Circle_plain.circle_says l a) a
      else if kind = 5Z then Plain.settled (Side_plain.side_question l) (Side_plain.side_argument l) false (Side_plain.side_range l) (Side_plain.side_says l a) a
      else if kind = 6Z then Plain.settled (Largest_plain.largest_question l) (Largest_plain.largest_argument l) (Largest_plain.largest_size l) (Largest_plain.largest_range l) (Largest_plain.largest_says l a) a
      else if kind = 7Z then Plain.settled (Mix_plain.mix_question l) (Mix_plain.mix_argument l) (Mix_plain.mix_size l) (Mix_plain.mix_range l) (Mix_plain.mix_says l a) a
      else if kind = 8Z then Plain.settled (Parts_plain.parts_question l) (Parts_plain.parts_argument l) (Parts_plain.parts_size l) (Parts_plain.parts_range l) (Parts_plain.parts_says l a) a
      else if kind = 9Z then
      Plain.settled (Drought_plain.drought_question l) (Drought_plain.drought_argument l) (Drought_plain.drought_size l) (Drought_plain.drought_range l 8Z (Plain.amount l)) (Drought_plain.drought_says l a) a
      else if kind = 10Z then Plain.settled (Water_plain.water_question l) (Water_plain.water_argument l) false (Water_plain.water_range l) (Water_plain.water_says l a) a
      else if kind = 11Z then Plain.settled (Latest_plain.latest_question l) (Latest_plain.latest_argument l) (Latest_plain.latest_size l) (Latest_plain.latest_range l) (Latest_plain.latest_says l a) a
      else if kind = 12Z then Plain.settled (Pattern_plain.pattern_question l) (Pattern_plain.pattern_argument l) (Pattern_plain.pattern_size l) (Pattern_plain.pattern_range l) (Pattern_plain.pattern_says l a) a
      else Plain.alone a 2Z)} = Rule_plain.right_in_def kind l a
let (right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (let q = Pattern_plain.in_full l in if Plain.is_number q 0Z then Rule_plain.right_in (Plain.number_at q 0Z) q a else Plain.alone a 2Z)} = Rule_plain.right_def l a
END
# The same for the characters: how a line is cut into words, what a word means, and how a value has to be written.
cat > build/watershed_texts/letters.ml <<'END'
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
cat > build/watershed_texts/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
(* For each input there are lines into which it can be cut, and for each line there are words. *)
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
(* For each list of words there are right values. *)
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
(* A place for each number from 0 to the length of an input, also for an empty one. *)
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
(* The smallest and the largest perimeter and area. *)
let (met_circles @ total) (u : unit) : {u : unit | Numbers_spec.is_round 0Z 1Z 0Z && Numbers_spec.is_round 10_000_000_000Z 1Z (Circle_spec.compactness 10_000_000_000Z 1Z) && Numbers_spec.is_round 0Z 100_000_000_000_000Z 0Z} =
  ignore u; Numbers_spec.is_round_def 0Z 1Z 0Z; Numbers_spec.is_round_def 0Z 100_000_000_000_000Z 0Z; Numbers_spec.pi_low_def (); Numbers_spec.pi_unit_def (); Circle_laws.compact_told 10_000_000_000Z 1Z; Circle_laws.round_is 10_000_000_000Z 1Z (Circle_spec.compactness 10_000_000_000Z 1Z)
(* A list of values with a figure at each place [o] that is not below 0, known and missing. *)
let rec (padded @ total) (o : {o : Bigint.t | Bigint.( <= ) 0Z o}) (l : Bigint.t option list) : {a : Bigint.t option list | Plain.out a o === Plain.out l 0Z && Plain.out a (Bigint.( + ) o 1Z) === Plain.out l 1Z} =
  if Bigint.( <= ) o 0Z then l else begin let a = padded (Bigint.( - ) o 1Z) l in ghost_ (Plain.out_def (None :: a) o; Plain.out_def (None :: a) (Bigint.( + ) o 1Z)); None :: a end
[@@decreases o]
let (met_figures @ total) (o : {o : Bigint.t | Bigint.( <= ) 0Z o}) (reason : Bigint.t) (v : Bigint.t) : {a : Bigint.t option list | Plain.is_figure a o reason v} =
  let l = (if Bigint.( = ) reason 0Z then Some v else None) :: Some reason :: [] in let a = padded o l in
  ghost_ (Plain.out_def l 0Z; Plain.out_def l 1Z; Plain.out_def (Some reason :: []) 0Z; Plain.is_figure_def a o reason v; Plain.gives_def a (Bigint.( + ) o 1Z) reason; Plain.gives_def a o v; Plain.is_none_def a o); a
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat watershed_texts/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp watershed_texts/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp watershed_texts/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Question_spec.reply is the one name of the definition that they use without one: [right_values] and [no_other_values] hold it.
"$python" -I -B $native/watershed_texts/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- numbers_spec.ml plain.ml *_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml -- Question_spec.reply
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only the definition and the code are linked, and not the laws.
cmx=($(for m in $files; do [ "$m" = text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o watershed_texts
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/watershed_texts/$t.py $out/watershed_texts; done
finish
