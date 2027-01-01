#!/bin/bash -p
# Checks everything, links the runner to native/build/raster_gaps/raster_gaps, and tests it. order.txt has the files in their order: vox/ is
# the array library of Vox, zones/ is native/zones, watershed_texts/ is native/watershed_texts, and the others are in this folder. The theorems on roots are
# checked by lean/check.py, a step of its own.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/raster_gaps; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec root_plain guess_spec gaps_spec question_spec watershed_texts/text_spec token_spec json_spec json_program watershed_texts/plain watershed_texts/place_laws rule_plain pile_laws count_laws best_laws quarter_laws root_laws raster_laws rule_laws watershed_texts/scan watershed_texts/text_laws token_laws json_laws json_plain member_laws print_laws line_laws heart_laws"
[ "$(tr '\n' ' ' < raster_gaps/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py, said.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run
# here, and is held in the same way.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
63381d2231e9ce164bbe4b1d5253c366e2fecd8f6e60c018905ccdbced79a369 said.py
4fe2994653661ac83006e34e95366f7ea1b8a790521cba554c4fdde6c1e26890 raster_gaps/marks.py
57d4b287905940bdbc08ab21f6955fa93be64331455eb3b7675c6b8689700652 raster_gaps/model.py
e094e3ba2c71faf6f677e42684516d857b8837999dba7ba2080376647ba43ebf raster_gaps/examples.py
85ab412db5d08b32615a7f007e017ff2caac34a5471a991d675049426e68d138 raster_gaps/effects.py
485fbf836a0cc22cc85fa2f22da067f23de5f9d8db82de491b8389c69aa905e5 raster_gaps/runner_test.py
93cc40ba5bc4cbd9dfdfe0922db2731c5bb3df6ec14b81db72268c5cf46fe5a7 raster_gaps/breaks.py
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/raster_gaps/'; grep -E '^(zones|watershed_texts)/' raster_gaps/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / raster_gaps/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo said.txt; echo README.md; echo lean; echo __pycache__)
strange=$(ls -A raster_gaps | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
strange=$(ls -A raster_gaps/lean | grep -v -x -F -e Asked.lean -e Roots.lean -e Results.lean -e Said.txt -e translate.py -e check.py -e __pycache__ || true); [ -z "$strange" ] || { echo "a file in lean that build.sh does not know: $strange"; exit 1; }
for f in raster_gaps raster_gaps/lean watershed_texts zones areas trusted.py said.py $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#raster_gaps/#' raster_gaps/order.txt) raster_gaps/run.ml raster_gaps/said.txt raster_gaps/{marks,model,examples,effects,runner_test,breaks}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden, and for
# classes of OCaml, whose word stands in many comments here.
twice=$(sed 's#.*/##' raster_gaps/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat raster_gaps/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / raster_gaps/order.txt) run; do f=raster_gaps/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' raster_gaps/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 raster_gaps/run.ml)
[ "${run_sum%% *}" = a9a8c573213e29bb37701829c9bfd5a648da2341398a933531459b69ea97aaea ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# The files that come from native/watershed_texts are used as they are there: these are the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of another folder has changed: $file $sum"; exit 1; }; done <<END
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
END
# What Lean proves speaks of the text of root_plain.ml: lean/check.py translates it. It needs Mathlib and is a step of its own, so here stand the checksums of
# the files for which it passed. After a change to one of them lean/check.py has to pass, and then the line changes. The three files of native/lean are its tools.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file that lean/check.py has passed has changed, run it again: $file $sum"; exit 1; }; done <<END
10f1348c867b3c74da8c6b916a58d91fd4f5c524d5be060f987effad513b066f raster_gaps/root_plain.ml
db7c0bf74df50e983016cc3cc6a6d1c892e525e8013b745caa96eac915c7d969 raster_gaps/lean/Asked.lean
96539bfbd3cf988239eaf7395222c2625979b71e464374c2d59120aa26030f62 raster_gaps/lean/Roots.lean
1e408e78bb12b06587f50e45a7cad9969ece2db6270209544e6b1b36f1b87213 raster_gaps/lean/Results.lean
339e0be327cc613ec216a775cb0fa6ca31a036b50056594ce792f30f2e624e4a raster_gaps/lean/translate.py
2ec665a7f902d30509f36fe788dfe5c1278f5bd8d724194f9f27672f875f0a8d raster_gaps/lean/check.py
11e050769ecddece2c6d98ee1b89b0cf685a1a2341c8680903622361492db507 raster_gaps/lean/Said.txt
be57340803a9638287572715381f6d4398b5c4096b4080c5a859390083b57411 lean/look.py
a4f1fd9a12ea1cb9c8664832158c128e326da6613407a404b391c5b953c877fc lean/Look.lean
8adbbd0bff2ac4a326018ca3ad4146a509857289f86e1fb902658040d57f2894 lean/vox2lean.py
END
# The second program by another author is compared by against_reference.py. The build does not run it. It may be here with the one text that was read, whose
# checksum stands behind [reference=], and with no other.
reference=e4ad7ce7aa10fb137e56f2a4c2b6f0a3f4fd947e06d5f709268a0a6d1e061070
if [ -e raster_gaps/against_reference.py ] || [ -L raster_gaps/against_reference.py ]; then
  sum=$(shasum -a 256 raster_gaps/against_reference.py | cut -d ' ' -f 1); [ -n "$reference" ] && [ ! -L raster_gaps/against_reference.py ] && [ "$sum" = "$reference" ] || { echo "against_reference.py is another one: $sum"; exit 1; }; fi
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' raster_gaps/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input there is one line for each of its lines, each
# is right by the second statement, an input can be cut into lines in one way only, and no other lines are right. This last one has a premise, a fact about
# roots, which Lean proves. Then what the format says, and the laws that a reader of the raster expects. Each name is in full, so that nothing in the other
# files can stand for something else here.
cat > build/raster_gaps/contract.ml <<'END'
(* The types of the statements below. Each value of them is one of these, and each can be made of any parts: a text is a list of whole numbers of the machine, an
   input is a string of the machine, a word is a number, the mark or neither, and a place is a number. *)
let (text_of @ total) (l : int list) : Text_spec.text = l
let (parts_of_text @ total) (t : Text_spec.text) : int list = t
let (characters_of @ total) (b : char iarray) : Text_spec.characters = b
let (word_of @ total) (v : Bigint.t option option) : {w : Word_spec.word | w === (match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd)} = match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd
let (parts_of_word @ total) (w : Word_spec.word) : {v : Bigint.t option option | w === (match v with Some v -> Word_spec.Word v | None -> Word_spec.Odd)} = match w with Word_spec.Word v -> Some v | Word_spec.Odd -> None
let (place_of @ total) (i : int) : Json_program.place @ unique = { Json_program.from = i }
let (member_is @ total) (m : Json_spec.member) : bool =
  match m with Json_spec.Kind | Json_spec.Raster (_ : Bigint.t option list list) | Json_spec.Lowest (_ : Bigint.t) | Json_spec.Reaches (_ : Bigint.t option) | Json_spec.Ties (_ : Bigint.t) | Json_spec.Up (_ : Bigint.t) | Json_spec.Down (_ : Bigint.t) -> true
let (spaced_of @ total) (gap : Text_spec.text) (token : Token_spec.token) : Token_laws.spaced = { Token_laws.gap; token }
let (quarter_is @ total) (q : Rule_plain.quarter) : bool = match q with Rule_plain.Upper_left | Rule_plain.Lower_left | Rule_plain.Upper_right | Rule_plain.Lower_right -> true
let (asked_of @ total) (low : Bigint.t) (reach : Bigint.t option) (tie : Bigint.t) (a : Bigint.t) (b : Bigint.t) (wide : Bigint.t) (high : Bigint.t) : Gaps_spec.asked = { Gaps_spec.low; reach; tie; a; b; wide; high }

(* {1 The program} *)

(* The lines that the program gives, one after the other from a place on until there is none. *)
let rec (given @ total) (s : string) (p : {p : Json_program.place | 0 <= p.Json_program.from && p.Json_program.from <= Iarray.length (Vox_string_view.contents s)} @ unique) :
    {r : Text_spec.text list | r === Json_spec.line_answers (Text_spec.lines_from (Vox_string_view.contents s) p.Json_program.from)} =
  match Json_program.next s p with Json_program.Done -> [] | Json_program.Line (t, later) -> let more = given s later in t :: more
[@@decreases Stdlib.( - ) (Vox_string_view.length s) p.Json_program.from]
(* For every input: the input can be cut into the lines [l], and one line is given for each of them, which is right by the second statement for the values [replies l]:
   one list of values for each line. *)
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in r === Json_spec.line_answers l && Text_laws.cut_into b l && Line_laws.all_right l r (Line_laws.replies l)} =
  let r = given s (Json_program.first s) in
  ghost_ (let b = Vox_string_view.contents s in Text_laws.cut_told b; Line_laws.all_told (Text_spec.lines_from b 0)); r
let (no_other_cutting @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Line_laws.one_cutting b l m)
(* The same without any text: the values of the answer are right for the words of a line. *)
let (right_values @ total) (l : Word_spec.word list) : {u : unit | Rule_plain.right l (Question_spec.reply l)} = Rule_laws.reply_is_right l

(* {1 No other answer}  This needs one fact about roots, which is not proved in Vox: when a whole number is reached by the value of a gap, each smaller one is. It is the
   premise [falls]. root_plain.ml has its text once, as [falls_at] for given numbers and as a type for all, and lean/check.py translates both, so Lean proves this text.
   Here the type stands in full, and words.ml says what [falls_at] is. *)
let (falls_is @ total) (falls : ((a : Bigint.t) -> (b : Bigint.t) -> (k : Bigint.t) -> (t1 : Bigint.t) -> (m1 : Bigint.t) -> (n1 : Bigint.t) -> (t2 : Bigint.t) -> (m2 : Bigint.t) -> (n2 : Bigint.t) -> (t3 : Bigint.t) -> (m3 : Bigint.t) -> (n3 : Bigint.t) -> (t4 : Bigint.t) -> (m4 : Bigint.t) -> (n4 : Bigint.t) -> (h : Bigint.t) -> {u : unit | Root_plain.falls_at a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h}) @ total) : Root_plain.falls @ total = falls
let (no_other_values @ total) (falls : Root_plain.falls @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | Rule_plain.right l a}) (b : {b : Bigint.t option list | Rule_plain.right l b}) : {u : unit | a === b} = Rule_laws.one_answer falls l a b
let (no_other @ total) (falls : Root_plain.falls @ total) (l : Text_spec.text list) (x : Text_spec.text list) (a : {a : Bigint.t option list list | Line_laws.all_right l x a}) (y : Text_spec.text list) (b : {b : Bigint.t option list list | Line_laws.all_right l y b}) :
    {u : unit | x === y && a === b} = ghost_ (Line_laws.only_one falls l x a y b)

(* {1 The format}  Members in any order, written as JSON with blanks of any kind in front of each token and at the end, are read as these members. *)
let (written_is_read @ total) (l : {l : Json_spec.member list | Json_laws.are_members l && Bigint.( <= ) 1Z (Json_laws.size_of l) && Bigint.( <= ) (Json_laws.size_of l) 7Z})
    (t : {t : Token_laws.spaced list | Token_laws.are_apart t && Token_laws.only_tokens t === Token_spec.Brace :: Json_spec.put_members l}) (ending : {e : Text_spec.text | Token_laws.all_blank e}) :
    {u : unit | Json_spec.words_in (Token_laws.spaced_text t ending) === Json_spec.gathered l} =
  let s = Token_laws.spaced_text t ending in Token_laws.spaced_read t ending; Json_laws.written_is_read l; Json_spec.words_in_def s; Json_spec.words_said_def (Token_spec.tokens s); Token_spec.tokens_def s
(* A line has words only when its tokens are those of a whole question. *)
let (read_is_written @ total) (t : Text_spec.text) :
    {u : unit | match Json_spec.members_in (Token_spec.tokens t) with
      | None -> Json_spec.words_in t === []
      | Some l -> Json_laws.are_members l && Token_spec.tokens t === Token_spec.Brace :: Json_spec.put_members l && Json_spec.words_in t === Json_spec.gathered l && (Json_plain.is_whole l || Json_spec.words_in t === [])} =
  let k = Token_spec.tokens t in Json_laws.read_is_written k; Json_spec.words_in_def t; Json_spec.words_said_def k; match Json_spec.members_in k with None -> () | Some l -> Member_laws.gathered_is l
(* Its words are a question by the second statement exactly when each of the seven members is there once and the rows have one length. *)
let (whole_is_question @ total) (l : {l : Json_spec.member list | Json_laws.are_members l}) : {u : unit | Rule_plain.is_question (Json_spec.gathered l) === Json_plain.is_whole l} = Member_laws.whole_is_question l
(* What each member says stands at its place among the words, whatever the order of the members, and so does each cell. *)
let (member_at_its_place @ total) (l : {l : Json_spec.member list | Json_plain.is_whole l}) (m : {m : Json_spec.member | Member_laws.stands_in m l}) : {u : unit | Member_laws.says_words m (Json_spec.gathered l)} = ghost_ (Member_laws.places_told l m)
let (cell_at_its_place @ total) (l : {l : Json_spec.member list | Json_plain.is_whole l}) (rows : {r : Bigint.t option list list | Member_laws.stands_in (Json_spec.Raster r) l})
    (x : {x : Bigint.t | Bigint.( <= ) 0Z x && Bigint.( < ) x (Json_plain.first_length rows)}) (y : {y : Bigint.t | Bigint.( <= ) 0Z y && Bigint.( < ) y (Json_plain.number_of_rows rows)}) :
    {u : unit | Plain.word_at (Json_spec.gathered l) (Rule_plain.place (Json_spec.gathered l) x y) === Json_plain.in_rows rows x y} =
  ghost_ (let w = Json_spec.gathered l in Member_laws.cell_told l rows x y; Member_laws.places_told l (Json_spec.Raster rows); Member_laws.says_words_def (Json_spec.Raster rows) w; Rule_plain.place_def w x y; Rule_plain.wide_def w; Plain.number_at_def w 5Z)

(* {1 What a reader expects} *)

(* In every answer with a raster each cell has the value and the mark of the rule, and there are as many as cells. *)
let (each_cell @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | Rule_plain.right l a && Heart_laws.is_answered a}) (x : {x : Bigint.t | Bigint.( <= ) 0Z x && Bigint.( < ) x (Rule_plain.wide l)}) (y : {y : Bigint.t | Bigint.( <= ) 0Z y && Bigint.( < ) y (Rule_plain.high l)}) :
    {u : unit | Rule_plain.cell_right l x y (Plain.out a (Rule_plain.spot l x y)) (Plain.out a (Bigint.( + ) (Rule_plain.spot l x y) 1Z)) && Plain.size a === Bigint.( + ) 1Z (Bigint.( * ) 2Z (Bigint.( * ) (Rule_plain.wide l) (Rule_plain.high l)))} = Heart_laws.each_cell l a x y
(* No valid cell of a quarter is nearer than the smallest distance, and one has it. It is 0, for an empty quarter, exactly when none is in reach. *)
let (no_nearer_cell @ total) (l : Word_spec.word list) (i : Bigint.t) (j : {j : Bigint.t | not (Rule_plain.is_valid l i j)}) (q : Rule_plain.quarter) (x : {x : Bigint.t | Bigint.( <= ) 0Z x && Bigint.( < ) x (Rule_plain.wide l)})
    (y : {y : Bigint.t | Bigint.( <= ) 0Z y && Bigint.( < ) y (Rule_plain.high l) && Rule_plain.is_valid l x y && Rule_plain.in_quarter q i j x y}) :
    {u : unit | let p = Rule_plain.nearest l i j q in let d = Rule_plain.distance i j x y in let far = Bigint.( * ) (Rule_plain.reach l) (Rule_plain.reach l) in
      Bigint.( <= ) 0Z p && Bigint.( <= ) p far && (if Bigint.( <= ) d far then Bigint.( <= ) 1Z p && Bigint.( <= ) p d else p === 0Z || Bigint.( < ) p d)} = Heart_laws.nearest_told l i j q x y
let (one_has_it @ total) (l : Word_spec.word list) (i : Bigint.t) (j : Bigint.t) (q : Rule_plain.quarter) : {u : unit | let p = Rule_plain.nearest l i j q in p === 0Z || (Bigint.( <= ) 1Z p && Bigint.( <= ) 1Z (Rule_plain.count l i j q p Rule_plain.All))} =
  Rule_plain.nearest_def l i j q; Heart_laws.first_within l i j q 1Z (Bigint.( * ) (Rule_plain.reach l) (Rule_plain.reach l))
(* One valid cell in reach, in any quarter, is enough for a number. *)
let (reached_is_filled @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | Rule_plain.right l a && Heart_laws.is_answered a}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Rule_plain.wide l)}) (j : {j : Bigint.t | Bigint.( <= ) 0Z j && Bigint.( < ) j (Rule_plain.high l)})
    (q : Rule_plain.quarter) (x : {x : Bigint.t | Bigint.( <= ) 0Z x && Bigint.( < ) x (Rule_plain.wide l)})
    (y : {y : Bigint.t | Bigint.( <= ) 0Z y && Bigint.( < ) y (Rule_plain.high l) && Rule_plain.is_valid l x y && Rule_plain.in_quarter q i j x y && Bigint.( <= ) (Rule_plain.distance i j x y) (Bigint.( * ) (Rule_plain.reach l) (Rule_plain.reach l))}) :
    {u : unit | not (Rule_plain.is_just (Plain.out a (Bigint.( + ) (Rule_plain.spot l i j) 1Z)) 2Z) && not (Plain.out a (Rule_plain.spot l i j) === None)} = Heart_laws.reached_is_filled l a i j q x y
(* A valid cell comes back with the mark 0 and its own number, scaled and rounded once, whatever the others hold. *)
let (valid_is_kept @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | Rule_plain.right l a && Heart_laws.is_answered a}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Rule_plain.wide l)})
    (j : {j : Bigint.t | Bigint.( <= ) 0Z j && Bigint.( < ) j (Rule_plain.high l) && Rule_plain.is_valid l i j}) :
    {u : unit | Rule_plain.is_just (Plain.out a (Bigint.( + ) (Rule_plain.spot l i j) 1Z)) 0Z
      && (match Plain.out a (Rule_plain.spot l i j) with
          | Some k -> Plain.is_nearest (Bigint.( * ) (Rule_plain.value_at l i j) (Plain.number_at l 3Z)) (Plain.number_at l 4Z) k && (not (Plain.number_at l 3Z === 1Z) || not (Plain.number_at l 4Z === 1Z) || k === Rule_plain.value_at l i j)
          | None -> false)} = Heart_laws.valid_is_kept l a i j
(* What a gap holds changes nothing: M in the place of a number below [low], such a number in the place of M, or one for another. *)
let (gap_is_gap @ total) (q : Gaps_spec.asked) (cells : Word_spec.word list) (p : {p : Bigint.t | Bigint.( <= ) 0Z p && Heart_laws.is_gap q.Gaps_spec.low (Plain.word_at cells p)}) (w : {w : Word_spec.word | Heart_laws.is_gap q.Gaps_spec.low w}) :
    {u : unit | Question_spec.reply (Heart_laws.line_of q (Heart_laws.put cells p w)) === Question_spec.reply (Heart_laws.line_of q cells)} = Heart_laws.gap_is_gap q cells p w

(* {1 For lean/Asked.lean}  What [sum_right] and [largest_right] ask for is met by the numbers that the second statement has for each quarter of each gap: top, many
   and squared stand for t, m and n there, and the numbers at places 3 and 4 for a and b. [many] is 0 exactly for an empty quarter. *)
let (for_lean @ total) (l : Word_spec.word list) (a : {a : Bigint.t option list | Rule_plain.right l a && Heart_laws.is_answered a}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Rule_plain.wide l)})
    (j : {j : Bigint.t | Bigint.( <= ) 0Z j && Bigint.( < ) j (Rule_plain.high l) && not (Rule_plain.is_valid l i j)}) (q : Rule_plain.quarter) :
    {u : unit | let t_ = Rule_plain.top l i j q in let m = Rule_plain.many l i j q in let n = Rule_plain.squared l i j q in Bigint.( <= ) 1Z (Plain.number_at l 3Z) && Bigint.( <= ) 1Z (Plain.number_at l 4Z)
      && Bigint.( <= ) 1Z n && ((m === 0Z && t_ === 0Z) || Bigint.( <= ) 1Z m) && (m === 0Z) === (Rule_plain.nearest l i j q === 0Z)} = Heart_laws.for_lean l a i j q
END
# What each word of the second statement, of the format and of the laws says, by an equation for all its arguments: the limits, the places of the numbers, the
# quarters and the order of the refusals are here. So a second statement that says less, or another limit, ends the build, also when the definition has the
# same mistake. Only Bigint is opened, for the signs of arithmetic, and no file of the proof gives another thing one of its names.
cat > build/raster_gaps/words.ml <<'END'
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
let (sign_is @ total) (x : t) : {ok : unit | Root_plain.sign x === (if 0Z < x then 1Z else if x < 0Z then 0Z - 1Z else 0Z)} = Root_plain.sign_def x
let (sign_two_is @ total) (p : t) (m : t) (q : t) (n : t) : {ok : unit | Root_plain.sign_two p m q n === (Root_plain.sign (Root_plain.sign p * (p * p * m) + Root_plain.sign q * (q * q * n)))} = Root_plain.sign_two_def p m q n
let (joined_is @ total) (s : t) (u : t) (d : t) : {ok : unit | Root_plain.joined s u d === (if 0Z <= s * u then Root_plain.sign (s + u) else s * d)} = Root_plain.joined_def s u d
let (sign_three_is @ total) (p : t) (q : t) (m : t) (r : t) (n : t) : {ok : unit | Root_plain.sign_three p q m r n === (Root_plain.joined (Root_plain.sign p) (Root_plain.sign_two q m r n) (Root_plain.sign_two (p * p - q * q * m - r * r * n) 1Z (0Z - 2Z * (q * r)) (m * n)))} = Root_plain.sign_three_def p q m r n
let (sign_four_is @ total) (p : t) (k : t) (q : t) (l : t) (r : t) (m : t) (s : t) (n : t) : {ok : unit | Root_plain.sign_four p k q l r m s n === (Root_plain.joined (Root_plain.sign_two p k q l) (Root_plain.sign_two r m s n) (Root_plain.sign_three (p * p * k + q * q * l - r * r * m - s * s * n) (2Z * (p * q)) (k * l) (0Z - 2Z * (r * s)) (m * n)))} = Root_plain.sign_four_def p k q l r m s n
let (lead_is @ total) (a : t) (b : t) (k : t) (t_ : t) (m : t) : {ok : unit | Root_plain.lead a b k t_ m === (2Z * (a * t_) - (2Z * k - 1Z) * (b * m))} = Root_plain.lead_def a b k t_ m
let (under_is @ total) (m : t) (n : t) : {ok : unit | Root_plain.under m n === (if m = 0Z then 1Z else m * n)} = Root_plain.under_def m n
let (reaches_is @ total) (a : t) (b : t) (k : t) (t1 : t) (m1 : t) (n1 : t) (t2 : t) (m2 : t) (n2 : t) (t3 : t) (m3 : t) (n3 : t) (t4 : t) (m4 : t) (n4 : t) : {ok : unit | Root_plain.reaches a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 === (0Z <= Root_plain.sign_four (Root_plain.lead a b k t1 m1 * (Root_plain.under m2 n2 * Root_plain.under m3 n3 * Root_plain.under m4 n4)) n1 (Root_plain.lead a b k t2 m2 * (Root_plain.under m1 n1 * Root_plain.under m3 n3 * Root_plain.under m4 n4)) n2
    (Root_plain.lead a b k t3 m3 * (Root_plain.under m1 n1 * Root_plain.under m2 n2 * Root_plain.under m4 n4)) n3 (Root_plain.lead a b k t4 m4 * (Root_plain.under m1 n1 * Root_plain.under m2 n2 * Root_plain.under m3 n3)) n4)} = Root_plain.reaches_def a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4
let (is_largest_is @ total) (a : t) (b : t) (k : t) (t1 : t) (m1 : t) (n1 : t) (t2 : t) (m2 : t) (n2 : t) (t3 : t) (m3 : t) (n3 : t) (t4 : t) (m4 : t) (n4 : t) : {ok : unit | Root_plain.is_largest a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 === (Root_plain.reaches a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 && not (Root_plain.reaches a b (k + 1Z) t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4))} = Root_plain.is_largest_def a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4
let (is_quarter_is @ total) (t_ : t) (m : t) (n : t) : {ok : unit | Root_plain.is_quarter t_ m n === (1Z <= n && ((m = 0Z && t_ = 0Z) || 1Z <= m))} = Root_plain.is_quarter_def t_ m n
let (falls_at_is @ total) (a : t) (b : t) (k : t) (t1 : t) (m1 : t) (n1 : t) (t2 : t) (m2 : t) (n2 : t) (t3 : t) (m3 : t) (n3 : t) (t4 : t) (m4 : t) (n4 : t) (h : t) : {ok : unit | Root_plain.falls_at a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h === (not (1Z <= a && 1Z <= b && (Root_plain.is_quarter t1 m1 n1 && Root_plain.is_quarter t2 m2 n2 && Root_plain.is_quarter t3 m3 n3 && Root_plain.is_quarter t4 m4 n4) && k <= h && Root_plain.reaches a b h t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4) || Root_plain.reaches a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4)} = Root_plain.falls_at_def a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h
let (wide_is @ total) (l : Word_spec.word list) : {ok : unit | Rule_plain.wide l === (Plain.number_at l 5Z)} = Rule_plain.wide_def l
let (high_is @ total) (l : Word_spec.word list) : {ok : unit | Rule_plain.high l === (Plain.number_at l 6Z)} = Rule_plain.high_def l
let (place_is @ total) (l : Word_spec.word list) (x : t) (y : t) : {ok : unit | Rule_plain.place l x y === (7Z + y * Rule_plain.wide l + x)} = Rule_plain.place_def l x y
let (odd_words_is @ total) (l : Word_spec.word list) : {ok : unit | Rule_plain.odd_words l === (match l with [] -> 0Z | w :: r -> Rule_plain.odd_words r + (match w with Word_spec.Odd -> 1Z | Word_spec.Word _ -> 0Z))} = Rule_plain.odd_words_def l
let (is_question_is @ total) (l : Word_spec.word list) : {ok : unit | Rule_plain.is_question l === (Rule_plain.odd_words l = 0Z && Plain.is_number l 0Z && Plain.is_number l 2Z && Plain.is_number l 3Z && Plain.is_number l 4Z && Plain.is_number l 5Z && Plain.is_number l 6Z
  && not (Plain.outside 0Z (Plain.number_at l 2Z) 2Z) && 0Z <= Rule_plain.wide l && 0Z <= Rule_plain.high l && Plain.amount l = 7Z + Rule_plain.wide l * Rule_plain.high l)} = Rule_plain.is_question_def l
let (bad_size_is @ total) (l : Word_spec.word list) : {ok : unit | Rule_plain.bad_size l === (Plain.outside 1Z (Rule_plain.wide l) 4_000Z || Plain.outside 1Z (Rule_plain.high l) 4_000Z)} = Rule_plain.bad_size_def l
let (bad_reach_is @ total) (l : Word_spec.word list) : {ok : unit | Rule_plain.bad_reach l === (Plain.is_number l 1Z && Plain.outside 1Z (Plain.number_at l 1Z) 10_000Z)} = Rule_plain.bad_reach_def l
let (too_far_is @ total) (v : t) : {ok : unit | Rule_plain.too_far v === (Plain.outside (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z)} = Rule_plain.too_far_def v
let (bad_value_is @ total) (l : Word_spec.word list) (i : t) (stop : t) : {ok : unit | Rule_plain.bad_value l i stop === (i < stop && ((Plain.is_number l i && Rule_plain.too_far (Plain.number_at l i)) || Rule_plain.bad_value l (i + 1Z) stop))} = Rule_plain.bad_value_def l i stop
let (bad_scale_is @ total) (l : Word_spec.word list) : {ok : unit | Rule_plain.bad_scale l === (Plain.outside 1Z (Plain.number_at l 3Z) 1_000_000_000Z || Plain.outside 1Z (Plain.number_at l 4Z) 1_000_000_000Z)} = Rule_plain.bad_scale_def l
let (is_valid_is @ total) (l : Word_spec.word list) (x : t) (y : t) : {ok : unit | Rule_plain.is_valid l x y === (Plain.is_number l (Rule_plain.place l x y) && Plain.number_at l 0Z <= Plain.number_at l (Rule_plain.place l x y))} = Rule_plain.is_valid_def l x y
let (value_at_is @ total) (l : Word_spec.word list) (x : t) (y : t) : {ok : unit | Rule_plain.value_at l x y === (Plain.number_at l (Rule_plain.place l x y))} = Rule_plain.value_at_def l x y
let (in_quarter_is @ total) (q : Rule_plain.quarter) (i : t) (j : t) (x : t) (y : t) : {ok : unit | Rule_plain.in_quarter q i j x y === (match q with Rule_plain.Upper_left -> x <= i && y <= j | Rule_plain.Lower_left -> x <= i && j < y | Rule_plain.Upper_right -> i < x && y <= j | Rule_plain.Lower_right -> i < x && j < y)} = Rule_plain.in_quarter_def q i j x y
let (distance_is @ total) (i : t) (j : t) (x : t) (y : t) : {ok : unit | Rule_plain.distance i j x y === ((x - i) * (x - i) + (y - j) * (y - j))} = Rule_plain.distance_def i j x y
let (steps_is @ total) (u : t) (v : t) : {ok : unit | Rule_plain.steps u v === (if u < v then v - u else u - v)} = Rule_plain.steps_def u v
let (is_among_is @ total) (m : Rule_plain.among) (i : t) (j : t) (x : t) (y : t) : {ok : unit | Rule_plain.is_among m i j x y === (match m with Rule_plain.All -> true | Rule_plain.Columns_off d -> Rule_plain.steps i x = d | Rule_plain.Rows_off d -> Rule_plain.steps j y = d)} = Rule_plain.is_among_def m i j x y
let (is_picked_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (m : Rule_plain.among) (x : t) (y : t) : {ok : unit | Rule_plain.is_picked l i j q n m x y === (Rule_plain.is_valid l x y && Rule_plain.in_quarter q i j x y && Rule_plain.distance i j x y = n && Rule_plain.is_among m i j x y)} = Rule_plain.is_picked_def l i j q n m x y
let (count_in_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (m : Rule_plain.among) (x : t) (y : t) : {ok : unit | Rule_plain.count_in l i j q n m x y === (if y < 0Z then 0Z else Rule_plain.count_in l i j q n m x (y - 1Z) + (if Rule_plain.is_picked l i j q n m x y then 1Z else 0Z))} = Rule_plain.count_in_def l i j q n m x y
let (sum_in_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (m : Rule_plain.among) (x : t) (y : t) : {ok : unit | Rule_plain.sum_in l i j q n m x y === (if y < 0Z then 0Z else Rule_plain.sum_in l i j q n m x (y - 1Z) + (if Rule_plain.is_picked l i j q n m x y then Rule_plain.value_at l x y else 0Z))} = Rule_plain.sum_in_def l i j q n m x y
let (count_to_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (m : Rule_plain.among) (x : t) : {ok : unit | Rule_plain.count_to l i j q n m x === (if x < 0Z then 0Z else Rule_plain.count_to l i j q n m (x - 1Z) + Rule_plain.count_in l i j q n m x (Rule_plain.high l - 1Z))} = Rule_plain.count_to_def l i j q n m x
let (sum_to_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (m : Rule_plain.among) (x : t) : {ok : unit | Rule_plain.sum_to l i j q n m x === (if x < 0Z then 0Z else Rule_plain.sum_to l i j q n m (x - 1Z) + Rule_plain.sum_in l i j q n m x (Rule_plain.high l - 1Z))} = Rule_plain.sum_to_def l i j q n m x
let (count_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (m : Rule_plain.among) : {ok : unit | Rule_plain.count l i j q n m === (Rule_plain.count_to l i j q n m (Rule_plain.wide l - 1Z))} = Rule_plain.count_def l i j q n m
let (total_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (m : Rule_plain.among) : {ok : unit | Rule_plain.total l i j q n m === (Rule_plain.sum_to l i j q n m (Rule_plain.wide l - 1Z))} = Rule_plain.total_def l i j q n m
let (reach_is @ total) (l : Word_spec.word list) : {ok : unit | Rule_plain.reach l === (if Plain.is_number l 1Z then Plain.number_at l 1Z else if Rule_plain.high l <= Rule_plain.wide l then Rule_plain.wide l else Rule_plain.high l)} = Rule_plain.reach_def l
let (nearest_from_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (last : t) : {ok : unit | Rule_plain.nearest_from l i j q n last === (if last < n then 0Z else if 1Z <= Rule_plain.count l i j q n Rule_plain.All then n else Rule_plain.nearest_from l i j q (n + 1Z) last)} = Rule_plain.nearest_from_def l i j q n last
let (nearest_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) : {ok : unit | Rule_plain.nearest l i j q === (Rule_plain.nearest_from l i j q 1Z (Rule_plain.reach l * Rule_plain.reach l))} = Rule_plain.nearest_def l i j q
let (fewest_columns_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (d : t) : {ok : unit | Rule_plain.fewest_columns l i j q n d === (if n < d then d else if 1Z <= Rule_plain.count l i j q n (Rule_plain.Columns_off d) then d else Rule_plain.fewest_columns l i j q n (d + 1Z))} = Rule_plain.fewest_columns_def l i j q n d
let (fewest_rows_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) (d : t) : {ok : unit | Rule_plain.fewest_rows l i j q n d === (if n < d then d else if 1Z <= Rule_plain.count l i j q n (Rule_plain.Rows_off d) then d else Rule_plain.fewest_rows l i j q n (d + 1Z))} = Rule_plain.fewest_rows_def l i j q n d
let (chosen_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) (n : t) : {ok : unit | Rule_plain.chosen l i j q n === (if Plain.number_at l 2Z = 0Z then Rule_plain.All else if Plain.number_at l 2Z = 1Z then Rule_plain.Columns_off (Rule_plain.fewest_columns l i j q n 0Z) else Rule_plain.Rows_off (Rule_plain.fewest_rows l i j q n 0Z))} = Rule_plain.chosen_def l i j q n
let (top_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) : {ok : unit | Rule_plain.top l i j q === (let n = Rule_plain.nearest l i j q in if n = 0Z then 0Z else Rule_plain.total l i j q n (Rule_plain.chosen l i j q n))} = Rule_plain.top_def l i j q
let (many_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) : {ok : unit | Rule_plain.many l i j q === (let n = Rule_plain.nearest l i j q in if n = 0Z then 0Z else Rule_plain.count l i j q n (Rule_plain.chosen l i j q n))} = Rule_plain.many_def l i j q
let (squared_is @ total) (l : Word_spec.word list) (i : t) (j : t) (q : Rule_plain.quarter) : {ok : unit | Rule_plain.squared l i j q === (let n = Rule_plain.nearest l i j q in if n = 0Z then 1Z else n)} = Rule_plain.squared_def l i j q
let (no_quarter_is @ total) (l : Word_spec.word list) (i : t) (j : t) : {ok : unit | Rule_plain.no_quarter l i j === (Rule_plain.nearest l i j Rule_plain.Upper_left = 0Z && Rule_plain.nearest l i j Rule_plain.Lower_left = 0Z && Rule_plain.nearest l i j Rule_plain.Upper_right = 0Z && Rule_plain.nearest l i j Rule_plain.Lower_right = 0Z)} = Rule_plain.no_quarter_def l i j
let (is_filled_is @ total) (l : Word_spec.word list) (i : t) (j : t) (k : t) : {ok : unit | Rule_plain.is_filled l i j k === (Root_plain.is_largest (Plain.number_at l 3Z) (Plain.number_at l 4Z) k (Rule_plain.top l i j Rule_plain.Upper_left) (Rule_plain.many l i j Rule_plain.Upper_left) (Rule_plain.squared l i j Rule_plain.Upper_left) (Rule_plain.top l i j Rule_plain.Lower_left) (Rule_plain.many l i j Rule_plain.Lower_left) (Rule_plain.squared l i j Rule_plain.Lower_left)
    (Rule_plain.top l i j Rule_plain.Upper_right) (Rule_plain.many l i j Rule_plain.Upper_right) (Rule_plain.squared l i j Rule_plain.Upper_right) (Rule_plain.top l i j Rule_plain.Lower_right) (Rule_plain.many l i j Rule_plain.Lower_right) (Rule_plain.squared l i j Rule_plain.Lower_right))} = Rule_plain.is_filled_def l i j k
let (is_just_is @ total) (x : t option) (v : t) : {ok : unit | Rule_plain.is_just x v === (match x with Some w -> w = v | None -> false)} = Rule_plain.is_just_def x v
let (cell_right_is @ total) (l : Word_spec.word list) (i : t) (j : t) (v : t option) (m : t option) : {ok : unit | Rule_plain.cell_right l i j v m === (if Rule_plain.is_valid l i j then Rule_plain.is_just m 0Z && (match v with Some k -> Plain.is_nearest (Rule_plain.value_at l i j * Plain.number_at l 3Z) (Plain.number_at l 4Z) k | None -> false)
  else if Rule_plain.no_quarter l i j then Rule_plain.is_just m 2Z && (match v with Some _ -> false | None -> true)
  else Rule_plain.is_just m 1Z && (match v with Some k -> Rule_plain.is_filled l i j k | None -> false))} = Rule_plain.cell_right_def l i j v m
let (spot_is @ total) (l : Word_spec.word list) (i : t) (j : t) : {ok : unit | Rule_plain.spot l i j === (1Z + 2Z * (j * Rule_plain.wide l + i))} = Rule_plain.spot_def l i j
let (row_right_is @ total) (l : Word_spec.word list) (a : t option list) (j : t) (i : t) : {ok : unit | Rule_plain.row_right l a j i === (Rule_plain.wide l <= i || (Rule_plain.cell_right l i j (Plain.out a (Rule_plain.spot l i j)) (Plain.out a (Rule_plain.spot l i j + 1Z)) && Rule_plain.row_right l a j (i + 1Z)))} = Rule_plain.row_right_def l a j i
let (rows_right_is @ total) (l : Word_spec.word list) (a : t option list) (j : t) : {ok : unit | Rule_plain.rows_right l a j === (Rule_plain.high l <= j || (Rule_plain.row_right l a j 0Z && Rule_plain.rows_right l a (j + 1Z)))} = Rule_plain.rows_right_def l a j
let (raster_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.raster_right l a === (Plain.gives a 0Z 0Z && Plain.size a = 1Z + 2Z * (Rule_plain.wide l * Rule_plain.high l) && Rule_plain.rows_right l a 0Z)} = Rule_plain.raster_right_def l a
let (right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (if not (Rule_plain.is_question l) then Plain.alone a 2Z
  else if Rule_plain.bad_size l then Plain.alone a 11Z
  else if Rule_plain.bad_reach l then Plain.alone a 12Z
  else if Rule_plain.too_far (Plain.number_at l 0Z) then Plain.alone a 13Z
  else if Rule_plain.bad_value l 7Z (Plain.amount l) then Plain.alone a 14Z
  else if Rule_plain.bad_scale l then Plain.alone a 15Z
  else Rule_plain.raster_right l a)} = Rule_plain.right_def l a
let (kind_of_is @ total) (m : Json_spec.member) : {ok : unit | Json_plain.kind_of m === (match m with Json_spec.Kind -> 0Z | Json_spec.Raster _ -> 1Z | Json_spec.Lowest _ -> 2Z | Json_spec.Reaches _ -> 3Z | Json_spec.Ties _ -> 4Z | Json_spec.Up _ -> 5Z | Json_spec.Down _ -> 6Z)} = Json_plain.kind_of_def m
let (times_is @ total) (k : t) (l : Json_spec.member list) : {ok : unit | Json_plain.times k l === (match l with [] -> 0Z | m :: r -> Json_plain.times k r + (if Json_plain.kind_of m = k then 1Z else 0Z))} = Json_plain.times_def k l
let (once_each_is @ total) (l : Json_spec.member list) : {ok : unit | Json_plain.once_each l === (Json_plain.times 0Z l = 1Z && Json_plain.times 1Z l = 1Z && Json_plain.times 2Z l = 1Z && Json_plain.times 3Z l = 1Z && Json_plain.times 4Z l = 1Z && Json_plain.times 5Z l = 1Z && Json_plain.times 6Z l = 1Z)} = Json_plain.once_each_def l
let (row_length_is @ total) (w : t option list) : {ok : unit | Json_plain.row_length w === (match w with [] -> 0Z | _ :: r -> Json_plain.row_length r + 1Z)} = Json_plain.row_length_def w
let (rows_have_is @ total) (n : t) (rows : t option list list) : {ok : unit | Json_plain.rows_have n rows === (match rows with [] -> true | w :: r -> Json_plain.row_length w = n && Json_plain.rows_have n r)} = Json_plain.rows_have_def n rows
let (first_length_is @ total) (rows : t option list list) : {ok : unit | Json_plain.first_length rows === (match rows with [] -> 0Z | w :: _ -> Json_plain.row_length w)} = Json_plain.first_length_def rows
let (number_of_rows_is @ total) (rows : t option list list) : {ok : unit | Json_plain.number_of_rows rows === (match rows with [] -> 0Z | _ :: r -> Json_plain.number_of_rows r + 1Z)} = Json_plain.number_of_rows_def rows
let (all_even_is @ total) (l : Json_spec.member list) : {ok : unit | Json_plain.all_even l === (match l with [] -> true | m :: r -> (match m with Json_spec.Raster rows -> Json_plain.rows_have (Json_plain.first_length rows) rows | _ -> true) && Json_plain.all_even r)} = Json_plain.all_even_def l
let (is_whole_is @ total) (l : Json_spec.member list) : {ok : unit | Json_plain.is_whole l === (Json_plain.once_each l && Json_plain.all_even l)} = Json_plain.is_whole_def l
let (in_row_is @ total) (w : t option list) (x : t) : {ok : unit | Json_plain.in_row w x === (match w with [] -> Word_spec.Odd | v :: r -> if x <= 0Z then Word_spec.Word v else Json_plain.in_row r (x - 1Z))} = Json_plain.in_row_def w x
let (in_rows_is @ total) (rows : t option list list) (x : t) (y : t) : {ok : unit | Json_plain.in_rows rows x y === (match rows with [] -> Word_spec.Odd | w :: r -> if y <= 0Z then Json_plain.in_row w x else Json_plain.in_rows r x (y - 1Z))} = Json_plain.in_rows_def rows x y
let (row_at_is @ total) (w : t) (a : t option list) (o : t) (x : t) : {ok : unit | Json_plain.row_at w a o x === (if w <= x then [] else Plain.out a (o + 2Z * x) :: Json_plain.row_at w a o (x + 1Z))} = Json_plain.row_at_def w a o x
let (rows_at_is @ total) (w : t) (h : t) (a : t option list) (o : t) (y : t) : {ok : unit | Json_plain.rows_at w h a o y === (if h <= y then [] else Json_plain.row_at w a (o + 2Z * (y * w)) 0Z :: Json_plain.rows_at w h a o (y + 1Z))} = Json_plain.rows_at_def w h a o y
let (answer_tokens_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Json_plain.answer_tokens l a === (if Plain.gives a 0Z 0Z then
    Token_spec.Brace :: Token_spec.Name Token_spec.Values :: Token_spec.Colon :: Token_spec.Bracket :: Json_spec.put_rows (Json_plain.rows_at (Rule_plain.wide l) (Rule_plain.high l) a 1Z 0Z) (Token_spec.Comma :: Token_spec.Name Token_spec.Marks :: Token_spec.Colon :: Token_spec.Bracket :: Json_spec.put_rows (Json_plain.rows_at (Rule_plain.wide l) (Rule_plain.high l) a 2Z 0Z) [ Token_spec.Brace_end ])
  else if Plain.gives a 0Z 2Z then [ Token_spec.Null ]
  else [ Token_spec.Brace; Token_spec.Name Token_spec.Refused; Token_spec.Colon; Token_spec.Name (Token_spec.Refusal (Plain.value a 0Z)); Token_spec.Brace_end ])} = Json_plain.answer_tokens_def l a
let (onto_is @ total) (front : ('a : immutable_data) list) (l : ('a : immutable_data) list) : {ok : unit | Json_spec.onto front l === (match front with [] -> l | v :: r -> Json_spec.onto r (v :: l))} = Json_spec.onto_def front l
let (value_in_is @ total) (k : Token_spec.token) : {ok : unit | Json_spec.value_in k === (match k with Token_spec.Null -> Some None | Token_spec.Number v -> Some (Some v) | _ -> None)} = Json_spec.value_in_def k
let (empty_rows_is @ total) (front : t option list list) (l : Token_spec.token list) : {ok : unit | Json_spec.empty_rows front l === (match l with
  | Token_spec.Bracket :: Token_spec.Bracket_end :: s :: r -> (match s with Token_spec.Comma -> Json_spec.empty_rows ([] :: front) r | Token_spec.Bracket_end -> Some { Json_spec.rows = Json_spec.onto front [ [] ]; after = r } | _ -> None)
  | _ -> None)} = Json_spec.empty_rows_def front l
let (full_rows_is @ total) (row : t option list) (front : t option list list) (l : Token_spec.token list) : {ok : unit | Json_spec.full_rows row front l === (match l with
  | k :: s :: r ->
    (match Json_spec.value_in k with
      | None -> None
      | Some v ->
        (match s with
          | Token_spec.Comma -> Json_spec.full_rows (v :: row) front r
          | Token_spec.Bracket_end ->
            let row = Json_spec.onto row [ v ] in
            (match r with Token_spec.Bracket_end :: r -> Some { Json_spec.rows = Json_spec.onto front [ row ]; after = r } | Token_spec.Comma :: Token_spec.Bracket :: r -> Json_spec.full_rows [] (row :: front) r | _ -> None)
          | _ -> None))
  | _ -> None)} = Json_spec.full_rows_def row front l
let (rows_in_is @ total) (l : Token_spec.token list) : {ok : unit | Json_spec.rows_in l === (match l with
  | Token_spec.Bracket :: r -> (match r with Token_spec.Bracket_end :: r -> Some { Json_spec.rows = []; after = r } | Token_spec.Bracket :: Token_spec.Bracket_end :: _ -> Json_spec.empty_rows [] r | Token_spec.Bracket :: r -> Json_spec.full_rows [] [] r | _ -> None)
  | _ -> None)} = Json_spec.rows_in_def l
let (member_in_is @ total) (l : Token_spec.token list) : {ok : unit | Json_spec.member_in l === (match l with
  | Token_spec.Name k :: Token_spec.Colon :: r ->
    (match k with
      | Token_spec.Cells -> (match Json_spec.rows_in r with Some g -> Some { Json_spec.member = Json_spec.Raster g.Json_spec.rows; behind = g.Json_spec.after } | None -> None)
      | Token_spec.Question -> (match r with Token_spec.Name Token_spec.Gaps :: r -> Some { Json_spec.member = Json_spec.Kind; behind = r } | _ -> None)
      | Token_spec.Low -> (match r with Token_spec.Number v :: r -> Some { Json_spec.member = Json_spec.Lowest v; behind = r } | _ -> None)
      | Token_spec.Reach -> (match r with Token_spec.Number v :: r -> Some { Json_spec.member = Json_spec.Reaches (Some v); behind = r } | Token_spec.Name Token_spec.Size :: r -> Some { Json_spec.member = Json_spec.Reaches None; behind = r } | _ -> None)
      | Token_spec.Tie -> (match r with Token_spec.Name Token_spec.Mean :: r -> Some { Json_spec.member = Json_spec.Ties 0Z; behind = r } | Token_spec.Name Token_spec.Column :: r -> Some { Json_spec.member = Json_spec.Ties 1Z; behind = r } | Token_spec.Name Token_spec.Row :: r -> Some { Json_spec.member = Json_spec.Ties 2Z; behind = r } | _ -> None)
      | Token_spec.Scale_a -> (match r with Token_spec.Number v :: r -> Some { Json_spec.member = Json_spec.Up v; behind = r } | _ -> None)
      | Token_spec.Scale_b -> (match r with Token_spec.Number v :: r -> Some { Json_spec.member = Json_spec.Down v; behind = r } | _ -> None)
      | Token_spec.Gaps | Token_spec.Size | Token_spec.Mean | Token_spec.Column | Token_spec.Row | Token_spec.Values | Token_spec.Marks | Token_spec.Refused | Token_spec.Refusal _ -> None)
  | _ -> None)} = Json_spec.member_in_def l
let (members_from_is @ total) (n : t) (l : Token_spec.token list) : {ok : unit | Json_spec.members_from n l === (if n <= 0Z then None
  else match Json_spec.member_in l with
    | None -> None
    | Some g ->
      (match g.Json_spec.behind with
        | [ Token_spec.Brace_end ] -> Some [ g.Json_spec.member ]
        | Token_spec.Comma :: r -> (match Json_spec.members_from (n - 1Z) r with Some m -> Some (g.Json_spec.member :: m) | None -> None)
        | _ -> None))} = Json_spec.members_from_def n l
let (members_in_is @ total) (l : Token_spec.token list) : {ok : unit | Json_spec.members_in l === (match l with Token_spec.Brace :: r -> Json_spec.members_from 7Z r | _ -> None)} = Json_spec.members_in_def l
let (value_token_is @ total) (v : t option) : {ok : unit | Json_spec.value_token v === (match v with None -> Token_spec.Null | Some v -> Token_spec.Number v)} = Json_spec.value_token_def v
let (put_row_is @ total) (row : t option list) (l : Token_spec.token list) : {ok : unit | Json_spec.put_row row l === (match row with [] -> Token_spec.Bracket_end :: l | v :: r -> (match r with [] -> Json_spec.value_token v :: Token_spec.Bracket_end :: l | _ :: _ -> Json_spec.value_token v :: Token_spec.Comma :: Json_spec.put_row r l))} = Json_spec.put_row_def row l
let (put_rows_is @ total) (rows : t option list list) (l : Token_spec.token list) : {ok : unit | Json_spec.put_rows rows l === (match rows with [] -> Token_spec.Bracket_end :: l | w :: r -> (match r with [] -> Token_spec.Bracket :: Json_spec.put_row w (Token_spec.Bracket_end :: l) | _ :: _ -> Token_spec.Bracket :: Json_spec.put_row w (Token_spec.Comma :: Json_spec.put_rows r l)))} = Json_spec.put_rows_def rows l
let (put_member_is @ total) (m : Json_spec.member) (l : Token_spec.token list) : {ok : unit | Json_spec.put_member m l === (match m with
  | Json_spec.Kind -> Token_spec.Name Token_spec.Question :: Token_spec.Colon :: Token_spec.Name Token_spec.Gaps :: l
  | Json_spec.Raster rows -> Token_spec.Name Token_spec.Cells :: Token_spec.Colon :: Token_spec.Bracket :: Json_spec.put_rows rows l
  | Json_spec.Lowest v -> Token_spec.Name Token_spec.Low :: Token_spec.Colon :: Token_spec.Number v :: l
  | Json_spec.Reaches v -> Token_spec.Name Token_spec.Reach :: Token_spec.Colon :: (match v with Some v -> Token_spec.Number v | None -> Token_spec.Name Token_spec.Size) :: l
  | Json_spec.Ties v -> Token_spec.Name Token_spec.Tie :: Token_spec.Colon :: Token_spec.Name (if v = 0Z then Token_spec.Mean else if v = 1Z then Token_spec.Column else Token_spec.Row) :: l
  | Json_spec.Up v -> Token_spec.Name Token_spec.Scale_a :: Token_spec.Colon :: Token_spec.Number v :: l
  | Json_spec.Down v -> Token_spec.Name Token_spec.Scale_b :: Token_spec.Colon :: Token_spec.Number v :: l)} = Json_spec.put_member_def m l
let (put_members_is @ total) (l : Json_spec.member list) : {ok : unit | Json_spec.put_members l === (match l with [] -> [ Token_spec.Brace_end ] | m :: r -> (match r with [] -> Json_spec.put_member m [ Token_spec.Brace_end ] | _ :: _ -> Json_spec.put_member m (Token_spec.Comma :: Json_spec.put_members r)))} = Json_spec.put_members_def l
let (length_from_is @ total) (k : t) (l : ('a : immutable_data) list) : {ok : unit | Json_spec.length_from k l === (match l with [] -> k | _ :: r -> Json_spec.length_from (k + 1Z) r)} = Json_spec.length_from_def k l
let (length_is @ total) (l : ('a : immutable_data) list) : {ok : unit | Json_spec.length l === (Json_spec.length_from 0Z l)} = Json_spec.length_def l
let (sorted_out_is @ total) (l : Json_spec.member list) : {ok : unit | Json_spec.sorted_out l === (match l with
  | [] -> { Json_spec.kind = false; raster = None; lowest = None; how_far = None; ties = None; up = None; down = None }
  | m :: r ->
    let s = Json_spec.sorted_out r in
    (match m with
      | Json_spec.Kind -> { s with Json_spec.kind = true } | Json_spec.Raster v -> { s with Json_spec.raster = Some v } | Json_spec.Lowest v -> { s with Json_spec.lowest = Some v } | Json_spec.Reaches v -> { s with Json_spec.how_far = Some v } | Json_spec.Ties v -> { s with Json_spec.ties = Some v }
      | Json_spec.Up v -> { s with Json_spec.up = Some v } | Json_spec.Down v -> { s with Json_spec.down = Some v }))} = Json_spec.sorted_out_def l
let (all_long_is @ total) (n : t) (rows : t option list list) : {ok : unit | Json_spec.all_long n rows === (match rows with [] -> true | w :: r -> Json_spec.length w = n && Json_spec.all_long n r)} = Json_spec.all_long_def n rows
let (width_of_is @ total) (rows : t option list list) : {ok : unit | Json_spec.width_of rows === (match rows with [] -> 0Z | w :: _ -> Json_spec.length w)} = Json_spec.width_of_def rows
let (row_words_is @ total) (row : t option list) (l : Word_spec.word list) : {ok : unit | Json_spec.row_words row l === (match row with [] -> l | v :: r -> Word_spec.Word v :: Json_spec.row_words r l)} = Json_spec.row_words_def row l
let (cell_words_is @ total) (rows : t option list list) : {ok : unit | Json_spec.cell_words rows === (match rows with [] -> [] | w :: r -> Json_spec.row_words w (Json_spec.cell_words r))} = Json_spec.cell_words_def rows
let (gathered_is @ total) (l : Json_spec.member list) : {ok : unit | Json_spec.gathered l === (let s = Json_spec.sorted_out l in
  if not (Json_spec.length l = 7Z && s.Json_spec.kind) then []
  else match s.Json_spec.raster, s.Json_spec.lowest, s.Json_spec.how_far, s.Json_spec.ties with
    | Some rows, Some low, Some reach, Some tie ->
      (match s.Json_spec.up, s.Json_spec.down with
        | Some a, Some b ->
          if Json_spec.all_long (Json_spec.width_of rows) rows then Word_spec.Word (Some low) :: Word_spec.Word reach :: Word_spec.Word (Some tie) :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: Word_spec.Word (Some (Json_spec.width_of rows)) :: Word_spec.Word (Some (Json_spec.length rows)) :: Json_spec.cell_words rows else []
        | _ -> [])
    | _ -> [])} = Json_spec.gathered_def l
let (words_said_is @ total) (l : Token_spec.token list) : {ok : unit | Json_spec.words_said l === (match Json_spec.members_in l with Some m -> Json_spec.gathered m | None -> [])} = Json_spec.words_said_def l
let (cell_text_is @ total) (v : t option) (l : Token_spec.text) : {ok : unit | Json_spec.cell_text v l === (match v with None -> 110 :: 117 :: 108 :: 108 :: l | Some v -> Text_spec.written v l)} = Json_spec.cell_text_def v l
let (pair_off_is @ total) (a : t option list) : {ok : unit | Json_spec.pair_off a === (match a with _ :: _ :: r -> r | _ -> [])} = Json_spec.pair_off_def a
let (row_text_is @ total) (n : t) (a : t option list) (l : Token_spec.text) : {ok : unit | Json_spec.row_text n a l === (if n <= 0Z then 93 :: l else match a with [] -> 93 :: l | v :: _ -> Json_spec.cell_text v (if n = 1Z then 93 :: l else 44 :: 32 :: Json_spec.row_text (n - 1Z) (Json_spec.pair_off a) l))} = Json_spec.row_text_def n a l
let (pairs_off_is @ total) (n : t) (a : t option list) : {ok : unit | Json_spec.pairs_off n a === (if n <= 0Z then a else Json_spec.pairs_off (n - 1Z) (Json_spec.pair_off a))} = Json_spec.pairs_off_def n a
let (rows_text_is @ total) (w : t) (h : t) (a : t option list) (l : Token_spec.text) : {ok : unit | Json_spec.rows_text w h a l === (if h <= 0Z then 93 :: l else 91 :: Json_spec.row_text w a (if h = 1Z then 93 :: l else 44 :: 32 :: Json_spec.rows_text w (h - 1Z) (Json_spec.pairs_off w a) l))} = Json_spec.rows_text_def w h a l
let (raster_text_is @ total) (w : t) (h : t) (a : t option list) : {ok : unit | Json_spec.raster_text w h a === (123 :: 34 :: 118 :: 97 :: 108 :: 117 :: 101 :: 115 :: 34 :: 58 :: 32 :: 91
  :: Json_spec.rows_text w h a (44 :: 32 :: 34 :: 109 :: 97 :: 114 :: 107 :: 115 :: 34 :: 58 :: 32 :: 91 :: Json_spec.rows_text w h (match a with [] -> [] | _ :: r -> r) [ 125; 10 ]))} = Json_spec.raster_text_def w h a
let (refused_text_is @ total) (why : t) : {ok : unit | Json_spec.refused_text why === (if why = 2Z then [ 110; 117; 108; 108; 10 ]
  else
    123 :: 34 :: 114 :: 101 :: 102 :: 117 :: 115 :: 101 :: 100 :: 34 :: 58 :: 32 :: 34
    :: (if why = 11Z then [ 83; 105; 122; 101; 34; 125; 10 ] else if why = 12Z then [ 82; 101; 97; 99; 104; 34; 125; 10 ] else if why = 13Z then [ 76; 111; 119; 34; 125; 10 ]
        else if why = 14Z then [ 86; 97; 108; 117; 101; 34; 125; 10 ] else [ 83; 99; 97; 108; 101; 34; 125; 10 ]))} = Json_spec.refused_text_def why
let (answer_text_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Json_spec.answer_text l a === (match a with
  | [ Some why ] -> Json_spec.refused_text why
  | _ :: a -> (match l with _ :: _ :: _ :: _ :: _ :: Word_spec.Word (Some w) :: Word_spec.Word (Some h) :: _ -> Json_spec.raster_text w h a | _ -> [ 10 ])
  | [] -> [ 10 ])} = Json_spec.answer_text_def l a
let (words_in_is @ total) (t : Token_spec.text) : {ok : unit | Json_spec.words_in t === (Json_spec.words_said (Token_spec.tokens t))} = Json_spec.words_in_def t
let (line_answer_is @ total) (t : Token_spec.text) : {ok : unit | Json_spec.line_answer t === (let l = Json_spec.words_in t in Json_spec.answer_text l (Question_spec.reply l))} = Json_spec.line_answer_def t
let (line_answers_is @ total) (l : Token_spec.text list) : {ok : unit | Json_spec.line_answers l === (match l with [] -> [] | t :: r -> Json_spec.line_answer t :: Json_spec.line_answers r)} = Json_spec.line_answers_def l
let (has_cells_is @ total) (w : t option list) : {ok : unit | Json_laws.has_cells w === (match w with [] -> false | _ :: _ -> true)} = Json_laws.has_cells_def w
let (all_alike_is @ total) (b : bool) (rows : t option list list) : {ok : unit | Json_laws.all_alike b rows === (match rows with [] -> true | w :: r -> (if Json_laws.has_cells w then b else not b) && Json_laws.all_alike b r)} = Json_laws.all_alike_def b rows
let (is_tidy_is @ total) (rows : t option list list) : {ok : unit | Json_laws.is_tidy rows === (match rows with [] -> true | w :: _ -> Json_laws.all_alike (Json_laws.has_cells w) rows)} = Json_laws.is_tidy_def rows
let (put_others_is @ total) (rows : t option list list) (l : Token_spec.token list) : {ok : unit | Json_laws.put_others rows l === (match rows with [] -> Token_spec.Bracket_end :: l | _ :: _ -> Token_spec.Comma :: Json_spec.put_rows rows l)} = Json_laws.put_others_def rows l
let (is_member_is @ total) (m : Json_spec.member) : {ok : unit | Json_laws.is_member m === (match m with Json_spec.Raster rows -> Json_laws.is_tidy rows | Json_spec.Ties v -> 0Z <= v && v <= 2Z | _ -> true)} = Json_laws.is_member_def m
let (are_members_is @ total) (l : Json_spec.member list) : {ok : unit | Json_laws.are_members l === (match l with [] -> true | m :: r -> Json_laws.is_member m && Json_laws.are_members r)} = Json_laws.are_members_def l
let (size_of_is @ total) (l : Json_spec.member list) : {ok : unit | Json_laws.size_of l === (match l with [] -> 0Z | _ :: r -> Json_laws.size_of r + 1Z)} = Json_laws.size_of_def l
let (stands_in_is @ total) (m : Json_spec.member) (l : Json_spec.member list) : {ok : unit | Member_laws.stands_in m l === (ghost_ (match l with [] -> false | x :: r -> x === m || Member_laws.stands_in m r))} = Member_laws.stands_in_def m l
let (says_is @ total) (s : Json_spec.sorted) (m : Json_spec.member) : {ok : unit | Member_laws.says s m === (ghost_ (
  match m with Json_spec.Kind -> s.Json_spec.kind | Json_spec.Raster v -> s.Json_spec.raster === Some v | Json_spec.Lowest v -> s.Json_spec.lowest === Some v | Json_spec.Reaches v -> s.Json_spec.how_far === Some v | Json_spec.Ties v -> s.Json_spec.ties === Some v | Json_spec.Up v -> s.Json_spec.up === Some v | Json_spec.Down v -> s.Json_spec.down === Some v))} = Member_laws.says_def s m
let (says_words_is @ total) (m : Json_spec.member) (l : Word_spec.word list) : {ok : unit | Member_laws.says_words m l === (ghost_ (
  match m with
  | Json_spec.Kind -> true | Json_spec.Lowest v -> Plain.word_at l 0Z === Word_spec.Word (Some v) | Json_spec.Reaches v -> Plain.word_at l 1Z === Word_spec.Word v | Json_spec.Ties v -> Plain.word_at l 2Z === Word_spec.Word (Some v) | Json_spec.Up v -> Plain.word_at l 3Z === Word_spec.Word (Some v) | Json_spec.Down v -> Plain.word_at l 4Z === Word_spec.Word (Some v)
  | Json_spec.Raster rows -> Plain.word_at l 5Z === Word_spec.Word (Some (Json_plain.first_length rows)) && Plain.word_at l 6Z === Word_spec.Word (Some (Json_plain.number_of_rows rows)) && Plain.amount l = 7Z + Json_plain.first_length rows * Json_plain.number_of_rows rows))} = Member_laws.says_words_def m l
let (is_answered_is @ total) (a : t option list) : {ok : unit | Heart_laws.is_answered a === (Plain.gives a 0Z 0Z)} = Heart_laws.is_answered_def a
let (put_is @ total) (l : Word_spec.word list) (p : t) (w : Word_spec.word) : {ok : unit | Heart_laws.put l p w === (match l with [] -> [] | x :: r -> if p <= 0Z then w :: r else x :: Heart_laws.put r (p - 1Z) w)} = Heart_laws.put_def l p w
let (is_gap_is @ total) (low : t) (w : Word_spec.word) : {ok : unit | Heart_laws.is_gap low w === (match w with Word_spec.Word None -> true | Word_spec.Word (Some v) -> v < low && not (Rule_plain.too_far v) | Word_spec.Odd -> false)} = Heart_laws.is_gap_def low w
let (line_of_is @ total) (q : Gaps_spec.asked) (cells : Word_spec.word list) : {ok : unit | Heart_laws.line_of q cells === (Word_spec.Word (Some q.low) :: Word_spec.Word q.reach :: Word_spec.Word (Some q.tie) :: Word_spec.Word (Some q.a) :: Word_spec.Word (Some q.b) :: Word_spec.Word (Some q.wide) :: Word_spec.Word (Some q.high) :: cells)} = Heart_laws.line_of_def q cells
END
# The same for the words that speak of characters. They are whole numbers of the machine, so here nothing is opened.
cat > build/raster_gaps/letters.ml <<'END'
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
  | 32 | 9 | 13 -> Text_laws.Between | 10 -> Text_laws.Feed | 45 -> Text_laws.Minus
  | 48 -> Text_laws.Digit 0Z | 49 -> Text_laws.Digit 1Z | 50 -> Text_laws.Digit 2Z | 51 -> Text_laws.Digit 3Z | 52 -> Text_laws.Digit 4Z | 53 -> Text_laws.Digit 5Z | 54 -> Text_laws.Digit 6Z | 55 -> Text_laws.Digit 7Z | 56 -> Text_laws.Digit 8Z | 57 -> Text_laws.Digit 9Z
  | _ -> Text_laws.Other)} = Text_laws.sort_of_def c
let (bytes_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {ok : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (append_is @ total) (a : Text_spec.text) (b : Text_spec.text) : {ok : unit | Text_laws.append a b === (match a with [] -> b | c :: later -> c :: Text_laws.append later b)} = Text_laws.append_def a b
let (glued_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later -> Text_laws.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_is @ total) (w : Text_spec.text) : {ok : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (no_feeds_is @ total) (l : Text_spec.text list) : {ok : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_is @ total) (b : Text_spec.characters) : {ok : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {ok : unit | Text_laws.cut_into b l === (ghost_ (Text_laws.no_feeds l && Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b)))} = Text_laws.cut_into_def b l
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
  | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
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
let (is_line_of_is @ total) (l : Bigint.t option list) (out : Text_spec.text) : {ok : unit | Text_laws.is_line_of l out === (ghost_ (Text_laws.neat 0 out && Text_laws.one_line out && Text_laws.said (Text_spec.cut (Text_laws.bare out)) === Text_laws.whole l))} = Text_laws.is_line_of_def l out
let (name_in_is @ total) (w : Token_spec.text) : {ok : unit | Token_spec.name_in w === (match w with
  | [ 113; 117; 101; 115; 116; 105; 111; 110 ] -> Token_spec.Name Token_spec.Question
  | [ 103; 97; 112; 115 ] -> Token_spec.Name Token_spec.Gaps
  | [ 99; 101; 108; 108; 115 ] -> Token_spec.Name Token_spec.Cells
  | [ 108; 111; 119 ] -> Token_spec.Name Token_spec.Low
  | [ 114; 101; 97; 99; 104 ] -> Token_spec.Name Token_spec.Reach
  | [ 115; 105; 122; 101 ] -> Token_spec.Name Token_spec.Size
  | [ 116; 105; 101 ] -> Token_spec.Name Token_spec.Tie
  | [ 109; 101; 97; 110 ] -> Token_spec.Name Token_spec.Mean
  | [ 99; 111; 108; 117; 109; 110 ] -> Token_spec.Name Token_spec.Column
  | [ 114; 111; 119 ] -> Token_spec.Name Token_spec.Row
  | [ 97 ] -> Token_spec.Name Token_spec.Scale_a
  | [ 98 ] -> Token_spec.Name Token_spec.Scale_b
  | [ 118; 97; 108; 117; 101; 115 ] -> Token_spec.Name Token_spec.Values
  | [ 109; 97; 114; 107; 115 ] -> Token_spec.Name Token_spec.Marks
  | [ 114; 101; 102; 117; 115; 101; 100 ] -> Token_spec.Name Token_spec.Refused
  | [ 83; 105; 122; 101 ] -> Token_spec.Name (Token_spec.Refusal 11Z)
  | [ 82; 101; 97; 99; 104 ] -> Token_spec.Name (Token_spec.Refusal 12Z)
  | [ 76; 111; 119 ] -> Token_spec.Name (Token_spec.Refusal 13Z)
  | [ 86; 97; 108; 117; 101 ] -> Token_spec.Name (Token_spec.Refusal 14Z)
  | [ 83; 99; 97; 108; 101 ] -> Token_spec.Name (Token_spec.Refusal 15Z)
  | _ -> Token_spec.Bad)} = Token_spec.name_in_def w
let (turned_is @ total) (front : Token_spec.text) (w : Token_spec.text) : {ok : unit | Token_spec.turned front w === (match front with [] -> w | c :: r -> Token_spec.turned r (c :: w))} = Token_spec.turned_def front w
let (is_blank_is @ total) (c : int) : {ok : unit | Token_spec.is_blank c === (c = 32 || c = 9 || c = 10 || c = 13)} = Token_spec.is_blank_def c
let (token_spec_is_letter_is @ total) (c : int) : {ok : unit | Token_spec.is_letter c === (97 <= c && c <= 122)} = Token_spec.is_letter_def c
let (ended_is @ total) (m : Token_spec.mode) (l : Token_spec.token list) : {ok : unit | Token_spec.ended m l === (match m with
  | Token_spec.Between -> l
  | Token_spec.Zero -> Token_spec.Number 0Z :: l
  | Token_spec.Digits (minus, v) -> Token_spec.Number (if minus then Bigint.sub 0Z v else v) :: l
  | Token_spec.Unquoted w -> (match w with [ 108; 108; 117; 110 ] -> Token_spec.Null | _ -> Token_spec.Bad) :: l
  | Token_spec.Minus | Token_spec.Inside _ -> Token_spec.Bad :: l)} = Token_spec.ended_def m l
let (sign_in_is @ total) (c : int) : {ok : unit | Token_spec.sign_in c === (if c = 123 then Token_spec.Brace else if c = 125 then Token_spec.Brace_end else if c = 91 then Token_spec.Bracket else if c = 93 then Token_spec.Bracket_end else if c = 44 then Token_spec.Comma else if c = 58 then Token_spec.Colon else Token_spec.Bad)} = Token_spec.sign_in_def c
let (goes_on_is @ total) (m : Token_spec.mode) (c : int) : {ok : unit | Token_spec.goes_on m c === (match m with
  | Token_spec.Minus -> if c = 48 then Some Token_spec.Zero else if Text_spec.is_digit c then Some (Token_spec.Digits (true, Text_spec.digit c)) else None
  | Token_spec.Digits (minus, v) -> if Text_spec.is_digit c then Some (Token_spec.Digits (minus, Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c))) else None
  | Token_spec.Unquoted w -> if Token_spec.is_letter c then Some (Token_spec.Unquoted (c :: w)) else None
  | Token_spec.Inside w -> if c = 34 then None else Some (Token_spec.Inside (c :: w))
  | Token_spec.Between | Token_spec.Zero -> None)} = Token_spec.goes_on_def m c
let (begins_is @ total) (c : int) : {ok : unit | Token_spec.begins c === (if Token_spec.is_blank c then Some Token_spec.Between else if c = 45 then Some Token_spec.Minus else if c = 48 then Some Token_spec.Zero else if Text_spec.is_digit c then Some (Token_spec.Digits (false, Text_spec.digit c)) else if c = 34 then Some (Token_spec.Inside [])
  else if Token_spec.is_letter c then Some (Token_spec.Unquoted [ c ]) else None)} = Token_spec.begins_def c
let (tokens_from_is @ total) (m : Token_spec.mode) (t : Token_spec.text) : {ok : unit | Token_spec.tokens_from m t === (match t with
  | [] -> Token_spec.ended m []
  | c :: later ->
    (match Token_spec.goes_on m c with
      | Some m -> Token_spec.tokens_from m later
      | None ->
        (match m with
          | Token_spec.Inside w -> Token_spec.name_in (Token_spec.turned w []) :: Token_spec.tokens_from Token_spec.Between later
          | _ -> Token_spec.ended m (match Token_spec.begins c with Some n -> Token_spec.tokens_from n later | None -> Token_spec.sign_in c :: Token_spec.tokens_from Token_spec.Between later))))} = Token_spec.tokens_from_def m t
let (tokens_is @ total) (t : Token_spec.text) : {ok : unit | Token_spec.tokens t === (Token_spec.tokens_from Token_spec.Between t)} = Token_spec.tokens_def t
let (starts_word_is @ total) (t : Token_spec.text) : {ok : unit | Token_laws.starts_word t === (match t with [] -> false | c :: _ -> Text_spec.is_digit c || Token_spec.is_letter c)} = Token_laws.starts_word_def t
let (is_sign_is @ total) (k : Token_spec.token) : {ok : unit | Token_laws.is_sign k === (match k with Token_spec.Brace | Token_spec.Brace_end | Token_spec.Bracket | Token_spec.Bracket_end | Token_spec.Comma | Token_spec.Colon -> true | _ -> false)} = Token_laws.is_sign_def k
let (no_quote_is @ total) (w : Token_spec.text) : {ok : unit | Token_laws.no_quote w === (match w with [] -> true | c :: r -> c <> 34 && Token_laws.no_quote r)} = Token_laws.no_quote_def w
let (quoted_is @ total) (w : Token_spec.text) (later : Token_spec.text) : {ok : unit | Token_laws.quoted w later === (match w with [] -> 34 :: later | c :: r -> c :: Token_laws.quoted r later)} = Token_laws.quoted_def w later
let (followed_is @ total) (w : Token_spec.text) (l : Token_spec.text) : {ok : unit | Token_laws.followed w l === (match w with [] -> l | c :: r -> c :: Token_laws.followed r l)} = Token_laws.followed_def w l
let (all_blank_is @ total) (w : Token_spec.text) : {ok : unit | Token_laws.all_blank w === (match w with [] -> true | c :: r -> Token_spec.is_blank c && Token_laws.all_blank r)} = Token_laws.all_blank_def w
let (name_text_is @ total) (n : Token_spec.name) : {ok : unit | Token_laws.name_text n === (match n with
  | Token_spec.Question -> [ 113; 117; 101; 115; 116; 105; 111; 110 ] | Token_spec.Gaps -> [ 103; 97; 112; 115 ] | Token_spec.Cells -> [ 99; 101; 108; 108; 115 ] | Token_spec.Low -> [ 108; 111; 119 ] | Token_spec.Reach -> [ 114; 101; 97; 99; 104 ] | Token_spec.Size -> [ 115; 105; 122; 101 ]
  | Token_spec.Tie -> [ 116; 105; 101 ] | Token_spec.Mean -> [ 109; 101; 97; 110 ] | Token_spec.Column -> [ 99; 111; 108; 117; 109; 110 ] | Token_spec.Row -> [ 114; 111; 119 ] | Token_spec.Scale_a -> [ 97 ] | Token_spec.Scale_b -> [ 98 ] | Token_spec.Values -> [ 118; 97; 108; 117; 101; 115 ]
  | Token_spec.Marks -> [ 109; 97; 114; 107; 115 ] | Token_spec.Refused -> [ 114; 101; 102; 117; 115; 101; 100 ]
  | Token_spec.Refusal w ->
    if Bigint.equal w 11Z then [ 83; 105; 122; 101 ] else if Bigint.equal w 12Z then [ 82; 101; 97; 99; 104 ] else if Bigint.equal w 13Z then [ 76; 111; 119 ] else if Bigint.equal w 14Z then [ 86; 97; 108; 117; 101 ] else [ 83; 99; 97; 108; 101 ])} = Token_laws.name_text_def n
let (is_name_is @ total) (n : Token_spec.name) : {ok : unit | Token_laws.is_name n === (match n with Token_spec.Refusal w -> Bigint.( <= ) 11Z w && Bigint.( <= ) w 15Z | _ -> true)} = Token_laws.is_name_def n
let (token_text_is @ total) (k : Token_spec.token) (later : Token_spec.text) : {ok : unit | Token_laws.token_text k later === (match k with
  | Token_spec.Brace -> 123 :: later | Token_spec.Brace_end -> 125 :: later | Token_spec.Bracket -> 91 :: later | Token_spec.Bracket_end -> 93 :: later | Token_spec.Comma -> 44 :: later | Token_spec.Colon -> 58 :: later
  | Token_spec.Null -> 110 :: 117 :: 108 :: 108 :: later | Token_spec.Number v -> Text_spec.written v later | Token_spec.Name n -> 34 :: Token_laws.quoted (Token_laws.name_text n) later | Token_spec.Bad -> 0 :: later)} = Token_laws.token_text_def k later
let (spaced_text_is @ total) (l : Token_laws.spaced list) (ending : Token_spec.text) : {ok : unit | Token_laws.spaced_text l ending === (match l with [] -> ending | k :: r -> Token_laws.followed k.Token_laws.gap (Token_laws.token_text k.Token_laws.token (Token_laws.spaced_text r ending)))} = Token_laws.spaced_text_def l ending
let (only_tokens_is @ total) (l : Token_laws.spaced list) : {ok : unit | Token_laws.only_tokens l === (match l with [] -> [] | k :: r -> k.Token_laws.token :: Token_laws.only_tokens r)} = Token_laws.only_tokens_def l
let (is_word_is @ total) (k : Token_spec.token) : {ok : unit | Token_laws.is_word k === (match k with Token_spec.Number _ | Token_spec.Null -> true | _ -> false)} = Token_laws.is_word_def k
let (are_apart_is @ total) (l : Token_laws.spaced list) : {ok : unit | Token_laws.are_apart l === (match l with
  | [] -> true
  | k :: r -> (match k.Token_laws.token with Token_spec.Bad -> false | Token_spec.Name n -> Token_laws.is_name n | _ -> true) && Token_laws.all_blank k.Token_laws.gap && (match r with [] -> true | n :: _ -> not (Token_laws.is_word k.Token_laws.token && Token_laws.is_word n.Token_laws.token && (match n.Token_laws.gap with [] -> true | _ -> false))) && Token_laws.are_apart r)} = Token_laws.are_apart_def l
let (is_one_line_is @ total) (t : Text_spec.text) : {ok : unit | Line_laws.is_one_line t === (match t with [] -> false | c :: r -> (match r with [] -> c = 10 | _ :: _ -> c <> 10 && Line_laws.is_one_line r))} = Line_laws.is_one_line_def t
let (line_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) (a : Bigint.t option list) : {ok : unit | Line_laws.line_right t out a === (ghost_ (
  let l = Json_spec.words_in t in Rule_plain.right l a && Token_spec.tokens out === Json_plain.answer_tokens l a && Line_laws.is_one_line out && out === Json_spec.answer_text l a))} = Line_laws.line_right_def t out a
let (all_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) (a : Bigint.t option list list) : {ok : unit | Line_laws.all_right l out a === (ghost_ (
  match l, out, a with [], [], [] -> true | t :: l, o :: out, a :: more -> Line_laws.line_right t o a && Line_laws.all_right l out more | _ -> false))} = Line_laws.all_right_def l out a
let (replies_is @ total) (l : Text_spec.text list) : {ok : unit | Line_laws.replies l === (match l with [] -> [] | t :: r -> Question_spec.reply (Json_spec.words_in t) :: Line_laws.replies r)} = Line_laws.replies_def l
let (line_ends_is @ total) (r : Text_spec.text) : {ok : unit | Line_laws.line_ends r === (match r with [] -> true | c :: _ -> c = 10)} = Line_laws.line_ends_def r
let (behind_first_is @ total) (l : Text_spec.text list) : {ok : unit | Line_laws.behind_first l === (match l with [] -> [] | _ :: later -> (match later with [] -> [] | _ -> 10 :: Text_laws.glued later))} = Line_laws.behind_first_def l
END
# A law for inputs that do not exist says nothing. Here are inputs of any size for each condition that a law above has.
cat > build/raster_gaps/premises.ml <<'END'
(* For each list of lines there are right ones, also for none, and each input is cut into lines. *)
let (met_lines @ total) (l : Text_spec.text list) (b : Text_spec.characters) : {u : unit | Line_laws.all_right l (Json_spec.line_answers l) (Line_laws.replies l) && Text_laws.cut_into b (Text_spec.lines_from b 0)} = ghost_ (Line_laws.all_told l; Text_laws.cut_told b)
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Json_program.place | 0 <= p.Json_program.from && p.Json_program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Json_program.from = i }

(* {1 A question with a raster of any size}  A cell with the value [v] and then [n] others that are M. They are laid in rows of [w] cells. *)
let[@def] rec blank_words (n : Bigint.t) : Word_spec.word list = if Bigint.( <= ) n 0Z then [] else Word_spec.Word None :: blank_words (Bigint.( - ) n 1Z)
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (met_blanks @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) :
    {u : unit | let l = blank_words n in Question_spec.all_cells n l && not (Question_spec.some_wide l) && Plain.amount l === n && (if Bigint.( < ) i n then Plain.word_at l i === Word_spec.Word None else Plain.word_at l i === Word_spec.Odd)} =
  let l = blank_words n in blank_words_def n; Question_spec.all_cells_def n l; Question_spec.some_wide_def l; Plain.amount_def l; Plain.word_at_def l i;
  if Bigint.equal n 0Z then () else if Bigint.equal i 0Z then met_blanks (Bigint.( - ) n 1Z) 0Z else met_blanks (Bigint.( - ) n 1Z) (Bigint.( - ) i 1Z)
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let (met_raster @ total) (q : {q : Gaps_spec.asked | Bigint.( <= ) (-1_000_000_000_000_000Z) q.Gaps_spec.low && Bigint.( <= ) q.Gaps_spec.low 1_000_000_000_000_000Z && q.Gaps_spec.reach === None && Bigint.( <= ) 0Z q.Gaps_spec.tie && Bigint.( <= ) q.Gaps_spec.tie 2Z
      && Bigint.( <= ) 1Z q.Gaps_spec.a && Bigint.( <= ) q.Gaps_spec.a 1_000_000_000Z && Bigint.( <= ) 1Z q.Gaps_spec.b && Bigint.( <= ) q.Gaps_spec.b 1_000_000_000Z
      && Bigint.( <= ) 1Z q.Gaps_spec.wide && Bigint.( <= ) q.Gaps_spec.wide 4_000Z && Bigint.( <= ) 1Z q.Gaps_spec.high && Bigint.( <= ) q.Gaps_spec.high 4_000Z})
    (v : {v : Bigint.t | Bigint.( <= ) q.Gaps_spec.low v && Bigint.( <= ) v 1_000_000_000_000_000Z}) (i : {i : Bigint.t | Bigint.( <= ) 1Z i && Bigint.( < ) i q.Gaps_spec.wide}) :
    {u : unit | let l = Heart_laws.line_of q (Word_spec.Word (Some v) :: blank_words (Bigint.( - ) (Bigint.( * ) q.Gaps_spec.wide q.Gaps_spec.high) 1Z)) in let a = Question_spec.reply l in
      Rule_plain.right l a && Heart_laws.is_answered a && Rule_plain.wide l === q.Gaps_spec.wide && Rule_plain.high l === q.Gaps_spec.high && Rule_plain.is_valid l 0Z 0Z && not (Rule_plain.is_valid l i 0Z)
      && Rule_plain.in_quarter Rule_plain.Upper_left i 0Z 0Z 0Z && Bigint.( <= ) (Rule_plain.distance i 0Z 0Z 0Z) (Bigint.( * ) (Rule_plain.reach l) (Rule_plain.reach l))} =
  ghost_ (let w = q.Gaps_spec.wide in let h = q.Gaps_spec.high in let low = q.Gaps_spec.low in let _ : {u : unit | Bigint.( <= ) w (Bigint.( * ) w h)} = () in
  let n = Bigint.( - ) (Bigint.( * ) w h) 1Z in let r = blank_words n in let c = Word_spec.Word (Some v) :: r in let l = Heart_laws.line_of q c in let a = Question_spec.reply l in
  Heart_laws.line_of_def q c; met_blanks n 0Z; Question_spec.all_cells_def (Bigint.( * ) w h) c; Question_spec.some_wide_def c; Question_spec.is_wide_def v; Question_spec.is_wide_def low; Question_spec.reply_def l; Question_spec.answer_def q c; Question_spec.refusal_def q c;
  Question_spec.is_from_def 0Z q.Gaps_spec.tie 2Z; Question_spec.is_from_def 1Z w 4_000Z; Question_spec.is_from_def 1Z h 4_000Z; Question_spec.is_from_def 1Z q.Gaps_spec.a 1_000_000_000Z; Question_spec.is_from_def 1Z q.Gaps_spec.b 1_000_000_000Z;
  Rule_laws.reply_is_right l; Heart_laws.is_answered_def a; Plain.gives_def a 0Z 0Z; Plain.out_def a 0Z; Rule_laws.front_is l; Plain.number_at_def l 0Z; Plain.number_at_def l 5Z; Plain.number_at_def l 6Z; Plain.is_number_def l 1Z; Rule_plain.wide_def l; Rule_plain.high_def l;
  Rule_plain.is_valid_def l 0Z 0Z; Rule_plain.is_valid_def l i 0Z; Rule_plain.place_def l 0Z 0Z; Rule_plain.place_def l i 0Z; Member_laws.seventh l c 0Z; Member_laws.seventh l c i; Plain.word_at_def c 0Z; Plain.word_at_def c i; met_blanks n (Bigint.( - ) i 1Z);
  Plain.is_number_def l 7Z; Plain.is_number_def l (Bigint.( + ) 7Z i); Plain.number_at_def l 7Z; Rule_plain.in_quarter_def Rule_plain.Upper_left i 0Z 0Z 0Z; Rule_plain.distance_def i 0Z 0Z 0Z; Rule_plain.reach_def l;
  let far = Rule_plain.reach l in let _ : {u : unit | Bigint.( <= ) (Bigint.( * ) i i) (Bigint.( * ) far far)} = () in ())
(* Such a cell of M holds a gap, and so does a number just below [low], when it is no number that is refused. *)
let (met_gap @ total) (low : {v : Bigint.t | Bigint.( < ) (-1_000_000_000_000_000Z) v && Bigint.( <= ) v 1_000_000_000_000_000Z}) (v : Bigint.t) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (p : {p : Bigint.t | Bigint.( <= ) 1Z p && Bigint.( <= ) p n}) :
    {u : unit | Heart_laws.is_gap low (Plain.word_at (Word_spec.Word (Some v) :: blank_words n) p) && Heart_laws.is_gap low (Word_spec.Word None) && Heart_laws.is_gap low (Word_spec.Word (Some (Bigint.( - ) low 1Z)))} =
  Plain.word_at_def (Word_spec.Word (Some v) :: blank_words n) p; met_blanks n (Bigint.( - ) p 1Z); Heart_laws.is_gap_def low (Word_spec.Word None); let m = Bigint.( - ) low 1Z in Heart_laws.is_gap_def low (Word_spec.Word (Some m)); Rule_plain.too_far_def m; Plain.outside_def (-1_000_000_000_000_000Z) m 1_000_000_000_000_000Z
(* The premise of [falls], with one value of at least 0 for all quarters and any distance. *)
let (met_falls @ total) (a : {v : Bigint.t | Bigint.( <= ) 1Z v}) (b : {v : Bigint.t | Bigint.( <= ) 1Z v}) (t : {v : Bigint.t | Bigint.( <= ) 0Z v}) (n : {v : Bigint.t | Bigint.( <= ) 1Z v}) : {u : unit | Root_plain.reaches a b 0Z t 1Z n t 1Z n t 1Z n t 1Z n} =
  Root_plain.reaches_def a b 0Z t 1Z n t 1Z n t 1Z n t 1Z n; Root_plain.lead_def a b 0Z t 1Z; Root_plain.under_def 1Z n; let c = Root_plain.lead a b 0Z t 1Z in let u = Root_plain.under 1Z n in let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.( * ) a t)} = () in
  Root_laws.three_up u u u; let w = Bigint.( * ) (Bigint.( * ) u u) u in let e = Bigint.( * ) c w in let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.( * ) c w)} = () in Root_laws.four_up e n e n e n e n

(* {1 A line of any size}  Each list of members can be written, with a blank in front of each token. *)
let[@def] rec spread (l : Token_spec.token list) : Token_laws.spaced list = match l with [] -> [] | k :: r -> { Token_laws.gap = [ 32 ]; token = k } :: spread r
let[@def] is_good (k : Token_spec.token) : bool = match k with Token_spec.Bad -> false | Token_spec.Name n -> Token_laws.is_name n | _ -> true
let[@def] rec all_good (l : Token_spec.token list) : bool = match l with [] -> true | k :: r -> is_good k && all_good r
let rec (met_spread @ total) (l : {l : Token_spec.token list | all_good l}) : {u : unit | Token_laws.are_apart (spread l) && Token_laws.only_tokens (spread l) === l && Token_laws.all_blank [ 32 ]} =
  let s = spread l in spread_def l; all_good_def l; Token_laws.are_apart_def s; Token_laws.only_tokens_def s; Token_laws.all_blank_def [ 32 ]; Token_laws.all_blank_def []; Token_spec.is_blank_def 32; match l with [] -> () | k :: r -> is_good_def k; met_spread r; spread_def r
let (one_good @ total) (k : Token_spec.token) (l : Token_spec.token list) : {u : unit | all_good (k :: l) === (is_good k && all_good l)} = all_good_def (k :: l)
let rec (row_good @ total) (row : Bigint.t option list) (l : {l : Token_spec.token list | all_good l}) : {u : unit | all_good (Json_spec.put_row row l)} =
  Json_spec.put_row_def row l; let e = Token_spec.Bracket_end in one_good e l; is_good_def e;
  match row with [] -> () | v :: r -> row_good r l; let k = Json_spec.value_token v in Json_spec.value_token_def v; is_good_def k; one_good k (e :: l); let c = Token_spec.Comma in is_good_def c; one_good c (Json_spec.put_row r l); one_good k (c :: Json_spec.put_row r l)
let rec (rows_good @ total) (rows : Bigint.t option list list) (l : {l : Token_spec.token list | all_good l}) : {u : unit | all_good (Json_spec.put_rows rows l)} =
  Json_spec.put_rows_def rows l; let e = Token_spec.Bracket_end in one_good e l; is_good_def e; let b = Token_spec.Bracket in is_good_def b; let c = Token_spec.Comma in is_good_def c;
  match rows with [] -> () | w :: r -> rows_good r l; row_good w (e :: l); one_good b (Json_spec.put_row w (e :: l)); let q = c :: Json_spec.put_rows r l in one_good c (Json_spec.put_rows r l); row_good w q; one_good b (Json_spec.put_row w q)
let (named_good @ total) (n : {n : Token_spec.name | Token_laws.is_name n}) (l : {l : Token_spec.token list | all_good l}) : {u : unit | all_good (Token_spec.Name n :: Token_spec.Colon :: l)} =
  let c = Token_spec.Colon in is_good_def c; one_good c l; let k = Token_spec.Name n in is_good_def k; one_good k (c :: l)
let (plain_names @ total) (u : unit) : {u : unit | Token_laws.is_name Token_spec.Question && Token_laws.is_name Token_spec.Gaps && Token_laws.is_name Token_spec.Cells && Token_laws.is_name Token_spec.Low && Token_laws.is_name Token_spec.Reach && Token_laws.is_name Token_spec.Size && Token_laws.is_name Token_spec.Tie
      && Token_laws.is_name Token_spec.Mean && Token_laws.is_name Token_spec.Column && Token_laws.is_name Token_spec.Row && Token_laws.is_name Token_spec.Scale_a && Token_laws.is_name Token_spec.Scale_b} =
  Token_laws.is_name_def Token_spec.Question; Token_laws.is_name_def Token_spec.Gaps; Token_laws.is_name_def Token_spec.Cells; Token_laws.is_name_def Token_spec.Low; Token_laws.is_name_def Token_spec.Reach; Token_laws.is_name_def Token_spec.Size; Token_laws.is_name_def Token_spec.Tie;
  Token_laws.is_name_def Token_spec.Mean; Token_laws.is_name_def Token_spec.Column; Token_laws.is_name_def Token_spec.Row; Token_laws.is_name_def Token_spec.Scale_a; Token_laws.is_name_def Token_spec.Scale_b
let (member_good @ total) (m : Json_spec.member) (l : {l : Token_spec.token list | all_good l}) : {u : unit | all_good (Json_spec.put_member m l)} =
  Json_spec.put_member_def m l; plain_names ();
  match m with
  | Json_spec.Kind -> let k = Token_spec.Name Token_spec.Gaps in is_good_def k; one_good k l; named_good Token_spec.Question (k :: l)
  | Json_spec.Raster rows -> rows_good rows l; let b = Token_spec.Bracket in is_good_def b; let r = Json_spec.put_rows rows l in one_good b r; named_good Token_spec.Cells (b :: r)
  | Json_spec.Lowest v -> let k = Token_spec.Number v in is_good_def k; one_good k l; named_good Token_spec.Low (k :: l)
  | Json_spec.Reaches v -> let k = (match v with Some v -> Token_spec.Number v | None -> Token_spec.Name Token_spec.Size) in is_good_def k; one_good k l; named_good Token_spec.Reach (k :: l)
  | Json_spec.Ties v -> let k = Token_spec.Name (if Bigint.equal v 0Z then Token_spec.Mean else if Bigint.equal v 1Z then Token_spec.Column else Token_spec.Row) in is_good_def k; one_good k l; named_good Token_spec.Tie (k :: l)
  | Json_spec.Up v -> let k = Token_spec.Number v in is_good_def k; one_good k l; named_good Token_spec.Scale_a (k :: l)
  | Json_spec.Down v -> let k = Token_spec.Number v in is_good_def k; one_good k l; named_good Token_spec.Scale_b (k :: l)
let rec (members_good @ total) (l : Json_spec.member list) : {u : unit | all_good (Json_spec.put_members l)} =
  Json_spec.put_members_def l; let e = Token_spec.Brace_end in is_good_def e; all_good_def []; one_good e []; let c = Token_spec.Comma in is_good_def c;
  match l with [] -> () | m :: r -> (match r with [] -> member_good m [ e ] | _ :: _ -> members_good r; let k = Json_spec.put_members r in one_good c k; member_good m (c :: k))
let (met_written @ total) (l : Json_spec.member list) : {t : Token_laws.spaced list | Token_laws.are_apart t && Token_laws.only_tokens t === Token_spec.Brace :: Json_spec.put_members l && Token_laws.all_blank [ 32 ]} =
  let b = Token_spec.Brace in is_good_def b; let k = Json_spec.put_members l in members_good l; one_good b k; met_spread (b :: k); spread (b :: k)
(* And the seven members with each raster whose rows have one length are a whole question. *)
let rec (rows_alike @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (rows : {r : Bigint.t option list list | Json_plain.rows_have n r}) : {u : unit | Json_laws.all_alike (Bigint.( <= ) 1Z n) rows} =
  Json_plain.rows_have_def n rows; Json_laws.all_alike_def (Bigint.( <= ) 1Z n) rows; match rows with [] -> () | w :: r -> Json_laws.has_cells_def w; Json_plain.row_length_def w; (match w with [] -> () | _ :: s -> Member_laws.row_is s); rows_alike n r
let (met_whole @ total) (rows : {r : Bigint.t option list list | Json_plain.rows_have (Json_plain.first_length r) r}) (low : Bigint.t) (reach : Bigint.t option) (tie : {v : Bigint.t | Bigint.( <= ) 0Z v && Bigint.( <= ) v 2Z}) (a : Bigint.t) (b : Bigint.t) :
    {l : Json_spec.member list | l === [ Json_spec.Down b; Json_spec.Raster rows; Json_spec.Kind; Json_spec.Ties tie; Json_spec.Up a; Json_spec.Reaches reach; Json_spec.Lowest low ] && Json_plain.is_whole l && Json_laws.are_members l && Json_laws.size_of l === 7Z && Member_laws.stands_in (Json_spec.Raster rows) l} =
  let m = Json_spec.Raster rows in let g = Json_spec.Lowest low in let f = Json_spec.Reaches reach in let e = Json_spec.Up a in let d = Json_spec.Ties tie in let c = Json_spec.Kind in let k = Json_spec.Down b in
  let l7 = [ g ] in let l6 = f :: l7 in let l5 = e :: l6 in let l4 = d :: l5 in let l3 = c :: l4 in let l2 = m :: l3 in let l = k :: l2 in
  let n = Json_plain.first_length rows in Member_laws.width_is rows; rows_alike n rows; Json_laws.is_tidy_def rows; Json_plain.first_length_def rows; (match rows with [] -> () | w :: _ -> Json_laws.has_cells_def w; Json_plain.row_length_def w; (match w with [] -> () | _ :: s -> Member_laws.row_is s));
  Json_laws.is_member_def g; Json_laws.is_member_def f; Json_laws.is_member_def e; Json_laws.is_member_def d; Json_laws.is_member_def c; Json_laws.is_member_def m; Json_laws.is_member_def k;
  Json_laws.are_members_def []; Json_laws.are_members_def l7; Json_laws.are_members_def l6; Json_laws.are_members_def l5; Json_laws.are_members_def l4; Json_laws.are_members_def l3; Json_laws.are_members_def l2; Json_laws.are_members_def l;
  Json_laws.size_of_def []; Json_laws.size_of_def l7; Json_laws.size_of_def l6; Json_laws.size_of_def l5; Json_laws.size_of_def l4; Json_laws.size_of_def l3; Json_laws.size_of_def l2; Json_laws.size_of_def l;
  Json_plain.kind_of_def g; Json_plain.kind_of_def f; Json_plain.kind_of_def e; Json_plain.kind_of_def d; Json_plain.kind_of_def c; Json_plain.kind_of_def m; Json_plain.kind_of_def k;
  Json_plain.times_def 0Z []; Json_plain.times_def 0Z l7; Json_plain.times_def 0Z l6; Json_plain.times_def 0Z l5; Json_plain.times_def 0Z l4; Json_plain.times_def 0Z l3; Json_plain.times_def 0Z l2; Json_plain.times_def 0Z l;
  Json_plain.times_def 1Z []; Json_plain.times_def 1Z l7; Json_plain.times_def 1Z l6; Json_plain.times_def 1Z l5; Json_plain.times_def 1Z l4; Json_plain.times_def 1Z l3; Json_plain.times_def 1Z l2; Json_plain.times_def 1Z l;
  Json_plain.times_def 2Z []; Json_plain.times_def 2Z l7; Json_plain.times_def 2Z l6; Json_plain.times_def 2Z l5; Json_plain.times_def 2Z l4; Json_plain.times_def 2Z l3; Json_plain.times_def 2Z l2; Json_plain.times_def 2Z l;
  Json_plain.times_def 3Z []; Json_plain.times_def 3Z l7; Json_plain.times_def 3Z l6; Json_plain.times_def 3Z l5; Json_plain.times_def 3Z l4; Json_plain.times_def 3Z l3; Json_plain.times_def 3Z l2; Json_plain.times_def 3Z l;
  Json_plain.times_def 4Z []; Json_plain.times_def 4Z l7; Json_plain.times_def 4Z l6; Json_plain.times_def 4Z l5; Json_plain.times_def 4Z l4; Json_plain.times_def 4Z l3; Json_plain.times_def 4Z l2; Json_plain.times_def 4Z l;
  Json_plain.times_def 5Z []; Json_plain.times_def 5Z l7; Json_plain.times_def 5Z l6; Json_plain.times_def 5Z l5; Json_plain.times_def 5Z l4; Json_plain.times_def 5Z l3; Json_plain.times_def 5Z l2; Json_plain.times_def 5Z l;
  Json_plain.times_def 6Z []; Json_plain.times_def 6Z l7; Json_plain.times_def 6Z l6; Json_plain.times_def 6Z l5; Json_plain.times_def 6Z l4; Json_plain.times_def 6Z l3; Json_plain.times_def 6Z l2; Json_plain.times_def 6Z l;
  Json_plain.all_even_def []; Json_plain.all_even_def l7; Json_plain.all_even_def l6; Json_plain.all_even_def l5; Json_plain.all_even_def l4; Json_plain.all_even_def l3; Json_plain.all_even_def l2; Json_plain.all_even_def l;
  Json_plain.is_whole_def l; Json_plain.once_each_def l; ghost_ (Member_laws.stands_in_def m l; Member_laws.stands_in_def m l2); l
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat raster_gaps/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp raster_gaps/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp raster_gaps/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Question_spec.reply is the one name of the definition that they use without one: [right_values] and
# [no_other_values] hold it.
told="Question_spec.reply"
"$python" -I -B $native/raster_gaps/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml root_plain.ml rule_plain.ml json_plain.ml -- text_spec.ml text_laws.ml token_spec.ml json_spec.ml token_laws.ml json_laws.ml member_laws.ml line_laws.ml heart_laws.ml -- $told
# said.txt is what the compiler reads in the statements of contract.ml, with the types and words that they reach. It was read, and has to stay as it is.
# json_program.ml is among the files with statements, as run.ml asks `Json_program.next` for each line: its type says what that gives.
"$python" -I -B $native/said.py $native/raster_gaps/said.txt "${own[@]}" "${shared[@]}" -- contract.ml premises.ml json_program.ml -- words.ml letters.ml -- $told -- Bigint Iarray Iarray.Refined Int.Refined Vox_iarray Vox_string_view -- contract.ml json_program.ml
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Only what stands in front of plain in order.txt is linked: the definition, the code, and what their proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/plain ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o raster_gaps
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/raster_gaps/$t.py $out/raster_gaps; done
finish
