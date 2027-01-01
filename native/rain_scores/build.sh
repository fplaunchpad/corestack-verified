#!/bin/bash -p
# Checks everything, links the runner to native/build/rain_scores/rain_scores, and tests it. order.txt has the files in their order: vox/ is
# the array library of Vox, each of zones/, watershed_texts/, images/, image_scores/ and spei/ is the folder native/ of this name, and the others are in this folder.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/rain_scores; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec images/window_spec images/figure_spec images/value_spec image_scores/asked_spec image_scores/range_spec image_scores/rain_spec image_scores/cells_spec spei/curve_spec asking_spec limits_spec bounds_spec proved_spec gamma_spec area_spec question_spec index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/plain watershed_texts/place_laws images/common_plain images/window_plain images/value_plain images/common_laws images/window_laws images/value_laws image_scores/reading_laws image_scores/plain_range image_scores/plain_rain image_scores/plain_cells plain_limits plain_gamma plain_area rule_plain image_scores/range_laws image_scores/score_laws image_scores/rain_laws image_scores/cells_laws format_laws limits_laws search_laws gamma_laws area_laws rule_laws one_laws watershed_texts/text_laws watershed_texts/whole_laws only_laws turned_laws reader_laws"
[ "$(tr '\n' ' ' < rain_scores/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py, said.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run
# here, and is held in the same way.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
63381d2231e9ce164bbe4b1d5253c366e2fecd8f6e60c018905ccdbced79a369 said.py
492bd108599dad56d670db1576733e0ce0001f32c6fade0344de67636126a812 rain_scores/marks.py
68f7a1de2b285c58099d4969cc8b024bc9d5b14b20aaa0dd56c0a953934cf459 rain_scores/model.py
ffae9252563c8d8d0885a4448988debb3293ed93d3cfacb97f4839da3ab78e82 rain_scores/examples.py
1ec2356d3d78ec7905ee7bc500a51da34b42c0c6dea08cbf17473e486e93b1e6 rain_scores/effects.py
83b68eb9aeb18c15e412cbc743a116aa0f701677cae055e3bff0d9a428d0afc1 rain_scores/wide.py
942fe7d3b7a7e9c8b04544e8ca349615cb9fb9900247c7c018d6fccde9a39ab6 rain_scores/real.py
26ad0d3c30807a0f2db2af3b36b98917606bbfcec1ab99986131bb1b096a96ea rain_scores/runner_test.py
39ee3373578426a13567976c949c559c0daffcf6c31c6e644fb6d1b5186b95b0 rain_scores/long_lines.py
2fcb4bcc8399e899091cb92ca39eedc159f9015f3591b6e6ac15d53f68198a7c rain_scores/breaks.py
3cdc1e698d726e68930e6ca1ab426c4e6a2de8c52398eae1ed85d7ec3cddf999 rain_scores/against_reference.py
6c0d877d70c01b578bc82b636588a79020147aa6502a8e54b749d4ad118aaf36 ../reference/image_scores/image_scores.py
bc99ef52e884b8bf794278d0e47dcd54f7036e77d1242a121c9331665dc3a1f7 ../reference/image_scores/made_up.py
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/rain_scores/'; grep -E '^(zones|watershed_texts|images|image_scores|spei)/' rain_scores/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / rain_scores/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples long_lines marks model real runner_test wide; do echo $m.py; done; echo build.sh; echo order.txt; echo said.txt; echo README.md; echo PLAN.md; echo lean; echo __pycache__)
strange=$(ls -A rain_scores | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
strange=$(ls -A rain_scores/lean | grep -v -x -F -e "$(printf '%s\n' Asked.lean Rain.lean Bell.lean Series.lean Height.lean Shape.lean Closing.lean Reader.lean Results.lean Said.txt translate.py check.py __pycache__)" || true); [ -z "$strange" ] || { echo "a file in lean that build.sh does not know: $strange"; exit 1; }
for f in rain_scores rain_scores/lean images image_scores spei watershed_texts zones areas trusted.py said.py $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#rain_scores/#' rain_scores/order.txt) rain_scores/run.ml rain_scores/said.txt rain_scores/{marks,model,examples,effects,wide,real,runner_test,long_lines,breaks,against_reference}.py ../reference/image_scores ../reference/image_scores/{image_scores,made_up}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden, and for
# classes of OCaml, whose word stands in many comments here.
twice=$(sed 's#.*/##' rain_scores/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat rain_scores/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / rain_scores/order.txt) run; do f=rain_scores/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' rain_scores/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 rain_scores/run.ml)
[ "${run_sum%% *}" = c88b3a9454cf27874c0d82377be724a150a68099a7347308bee66d5c97d99083 ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# The files that come from other folders of native are used as they are there: these are the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of another folder has changed: $file $sum"; exit 1; }; done <<END
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
f476100bd23818af1f997dbdc71b82d8f32e9d4999cb4b2f15b0974006ec07bc images/window_spec.ml
a6434e92c9a82651651dc2c3c59665fc9c7e13fedfa01a868ebcc198df2c3457 images/figure_spec.ml
6d759319c9a042fb0f1f6983e35e83ae7d277824836404c4ca61372674b338b5 images/value_spec.ml
e7699ea9bf42034c9b37128d6d5a4a818b38045184723ad234d7f9b5ef57af16 image_scores/asked_spec.ml
cf6b651a336d2bedcd66cf2707b4e6a933e14c72d711db3c6127f72a10a1b215 image_scores/range_spec.ml
987165455553357da4d46718df6bcb3bdb9bf7fde1a8b4fae934b4427f394885 image_scores/rain_spec.ml
b8e5c49a571347cb505d37fb4c530faaf967a30ed996c6f040c5ddc0f1366847 image_scores/cells_spec.ml
5da84543d1df1b88d293e0c9c874107c3f222794fe052e68d0fee6798eaf9fbf spei/curve_spec.ml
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
dee78bcbe3187901ac1e6b20afd312ebd54621b6c1d5e097ef986fe868d1b422 image_scores/reading_laws.ml
21c0fa9265d48aaf72c6f830b96668e7e5d3a569ea1e557790f9c6746f7de275 image_scores/plain_range.ml
8b905b8ba8245a948e377927943e8fb8ebdf6a7d16cc1f562cc2f5f01a3c9319 image_scores/plain_rain.ml
edefe386545cf248946e52969629117479775ffd89820b0bf0292386ea54d137 image_scores/plain_cells.ml
8fa8dd2bd6ba00ccb2f52b66ab1f615320da39b1ea7b25d7a7e65f0670f47015 image_scores/range_laws.ml
d65f299b32a71b4179e4c06df0bc789d244431aa85a830c02fbced4fbcf59df3 image_scores/score_laws.ml
dd563d865baea8a93e0d13e3efac125ead5721298079428b229acab018341807 image_scores/rain_laws.ml
92becb28b7f96f65cc7d51d1907b3c3df879e8b6e3ec0c135624c0d14f285ef4 image_scores/cells_laws.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
END
# What Lean proves speaks of the text of these three files: lean/check.py translates them. It needs Mathlib and is a step of its own, so here stand the
# checksums of the texts for which it ended without an error: the three files, the statements and proofs, of which some are those of native/spei and native/gamma,
# the translation, and the two files of native/lean that read what Lean has made.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is not the text that Lean checked: $sum"; exit 1; }; done <<END
5da84543d1df1b88d293e0c9c874107c3f222794fe052e68d0fee6798eaf9fbf spei/curve_spec.ml
b0a6a8a0a052d51fcaf474d952ad94b2dc32285afef9d3cd3a3ea44bbfaf85a5 rain_scores/bounds_spec.ml
7017154dcdb49164ae5bca29021e09370bd50a0db9ad05f3dab48f14055e23d4 rain_scores/proved_spec.ml
023b048e389e78a809397d105652b5d958b9cc3e170bd4fb2809cdb413f79169 spei/lean/Parts.lean
eda356129bfda8666b93a727ebcf4fc387c17ec658d04ce2a5c741a5a6a9f283 spei/lean/Sine.lean
17fee52f674140dd2fae2f6911b2f6fd541b5553b6b1f4631be3ee28c2220278 spei/lean/Normal.lean
3b3c6727ebe4d0d47b0536a07e3a958df622eab409a2dee9177c5344f81ddefb spei/lean/Edge.lean
91a2f37e12ed88b00aec93f63465e86799c64c2b7df143b7e046de512c0aae1e spei/lean/translate.py
63cd850ac8ff6bb168e573362db9d8a5a14d9aca3ee1cacea06857203f08e473 spei/lean/check.py
d24614898a66108837d1b14340643349b696df60e566abda0923f750af0ee94f gamma/lean/Gamma.lean
7a62ade2b6726a253e6d9e4ca9f9e97adf71d2b50ffd0ea825c2d09249d774e6 rain_scores/lean/Asked.lean
e8997f3fa0dc68550ae7faa83fe1976f1d8edad7373059ad3b1282e0d3022ae5 rain_scores/lean/Rain.lean
ad25c28cb11ca83209da682806a14b61399ef62280e4b75c0874fcaeacb80c3b rain_scores/lean/Bell.lean
5f81c9447e49d292e9a6287e3c876bd435b9da5f9e46aa6e36c2a54211e60aaf rain_scores/lean/Series.lean
1ac21b6504dd23703862937ad6801de4e472ca86dc8a240723dc7dce655e0b3c rain_scores/lean/Height.lean
d22c2f7f49e580faf4023c604d28707a13813471f34efdb34367eed10ca4d2d4 rain_scores/lean/Shape.lean
7877895dec1d9a60f6d72e023b163afbd6c0cf428fa99b0908d379701aa3693e rain_scores/lean/Closing.lean
dac04be99de0dc0a4f5cf478baf0ae405299a8e6b23bb92a36b99eb1d822e1ae rain_scores/lean/Reader.lean
e63dbc43990cf5da98ea5079bc471e5af6136db00581ad56a8cfc731cba2f102 rain_scores/lean/Results.lean
b33c63bdf263e9fdb6c64024ab0fc569bdda2b378292ccb243f6752e97e99cf5 rain_scores/lean/Said.txt
21609501ab7f2a833c438c2c243a48de810c187eece7d69091bdf1bb21e95458 rain_scores/lean/translate.py
dce891b0123d980a8a061a96da5b0543714761a67c65779b664efd8683725478 rain_scores/lean/check.py
be57340803a9638287572715381f6d4398b5c4096b4080c5a859390083b57411 lean/look.py
a4f1fd9a12ea1cb9c8664832158c128e326da6613407a404b391c5b953c877fc lean/Look.lean
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' rain_scores/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws
# for a reader, and what the statements in Lean ask for. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/rain_scores/contract.ml <<'END'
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
(* What stands here as [lean] is a law about all numbers that Lean has proved: Asked.vox_right of lean/Asked.lean says each of these for the same definitions, the
   text of proved_spec.ml, and lean/check.py checks it. Who has this law has the ones that ask for it. The laws without it rest on nothing but the proofs here. *)
let (from_lean @ total) (one : ((a : Bigint.t) -> (b : Bigint.t) -> (x : Bigint.t) -> (l : Bigint.t list) -> (k : Bigint.t) -> (why : Bigint.t) -> (m : Bigint.t) -> (how : Bigint.t) -> {u : unit | Proved_spec.is_one a b x l k why m how}) @ total) : One_laws.from_lean = { One_laws.one }
let (more_from_lean @ total) (more : ((a : Bigint.t) -> (b : Bigint.t) -> (x : Bigint.t) -> (y : Bigint.t) -> (l : Bigint.t list) -> (k : Bigint.t) -> (m : Bigint.t) -> {u : unit | Proved_spec.is_more a b x y l k m}) @ total) : Reader_laws.more_from_lean = { Reader_laws.more }
let (dry_from_lean @ total) (dry : ((a : Bigint.t) -> (b : Bigint.t) -> (x : Bigint.t) -> (l : Bigint.t list) -> (k : Bigint.t) -> (m : Bigint.t) -> {u : unit | Proved_spec.is_dry a b x l k m}) @ total) : Reader_laws.dry_from_lean = { Reader_laws.dry }
let (times_from_lean @ total) (times : ((a : Bigint.t) -> (b : Bigint.t) -> (x : Bigint.t) -> (c : Bigint.t) -> (l : Bigint.t list) -> (k : Bigint.t) -> (m : Bigint.t) -> {u : unit | Proved_spec.is_times a b x c l k m}) @ total) : Reader_laws.times_from_lean = { Reader_laws.times }
(* No other lines are right, an input can be cut into lines in one way only, and a line into words. *)
let (no_other @ total) (lean : One_laws.from_lean) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) : {u : unit | x === y} = Only_laws.only_one lean l x y
let (no_other_lines @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Only_laws.one_cutting b l m)
let (no_other_words @ total) (t : Text_spec.text) (a : {a : Text_spec.text list | Text_laws.is_cut t a}) (b : {b : Text_spec.text list | Text_laws.is_cut t b}) : {u : unit | a === b} = Only_laws.one_cut t a b
(* The same without any text: the values of the answer are right for the words of a line, and no others are. *)
let (right_values @ total) (l : Word_spec.word list) : {u : unit | Rule_plain.right l (Question_spec.reply l)} = Rule_laws.reply_is_right l
let (no_other_values @ total) (lean : One_laws.from_lean) (l : Word_spec.word list) (a : {a : Bigint.t option list | Rule_plain.right l a}) (b : {b : Bigint.t option list | Rule_plain.right l b}) : {u : unit | a === b} = One_laws.one_answer lean l a b

(* The types of the laws below. Each can be made of any parts. *)
let (window_of @ total) (from : Bigint.t) (behind : Bigint.t) : Asked_spec.window = { Asked_spec.from; behind }
let (scale_of @ total) (a : Bigint.t) (b : Bigint.t) : Asked_spec.scale = { Asked_spec.a; b }
let (day_of @ total) (day : Bigint.t) (rain : Bigint.t option list) : Asked_spec.day_rain = { Asked_spec.day; rain }
let (rain_of @ total) (least_years : Bigint.t) (one_less : bool) (level_zero : bool) (rain_scale : Asked_spec.scale) (season : Asked_spec.window) (past : Asked_spec.window list) (cells : Bigint.t list) (days : Asked_spec.day_rain list) : Asked_spec.rain_asked =
  { Asked_spec.least_years; one_less; level_zero; rain_scale; season; past; cells; days }
let (cells_of @ total) (each : Asked_spec.rain_asked) (all_needed : bool) (fine : Bigint.t) : Asked_spec.cells_asked = { Asked_spec.each; all_needed; fine }
let (question_of @ total) (n : Asking_spec.ask) : bool = match n with Asking_spec.Score _ | Asking_spec.Area _ -> true

(* The format: a line that is written for a question is read as this one, and a line in which a question is read is written for it. A line has room for one number of
   each cell on each day, and none for [spread] and [flat] of an area, so [is_fit] asks for that. *)
let (written_is_read @ total) (n : {n : Asking_spec.ask | Asking_spec.is_fit n}) : {u : unit | Asking_spec.asked_in (Asking_spec.words_for n) === Some n} = Format_laws.made_is_read n
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Asking_spec.asked_in l with Some n -> l === Asking_spec.words_for n && Asking_spec.is_fit n | None -> true} = Format_laws.read_is_made l
(* What is given for the words of a question is right for it. *)
let (right_for_it @ total) (n : {n : Asking_spec.ask | Asking_spec.is_fit n}) : {u : unit | Question_spec.reply (Asking_spec.words_for n) === Question_spec.answer n && Rule_plain.right_for n (Question_spec.answer n)} =
  Format_laws.made_is_read n; Rule_laws.with_question (Asking_spec.words_for n) n (Question_spec.answer n); Rule_laws.answer_right n
let (no_other_for_it @ total) (lean : One_laws.from_lean) (n : Asking_spec.ask) (a : {a : Bigint.t option list | Rule_plain.right_for n a}) : {u : unit | a === Question_spec.answer n} = Rule_laws.answer_right n; One_laws.answer_one lean n a (Question_spec.answer n)

(* {1 For Lean}  A question that is not refused and has none of the first four reasons meets the premises of the theorems of lean/Asked.lean, and what is given for it is
   an answer in the sense of [is_answer], which is where these theorems begin. *)
let (for_lean @ total) (r : {r : Asked_spec.rain_asked | Reader_laws.is_asked (Asking_spec.Score r) && Plain_gamma.reason_known r = 0Z}) :
    {u : unit | let s = r.Asked_spec.rain_scale in let x = Plain_rain.rain_in_all r r.Asked_spec.season in let l = Plain_gamma.past_rains r r.Asked_spec.past in let a = Question_spec.answer (Asking_spec.Score r) in
      Bounds_spec.is_question s.Asked_spec.a s.Asked_spec.b x l && Bigint.( <= ) s.Asked_spec.a (Bigint.( * ) 1_000Z s.Asked_spec.b)
      && Bounds_spec.is_answer s.Asked_spec.a s.Asked_spec.b x l (match Reader_laws.value_in a with Some k -> k | None -> 0Z) (Reader_laws.reason_in a)} =
  let a = Question_spec.answer (Asking_spec.Score r) in Reader_laws.score_is r; Gamma_laws.premise_met r; Plain_gamma.is_told_def r (Reader_laws.value_in a) (Reader_laws.reason_in a)
(* A question is left open only when the years have no shape that the definition reaches, or when the bounds for one of the edges of the rounding do not say on which side
   of it the height is. [some_open] looks at each edge that a score can have. *)
let (only_when_open @ total) (r : {r : Asked_spec.rain_asked | Reader_laws.is_asked (Asking_spec.Score r) && Reader_laws.reason_in (Question_spec.answer (Asking_spec.Score r)) = 5Z}) :
    {u : unit | let s = r.Asked_spec.rain_scale in let x = Plain_rain.rain_in_all r r.Asked_spec.season in let l = Plain_gamma.past_rains r r.Asked_spec.past in
      Bounds_spec.no_shape x l || Bounds_spec.some_open s.Asked_spec.a s.Asked_spec.b x l (Bigint.( - ) 0Z (Bigint.( * ) 6Z s.Asked_spec.a)) (Bigint.( + ) (Bigint.( * ) 6Z s.Asked_spec.a) 1Z)} =
  let s = r.Asked_spec.rain_scale in Reader_laws.reasons_are r; let a = Question_spec.answer (Asking_spec.Score r) in Reader_laws.score_is r; Plain_gamma.is_told_def r (Reader_laws.value_in a) (Reader_laws.reason_in a); Plain_gamma.reason_known_def r;
  Bounds_spec.is_answer_def s.Asked_spec.a s.Asked_spec.b (Plain_rain.rain_in_all r r.Asked_spec.season) (Plain_gamma.past_rains r r.Asked_spec.past) 0Z 5Z

(* {1 Which reason, exactly when} *)

(* An answer without one of the first four reasons has a score or the reason 5, and no other reason is given. *)
let (reasons_are @ total) (r : {r : Asked_spec.rain_asked | Reader_laws.is_asked (Asking_spec.Score r)}) :
    {u : unit | let a = Question_spec.answer (Asking_spec.Score r) in let why = Reader_laws.reason_in a in let lost = Plain_rain.is_unknown r r.Asked_spec.season in let years = Plain_range.amount_of r.Asked_spec.past in let known = Plain_rain.known_years r r.Asked_spec.past in
      let wet = Plain_rain.wet_years r r.Asked_spec.past in let least = r.Asked_spec.least_years in
      (why = 1Z) === lost && (why = 2Z) === (not lost && Bigint.( < ) known years) && (why = 3Z) === (not lost && known = years && Bigint.( < ) wet least)
      && (why = 4Z || why = 0Z || why = 5Z) === (not lost && known = years && Bigint.( <= ) least wet)
      && (match Reader_laws.value_in a with Some _ -> why = 0Z | None -> not (why = 0Z))} = Reader_laws.reasons_are r
(* Reason 4: each past total is 0 or the largest one. *)
let (reason_4_is @ total) (r : {r : Asked_spec.rain_asked | Reader_laws.is_asked (Asking_spec.Score r)}) :
    {u : unit | let l = Plain_gamma.past_rains r r.Asked_spec.past in (Reader_laws.reason_in (Question_spec.answer (Asking_spec.Score r)) = 4Z)
      === (not (Plain_rain.is_unknown r r.Asked_spec.season) && Plain_rain.known_years r r.Asked_spec.past = Plain_range.amount_of r.Asked_spec.past && Bigint.( <= ) r.Asked_spec.least_years (Plain_rain.wet_years r r.Asked_spec.past) && Reader_laws.each_dry_or l (Reader_laws.largest l))} =
  Reader_laws.reason_4_is r

(* {1 The past years, more rain, and a common factor} *)

(* The order of the past years changes no answer, of a score and of an area, refusals included. [arranged places] is each order of a list for some places. *)
let (order_of_years @ total) (places : Bigint.t list) (n : Asking_spec.ask) : {u : unit | Question_spec.answer (Turned_laws.years_in_order places n) === Question_spec.answer n} = Turned_laws.order_of_years places n
(* The same past totals and at least as much rain in the window: the score is not smaller. *)
let (more_rain @ total) (lean : Reader_laws.more_from_lean) (r : {r : Asked_spec.rain_asked | Reader_laws.has_score r})
    (q : {q : Asked_spec.rain_asked | Reader_laws.has_score q && Plain_gamma.past_rains q q.Asked_spec.past === Plain_gamma.past_rains r r.Asked_spec.past && q.Asked_spec.rain_scale === r.Asked_spec.rain_scale && Bigint.( <= ) (Plain_rain.rain_in_all r r.Asked_spec.season) (Plain_rain.rain_in_all q q.Asked_spec.season)}) :
    {u : unit | match Reader_laws.value_in (Question_spec.answer (Asking_spec.Score r)), Reader_laws.value_in (Question_spec.answer (Asking_spec.Score q)) with Some k, Some m -> Bigint.( <= ) k m | _ -> false} = Reader_laws.more_rain lean r q
(* A dry past year more, in front of the others, and by the order of the years at any place: the score is not smaller. This holds for a dry window, too. *)
let (one_dry_year @ total) (lean : Reader_laws.dry_from_lean) (w : Asked_spec.window) (r : {r : Asked_spec.rain_asked | Reader_laws.has_score r && Plain_rain.rain_in_all r w = 0Z && Reader_laws.has_score (Reader_laws.with_year w r)}) :
    {u : unit | match Reader_laws.value_in (Question_spec.answer (Asking_spec.Score r)), Reader_laws.value_in (Question_spec.answer (Asking_spec.Score (Reader_laws.with_year w r))) with Some k, Some m -> Bigint.( <= ) k m | _ -> false} = Reader_laws.one_dry_year lean w r
(* [c] times as much rain in each cell on each day: the same score, if both have one. *)
let (common_factor @ total) (lean : Reader_laws.times_from_lean) (c : {c : Bigint.t | Bigint.( <= ) 1Z c}) (r : {r : Asked_spec.rain_asked | Reader_laws.has_score r && Reader_laws.has_score (Reader_laws.rain_times c r)}) :
    {u : unit | Reader_laws.value_in (Question_spec.answer (Asking_spec.Score (Reader_laws.rain_times c r))) === Reader_laws.value_in (Question_spec.answer (Asking_spec.Score r))} = Reader_laws.common_factor lean c r

(* {1 The mean of the scores of the cells} *)

(* The values of each cell in their places are right for section 2 with this cell alone, and there are as many as cells. *)
let (cells_have_theirs @ total) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) :
    {u : unit | Plain_area.cells_told q q.Asked_spec.each.Asked_spec.days q.Asked_spec.each.Asked_spec.cells 0Z (Reader_laws.marks_in (Question_spec.answer (Asking_spec.Area q)))} = Reader_laws.cells_have_theirs q
(* The weight behind an answer is at most that of all cells, and with [short] = none a mean has all of them behind it. No mean is given when a cell has the reason 5. *)
let (weight_behind @ total) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) :
    {u : unit | let a = Question_spec.answer (Asking_spec.Area q) in let all = Reader_laws.weight_sum q.Asked_spec.each.Asked_spec.cells in let k = Reader_laws.weight_in a in let why = Reader_laws.reason_in a in Bigint.( <= ) 0Z k && Bigint.( <= ) k all
      && (match Reader_laws.value_in a with Some _ -> why = 0Z && Bigint.( <= ) 1Z k && (not q.Asked_spec.all_needed || k = all) && not (Plain_area.undecided_in (Reader_laws.marks_in a)) | None -> why = 3Z || (why = 1Z && k = 0Z) || (why = 2Z && q.Asked_spec.all_needed && Bigint.( < ) k all))} =
  Reader_laws.weight_behind q
(* With each score from [low] to [high], in steps of 1 / [fine], the mean is there too but for half a step of 1 / [b]: rounding does no more. *)
let (mean_between @ total) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) (low : Bigint.t) (high : {h : Bigint.t | Reader_laws.marks_between (Reader_laws.marks_in (Question_spec.answer (Asking_spec.Area q))) low h}) :
    {u : unit | let g = Bigint.( * ) q.Asked_spec.fine q.Asked_spec.each.Asked_spec.rain_scale.Asked_spec.b in let a = q.Asked_spec.each.Asked_spec.rain_scale.Asked_spec.a in
      match Reader_laws.value_in (Question_spec.answer (Asking_spec.Area q)) with
      | Some m -> Bigint.( < ) (Bigint.( * ) (Bigint.( * ) 2Z low) a) (Bigint.( * ) (Bigint.( + ) (Bigint.( * ) 2Z m) 1Z) g) && Bigint.( <= ) (Bigint.( * ) (Bigint.( - ) (Bigint.( * ) 2Z m) 1Z) g) (Bigint.( * ) (Bigint.( * ) 2Z high) a)
      | None -> true} = Reader_laws.mean_between q low high
(* Which reason an area has, exactly when: 3 when some cell has the reason 5, else 1 when no weight has a score, else 2 when each cell has to have one and some weight has none. *)
let (area_reasons_are @ total) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) :
    {u : unit | let a = Question_spec.answer (Asking_spec.Area q) in let why = Reader_laws.reason_in a in let k = Reader_laws.weight_in a in let all = Reader_laws.weight_sum q.Asked_spec.each.Asked_spec.cells in let left_open = Plain_area.undecided_in (Reader_laws.marks_in a) in
      (why = 3Z) === left_open && (why = 1Z) === (not left_open && k = 0Z) && (why = 2Z) === (not left_open && Bigint.( <= ) 1Z k && q.Asked_spec.all_needed && Bigint.( < ) k all)
      && (why = 0Z) === (not left_open && Bigint.( <= ) 1Z k && (not q.Asked_spec.all_needed || k = all))} = Reader_laws.area_reasons_are q
(* K and the mean, from the scores and the weights as sums: with S the sum of weight times score, and K that of the weights of the cells with a score, the mean m is a whole number
   with m - 1/2 <= S a / (K fine b) < m + 1/2. *)
let (mean_is @ total) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) :
    {u : unit | let a = Question_spec.answer (Asking_spec.Area q) in let cells = q.Asked_spec.each.Asked_spec.cells in let scale = q.Asked_spec.each.Asked_spec.rain_scale in
      let s = Bigint.( * ) (Reader_laws.sum_of_points cells (Reader_laws.marks_in a)) scale.Asked_spec.a in let k = Reader_laws.sum_with_score cells (Reader_laws.marks_in a) in let g = Bigint.( * ) (Bigint.( * ) k q.Asked_spec.fine) scale.Asked_spec.b in
      Reader_laws.weight_in a = k
      && (match Reader_laws.value_in a with Some m -> Bigint.( <= ) (Bigint.( - ) (Bigint.( * ) 2Z (Bigint.( * ) m g)) g) (Bigint.( * ) 2Z s) && Bigint.( < ) (Bigint.( * ) 2Z s) (Bigint.( + ) (Bigint.( * ) 2Z (Bigint.( * ) m g)) g) | None -> true)} = Reader_laws.mean_is q
(* The score and the reason of each cell are those that the program gives to the question of section 2 about this cell alone, with the weight 1 and the scale fine / 1. *)
let (cells_are_alone @ total) (lean : One_laws.from_lean) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) :
    {u : unit | Reader_laws.each_alone q q.Asked_spec.each.Asked_spec.cells 0Z (Reader_laws.marks_in (Question_spec.answer (Asking_spec.Area q)))} = Reader_laws.cells_are_alone lean q

(* {1 Which questions are refused, the two numbers of years, and what a cell and a total are}  The numbers, names and fields stand here in full. The proofs are here too, so that a rule that
   is misread alike in the definition and in the second statement ends in one of these statements. *)

(* The name of the refusal of a score, the first that holds, or 0. *)
let[@def] name_of_refusal (r : Asked_spec.rain_asked) : Bigint.t =
  let cells = Plain_range.amount_of r.Asked_spec.cells in let days = Plain_range.amount_of r.Asked_spec.days in let past = Plain_range.amount_of r.Asked_spec.past in let least = r.Asked_spec.least_years in
  let a = r.Asked_spec.rain_scale.Asked_spec.a in let b = r.Asked_spec.rain_scale.Asked_spec.b in
  if Bigint.( < ) cells 1Z || Bigint.( < ) 1_000Z cells || Bigint.( < ) 84_005Z days || Bigint.( < ) past 1Z || Bigint.( < ) 200Z past then 11Z
  else if Plain_range.bad_window r.Asked_spec.season || Plain_range.some_bad_window r.Asked_spec.past then 12Z else if Plain_range.bad_day (Plain_range.days_in r.Asked_spec.days) then 13Z
  else if Plain_range.bad_rain r.Asked_spec.days then 14Z else if Plain_range.bad_weight r.Asked_spec.cells then 17Z else if Bigint.( < ) least 2Z || Bigint.( < ) 200Z least then 18Z
  else if Bigint.( < ) a 1Z || Bigint.( < ) 1_000_000_000Z a || Bigint.( < ) b 1Z || Bigint.( < ) 1_000_000_000Z b || Bigint.( < ) (Bigint.( * ) 1_000Z b) a then 19Z else 0Z
(* Which question is refused, exactly when, and by which name: the first that holds. Any other question gets a 0 and an answer with a reason. *)
let (refusals_are @ total) (n : Asking_spec.ask) :
    {u : unit | let why = (match n with Asking_spec.Score r -> name_of_refusal r
        | Asking_spec.Area q -> let why = name_of_refusal q.Asked_spec.each in if why = 0Z && (Bigint.( < ) q.Asked_spec.fine 1Z || Bigint.( < ) 1_000Z q.Asked_spec.fine) then 19Z else why) in
      if why = 0Z then Reader_laws.is_asked n && (match Question_spec.answer n with Some z :: _ :: Some _ :: _ -> z = 0Z | _ -> false) else Question_spec.answer n === [ Some why ]} =
  Reader_laws.is_asked_def n; Limits_laws.limits_are n; Plain_limits.checks_for_def n; Question_spec.answer_def n; Question_spec.figures_def n; Cell_spec.refuse_def (Limits_spec.refusal_of n);
  let r = (match n with Asking_spec.Score r -> r | Asking_spec.Area q -> q.Asked_spec.each) in let s = r.Asked_spec.rain_scale in Reader_laws.first_name r; name_of_refusal_def r; Plain_range.rain_checks_def r;
  Plain_range.off_def 1Z (Plain_range.amount_of r.Asked_spec.cells) 1_000Z; Plain_range.off_def 1Z (Plain_range.amount_of r.Asked_spec.past) 200Z; Plain_range.off_def 2Z r.Asked_spec.least_years 200Z;
  Plain_range.bad_scale_def s; Plain_range.off_def 1Z s.Asked_spec.a 1_000_000_000Z; Plain_range.off_def 1Z s.Asked_spec.b 1_000_000_000Z;
  match n with
  | Asking_spec.Score r -> Gamma_spec.score_figures_def r
  | Asking_spec.Area q -> Area_spec.area_figures_def q; Plain_range.off_def 1Z q.Asked_spec.fine 1_000Z; Reader_laws.name_behind q.Asked_spec.each { Common_plain.code = 19Z; holds_ = Plain_range.off 1Z q.Asked_spec.fine 1_000Z }
(* The two numbers behind a score, with each reason: the past windows whose total is there, and those of them with rain. *)
let (years_are_told @ total) (r : {r : Asked_spec.rain_asked | Reader_laws.is_asked (Asking_spec.Score r)}) :
    {u : unit | match Question_spec.answer (Asking_spec.Score r) with [ _; _; Some _; Some known; Some wet ] -> known = Plain_rain.known_years r r.Asked_spec.past && wet = Plain_rain.wet_years r r.Asked_spec.past | _ -> false} =
  let n = Asking_spec.Score r in let a = Question_spec.answer n in Reader_laws.asked_is n; Rule_plain.says_def n a; Plain_gamma.says_score_def r a; refusals_are n
(* The question about the cell [i] alone, field by field. With cells_are_alone this says what the score of a cell is. *)
let (cell_alone_is @ total) (q : Asked_spec.cells_asked) (i : Bigint.t) :
    {u : unit | let e = q.Asked_spec.each in Plain_cells.cell_asked q e.Asked_spec.days i === ({ Asked_spec.least_years = e.Asked_spec.least_years; one_less = e.Asked_spec.one_less; level_zero = e.Asked_spec.level_zero; rain_scale = { Asked_spec.a = q.Asked_spec.fine; b = 1Z };
      season = e.Asked_spec.season; past = e.Asked_spec.past; cells = [ 1Z ]; days = Plain_cells.only_cell i e.Asked_spec.days })} = Plain_cells.cell_asked_def q q.Asked_spec.each.Asked_spec.days i
(* A window cut in two: its total is the sum of both, and it is missing when that of one of them is. *)
let (window_in_two @ total) (r : Asked_spec.rain_asked) (from : Bigint.t) (cut : {c : Bigint.t | Bigint.( <= ) from c}) (behind : {s : Bigint.t | Bigint.( <= ) cut s}) :
    {u : unit | let w = { Asked_spec.from; behind } in let u = { Asked_spec.from; behind = cut } in let v = { Asked_spec.from = cut; behind } in
      Plain_rain.rain_in_all r w = Bigint.( + ) (Plain_rain.rain_in_all r u) (Plain_rain.rain_in_all r v) && Plain_rain.is_unknown r w === (Plain_rain.is_unknown r u || Plain_rain.is_unknown r v)} =
  let w = { Asked_spec.from; behind } in let u = { Asked_spec.from; behind = cut } in let v = { Asked_spec.from = cut; behind } in Plain_rain.rain_in_all_def r w; Plain_rain.rain_in_all_def r u; Plain_rain.rain_in_all_def r v;
  Plain_rain.is_unknown_def r w; Plain_rain.is_unknown_def r u; Plain_rain.is_unknown_def r v; Reader_laws.parts_add from cut behind r.Asked_spec.cells r.Asked_spec.days
(* One day and one cell more, in front of any others: its weight times its rain comes to the total of the day, and there is no total when its rain is not known. A day without cells has the total 0. *)
let (a_cell_more @ total) (r : Asked_spec.rain_asked) (d : Bigint.t) (w : Bigint.t) (v : Bigint.t option) (cells : Bigint.t list) (rain : Bigint.t option list) :
    {o : unit | let q = { r with Asked_spec.cells = w :: cells; days = [ { Asked_spec.day = d; rain = v :: rain } ] } in let p = { r with Asked_spec.cells = cells; days = [ { Asked_spec.day = d; rain } ] } in let none = { r with Asked_spec.cells = []; days = [ { Asked_spec.day = d; rain = [] } ] } in
      let one = { Asked_spec.from = d; behind = Bigint.( + ) d 1Z } in
      Plain_rain.is_unknown q one === (Plain_rain.is_unknown p one || (match v with None -> true | Some _ -> false)) && not (Plain_rain.is_unknown none one) && Plain_rain.rain_in_all none one = 0Z
      && (match v with Some v -> Plain_rain.rain_in_all q one = Bigint.( + ) (Bigint.( * ) w v) (Plain_rain.rain_in_all p one) | None -> true)} =
  Reader_laws.one_day_is r d (w :: cells) (v :: rain); Reader_laws.one_day_is r d cells rain; Reader_laws.one_day_is r d [] []; Plain_rain.weighed_def (w :: cells) (v :: rain); Plain_rain.some_unknown_def (w :: cells) (v :: rain); Plain_rain.weighed_def [] []; Plain_rain.some_unknown_def [] []
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the places of the numbers and the order of the refusals are
# here. So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. The format and the words of
# the laws above have theirs too. Only Bigint is opened, for the signs of arithmetic, and no file of the proof gives another thing one of its names.
cat > build/rain_scores/words.ml <<'END'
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
let (plain_range_off_known @ total) (low : t) (v : t option) (high : t) : {ok : unit | Plain_range.off_known low v high === (match v with Some v -> Plain_range.off low v high | None -> false)} = Plain_range.off_known_def low v high
let (plain_range_amount_of @ total) (l : ('a : immutable_data) list) : {ok : unit | Plain_range.amount_of l === (match l with [] -> 0Z | _ :: r -> Plain_range.amount_of r + 1Z)} = Plain_range.amount_of_def l
let (plain_range_bad_window @ total) (w : Asked_spec.window) : {ok : unit | Plain_range.bad_window w === (w.Asked_spec.behind <= w.Asked_spec.from || w.Asked_spec.from + 366Z < w.Asked_spec.behind || w.Asked_spec.from < 0Z || 84_005Z < w.Asked_spec.behind)} = Plain_range.bad_window_def w
let (plain_range_some_bad_window @ total) (l : Asked_spec.window list) : {ok : unit | Plain_range.some_bad_window l === (match l with [] -> false | w :: r -> Plain_range.some_bad_window r || Plain_range.bad_window w)} = Plain_range.some_bad_window_def l
let (plain_range_bad_day @ total) (l : t list) : {ok : unit | Plain_range.bad_day l === (match l with [] -> false | f :: r -> Plain_range.bad_day r || Plain_range.off 0Z f 84_004Z || (match r with [] -> false | n :: _ -> n <= f))} = Plain_range.bad_day_def l
let (plain_range_days_in @ total) (l : Asked_spec.day_rain list) : {ok : unit | Plain_range.days_in l === (match l with [] -> [] | d :: r -> d.Asked_spec.day :: Plain_range.days_in r)} = Plain_range.days_in_def l
let (plain_range_bad_value @ total) (l : t option list) (low : t) (high : t) : {ok : unit | Plain_range.bad_value l low high === (match l with [] -> false | v :: r -> Plain_range.bad_value r low high || Plain_range.off_known low v high)} = Plain_range.bad_value_def l low high
let (plain_range_bad_rain @ total) (l : Asked_spec.day_rain list) : {ok : unit | Plain_range.bad_rain l === (match l with [] -> false | d :: r -> Plain_range.bad_rain r || Plain_range.bad_value d.Asked_spec.rain 0Z 10_000_000Z)} = Plain_range.bad_rain_def l
let (plain_range_bad_weight @ total) (l : t list) : {ok : unit | Plain_range.bad_weight l === (match l with [] -> false | w :: r -> Plain_range.bad_weight r || Plain_range.off 1Z w 1_000_000_000Z)} = Plain_range.bad_weight_def l
let (plain_range_bad_scale @ total) (s : Asked_spec.scale) : {ok : unit | Plain_range.bad_scale s === (Plain_range.off 1Z s.Asked_spec.a 1_000_000_000Z || Plain_range.off 1Z s.Asked_spec.b 1_000_000_000Z)} = Plain_range.bad_scale_def s
let (plain_range_bad_band @ total) (l : Asked_spec.shot list) : {ok : unit | Plain_range.bad_band l === (match l with [] -> false | s :: r -> Plain_range.bad_band r || Plain_range.off_known (-32_768Z) s.Asked_spec.red 32_767Z || Plain_range.off_known (-32_768Z) s.Asked_spec.near 32_767Z || Plain_range.off_known (-32_768Z) s.Asked_spec.third 32_767Z)} = Plain_range.bad_band_def l
let (plain_range_bad_quality @ total) (l : Asked_spec.shot list) : {ok : unit | Plain_range.bad_quality l === (match l with [] -> false | s :: r -> Plain_range.bad_quality r || Plain_range.off_known 0Z s.Asked_spec.quality 65_535Z)} = Plain_range.bad_quality_def l
let (plain_range_some_bad_band @ total) (l : Asked_spec.pixel list) : {ok : unit | Plain_range.some_bad_band l === (match l with [] -> false | p :: r -> Plain_range.some_bad_band r || Plain_range.bad_band p.Asked_spec.shots)} = Plain_range.some_bad_band_def l
let (plain_range_some_bad_quality @ total) (l : Asked_spec.pixel list) : {ok : unit | Plain_range.some_bad_quality l === (match l with [] -> false | p :: r -> Plain_range.some_bad_quality r || Plain_range.bad_quality p.Asked_spec.shots)} = Plain_range.some_bad_quality_def l
let (plain_range_bad_cropland @ total) (l : Asked_spec.pixel list) : {ok : unit | Plain_range.bad_cropland l === (match l with [] -> false | p :: r -> Plain_range.bad_cropland r || Plain_range.off 0Z p.Asked_spec.weight 1_000_000_000Z)} = Plain_range.bad_cropland_def l
let (plain_range_bad_inside @ total) (i : Asked_spec.inside) : {ok : unit | Plain_range.bad_inside i === (match i with Asked_spec.Start -> false | Asked_spec.Days n -> Plain_range.off 1Z n 8Z)} = Plain_range.bad_inside_def i
let (plain_range_rain_checks @ total) (r : Asked_spec.rain_asked) : {ok : unit | Plain_range.rain_checks r === ([ { Common_plain.code = 11Z; Common_plain.holds_ = Plain_range.off 1Z (Plain_range.amount_of r.Asked_spec.cells) 1_000Z || 84_006Z <= Plain_range.amount_of r.Asked_spec.days || Plain_range.off 1Z (Plain_range.amount_of r.Asked_spec.past) 200Z }; { Common_plain.code = 12Z; Common_plain.holds_ = Plain_range.bad_window r.Asked_spec.season || Plain_range.some_bad_window r.Asked_spec.past }; { Common_plain.code = 13Z; Common_plain.holds_ = Plain_range.bad_day (Plain_range.days_in r.Asked_spec.days) }; { Common_plain.code = 14Z; Common_plain.holds_ = Plain_range.bad_rain r.Asked_spec.days }; { Common_plain.code = 17Z; Common_plain.holds_ = Plain_range.bad_weight r.Asked_spec.cells }; { Common_plain.code = 18Z; Common_plain.holds_ = Plain_range.off 2Z r.Asked_spec.least_years 200Z }; { Common_plain.code = 19Z; Common_plain.holds_ = Plain_range.bad_scale r.Asked_spec.rain_scale || 1_000Z * r.Asked_spec.rain_scale.Asked_spec.b < r.Asked_spec.rain_scale.Asked_spec.a } ])} = Plain_range.rain_checks_def r
let (plain_range_green_checks @ total) (g : Asked_spec.green_asked) : {ok : unit | Plain_range.green_checks g === ([ { Common_plain.code = 11Z; Common_plain.holds_ = 5_001Z <= Plain_range.amount_of g.Asked_spec.starts || Plain_range.off 1Z (Plain_range.amount_of g.Asked_spec.pixels) 1_000Z || Plain_range.off 1Z (Plain_range.amount_of g.Asked_spec.windows) 200Z || 1_000_000Z < Plain_range.amount_of g.Asked_spec.starts * Plain_range.amount_of g.Asked_spec.pixels }; { Common_plain.code = 12Z; Common_plain.holds_ = Plain_range.some_bad_window g.Asked_spec.windows || Plain_range.bad_inside g.Asked_spec.inside }; { Common_plain.code = 13Z; Common_plain.holds_ = Plain_range.bad_day g.Asked_spec.starts }; { Common_plain.code = 15Z; Common_plain.holds_ = Plain_range.some_bad_band g.Asked_spec.pixels || Plain_range.off (-32_768Z) g.Asked_spec.lo 32_767Z || Plain_range.off (-32_768Z) g.Asked_spec.hi 32_767Z || g.Asked_spec.hi < g.Asked_spec.lo }; { Common_plain.code = 16Z; Common_plain.holds_ = Plain_range.some_bad_quality g.Asked_spec.pixels }; { Common_plain.code = 17Z; Common_plain.holds_ = Plain_range.bad_cropland g.Asked_spec.pixels }; { Common_plain.code = 18Z; Common_plain.holds_ = Plain_range.off 1Z g.Asked_spec.least_values 200Z }; { Common_plain.code = 19Z; Common_plain.holds_ = Plain_range.bad_scale g.Asked_spec.green_scale } ])} = Plain_range.green_checks_def g
let (plain_range_and_then @ total) (l : Common_plain.check list) (m : Common_plain.check list) : {ok : unit | Plain_range.and_then l m === (match l with [] -> m | c :: r -> c :: Plain_range.and_then r m)} = Plain_range.and_then_def l m
let (plain_range_cells_checks @ total) (q : Asked_spec.cells_asked) : {ok : unit | Plain_range.cells_checks q === (Plain_range.and_then (Plain_range.rain_checks q.Asked_spec.each) [ { Common_plain.code = 19Z; Common_plain.holds_ = Plain_range.off 1Z q.Asked_spec.fine 1_000_000_000_000Z } ])} = Plain_range.cells_checks_def q
let (plain_range_checks_of @ total) (n : Asked_spec.question) : {ok : unit | Plain_range.checks_of n === (match n with Asked_spec.Rain r -> Plain_range.rain_checks r | Asked_spec.Green g -> Plain_range.green_checks g | Asked_spec.Cells q -> Plain_range.cells_checks q)} = Plain_range.checks_of_def n
let (plain_rain_rain_on @ total) (k : t) (l : Asked_spec.day_rain list) : {ok : unit | Plain_rain.rain_on k l === (match l with [] -> None | d :: r -> if d.Asked_spec.day = k then Some d.Asked_spec.rain else Plain_rain.rain_on k r)} = Plain_rain.rain_on_def k l
let (plain_rain_some_unknown @ total) (cells : t list) (rain : t option list) : {ok : unit | Plain_rain.some_unknown cells rain === (match cells, rain with _ :: c, v :: r -> Plain_rain.some_unknown c r || (match v with None -> true | Some _ -> false) | _ -> false)} = Plain_rain.some_unknown_def cells rain
let (plain_rain_weighed @ total) (cells : t list) (rain : t option list) : {ok : unit | Plain_rain.weighed cells rain === (match cells, rain with w :: c, v :: r -> Plain_rain.weighed c r + (match v with Some v -> v * w | None -> 0Z) | _ -> 0Z)} = Plain_rain.weighed_def cells rain
let (plain_rain_is_lost @ total) (k : t) (cells : t list) (l : Asked_spec.day_rain list) : {ok : unit | Plain_rain.is_lost k cells l === (match Plain_rain.rain_on k l with None -> true | Some rain -> Plain_rain.some_unknown cells rain)} = Plain_rain.is_lost_def k cells l
let (plain_rain_fallen @ total) (k : t) (cells : t list) (l : Asked_spec.day_rain list) : {ok : unit | Plain_rain.fallen k cells l === (match Plain_rain.rain_on k l with None -> 0Z | Some rain -> Plain_rain.weighed cells rain)} = Plain_rain.fallen_def k cells l
let (plain_rain_some_lost @ total) (first_ : t) (stop : t) (cells : t list) (l : Asked_spec.day_rain list) : {ok : unit | Plain_rain.some_lost first_ stop cells l === (first_ < stop && (Plain_rain.is_lost first_ cells l || Plain_rain.some_lost (first_ + 1Z) stop cells l))} = Plain_rain.some_lost_def first_ stop cells l
let (plain_rain_all_fallen @ total) (first_ : t) (stop : t) (cells : t list) (l : Asked_spec.day_rain list) : {ok : unit | Plain_rain.all_fallen first_ stop cells l === (if stop <= first_ then 0Z else Plain_rain.fallen first_ cells l + Plain_rain.all_fallen (first_ + 1Z) stop cells l)} = Plain_rain.all_fallen_def first_ stop cells l
let (plain_rain_is_unknown @ total) (r : Asked_spec.rain_asked) (w : Asked_spec.window) : {ok : unit | Plain_rain.is_unknown r w === (Plain_rain.some_lost w.Asked_spec.from w.Asked_spec.behind r.Asked_spec.cells r.Asked_spec.days)} = Plain_rain.is_unknown_def r w
let (plain_rain_rain_in_all @ total) (r : Asked_spec.rain_asked) (w : Asked_spec.window) : {ok : unit | Plain_rain.rain_in_all r w === (Plain_rain.all_fallen w.Asked_spec.from w.Asked_spec.behind r.Asked_spec.cells r.Asked_spec.days)} = Plain_rain.rain_in_all_def r w
let (plain_rain_unknown_past @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) : {ok : unit | Plain_rain.unknown_past r l === (match l with [] -> false | w :: rest -> Plain_rain.unknown_past r rest || Plain_rain.is_unknown r w)} = Plain_rain.unknown_past_def r l
let (plain_rain_known_years @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) : {ok : unit | Plain_rain.known_years r l === (match l with [] -> 0Z | w :: rest -> Plain_rain.known_years r rest + (if Plain_rain.is_unknown r w then 0Z else 1Z))} = Plain_rain.known_years_def r l
let (plain_rain_wet_years @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) : {ok : unit | Plain_rain.wet_years r l === (match l with [] -> 0Z | w :: rest -> Plain_rain.wet_years r rest + (if not (Plain_rain.is_unknown r w) && 1Z <= Plain_rain.rain_in_all r w then 1Z else 0Z))} = Plain_rain.wet_years_def r l
let (plain_rain_year_sum @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) : {ok : unit | Plain_rain.year_sum r l === (match l with [] -> 0Z | w :: rest -> Plain_rain.year_sum r rest + Plain_rain.rain_in_all r w)} = Plain_rain.year_sum_def r l
let (plain_rain_all_have @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) (p : t) : {ok : unit | Plain_rain.all_have r l p === (match l with [] -> true | w :: rest -> Plain_rain.rain_in_all r w = p && Plain_rain.all_have r rest p)} = Plain_rain.all_have_def r l p
let (plain_rain_all_equal @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) : {ok : unit | Plain_rain.all_equal r l === (match l with [] -> true | w :: rest -> Plain_rain.all_have r rest (Plain_rain.rain_in_all r w))} = Plain_rain.all_equal_def r l
let (plain_rain_spread_sum @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) (n : t) (all : t) : {ok : unit | Plain_rain.spread_sum r l n all === (match l with [] -> 0Z | w :: rest -> Plain_rain.spread_sum r rest n all + (n * Plain_rain.rain_in_all r w - all) * (n * Plain_rain.rain_in_all r w - all))} = Plain_rain.spread_sum_def r l n all
let (plain_rain_reaches @ total) (s : Asked_spec.scale) (v : t) (d : t) (y : t) (k : t) : {ok : unit | Plain_rain.reaches s v d y k === (let e = (2Z * k - 1Z) * s.Asked_spec.b in if 0Z < e then 0Z <= d && e * e * y <= 4Z * (s.Asked_spec.a * s.Asked_spec.a) * (d * d) * v else 0Z <= d || 4Z * (s.Asked_spec.a * s.Asked_spec.a) * (d * d) * v <= e * e * y)} = Plain_rain.reaches_def s v d y k
let (plain_rain_is_score @ total) (s : Asked_spec.scale) (v : t) (d : t) (y : t) (k : t) : {ok : unit | Plain_rain.is_score s v d y k === (Plain_rain.reaches s v d y k && not (Plain_rain.reaches s v d y (k + 1Z)))} = Plain_rain.is_score_def s v d y k
let (plain_rain_divisor @ total) (r : Asked_spec.rain_asked) : {ok : unit | Plain_rain.divisor r === (if r.Asked_spec.one_less then Plain_range.amount_of r.Asked_spec.past - 1Z else Plain_range.amount_of r.Asked_spec.past)} = Plain_rain.divisor_def r
let (plain_rain_is_score_of @ total) (r : Asked_spec.rain_asked) (k : t) : {ok : unit | Plain_rain.is_score_of r k === (let n = Plain_range.amount_of r.Asked_spec.past in let all = Plain_rain.year_sum r r.Asked_spec.past in Plain_rain.is_score r.Asked_spec.rain_scale (Plain_rain.divisor r) (n * Plain_rain.rain_in_all r r.Asked_spec.season - all) (Plain_rain.spread_sum r r.Asked_spec.past n all) k)} = Plain_rain.is_score_of_def r k
let (plain_rain_reason_level @ total) (r : Asked_spec.rain_asked) : {ok : unit | Plain_rain.reason_level r === (if Plain_rain.is_unknown r r.Asked_spec.season then 1Z else if Plain_rain.unknown_past r r.Asked_spec.past then 2Z else if Plain_range.amount_of r.Asked_spec.past < r.Asked_spec.least_years then 3Z else if Plain_rain.all_equal r r.Asked_spec.past then 4Z else 0Z)} = Plain_rain.reason_level_def r
let (plain_rain_is_level @ total) (r : Asked_spec.rain_asked) : {ok : unit | Plain_rain.is_level r === (Plain_rain.reason_level r = 4Z)} = Plain_rain.is_level_def r
let (plain_rain_reason @ total) (r : Asked_spec.rain_asked) : {ok : unit | Plain_rain.reason r === (if Plain_rain.is_level r && r.Asked_spec.level_zero then 0Z else Plain_rain.reason_level r)} = Plain_rain.reason_def r
let (plain_rain_says_rain @ total) (r : Asked_spec.rain_asked) (a : t option list) : {ok : unit | Plain_rain.says_rain r a === (match a with | [ _; k; Some why; Some known; Some wet_ ] -> why = Plain_rain.reason r && known = Plain_rain.known_years r r.Asked_spec.past && wet_ = Plain_rain.wet_years r r.Asked_spec.past && (match k with Some k -> why = 0Z && (if Plain_rain.is_level r then k = 0Z else Plain_rain.is_score_of r k) | None -> why <> 0Z) | _ -> false)} = Plain_rain.says_rain_def r a
let (plain_cells_rain_at @ total) (i : t) (l : t option list) : {ok : unit | Plain_cells.rain_at i l === (match l with [] -> None | v :: r -> if i <= 0Z then v else Plain_cells.rain_at (i - 1Z) r)} = Plain_cells.rain_at_def i l
let (plain_cells_only_cell @ total) (i : t) (l : Asked_spec.day_rain list) : {ok : unit | Plain_cells.only_cell i l === (match l with [] -> [] | d :: r -> { Asked_spec.day = d.Asked_spec.day; Asked_spec.rain = [ Plain_cells.rain_at i d.Asked_spec.rain ] } :: Plain_cells.only_cell i r)} = Plain_cells.only_cell_def i l
let (plain_cells_cell_asked @ total) (q : Asked_spec.cells_asked) (days : Asked_spec.day_rain list) (i : t) : {ok : unit | Plain_cells.cell_asked q days i === ({ Asked_spec.least_years = q.Asked_spec.each.Asked_spec.least_years; Asked_spec.one_less = q.Asked_spec.each.Asked_spec.one_less; Asked_spec.level_zero = q.Asked_spec.each.Asked_spec.level_zero; Asked_spec.rain_scale = { Asked_spec.a = q.Asked_spec.fine; Asked_spec.b = 1Z }; Asked_spec.season = q.Asked_spec.each.Asked_spec.season; Asked_spec.past = q.Asked_spec.each.Asked_spec.past; Asked_spec.cells = [ 1Z ]; Asked_spec.days = Plain_cells.only_cell i days })} = Plain_cells.cell_asked_def q days i
let (plain_cells_highest @ total) (s : Asked_spec.scale) (v : t) (d : t) (y : t) (low : t) (n : t) : {ok : unit | Plain_cells.highest s v d y low n === (if n <= 0Z then low else if Plain_rain.reaches s v d y (low + n) then low + n else Plain_cells.highest s v d y low (n - 1Z))} = Plain_cells.highest_def s v d y low n
let (plain_cells_furthest @ total) (s : Asked_spec.scale) (v : t) (d : t) : {ok : unit | Plain_cells.furthest s v d === (s.Asked_spec.a * (d * d) * v + 1Z)} = Plain_cells.furthest_def s v d
let (plain_cells_mark_in @ total) (r : Asked_spec.rain_asked) : {ok : unit | Plain_cells.mark_in r === (if Plain_rain.reason r <> 0Z then None else if Plain_rain.is_level r then Some 0Z else let n = Plain_range.amount_of r.Asked_spec.past in let all = Plain_rain.year_sum r r.Asked_spec.past in let v = Plain_rain.divisor r in let d = n * Plain_rain.rain_in_all r r.Asked_spec.season - all in let m = Plain_cells.furthest r.Asked_spec.rain_scale v d in Some (Plain_cells.highest r.Asked_spec.rain_scale v d (Plain_rain.spread_sum r r.Asked_spec.past n all) (0Z - m) (2Z * m)))} = Plain_cells.mark_in_def r
let (plain_cells_marks_from @ total) (q : Asked_spec.cells_asked) (days : Asked_spec.day_rain list) (cells : t list) (i : t) : {ok : unit | Plain_cells.marks_from q days cells i === (match cells with [] -> 0Z | w :: c -> Plain_cells.marks_from q days c (i + 1Z) + (match Plain_cells.mark_in (Plain_cells.cell_asked q days i) with Some v -> v * w | None -> 0Z))} = Plain_cells.marks_from_def q days cells i
let (plain_cells_marked_from @ total) (q : Asked_spec.cells_asked) (days : Asked_spec.day_rain list) (cells : t list) (i : t) : {ok : unit | Plain_cells.marked_from q days cells i === (match cells with [] -> 0Z | w :: c -> Plain_cells.marked_from q days c (i + 1Z) + (match Plain_cells.mark_in (Plain_cells.cell_asked q days i) with Some _ -> w | None -> 0Z))} = Plain_cells.marked_from_def q days cells i
let (plain_cells_levels_from @ total) (q : Asked_spec.cells_asked) (days : Asked_spec.day_rain list) (cells : t list) (i : t) : {ok : unit | Plain_cells.levels_from q days cells i === (match cells with [] -> 0Z | w :: c -> Plain_cells.levels_from q days c (i + 1Z) + (if Plain_rain.is_level (Plain_cells.cell_asked q days i) then w else 0Z))} = Plain_cells.levels_from_def q days cells i
let (plain_cells_lacks_from @ total) (q : Asked_spec.cells_asked) (days : Asked_spec.day_rain list) (cells : t list) (i : t) : {ok : unit | Plain_cells.lacks_from q days cells i === (match cells with [] -> false | _ :: c -> Plain_cells.lacks_from q days c (i + 1Z) || (match Plain_cells.mark_in (Plain_cells.cell_asked q days i) with Some _ -> false | None -> true))} = Plain_cells.lacks_from_def q days cells i
let (plain_cells_says_cells @ total) (q : Asked_spec.cells_asked) (a : t option list) : {ok : unit | Plain_cells.says_cells q a === (let days = q.Asked_spec.each.Asked_spec.days in let cells = q.Asked_spec.each.Asked_spec.cells in let known = Plain_cells.marked_from q days cells 0Z in let s = q.Asked_spec.each.Asked_spec.rain_scale in match a with | [ _; m; Some why; Some k; Some l ] -> k = known && l = Plain_cells.levels_from q days cells 0Z && (if known = 0Z then why = 1Z && (match m with Some _ -> false | None -> true) else if q.Asked_spec.all_needed && Plain_cells.lacks_from q days cells 0Z then why = 2Z && (match m with Some _ -> false | None -> true) else why = 0Z && (match m with Some m -> Plain.is_nearest (Plain_cells.marks_from q days cells 0Z * s.Asked_spec.a) (known * q.Asked_spec.fine * s.Asked_spec.b) m | None -> false)) | _ -> false)} = Plain_cells.says_cells_def q a
let (asked_spec_many_from @ total) (k : t) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.many_from k l === (match l with [] -> k | _ :: r -> Asked_spec.many_from (k + 1Z) r)} = Asked_spec.many_from_def k l
let (asked_spec_many @ total) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.many l === (Asked_spec.many_from 0Z l)} = Asked_spec.many_def l
let (asked_spec_onto @ total) (front : ('a : immutable_data) list) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.onto front l === (match front with [] -> l | v :: r -> Asked_spec.onto r (v :: l))} = Asked_spec.onto_def front l
let (asked_spec_flag_word @ total) (b : bool) : {ok : unit | Asked_spec.flag_word b === (Word_spec.Word (Some (if b then 1Z else 0Z)))} = Asked_spec.flag_word_def b
let (asked_spec_clouds_word @ total) (c : Asked_spec.clouds) : {ok : unit | Asked_spec.clouds_word c === (Word_spec.Word (Some (match c with Asked_spec.Last -> 0Z | Asked_spec.Never -> 1Z | Asked_spec.All -> 2Z)))} = Asked_spec.clouds_word_def c
let (asked_spec_gone_word @ total) (c : Asked_spec.gone) : {ok : unit | Asked_spec.gone_word c === (Word_spec.Word (Some (match c with Asked_spec.Leave -> 0Z | Asked_spec.Zero -> 1Z | Asked_spec.Always -> 2Z)))} = Asked_spec.gone_word_def c
let (asked_spec_put_inside @ total) (i : Asked_spec.inside) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_inside i l === (match i with Asked_spec.Start -> Word_spec.Word (Some 0Z) :: l | Asked_spec.Days n -> Word_spec.Word (Some 1Z) :: Word_spec.Word (Some n) :: l)} = Asked_spec.put_inside_def i l
let (asked_spec_put_numbers @ total) (n : t list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_numbers n l === (match n with [] -> l | v :: r -> Word_spec.Word (Some v) :: Asked_spec.put_numbers r l)} = Asked_spec.put_numbers_def n l
let (asked_spec_put_values @ total) (n : t option list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_values n l === (match n with [] -> l | v :: r -> Word_spec.Word v :: Asked_spec.put_values r l)} = Asked_spec.put_values_def n l
let (asked_spec_put_windows @ total) (n : Asked_spec.window list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_windows n l === (match n with [] -> l | w :: r -> Word_spec.Word (Some w.Asked_spec.from) :: Word_spec.Word (Some w.Asked_spec.behind) :: Asked_spec.put_windows r l)} = Asked_spec.put_windows_def n l
let (asked_spec_put_days @ total) (n : Asked_spec.day_rain list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_days n l === (match n with [] -> l | d :: r -> Word_spec.Word (Some d.Asked_spec.day) :: Asked_spec.put_values d.Asked_spec.rain (Asked_spec.put_days r l))} = Asked_spec.put_days_def n l
let (asked_spec_put_shots @ total) (n : Asked_spec.shot list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_shots n l === (match n with [] -> l | s :: r -> Word_spec.Word s.Asked_spec.red :: Word_spec.Word s.Asked_spec.near :: Word_spec.Word s.Asked_spec.third :: Word_spec.Word s.Asked_spec.quality :: Asked_spec.put_shots r l)} = Asked_spec.put_shots_def n l
let (asked_spec_put_pixels @ total) (n : Asked_spec.pixel list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_pixels n l === (match n with [] -> l | p :: r -> Word_spec.Word (Some p.Asked_spec.weight) :: Asked_spec.put_shots p.Asked_spec.shots (Asked_spec.put_pixels r l))} = Asked_spec.put_pixels_def n l
let (asked_spec_fields_words @ total) (r : Asked_spec.rain_asked) : {ok : unit | Asked_spec.fields_words r === (Word_spec.Word (Some r.Asked_spec.season.Asked_spec.from) :: Word_spec.Word (Some r.Asked_spec.season.Asked_spec.behind) :: Word_spec.Word (Some (Asked_spec.many r.Asked_spec.past)) :: Asked_spec.put_windows r.Asked_spec.past (Word_spec.Word (Some (Asked_spec.many r.Asked_spec.cells)) :: Asked_spec.put_numbers r.Asked_spec.cells (Word_spec.Word (Some (Asked_spec.many r.Asked_spec.days)) :: Asked_spec.put_days r.Asked_spec.days [])))} = Asked_spec.fields_words_def r
let (asked_spec_rain_words @ total) (r : Asked_spec.rain_asked) : {ok : unit | Asked_spec.rain_words r === (Word_spec.Word (Some r.Asked_spec.least_years) :: Asked_spec.flag_word r.Asked_spec.one_less :: Asked_spec.flag_word r.Asked_spec.level_zero :: Word_spec.Word (Some r.Asked_spec.rain_scale.Asked_spec.a) :: Word_spec.Word (Some r.Asked_spec.rain_scale.Asked_spec.b) :: Asked_spec.fields_words r)} = Asked_spec.rain_words_def r
let (asked_spec_cells_words @ total) (q : Asked_spec.cells_asked) : {ok : unit | Asked_spec.cells_words q === (Word_spec.Word (Some q.Asked_spec.each.Asked_spec.least_years) :: Asked_spec.flag_word q.Asked_spec.each.Asked_spec.one_less :: Asked_spec.flag_word q.Asked_spec.each.Asked_spec.level_zero :: Asked_spec.flag_word q.Asked_spec.all_needed :: Word_spec.Word (Some q.Asked_spec.fine) :: Word_spec.Word (Some q.Asked_spec.each.Asked_spec.rain_scale.Asked_spec.a) :: Word_spec.Word (Some q.Asked_spec.each.Asked_spec.rain_scale.Asked_spec.b) :: Asked_spec.fields_words q.Asked_spec.each)} = Asked_spec.cells_words_def q
let (asked_spec_lists_words @ total) (g : Asked_spec.green_asked) : {ok : unit | Asked_spec.lists_words g === (Word_spec.Word (Some (Asked_spec.many g.Asked_spec.windows)) :: Asked_spec.put_windows g.Asked_spec.windows (Word_spec.Word (Some (Asked_spec.many g.Asked_spec.starts)) :: Asked_spec.put_numbers g.Asked_spec.starts (Word_spec.Word (Some (Asked_spec.many g.Asked_spec.pixels)) :: Asked_spec.put_pixels g.Asked_spec.pixels [])))} = Asked_spec.lists_words_def g
let (asked_spec_green_words @ total) (g : Asked_spec.green_asked) : {ok : unit | Asked_spec.green_words g === (Asked_spec.put_inside g.Asked_spec.inside (Asked_spec.flag_word g.Asked_spec.green :: Word_spec.Word (Some g.Asked_spec.lo) :: Word_spec.Word (Some g.Asked_spec.hi) :: Asked_spec.flag_word g.Asked_spec.zeroed :: Asked_spec.clouds_word g.Asked_spec.clouds :: Asked_spec.flag_word g.Asked_spec.mean :: Asked_spec.flag_word g.Asked_spec.leaves :: Word_spec.Word (Some g.Asked_spec.least_values) :: Asked_spec.flag_word g.Asked_spec.flat_zero :: Asked_spec.flag_word g.Asked_spec.both_needed :: Asked_spec.gone_word g.Asked_spec.gone :: Asked_spec.flag_word g.Asked_spec.half_up :: Word_spec.Word (Some g.Asked_spec.green_scale.Asked_spec.a) :: Word_spec.Word (Some g.Asked_spec.green_scale.Asked_spec.b) :: Asked_spec.lists_words g))} = Asked_spec.green_words_def g
let (asked_spec_written @ total) (n : Asked_spec.question) : {ok : unit | Asked_spec.written n === (match n with Asked_spec.Rain r -> Word_spec.Word (Some 1Z) :: Asked_spec.rain_words r | Asked_spec.Green g -> Word_spec.Word (Some 2Z) :: Asked_spec.green_words g | Asked_spec.Cells q -> Word_spec.Word (Some 3Z) :: Asked_spec.cells_words q)} = Asked_spec.written_def n
let (asked_spec_days_even @ total) (k : t) (l : Asked_spec.day_rain list) : {ok : unit | Asked_spec.days_even k l === (match l with [] -> true | d :: r -> Asked_spec.many d.Asked_spec.rain = k && Asked_spec.days_even k r)} = Asked_spec.days_even_def k l
let (asked_spec_pixels_even @ total) (k : t) (l : Asked_spec.pixel list) : {ok : unit | Asked_spec.pixels_even k l === (match l with [] -> true | p :: r -> Asked_spec.many p.Asked_spec.shots = k && Asked_spec.pixels_even k r)} = Asked_spec.pixels_even_def k l
let (asked_spec_is_even @ total) (n : Asked_spec.question) : {ok : unit | Asked_spec.is_even n === (match n with Asked_spec.Rain r -> Asked_spec.days_even (Asked_spec.many r.Asked_spec.cells) r.Asked_spec.days | Asked_spec.Green g -> Asked_spec.pixels_even (Asked_spec.many g.Asked_spec.starts) g.Asked_spec.pixels | Asked_spec.Cells q -> Asked_spec.days_even (Asked_spec.many q.Asked_spec.each.Asked_spec.cells) q.Asked_spec.each.Asked_spec.days)} = Asked_spec.is_even_def n
let (asked_spec_flag_in @ total) (w : Word_spec.word) : {ok : unit | Asked_spec.flag_in w === (match w with Word_spec.Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None)} = Asked_spec.flag_in_def w
let (asked_spec_clouds_in @ total) (w : Word_spec.word) : {ok : unit | Asked_spec.clouds_in w === (match w with Word_spec.Word (Some v) -> if v = 0Z then Some Asked_spec.Last else if v = 1Z then Some Asked_spec.Never else if v = 2Z then Some Asked_spec.All else None | _ -> None)} = Asked_spec.clouds_in_def w
let (asked_spec_gone_in @ total) (w : Word_spec.word) : {ok : unit | Asked_spec.gone_in w === (match w with Word_spec.Word (Some v) -> if v = 0Z then Some Asked_spec.Leave else if v = 1Z then Some Asked_spec.Zero else if v = 2Z then Some Asked_spec.Always else None | _ -> None)} = Asked_spec.gone_in_def w
let (asked_spec_take_inside @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_inside l === (match l with | Word_spec.Word (Some v) :: r -> if v = 0Z then Some { Asked_spec.inside_ = Asked_spec.Start; Asked_spec.behind_inside = r } else if v = 1Z then (match r with Word_spec.Word (Some n) :: r -> Some { Asked_spec.inside_ = Asked_spec.Days n; Asked_spec.behind_inside = r } | _ -> None) else None | _ -> None)} = Asked_spec.take_inside_def l
let (asked_spec_take_numbers @ total) (front : t list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_numbers front n l === (if n = 0Z then Some { Asked_spec.numbers_ = Asked_spec.onto front []; Asked_spec.behind_numbers = l } else match l with Word_spec.Word (Some v) :: r -> Asked_spec.take_numbers (v :: front) (n - 1Z) r | _ -> None)} = Asked_spec.take_numbers_def front n l
let (asked_spec_take_values @ total) (front : t option list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_values front n l === (if n = 0Z then Some { Asked_spec.values_ = Asked_spec.onto front []; Asked_spec.behind_values = l } else match l with Word_spec.Word v :: r -> Asked_spec.take_values (v :: front) (n - 1Z) r | _ -> None)} = Asked_spec.take_values_def front n l
let (asked_spec_take_windows @ total) (front : Asked_spec.window list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_windows front n l === (if n = 0Z then Some { Asked_spec.windows_ = Asked_spec.onto front []; Asked_spec.behind_windows = l } else match l with Word_spec.Word (Some from) :: Word_spec.Word (Some behind) :: r -> Asked_spec.take_windows ({ Asked_spec.from; Asked_spec.behind } :: front) (n - 1Z) r | _ -> None)} = Asked_spec.take_windows_def front n l
let (asked_spec_take_shots @ total) (front : Asked_spec.shot list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_shots front n l === (if n = 0Z then Some { Asked_spec.shots_ = Asked_spec.onto front []; Asked_spec.behind_shots = l } else match l with Word_spec.Word red :: Word_spec.Word near :: Word_spec.Word third :: Word_spec.Word quality :: r -> Asked_spec.take_shots ({ Asked_spec.red; Asked_spec.near; Asked_spec.third; Asked_spec.quality } :: front) (n - 1Z) r | _ -> None)} = Asked_spec.take_shots_def front n l
let (asked_spec_take_days @ total) (k : t) (front : Asked_spec.day_rain list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_days k front n l === (if n <= 0Z then (if n = 0Z then Some { Asked_spec.days_ = Asked_spec.onto front []; Asked_spec.behind_days = l } else None) else match l with | Word_spec.Word (Some day) :: r -> (match Asked_spec.take_values [] k r with Some g -> Asked_spec.take_days k ({ Asked_spec.day; Asked_spec.rain = g.Asked_spec.values_ } :: front) (n - 1Z) g.Asked_spec.behind_values | None -> None) | _ -> None)} = Asked_spec.take_days_def k front n l
let (asked_spec_take_pixels @ total) (k : t) (front : Asked_spec.pixel list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_pixels k front n l === (if n <= 0Z then (if n = 0Z then Some { Asked_spec.pixels_ = Asked_spec.onto front []; Asked_spec.behind_pixels = l } else None) else match l with | Word_spec.Word (Some weight) :: r -> (match Asked_spec.take_shots [] k r with Some g -> Asked_spec.take_pixels k ({ Asked_spec.weight; Asked_spec.shots = g.Asked_spec.shots_ } :: front) (n - 1Z) g.Asked_spec.behind_shots | None -> None) | _ -> None)} = Asked_spec.take_pixels_def k front n l
let (asked_spec_take_all_numbers @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_all_numbers l === (match l with Word_spec.Word (Some n) :: r -> Asked_spec.take_numbers [] n r | _ -> None)} = Asked_spec.take_all_numbers_def l
let (asked_spec_take_all_windows @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_all_windows l === (match l with Word_spec.Word (Some n) :: r -> Asked_spec.take_windows [] n r | _ -> None)} = Asked_spec.take_all_windows_def l
let (asked_spec_fields_in @ total) (r : Asked_spec.rain_asked) (l : Word_spec.word list) : {ok : unit | Asked_spec.fields_in r l === (match l with | Word_spec.Word (Some from) :: Word_spec.Word (Some behind) :: l -> (match Asked_spec.take_all_windows l with | Some p -> (match Asked_spec.take_all_numbers p.Asked_spec.behind_windows with | Some c -> (match c.Asked_spec.behind_numbers with | Word_spec.Word (Some n) :: l -> (match Asked_spec.take_days (Asked_spec.many c.Asked_spec.numbers_) [] n l with | Some d -> (match d.Asked_spec.behind_days with [] -> Some { r with Asked_spec.season = { Asked_spec.from; Asked_spec.behind }; Asked_spec.past = p.Asked_spec.windows_; Asked_spec.cells = c.Asked_spec.numbers_; Asked_spec.days = d.Asked_spec.days_ } | _ :: _ -> None) | None -> None) | _ -> None) | None -> None) | None -> None) | _ -> None)} = Asked_spec.fields_in_def r l
let (asked_spec_fieldless @ total) (least_years : t) (one_less : bool) (level_zero : bool) (a : t) (b : t) : {ok : unit | Asked_spec.fieldless least_years one_less level_zero a b === ({ Asked_spec.least_years; Asked_spec.one_less; Asked_spec.level_zero; Asked_spec.rain_scale = { Asked_spec.a; Asked_spec.b }; Asked_spec.season = { Asked_spec.from = 0Z; Asked_spec.behind = 0Z }; Asked_spec.past = []; Asked_spec.cells = []; Asked_spec.days = [] })} = Asked_spec.fieldless_def least_years one_less level_zero a b
let (asked_spec_rain_in @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.rain_in l === (match l with | Word_spec.Word (Some least_years) :: s :: f :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: r -> (match Asked_spec.flag_in s, Asked_spec.flag_in f with Some one_less, Some level_zero -> Asked_spec.fields_in (Asked_spec.fieldless least_years one_less level_zero a b) r | _ -> None) | _ -> None)} = Asked_spec.rain_in_def l
let (asked_spec_cells_in @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.cells_in l === (match l with | Word_spec.Word (Some least_years) :: s :: f :: h :: Word_spec.Word (Some fine) :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: r -> (match Asked_spec.flag_in s, Asked_spec.flag_in f, Asked_spec.flag_in h with | Some one_less, Some level_zero, Some all_needed -> (match Asked_spec.fields_in (Asked_spec.fieldless least_years one_less level_zero a b) r with Some each -> Some { Asked_spec.each; Asked_spec.all_needed; Asked_spec.fine } | None -> None) | _ -> None) | _ -> None)} = Asked_spec.cells_in_def l
let (asked_spec_lists_in @ total) (g : Asked_spec.green_asked) (l : Word_spec.word list) : {ok : unit | Asked_spec.lists_in g l === (match Asked_spec.take_all_windows l with | Some w -> (match Asked_spec.take_all_numbers w.Asked_spec.behind_windows with | Some s -> (match s.Asked_spec.behind_numbers with | Word_spec.Word (Some n) :: r -> (match Asked_spec.take_pixels (Asked_spec.many s.Asked_spec.numbers_) [] n r with | Some p -> (match p.Asked_spec.behind_pixels with [] -> Some { g with Asked_spec.windows = w.Asked_spec.windows_; Asked_spec.starts = s.Asked_spec.numbers_; Asked_spec.pixels = p.Asked_spec.pixels_ } | _ :: _ -> None) | None -> None) | _ -> None) | None -> None) | None -> None)} = Asked_spec.lists_in_def g l
let (asked_spec_green_in @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.green_in l === (match Asked_spec.take_inside l with | Some i -> (match i.Asked_spec.behind_inside with | u :: Word_spec.Word (Some lo) :: Word_spec.Word (Some hi) :: z :: c :: m :: p :: Word_spec.Word (Some least_values) :: f :: o :: x :: h :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: r -> (match Asked_spec.flag_in u, Asked_spec.flag_in z, Asked_spec.clouds_in c, Asked_spec.flag_in m, Asked_spec.flag_in p with | Some green, Some zeroed, Some clouds, Some mean, Some leaves -> (match Asked_spec.flag_in f, Asked_spec.flag_in o, Asked_spec.gone_in x, Asked_spec.flag_in h with | Some flat_zero, Some both_needed, Some gone, Some half_up -> Asked_spec.lists_in { Asked_spec.inside = i.Asked_spec.inside_; Asked_spec.green; Asked_spec.lo; Asked_spec.hi; Asked_spec.zeroed; Asked_spec.clouds; Asked_spec.mean; Asked_spec.leaves; Asked_spec.least_values; Asked_spec.flat_zero; Asked_spec.both_needed; Asked_spec.gone; Asked_spec.half_up; Asked_spec.green_scale = { Asked_spec.a; Asked_spec.b }; Asked_spec.windows = []; Asked_spec.starts = []; Asked_spec.pixels = [] } r | _ -> None) | _ -> None) | _ -> None) | None -> None)} = Asked_spec.green_in_def l
let (asked_spec_reading @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.reading l === (match l with | Word_spec.Word (Some k) :: r -> if k = 1Z then (match Asked_spec.rain_in r with Some n -> Some (Asked_spec.Rain n) | None -> None) else if k = 2Z then (match Asked_spec.green_in r with Some n -> Some (Asked_spec.Green n) | None -> None) else if k = 3Z then (match Asked_spec.cells_in r with Some n -> Some (Asked_spec.Cells n) | None -> None) else None | _ -> None)} = Asked_spec.reading_def l
let (reading_laws_with_fields @ total) (r : Asked_spec.rain_asked) (n : Asked_spec.rain_asked) : {ok : unit | Reading_laws.with_fields r n === ({ r with Asked_spec.season = n.Asked_spec.season; Asked_spec.past = n.Asked_spec.past; Asked_spec.cells = n.Asked_spec.cells; Asked_spec.days = n.Asked_spec.days })} = Reading_laws.with_fields_def r n
let (reading_laws_bare @ total) (g : Asked_spec.green_asked) : {ok : unit | Reading_laws.bare g === ({ g with Asked_spec.windows = []; Asked_spec.starts = []; Asked_spec.pixels = [] })} = Reading_laws.bare_def g
let (asking_spec_area_words @ total) (q : Asked_spec.cells_asked) : {ok : unit | Asking_spec.area_words q === (Word_spec.Word (Some q.Asked_spec.each.Asked_spec.least_years) :: Asked_spec.flag_word q.Asked_spec.all_needed :: Word_spec.Word (Some q.Asked_spec.fine) :: Word_spec.Word (Some q.Asked_spec.each.Asked_spec.rain_scale.Asked_spec.a) :: Word_spec.Word (Some q.Asked_spec.each.Asked_spec.rain_scale.Asked_spec.b) :: Asked_spec.fields_words q.Asked_spec.each)} = Asking_spec.area_words_def q
let (asking_spec_words_for @ total) (n : Asking_spec.ask) : {ok : unit | Asking_spec.words_for n === (match n with Asking_spec.Score r -> Word_spec.Word (Some 4Z) :: Asked_spec.rain_words r | Asking_spec.Area q -> Word_spec.Word (Some 5Z) :: Asking_spec.area_words q)} = Asking_spec.words_for_def n
let (asking_spec_is_fit @ total) (n : Asking_spec.ask) : {ok : unit | Asking_spec.is_fit n === (match n with Asking_spec.Score r -> Asked_spec.days_even (Asked_spec.many r.Asked_spec.cells) r.Asked_spec.days | Asking_spec.Area q -> Asked_spec.days_even (Asked_spec.many q.Asked_spec.each.Asked_spec.cells) q.Asked_spec.each.Asked_spec.days && not q.Asked_spec.each.Asked_spec.one_less && not q.Asked_spec.each.Asked_spec.level_zero)} = Asking_spec.is_fit_def n
let (asking_spec_area_in @ total) (l : Word_spec.word list) : {ok : unit | Asking_spec.area_in l === (match l with | Word_spec.Word (Some least_years) :: h :: Word_spec.Word (Some fine) :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: r -> (match Asked_spec.flag_in h with Some all_needed -> (match Asked_spec.fields_in (Asked_spec.fieldless least_years false false a b) r with Some each -> Some { Asked_spec.each; Asked_spec.all_needed; Asked_spec.fine } | None -> None) | None -> None) | _ -> None)} = Asking_spec.area_in_def l
let (asking_spec_asked_in @ total) (l : Word_spec.word list) : {ok : unit | Asking_spec.asked_in l === (match l with | Word_spec.Word (Some k) :: r -> if k = 4Z then (match Asked_spec.rain_in r with Some n -> Some (Asking_spec.Score n) | None -> None) else if k = 5Z then (match Asking_spec.area_in r with Some n -> Some (Asking_spec.Area n) | None -> None) else None | _ -> None)} = Asking_spec.asked_in_def l
let (plain_limits_checks_for @ total) (n : Asking_spec.ask) : {ok : unit | Plain_limits.checks_for n === (match n with Asking_spec.Score r -> Plain_range.rain_checks r | Asking_spec.Area q -> Plain_range.and_then (Plain_range.rain_checks q.Asked_spec.each) [ { Common_plain.code = 19Z; Common_plain.holds_ = Plain_range.off 1Z q.Asked_spec.fine 1_000Z } ])} = Plain_limits.checks_for_def n
let (plain_gamma_past_rains @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) : {ok : unit | Plain_gamma.past_rains r l === (match l with [] -> [] | w :: rest -> Plain_rain.rain_in_all r w :: Plain_gamma.past_rains r rest)} = Plain_gamma.past_rains_def r l
let (plain_gamma_dry_or_like @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) (p : t) : {ok : unit | Plain_gamma.dry_or_like r l p === (match l with [] -> true | w :: rest -> (Plain_rain.rain_in_all r w = 0Z || Plain_rain.rain_in_all r w = p) && Plain_gamma.dry_or_like r rest p)} = Plain_gamma.dry_or_like_def r l p
let (plain_gamma_wet_alike @ total) (r : Asked_spec.rain_asked) (l : Asked_spec.window list) : {ok : unit | Plain_gamma.wet_alike r l === (match l with [] -> true | w :: rest -> (Plain_rain.rain_in_all r w = 0Z || Plain_gamma.dry_or_like r rest (Plain_rain.rain_in_all r w)) && Plain_gamma.wet_alike r rest)} = Plain_gamma.wet_alike_def r l
let (plain_gamma_reason_known @ total) (r : Asked_spec.rain_asked) : {ok : unit | Plain_gamma.reason_known r === (if Plain_rain.is_unknown r r.Asked_spec.season then 1Z else if Plain_rain.unknown_past r r.Asked_spec.past then 2Z else if Plain_rain.wet_years r r.Asked_spec.past < r.Asked_spec.least_years then 3Z else if Plain_gamma.wet_alike r r.Asked_spec.past then 4Z else 0Z)} = Plain_gamma.reason_known_def r
let (plain_gamma_is_told @ total) (r : Asked_spec.rain_asked) (k : t option) (why : t) : {ok : unit | Plain_gamma.is_told r k why === (let y = Plain_gamma.reason_known r in if y <> 0Z then why = y && (match k with Some _ -> false | None -> true) else match k with | Some k -> why = 0Z && Bounds_spec.is_answer r.Asked_spec.rain_scale.Asked_spec.a r.Asked_spec.rain_scale.Asked_spec.b (Plain_rain.rain_in_all r r.Asked_spec.season) (Plain_gamma.past_rains r r.Asked_spec.past) k 0Z | None -> why = 5Z && Bounds_spec.is_answer r.Asked_spec.rain_scale.Asked_spec.a r.Asked_spec.rain_scale.Asked_spec.b (Plain_rain.rain_in_all r r.Asked_spec.season) (Plain_gamma.past_rains r r.Asked_spec.past) 0Z 5Z)} = Plain_gamma.is_told_def r k why
let (plain_gamma_says_score @ total) (r : Asked_spec.rain_asked) (a : t option list) : {ok : unit | Plain_gamma.says_score r a === (match a with [ _; k; Some why; Some known; Some wet_ ] -> Plain_gamma.is_told r k why && known = Plain_rain.known_years r r.Asked_spec.past && wet_ = Plain_rain.wet_years r r.Asked_spec.past | _ -> false)} = Plain_gamma.says_score_def r a
let (plain_area_cells_told @ total) (q : Asked_spec.cells_asked) (days : Asked_spec.day_rain list) (cells : t list) (i : t) (l : t option list) : {ok : unit | Plain_area.cells_told q days cells i l === (match cells, l with | [], [] -> true | _ :: c, k :: Some why :: r -> Plain_gamma.is_told (Plain_cells.cell_asked q days i) k why && Plain_area.cells_told q days c (i + 1Z) r | _ -> false)} = Plain_area.cells_told_def q days cells i l
let (plain_area_weighed_scores @ total) (cells : t list) (l : t option list) : {ok : unit | Plain_area.weighed_scores cells l === (match cells, l with w :: c, k :: _ :: r -> Plain_area.weighed_scores c r + (match k with Some k -> k * w | None -> 0Z) | _ -> 0Z)} = Plain_area.weighed_scores_def cells l
let (plain_area_weight_told @ total) (cells : t list) (l : t option list) : {ok : unit | Plain_area.weight_told cells l === (match cells, l with w :: c, k :: _ :: r -> Plain_area.weight_told c r + (match k with Some _ -> w | None -> 0Z) | _ -> 0Z)} = Plain_area.weight_told_def cells l
let (plain_area_undecided_in @ total) (l : t option list) : {ok : unit | Plain_area.undecided_in l === (match l with _ :: Some why :: r -> Plain_area.undecided_in r || why = 5Z | _ -> false)} = Plain_area.undecided_in_def l
let (plain_area_lacking_in @ total) (l : t option list) : {ok : unit | Plain_area.lacking_in l === (match l with k :: _ :: r -> Plain_area.lacking_in r || (match k with Some _ -> false | None -> true) | _ -> false)} = Plain_area.lacking_in_def l
let (plain_area_says_area @ total) (q : Asked_spec.cells_asked) (a : t option list) : {ok : unit | Plain_area.says_area q a === (match a with | _ :: m :: Some why :: Some k :: l -> let cells = q.Asked_spec.each.Asked_spec.cells in let s = q.Asked_spec.each.Asked_spec.rain_scale in Plain_area.cells_told q q.Asked_spec.each.Asked_spec.days cells 0Z l && k = Plain_area.weight_told cells l && (match m with | Some m -> why = 0Z && not (Plain_area.undecided_in l) && 1Z <= k && not (q.Asked_spec.all_needed && Plain_area.lacking_in l) && Plain.is_nearest (Plain_area.weighed_scores cells l * s.Asked_spec.a) (k * q.Asked_spec.fine * s.Asked_spec.b) m | None -> if Plain_area.undecided_in l then why = 3Z else if k = 0Z then why = 1Z else q.Asked_spec.all_needed && Plain_area.lacking_in l && why = 2Z) | _ -> false)} = Plain_area.says_area_def q a
let (rule_plain_says @ total) (n : Asking_spec.ask) (a : t option list) : {ok : unit | Rule_plain.says n a === (match n with Asking_spec.Score r -> Plain_gamma.says_score r a | Asking_spec.Area q -> Plain_area.says_area q a)} = Rule_plain.says_def n a
let (rule_plain_right_for @ total) (n : Asking_spec.ask) (a : t option list) : {ok : unit | Rule_plain.right_for n a === (Common_plain.ends_right true (Plain_limits.checks_for n) (Rule_plain.says n a) a)} = Rule_plain.right_for_def n a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Asking_spec.asked_in l with None -> Plain.alone a 2Z | Some n -> Rule_plain.right_for n a)} = Rule_plain.right_def l a
let (proved_spec_is_one @ total) (a : t) (b : t) (x : t) (l : t list) (k : t) (why : t) (m : t) (how : t) : {ok : unit | Proved_spec.is_one a b x l k why m how === (not (Bounds_spec.is_question a b x l && a <= 1_000Z * b && Bounds_spec.is_answer a b x l k why && Bounds_spec.is_answer a b x l m how) || (why = how && (why <> 0Z || k = m)))} = Proved_spec.is_one_def a b x l k why m how
let (proved_spec_both_scored @ total) (a : t) (b : t) (x : t) (l : t list) (k : t) (y : t) (r : t list) (m : t) : {ok : unit | Proved_spec.both_scored a b x l k y r m === (Bounds_spec.is_question a b x l && Bounds_spec.is_question a b y r && Bounds_spec.is_answer a b x l k 0Z && Bounds_spec.is_answer a b y r m 0Z)} = Proved_spec.both_scored_def a b x l k y r m
let (proved_spec_is_more @ total) (a : t) (b : t) (x : t) (y : t) (l : t list) (k : t) (m : t) : {ok : unit | Proved_spec.is_more a b x y l k m === (not (Proved_spec.both_scored a b x l k y l m) || y < x || k <= m)} = Proved_spec.is_more_def a b x y l k m
let (proved_spec_is_dry @ total) (a : t) (b : t) (x : t) (l : t list) (k : t) (m : t) : {ok : unit | Proved_spec.is_dry a b x l k m === (not (Proved_spec.both_scored a b x l k x (0Z :: l) m) || k <= m)} = Proved_spec.is_dry_def a b x l k m
let (proved_spec_all_times @ total) (c : t) (l : t list) : {ok : unit | Proved_spec.all_times c l === (match l with [] -> [] | p :: r -> (c * p) :: Proved_spec.all_times c r)} = Proved_spec.all_times_def c l
let (proved_spec_is_times @ total) (a : t) (b : t) (x : t) (c : t) (l : t list) (k : t) (m : t) : {ok : unit | Proved_spec.is_times a b x c l k m === (not (Proved_spec.both_scored a b x l k (c * x) (Proved_spec.all_times c l) m) || c <= 0Z || k = m)} = Proved_spec.is_times_def a b x c l k m
let (turned_laws_put_at @ total) (i : t) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : {ok : unit | Turned_laws.put_at i v l === (if i <= 0Z then v :: l else match l with [] -> [ v ] | u :: r -> u :: Turned_laws.put_at (i - 1Z) v r)} = Turned_laws.put_at_def i v l
let (turned_laws_arranged @ total) (places : t list) (l : ('a : immutable_data) list) : {ok : unit | Turned_laws.arranged places l === (match l with [] -> [] | v :: r -> (match places with [] -> l | p :: later_ -> Turned_laws.put_at p v (Turned_laws.arranged later_ r)))} = Turned_laws.arranged_def places l
let (turned_laws_alike @ total) (total : t) (count : t) (l : t list) (m : t list) : {ok : unit | Turned_laws.alike total count l m === (Bounds_spec.past_count l = Bounds_spec.past_count m && Bounds_spec.wet_count l = Bounds_spec.wet_count m && Bounds_spec.wet_total l = Bounds_spec.wet_total m && Bounds_spec.most l = Bounds_spec.most m && Bounds_spec.wet_least l = Bounds_spec.wet_least m && Bounds_spec.wet_gap total count l = Bounds_spec.wet_gap total count m)} = Turned_laws.alike_def total count l m
let (turned_laws_in_order @ total) (places : t list) (r : Asked_spec.rain_asked) : {ok : unit | Turned_laws.in_order places r === ({ r with past = Turned_laws.arranged places r.Asked_spec.past })} = Turned_laws.in_order_def places r
let (turned_laws_years_in_order @ total) (places : t list) (n : Asking_spec.ask) : {ok : unit | Turned_laws.years_in_order places n === (match n with Asking_spec.Score r -> Asking_spec.Score (Turned_laws.in_order places r) | Asking_spec.Area q -> Asking_spec.Area { q with each = Turned_laws.in_order places q.Asked_spec.each })} = Turned_laws.years_in_order_def places n
let (reader_laws_value_in @ total) (a : t option list) : {ok : unit | Reader_laws.value_in a === (match a with _ :: v :: _ -> v | _ -> None)} = Reader_laws.value_in_def a
let (reader_laws_reason_in @ total) (a : t option list) : {ok : unit | Reader_laws.reason_in a === (match a with _ :: _ :: Some why :: _ -> why | _ -> -1Z)} = Reader_laws.reason_in_def a
let (reader_laws_weight_in @ total) (a : t option list) : {ok : unit | Reader_laws.weight_in a === (match a with _ :: _ :: _ :: Some k :: _ -> k | _ -> -1Z)} = Reader_laws.weight_in_def a
let (reader_laws_marks_in @ total) (a : t option list) : {ok : unit | Reader_laws.marks_in a === (match a with _ :: _ :: _ :: _ :: l -> l | _ -> [])} = Reader_laws.marks_in_def a
let (reader_laws_is_asked @ total) (n : Asking_spec.ask) : {ok : unit | Reader_laws.is_asked n === (Common_plain.first_reason (Plain_limits.checks_for n) = 0Z)} = Reader_laws.is_asked_def n
let (reader_laws_has_score @ total) (r : Asked_spec.rain_asked) : {ok : unit | Reader_laws.has_score r === (Reader_laws.is_asked (Asking_spec.Score r) && Reader_laws.reason_in (Question_spec.answer (Asking_spec.Score r)) = 0Z)} = Reader_laws.has_score_def r
let (reader_laws_each_dry_or @ total) (l : t list) (p : t) : {ok : unit | Reader_laws.each_dry_or l p === (match l with [] -> true | v :: r -> (v = 0Z || v = p) && Reader_laws.each_dry_or r p)} = Reader_laws.each_dry_or_def l p
let (reader_laws_largest @ total) (l : t list) : {ok : unit | Reader_laws.largest l === (match l with [] -> 0Z | v :: r -> let m = Reader_laws.largest r in if m < v then v else m)} = Reader_laws.largest_def l
let (reader_laws_with_year @ total) (w : Asked_spec.window) (r : Asked_spec.rain_asked) : {ok : unit | Reader_laws.with_year w r === ({ r with past = w :: r.Asked_spec.past })} = Reader_laws.with_year_def w r
let (reader_laws_all_values @ total) (c : t) (l : t option list) : {ok : unit | Reader_laws.all_values c l === (match l with [] -> [] | v :: r -> (match v with Some v -> Some (c * v) | None -> None) :: Reader_laws.all_values c r)} = Reader_laws.all_values_def c l
let (reader_laws_days_times @ total) (c : t) (l : Asked_spec.day_rain list) : {ok : unit | Reader_laws.days_times c l === (match l with [] -> [] | d :: r -> { Asked_spec.day = d.Asked_spec.day; Asked_spec.rain = Reader_laws.all_values c d.Asked_spec.rain } :: Reader_laws.days_times c r)} = Reader_laws.days_times_def c l
let (reader_laws_rain_times @ total) (c : t) (r : Asked_spec.rain_asked) : {ok : unit | Reader_laws.rain_times c r === ({ r with days = Reader_laws.days_times c r.Asked_spec.days })} = Reader_laws.rain_times_def c r
let (reader_laws_weight_sum @ total) (l : t list) : {ok : unit | Reader_laws.weight_sum l === (match l with [] -> 0Z | w :: r -> w + Reader_laws.weight_sum r)} = Reader_laws.weight_sum_def l
let (reader_laws_marks_between @ total) (l : t option list) (low : t) (high : t) : {ok : unit | Reader_laws.marks_between l low high === (match l with v :: _ :: r -> (match v with Some v -> low <= v && v <= high | None -> true) && Reader_laws.marks_between r low high | _ -> true)} = Reader_laws.marks_between_def l low high
let (reader_laws_sum_of_points @ total) (cells : t list) (l : t option list) : {ok : unit | Reader_laws.sum_of_points cells l === (match cells, l with w :: c, v :: _ :: r -> (match v with Some v -> w * v | None -> 0Z) + Reader_laws.sum_of_points c r | _ -> 0Z)} = Reader_laws.sum_of_points_def cells l
let (reader_laws_sum_with_score @ total) (cells : t list) (l : t option list) : {ok : unit | Reader_laws.sum_with_score cells l === (match cells, l with w :: c, v :: _ :: r -> (match v with Some _ -> w | None -> 0Z) + Reader_laws.sum_with_score c r | _ -> 0Z)} = Reader_laws.sum_with_score_def cells l
let (reader_laws_same_alone @ total) (q : Asked_spec.cells_asked) (i : t) (v : t option) (why : t) : {ok : unit | Reader_laws.same_alone q i v why === (let a = Question_spec.answer (Asking_spec.Score (Plain_cells.cell_asked q q.Asked_spec.each.Asked_spec.days i)) in (match v, Reader_laws.value_in a with Some v, Some k -> v = k | None, None -> true | _ -> false) && why = Reader_laws.reason_in a)} = Reader_laws.same_alone_def q i v why
let (reader_laws_each_alone @ total) (q : Asked_spec.cells_asked) (cells : t list) (i : t) (l : t option list) : {ok : unit | Reader_laws.each_alone q cells i l === (match cells, l with [], [] -> true | _ :: c, v :: Some why :: r -> Reader_laws.same_alone q i v why && Reader_laws.each_alone q c (i + 1Z) r | _ -> false)} = Reader_laws.each_alone_def q cells i l
END
# The same for the characters: how a line is cut into words, what a word means, and how a value has to be written.
cat > build/rain_scores/letters.ml <<'END'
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
cat > build/rain_scores/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }

(* A question about rain that is not refused: three days with the rains [x], 1 and 3 in one cell, two past years with the last two of them, and [x] any rain of
   the range. [day] is the day of the first of them, which is that of the season. *)
let (one_day @ total) (d : Bigint.t) : {w : Asked_spec.window | w === ({ Asked_spec.from = d; behind = Bigint.( + ) d 1Z })} = { Asked_spec.from = d; behind = Bigint.( + ) d 1Z }
let (day_with @ total) (day : Bigint.t) (v : Bigint.t) : {r : Asked_spec.day_rain | r === ({ Asked_spec.day; rain = [ Some v ] })} = { Asked_spec.day; rain = [ Some v ] }
let (rain_with @ total) (x : Bigint.t) (one_less : bool) (level_zero : bool) (rain_scale : Asked_spec.scale) :
    {r : Asked_spec.rain_asked | r === ({ Asked_spec.least_years = 2Z; one_less; level_zero; rain_scale; season = one_day 0Z; past = [ one_day 1Z; one_day 2Z ]; cells = [ 1Z ]; days = [ day_with 0Z x; day_with 1Z 1Z; day_with 2Z 3Z ] })} =
  { Asked_spec.least_years = 2Z; one_less; level_zero; rain_scale; season = one_day 0Z; past = [ one_day 1Z; one_day 2Z ]; cells = [ 1Z ]; days = [ day_with 0Z x; day_with 1Z 1Z; day_with 2Z 3Z ] }
let (met_amounts @ total) (w : Asked_spec.window) (v : Asked_spec.window) (a : Asked_spec.day_rain) (b : Asked_spec.day_rain) (c : Asked_spec.day_rain) :
    {u : unit | Plain_range.amount_of [ w; v ] === 2Z && Plain_range.amount_of [ a; b; c ] === 3Z && Plain_range.amount_of [ 1Z ] === 1Z && Asked_spec.many [ 1Z ] === 1Z && Asked_spec.many ([ Some 1Z ] : Bigint.t option list) === 1Z} =
  Plain_range.amount_of_def [ w; v ]; Plain_range.amount_of_def [ v ]; Plain_range.amount_of_def ([] : Asked_spec.window list); Plain_range.amount_of_def [ a; b; c ]; Plain_range.amount_of_def [ b; c ]; Plain_range.amount_of_def [ c ]; Plain_range.amount_of_def ([] : Asked_spec.day_rain list);
  Plain_range.amount_of_def [ 1Z ]; Plain_range.amount_of_def ([] : Bigint.t list); Asked_spec.many_def [ 1Z ]; Asked_spec.many_from_def 0Z [ 1Z ]; Asked_spec.many_from_def 1Z ([] : Bigint.t list); Asked_spec.many_def ([ Some 1Z ] : Bigint.t option list); Asked_spec.many_from_def 0Z ([ Some 1Z ] : Bigint.t option list); Asked_spec.many_from_def 1Z ([] : Bigint.t option list)
let (met_even @ total) (x : Bigint.t) : {u : unit | Asked_spec.days_even 1Z [ day_with 0Z x; day_with 1Z 1Z; day_with 2Z 3Z ]} =
  let a = day_with 0Z x in let b = day_with 1Z 1Z in let c = day_with 2Z 3Z in Asked_spec.days_even_def 1Z [ a; b; c ]; Asked_spec.days_even_def 1Z [ b; c ]; Asked_spec.days_even_def 1Z [ c ]; Asked_spec.days_even_def 1Z [];
  Asked_spec.many_def ([ Some x ] : Bigint.t option list); Asked_spec.many_from_def 0Z ([ Some x ] : Bigint.t option list); Asked_spec.many_def ([ Some 1Z ] : Bigint.t option list); Asked_spec.many_from_def 0Z ([ Some 1Z ] : Bigint.t option list); Asked_spec.many_def ([ Some 3Z ] : Bigint.t option list); Asked_spec.many_from_def 0Z ([ Some 3Z ] : Bigint.t option list); Asked_spec.many_from_def 1Z ([] : Bigint.t option list)
let (met_day @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v && Bigint.( <= ) v 10_000_000Z}) : {u : unit | not (Plain_range.bad_value [ Some v ] 0Z 10_000_000Z)} =
  Plain_range.bad_value_def [ Some v ] 0Z 10_000_000Z; Plain_range.bad_value_def [] 0Z 10_000_000Z; Plain_range.off_known_def 0Z (Some v) 10_000_000Z; Plain_range.off_def 0Z v 10_000_000Z
let (met_rains @ total) (x : {x : Bigint.t | Bigint.( <= ) 0Z x && Bigint.( <= ) x 10_000_000Z}) :
    {u : unit | let l = [ day_with 0Z x; day_with 1Z 1Z; day_with 2Z 3Z ] in not (Plain_range.bad_rain l) && not (Plain_range.bad_day (Plain_range.days_in l))} =
  let a = day_with 0Z x in let b = day_with 1Z 1Z in let c = day_with 2Z 3Z in Plain_range.bad_rain_def [ a; b; c ]; Plain_range.bad_rain_def [ b; c ]; Plain_range.bad_rain_def [ c ]; Plain_range.bad_rain_def []; met_day x; met_day 1Z; met_day 3Z;
  Plain_range.days_in_def [ a; b; c ]; Plain_range.days_in_def [ b; c ]; Plain_range.days_in_def [ c ]; Plain_range.days_in_def []; Plain_range.bad_day_def [ 0Z; 1Z; 2Z ]; Plain_range.bad_day_def [ 1Z; 2Z ]; Plain_range.bad_day_def [ 2Z ]; Plain_range.bad_day_def [];
  Plain_range.off_def 0Z 0Z 84_004Z; Plain_range.off_def 0Z 1Z 84_004Z; Plain_range.off_def 0Z 2Z 84_004Z
let (met_windows @ total) (u : unit) : {u : unit | not (Plain_range.bad_window (one_day 0Z)) && not (Plain_range.some_bad_window [ one_day 1Z; one_day 2Z ]) && not (Plain_range.bad_weight [ 1Z ])} =
  let v = one_day 1Z in let w = one_day 2Z in Plain_range.bad_window_def (one_day 0Z); Plain_range.bad_window_def v; Plain_range.bad_window_def w; Plain_range.some_bad_window_def [ v; w ]; Plain_range.some_bad_window_def [ w ]; Plain_range.some_bad_window_def [];
  Plain_range.bad_weight_def [ 1Z ]; Plain_range.bad_weight_def []; Plain_range.off_def 1Z 1Z 1_000_000_000Z
let (met_none @ total) (u : unit) : {u : unit | Common_plain.first_reason [] === 0Z} = Common_plain.first_reason_def []
let (met_rain @ total) (x : {x : Bigint.t | Bigint.( <= ) 0Z x && Bigint.( <= ) x 10_000_000Z}) (one_less : bool) (level_zero : bool) (rain_scale : {s : Asked_spec.scale | not (Plain_range.bad_scale s) && Bigint.( <= ) s.Asked_spec.a (Bigint.( * ) 1_000Z s.Asked_spec.b)}) :
    {u : unit | Reader_laws.is_asked (Asking_spec.Score (rain_with x one_less level_zero rain_scale))} =
  let r = rain_with x one_less level_zero rain_scale in let n = Asking_spec.Score r in Reader_laws.is_asked_def n; Plain_limits.checks_for_def n; Plain_range.rain_checks_def r; met_even x; met_rains x; met_windows (); met_none ();
  met_amounts (one_day 1Z) (one_day 2Z) (day_with 0Z x) (day_with 1Z 1Z) (day_with 2Z 3Z); Plain_range.off_def 1Z 1Z 1_000Z; Plain_range.off_def 1Z 2Z 200Z; Plain_range.off_def 2Z 2Z 200Z;
  match Plain_range.rain_checks r with
  | [ a; b; c; d; e; f; g ] -> Common_plain.first_reason_def [ a; b; c; d; e; f; g ]; Common_plain.first_reason_def [ b; c; d; e; f; g ]; Common_plain.first_reason_def [ c; d; e; f; g ]; Common_plain.first_reason_def [ d; e; f; g ]; Common_plain.first_reason_def [ e; f; g ]; Common_plain.first_reason_def [ f; g ]; Common_plain.first_reason_def [ g ]
  | _ -> ()
let (met_fallen @ total) (r : Asked_spec.rain_asked) (d : Bigint.t) (v : {v : Bigint.t | r.Asked_spec.cells === [ 1Z ] && Plain_rain.rain_on d r.Asked_spec.days === Some [ Some v ]}) :
    {u : unit | let w = one_day d in Plain_rain.rain_in_all r w === v && not (Plain_rain.is_unknown r w)} =
  let w = one_day d in let c = [ 1Z ] in let l = r.Asked_spec.days in let e = Bigint.( + ) d 1Z in Plain_rain.rain_in_all_def r w; Plain_rain.is_unknown_def r w; Plain_rain.all_fallen_def d e c l; Plain_rain.all_fallen_def e e c l; Plain_rain.some_lost_def d e c l; Plain_rain.some_lost_def e e c l;
  Plain_rain.fallen_def d c l; Plain_rain.is_lost_def d c l; Plain_rain.weighed_def c [ Some v ]; Plain_rain.weighed_def [] []; Plain_rain.some_unknown_def c [ Some v ]; Plain_rain.some_unknown_def [] []
(* The past totals of the question are 1 and 3, so none of the first four reasons is there, and what is given is a score or the reason 5. Which of both is known by running the program, and
   it is a score: the numbers of the height are too long to be worked out in a proof here. So that a question has a score, as the laws of the rain ask for, has a test and no law, and that some have
   the reason 5 has one, too. *)
let (met_score @ total) (x : {x : Bigint.t | Bigint.( <= ) 0Z x && Bigint.( <= ) x 10_000_000Z}) (one_less : bool) (level_zero : bool) (rain_scale : {s : Asked_spec.scale | not (Plain_range.bad_scale s) && Bigint.( <= ) s.Asked_spec.a (Bigint.( * ) 1_000Z s.Asked_spec.b)}) :
    {u : unit | let r = rain_with x one_less level_zero rain_scale in Reader_laws.is_asked (Asking_spec.Score r) && Plain_rain.rain_in_all r r.Asked_spec.season = x && Plain_gamma.past_rains r r.Asked_spec.past === [ 1Z; 3Z ] && Plain_gamma.reason_known r = 0Z
      && (let why = Reader_laws.reason_in (Question_spec.answer (Asking_spec.Score r)) in why = 0Z || why = 5Z)} =
  met_rain x one_less level_zero rain_scale; let r = rain_with x one_less level_zero rain_scale in
  let p = day_with 0Z x in let q = day_with 1Z 1Z in let s = day_with 2Z 3Z in let l = [ p; q; s ] in let v = one_day 1Z in let w = one_day 2Z in met_amounts v w p q s;
  Plain_rain.rain_on_def 0Z l; Plain_rain.rain_on_def 1Z l; Plain_rain.rain_on_def 1Z [ q; s ]; Plain_rain.rain_on_def 2Z l; Plain_rain.rain_on_def 2Z [ q; s ]; Plain_rain.rain_on_def 2Z [ s ]; met_fallen r 0Z x; met_fallen r 1Z 1Z; met_fallen r 2Z 3Z;
  Plain_rain.unknown_past_def r [ v; w ]; Plain_rain.unknown_past_def r [ w ]; Plain_rain.unknown_past_def r []; Plain_rain.wet_years_def r [ v; w ]; Plain_rain.wet_years_def r [ w ]; Plain_rain.wet_years_def r []; Plain_rain.known_years_def r [ v; w ]; Plain_rain.known_years_def r [ w ]; Plain_rain.known_years_def r [];
  Plain_gamma.past_rains_def r [ v; w ]; Plain_gamma.past_rains_def r [ w ]; Plain_gamma.past_rains_def r []; Plain_gamma.wet_alike_def r [ v; w ]; Plain_gamma.dry_or_like_def r [ w ] 1Z; Plain_gamma.reason_known_def r;
  let a = Question_spec.answer (Asking_spec.Score r) in Reader_laws.score_is r; Plain_gamma.is_told_def r (Reader_laws.value_in a) (Reader_laws.reason_in a)
(* The same with one dry year more, the day of the season with the rain 0. *)
let (met_dry_year @ total) (one_less : bool) (level_zero : bool) (rain_scale : {s : Asked_spec.scale | not (Plain_range.bad_scale s) && Bigint.( <= ) s.Asked_spec.a (Bigint.( * ) 1_000Z s.Asked_spec.b)}) :
    {u : unit | let r = rain_with 0Z one_less level_zero rain_scale in let w = one_day 0Z in Reader_laws.is_asked (Asking_spec.Score r) && Plain_rain.rain_in_all r w = 0Z && Reader_laws.is_asked (Asking_spec.Score (Reader_laws.with_year w r))} =
  met_score 0Z one_less level_zero rain_scale; let r = rain_with 0Z one_less level_zero rain_scale in let w = one_day 0Z in let q = Reader_laws.with_year w r in Reader_laws.with_year_def w r; let n = Asking_spec.Score q in Reader_laws.is_asked_def n; Plain_limits.checks_for_def n; Plain_range.rain_checks_def q;
  met_even 0Z; met_rains 0Z; met_windows (); met_none (); met_amounts (one_day 1Z) (one_day 2Z) (day_with 0Z 0Z) (day_with 1Z 1Z) (day_with 2Z 3Z); Plain_range.off_def 1Z 1Z 1_000Z; Plain_range.off_def 1Z 3Z 200Z; Plain_range.off_def 2Z 2Z 200Z;
  let l = w :: r.Asked_spec.past in Plain_range.amount_of_def l; Plain_range.some_bad_window_def l;
  match Plain_range.rain_checks q with
  | [ a; b; c; d; e; f; g ] -> Common_plain.first_reason_def [ a; b; c; d; e; f; g ]; Common_plain.first_reason_def [ b; c; d; e; f; g ]; Common_plain.first_reason_def [ c; d; e; f; g ]; Common_plain.first_reason_def [ d; e; f; g ]; Common_plain.first_reason_def [ e; f; g ]; Common_plain.first_reason_def [ f; g ]; Common_plain.first_reason_def [ g ]
  | _ -> ()
(* The law of the factor with the factor 2. *)
let (met_factor @ total) (one_less : bool) (level_zero : bool) : {u : unit | let s = { Asked_spec.a = 100Z; b = 1Z } in let r = rain_with 2Z one_less level_zero s in Reader_laws.is_asked (Asking_spec.Score r) && Reader_laws.is_asked (Asking_spec.Score (Reader_laws.rain_times 2Z r))} =
  let s = { Asked_spec.a = 100Z; b = 1Z } in let r = rain_with 2Z one_less level_zero s in Plain_range.bad_scale_def s; Plain_range.off_def 1Z 100Z 1_000_000_000Z; Plain_range.off_def 1Z 1Z 1_000_000_000Z; met_rain 2Z one_less level_zero s;
  let q = Reader_laws.rain_times 2Z r in let n = Asking_spec.Score r in let m = Asking_spec.Score q in Reader_laws.rain_times_def 2Z r; let a = day_with 0Z 2Z in let b = day_with 1Z 1Z in let c = day_with 2Z 3Z in
  let d = day_with 0Z 4Z in let e = day_with 1Z 2Z in let f = day_with 2Z 6Z in
  Reader_laws.days_times_def 2Z [ a; b; c ]; Reader_laws.days_times_def 2Z [ b; c ]; Reader_laws.days_times_def 2Z [ c ]; Reader_laws.days_times_def 2Z []; Reader_laws.all_values_def 2Z [ Some 2Z ]; Reader_laws.all_values_def 2Z [ Some 1Z ]; Reader_laws.all_values_def 2Z [ Some 3Z ]; Reader_laws.all_values_def 2Z [];
  let l = [ d; e; f ] in Asked_spec.days_even_def 1Z l; Asked_spec.days_even_def 1Z [ e; f ]; Asked_spec.days_even_def 1Z [ f ]; Asked_spec.days_even_def 1Z [];
  Asked_spec.many_def ([ Some 4Z ] : Bigint.t option list); Asked_spec.many_from_def 0Z ([ Some 4Z ] : Bigint.t option list); Asked_spec.many_def ([ Some 2Z ] : Bigint.t option list); Asked_spec.many_from_def 0Z ([ Some 2Z ] : Bigint.t option list); Asked_spec.many_def ([ Some 6Z ] : Bigint.t option list); Asked_spec.many_from_def 0Z ([ Some 6Z ] : Bigint.t option list); Asked_spec.many_from_def 1Z ([] : Bigint.t option list);
  Plain_range.bad_rain_def l; Plain_range.bad_rain_def [ e; f ]; Plain_range.bad_rain_def [ f ]; Plain_range.bad_rain_def []; met_day 4Z; met_day 2Z; met_day 6Z; Plain_range.days_in_def l; Plain_range.days_in_def [ e; f ]; Plain_range.days_in_def [ f ]; Plain_range.days_in_def [];
  Plain_range.days_in_def [ a; b; c ]; Plain_range.days_in_def [ b; c ]; Plain_range.days_in_def [ c ]; met_rains 2Z; met_windows (); met_none (); met_amounts (one_day 1Z) (one_day 2Z) d e f; Plain_range.off_def 1Z 1Z 1_000Z; Plain_range.off_def 1Z 2Z 200Z; Plain_range.off_def 2Z 2Z 200Z;
  Reader_laws.is_asked_def n; Reader_laws.is_asked_def m; Plain_limits.checks_for_def m; Plain_range.rain_checks_def q;
  match Plain_range.rain_checks q with
  | [ a; b; c; d; e; f; g ] -> Common_plain.first_reason_def [ a; b; c; d; e; f; g ]; Common_plain.first_reason_def [ b; c; d; e; f; g ]; Common_plain.first_reason_def [ c; d; e; f; g ]; Common_plain.first_reason_def [ d; e; f; g ]; Common_plain.first_reason_def [ e; f; g ]; Common_plain.first_reason_def [ f; g ]; Common_plain.first_reason_def [ g ]
  | _ -> ()
(* The question about rain above, as one about the mean of its one cell. What is given for the cell is a score or the reason 5, and a score lies between it and itself. *)
let (cells_with @ total) (each : Asked_spec.rain_asked) (all_needed : bool) (fine : Bigint.t) : {q : Asked_spec.cells_asked | q === ({ Asked_spec.each; all_needed; fine })} = { Asked_spec.each; all_needed; fine }
let (met_cells @ total) (r : {r : Asked_spec.rain_asked | Reader_laws.is_asked (Asking_spec.Score r) && r.Asked_spec.cells === [ 1Z ]}) (all_needed : bool) (fine : {f : Bigint.t | Bigint.( <= ) 1Z f && Bigint.( <= ) f 1_000Z}) :
    {k : Bigint.t | let q = cells_with r all_needed fine in Reader_laws.is_asked (Asking_spec.Area q) && Reader_laws.marks_between (Reader_laws.marks_in (Question_spec.answer (Asking_spec.Area q))) k k} =
  let q = cells_with r all_needed fine in let n = Asking_spec.Area q in let m = Asking_spec.Score r in Reader_laws.is_asked_def n; Reader_laws.is_asked_def m; Plain_limits.checks_for_def n; Plain_limits.checks_for_def m;
  let c = { Common_plain.code = 19Z; holds_ = Plain_range.off 1Z fine 1_000Z } in Plain_range.off_def 1Z fine 1_000Z; Range_laws.rain_named r; Range_laws.reason_behind (Plain_range.rain_checks r) [ c ]; Common_plain.first_reason_def [ c ]; met_none ();
  let l = Reader_laws.marks_in (Question_spec.answer n) in let days = r.Asked_spec.days in Reader_laws.cells_have_theirs q; Plain_area.cells_told_def q days [ 1Z ] 0Z l;
  match l with
  | v :: why :: rest -> let k = (match v with Some v -> v | None -> 0Z) in Plain_area.cells_told_def q days [] 1Z rest; Reader_laws.marks_between_def l k k; Reader_laws.marks_between_def rest k k; k
  | _ -> Reader_laws.marks_between_def l 0Z 0Z; 0Z
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat rain_scores/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/*|images/*|image_scores/*|spei/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp rain_scores/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp rain_scores/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Of bounds_spec.ml only is_question, is_answer, no_shape and some_open are named: lean/Asked.lean says what they mean, and the checksums above
# hold their text. The other names of it stand in the words of turned_laws.ml that no statement uses. The laws of contract.ml hold Question_spec.reply and answer.
told="Question_spec.reply Question_spec.answer Bounds_spec.is_question Bounds_spec.is_answer Bounds_spec.no_shape Bounds_spec.some_open Bounds_spec.past_count Bounds_spec.wet_count Bounds_spec.wet_total Bounds_spec.most Bounds_spec.wet_least Bounds_spec.wet_gap"
"$python" -I -B $native/rain_scores/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml common_plain.ml plain_range.ml plain_rain.ml plain_cells.ml plain_limits.ml plain_gamma.ml plain_area.ml rule_plain.ml proved_spec.ml -- text_spec.ml text_laws.ml whole_laws.ml asked_spec.ml asking_spec.ml reading_laws.ml turned_laws.ml reader_laws.ml -- $told
# said.txt is what the compiler reads in the statements of contract.ml, with the types and words that they reach. It was read, and has to stay as it is.
# program.ml is among the files with statements, as run.ml asks `Program.next` for each line: its type says what that gives.
"$python" -I -B $native/said.py $native/rain_scores/said.txt "${own[@]}" "${shared[@]}" -- contract.ml premises.ml program.ml -- words.ml letters.ml -- $told -- Bigint Iarray Iarray.Refined Int.Refined Vox_iarray Vox_string_view -- contract.ml program.ml
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and none of the tests did run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only what stands in front of text_laws in order.txt is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o rain_scores
for t in examples effects wide real runner_test long_lines; do "$python" -I -B -X pycache_prefix=$out/none $native/rain_scores/$t.py $out/rain_scores; done
# The second program, which another author wrote, answers the same questions: SEED and COUNT. Some of these have weights of 10^7 and 10^9, so a weight that does not count in full is seen here.
"$python" -I -B -X pycache_prefix=$out/none $native/rain_scores/against_reference.py 1 400
finish
