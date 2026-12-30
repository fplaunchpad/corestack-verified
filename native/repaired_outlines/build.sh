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
  echo "That the four conditions leave one list of edges is proved in Lean. Lean did not run here: lean/ is held by the checksums for which lean/check.py passed."
  [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0
}
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec ground/ground_spec overlaps/area_spec watershed_texts/word_spec watershed_texts/cell_spec shape_chains/land_spec shape_chains/quick_area In_shapes:shapes/shape_spec In_shapes:shapes/cell_spec border_spec edge_spec asked_form reading In_shapes:shapes/point_laws In_shapes:shapes/distance_laws In_shapes:shapes/parity_laws In_shapes:shapes/sort_laws In_shapes:shapes/slab_laws In_shapes:shapes/row_laws In_shapes:shapes/cell_laws In_shapes:shapes/side_laws In_shapes:shapes/held_laws In_shapes:shapes/in_laws count_laws spot_laws meet_laws corner_laws wall_laws seen_laws turn_laws rows_laws border_laws edge_plain lowest_laws arrow_laws row_check sweep_check part_check touch_check touch_laws round_spec ring_check part_plain list_help part_walk part_spec question_spec index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/plain edge_laws written_laws part_laws once_laws given_laws sum_laws rule_plain first_laws rule_laws answer_plain answer_laws reply_laws watershed_texts/place_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws kept_laws refused_laws square_laws"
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
9486df46dd96217dd8310b34a6e8f3cbf01b579bf9c3a19f6dda394c5e32960c repaired_outlines/model.py
57141e4651fcf0e0a1b84eb938ca163ef1fc0b73f8ff3b2208aedd9aec0c73df repaired_outlines/examples.py
3a2551e4f8b2a700d4db45242586cbd95938b943b17f4136a8c2a2f040f78d83 repaired_outlines/effects.py
e82abaa2b35c058e60bbf721e90c4081e51f9aa9d26e9e2a543bd05e63d111b5 repaired_outlines/runner_test.py
4e5c5d623ab913fcf2924b3f50678f8d8de31ed7a562cf0b49339e7450a77828 repaired_outlines/long_lines.py
e8f722cc866ffba917e4a2d620fa9dab739e64e364fa8407450bf86b1a158737 repaired_outlines/breaks.py
f48eee565929c81c53fed4a6c2ce59fb3a9af47b6f10caf88a126ca11bbeadd1 repaired_outlines/everywhere.py
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/repaired_outlines/'; for m in $files; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo "^native/$m\\.ml:" ;; esac; done)
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: a file that is not in this list could stand for another one, as a compiled file does for the source of a test.
known=$(for m in $files run; do case $m in (*/*) ;; (*) echo $m.ml ;; esac; done; for m in against_reference breaks effects everywhere examples long_lines marks model runner_test; do echo $m.py; done; for m in order.txt build.sh README.md lean __pycache__; do echo $m; done)
strange=$(ls -A repaired_outlines | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
strange=$(ls -A repaired_outlines/lean | grep -v -x -E '(Asked|Plane|Level|Once|Same|Examples|Results)\.lean|(translate|check|mistakes)\.py|__pycache__' || true); [ -z "$strange" ] || { echo "a file of lean that build.sh does not know: $strange"; exit 1; }
for f in repaired_outlines areas trusted.py $(for m in $files run; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo ${m%/*} $m.ml ;; (*) echo repaired_outlines/$m.ml ;; esac; done | tr ' ' '\n' | sort -u) repaired_outlines/{marks,model,examples,effects,runner_test,long_lines,breaks,everywhere}.py repaired_outlines/order.txt repaired_outlines/lean repaired_outlines/lean/{Asked,Plane,Level,Once,Same,Examples,Results}.lean repaired_outlines/lean/{translate,check,mistakes}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In the files of the proof each name is that of one thing. No file has the name of a module of the compiler or of another file, and none of this folder has a module,
# opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
library=$("$VOX" -where)
twice=$(for m in $files $groups run contract readers whole words letters premises; do name $m; done | tr A-Z a-z | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
for m in $files $groups run contract readers whole words letters premises; do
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
reference=681fc6983bed3d2a5e2108f379089e7ebdba0b1cacd8439299be1be95b67534a
if [ -e repaired_outlines/against_reference.py ] || [ -L repaired_outlines/against_reference.py ]; then
  sum=$(shasum -a 256 repaired_outlines/against_reference.py | cut -d ' ' -f 1); [ -n "$reference" ] && [ ! -L repaired_outlines/against_reference.py ] && [ "$sum" = "$reference" ] || { echo "against_reference.py is another one: $sum"; exit 1; }; fi
# The programs of the other authors, as they were when they were read. Without the folder the comparison is left out, and the end says so.
if [ -d ../reference/repaired_outlines ]; then while read -r known file; do sum=$(shasum -a 256 "../reference/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
d03d998e81f39958e2b0593566c4bf92194228766b15a704d0d2232ffdfa2c25 repaired_outlines/check_parts.py
f72df7009a10fc3bac6e8acce7fa365ce1c5c656560bfeb4408a814f698dea84 repaired_outlines/made_up.py
ef78a9b530d7f6d6ed9aee18be95b915ba58a7d1cfe6ca4030aeba81219d0318 repaired_outlines/made_up_parts.py
b20111134f81a6b08a569fa385c0e614386de074353007714fc84bd93d44c5a7 repaired_outlines/parts.py
9afa22d27b0072213462cb6a666b3f3d002cebb651d052542ae422b3d4ffba03 repaired_outlines/repaired_outlines.py
47413580af107f9607fab8d5ee3ac9a1537bd2319682e0506d2a22777163a5fe shape_chains/shape_chains.py
END
fi
# What Lean proves is a step of its own, which needs Mathlib. Here stand the checksums of its files, for which lean/check.py passed. After a change to one of them
# lean/check.py has to pass, and then the line changes. The files of this folder that it reads are held in the same way behind their own proofs.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file that lean/check.py has passed has changed, run it again: $file $sum"; exit 1; }; done <<END
6785cc7937c328a03ab9682f6aa2be184f761cf8f2394a1ec3ba9ec5d42c47d0 repaired_outlines/lean/Asked.lean
425bd842459b05f5c7a729d86115775cc706b7f7b8009b79192b6bef74ccb87d repaired_outlines/lean/Plane.lean
ba4e1842dce5f64be623b89e16b04dcb56b2abd91debf7eb3687c75ec47402ec repaired_outlines/lean/Level.lean
e986c9ab9c3bc374b9ba627b6be1dc7d0a4c458eaa38c8d37f4058dcaefc81e3 repaired_outlines/lean/Once.lean
efb76220c47ea2475e5e245d57ba4f15a89ebdeb400099921a9db7c3cd230696 repaired_outlines/lean/Same.lean
1119ef2e7cdd0dddda4ecc6d3054c4d916d08a81a69613d8697ce86e6eba700d repaired_outlines/lean/Examples.lean
707e959e7320563476ddbbc800fb5f413094f06ae26d76411a92f3071cd9bd63 repaired_outlines/lean/Results.lean
7d748fb8af5e27c2a2cd0f5c18d9ea063c554df89aa219355fb7c0d7d771de06 repaired_outlines/lean/translate.py
d840fe249600c48b063f0b146ea01257b431417199e9f1cb465d2981e013571e repaired_outlines/lean/check.py
5244fe12ca508b895f1ee749112d4278386bf2b56c868ceccb4f868d339b1a8a repaired_outlines/lean/mistakes.py
72ebf810dbc8c2fe994087e05cfc060834824866961852294e10c869391f2f3c outline_figures/lean/Look.lean
8adbbd0bff2ac4a326018ca3ad4146a509857289f86e1fb902658040d57f2894 lean/vox2lean.py
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of ten of its files.
arrays=$(for m in $files; do case $m in (vox/*) cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml ;; esac; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program gives, one after the
# other until there is none, are those of the definition; each is right by the second statement for the line of the input in its place; no other lines are; and an input
# can be cut into lines, and a line into words, in this way only. The second statement takes the parts of an outline from the definition, and readers.ml says what they
# are: the conditions of the rule, for each outline, each fill and each point of the plane.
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
(* What the answers are, for a reader: for outlines of any length, in each of the three ways. The second statement takes the parts from the definition, by the name [Part_spec.parts_given].
   Here is what they are, and what the edges [Edge_spec.repaired] are that their rings are made of. No word of the way in which they are found is used. *)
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

(* {1 The numbers of a question and its shape} *)

(* The laws above speak of a shape. That of an outline of a question has every part, ring and corner of it, in their order: the outline can be had back from it. *)
let (nothing_is_lost @ total) (o : Land_spec.outline) : {u : unit | Kept_laws.shape_back (Question_spec.shape_of o) === o} = Kept_laws.shape_kept o
let (three_ways @ total) (u : unit) : {u : unit | Question_spec.fill_of 0Z === In_shapes__Shape_spec.Odd && Question_spec.fill_of 1Z === In_shapes__Shape_spec.Round && Question_spec.fill_of 2Z === In_shapes__Shape_spec.Side} = Kept_laws.ways_are u
(* A ring has as many edges as corners. *)
let (each_corner_begins_an_edge @ total) (r : In_shapes__Shape_spec.ring) : {u : unit | Kept_laws.edges_in (In_shapes__Shape_spec.ring_edges r) = Kept_laws.corners_in r} = Kept_laws.edges_as_corners r
(* With odd and with round a point is in the outline when it is in one of its parts alone. *)
let (parts_with_odd @ total) (p : In_shapes__Shape_spec.part) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) :
    {u : unit | let odd = In_shapes__Shape_spec.Odd in In_shapes__Shape_spec.is_filled odd (p :: o) x y === (In_shapes__Shape_spec.is_filled odd [ p ] x y || In_shapes__Shape_spec.is_filled odd o x y)} = Kept_laws.odd_part_alone p o x y
let (parts_with_round @ total) (p : In_shapes__Shape_spec.part) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) :
    {u : unit | let round = In_shapes__Shape_spec.Round in In_shapes__Shape_spec.is_filled round (p :: o) x y === (In_shapes__Shape_spec.is_filled round [ p ] x y || In_shapes__Shape_spec.is_filled round o x y)} = Kept_laws.round_part_alone p o x y
(* With side a point that the first part alone has, and that the other parts have together, is in the outline, and one that neither has is not. Where only one of the two has it, the sum of both decides. *)
let (parts_with_side @ total) (p : In_shapes__Shape_spec.part) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) :
    {u : unit | let side = In_shapes__Shape_spec.Side in let one = In_shapes__Shape_spec.is_filled side [ p ] x y in let rest = In_shapes__Shape_spec.is_filled side o x y in let all = In_shapes__Shape_spec.is_filled side (p :: o) x y in
      (not (one && rest) || all) && (one || rest || not all)} = Kept_laws.side_part_adds p o x y
(* With round a ring without holes has the points that it goes round, however often. *)
let (one_ring_with_round @ total) (r : In_shapes__Shape_spec.ring) (x : t) (y : t) :
    {u : unit | In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Round [ [ r ] ] x y === not (In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y = 0Z)} = Kept_laws.round_one_ring r x y

(* {1 When a question is refused} *)

(* The first value is 11 exactly when [fill] is none of the three. Else it is 12 exactly when there are more than 1,000,000 outlines, or more than 100,000,000 parts, rings and corners together.
   A corner out of the range, at any place, leaves no answer, and when the value is 13 there is one. So it is 13 exactly when neither of the first two holds and there is such a corner. *)
let (refused_when @ total) (q : Asked_form.question) (a : Refused_laws.at) :
    {u : unit | let v = Plain.out (Question_spec.reply (Asked_form.asked q)) 0Z in (v === Some 11Z) === Refused_laws.bad_way q && (v === Some 12Z) === (not (Refused_laws.bad_way q) && Refused_laws.too_large q)
      && (not (Refused_laws.is_off (Refused_laws.corner_at q.Asked_form.lands a)) || not (v === Some 0Z)) && (v === Some 0Z || v === Some 11Z || v === Some 12Z || v === Some 13Z)} = Refused_laws.refused_when q a
let (which_is_off @ total) (q : {q : Asked_form.question | Plain.out (Question_spec.reply (Asked_form.asked q)) 0Z === Some 13Z}) : {a : Refused_laws.at | Refused_laws.is_off (Refused_laws.corner_at q.Asked_form.lands a)} = Refused_laws.which_is_off q

(* {1 How they are written} *)

(* Each corner is two fractions in lowest terms, with a number above 0 below the line, and the edges are in the order of the rule. *)
let (in_lowest_terms_and_in_order @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) : {u : unit | let l = Edge_spec.repaired fill o in Edge_plain.all_lowest l && Edge_plain.all_in_order l} = Edge_laws.corners_lowest fill o; Edge_laws.edges_in_order fill o
(* The same by whole numbers alone. No number above 1 divides both numbers of a fraction, and the first corners of two neighbours are in order by the latitude, then by the longitude, and then the second ones. *)
let (no_number_divides_both @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (i : t) (a : {a : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) i === Some a})
    (f : {f : Area_spec.fraction | f === a.Edge_spec.from_.Edge_spec.px || f === a.Edge_spec.from_.Edge_spec.py || f === a.Edge_spec.to_.Edge_spec.px || f === a.Edge_spec.to_.Edge_spec.py}) (k : {k : t | 1Z < k}) (m : t) (n : t) :
    {u : unit | 0Z < f.Area_spec.d && not (f.Area_spec.n = k * m && f.Area_spec.d = k * n)} =
  Edge_laws.corners_lowest fill o; Written_laws.lowest_at (Edge_spec.repaired fill o) i a; Edge_plain.is_lowest_def f; Written_laws.lowest_by_factors f k m n
let (neighbours_in_order @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (i : t) (a : {a : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) i === Some a})
    (b : {b : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) (i + 1Z) === Some b}) :
    {u : unit | Written_laws.by_place a.Edge_spec.from_ b.Edge_spec.from_ && (not (Written_laws.at_one_place a.Edge_spec.from_ b.Edge_spec.from_) || Written_laws.by_place a.Edge_spec.to_ b.Edge_spec.to_)} =
  Edge_laws.edges_in_order fill o; Written_laws.neighbours_at (Edge_spec.repaired fill o) i a b; Written_laws.in_order_by_numbers a b
(* An edge ends where another one begins, so one can walk along them. *)
let (another_goes_on @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (i : t) (a : {a : Edge_spec.arrow | Edge_plain.edge_at (Edge_spec.repaired fill o) i === Some a}) :
    {j : t | j <> i && (match Edge_plain.edge_at (Edge_spec.repaired fill o) j with None -> false | Some b -> Edge_plain.begins_at b (Edge_plain.spot_of a.Edge_spec.to_))} = Answer_laws.goes_on fill o i a
(* An outline without an edge has no point inside. *)
let (without_edges_nothing_is_inside @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) (w : Edge_plain.location) : {u : unit | match Edge_spec.repaired fill o with [] -> not (Edge_plain.is_in_shape fill o w) | _ -> true} =
  if Edge_plain.is_in_shape fill o w then Answer_laws.nothing_inside fill o w else ()

(* {1 Where they stand}  The values of outline number [i] of a question, from 1 on, begin at the place [Answer_plain.place_of q i]: its reason, how many parts it has, and the parts. A part is
   the number of its rings and the rings, the outer one first, and a ring is the number of its corners and 4 values for each: the longitude and the latitude, a number above and one below the line. *)

(* The reason is 1 exactly for an outline that is not there, and only one with reason 0 has parts. It is 2 only for one without an edge, and 0 only for one with edges. *)
let (reason_of_an_outline @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline option | Answer_plain.outline_at q.Asked_form.lands i === Some o}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in let p = Answer_plain.place_of q i in
      not (Plain.out a 0Z === Some 0Z) || (match o with
        | None -> Plain.out a p === Some 1Z && Plain.out a (p + 1Z) === Some 0Z
        | Some s -> (match Edge_spec.repaired (Question_spec.fill_of q.Asked_form.fill) (Question_spec.shape_of s) with
          | [] -> (Plain.out a p === Some 2Z || Plain.out a p === Some 3Z) && Plain.out a (p + 1Z) === Some 0Z
          | _ :: _ -> Plain.out a p === Some 0Z || Plain.out a p === Some 3Z && Plain.out a (p + 1Z) === Some 0Z))} = Reply_laws.reason_told q i o
(* {2 The parts that are said}  [Reply_laws.said q i l] is: the values from the place of the outline on are the reason 0 and the lists of corners [l]. There is one [l] when the reason is 0, and no other. *)
let (parts_are_there @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)})
    (u : {u : unit | let a = Question_spec.reply (Asked_form.asked q) in Plain.out a 0Z === Some 0Z && Plain.out a (Answer_plain.place_of q i) === Some 0Z}) : {l : Part_plain.part_ list | Reply_laws.said q i l} =
  ignore (u : unit); ghost_ (let a = Question_spec.reply (Asked_form.asked q) in Plain.gives_def a 0Z 0Z; Plain.gives_def a (Answer_plain.place_of q i) 0Z); Reply_laws.parts_there q i o ()
let (no_other_parts @ total) (q : Asked_form.question) (i : t) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (m : {m : Part_plain.part_ list | Reply_laws.said q i m}) : {u : unit | l === m} = Reply_laws.one_way q i l m
(* The values of a corner: number [n] of the ring number [j] of the part number [k], all from 0 on. *)
let (values_of_a_corner @ total) (q : Asked_form.question) (i : t) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : t) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (j : t) (r : {r : Part_plain.ring_ | Part_plain.ring_in p j === Some r}) (n : t) (c : {c : Edge_spec.point | Part_plain.corner_no r n === Some c}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in let m = First_laws.part_from (Answer_plain.place_of q i + 2Z) l k in let s = First_laws.ring_from (m + 1Z) p j in let v = s + 1Z + 4Z * n in
      Plain.out a (Answer_plain.place_of q i + 1Z) === Some (Part_plain.parts_in l) && Plain.out a m === Some (Part_plain.rings_in p) && Plain.out a s === Some (Part_plain.corners_in r)
        && Plain.out a v === Some c.Edge_spec.px.Area_spec.n && Plain.out a (v + 1Z) === Some c.Edge_spec.px.Area_spec.d && Plain.out a (v + 2Z) === Some c.Edge_spec.py.Area_spec.n && Plain.out a (v + 3Z) === Some c.Edge_spec.py.Area_spec.d} =
  Reply_laws.said_at q i l k p j r n c; let a = Question_spec.reply (Asked_form.asked q) in let m = First_laws.part_from (Answer_plain.place_of q i + 2Z) l k in let s = First_laws.ring_from (m + 1Z) p j in let v = s + 1Z + 4Z * n in
  Plain.gives_def a (Answer_plain.place_of q i + 1Z) (Part_plain.parts_in l); Plain.gives_def a m (Part_plain.rings_in p); Plain.gives_def a s (Part_plain.corners_in r);
  Plain.gives_def a v c.Edge_spec.px.Area_spec.n; Plain.gives_def a (v + 1Z) c.Edge_spec.px.Area_spec.d; Plain.gives_def a (v + 2Z) c.Edge_spec.py.Area_spec.n; Plain.gives_def a (v + 3Z) c.Edge_spec.py.Area_spec.d

(* {1 The conditions of the parts}  All of them for the parts [l] that are said in the reply. *)

(* 5. The edges of the rings, from each corner to the next one and from the last to the first, are the edges of conditions 1 to 4, each once: every edge [x] stands in both equally often, and that is once or not at all. *)
let (edges_of_the_rings @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (x : Edge_spec.arrow) :
    {u : unit | let n = Part_plain.often_in_all x l in n = Part_plain.often x (Edge_spec.repaired (Question_spec.fill_of q.Asked_form.fill) (Question_spec.shape_of o)) && 0Z <= n && n <= 1Z} =
  Reply_laws.edges_of_rings q i o l x; Reply_laws.edges_behind_def q.Asked_form.fill o; Reply_laws.each_once q.Asked_form.fill o x; Sum_laws.in_all_up x l
(* There is a part, no part is without a ring, and no ring without a corner. *)
let (there_is_a_part @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) : {u : unit | match l with [] -> false | _ :: _ -> true} = ignore (Reply_laws.behind q i o l : Part_walk.answer)
let (nothing_is_empty @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) : {u : unit | match p with [] -> false | r :: _ -> (match r with [] -> false | _ :: _ -> true)} = Reply_laws.outer_there q i o l k p
let (no_ring_is_empty @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : Part_plain.ring_ | Part_plain.ring_in p j === Some r}) : {u : unit | match r with [] -> false | _ :: _ -> true} = Reply_laws.none_empty q i o l k p j r
(* 6. No ring passes a corner twice. *)
let (no_corner_twice @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : Part_plain.ring_ | Part_plain.ring_in p j === Some r}) (n : {n : t | 0Z <= n}) (c : {c : Edge_spec.point | Part_plain.corner_no r n === Some c}) (m : {m : t | n < m}) (d : {d : Edge_spec.point | Part_plain.corner_no r m === Some d}) :
    {u : unit | not (Written_laws.at_one_place c d)} = Reply_laws.no_corner_twice q i o l k p j r n c m d; Touch_check.one_spot_def c d; Written_laws.at_one_place_def c d
(* 7. The outer ring goes round each point once with the part on its left, or not at all, and a hole goes round once the other way, or not at all. What a hole goes round the outer ring goes round too. *)
let (round_once_or_not @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : Part_plain.ring_ | Part_plain.ring_in p j === Some r}) (w : Edge_plain.location) :
    {u : unit | let n = Part_plain.goes_round_it r w in if j = 0Z then n = 0Z || n = 1Z else n = 0Z || n = -1Z && (match p with [] -> false | outer :: _ -> Part_plain.goes_round_it outer w = 1Z)} = Reply_laws.once_or_not q i o l k p j r w
(* 8. No point is in two holes of a part, and none is in two parts. *)
let (in_one_hole_only @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (j : {j : t | 1Z <= j}) (r : {r : Part_plain.ring_ | Part_plain.ring_in p j === Some r}) (n : {n : t | j < n}) (v : {v : Part_plain.ring_ | Part_plain.ring_in p n === Some v}) (w : Edge_plain.location) :
    {u : unit | Part_plain.goes_round_it r w = 0Z || Part_plain.goes_round_it v w = 0Z} = Reply_laws.no_other_hole q i o l k p j r n v w
let (in_one_part_only @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (n : {n : t | k < n}) (v : {v : Part_plain.part_ | Part_plain.part_in l n === Some v}) (w : Edge_plain.location) :
    {u : unit | not (Part_plain.is_in_part p w && Part_plain.is_in_part v w)} = Reply_laws.no_other_part q i o l k p n v w
(* So a point is in the outline exactly when it is in one of the parts: when the outer ring goes round it and no hole does. *)
let (the_parts_are_the_outline @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (w : Edge_plain.location) :
    {u : unit | Edge_plain.is_in_shape (Question_spec.fill_of q.Asked_form.fill) (Question_spec.shape_of o) w === Sum_laws.in_some_part l w} = Reply_laws.shape_is_parts q i o l w
(* 9. The rings of a part stand in an order, and [Reply_laws.order_there q i o l k j] is the place of the ring number [j] in it. No two have one place, and of two corners of a ring one is in no ring before it. *)
let (one_place_each @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : Part_plain.ring_ | Part_plain.ring_in p j === Some r}) (n : {n : t | j < n}) (s : {s : Part_plain.ring_ | Part_plain.ring_in p n === Some s}) :
    {u : unit | Reply_laws.order_there q i o l k j <> Reply_laws.order_there q i o l k n} = Reply_laws.one_place_each q i o l k p j r n s
let (one_corner_in_common @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : Part_plain.ring_ | Part_plain.ring_in p j === Some r}) (n : {n : t | 0Z <= n}) (c : {c : Edge_spec.point | Part_plain.corner_no r n === Some c}) (m : {m : t | n < m}) (d : {d : Edge_spec.point | Part_plain.corner_no r m === Some d})
    (j1 : {j1 : t | 0Z <= j1}) (r1 : {r1 : Part_plain.ring_ | Part_plain.ring_in p j1 === Some r1}) (n1 : t) (c1 : {c1 : Edge_spec.point | Part_plain.corner_no r1 n1 === Some c1})
    (j2 : {j2 : t | 0Z <= j2}) (r2 : {r2 : Part_plain.ring_ | Part_plain.ring_in p j2 === Some r2}) (n2 : t) (d2 : {d2 : Edge_spec.point | Part_plain.corner_no r2 n2 === Some d2})
    (u : {u : unit | let at = Reply_laws.order_there q i o l k in at j1 < at j && at j2 < at j}) : {u : unit | not (Written_laws.at_one_place c1 c && Written_laws.at_one_place d2 d)} =
  Reply_laws.one_in_common q i o l k p j r n c m d j1 r1 n1 c1 j2 r2 n2 d2 u; Touch_check.one_spot_def c1 c; Touch_check.one_spot_def d2 d; Written_laws.at_one_place_def c1 c; Written_laws.at_one_place_def d2 d
(* The order of the reply. A ring begins with its lowest corner, and with the western one of those. The holes of a part, and the parts by their outer rings, are in the order of the first corner, and then of the second. *)
let (lowest_corner_first @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (j : t) (r : {r : Part_plain.ring_ | Part_plain.ring_in p j === Some r}) (n : {n : t | 1Z <= n}) (c : {c : Edge_spec.point | Part_plain.corner_no r 0Z === Some c}) (d : {d : Edge_spec.point | Part_plain.corner_no r n === Some d}) :
    {u : unit | Written_laws.by_place c d && not (Written_laws.at_one_place c d)} = Reply_laws.order_is_right q i o l; First_laws.corner_first l k p j r n c d
let (holes_in_order @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (j : {j : t | 1Z <= j}) (r : {r : Part_plain.ring_ | Part_plain.ring_in p j === Some r}) (s : {s : Part_plain.ring_ | Part_plain.ring_in p (j + 1Z) === Some s})
    (c : {c : Edge_spec.point | Part_plain.corner_no r 0Z === Some c}) (d : {d : Edge_spec.point | Part_plain.corner_no r 1Z === Some d}) (e : {e : Edge_spec.point | Part_plain.corner_no s 0Z === Some e}) (f : {f : Edge_spec.point | Part_plain.corner_no s 1Z === Some f}) :
    {u : unit | Written_laws.by_place c e && (not (Written_laws.at_one_place c e) || Written_laws.by_place d f)} = Reply_laws.order_is_right q i o l; First_laws.holes_ordered l k p j r s c d e f
let (parts_in_order @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) (l : {l : Part_plain.part_ list | Reply_laws.said q i l}) (k : {k : t | 0Z <= k}) (p : {p : Part_plain.part_ | Part_plain.part_in l k === Some p}) (v : {v : Part_plain.part_ | Part_plain.part_in l (k + 1Z) === Some v}) (r : {r : Part_plain.ring_ | Part_plain.ring_in p 0Z === Some r}) (s : {s : Part_plain.ring_ | Part_plain.ring_in v 0Z === Some s})
    (c : {c : Edge_spec.point | Part_plain.corner_no r 0Z === Some c}) (d : {d : Edge_spec.point | Part_plain.corner_no r 1Z === Some d}) (e : {e : Edge_spec.point | Part_plain.corner_no s 0Z === Some e}) (f : {f : Edge_spec.point | Part_plain.corner_no s 1Z === Some f}) :
    {u : unit | Written_laws.by_place c e && (not (Written_laws.at_one_place c e) || Written_laws.by_place d f)} = Reply_laws.order_is_right q i o l; First_laws.parts_ordered l k p v r s c d e f
(* One outline is in two questions with one [fill]. It has the same values, wherever it stands and whatever the others are. *)
let (each_outline_alone @ total) (q : Asked_form.question) (r : {r : Asked_form.question | r.Asked_form.fill = q.Asked_form.fill}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j})
    (o : {o : Land_spec.outline option | Answer_plain.outline_at q.Asked_form.lands i === Some o && Answer_plain.outline_at r.Asked_form.lands j === Some o}) (k : {k : t | 0Z <= k && k < Rule_plain.how_wide q.Asked_form.fill o}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in let b = Question_spec.reply (Asked_form.asked r) in
      not (Plain.out a 0Z === Some 0Z) || not (Plain.out b 0Z === Some 0Z) || Plain.out a (Answer_plain.place_of q i + k) === Plain.out b (Answer_plain.place_of r j + k)} = Answer_laws.alone_told q r i j o k
END
cat > $out/whole.ml <<'END'
(* What an answer is as a whole, and what some words of the laws of readers.ml stand for, with the numbers written out. *)
open Bigint

(* {1 The answer as a whole} *)

(* A line that is no question gets the number 2 and nothing else. *)
let (no_question_gets_2 @ total) (l : Word_spec.word list) : {u : unit | match Reading.question_in l with Asked_form.Nothing -> Question_spec.reply l === [ Some 2Z ] | Asked_form.Question _ -> true} =
  Question_spec.reply_def l; Cell_spec.refuse_def 2Z
(* A question that is refused gets its number and nothing else: an answer begins with 0, or it is one number. *)
let (refused_by_its_number_alone @ total) (q : Asked_form.question) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in Plain.out a 0Z === Some 0Z || a === [ Some 11Z ] || a === [ Some 12Z ] || a === [ Some 13Z ]} =
  Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Question_spec.answered_def q; let why = Question_spec.refusal q in Question_spec.refusal_def q; Cell_spec.refuse_def why;
  let a = Question_spec.reply (Asked_form.asked q) in Plain.out_def a 0Z
(* The outlines of the question are numbered in their order from 1 on. *)
let (numbered_from_1 @ total) (o : Land_spec.outline option) (l : Land_spec.outline option list) (i : {i : t | 1Z <= i}) :
    {u : unit | Answer_plain.outline_at (o :: l) 1Z === Some o && Answer_plain.outline_at (o :: l) (i + 1Z) === Answer_plain.outline_at l i} =
  Answer_plain.outline_at_def (o :: l) 1Z; Answer_plain.outline_at_def (o :: l) (i + 1Z)
let rec (next_place @ total) (fill : t) (p : t) (l : Land_spec.outline option list) (i : {i : t | 1Z <= i}) :
    {u : unit | match Answer_plain.outline_at l i with None -> true | Some o -> Answer_plain.place_from fill p l (i + 1Z) = Answer_plain.place_from fill p l i + 2Z + Rule_plain.parts_wide (Rule_plain.given_of fill o)} =
  Answer_plain.outline_at_def l i; Answer_plain.place_from_def fill p l i; Answer_plain.place_from_def fill p l (i + 1Z);
  match l with [] -> () | o :: r -> Rule_plain.how_wide_def fill o; if i = 1Z then Answer_plain.place_from_def fill (p + Rule_plain.how_wide fill o) r 1Z else next_place fill (p + Rule_plain.how_wide fill o) r (i - 1Z)
(* The first one stands behind the 0, and each other one behind the one before it, which has 2 values and those of its parts, which [widths] counts. *)
let (one_behind_the_other @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) :
    {u : unit | Answer_plain.place_of q 1Z = 1Z && (match Answer_plain.outline_at q.Asked_form.lands i with None -> true | Some o -> Answer_plain.place_of q (i + 1Z) = Answer_plain.place_of q i + 2Z + Rule_plain.parts_wide (Rule_plain.given_of q.Asked_form.fill o))} =
  Answer_plain.place_of_def q 1Z; Answer_plain.place_of_def q i; Answer_plain.place_of_def q (i + 1Z); Answer_plain.place_from_def q.Asked_form.fill 1Z q.Asked_form.lands 1Z; next_place q.Asked_form.fill 1Z q.Asked_form.lands i
let rec (many_up @ total) (l : Land_spec.outline option list) : {u : unit | 0Z <= Land_spec.many l} = Land_spec.many_def l; match l with [] -> () | _ :: r -> many_up r
let rec (end_of @ total) (fill : t) (a : t option list) (p : t) (l : {l : Land_spec.outline option list | Rule_plain.outlines_told fill a p l}) : {u : unit | Plain.size a = Answer_plain.place_from fill p l (Land_spec.many l + 1Z)} =
  Rule_plain.outlines_told_def fill a p l; Land_spec.many_def l; Answer_plain.place_from_def fill p l (Land_spec.many l + 1Z); match l with [] -> () | o :: r -> many_up r; end_of fill a (p + Rule_plain.how_wide fill o) r
(* Nothing stands behind the last outline. *)
let (nothing_behind_the_last @ total) (q : Asked_form.question) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in not (Plain.out a 0Z === Some 0Z) || Plain.size a = Answer_plain.place_of q (Land_spec.many q.Asked_form.lands + 1Z)} =
  Answer_laws.reply_is q; let a = Question_spec.reply (Asked_form.asked q) in Rule_plain.right_for_def q a; Answer_plain.place_of_def q (Land_spec.many q.Asked_form.lands + 1Z);
  if Rule_plain.why_refused q = 0Z then end_of q.Asked_form.fill a 1Z q.Asked_form.lands else ()
(* The number of values counts each once. *)
let (size_counts @ total) (v : t option) (a : t option list) : {u : unit | Plain.size (v :: a) = Plain.size a + 1Z && Plain.size [] = 0Z} = Plain.size_def (v :: a); Plain.size_def []

(* {1 How wide an outline is, and what stands where in it} *)

(* The numbers of parts, rings and corners count each once. *)
let (counts @ total) (c : Edge_spec.point) (r : Part_plain.ring_) (p : Part_plain.part_) (l : Part_plain.part_ list) :
    {u : unit | Part_plain.corners_in [] = 0Z && Part_plain.corners_in (c :: r) = Part_plain.corners_in r + 1Z && Part_plain.rings_in [] = 0Z && Part_plain.rings_in (r :: p) = Part_plain.rings_in p + 1Z && Part_plain.parts_in [] = 0Z && Part_plain.parts_in (p :: l) = Part_plain.parts_in l + 1Z} =
  Part_plain.corners_in_def []; Part_plain.corners_in_def (c :: r); Part_plain.rings_in_def []; Part_plain.rings_in_def (r :: p); Part_plain.parts_in_def []; Part_plain.parts_in_def (p :: l)
(* Behind the reason and the number of parts each part has 1 value, each ring of it 1, and each corner of that 4. *)
let (widths @ total) (fill : t) (o : Land_spec.outline option) (r : Part_plain.ring_) (p : Part_plain.part_) (l : Part_plain.part_ list) :
    {u : unit | Rule_plain.how_wide fill o = 2Z + Rule_plain.parts_wide (Rule_plain.given_of fill o) && Rule_plain.parts_wide [] = 0Z && Rule_plain.parts_wide ([] :: l) = Rule_plain.parts_wide l + 1Z && Rule_plain.parts_wide ((r :: p) :: l) = Rule_plain.parts_wide (p :: l) + 1Z + 4Z * Part_plain.corners_in r} =
  let none : Part_plain.part_ = [] in Rule_plain.how_wide_def fill o; Rule_plain.parts_wide_def []; Rule_plain.parts_wide_def (none :: l); Rule_plain.rings_wide_def none; Rule_plain.parts_wide_def ((r :: p) :: l); Rule_plain.parts_wide_def (p :: l); Rule_plain.rings_wide_def (r :: p); Rule_plain.ring_wide_def r
(* The numbers in a list begin at 0 and go on by 1. *)
let (numbered_from_0 @ total) (c : Edge_spec.point) (r : Part_plain.ring_) (p : Part_plain.part_) (l : Part_plain.part_ list) (n : {n : t | 0Z <= n}) :
    {u : unit | Part_plain.corner_no (c :: r) 0Z === Some c && Part_plain.corner_no (c :: r) (n + 1Z) === Part_plain.corner_no r n && Part_plain.corner_no [] n === None
      && Part_plain.ring_in (r :: p) 0Z === Some r && Part_plain.ring_in (r :: p) (n + 1Z) === Part_plain.ring_in p n && Part_plain.ring_in [] n === None
      && Part_plain.part_in (p :: l) 0Z === Some p && Part_plain.part_in (p :: l) (n + 1Z) === Part_plain.part_in l n && Part_plain.part_in [] n === None} =
  Part_plain.corner_no_def (c :: r) 0Z; Part_plain.corner_no_def (c :: r) (n + 1Z); Part_plain.corner_no_def [] n; Part_plain.ring_in_def (r :: p) 0Z; Part_plain.ring_in_def (r :: p) (n + 1Z); Part_plain.ring_in_def [] n;
  Part_plain.part_in_def (p :: l) 0Z; Part_plain.part_in_def (p :: l) (n + 1Z); Part_plain.part_in_def [] n
(* The first part stands at the place [i] and the next one behind it, and so do the rings of a part. *)
let (part_behind_part @ total) (i : t) (p : Part_plain.part_) (l : Part_plain.part_ list) (k : {k : t | 0Z <= k}) :
    {u : unit | First_laws.part_from i (p :: l) 0Z = i && First_laws.part_from i (p :: l) (k + 1Z) = First_laws.part_from (i + Rule_plain.parts_wide [ p ]) l k} =
  First_laws.part_from_def i (p :: l) 0Z; First_laws.part_from_def i (p :: l) (k + 1Z); Rule_plain.parts_wide_def [ p ]; Rule_plain.parts_wide_def []
let (ring_behind_ring @ total) (i : t) (r : Part_plain.ring_) (p : Part_plain.part_) (j : {j : t | 0Z <= j}) :
    {u : unit | First_laws.ring_from i (r :: p) 0Z = i && First_laws.ring_from i (r :: p) (j + 1Z) = First_laws.ring_from (i + 1Z + 4Z * Part_plain.corners_in r) p j} =
  First_laws.ring_from_def i (r :: p) 0Z; First_laws.ring_from_def i (r :: p) (j + 1Z); Rule_plain.ring_wide_def r
(* The values of an outline, written out: one with a part of two rings of two corners and of one, and a part of one ring of one corner. Then one of which no parts are found, one without an edge, and one that is not there. *)
let (an_answer @ total) (fill : In_shapes__Shape_spec.fill) (c : Edge_spec.point) (d : Edge_spec.point) (e : Edge_spec.point) (f : Edge_spec.point) (l : t option list) :
    {u : unit | Question_spec.found_out (Some [ [ [ c; d ]; [ e ] ]; [ [ f ] ] ]) l ===
        Some 0Z :: Some 2Z
        :: Some 2Z :: Some 2Z :: Some c.Edge_spec.px.Area_spec.n :: Some c.Edge_spec.px.Area_spec.d :: Some c.Edge_spec.py.Area_spec.n :: Some c.Edge_spec.py.Area_spec.d
          :: Some d.Edge_spec.px.Area_spec.n :: Some d.Edge_spec.px.Area_spec.d :: Some d.Edge_spec.py.Area_spec.n :: Some d.Edge_spec.py.Area_spec.d
          :: Some 1Z :: Some e.Edge_spec.px.Area_spec.n :: Some e.Edge_spec.px.Area_spec.d :: Some e.Edge_spec.py.Area_spec.n :: Some e.Edge_spec.py.Area_spec.d
        :: Some 1Z :: Some 1Z :: Some f.Edge_spec.px.Area_spec.n :: Some f.Edge_spec.px.Area_spec.d :: Some f.Edge_spec.py.Area_spec.n :: Some f.Edge_spec.py.Area_spec.d :: l
      && Question_spec.found_out None l === Some 3Z :: Some 0Z :: l && Question_spec.found_out (Some []) l === Some 2Z :: Some 0Z :: l && Question_spec.outline_out fill None l === Some 1Z :: Some 0Z :: l} =
  let no_corner : Part_plain.ring_ = [] in let no_ring : Part_plain.part_ = [] in let no_part : Part_plain.part_ list = [] in
  let r2 = [ d ] in let r1 = c :: r2 in let h = [ e ] in let s = [ f ] in let p2 = [ h ] in let p1 = r1 :: p2 in let q = [ s ] in let l2 = [ q ] in let l1 = p1 :: l2 in
  Question_spec.found_out_def (Some l1) l; Question_spec.found_out_def None l; Question_spec.found_out_def (Some no_part) l; Question_spec.outline_out_def fill None l;
  Part_plain.parts_in_def l1; Part_plain.parts_in_def l2; Part_plain.parts_in_def no_part; Part_plain.rings_in_def p1; Part_plain.rings_in_def p2; Part_plain.rings_in_def q; Part_plain.rings_in_def no_ring;
  Part_plain.corners_in_def r1; Part_plain.corners_in_def r2; Part_plain.corners_in_def h; Part_plain.corners_in_def s; Part_plain.corners_in_def no_corner;
  Question_spec.parts_out_def no_part l; Question_spec.corners_out_def no_corner l; Question_spec.rings_out_def no_ring l; let a5 = Question_spec.corners_out s l in Question_spec.corners_out_def s l; Question_spec.corner_out_def f l;
  Question_spec.rings_out_def q l; Question_spec.parts_out_def l2 l; let a4 = Some 1Z :: Some 1Z :: a5 in Question_spec.rings_out_def no_ring a4; Question_spec.corners_out_def no_corner a4; Question_spec.corners_out_def h a4; Question_spec.corner_out_def e a4;
  Question_spec.rings_out_def p2 a4; let a3 = Question_spec.rings_out p2 a4 in Question_spec.corners_out_def no_corner a3; Question_spec.corners_out_def r2 a3; Question_spec.corner_out_def d a3; Question_spec.corners_out_def r1 a3; Question_spec.corner_out_def c (Question_spec.corners_out r2 a3);
  Question_spec.rings_out_def p1 a4; Question_spec.parts_out_def l1 l; Question_spec.parts_out_def no_part l

(* {1 The edges of a ring, and what it goes round} *)

(* A ring is closed: its edges go from each corner to the next one, and from the last to the first. *)
let rec (on_and_on @ total) (first : Edge_spec.point) (r : Part_plain.ring_) (n : {n : t | 0Z <= n}) :
    {u : unit | match Part_plain.corner_no r n with None -> Edge_plain.edge_at (Round_spec.on_from first r) n === None
      | Some c -> Edge_plain.edge_at (Round_spec.on_from first r) n === Some { Edge_spec.from_ = c; to_ = (match Part_plain.corner_no r (n + 1Z) with None -> first | Some d -> d) }} =
  Round_spec.on_from_def first r; Part_plain.corner_no_def r n; Part_plain.corner_no_def r (n + 1Z); Edge_plain.edge_at_def (Round_spec.on_from first r) n;
  match r with [] -> () | c :: s -> if n = 0Z then Part_plain.corner_no_def s 0Z else on_and_on first s (n - 1Z); (match s with [] -> let none : Edge_spec.arrow list = [] in Edge_plain.edge_at_def none (n - 1Z); Part_plain.corner_no_def s (n - 1Z) | _ :: _ -> ())
let (a_ring_is_closed @ total) (r : Part_plain.ring_) (n : {n : t | 0Z <= n}) :
    {u : unit | match Part_plain.corner_no r n with None -> Edge_plain.edge_at (Round_spec.round r) n === None
      | Some c -> (match Edge_plain.edge_at (Round_spec.round r) n with None -> false | Some a -> a.Edge_spec.from_ === c && Some a.Edge_spec.to_ === (match Part_plain.corner_no r (n + 1Z) with None -> Part_plain.corner_no r 0Z | Some d -> Some d))} =
  Round_spec.round_def r; Part_plain.corner_no_def r 0Z; Part_plain.corner_no_def r n; match r with [] -> let none : Edge_spec.arrow list = [] in Edge_plain.edge_at_def none n | c :: _ -> on_and_on c r n
(* How often an edge stands in a list, and in all rings: once for each edge with the same eight numbers. *)
let (how_often @ total) (x : Edge_spec.arrow) (a : Edge_spec.arrow) (l : Edge_spec.arrow list) (r : Part_plain.ring_) (p : Part_plain.part_) (k : Part_plain.part_ list) :
    {u : unit | Part_plain.often x [] = 0Z && Part_plain.often x (a :: l) = Part_plain.often x l + (if a === x then 1Z else 0Z)
      && Part_plain.often_in_all x [] = 0Z && Part_plain.often_in_all x ([] :: k) = Part_plain.often_in_all x k && Part_plain.often_in_all x ((r :: p) :: k) = Part_plain.often x (Round_spec.round r) + Part_plain.often_in_all x (p :: k)} =
  let none : Part_plain.part_ = [] in Part_plain.often_def x []; Part_plain.often_def x (a :: l); Part_plain.same_edge_def a x; Touch_check.same_spot_def a.Edge_spec.from_ x.Edge_spec.from_; Touch_check.same_spot_def a.Edge_spec.to_ x.Edge_spec.to_;
  Touch_check.same_frac_def a.Edge_spec.from_.Edge_spec.px x.Edge_spec.from_.Edge_spec.px; Touch_check.same_frac_def a.Edge_spec.from_.Edge_spec.py x.Edge_spec.from_.Edge_spec.py; Touch_check.same_frac_def a.Edge_spec.to_.Edge_spec.px x.Edge_spec.to_.Edge_spec.px; Touch_check.same_frac_def a.Edge_spec.to_.Edge_spec.py x.Edge_spec.to_.Edge_spec.py;
  Part_plain.often_in_all_def x []; Part_plain.often_in_all_def x (none :: k); Part_plain.often_in_part_def x none; Part_plain.often_in_all_def x ((r :: p) :: k); Part_plain.often_in_part_def x (r :: p); Part_plain.often_in_all_def x (p :: k)
(* A point is in a part when the first ring goes round it and none of the others does, and in the outline when it is in a part. *)
let (in_a_part @ total) (r : Part_plain.ring_) (h : Part_plain.ring_) (p : Part_plain.part_) (l : Part_plain.part_ list) (w : Edge_plain.location) :
    {u : unit | Part_plain.is_in_part [ r ] w === not (Part_plain.goes_round_it r w = 0Z) && Part_plain.is_in_part (r :: h :: p) w === (Part_plain.is_in_part (r :: p) w && Part_plain.goes_round_it h w = 0Z)
      && not (Sum_laws.in_some_part [] w) && Sum_laws.in_some_part (p :: l) w === (Part_plain.is_in_part p w || Sum_laws.in_some_part l w)} =
  let none : Part_plain.part_ = [] in Part_plain.is_in_part_def [ r ] w; Part_plain.none_round_def none w; Part_plain.is_in_part_def (r :: h :: p) w; Part_plain.none_round_def (h :: p) w; Part_plain.is_in_part_def (r :: p) w; Sum_laws.in_some_part_def [] w; Sum_laws.in_some_part_def (p :: l) w
(* A ring that has the points on its left goes round them once: the triangle (0, 0), (4, 0), (0, 4) round (1, 1), and not round (3, 3). The other way it is -1. *)
let (whole_corner @ total) (x : t) (y : t) : {p : Edge_spec.point | p === { Edge_spec.px = { Area_spec.n = x; d = 1Z }; py = { Area_spec.n = y; d = 1Z } }} = { Edge_spec.px = { Area_spec.n = x; d = 1Z }; py = { Area_spec.n = y; d = 1Z } }
let (whole_edge @ total) (x : t) (y : t) (z : t) (v : t) (g : t) (w : {w : Edge_plain.location | w.In_shapes__Sort_laws.x_ = g && w.In_shapes__Sort_laws.y_ = g && w.In_shapes__Sort_laws.n_ = 1Z}) :
    {u : unit | let a = { Edge_spec.from_ = { Edge_spec.px = { Area_spec.n = x; d = 1Z }; py = { Area_spec.n = y; d = 1Z } }; to_ = { Edge_spec.px = { Area_spec.n = z; d = 1Z }; py = { Area_spec.n = v; d = 1Z } } } in Edge_plain.laid_out a w === { Edge_plain.edge_ = { In_shapes__Shape_spec.a = { In_shapes__Shape_spec.x = x; y }; b = { In_shapes__Shape_spec.x = z; y = v } }; at_ = { In_shapes__Shape_spec.x = g; y = g } }} =
  let p = whole_corner x y in let q = whole_corner z v in let a = { Edge_spec.from_ = p; to_ = q } in Edge_plain.laid_out_def a w; Edge_plain.spot_of_def p; Edge_plain.spot_of_def q; Edge_plain.whole_of_def 1Z
let (one_edge @ total) (x : t) (y : t) (z : t) (v : t) (g : t) (w : {w : Edge_plain.location | w.In_shapes__Sort_laws.x_ = g && w.In_shapes__Sort_laws.y_ = g && w.In_shapes__Sort_laws.n_ = 1Z}) :
    {u : unit | let a = { Edge_spec.from_ = { Edge_spec.px = { Area_spec.n = x; d = 1Z }; py = { Area_spec.n = y; d = 1Z } }; to_ = { Edge_spec.px = { Area_spec.n = z; d = 1Z }; py = { Area_spec.n = v; d = 1Z } } } in let side = (z - x) * (g - y) - (v - y) * (g - x) in
      Edge_plain.turn_at a w = (if y <= g && g < v && 0Z < side then 1Z else if v <= g && g < y && side < 0Z then -1Z else 0Z)} =
  let p = whole_corner x y in let q = whole_corner z v in let a = { Edge_spec.from_ = p; to_ = q } in whole_edge x y z v g w; Edge_plain.turn_at_def a w;
  let e = { In_shapes__Shape_spec.a = { In_shapes__Shape_spec.x = x; y }; b = { In_shapes__Shape_spec.x = z; y = v } } in In_shapes__Shape_spec.crosses_def e g g; In_shapes__Shape_spec.climb_def e; In_shapes__Shape_spec.left_def e g g
let (round_three @ total) (a : Edge_spec.point) (b : Edge_spec.point) (c : Edge_spec.point) (w : Edge_plain.location) :
    {u : unit | Part_plain.goes_round_it [ a; b; c ] w = Edge_plain.turn_at { Edge_spec.from_ = a; to_ = b } w + Edge_plain.turn_at { Edge_spec.from_ = b; to_ = c } w + Edge_plain.turn_at { Edge_spec.from_ = c; to_ = a } w} =
  let r3 = [ c ] in let r2 = b :: r3 in let r = a :: r2 in let e3 = [ { Edge_spec.from_ = c; to_ = a } ] in let e2 = { Edge_spec.from_ = b; to_ = c } :: e3 in let e1 = { Edge_spec.from_ = a; to_ = b } :: e2 in let none : Edge_spec.arrow list = [] in
  Part_plain.goes_round_it_def r w; Round_spec.round_def r; Round_spec.on_from_def a r; Round_spec.on_from_def a r2; Round_spec.on_from_def a r3; Edge_plain.turns_at_def e1 w; Edge_plain.turns_at_def e2 w; Edge_plain.turns_at_def e3 w; Edge_plain.turns_at_def none w
let (left_is_inside @ total) (g : {g : t | g = 1Z || g = 3Z}) (w : {w : Edge_plain.location | w.In_shapes__Sort_laws.x_ = g && w.In_shapes__Sort_laws.y_ = g && w.In_shapes__Sort_laws.n_ = 1Z}) :
    {u : unit | let corner (x : t) (y : t) : Edge_spec.point = { Edge_spec.px = { Area_spec.n = x; d = 1Z }; py = { Area_spec.n = y; d = 1Z } } in let a = corner 0Z 0Z in let b = corner 4Z 0Z in let c = corner 0Z 4Z in
      Part_plain.goes_round_it [ a; b; c ] w = (if g = 1Z then 1Z else 0Z) && Part_plain.goes_round_it [ a; c; b ] w = (if g = 1Z then -1Z else 0Z)} =
  let a = whole_corner 0Z 0Z in let b = whole_corner 4Z 0Z in let c = whole_corner 0Z 4Z in round_three a b c w; round_three a c b w;
  one_edge 0Z 0Z 4Z 0Z g w; one_edge 4Z 0Z 0Z 4Z g w; one_edge 0Z 4Z 0Z 0Z g w; one_edge 0Z 0Z 0Z 4Z g w; one_edge 0Z 4Z 4Z 0Z g w; one_edge 4Z 0Z 0Z 0Z g w
(* Two corners are one when their fractions are equal, and one is before another by the latitude, and with one latitude by the longitude. *)
let (where_corners_are @ total) (p : Edge_spec.point) (q : Edge_spec.point) :
    {u : unit | let x = p.Edge_spec.px in let y = p.Edge_spec.py in let z = q.Edge_spec.px in let v = q.Edge_spec.py in
      Written_laws.at_one_place p q === (x.Area_spec.n * z.Area_spec.d = z.Area_spec.n * x.Area_spec.d && y.Area_spec.n * v.Area_spec.d = v.Area_spec.n * y.Area_spec.d)
      && Written_laws.by_place p q === (y.Area_spec.n * v.Area_spec.d < v.Area_spec.n * y.Area_spec.d || y.Area_spec.n * v.Area_spec.d = v.Area_spec.n * y.Area_spec.d && x.Area_spec.n * z.Area_spec.d <= z.Area_spec.n * x.Area_spec.d)} =
  Written_laws.at_one_place_def p q; Written_laws.by_place_def p q

(* {1 The words of a line} *)

(* The section, the way and the number of the outlines, and then the outlines in their order: here one with a part of one ring of two corners, and one that is not there. *)
let (a_line @ total) (fill : t) (x : t) (y : t) (z : t) (w : t) :
    {u : unit | let c = { Area_spec.x = x; y } in let d = { Area_spec.x = z; y = w } in
      Asked_form.asked { Asked_form.fill; lands = [ Some [ [ [ c; d ] ] ]; None ] } ===
        [ Word_spec.Word (Some 6Z); Word_spec.Word (Some fill); Word_spec.Word (Some 2Z); Word_spec.Word (Some 1Z); Word_spec.Word (Some 1Z); Word_spec.Word (Some 2Z); Word_spec.Word (Some x); Word_spec.Word (Some y); Word_spec.Word (Some z); Word_spec.Word (Some w); Word_spec.Word None ]} =
  let c = { Area_spec.x = x; y } in let d = { Area_spec.x = z; y = w } in let r1 : Land_spec.ring = [ d ] in let r : Land_spec.ring = c :: r1 in let r0 : Land_spec.ring = [] in let p : Land_spec.part = [ r ] in let p0 : Land_spec.part = [] in let o : Land_spec.outline = [ p ] in let o0 : Land_spec.outline = [] in
  let l0 : Land_spec.outline option list = [] in let l1 = None :: l0 in let l = Some o :: l1 in let q = { Asked_form.fill; lands = l } in Asked_form.asked_def q;
  Land_spec.many_def l; Land_spec.many_def l1; Land_spec.many_def l0; Land_spec.many_def r; Land_spec.many_def r1; Land_spec.many_def r0; Land_spec.many_def p; Land_spec.many_def p0; Land_spec.many_def o; Land_spec.many_def o0;
  let e0 : Word_spec.word list = [] in let e = Word_spec.Word None :: e0 in Asked_form.put_lands_def l e0; Asked_form.put_lands_def l1 e0; Asked_form.put_lands_def l0 e0; Land_spec.put_land_def (Some o) e; Land_spec.put_land_def None e0;
  Land_spec.put_outline_def o e; Land_spec.put_parts_def o e; Land_spec.put_parts_def o0 e; Land_spec.put_rings_def p e; Land_spec.put_rings_def p0 e; Land_spec.put_corners_def r e; Land_spec.put_corners_def r1 e; Land_spec.put_corners_def r0 e

(* {1 The shape}  Its x is the longitude and its y the latitude of the question, and the first ring of a part stays the first. *)

let (corner_by_corner @ total) (c : Area_spec.corner) (r : Land_spec.ring) :
    {u : unit | Question_spec.ring_of (c :: r) === { In_shapes__Shape_spec.x = c.Area_spec.x; y = c.Area_spec.y } :: Question_spec.ring_of r && Question_spec.ring_of [] === []} =
  Question_spec.ring_of_def (c :: r); Question_spec.ring_of_def []; Question_spec.corner_of_def c
let (ring_by_ring @ total) (r : Land_spec.ring) (p : Land_spec.part) :
    {u : unit | Question_spec.part_of (r :: p) === Question_spec.ring_of r :: Question_spec.part_of p && Question_spec.part_of [] === []} = Question_spec.part_of_def (r :: p); Question_spec.part_of_def []
let (part_by_part @ total) (p : Land_spec.part) (o : Land_spec.outline) : {u : unit | Question_spec.shape_of (p :: o) === Question_spec.part_of p :: Question_spec.shape_of o && Question_spec.shape_of [] === []} =
  Question_spec.shape_of_def (p :: o); Question_spec.shape_of_def []

(* {1 The limits}  What [refused_when] of readers.ml calls a wrong way, too large and off. *)

let (which_ways @ total) (q : Asked_form.question) : {u : unit | Refused_laws.bad_way q === not (q.Asked_form.fill = 0Z || q.Asked_form.fill = 1Z || q.Asked_form.fill = 2Z)} = Refused_laws.bad_way_def q
let (how_large @ total) (q : Asked_form.question) :
    {u : unit | let k = Refused_laws.tally_of q in Refused_laws.too_large q === (1_000_000Z < Land_spec.many q.Asked_form.lands || 100_000_000Z < k.Refused_laws.parts + k.Refused_laws.rings + k.Refused_laws.corners)} =
  Refused_laws.too_large_def q; Refused_laws.tally_of_def q; Refused_laws.all_is q.Asked_form.lands { Refused_laws.outlines = 0Z; parts = 0Z; rings = 0Z; corners = 0Z }
let (how_far @ total) (c : Area_spec.corner) :
    {u : unit | not (Refused_laws.is_off None) && Refused_laws.is_off (Some c) === not (-180_000_000_000_000_000Z <= c.Area_spec.x && c.Area_spec.x <= 180_000_000_000_000_000Z && -60_000_000_000_000_000Z <= c.Area_spec.y && c.Area_spec.y <= 60_000_000_000_000_000Z)} =
  Refused_laws.is_off_def None; Refused_laws.is_off_def (Some c)

(* {1 Holes} *)

(* With odd a ring more turns the answer for the points that it has alone. With round a hole takes away all points that it goes round. With side it takes away its own sum, and the sum of one ring is its turns by its direction. *)
let (hole_with_odd @ total) (r : In_shapes__Shape_spec.ring) (p : In_shapes__Shape_spec.part) (x : t) (y : t) :
    {u : unit | let odd = In_shapes__Shape_spec.Odd in In_shapes__Shape_spec.is_filled odd [ r :: p ] x y === not (In_shapes__Shape_spec.is_filled odd [ [ r ] ] x y === In_shapes__Shape_spec.is_filled odd [ p ] x y)} =
  let odd = In_shapes__Shape_spec.Odd in let m = r :: p in let k : In_shapes__Shape_spec.part = [ r ] in let n : In_shapes__Shape_spec.part = [] in let none : In_shapes__Shape_spec.outline = [] in let a : In_shapes__Shape_spec.outline = [ m ] in let b : In_shapes__Shape_spec.outline = [ k ] in let c : In_shapes__Shape_spec.outline = [ p ] in
  In_shapes__Shape_spec.is_filled_def odd a x y; In_shapes__Shape_spec.is_filled_def odd b x y; In_shapes__Shape_spec.is_filled_def odd c x y; In_shapes__Shape_spec.in_outline_def a x y; In_shapes__Shape_spec.in_outline_def b x y; In_shapes__Shape_spec.in_outline_def c x y; In_shapes__Shape_spec.in_outline_def none x y;
  In_shapes__Shape_spec.in_part_def m x y; In_shapes__Shape_spec.in_part_def k x y; In_shapes__Shape_spec.in_part_def n x y
let (hole_with_round @ total) (r : In_shapes__Shape_spec.ring) (h : In_shapes__Shape_spec.ring) (p : In_shapes__Shape_spec.part) (x : t) (y : t) :
    {u : unit | let round = In_shapes__Shape_spec.Round in In_shapes__Shape_spec.is_filled round [ r :: h :: p ] x y === (In_shapes__Shape_spec.is_filled round [ r :: p ] x y && not (In_shapes__Shape_spec.is_filled round [ [ h ] ] x y))} =
  let round = In_shapes__Shape_spec.Round in let s = h :: p in let m = r :: s in let k = r :: p in let n : In_shapes__Shape_spec.part = [] in let g : In_shapes__Shape_spec.part = [ h ] in let none : In_shapes__Shape_spec.outline = [] in
  let a : In_shapes__Shape_spec.outline = [ m ] in let b : In_shapes__Shape_spec.outline = [ k ] in let c : In_shapes__Shape_spec.outline = [ g ] in
  In_shapes__Shape_spec.is_filled_def round a x y; In_shapes__Shape_spec.is_filled_def round b x y; In_shapes__Shape_spec.is_filled_def round c x y; In_shapes__Shape_spec.in_round_def a x y; In_shapes__Shape_spec.in_round_def b x y; In_shapes__Shape_spec.in_round_def c x y; In_shapes__Shape_spec.in_round_def none x y;
  In_shapes__Shape_spec.still_def s x y; In_shapes__Shape_spec.still_def n x y
let (hole_with_side @ total) (r : In_shapes__Shape_spec.ring) (h : In_shapes__Shape_spec.ring) (p : In_shapes__Shape_spec.part) (x : t) (y : t) :
    {u : unit | In_shapes__Shape_spec.side_sum [ r :: h :: p ] x y = In_shapes__Shape_spec.side_sum [ r :: p ] x y - In_shapes__Shape_spec.side_sum [ [ h ] ] x y
      && In_shapes__Shape_spec.side_sum [ [ r ] ] x y = (if 0Z < In_shapes__Shape_spec.circling (In_shapes__Shape_spec.ring_edges r) then In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y else 0Z - In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y)
      && In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Side [ [ r ] ] x y === (1Z <= In_shapes__Shape_spec.side_sum [ [ r ] ] x y)} =
  let s = h :: p in let m = r :: s in let k = r :: p in let n : In_shapes__Shape_spec.part = [] in let g : In_shapes__Shape_spec.part = [ h ] in let i : In_shapes__Shape_spec.part = [ r ] in let none : In_shapes__Shape_spec.outline = [] in
  let a : In_shapes__Shape_spec.outline = [ m ] in let b : In_shapes__Shape_spec.outline = [ k ] in let c : In_shapes__Shape_spec.outline = [ g ] in let d : In_shapes__Shape_spec.outline = [ i ] in
  In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Side d x y; In_shapes__Shape_spec.side_sum_def a x y; In_shapes__Shape_spec.side_sum_def b x y; In_shapes__Shape_spec.side_sum_def c x y; In_shapes__Shape_spec.side_sum_def d x y; In_shapes__Shape_spec.side_sum_def none x y;
  In_shapes__Shape_spec.holes_sum_def s x y; In_shapes__Shape_spec.holes_sum_def n x y; In_shapes__Shape_spec.direction_def r; In_shapes__Shape_spec.direction_def h
END
cat > $out/words.ml <<'END'
open Bigint
let (rule_plain_fraction_at @ total) (a : t option list) (i : t) (f : Area_spec.fraction) : {ok : unit | Rule_plain.fraction_at a i f === (Plain.gives a i f.Area_spec.n && Plain.gives a (i + 1Z) f.Area_spec.d)} = Rule_plain.fraction_at_def a i f
let (rule_plain_corner_told @ total) (a : t option list) (i : t) (p : Edge_spec.point) : {ok : unit | Rule_plain.corner_told a i p === (Rule_plain.fraction_at a i p.Edge_spec.px && Rule_plain.fraction_at a (i + 2Z) p.Edge_spec.py)} = Rule_plain.corner_told_def a i p
let (rule_plain_corners_from @ total) (a : t option list) (i : t) (r : Part_plain.ring_) : {ok : unit | Rule_plain.corners_from a i r === (match r with [] -> true | p :: s -> Rule_plain.corner_told a i p && Rule_plain.corners_from a (i + 4Z) s)} = Rule_plain.corners_from_def a i r
let (rule_plain_ring_wide @ total) (r : Part_plain.ring_) : {ok : unit | Rule_plain.ring_wide r === (1Z + 4Z * Part_plain.corners_in r)} = Rule_plain.ring_wide_def r
let (rule_plain_rings_wide @ total) (p : Part_plain.part_) : {ok : unit | Rule_plain.rings_wide p === (match p with [] -> 0Z | r :: s -> Rule_plain.ring_wide r + Rule_plain.rings_wide s)} = Rule_plain.rings_wide_def p
let (rule_plain_parts_wide @ total) (l : Part_plain.part_ list) : {ok : unit | Rule_plain.parts_wide l === (match l with [] -> 0Z | p :: s -> 1Z + Rule_plain.rings_wide p + Rule_plain.parts_wide s)} = Rule_plain.parts_wide_def l
let (rule_plain_ring_told @ total) (a : t option list) (i : t) (r : Part_plain.ring_) : {ok : unit | Rule_plain.ring_told a i r === (Plain.gives a i (Part_plain.corners_in r) && Rule_plain.corners_from a (i + 1Z) r)} = Rule_plain.ring_told_def a i r
let (rule_plain_rings_from @ total) (a : t option list) (i : t) (p : Part_plain.part_) : {ok : unit | Rule_plain.rings_from a i p === (match p with [] -> true | r :: s -> Rule_plain.ring_told a i r && Rule_plain.rings_from a (i + Rule_plain.ring_wide r) s)} = Rule_plain.rings_from_def a i p
let (rule_plain_part_told @ total) (a : t option list) (i : t) (p : Part_plain.part_) : {ok : unit | Rule_plain.part_told a i p === (Plain.gives a i (Part_plain.rings_in p) && Rule_plain.rings_from a (i + 1Z) p)} = Rule_plain.part_told_def a i p
let (rule_plain_parts_from @ total) (a : t option list) (i : t) (l : Part_plain.part_ list) : {ok : unit | Rule_plain.parts_from a i l === (match l with [] -> true | p :: s -> Rule_plain.part_told a i p && Rule_plain.parts_from a (i + 1Z + Rule_plain.rings_wide p) s)} = Rule_plain.parts_from_def a i l
let (rule_plain_parts_told @ total) (a : t option list) (i : t) (l : Part_plain.part_ list) : {ok : unit | Rule_plain.parts_told a i l === (Plain.gives a i (Part_plain.parts_in l) && Rule_plain.parts_from a (i + 1Z) l)} = Rule_plain.parts_told_def a i l
let (rule_plain_parts_of @ total) (fill : t) (o : Land_spec.outline) : {ok : unit | Rule_plain.parts_of fill o === (Part_spec.parts_given (Question_spec.fill_of fill) (Question_spec.shape_of o))} = Rule_plain.parts_of_def fill o
let (rule_plain_given_of @ total) (fill : t) (o : Land_spec.outline option) : {ok : unit | Rule_plain.given_of fill o === (match o with None -> [] | Some o -> (match Rule_plain.parts_of fill o with None -> [] | Some l -> l))} = Rule_plain.given_of_def fill o
let (rule_plain_how_wide @ total) (fill : t) (o : Land_spec.outline option) : {ok : unit | Rule_plain.how_wide fill o === (2Z + Rule_plain.parts_wide (Rule_plain.given_of fill o))} = Rule_plain.how_wide_def fill o
let (rule_plain_reason_of @ total) (fill : t) (o : Land_spec.outline option) : {ok : unit | Rule_plain.reason_of fill o === (match o with None -> 1Z | Some o -> (match Rule_plain.parts_of fill o with None -> 3Z | Some l -> (match l with [] -> 2Z | _ :: _ -> 0Z)))} = Rule_plain.reason_of_def fill o
let (rule_plain_outline_told @ total) (fill : t) (a : t option list) (i : t) (o : Land_spec.outline option) : {ok : unit | Rule_plain.outline_told fill a i o === (Plain.gives a i (Rule_plain.reason_of fill o) && Rule_plain.parts_told a (i + 1Z) (Rule_plain.given_of fill o))} = Rule_plain.outline_told_def fill a i o
let (part_plain_corner_no @ total) (r : Part_plain.ring_) (i : t) : {ok : unit | Part_plain.corner_no r i === (match r with [] -> None | p :: rest -> if i = 0Z then Some p else Part_plain.corner_no rest (i - 1Z))} = Part_plain.corner_no_def r i
let (part_plain_ring_in @ total) (p : Part_plain.part_) (j : t) : {ok : unit | Part_plain.ring_in p j === (match p with [] -> None | r :: rest -> if j = 0Z then Some r else Part_plain.ring_in rest (j - 1Z))} = Part_plain.ring_in_def p j
let (part_plain_part_in @ total) (l : Part_plain.part_ list) (k : t) : {ok : unit | Part_plain.part_in l k === (match l with [] -> None | p :: rest -> if k = 0Z then Some p else Part_plain.part_in rest (k - 1Z))} = Part_plain.part_in_def l k
let (part_plain_goes_round_it @ total) (r : Part_plain.ring_) (w : Edge_plain.location) : {ok : unit | Part_plain.goes_round_it r w === (Edge_plain.turns_at (Round_spec.round r) w)} = Part_plain.goes_round_it_def r w
let (part_plain_same_edge @ total) (a : Edge_spec.arrow) (b : Edge_spec.arrow) : {ok : unit | Part_plain.same_edge a b === (Touch_check.same_spot a.Edge_spec.from_ b.Edge_spec.from_ && Touch_check.same_spot a.Edge_spec.to_ b.Edge_spec.to_)} = Part_plain.same_edge_def a b
let (part_plain_often @ total) (x : Edge_spec.arrow) (l : Edge_spec.arrow list) : {ok : unit | Part_plain.often x l === (match l with [] -> 0Z | a :: rest -> Part_plain.often x rest + (if Part_plain.same_edge a x then 1Z else 0Z))} = Part_plain.often_def x l
let (part_plain_often_in_part @ total) (x : Edge_spec.arrow) (p : Part_plain.part_) : {ok : unit | Part_plain.often_in_part x p === (match p with [] -> 0Z | r :: rest -> Part_plain.often x (Round_spec.round r) + Part_plain.often_in_part x rest)} = Part_plain.often_in_part_def x p
let (part_plain_often_in_all @ total) (x : Edge_spec.arrow) (l : Part_plain.part_ list) : {ok : unit | Part_plain.often_in_all x l === (match l with [] -> 0Z | p :: rest -> Part_plain.often_in_part x p + Part_plain.often_in_all x rest)} = Part_plain.often_in_all_def x l
let (part_plain_none_round @ total) (l : Part_plain.part_) (w : Edge_plain.location) : {ok : unit | Part_plain.none_round l w === (match l with [] -> true | r :: rest -> Part_plain.goes_round_it r w = 0Z && Part_plain.none_round rest w)} = Part_plain.none_round_def l w
let (part_plain_is_in_part @ total) (p : Part_plain.part_) (w : Edge_plain.location) : {ok : unit | Part_plain.is_in_part p w === (match p with [] -> false | r :: holes -> Part_plain.goes_round_it r w <> 0Z && Part_plain.none_round holes w)} = Part_plain.is_in_part_def p w
let (part_plain_is_lower @ total) (p : Edge_spec.point) (q : Edge_spec.point) : {ok : unit | Part_plain.is_lower p q === (Edge_spec.is_less p.Edge_spec.py q.Edge_spec.py || (not (Edge_spec.is_less q.Edge_spec.py p.Edge_spec.py) && Edge_spec.is_less p.Edge_spec.px q.Edge_spec.px))} = Part_plain.is_lower_def p q
let (part_plain_all_higher @ total) (p : Edge_spec.point) (l : Edge_spec.point list) : {ok : unit | Part_plain.all_higher p l === (match l with [] -> true | q :: rest -> Part_plain.is_lower p q && Part_plain.all_higher p rest)} = Part_plain.all_higher_def p l
let (part_plain_begins_lowest @ total) (r : Part_plain.ring_) : {ok : unit | Part_plain.begins_lowest r === (match r with [] -> false | p :: rest -> Part_plain.all_higher p rest)} = Part_plain.begins_lowest_def r
let (part_plain_all_begin_lowest @ total) (p : Part_plain.part_) : {ok : unit | Part_plain.all_begin_lowest p === (match p with [] -> true | r :: rest -> Part_plain.begins_lowest r && Part_plain.all_begin_lowest rest)} = Part_plain.all_begin_lowest_def p
let (part_plain_first_edges @ total) (p : Part_plain.part_) (more : Edge_spec.arrow list) : {ok : unit | Part_plain.first_edges p more === (match p with [] -> more | r :: rest -> (match Round_spec.round r with [] -> Part_plain.first_edges rest more | a :: _ -> a :: Part_plain.first_edges rest more))} = Part_plain.first_edges_def p more
let (part_plain_first_of_parts @ total) (l : Part_plain.part_ list) : {ok : unit | Part_plain.first_of_parts l === (match l with [] -> [] | p :: rest -> (match p with [] -> Part_plain.first_of_parts rest | r :: _ -> Part_plain.first_edges [ r ] (Part_plain.first_of_parts rest)))} = Part_plain.first_of_parts_def l
let (part_plain_part_in_order @ total) (p : Part_plain.part_) : {ok : unit | Part_plain.part_in_order p === (match p with [] -> false | _ :: holes -> Part_plain.all_begin_lowest p && Edge_plain.all_in_order (Part_plain.first_edges holes []))} = Part_plain.part_in_order_def p
let (part_plain_each_in_order @ total) (l : Part_plain.part_ list) : {ok : unit | Part_plain.each_in_order l === (match l with [] -> true | p :: rest -> Part_plain.part_in_order p && Part_plain.each_in_order rest)} = Part_plain.each_in_order_def l
let (part_plain_in_right_order @ total) (l : Part_plain.part_ list) : {ok : unit | Part_plain.in_right_order l === (Part_plain.each_in_order l && Edge_plain.all_in_order (Part_plain.first_of_parts l))} = Part_plain.in_right_order_def l
let (part_plain_corners_in @ total) (r : Part_plain.ring_) : {ok : unit | Part_plain.corners_in r === (match r with [] -> 0Z | _ :: rest -> 1Z + Part_plain.corners_in rest)} = Part_plain.corners_in_def r
let (part_plain_rings_in @ total) (p : Part_plain.part_) : {ok : unit | Part_plain.rings_in p === (match p with [] -> 0Z | _ :: rest -> 1Z + Part_plain.rings_in rest)} = Part_plain.rings_in_def p
let (part_plain_parts_in @ total) (l : Part_plain.part_ list) : {ok : unit | Part_plain.parts_in l === (match l with [] -> 0Z | _ :: rest -> 1Z + Part_plain.parts_in rest)} = Part_plain.parts_in_def l
let (round_spec_on_from @ total) (first : Edge_spec.point) (l : Edge_spec.point list) : {ok : unit | Round_spec.on_from first l === (match l with [] -> [] | p :: rest -> (match rest with [] -> [ { Edge_spec.from_ = p; Edge_spec.to_ = first } ] | q :: _ -> { Edge_spec.from_ = p; Edge_spec.to_ = q } :: Round_spec.on_from first rest))} = Round_spec.on_from_def first l
let (round_spec_round @ total) (l : Edge_spec.point list) : {ok : unit | Round_spec.round l === (match l with [] -> [] | p :: _ -> Round_spec.on_from p l)} = Round_spec.round_def l
let (round_spec_corners_of @ total) (l : Edge_spec.arrow list) : {ok : unit | Round_spec.corners_of l === (match l with [] -> [] | a :: rest -> a.Edge_spec.from_ :: Round_spec.corners_of rest)} = Round_spec.corners_of_def l
let (touch_check_same_frac @ total) (a : Area_spec.fraction) (b : Area_spec.fraction) : {ok : unit | Touch_check.same_frac a b === (a.Area_spec.n = b.Area_spec.n && a.Area_spec.d = b.Area_spec.d)} = Touch_check.same_frac_def a b
let (touch_check_same_spot @ total) (p : Edge_spec.point) (q : Edge_spec.point) : {ok : unit | Touch_check.same_spot p q === (Touch_check.same_frac p.Edge_spec.px q.Edge_spec.px && Touch_check.same_frac p.Edge_spec.py q.Edge_spec.py)} = Touch_check.same_spot_def p q
let (sum_laws_in_some_part @ total) (l : Part_plain.part_ list) (w : Edge_plain.location) : {ok : unit | Sum_laws.in_some_part l w === (match l with [] -> false | p :: rest -> Part_plain.is_in_part p w || Sum_laws.in_some_part rest w)} = Sum_laws.in_some_part_def l w
let (reply_laws_said @ total) (q : Asked_form.question) (i : t) (l : Part_plain.part_ list) : {ok : unit | Reply_laws.said q i l === (let a = Question_spec.reply (Asked_form.asked q) in let m = Answer_plain.place_of q i in Plain.gives a 0Z 0Z && Plain.gives a m 0Z && Rule_plain.parts_told a (m + 1Z) l)} = Reply_laws.said_def q i l
let (first_laws_part_from @ total) (i : t) (l : Part_plain.part_ list) (k : t) : {ok : unit | First_laws.part_from i l k === (match l with [] -> i | p :: rest -> if k = 0Z then i else First_laws.part_from (i + 1Z + Rule_plain.rings_wide p) rest (k - 1Z))} = First_laws.part_from_def i l k
let (first_laws_ring_from @ total) (i : t) (p : Part_plain.part_) (j : t) : {ok : unit | First_laws.ring_from i p j === (match p with [] -> i | r :: rest -> if j = 0Z then i else First_laws.ring_from (i + Rule_plain.ring_wide r) rest (j - 1Z))} = First_laws.ring_from_def i p j
let (rule_plain_outlines_told @ total) (fill : t) (a : t option list) (i : t) (l : Land_spec.outline option list) : {ok : unit | Rule_plain.outlines_told fill a i l === (match l with [] -> Plain.size a = i | o :: r -> Rule_plain.outline_told fill a i o && Rule_plain.outlines_told fill a (i + Rule_plain.how_wide fill o) r)} = Rule_plain.outlines_told_def fill a i l
let (rule_plain_some_outside @ total) (l : Land_spec.outline option list) : {ok : unit | Rule_plain.some_outside l === (match l with [] -> false | o :: r -> Rule_plain.some_outside r || (match o with None -> false | Some o -> not (Land_spec.land_fits o)))} = Rule_plain.some_outside_def l
let (rule_plain_things_in @ total) (l : Land_spec.outline option list) : {ok : unit | Rule_plain.things_in l === (match l with [] -> 0Z | o :: r -> Rule_plain.things_in r + (match o with None -> 0Z | Some o -> Land_spec.land_size o))} = Rule_plain.things_in_def l
let (rule_plain_why_refused @ total) (q : Asked_form.question) : {ok : unit | Rule_plain.why_refused q === (if q.Asked_form.fill <> 0Z && q.Asked_form.fill <> 1Z && q.Asked_form.fill <> 2Z then 11Z else if 1_000_000Z < Land_spec.many q.Asked_form.lands || 100_000_000Z < Rule_plain.things_in q.Asked_form.lands then 12Z else if Rule_plain.some_outside q.Asked_form.lands then 13Z else 0Z)} = Rule_plain.why_refused_def q
let (rule_plain_right_for @ total) (q : Asked_form.question) (a : t option list) : {ok : unit | Rule_plain.right_for q a === (let why = Rule_plain.why_refused q in if why <> 0Z then Plain.alone a why else Plain.gives a 0Z 0Z && Rule_plain.outlines_told q.Asked_form.fill a 1Z q.Asked_form.lands)} = Rule_plain.right_for_def q a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Reading.question_in l with Asked_form.Nothing -> Plain.alone a 2Z | Asked_form.Question q -> Rule_plain.right_for q a)} = Rule_plain.right_def l a
let (kept_laws_ring_back @ total) (r : In_shapes__Shape_spec.ring) : {ok : unit | Kept_laws.ring_back r === (match r with [] -> [] | c :: s -> { Area_spec.x = c.In_shapes__Shape_spec.x; y = c.In_shapes__Shape_spec.y } :: Kept_laws.ring_back s)} = Kept_laws.ring_back_def r
let (kept_laws_part_back @ total) (p : In_shapes__Shape_spec.part) : {ok : unit | Kept_laws.part_back p === (match p with [] -> [] | r :: s -> Kept_laws.ring_back r :: Kept_laws.part_back s)} = Kept_laws.part_back_def p
let (kept_laws_shape_back @ total) (o : In_shapes__Shape_spec.outline) : {ok : unit | Kept_laws.shape_back o === (match o with [] -> [] | p :: s -> Kept_laws.part_back p :: Kept_laws.shape_back s)} = Kept_laws.shape_back_def o
let (kept_laws_corners_in @ total) (r : In_shapes__Shape_spec.ring) : {ok : unit | Kept_laws.corners_in r === (match r with [] -> 0Z | _ :: s -> Kept_laws.corners_in s + 1Z)} = Kept_laws.corners_in_def r
let (kept_laws_edges_in @ total) (l : In_shapes__Shape_spec.edge list) : {ok : unit | Kept_laws.edges_in l === (match l with [] -> 0Z | _ :: s -> Kept_laws.edges_in s + 1Z)} = Kept_laws.edges_in_def l
let (refused_laws_rings_of @ total) (p : Land_spec.part) : {ok : unit | Refused_laws.rings_of p === (match p with [] -> 0Z | _ :: s -> Refused_laws.rings_of s + 1Z)} = Refused_laws.rings_of_def p
let (refused_laws_long @ total) (r : Land_spec.ring) : {ok : unit | Refused_laws.long r === (match r with [] -> 0Z | _ :: s -> Refused_laws.long s + 1Z)} = Refused_laws.long_def r
let (refused_laws_corners_of @ total) (p : Land_spec.part) : {ok : unit | Refused_laws.corners_of p === (match p with [] -> 0Z | r :: s -> Refused_laws.corners_of s + Refused_laws.long r)} = Refused_laws.corners_of_def p
let (refused_laws_tally_shape @ total) (o : Land_spec.outline) (k : Refused_laws.tally) : {ok : unit | Refused_laws.tally_shape o k === (match o with [] -> k | p :: s -> Refused_laws.tally_shape s { Refused_laws.outlines = k.Refused_laws.outlines; Refused_laws.parts = k.Refused_laws.parts + 1Z; Refused_laws.rings = k.Refused_laws.rings + Refused_laws.rings_of p; Refused_laws.corners = k.Refused_laws.corners + Refused_laws.corners_of p })} = Refused_laws.tally_shape_def o k
let (refused_laws_tally_all @ total) (l : Land_spec.outline option list) (k : Refused_laws.tally) : {ok : unit | Refused_laws.tally_all l k === (match l with [] -> k | o :: s -> let k = { Refused_laws.outlines = k.Refused_laws.outlines + 1Z; Refused_laws.parts = k.Refused_laws.parts; Refused_laws.rings = k.Refused_laws.rings; Refused_laws.corners = k.Refused_laws.corners } in Refused_laws.tally_all s (match o with None -> k | Some o -> Refused_laws.tally_shape o k))} = Refused_laws.tally_all_def l k
let (refused_laws_tally_of @ total) (q : Asked_form.question) : {ok : unit | Refused_laws.tally_of q === (Refused_laws.tally_all q.Asked_form.lands { Refused_laws.outlines = 0Z; Refused_laws.parts = 0Z; Refused_laws.rings = 0Z; Refused_laws.corners = 0Z })} = Refused_laws.tally_of_def q
let (refused_laws_too_large @ total) (q : Asked_form.question) : {ok : unit | Refused_laws.too_large q === (let k = Refused_laws.tally_of q in 1_000_000Z < k.Refused_laws.outlines || 100_000_000Z < k.Refused_laws.parts + k.Refused_laws.rings + k.Refused_laws.corners)} = Refused_laws.too_large_def q
let (refused_laws_ring_corner @ total) (r : Land_spec.ring) (i : t) : {ok : unit | Refused_laws.ring_corner r i === (match r with [] -> None | c :: s -> if i = 0Z then Some c else Refused_laws.ring_corner s (i - 1Z))} = Refused_laws.ring_corner_def r i
let (refused_laws_part_corner @ total) (p : Land_spec.part) (j : t) (i : t) : {ok : unit | Refused_laws.part_corner p j i === (match p with [] -> None | r :: s -> if j = 0Z then Refused_laws.ring_corner r i else Refused_laws.part_corner s (j - 1Z) i)} = Refused_laws.part_corner_def p j i
let (refused_laws_shape_corner @ total) (o : Land_spec.outline) (k : t) (j : t) (i : t) : {ok : unit | Refused_laws.shape_corner o k j i === (match o with [] -> None | p :: s -> if k = 0Z then Refused_laws.part_corner p j i else Refused_laws.shape_corner s (k - 1Z) j i)} = Refused_laws.shape_corner_def o k j i
let (refused_laws_corner_at @ total) (l : Land_spec.outline option list) (a : Refused_laws.at) : {ok : unit | Refused_laws.corner_at l a === (match l with [] -> None | o :: s -> if a.Refused_laws.o_ = 0Z then (match o with None -> None | Some o -> Refused_laws.shape_corner o a.Refused_laws.p_ a.Refused_laws.r_ a.Refused_laws.c_) else Refused_laws.corner_at s { Refused_laws.o_ = a.Refused_laws.o_ - 1Z; Refused_laws.p_ = a.Refused_laws.p_; Refused_laws.r_ = a.Refused_laws.r_; Refused_laws.c_ = a.Refused_laws.c_ })} = Refused_laws.corner_at_def l a
let (refused_laws_is_off @ total) (c : Area_spec.corner option) : {ok : unit | Refused_laws.is_off c === (match c with None -> false | Some c -> 180_000_000_000_000_000Z < c.Area_spec.x || c.Area_spec.x < -180_000_000_000_000_000Z || 60_000_000_000_000_000Z < c.Area_spec.y || c.Area_spec.y < -60_000_000_000_000_000Z)} = Refused_laws.is_off_def c
let (refused_laws_bad_way @ total) (q : Asked_form.question) : {ok : unit | Refused_laws.bad_way q === (q.Asked_form.fill < 0Z || 2Z < q.Asked_form.fill)} = Refused_laws.bad_way_def q
let (written_laws_by_place @ total) (a : Edge_spec.point) (b : Edge_spec.point) : {ok : unit | Written_laws.by_place a b === (let u = a.Edge_spec.py.Area_spec.n * b.Edge_spec.py.Area_spec.d in let v = b.Edge_spec.py.Area_spec.n * a.Edge_spec.py.Area_spec.d in u < v || (u = v && a.Edge_spec.px.Area_spec.n * b.Edge_spec.px.Area_spec.d <= b.Edge_spec.px.Area_spec.n * a.Edge_spec.px.Area_spec.d))} = Written_laws.by_place_def a b
let (written_laws_at_one_place @ total) (a : Edge_spec.point) (b : Edge_spec.point) : {ok : unit | Written_laws.at_one_place a b === (a.Edge_spec.py.Area_spec.n * b.Edge_spec.py.Area_spec.d = b.Edge_spec.py.Area_spec.n * a.Edge_spec.py.Area_spec.d && a.Edge_spec.px.Area_spec.n * b.Edge_spec.px.Area_spec.d = b.Edge_spec.px.Area_spec.n * a.Edge_spec.px.Area_spec.d)} = Written_laws.at_one_place_def a b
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
(* What condition 4 speaks of: a point at which exactly one edge ends, number [i], and one begins, number [j], for each [fill]. *)
type corner_ = { shape_ : In_shapes__Shape_spec.outline; point : Edge_plain.location; i : t; ends : Edge_spec.arrow; j_ : t; begins : Edge_spec.arrow }
let (met_corner @ total) (fill : In_shapes__Shape_spec.fill) :
    {r : corner_ | let l = Edge_spec.repaired fill r.shape_ in Edge_plain.edge_at l r.i === Some r.ends && Edge_plain.edge_at l r.j_ === Some r.begins && Edge_plain.ends_at r.ends r.point && Edge_plain.begins_at r.begins r.point && Edge_plain.begin_at l r.point = 1Z && Edge_plain.end_at l r.point = 1Z} =
  let o = Square_laws.a_square () in let w = Square_laws.far_corner () in let l = Edge_spec.repaired fill o in ghost_ (Square_laws.one_and_one fill);
  let i = Square_laws.ender l w in let j = Answer_laws.follower l w in
  match Edge_plain.edge_at l i, Edge_plain.edge_at l j with
  | Some a, Some b -> { shape_ = o; point = w; i; ends = a; j_ = j; begins = b }
  | _ -> let z = { Area_spec.n = 0Z; d = 1Z } in let p = { Edge_spec.px = z; py = z } in let a = { Edge_spec.from_ = p; to_ = p } in { shape_ = o; point = w; i; ends = a; j_ = j; begins = a }
(* Two neighbours, number 0 and number 1. *)
let (met_neighbours @ total) (fill : In_shapes__Shape_spec.fill) : {r : two_edges | let l = Edge_spec.repaired fill r.shape in Edge_plain.edge_at l 0Z === Some r.first && Edge_plain.edge_at l 1Z === Some r.next} =
  let r = met_edges fill in let l = Edge_spec.repaired fill r.shape in
  ghost_ (Edge_plain.edge_at_def l 0Z; Edge_plain.edge_at_def l 1Z; Edge_plain.edge_at_def l r.j; match l with [] -> () | _ :: rest -> Edge_plain.edge_at_def rest 0Z; Edge_plain.edge_at_def rest (r.j - 1Z));
  match l with _ :: b :: _ -> { shape = r.shape; first = r.first; j = 1Z; next = b } | _ -> r
(* A question with a corner out of the range, for which 13 is the answer. *)
let (met_off @ total) (fill : {f : t | 0Z <= f && f <= 2Z}) : {q : Asked_form.question | Plain.out (Question_spec.reply (Asked_form.asked q)) 0Z === Some 13Z} =
  let c = { Area_spec.x = 0Z; y = 60_000_000_000_000_001Z } in let r = [ c ] in let p = [ r ] in let o = [ p ] in let lands = [ Some o ] in let q = { Asked_form.fill; lands } in
  ghost_ (let none : Land_spec.ring = [] in let nothing : Land_spec.outline option list = [] in Land_spec.is_place_def c; Land_spec.in__def (-60_000_000_000_000_000Z) c.Area_spec.y 60_000_000_000_000_000Z; Land_spec.ring_fits_def r; Land_spec.part_fits_def p; Land_spec.land_fits_def o;
    Land_spec.many_def none; Land_spec.many_def r; Land_spec.part_size_def []; Land_spec.part_size_def p; Land_spec.land_size_def []; Land_spec.land_size_def o; Land_spec.many_def nothing; Land_spec.many_def lands;
    Rule_plain.things_in_def nothing; Rule_plain.things_in_def lands; Rule_plain.some_outside_def nothing; Rule_plain.some_outside_def lands; Rule_plain.why_refused_def q; Refused_laws.first_value q); q
END
voxc=$native/areas/voxc; strict="-O3 -w +228-222-226 -warn-error +228"; written="contract.ml readers.ml whole.ml words.ml letters.ml premises.ml"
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
"$python" -I -B $native/repaired_outlines/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- rule_plain.ml edge_plain.ml answer_plain.ml part_plain.ml round_spec.ml -- \
  area_spec.ml asked_form.ml edge_spec.ml first_laws.ml in_shapes__Shape_spec.ml kept_laws.ml land_spec.ml plain.ml question_spec.ml refused_laws.ml reply_laws.ml sum_laws.ml text_laws.ml text_spec.ml touch_check.ml whole_laws.ml written_laws.ml -- \
  Question_spec.reply Reading.question_in Land_spec.many Edge_spec.repaired Part_spec.parts_given
# The texts from which lean/translate.py takes the words of the four conditions, and the laws whose form lean/Asked.lean has. They are those for which lean/check.py passed.
while read -r known file; do sum=$(shasum -a 256 "$native/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file that lean/check.py has read has changed, run it again: $file $sum"; exit 1; }; done <<END
e03c7e9c84d4066dea38dbcb070a945e386c57dda91690ab25209cf1ec825b13 repaired_outlines/edge_plain.ml
aa8ad09f8fdde5577a1836213293759f48ed961c2e82c1fc1716bccf01b81b53 repaired_outlines/edge_spec.ml
8a74653582339d2cafa094f8ceb513cc65e5c42f4667f56b6f3151e99d0adc17 repaired_outlines/edge_laws.ml
7c3d40d7224eded23218b9bba018ec0b2396c715d03f4173681c932fa1ddf55f repaired_outlines/order.txt
ee10eb99ec19e8a08d7c7b86e236142a0ae09f5b8f572d06d0e4e3c1c620f13a shapes/shape_spec.ml
3f477aa3dc287ea6886a23a4a8b9cb168495352a39cd037e4004064deb75b8c1 shapes/sort_laws.ml
6837c3b1c5507e2c3fbae6b2447b1abb6a22f64e4e251432877c7a31483ba0b6 overlaps/area_spec.ml
END
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py, runner_test.py and long_lines.py did not run"; finish; }
# What stands in front of text_laws is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for g in $groups; do echo i${g#I}.cmx; done; for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "$(name $m).cmx"; done)); $voxc $strict "${cmx[@]}" run.ml -o repaired_outlines
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test long_lines; do "$python" -I -B -X pycache_prefix=$out/none $native/repaired_outlines/$t.py $out; done
if [ -e $native/repaired_outlines/against_reference.py ] && [ -d $native/../reference/repaired_outlines ]; then "$python" -I -B -X pycache_prefix=$out/none $native/repaired_outlines/against_reference.py 4 100 400
else echo "against_reference.py did not run: the folder reference/repaired_outlines is not here"; fi
finish
