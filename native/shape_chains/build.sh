#!/bin/bash -p
# Checks everything, links the program to native/build/shape_chains/shape_chains, and tests it. order.txt has the files in their order: vox/ is the array library of
# Vox, a name with another folder in front is that file of native/, and the others are in this folder. With In_places: in front a file is compiled as
# in_places__Name.ml, so that files with one name in two folders are in one program. The files themselves are not changed.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/shape_chains; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec ground/ground_spec overlaps/area_spec near/number_spec watershed_texts/word_spec watershed_texts/cell_spec land_spec In_shapes:shapes/shape_spec In_shapes:shapes/cell_spec In_shapes:shapes/map_spec In_zones:zones/zone_spec In_zones:zones/outline_spec In_zones:zones/zone In_places:outline/outline_spec In_places:places/bytes_spec In_places:places/form_spec In_places:places/shape_spec In_places:places/region_spec In_places:places/site_spec In_places:places/shape_laws In_places:places/shape_code In_places:places/region_laws In_places:places/region_code In_places:places/name_spec In_places:places/refusal_spec In_places:places/seen_code In_places:places/site_code areas_spec handed villages_spec asked_form reading quick_area areas_code question_spec villages_code index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program In_places:places/shapes_plain In_places:places/site_plain In_places:places/plain_shapes In_places:places/plain_regions In_places:places/site_laws watershed_texts/plain land_plain areas_plain land_laws areas_laws step_laws villages_plain centre_laws villages_laws below_laws answer_plain answer_laws kept_plain kept_laws choice_laws rule_plain rule_laws watershed_texts/place_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws"
[ "$(tr '\n' ' ' < shape_chains/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
capital() { printf '%s%s' "$(printf %s "${1:0:1}" | tr a-z A-Z)" "${1:1}"; }
# The name under which a line of order.txt is compiled, and its file.
name() { local m=${1##*/}; case $1 in In_*:*) m=${1%%:*}; m=i${m#I}__$(capital "${1##*/}") ;; esac; echo "$m"; }
place() { local m=${1#In_*:}; case $m in vox/*) echo "$vox/verification/library/${m#vox/}.ml" ;; */*) echo "$m.ml" ;; *) echo "shape_chains/$m.ml" ;; esac; }
groups=$(echo $files | tr ' ' '\n' | sed -n 's/^\(In_[a-z_]*\):.*/\1/p' | sort -u)
# trusted.py, marks.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py and glue.py do not run
# here, and are held in the same way.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
c945cc1f8449dd6c1d888edaf1a5961e579ea88381cc99717c92531272e88541 shape_chains/marks.py
8d81c94659c8ffa097f9cb3326781b810650d1af7cf862cb1ec347490842724e shape_chains/model.py
f3737b2f47bb9bc3d08a76c2b35949de97e9d87e8e621c662239e4becaf88157 shape_chains/examples.py
afd7b866b7c402431b21b8b1286a77bb4686313044384e1eeff2376c74ca977b shape_chains/effects.py
44ac9256163641f0a237cac93e9695ea6f82b49ea0187a54bfee595b2b53a4f8 shape_chains/runner_test.py
ce2513140ead688a11fc4c3fb051ec9c41794ce14806ea208d1e870c8333db6e shape_chains/long_lines.py
9335c69e10f1e0b12de98aa32d35db76265987be52cdcf2b78860d40abba8e47 shape_chains/breaks.py
9ba22d3c44ddde4185f0bd761f91fc510e9e982030b497eb0feb4deec73a0950 shape_chains/glue.py
76f5c23ac01f2a2dbf6f383c91bceabfa27a84439781882d0af8ccf9eac39793 shape_chains/glue.txt
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/shape_chains/'; for m in $files; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo "^native/$m\\.ml:" ;; esac; done)
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: a file that is not in this list could stand for another one, as a compiled file does for the source of a test.
known=$(for m in $files run; do case $m in (*/*) ;; (*) echo $m.ml ;; esac; done; for m in against_reference breaks effects examples glue long_lines marks model runner_test; do echo $m.py; done; for m in order.txt glue.txt build.sh README.md PREFIX.md __pycache__; do echo $m; done)
strange=$(ls -A shape_chains | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in shape_chains areas trusted.py $(for m in $files run; do m=${m#In_*:}; case $m in (vox/*) ;; (*/*) echo ${m%/*} $m.ml ;; (*) echo shape_chains/$m.ml ;; esac; done | tr ' ' '\n' | sort -u) shape_chains/{marks,model,examples,effects,runner_test,long_lines,breaks,glue}.py shape_chains/{order,glue}.txt; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In the files of the proof each name is that of one thing. No file has the name of a module of the compiler or of another file, and none of this folder has a module,
# opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
library=$("$VOX" -where)
twice=$(for m in $files $groups run contract words older letters premises; do name $m; done | tr A-Z a-z | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
for m in $files $groups run contract words older letters premises; do
  b=$(name $m); [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $files run; do case $m in */*) continue ;; esac; f=shape_chains/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. The files of other folders are used as they are there. These
# are the checksums of the texts that were read, and each file of another folder in the list has to have one.
held=
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file has changed: $file $sum"; exit 1; }; held="$held $file "; done <<END
200f6b9002cd2a820123dcb2e49e7bc157da234f68040b9521cf6b39d39795c0 shape_chains/run.ml
b3276140516589ef1587a20af427d4a0cc839f7d244d8ecb93dfaacf74be454f ground/ground_spec.ml
d3fd0527eab516c9e6ede17a3197bc76941e85190dff86f2e306c5cd082a16e4 near/number_spec.ml
c010f6122954f1b7e3a01c58e20d1c197f858a194825090512029aef150c7149 outline/outline_spec.ml
6837c3b1c5507e2c3fbae6b2447b1abb6a22f64e4e251432877c7a31483ba0b6 overlaps/area_spec.ml
4bab6f89b9fcfe673e3975381eb68f14dd2c05d3d69b742842b24a4b1adb7255 places/bytes_spec.ml
a21e8daf6c78ee185edbf2ec4825a3dfebbda19910649dd259c99e825026a271 places/form_spec.ml
ca2b12354759daa223efedbbb95576fba91b6dab68d913052c53d014356f1d97 places/name_spec.ml
928104d99442005a8bf6d76703195f4bbea38203d04b0a2ea92018e3b7748f00 places/plain_regions.ml
786df18ccd50e4252cec466e75c7588af65c585a73646d8591025f16c7153ec2 places/plain_shapes.ml
d9ad21f39e7f528b5bdfbc38f653d93ef4e6fbc53da91d725c09ea473513711d places/refusal_spec.ml
e198d0cbcbd096616a742d5c5d9a2469311764ad564f764c0a0ff39d394f0834 places/region_code.ml
830667ddce7d9f8a72637b2fbc3d55272bb1f47e46238922282950e511ddbd6f places/region_laws.ml
44b7b66ac3b15913fb638212e614cc5f1de09885f415e01da4014fac0ea7e6cd places/region_spec.ml
8cea98dc8c8eb0a18b9ae44501cc8a7a6575b6198714b6399750766f782103b5 places/seen_code.ml
2f7ab7b328452e34b9272b721dcb1da83febf5e35e43bc1ad753efa553c67875 places/shape_code.ml
47bc3d247dccdc043a441e393b558eb69be1798f70b0a8d81268266cb0f190c3 places/shape_laws.ml
73ce9e84f4ab6c2222e01db0646daab0641a6dbd63db8a8f802c0b23c93f5bc7 places/shape_spec.ml
8f1ce5bfa10602044d1fc71fa51c08005b9c75fe57cc647dcdb5c6ab174b2670 places/shapes_plain.ml
a451625451bb1bddf51aed35ee4474a0cdddac63dd3a3f0e240dae8bbe9b8c56 places/site_code.ml
19a946c1558943acad952dd84aaeb0a332dce740c4d34497d06caf7008d7732c places/site_laws.ml
ad195d04ac5dc602f6333acfd4888a173ef66e289dcdf7b26368a58a85da94ed places/site_plain.ml
c9cbea0e96ca26531d9dfdd665698f8e1c6ee3c11dda67b9f12cb0090d6f43c1 places/site_spec.ml
30c0c87b802b4e56b4fbdb45ef957d0cdb834771cad3704321d31be1756e5ce1 shapes/cell_spec.ml
fb6d122652a0e93fa3a1d451bf509714730054a0c9ef791edbbae412683a568b shapes/map_spec.ml
ee10eb99ec19e8a08d7c7b86e236142a0ae09f5b8f572d06d0e4e3c1c620f13a shapes/shape_spec.ml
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
6ca12d89c75e48a6d99ab7d5c634781937cfe348260a54e115171d63fd519875 zones/outline_spec.ml
a966c49817f82aeae23810fb1ecff436cff5ca1aa893ca6560c3f2e811d6e4b9 zones/real_spec.ml
29bfe082709f293a0bf68a594a0436fc806f3699bd708444103c2be6e08efbc8 zones/walk_spec.ml
b1dfe8fd7ae5427529345e1e1e451e91f8a75c5241dae9b9aa5286bcfb455974 zones/zone.ml
001b629a538348b1f3c7ec3ca4f8782cfd6ad2041aed7a8a0a11a5b9217662e7 zones/zone_spec.ml
END
for m in $files; do m=${m#In_*:}; case $m in vox/*) ;; */*) case $held in *" $m.ml "*) ;; *) echo "no checksum for $m.ml"; exit 1 ;; esac ;; esac; done
# The second program by another author is compared by against_reference.py, at the end. It may be here with the one text that was read, whose
# checksum stands behind [reference=], and with no other.
reference=5fec6b5749e5d5c04c4d003f488a0bb4e294b6e13dbae9bcdc3672e7c904fbb6
if [ -e shape_chains/against_reference.py ] || [ -L shape_chains/against_reference.py ]; then
  sum=$(shasum -a 256 shape_chains/against_reference.py | cut -d ' ' -f 1); [ -n "$reference" ] && [ ! -L shape_chains/against_reference.py ] && [ "$sum" = "$reference" ] || { echo "against_reference.py is another one: $sum"; exit 1; }; fi
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files.
arrays=$(for m in $files; do case $m in (vox/*) cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml ;; esac; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program gives, one after the
# other until there is none, are those of the definition; each is right by the second statement for the line of the input in its place, from the numbers of the
# question to its figures; no other lines are; and an input can be cut into lines, and a line into words, in this way only.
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
let (sheds_of @ total) (source : Bigint.t) (least : Bigint.t) (lands : Area_spec.corner list list list option list) (stored : Bigint.t option list) : Land_spec.sheds = { Land_spec.source; least; lands; stored }
let (shed_of @ total) (number : Bigint.t) (land_ : Area_spec.corner list list list) : Land_spec.shed = { Land_spec.number; land_ }
let (village_of @ total) (pick : Bigint.t) (among : Bigint.t) (sheds : Land_spec.shed list) (homes : Area_spec.corner option list) (wells : Area_spec.corner option list) : Land_spec.village = { Land_spec.pick; among; sheds; homes; wells }
let (question_of @ total) (s : Land_spec.sheds) (v : Land_spec.village) (first : bool) : Asked_form.question = if first then Asked_form.Areas s else Asked_form.Villages v
let (question_is @ total) (q : Asked_form.question) : bool = match q with Asked_form.Areas _ | Asked_form.Villages _ -> true
(* How many things a list has. *)
let (many_is @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> {u : unit | Land_spec.many l === (match l with [] -> 0Z | _ :: r -> Bigint.( + ) 1Z (Land_spec.many r))} = fun l -> Land_spec.many_def l
(* The format: the line of a question is read as this question, and a line in which a question is read is the line of it. *)
let (written_is_read @ total) (q : Asked_form.question) : {u : unit | Reading.question_in (Asked_form.asked q) === Asked_form.Question q} = Reading.question_back q
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Reading.question_in l with Asked_form.Question q -> l === Asked_form.asked q | Asked_form.Nothing -> true} = Reading.line_is_asked l
(* What is given for a question is right for it, from its own numbers to its figures, and nothing else is. *)
let (right_for_it @ total) (q : Asked_form.question) : {u : unit | Rule_plain.right_for q (Question_spec.reply (Asked_form.asked q))} =
  Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Rule_laws.question_right q (Question_spec.answered q)
let (no_other_for_it @ total) (q : Asked_form.question) (a : {a : Bigint.t option list | Rule_plain.right_for q a}) : {u : unit | a === Question_spec.reply (Asked_form.asked q)} =
  Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Rule_laws.question_right q a
(* With areas that are whole numbers the reasons and areas of section 2 are those of the finished native/shapes, for each source and each list. *)
let (the_finished_step @ total) (source : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 2Z}) (column : bool) (limit : Bigint.t) (l : {l : Area_spec.fraction option list | Step_laws.are_whole l}) (s : Bigint.t option list) :
    {u : unit | Areas_spec.verdicts_out (Areas_spec.judged_all source column limit l s) === Step_laws.shapes_out (In_shapes__Map_spec.judged_all (Step_laws.source_of source) column limit (Step_laws.all_whole l s))} = Step_laws.same_step source column limit l s
(* The number of the machine that native/places gets is the number of the question, for each corner and each number in range. *)
let (no_number_changes @ total) (c : {c : Area_spec.corner | not (Land_plain.is_far c)}) (v : {v : Bigint.t | Bigint.( <= ) 1Z v && Bigint.( <= ) v 1_000_000_000Z}) :
    {u : unit | let d = Handed.corner_of c in Bigint.of_int d.In_places__Form_spec.x === c.Area_spec.x && Bigint.of_int d.In_places__Form_spec.y === c.Area_spec.y && Bigint.of_int (Handed.small v) === v} = Villages_laws.same_corner c; Villages_laws.same_number v
(* The point is on the segment when it turns neither to the left nor to the right and is between the ends, and two segments cross when each has its ends on both sides of the other. ../near/lean proves what the two say of points. *)
let (on_and_crossing @ total) (px : Bigint.t) (py : Bigint.t) (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by_ : Bigint.t) (cx : Bigint.t) (cy : Bigint.t) : {u : unit | let o (x : Bigint.t) (y : Bigint.t) (x1 : Bigint.t) (y1 : Bigint.t) (x2 : Bigint.t) (y2 : Bigint.t) : Bigint.t =
      Bigint.sub (Bigint.mul (Bigint.sub x2 x1) (Bigint.sub y y1)) (Bigint.mul (Bigint.sub y2 y1) (Bigint.sub x x1)) in let mid (a : Bigint.t) (v : Bigint.t) (b : Bigint.t) : bool = (Bigint.( <= ) a v && Bigint.( <= ) v b) || (Bigint.( <= ) b v && Bigint.( <= ) v a) in
    let sides (r : Bigint.t) (s : Bigint.t) : bool = (Bigint.( < ) r 0Z && Bigint.( < ) 0Z s) || (Bigint.( < ) s 0Z && Bigint.( < ) 0Z r) in
    Number_spec.on_side px py ax ay bx by_ = (o px py ax ay bx by_ = 0Z && mid ax px bx && mid ay py by_)
    && Number_spec.crossing px py cx cy ax ay bx by_ = (sides (o px py ax ay bx by_) (o cx cy ax ay bx by_) && sides (o ax ay px py cx cy) (o bx by_ px py cx cy))} =
  Number_spec.on_side_def px py ax ay bx by_; Number_spec.between_def ax px bx; Number_spec.between_def ay py by_; Number_spec.crossing_def px py cx cy ax ay bx by_; let t = Number_spec.turn_def in t px py ax ay bx by_; t cx cy ax ay bx by_; t ax ay px py cx cy; t bx by_ px py cx cy;
  Number_spec.opposite_def (Number_spec.turn px py ax ay bx by_) (Number_spec.turn cx cy ax ay bx by_); Number_spec.opposite_def (Number_spec.turn ax ay px py cx cy) (Number_spec.turn bx by_ px py cx cy)
(* A larger limit adds no watershed: one that remains in the answer to the question with the larger limit remains in the answer to the question itself. *)
let (none_added @ total) (q : Land_spec.sheds) (more : {m : Bigint.t | Bigint.( <= ) q.Land_spec.least m}) (i : Bigint.t) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Areas q)), Question_spec.reply (Asked_form.asked (Asked_form.Areas (Answer_plain.with_least q more))) with
      | Some n :: a, Some m :: b -> n <> 0Z || m <> 0Z || not (Answer_plain.says_remains i b) || Answer_plain.says_remains i a | _ -> false} =
  let p = Asked_form.Areas (Answer_plain.with_least q more) in let q_ = Asked_form.Areas q in Reading.question_back p; Reading.question_back q_; Question_spec.reply_def (Asked_form.asked p); Question_spec.reply_def (Asked_form.asked q_);
  Question_spec.answered_def p; Question_spec.answered_def q_; Question_spec.answer_def p; Question_spec.answer_def q_; Cell_spec.refuse_def (Question_spec.refusal p); Cell_spec.refuse_def (Question_spec.refusal q_); Answer_laws.none_added q more i
(* Where all watersheds are looked at, a settlement and a well with one place in the question have one state and one number in the answer, with each [pick]. *)
let (one_place @ total) (q : {q : Land_spec.village | q.Land_spec.among = 1Z}) (i : Bigint.t) (j : Bigint.t) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Villages q)), Answer_plain.position_at i q.Land_spec.homes, Answer_plain.position_at j q.Land_spec.wells with
      | Some n :: a, Some p, Some w -> n <> 0Z || not (p === w) || (Answer_plain.pair_at i a === Answer_plain.pair_at j (Answer_plain.of_wells q a) && not (Answer_plain.pair_at i a === None)) | [], _, _ -> false | _ -> true} =
  let q_ = Asked_form.Villages q in Reading.question_back q_; Question_spec.reply_def (Asked_form.asked q_); Question_spec.answered_def q_; Question_spec.answer_def q_; Cell_spec.refuse_def (Question_spec.refusal q_); Answer_laws.one_place q i j
(* Where the chosen are looked at, a well in state 1 has the number of a watershed that stands beside the state 1 of a settlement. *)
let (well_chosen @ total) (q : {q : Land_spec.village | q.Land_spec.among = 0Z}) (j : Bigint.t) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Villages q)), Answer_plain.position_at j q.Land_spec.wells with
      | Some k :: a, Some _ -> k <> 0Z || (match Answer_plain.pair_at j (Answer_plain.of_wells q a) with None -> false
        | Some (s, n) -> not (s === Some 1Z) || (n === Some (Bigint.of_int (Villages_plain.machine n)) && Villages_plain.is_chosen (Villages_plain.machine n) (Land_spec.many q.Land_spec.homes) a)) | [], _ -> false | _ -> true} =
  let q_ = Asked_form.Villages q in Reading.question_back q_; Question_spec.reply_def (Asked_form.asked q_); Question_spec.answered_def q_; Question_spec.answer_def q_; Question_spec.refusal_def q_; Cell_spec.refuse_def (Question_spec.refusal q_);
  if Question_spec.refusal q_ = 0Z then Answer_laws.well_chosen q j else ()
(* The number below the line of an area is above 0. So the area is handed on as native/overlaps gives it, but for one below 0, and Lean proves there that there is none. *)
let (as_it_is @ total) (o : Land_spec.outline) :
    {u : unit | let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z o in Bigint.( < ) 0Z f.Area_spec.d && (Bigint.( < ) f.Area_spec.n 0Z || Areas_spec.drawn_area (Some o) === Some f)} = Answer_laws.as_it_is o
(* A question of section 3 is handed to native/places whole: the lines have the number, parts, rings and corners of the watersheds, each in its place, and each position is there. *)
let (all_is_kept @ total) (q : {q : Land_spec.village | not (Villages_plain.out_of_reach q)}) :
    {u : unit | Kept_plain.same_lines q.Land_spec.sheds (Handed.lines_of q.Land_spec.sheds) && Kept_plain.places_kept q.Land_spec.homes && Kept_plain.places_kept q.Land_spec.wells} =
  Villages_plain.out_of_reach_def q; Kept_laws.lines_kept q.Land_spec.sheds; Kept_laws.places_are_kept q.Land_spec.homes; Kept_laws.places_are_kept q.Land_spec.wells
(* Which of several watersheds a settlement gets, and with [among] = 1 a well. [w] is the number of any watershed. State 2: it does not hold the place. State 1 and a number v: v holds
   the place, and when w does too, v is the smaller number for [largest], and for [first] no line of w comes in front of all lines of v. *)
let (which_one @ total) (q : {q : Land_spec.village | Bigint.( <= ) 0Z q.Land_spec.pick && Bigint.( <= ) q.Land_spec.pick 1Z}) (is_well : {b : bool | not b || q.Land_spec.among = 1Z}) (i : Bigint.t) (w : {w : int | 1 <= w && In_places__Site_plain.some_line w (Handed.lines_of q.Land_spec.sheds)}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Villages q)) with [] -> false | None :: _ -> false | Some k :: a -> k <> 0Z ||
      (match Answer_plain.position_at i (if is_well then q.Land_spec.wells else q.Land_spec.homes), Answer_plain.pair_at i (if is_well then Answer_plain.of_wells q a else a) with
      | Some (Some c), Some (s, n) ->
        let p = Handed.corner_of c in let l = Handed.lines_of q.Land_spec.sheds in let v = Villages_plain.machine n in
        let holds (v : int) : bool = if q.Land_spec.pick = 1Z then In_places__Shapes_plain.point_touching p (In_places__Shapes_plain.land_of v l) else In_places__Shapes_plain.is_in p (In_places__Shapes_plain.land_of v l) in
        (s === Some 2Z && not (holds w)) || (s === Some 1Z && In_places__Site_plain.some_line v l && holds v && (not (holds w) || w = v || (if q.Land_spec.pick = 1Z then not (In_places__Site_plain.earlier w v l) else v < w)))
      | Some (Some _), None -> false | _ -> true)} =
  let q_ = Asked_form.Villages q in Reading.question_back q_; Question_spec.reply_def (Asked_form.asked q_); Question_spec.answered_def q_; Question_spec.answer_def q_; Question_spec.refusal_def q_; Cell_spec.refuse_def (Question_spec.refusal q_);
  if Question_spec.refusal q_ = 0Z then begin
    let a = Villages_spec.villages_answer q in if is_well then Choice_laws.well_found q i else Choice_laws.settlement_found q i; Handed.small_def q.Land_spec.pick; let l = Handed.lines_of q.Land_spec.sheds in
    match Answer_plain.position_at i (if is_well then q.Land_spec.wells else q.Land_spec.homes), Answer_plain.pair_at i (if is_well then Answer_plain.of_wells q a else a) with
    | Some (Some c), Some (s, n) -> Handed.place_of_def (Some c); Choice_laws.holder (Handed.small q.Land_spec.pick) (Handed.corner_of c) l s n w
    | _ -> () end
  else ()
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the order of the refusals and the numbers of a degree are here.
# So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. The format, handed.ml and the words of the
# laws above have theirs too. older.ml has the words of native/places that are used, where nothing is opened.
cat > $out/words.ml <<'END'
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
let (land_spec_put_corners @ total) (r : Land_spec.ring) (l : Word_spec.word list) : {ok : unit | Land_spec.put_corners r l === (match r with [] -> l | c :: s -> Word_spec.Word (Some c.Area_spec.x) :: Word_spec.Word (Some c.Area_spec.y) :: Land_spec.put_corners s l)} = Land_spec.put_corners_def r l
let (land_spec_put_rings @ total) (p : Land_spec.part) (l : Word_spec.word list) : {ok : unit | Land_spec.put_rings p l === (match p with [] -> l | r :: s -> Word_spec.Word (Some (Land_spec.many r)) :: Land_spec.put_corners r (Land_spec.put_rings s l))} = Land_spec.put_rings_def p l
let (land_spec_put_parts @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_parts o l === (match o with [] -> l | p :: s -> Word_spec.Word (Some (Land_spec.many p)) :: Land_spec.put_rings p (Land_spec.put_parts s l))} = Land_spec.put_parts_def o l
let (land_spec_put_outline @ total) (o : Land_spec.outline) (l : Word_spec.word list) : {ok : unit | Land_spec.put_outline o l === (Word_spec.Word (Some (Land_spec.many o)) :: Land_spec.put_parts o l)} = Land_spec.put_outline_def o l
let (land_spec_put_land @ total) (o : Land_spec.outline option) (l : Word_spec.word list) : {ok : unit | Land_spec.put_land o l === (match o with None -> Word_spec.Word None :: l | Some o -> Land_spec.put_outline o l)} = Land_spec.put_land_def o l
let (land_spec_put_place @ total) (p : Area_spec.corner option) (l : Word_spec.word list) : {ok : unit | Land_spec.put_place p l === (match p with None -> Word_spec.Word None :: l | Some c -> Word_spec.Word (Some c.Area_spec.x) :: Word_spec.Word (Some c.Area_spec.y) :: l)} = Land_spec.put_place_def p l
let (land_spec_part_size @ total) (p : Land_spec.part) : {ok : unit | Land_spec.part_size p === (match p with [] -> 0Z | r :: s -> 1Z + Land_spec.many r + Land_spec.part_size s)} = Land_spec.part_size_def p
let (land_spec_land_size @ total) (o : Land_spec.outline) : {ok : unit | Land_spec.land_size o === (match o with [] -> 0Z | p :: s -> 1Z + Land_spec.part_size p + Land_spec.land_size s)} = Land_spec.land_size_def o
let (land_spec_in_ @ total) (low : t) (v : t) (high : t) : {ok : unit | Land_spec.in_ low v high === (low <= v && v <= high)} = Land_spec.in__def low v high
let (land_spec_is_place @ total) (c : Area_spec.corner) : {ok : unit | Land_spec.is_place c === (Land_spec.in_ (-180_000_000_000_000_000Z) c.Area_spec.x 180_000_000_000_000_000Z && Land_spec.in_ (-60_000_000_000_000_000Z) c.Area_spec.y 60_000_000_000_000_000Z)} = Land_spec.is_place_def c
let (land_spec_ring_fits @ total) (r : Land_spec.ring) : {ok : unit | Land_spec.ring_fits r === (match r with [] -> true | c :: s -> Land_spec.is_place c && Land_spec.ring_fits s)} = Land_spec.ring_fits_def r
let (land_spec_part_fits @ total) (p : Land_spec.part) : {ok : unit | Land_spec.part_fits p === (match p with [] -> true | r :: s -> Land_spec.ring_fits r && Land_spec.part_fits s)} = Land_spec.part_fits_def p
let (land_spec_land_fits @ total) (o : Land_spec.outline) : {ok : unit | Land_spec.land_fits o === (match o with [] -> true | p :: s -> Land_spec.part_fits p && Land_spec.land_fits s)} = Land_spec.land_fits_def o
let (land_spec_is_area @ total) (v : t option) : {ok : unit | Land_spec.is_area v === (match v with None -> true | Some v -> Land_spec.in_ 0Z v 100_000_000_000_000_000Z)} = Land_spec.is_area_def v
let (asked_form_put_lands @ total) (n : Land_spec.outline option list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_lands n l === (match n with [] -> l | o :: r -> Land_spec.put_land o (Asked_form.put_lands r l))} = Asked_form.put_lands_def n l
let (asked_form_put_values @ total) (n : t option list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_values n l === (match n with [] -> l | v :: r -> Word_spec.Word v :: Asked_form.put_values r l)} = Asked_form.put_values_def n l
let (asked_form_put_sheds @ total) (n : Land_spec.shed list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_sheds n l === (match n with [] -> l | w :: r -> Word_spec.Word (Some w.Land_spec.number) :: Land_spec.put_outline w.Land_spec.land_ (Asked_form.put_sheds r l))} = Asked_form.put_sheds_def n l
let (asked_form_put_places @ total) (n : Area_spec.corner option list) (l : Word_spec.word list) : {ok : unit | Asked_form.put_places n l === (match n with [] -> l | p :: r -> Land_spec.put_place p (Asked_form.put_places r l))} = Asked_form.put_places_def n l
let (asked_form_asked @ total) (q : Asked_form.question) : {ok : unit | Asked_form.asked q === (match q with | Asked_form.Areas s -> Word_spec.Word (Some 2Z) :: Word_spec.Word (Some s.Land_spec.source) :: Word_spec.Word (Some s.Land_spec.least) :: Word_spec.Word (Some (Land_spec.many s.Land_spec.lands)) :: Asked_form.put_lands s.Land_spec.lands (Word_spec.Word (Some (Land_spec.many s.Land_spec.stored)) :: Asked_form.put_values s.Land_spec.stored []) | Asked_form.Villages v -> Word_spec.Word (Some 3Z) :: Word_spec.Word (Some v.Land_spec.pick) :: Word_spec.Word (Some v.Land_spec.among) :: Word_spec.Word (Some (Land_spec.many v.Land_spec.sheds)) :: Asked_form.put_sheds v.Land_spec.sheds (Word_spec.Word (Some (Land_spec.many v.Land_spec.homes)) :: Asked_form.put_places v.Land_spec.homes (Word_spec.Word (Some (Land_spec.many v.Land_spec.wells)) :: Asked_form.put_places v.Land_spec.wells [])))} = Asked_form.asked_def q
let (handed_small @ total) (v : t) : {ok : unit | Handed.small v === (match to_int_opt v with Some n -> n | None -> 0)} = Handed.small_def v
let (handed_corner_of @ total) (c : Area_spec.corner) : {ok : unit | Handed.corner_of c === ({ In_places__Form_spec.x = Handed.small c.Area_spec.x; y = Handed.small c.Area_spec.y })} = Handed.corner_of_def c
let (handed_ring_of @ total) (r : Land_spec.ring) : {ok : unit | Handed.ring_of r === (match r with [] -> [] | c :: s -> Handed.corner_of c :: Handed.ring_of s)} = Handed.ring_of_def r
let (handed_part_of @ total) (p : Land_spec.part) : {ok : unit | Handed.part_of p === (match p with [] -> [] | r :: s -> Handed.ring_of r :: Handed.part_of s)} = Handed.part_of_def p
let (handed_land_of @ total) (o : Land_spec.outline) : {ok : unit | Handed.land_of o === (match o with [] -> [] | p :: s -> Handed.part_of p :: Handed.land_of s)} = Handed.land_of_def o
let (handed_lines_of @ total) (l : Land_spec.shed list) : {ok : unit | Handed.lines_of l === (match l with [] -> [] | w :: r -> { In_places__Form_spec.number = Some (Handed.small w.Land_spec.number); rows = []; place = In_places__Form_spec.Shape (Handed.land_of w.Land_spec.land_) } :: Handed.lines_of r)} = Handed.lines_of_def l
let (handed_place_of @ total) (p : Area_spec.corner option) : {ok : unit | Handed.place_of p === (match p with None -> In_places__Form_spec.Nowhere | Some c -> In_places__Form_spec.At (Handed.corner_of c))} = Handed.place_of_def p
let (land_plain_corners_of @ total) (r : Land_spec.ring) : {ok : unit | Land_plain.corners_of r === (match r with [] -> 0Z | _ :: s -> Land_plain.corners_of s + 1Z)} = Land_plain.corners_of_def r
let (land_plain_things_of_part @ total) (p : Land_spec.part) : {ok : unit | Land_plain.things_of_part p === (match p with [] -> 1Z | r :: s -> Land_plain.things_of_part s + 1Z + Land_plain.corners_of r)} = Land_plain.things_of_part_def p
let (land_plain_things_of @ total) (o : Land_spec.outline) : {ok : unit | Land_plain.things_of o === (match o with [] -> 0Z | p :: s -> Land_plain.things_of s + Land_plain.things_of_part p)} = Land_plain.things_of_def o
let (land_plain_is_far @ total) (c : Area_spec.corner) : {ok : unit | Land_plain.is_far c === (let x = c.Area_spec.x in let y = c.Area_spec.y in 180_000_000_000_000_000Z < x || x < -180_000_000_000_000_000Z || 60_000_000_000_000_000Z < y || y < -60_000_000_000_000_000Z)} = Land_plain.is_far_def c
let (land_plain_ring_far @ total) (r : Land_spec.ring) : {ok : unit | Land_plain.ring_far r === (match r with [] -> false | c :: s -> Land_plain.ring_far s || Land_plain.is_far c)} = Land_plain.ring_far_def r
let (land_plain_part_far @ total) (p : Land_spec.part) : {ok : unit | Land_plain.part_far p === (match p with [] -> false | r :: s -> Land_plain.part_far s || Land_plain.ring_far r)} = Land_plain.part_far_def p
let (land_plain_some_far @ total) (o : Land_spec.outline) : {ok : unit | Land_plain.some_far o === (match o with [] -> false | p :: s -> Land_plain.some_far s || Land_plain.part_far p)} = Land_plain.some_far_def o
let (areas_plain_hundredth @ total) (u : unit) : {ok : unit | Areas_plain.hundredth () === (10_000_000_000_000Z)} = Areas_plain.hundredth_def ()
let (areas_plain_sound @ total) (f : Area_spec.fraction) : {ok : unit | Areas_plain.sound f === (if f.Area_spec.d <= 0Z || f.Area_spec.n < 0Z then { Area_spec.n = 0Z; d = 1Z } else f)} = Areas_plain.sound_def f
let (areas_plain_ground @ total) (o : Land_spec.outline) : {ok : unit | Areas_plain.ground o === (Areas_plain.sound (Area_spec.area Area_spec.Steps (Areas_plain.hundredth ()) o))} = Areas_plain.ground_def o
let (areas_plain_has_ground @ total) (o : Land_spec.outline option) : {ok : unit | Areas_plain.has_ground o === (match o with None -> false | Some o -> 1Z <= (Areas_plain.ground o).Area_spec.n)} = Areas_plain.has_ground_def o
let (areas_plain_is_known @ total) (v : t option) : {ok : unit | Areas_plain.is_known v === (match v with None -> false | Some _ -> true)} = Areas_plain.is_known_def v
let (areas_plain_some_column @ total) (l : Land_spec.outline option list) (s : t option list) : {ok : unit | Areas_plain.some_column l s === (match l with [] -> false | o :: l -> (match s with [] -> false | v :: s -> Areas_plain.some_column l s || (Areas_plain.has_ground o && Areas_plain.is_known v)))} = Areas_plain.some_column_def l s
let (areas_plain_by_stored @ total) (q : Land_spec.sheds) (v : t option) : {ok : unit | Areas_plain.by_stored q v === (if q.Land_spec.source = 0Z then Areas_plain.some_column q.Land_spec.lands q.Land_spec.stored else if q.Land_spec.source = 1Z then Areas_plain.is_known v else false)} = Areas_plain.by_stored_def q v
let (areas_plain_reason_of @ total) (q : Land_spec.sheds) (o : Land_spec.outline option) (v : t option) : {ok : unit | Areas_plain.reason_of q o v === (match o with | None -> 1Z | Some o -> let f = Areas_plain.ground o in if f.Area_spec.n < 1Z then 2Z else if Areas_plain.by_stored q v then (match v with None -> 3Z | Some v -> if q.Land_spec.least < v then 0Z else 4Z) else if q.Land_spec.least * f.Area_spec.d < f.Area_spec.n then 0Z else 4Z)} = Areas_plain.reason_of_def q o v
let (areas_plain_area_told @ total) (q : Land_spec.sheds) (o : Land_spec.outline option) (v : t option) (a : t option) : {ok : unit | Areas_plain.area_told q o v a === (match a with | None -> let r = Areas_plain.reason_of q o v in 1Z <= r && r <= 3Z | Some w -> let r = Areas_plain.reason_of q o v in (r = 0Z || r = 4Z) && (match o with None -> false | Some o -> if Areas_plain.by_stored q v then (match v with None -> false | Some v -> w = v) else let f = Areas_plain.ground o in Plain.is_nearest f.Area_spec.n f.Area_spec.d w))} = Areas_plain.area_told_def q o v a
let (areas_plain_pairs_told @ total) (q : Land_spec.sheds) (l : Land_spec.outline option list) (s : t option list) (a : t option list) : {ok : unit | Areas_plain.pairs_told q l s a === (match l with | [] -> (match a with [] -> true | _ :: _ -> false) | o :: l -> (match s with [] -> false | v :: s -> (match a with [] -> false | r :: a -> (match a with [] -> false | w :: a -> (match r with None -> false | Some r -> r = Areas_plain.reason_of q o v) && Areas_plain.area_told q o v w && Areas_plain.pairs_told q l s a))))} = Areas_plain.pairs_told_def q l s a
let (areas_plain_numbers_told @ total) (q : Land_spec.sheds) (i : t) (l : Land_spec.outline option list) (s : t option list) (a : t option list) : {ok : unit | Areas_plain.numbers_told q i l s a === (match l with | [] -> Areas_plain.pairs_told q q.Land_spec.lands q.Land_spec.stored a | o :: l -> (match s with [] -> false | v :: s -> if Areas_plain.reason_of q o v = 0Z then (match a with [] -> false | n :: a -> (match n with None -> false | Some n -> n = i) && Areas_plain.numbers_told q (i + 1Z) l s a) else Areas_plain.numbers_told q (i + 1Z) l s a))} = Areas_plain.numbers_told_def q i l s a
let (areas_plain_number_that_remain @ total) (q : Land_spec.sheds) (l : Land_spec.outline option list) (s : t option list) : {ok : unit | Areas_plain.number_that_remain q l s === (match l with [] -> 0Z | o :: l -> (match s with [] -> 0Z | v :: s -> Areas_plain.number_that_remain q l s + (if Areas_plain.reason_of q o v = 0Z then 1Z else 0Z)))} = Areas_plain.number_that_remain_def q l s
let (areas_plain_areas_told @ total) (q : Land_spec.sheds) (a : t option list) : {ok : unit | Areas_plain.areas_told q a === (match a with [] -> false | k :: a -> (match k with None -> false | Some k -> k = Areas_plain.number_that_remain q q.Land_spec.lands q.Land_spec.stored) && Areas_plain.numbers_told q 1Z q.Land_spec.lands q.Land_spec.stored a)} = Areas_plain.areas_told_def q a
let (areas_plain_bad_words @ total) (q : Land_spec.sheds) : {ok : unit | Areas_plain.bad_words q === (Plain.outside 0Z q.Land_spec.source 2Z || Plain.outside 0Z q.Land_spec.least 100_000_000_000_000_000Z)} = Areas_plain.bad_words_def q
let (areas_plain_things_of_all @ total) (l : Land_spec.outline option list) : {ok : unit | Areas_plain.things_of_all l === (match l with [] -> 0Z | o :: r -> Areas_plain.things_of_all r + (match o with None -> 0Z | Some o -> Land_plain.things_of o))} = Areas_plain.things_of_all_def l
let (areas_plain_same_long @ total) (l : Land_spec.outline option list) (s : t option list) : {ok : unit | Areas_plain.same_long l s === (match l with [] -> (match s with [] -> true | _ :: _ -> false) | _ :: l -> (match s with [] -> false | _ :: s -> Areas_plain.same_long l s))} = Areas_plain.same_long_def l s
let (areas_plain_lands_of_list @ total) (l : Land_spec.outline option list) : {ok : unit | Areas_plain.lands_of_list l === (match l with [] -> 0Z | _ :: r -> Areas_plain.lands_of_list r + 1Z)} = Areas_plain.lands_of_list_def l
let (areas_plain_too_many @ total) (q : Land_spec.sheds) : {ok : unit | Areas_plain.too_many q === (1_000_000Z < Areas_plain.lands_of_list q.Land_spec.lands || not (Areas_plain.same_long q.Land_spec.lands q.Land_spec.stored) || 100_000_000Z < Areas_plain.things_of_all q.Land_spec.lands)} = Areas_plain.too_many_def q
let (areas_plain_one_far @ total) (l : Land_spec.outline option list) : {ok : unit | Areas_plain.one_far l === (match l with [] -> false | o :: r -> Areas_plain.one_far r || (match o with None -> false | Some o -> Land_plain.some_far o))} = Areas_plain.one_far_def l
let (areas_plain_one_outside @ total) (s : t option list) : {ok : unit | Areas_plain.one_outside s === (match s with [] -> false | v :: r -> Areas_plain.one_outside r || (match v with None -> false | Some v -> Plain.outside 0Z v 100_000_000_000_000_000Z))} = Areas_plain.one_outside_def s
let (areas_plain_out_of_range @ total) (q : Land_spec.sheds) : {ok : unit | Areas_plain.out_of_range q === (Areas_plain.one_far q.Land_spec.lands || Areas_plain.one_outside q.Land_spec.stored)} = Areas_plain.out_of_range_def q
let (villages_plain_machine @ total) (v : t option) : {ok : unit | Villages_plain.machine v === (match v with None -> 0 | Some v -> (match to_int_opt v with Some n -> n | None -> 0))} = Villages_plain.machine_def v
let (villages_plain_is_value @ total) (v : t option) (w : t) : {ok : unit | Villages_plain.is_value v w === (match v with None -> false | Some v -> v = w)} = Villages_plain.is_value_def v w
let (villages_plain_is_found @ total) (pick : int) (l : In_places__Form_spec.line list) (f : In_places__Form_spec.place) (s : t option) (n : t option) : {ok : unit | Villages_plain.is_found pick l f s n === (if not (In_places__Site_plain.has_place f) then Villages_plain.is_value s 3Z && Villages_plain.is_value n 0Z else if In_places__Site_plain.no_one pick f l 0 then Villages_plain.is_value s 2Z && Villages_plain.is_value n 0Z else let v = Villages_plain.machine n in Villages_plain.is_value s 1Z && Villages_plain.is_value n (of_int v) && In_places__Site_plain.some_line v l && In_places__Site_plain.can pick f l v && In_places__Site_plain.no_better pick f l v 0)} = Villages_plain.is_found_def pick l f s n
let (villages_plain_is_chosen @ total) (v : int) (h : t) (a : t option list) : {ok : unit | Villages_plain.is_chosen v h a === (if h <= 0Z then false else match a with [] -> false | s :: a -> (match a with [] -> false | n :: a -> Villages_plain.is_chosen v (h - 1Z) a || (Villages_plain.is_value s 1Z && Villages_plain.is_value n (of_int v))))} = Villages_plain.is_chosen_def v h a
let (villages_plain_lines_kept @ total) (h : t) (a : t option list) (l : In_places__Form_spec.line list) : {ok : unit | Villages_plain.lines_kept h a l === (match l with [] -> [] | k :: r -> if (match k.In_places__Form_spec.number with None -> false | Some v -> Villages_plain.is_chosen v h a) then k :: Villages_plain.lines_kept h a r else Villages_plain.lines_kept h a r)} = Villages_plain.lines_kept_def h a l
let (villages_plain_lands_together @ total) (l : In_places__Form_spec.line list) : {ok : unit | Villages_plain.lands_together l === (match l with [] -> [] | k :: r -> In_places__Shapes_plain.onto (In_places__Shapes_plain.parts_of k) (Villages_plain.lands_together r))} = Villages_plain.lands_together_def l
let (villages_plain_cross @ total) (p : In_places__Form_spec.corner) (q : In_places__Form_spec.corner) : {ok : unit | Villages_plain.cross p q === (of_int p.In_places__Form_spec.x * of_int q.In_places__Form_spec.y - of_int q.In_places__Form_spec.x * of_int p.In_places__Form_spec.y)} = Villages_plain.cross_def p q
let (villages_plain_arm @ total) (axis : t) (p : In_places__Form_spec.corner) (q : In_places__Form_spec.corner) : {ok : unit | Villages_plain.arm axis p q === (if axis = 1Z then of_int p.In_places__Form_spec.x + of_int q.In_places__Form_spec.x else if axis = 2Z then of_int p.In_places__Form_spec.y + of_int q.In_places__Form_spec.y else 1Z)} = Villages_plain.arm_def axis p q
let (villages_plain_side_total @ total) (axis : t) (from : In_places__Form_spec.corner list) (upto : In_places__Form_spec.corner list) : {ok : unit | Villages_plain.side_total axis from upto === (match from with [] -> 0Z | p :: from -> (match upto with [] -> 0Z | q :: upto -> Villages_plain.side_total axis from upto + Villages_plain.arm axis p q * Villages_plain.cross p q))} = Villages_plain.side_total_def axis from upto
let (villages_plain_ring_total @ total) (axis : t) (r : In_places__Form_spec.corner list) : {ok : unit | Villages_plain.ring_total axis r === (let e = In_places__Shapes_plain.ends r in let a = Villages_plain.side_total 0Z r e in if a = 0Z then 0Z else if 0Z < a then Villages_plain.side_total axis r e else 0Z - Villages_plain.side_total axis r e)} = Villages_plain.ring_total_def axis r
let (villages_plain_rings_total @ total) (axis : t) (l : In_places__Form_spec.corner list list) : {ok : unit | Villages_plain.rings_total axis l === (match l with [] -> 0Z | r :: s -> Villages_plain.rings_total axis s + Villages_plain.ring_total axis r)} = Villages_plain.rings_total_def axis l
let (villages_plain_land_total @ total) (axis : t) (o : In_places__Form_spec.outline) : {ok : unit | Villages_plain.land_total axis o === (match o with [] -> 0Z | p :: s -> Villages_plain.land_total axis s + (match p with [] -> 0Z | r :: holes -> Villages_plain.ring_total axis r - Villages_plain.rings_total axis holes))} = Villages_plain.land_total_def axis o
let (villages_plain_near_to @ total) (o : In_places__Form_spec.outline) (axis : t) (v : t option) : {ok : unit | Villages_plain.near_to o axis v === (match v with None -> false | Some v -> Plain.is_nearest (1_000_000_000Z * Villages_plain.land_total axis o) (3Z * Villages_plain.land_total 0Z o * 1_000_000_000_000_000Z) v)} = Villages_plain.near_to_def o axis v
let (villages_plain_no_value @ total) (v : t option) : {ok : unit | Villages_plain.no_value v === (match v with None -> true | Some _ -> false)} = Villages_plain.no_value_def v
let (villages_plain_is_centre @ total) (o : In_places__Form_spec.outline) (east : t option) (north : t option) : {ok : unit | Villages_plain.is_centre o east north === (if Villages_plain.land_total 0Z o < 1Z then Villages_plain.no_value east && Villages_plain.no_value north else Villages_plain.near_to o 1Z east && Villages_plain.near_to o 2Z north)} = Villages_plain.is_centre_def o east north
let (villages_plain_wells_told @ total) (pick : int) (l : In_places__Form_spec.line list) (p : Area_spec.corner option list) (a : t option list) : {ok : unit | Villages_plain.wells_told pick l p a === (match p with | [] -> (match a with [] -> true | _ :: _ -> false) | c :: p -> (match a with [] -> false | s :: a -> (match a with [] -> false | n :: a -> Villages_plain.is_found pick l (Handed.place_of c) s n && Villages_plain.wells_told pick l p a)))} = Villages_plain.wells_told_def pick l p a
let (villages_plain_village_told @ total) (pick : int) (every : bool) (l : In_places__Form_spec.line list) (kept : In_places__Form_spec.line list) (wells : Area_spec.corner option list) (a : t option list) : {ok : unit | Villages_plain.village_told pick every l kept wells a === (match a with [] -> false | east :: a -> (match a with [] -> false | north :: a -> Villages_plain.is_centre (Villages_plain.lands_together kept) east north && Villages_plain.wells_told pick (if every then l else kept) wells a))} = Villages_plain.village_told_def pick every l kept wells a
let (villages_plain_chosen_told @ total) (pick : int) (every : bool) (l : In_places__Form_spec.line list) (kept : In_places__Form_spec.line list) (wells : Area_spec.corner option list) (low : int) (k : t) (a : t option list) : {ok : unit | Villages_plain.chosen_told pick every l kept wells low k a === (match In_places__Shapes_plain.after low kept with | None -> k = 0Z && Villages_plain.village_told pick every l kept wells a | Some v -> (match a with [] -> false | n :: a -> (match a with [] -> false | east :: a -> (match a with [] -> false | north :: a -> Villages_plain.is_value n (of_int v) && Villages_plain.is_centre (In_places__Shapes_plain.land_of v kept) east north && Villages_plain.chosen_told pick every l kept wells v (k - 1Z) a))))} = Villages_plain.chosen_told_def pick every l kept wells low k a
let (villages_plain_how_many_places @ total) (l : Area_spec.corner option list) : {ok : unit | Villages_plain.how_many_places l === (match l with [] -> 0Z | _ :: r -> Villages_plain.how_many_places r + 1Z)} = Villages_plain.how_many_places_def l
let (villages_plain_homes_told @ total) (q : Land_spec.village) (pick : int) (l : In_places__Form_spec.line list) (p : Area_spec.corner option list) (all : t option list) (a : t option list) : {ok : unit | Villages_plain.homes_told q pick l p all a === (match p with | [] -> (match a with [] -> false | k :: a -> (match k with None -> false | Some k -> Villages_plain.chosen_told pick (q.Land_spec.among = 1Z) l (Villages_plain.lines_kept (Villages_plain.how_many_places q.Land_spec.homes) all l) q.Land_spec.wells 0 k a)) | c :: p -> (match a with [] -> false | s :: a -> (match a with [] -> false | n :: a -> Villages_plain.is_found pick l (Handed.place_of c) s n && Villages_plain.homes_told q pick l p all a)))} = Villages_plain.homes_told_def q pick l p all a
let (villages_plain_villages_told @ total) (q : Land_spec.village) (a : t option list) : {ok : unit | Villages_plain.villages_told q a === (Villages_plain.homes_told q (if q.Land_spec.pick = 1Z then 1 else 0) (Handed.lines_of q.Land_spec.sheds) q.Land_spec.homes a a)} = Villages_plain.villages_told_def q a
let (villages_plain_no_words @ total) (q : Land_spec.village) : {ok : unit | Villages_plain.no_words q === (Plain.outside 0Z q.Land_spec.pick 1Z || Plain.outside 0Z q.Land_spec.among 1Z)} = Villages_plain.no_words_def q
let (villages_plain_how_many_sheds @ total) (l : Land_spec.shed list) : {ok : unit | Villages_plain.how_many_sheds l === (match l with [] -> 0Z | _ :: r -> Villages_plain.how_many_sheds r + 1Z)} = Villages_plain.how_many_sheds_def l
let (villages_plain_things_of_sheds @ total) (l : Land_spec.shed list) : {ok : unit | Villages_plain.things_of_sheds l === (match l with [] -> 0Z | w :: r -> Villages_plain.things_of_sheds r + Land_plain.things_of w.Land_spec.land_)} = Villages_plain.things_of_sheds_def l
let (villages_plain_much @ total) (q : Land_spec.village) : {ok : unit | Villages_plain.much q === (10_000_000Z < Villages_plain.how_many_sheds q.Land_spec.sheds || 10_000_000Z < Villages_plain.how_many_places q.Land_spec.homes || 10_000_000Z < Villages_plain.how_many_places q.Land_spec.wells || 100_000_000Z < Villages_plain.things_of_sheds q.Land_spec.sheds)} = Villages_plain.much_def q
let (villages_plain_shed_outside @ total) (l : Land_spec.shed list) : {ok : unit | Villages_plain.shed_outside l === (match l with [] -> false | w :: r -> Villages_plain.shed_outside r || Plain.outside 1Z w.Land_spec.number 1_000_000_000Z || Land_plain.some_far w.Land_spec.land_)} = Villages_plain.shed_outside_def l
let (villages_plain_place_outside @ total) (l : Area_spec.corner option list) : {ok : unit | Villages_plain.place_outside l === (match l with [] -> false | p :: r -> Villages_plain.place_outside r || (match p with None -> false | Some c -> Land_plain.is_far c))} = Villages_plain.place_outside_def l
let (villages_plain_out_of_reach @ total) (q : Land_spec.village) : {ok : unit | Villages_plain.out_of_reach q === (Villages_plain.shed_outside q.Land_spec.sheds || Villages_plain.place_outside q.Land_spec.homes || Villages_plain.place_outside q.Land_spec.wells)} = Villages_plain.out_of_reach_def q
let (rule_plain_refused_as @ total) (argument : bool) (size : bool) (range : bool) : {ok : unit | Rule_plain.refused_as argument size range === (if argument then 11Z else if size then 12Z else if range then 13Z else 0Z)} = Rule_plain.refused_as_def argument size range
let (rule_plain_why_refused @ total) (q : Asked_form.question) : {ok : unit | Rule_plain.why_refused q === (match q with | Asked_form.Areas s -> Rule_plain.refused_as (Areas_plain.bad_words s) (Areas_plain.too_many s) (Areas_plain.out_of_range s) | Asked_form.Villages v -> Rule_plain.refused_as (Villages_plain.no_words v) (Villages_plain.much v) (Villages_plain.out_of_reach v))} = Rule_plain.why_refused_def q
let (rule_plain_figures_right @ total) (q : Asked_form.question) (a : t option list) : {ok : unit | Rule_plain.figures_right q a === (match q with Asked_form.Areas s -> Areas_plain.areas_told s a | Asked_form.Villages v -> Villages_plain.villages_told v a)} = Rule_plain.figures_right_def q a
let (rule_plain_right_for @ total) (q : Asked_form.question) (a : t option list) : {ok : unit | Rule_plain.right_for q a === (let why = Rule_plain.why_refused q in if 0Z < why then Plain.alone a why else match a with [] -> false | z :: a -> (match z with None -> false | Some z -> z = 0Z) && Rule_plain.figures_right q a)} = Rule_plain.right_for_def q a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Reading.question_in l with Asked_form.Nothing -> Plain.alone a 2Z | Asked_form.Question q -> Rule_plain.right_for q a)} = Rule_plain.right_def l a
let (answer_plain_among_first @ total) (k : t) (i : t) (a : t option list) : {ok : unit | Answer_plain.among_first k i a === (if k <= 0Z then false else match a with [] -> false | v :: r -> (match v with None -> false | Some v -> v = i) || Answer_plain.among_first (k - 1Z) i r)} = Answer_plain.among_first_def k i a
let (answer_plain_says_remains @ total) (i : t) (a : t option list) : {ok : unit | Answer_plain.says_remains i a === (match a with [] -> false | k :: r -> (match k with None -> false | Some k -> Answer_plain.among_first k i r))} = Answer_plain.says_remains_def i a
let (answer_plain_with_least @ total) (q : Land_spec.sheds) (least : t) : {ok : unit | Answer_plain.with_least q least === ({ Land_spec.source = q.Land_spec.source; least; lands = q.Land_spec.lands; stored = q.Land_spec.stored })} = Answer_plain.with_least_def q least
let (answer_plain_pair_at @ total) (i : t) (a : t option list) : {ok : unit | Answer_plain.pair_at i a === (match a with [] -> None | s :: r -> (match r with [] -> None | n :: r -> if i <= 0Z then Some (s, n) else Answer_plain.pair_at (i - 1Z) r))} = Answer_plain.pair_at_def i a
let (answer_plain_last @ total) (n : t) (a : t option list) : {ok : unit | Answer_plain.last n a === (if Land_spec.many a <= n then a else match a with [] -> [] | _ :: r -> Answer_plain.last n r)} = Answer_plain.last_def n a
let (answer_plain_position_at @ total) (i : t) (l : Area_spec.corner option list) : {ok : unit | Answer_plain.position_at i l === (match l with [] -> None | p :: r -> if i <= 0Z then Some p else Answer_plain.position_at (i - 1Z) r)} = Answer_plain.position_at_def i l
let (answer_plain_of_wells @ total) (q : Land_spec.village) (a : t option list) : {ok : unit | Answer_plain.of_wells q a === (Answer_plain.last (2Z * Land_spec.many q.Land_spec.wells) a)} = Answer_plain.of_wells_def q a
let (kept_plain_same_corner @ total) (c : Area_spec.corner) (d : In_places__Form_spec.corner) : {ok : unit | Kept_plain.same_corner c d === (of_int d.In_places__Form_spec.x = c.Area_spec.x && of_int d.In_places__Form_spec.y = c.Area_spec.y)} = Kept_plain.same_corner_def c d
let (kept_plain_same_ring @ total) (r : Land_spec.ring) (s : In_places__Form_spec.corner list) : {ok : unit | Kept_plain.same_ring r s === (match r, s with [], [] -> true | c :: r, d :: s -> Kept_plain.same_corner c d && Kept_plain.same_ring r s | _ -> false)} = Kept_plain.same_ring_def r s
let (kept_plain_same_part @ total) (p : Land_spec.part) (s : In_places__Form_spec.corner list list) : {ok : unit | Kept_plain.same_part p s === (match p, s with [], [] -> true | r :: p, q :: s -> Kept_plain.same_ring r q && Kept_plain.same_part p s | _ -> false)} = Kept_plain.same_part_def p s
let (kept_plain_same_land @ total) (o : Land_spec.outline) (s : In_places__Form_spec.outline) : {ok : unit | Kept_plain.same_land o s === (match o, s with [], [] -> true | p :: o, q :: s -> Kept_plain.same_part p q && Kept_plain.same_land o s | _ -> false)} = Kept_plain.same_land_def o s
let (kept_plain_same_line @ total) (w : Land_spec.shed) (h : In_places__Form_spec.line) : {ok : unit | Kept_plain.same_line w h === ((match h.In_places__Form_spec.number with None -> false | Some n -> of_int n = w.Land_spec.number) && (match h.In_places__Form_spec.place with In_places__Form_spec.Shape s -> Kept_plain.same_land w.Land_spec.land_ s | _ -> false))} = Kept_plain.same_line_def w h
let (kept_plain_same_lines @ total) (l : Land_spec.shed list) (s : In_places__Form_spec.line list) : {ok : unit | Kept_plain.same_lines l s === (match l, s with [], [] -> true | w :: l, h :: s -> Kept_plain.same_line w h && Kept_plain.same_lines l s | _ -> false)} = Kept_plain.same_lines_def l s
let (kept_plain_same_place @ total) (p : Area_spec.corner option) (f : In_places__Form_spec.place) : {ok : unit | Kept_plain.same_place p f === (match p with None -> (match f with In_places__Form_spec.Nowhere -> true | _ -> false) | Some c -> (match f with In_places__Form_spec.At d -> Kept_plain.same_corner c d | _ -> false))} = Kept_plain.same_place_def p f
let (kept_plain_places_kept @ total) (l : Area_spec.corner option list) : {ok : unit | Kept_plain.places_kept l === (match l with [] -> true | p :: r -> Kept_plain.same_place p (Handed.place_of p) && Kept_plain.places_kept r)} = Kept_plain.places_kept_def l
let (step_laws_all_whole @ total) (l : Area_spec.fraction option list) (s : t option list) : {ok : unit | Step_laws.all_whole l s === (match l, s with d :: l, v :: s -> { In_shapes__Map_spec.drawn = (match d with None -> None | Some f -> Some f.Area_spec.n); stored = v } :: Step_laws.all_whole l s | _ -> [])} = Step_laws.all_whole_def l s
let (step_laws_are_whole @ total) (l : Area_spec.fraction option list) : {ok : unit | Step_laws.are_whole l === (match l with [] -> true | d :: r -> (match d with None -> true | Some f -> f.Area_spec.d = 1Z && 0Z <= f.Area_spec.n) && Step_laws.are_whole r)} = Step_laws.are_whole_def l
let (step_laws_source_of @ total) (s : t) : {ok : unit | Step_laws.source_of s === (if s = 0Z then In_shapes__Map_spec.Column else if s = 1Z then In_shapes__Map_spec.Each else In_shapes__Map_spec.Drawn)} = Step_laws.source_of_def s
let (step_laws_shapes_out @ total) (l : In_shapes__Map_spec.verdict list) : {ok : unit | Step_laws.shapes_out l === (match l with [] -> [] | v :: r -> Some v.In_shapes__Map_spec.reason :: v.In_shapes__Map_spec.area :: Step_laws.shapes_out r)} = Step_laws.shapes_out_def l
END
cat > $out/older.ml <<'END'
let (in_places__Shapes_plain_big @ total) (v : int) : {ok : unit | In_places__Shapes_plain.big v === (Bigint.of_int v)} = In_places__Shapes_plain.big_def v
let (in_places__Shapes_plain_counts @ total) (p : In_places__Form_spec.corner) (a : In_places__Form_spec.corner) (b : In_places__Form_spec.corner) : {ok : unit | In_places__Shapes_plain.counts p a b === (let less = Bigint.( < ) in let minus = Bigint.sub in let way = minus (Bigint.mul (minus (In_places__Shapes_plain.big p.In_places__Form_spec.x) (In_places__Shapes_plain.big a.In_places__Form_spec.x)) (minus (In_places__Shapes_plain.big b.In_places__Form_spec.y) (In_places__Shapes_plain.big a.In_places__Form_spec.y))) (Bigint.mul (minus (In_places__Shapes_plain.big p.In_places__Form_spec.y) (In_places__Shapes_plain.big a.In_places__Form_spec.y)) (minus (In_places__Shapes_plain.big b.In_places__Form_spec.x) (In_places__Shapes_plain.big a.In_places__Form_spec.x))) in if p.In_places__Form_spec.y < b.In_places__Form_spec.y && a.In_places__Form_spec.y <= p.In_places__Form_spec.y then less way 0Z else if p.In_places__Form_spec.y < a.In_places__Form_spec.y && b.In_places__Form_spec.y <= p.In_places__Form_spec.y then less 0Z way else false)} = In_places__Shapes_plain.counts_def p a b
let (in_places__Shapes_plain_turned @ total) (l : In_places__Form_spec.corner list) (first : In_places__Form_spec.corner) : {ok : unit | In_places__Shapes_plain.turned l first === (match l with [] -> [ first ] | q :: later -> q :: In_places__Shapes_plain.turned later first)} = In_places__Shapes_plain.turned_def l first
let (in_places__Shapes_plain_ends @ total) (r : In_places__Form_spec.corner list) : {ok : unit | In_places__Shapes_plain.ends r === (match r with [] -> [] | a :: later -> In_places__Shapes_plain.turned later a)} = In_places__Shapes_plain.ends_def r
let (in_places__Shapes_plain_how_many @ total) (p : In_places__Form_spec.corner) (from : In_places__Form_spec.corner list) (upto : In_places__Form_spec.corner list) : {ok : unit | In_places__Shapes_plain.how_many p from upto === (match from with [] -> 0Z | a :: from -> (match upto with [] -> 0Z | b :: upto -> Bigint.add (In_places__Shapes_plain.how_many p from upto) (if In_places__Shapes_plain.counts p a b then 1Z else 0Z)))} = In_places__Shapes_plain.how_many_def p from upto
let (in_places__Shapes_plain_odd @ total) (n : Bigint.t) : {ok : unit | In_places__Shapes_plain.odd n === (Bigint.equal (Bigint.modulo n 2Z) 1Z)} = In_places__Shapes_plain.odd_def n
let (in_places__Shapes_plain_rings_with @ total) (p : In_places__Form_spec.corner) (l : In_places__Form_spec.corner list list) : {ok : unit | In_places__Shapes_plain.rings_with p l === (match l with [] -> 0Z | r :: later -> Bigint.add (In_places__Shapes_plain.rings_with p later) (if In_places__Shapes_plain.odd (In_places__Shapes_plain.how_many p r (In_places__Shapes_plain.ends r)) then 1Z else 0Z))} = In_places__Shapes_plain.rings_with_def p l
let (in_places__Shapes_plain_is_in @ total) (p : In_places__Form_spec.corner) (o : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.is_in p o === (match o with [] -> false | l :: later -> In_places__Shapes_plain.odd (In_places__Shapes_plain.rings_with p l) || In_places__Shapes_plain.is_in p later)} = In_places__Shapes_plain.is_in_def p o
let (in_places__Shapes_plain_between @ total) (from : In_places__Form_spec.corner list) (upto : In_places__Form_spec.corner list) (rest : In_places__Shapes_plain.side list) : {ok : unit | In_places__Shapes_plain.between from upto rest === (match from with [] -> rest | a :: from -> (match upto with [] -> rest | b :: upto -> { In_places__Shapes_plain.a; b } :: In_places__Shapes_plain.between from upto rest))} = In_places__Shapes_plain.between_def from upto rest
let (in_places__Shapes_plain_ring_sides @ total) (l : In_places__Form_spec.corner list list) (rest : In_places__Shapes_plain.side list) : {ok : unit | In_places__Shapes_plain.ring_sides l rest === (match l with [] -> rest | r :: later -> In_places__Shapes_plain.between r (In_places__Shapes_plain.ends r) (In_places__Shapes_plain.ring_sides later rest))} = In_places__Shapes_plain.ring_sides_def l rest
let (in_places__Shapes_plain_sides @ total) (o : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.sides o === (match o with [] -> [] | l :: later -> In_places__Shapes_plain.ring_sides l (In_places__Shapes_plain.sides later))} = In_places__Shapes_plain.sides_def o
let (in_places__Shapes_plain_lies_on @ total) (p : In_places__Form_spec.corner) (s : In_places__Shapes_plain.side) : {ok : unit | In_places__Shapes_plain.lies_on p s === (Number_spec.on_side (In_places__Shapes_plain.big p.In_places__Form_spec.x) (In_places__Shapes_plain.big p.In_places__Form_spec.y) (In_places__Shapes_plain.big s.In_places__Shapes_plain.a.In_places__Form_spec.x) (In_places__Shapes_plain.big s.In_places__Shapes_plain.a.In_places__Form_spec.y) (In_places__Shapes_plain.big s.In_places__Shapes_plain.b.In_places__Form_spec.x) (In_places__Shapes_plain.big s.In_places__Shapes_plain.b.In_places__Form_spec.y))} = In_places__Shapes_plain.lies_on_def p s
let (in_places__Shapes_plain_common @ total) (s : In_places__Shapes_plain.side) (t : In_places__Shapes_plain.side) : {ok : unit | In_places__Shapes_plain.common s t === (In_places__Shapes_plain.lies_on t.In_places__Shapes_plain.a s || In_places__Shapes_plain.lies_on t.In_places__Shapes_plain.b s || In_places__Shapes_plain.lies_on s.In_places__Shapes_plain.a t || In_places__Shapes_plain.lies_on s.In_places__Shapes_plain.b t || Number_spec.crossing (In_places__Shapes_plain.big s.In_places__Shapes_plain.a.In_places__Form_spec.x) (In_places__Shapes_plain.big s.In_places__Shapes_plain.a.In_places__Form_spec.y) (In_places__Shapes_plain.big s.In_places__Shapes_plain.b.In_places__Form_spec.x) (In_places__Shapes_plain.big s.In_places__Shapes_plain.b.In_places__Form_spec.y) (In_places__Shapes_plain.big t.In_places__Shapes_plain.a.In_places__Form_spec.x) (In_places__Shapes_plain.big t.In_places__Shapes_plain.a.In_places__Form_spec.y) (In_places__Shapes_plain.big t.In_places__Shapes_plain.b.In_places__Form_spec.x) (In_places__Shapes_plain.big t.In_places__Shapes_plain.b.In_places__Form_spec.y))} = In_places__Shapes_plain.common_def s t
let (in_places__Shapes_plain_some_common @ total) (s : In_places__Shapes_plain.side) (l : In_places__Shapes_plain.side list) : {ok : unit | In_places__Shapes_plain.some_common s l === (match l with [] -> false | t :: later -> In_places__Shapes_plain.some_common s later || In_places__Shapes_plain.common s t)} = In_places__Shapes_plain.some_common_def s l
let (in_places__Shapes_plain_some_pair @ total) (l : In_places__Shapes_plain.side list) (m : In_places__Shapes_plain.side list) : {ok : unit | In_places__Shapes_plain.some_pair l m === (match l with [] -> false | s :: later -> In_places__Shapes_plain.some_pair later m || In_places__Shapes_plain.some_common s m)} = In_places__Shapes_plain.some_pair_def l m
let (in_places__Shapes_plain_some_corner_in @ total) (l : In_places__Shapes_plain.side list) (o : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.some_corner_in l o === (match l with [] -> false | s :: later -> In_places__Shapes_plain.some_corner_in later o || In_places__Shapes_plain.is_in s.In_places__Shapes_plain.a o)} = In_places__Shapes_plain.some_corner_in_def l o
let (in_places__Shapes_plain_touching @ total) (o : In_places__Form_spec.outline) (r : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.touching o r === (In_places__Shapes_plain.some_corner_in (In_places__Shapes_plain.sides r) o || In_places__Shapes_plain.some_corner_in (In_places__Shapes_plain.sides o) r || In_places__Shapes_plain.some_pair (In_places__Shapes_plain.sides o) (In_places__Shapes_plain.sides r))} = In_places__Shapes_plain.touching_def o r
let (in_places__Shapes_plain_some_side_with @ total) (p : In_places__Form_spec.corner) (l : In_places__Shapes_plain.side list) : {ok : unit | In_places__Shapes_plain.some_side_with p l === (match l with [] -> false | s :: later -> In_places__Shapes_plain.some_side_with p later || In_places__Shapes_plain.lies_on p s)} = In_places__Shapes_plain.some_side_with_def p l
let (in_places__Shapes_plain_point_touching @ total) (p : In_places__Form_spec.corner) (o : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.point_touching p o === (In_places__Shapes_plain.some_side_with p (In_places__Shapes_plain.sides o) || In_places__Shapes_plain.is_in p o)} = In_places__Shapes_plain.point_touching_def p o
let (in_places__Shapes_plain_at @ total) (p : In_places__Form_spec.corner) : {ok : unit | In_places__Shapes_plain.at p === ({ Area_spec.x = In_places__Shapes_plain.big p.In_places__Form_spec.x; y = In_places__Shapes_plain.big p.In_places__Form_spec.y })} = In_places__Shapes_plain.at_def p
let (in_places__Shapes_plain_ring_at @ total) (l : In_places__Form_spec.corner list) : {ok : unit | In_places__Shapes_plain.ring_at l === (match l with [] -> [] | p :: later -> In_places__Shapes_plain.at p :: In_places__Shapes_plain.ring_at later)} = In_places__Shapes_plain.ring_at_def l
let (in_places__Shapes_plain_rings_at @ total) (l : In_places__Form_spec.corner list list) : {ok : unit | In_places__Shapes_plain.rings_at l === (match l with [] -> [] | r :: later -> In_places__Shapes_plain.ring_at r :: In_places__Shapes_plain.rings_at later)} = In_places__Shapes_plain.rings_at_def l
let (in_places__Shapes_plain_parts_at @ total) (l : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.parts_at l === (match l with [] -> [] | p :: later -> In_places__Shapes_plain.rings_at p :: In_places__Shapes_plain.parts_at later)} = In_places__Shapes_plain.parts_at_def l
let (in_places__Shapes_plain_hundredth @ total) (u : unit) : {ok : unit | In_places__Shapes_plain.hundredth () === (10_000_000_000_000Z)} = In_places__Shapes_plain.hundredth_def ()
let (in_places__Shapes_plain_sound @ total) (f : Area_spec.fraction) : {ok : unit | In_places__Shapes_plain.sound f === (if Bigint.( <= ) f.Area_spec.d 0Z || Bigint.( < ) f.Area_spec.n 0Z then { Area_spec.n = 0Z; d = 1Z } else f)} = In_places__Shapes_plain.sound_def f
let (in_places__Shapes_plain_size_of @ total) (o : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.size_of o === (In_places__Shapes_plain.sound (Area_spec.area Area_spec.Degrees (In_places__Shapes_plain.hundredth ()) (In_places__Shapes_plain.parts_at o)))} = In_places__Shapes_plain.size_of_def o
let (in_places__Shapes_plain_both @ total) (o : In_places__Form_spec.outline) (r : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.both o r === (In_places__Shapes_plain.sound (Area_spec.shared Area_spec.Degrees (In_places__Shapes_plain.hundredth ()) (In_places__Shapes_plain.parts_at o) (In_places__Shapes_plain.parts_at r)))} = In_places__Shapes_plain.both_def o r
let (in_places__Shapes_plain_is_some @ total) (f : Area_spec.fraction) : {ok : unit | In_places__Shapes_plain.is_some f === (Bigint.( <= ) 1Z f.Area_spec.n)} = In_places__Shapes_plain.is_some_def f
let (in_places__Shapes_plain_is_more @ total) (f : Area_spec.fraction) (g : Area_spec.fraction) : {ok : unit | In_places__Shapes_plain.is_more f g === (Bigint.( < ) 0Z (Bigint.sub (Bigint.mul f.Area_spec.n g.Area_spec.d) (Bigint.mul g.Area_spec.n f.Area_spec.d)))} = In_places__Shapes_plain.is_more_def f g
let (in_places__Shapes_plain_is_missing @ total) (c : In_places__Shapes_plain.cell) : {ok : unit | In_places__Shapes_plain.is_missing c === (match c with In_places__Shape_spec.M -> true | In_places__Shape_spec.N _ -> false)} = In_places__Shapes_plain.is_missing_def c
let (in_places__Shapes_plain_says @ total) (c : In_places__Shapes_plain.cell) (v : Bigint.t) : {ok : unit | In_places__Shapes_plain.says c v === (match c with In_places__Shape_spec.M -> false | In_places__Shape_spec.N w -> Bigint.equal w v)} = In_places__Shapes_plain.says_def c v
let (in_places__Shapes_plain_is_nearest @ total) (a : Bigint.t) (b : Bigint.t) (v : Bigint.t) : {ok : unit | In_places__Shapes_plain.is_nearest a b v === (let twice = Bigint.mul 2Z (Bigint.mul b v) in Bigint.( <= ) twice (Bigint.add (Bigint.mul 2Z a) b) && Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice (Bigint.mul 2Z b)))} = In_places__Shapes_plain.is_nearest_def a b v
let (in_places__Shapes_plain_is_share @ total) (c : In_places__Shapes_plain.cell) (f : Area_spec.fraction) (g : Area_spec.fraction) : {ok : unit | In_places__Shapes_plain.is_share c f g === (match c with | In_places__Shape_spec.M -> Bigint.equal g.Area_spec.n 0Z | In_places__Shape_spec.N v -> not (Bigint.equal g.Area_spec.n 0Z) && In_places__Shapes_plain.is_nearest (Bigint.mul 1_000_000Z (Bigint.mul f.Area_spec.n g.Area_spec.d)) (Bigint.mul f.Area_spec.d g.Area_spec.n) v)} = In_places__Shapes_plain.is_share_def c f g
let (in_places__Shapes_plain_onto @ total) (a : In_places__Form_spec.outline) (b : In_places__Form_spec.outline) : {ok : unit | In_places__Shapes_plain.onto a b === (match a with [] -> b | p :: later -> p :: In_places__Shapes_plain.onto later b)} = In_places__Shapes_plain.onto_def a b
let (in_places__Shapes_plain_parts_of @ total) (h : In_places__Form_spec.line) : {ok : unit | In_places__Shapes_plain.parts_of h === (match h.In_places__Form_spec.place with In_places__Form_spec.Nowhere -> [] | In_places__Form_spec.At _ -> [] | In_places__Form_spec.Shape o -> o)} = In_places__Shapes_plain.parts_of_def h
let (in_places__Shapes_plain_has @ total) (v : int) (h : In_places__Form_spec.line) : {ok : unit | In_places__Shapes_plain.has v h === (match h.In_places__Form_spec.number with Some n -> n = v | None -> false)} = In_places__Shapes_plain.has_def v h
let (in_places__Shapes_plain_land_of @ total) (v : int) (l : In_places__Form_spec.line list) : {ok : unit | In_places__Shapes_plain.land_of v l === (match l with [] -> [] | h :: later -> In_places__Shapes_plain.onto (if In_places__Shapes_plain.has v h then In_places__Shapes_plain.parts_of h else []) (In_places__Shapes_plain.land_of v later))} = In_places__Shapes_plain.land_of_def v l
let (in_places__Shapes_plain_after @ total) (low : int) (l : In_places__Form_spec.line list) : {ok : unit | In_places__Shapes_plain.after low l === (match l with | [] -> None | h :: later -> (match h.In_places__Form_spec.number with | None -> In_places__Shapes_plain.after low later | Some v -> if v <= low then In_places__Shapes_plain.after low later else (match In_places__Shapes_plain.after low later with None -> Some v | Some w -> if w < v then Some w else Some v)))} = In_places__Shapes_plain.after_def low l
let (in_places__Shapes_plain_lines_after @ total) (low : int) (l : In_places__Form_spec.line list) : {ok : unit | In_places__Shapes_plain.lines_after low l === (match l with [] -> 0Z | h :: later -> Bigint.add (In_places__Shapes_plain.lines_after low later) (match h.In_places__Form_spec.number with None -> 0Z | Some v -> if v <= low then 0Z else 1Z))} = In_places__Shapes_plain.lines_after_def low l
let (in_places__Site_plain_some_corner @ total) (l : In_places__Form_spec.corner list list) : {ok : unit | In_places__Site_plain.some_corner l === (match l with [] -> false | r :: later -> In_places__Site_plain.some_corner later || (match r with [] -> false | _ :: _ -> true))} = In_places__Site_plain.some_corner_def l
let (in_places__Site_plain_somewhere @ total) (o : In_places__Form_spec.outline) : {ok : unit | In_places__Site_plain.somewhere o === (match o with [] -> false | p :: later -> In_places__Site_plain.somewhere later || In_places__Site_plain.some_corner p)} = In_places__Site_plain.somewhere_def o
let (in_places__Site_plain_has_place @ total) (f : In_places__Form_spec.place) : {ok : unit | In_places__Site_plain.has_place f === (match f with In_places__Form_spec.At _ -> true | In_places__Form_spec.Shape o -> In_places__Site_plain.somewhere o | In_places__Form_spec.Nowhere -> false)} = In_places__Site_plain.has_place_def f
let (in_places__Site_plain_one @ total) (u : unit) : {ok : unit | In_places__Site_plain.one () === ({ Area_spec.n = 1Z; d = 1Z })} = In_places__Site_plain.one_def ()
let (in_places__Site_plain_none @ total) (u : unit) : {ok : unit | In_places__Site_plain.none () === ({ Area_spec.n = 0Z; d = 1Z })} = In_places__Site_plain.none_def ()
let (in_places__Site_plain_lies @ total) (f : In_places__Form_spec.place) (l : In_places__Form_spec.line list) (v : int) : {ok : unit | In_places__Site_plain.lies f l v === (match f with In_places__Form_spec.Shape o -> In_places__Shapes_plain.both o (In_places__Shapes_plain.land_of v l) | In_places__Form_spec.At p -> if In_places__Shapes_plain.is_in p (In_places__Shapes_plain.land_of v l) then In_places__Site_plain.one () else In_places__Site_plain.none () | In_places__Form_spec.Nowhere -> In_places__Site_plain.none ())} = In_places__Site_plain.lies_def f l v
let (in_places__Site_plain_all_of @ total) (f : In_places__Form_spec.place) : {ok : unit | In_places__Site_plain.all_of f === (match f with In_places__Form_spec.Shape o -> In_places__Shapes_plain.size_of o | In_places__Form_spec.At _ -> In_places__Site_plain.one () | In_places__Form_spec.Nowhere -> In_places__Site_plain.none ())} = In_places__Site_plain.all_of_def f
let (in_places__Site_plain_meets @ total) (f : In_places__Form_spec.place) (l : In_places__Form_spec.line list) (v : int) : {ok : unit | In_places__Site_plain.meets f l v === (match f with In_places__Form_spec.Shape o -> In_places__Shapes_plain.touching o (In_places__Shapes_plain.land_of v l) | In_places__Form_spec.At p -> In_places__Shapes_plain.point_touching p (In_places__Shapes_plain.land_of v l) | In_places__Form_spec.Nowhere -> false)} = In_places__Site_plain.meets_def f l v
let (in_places__Site_plain_earlier @ total) (v : int) (w : int) (l : In_places__Form_spec.line list) : {ok : unit | In_places__Site_plain.earlier v w l === (match l with [] -> false | h :: later -> In_places__Shapes_plain.has v h || (not (In_places__Shapes_plain.has w h) && In_places__Site_plain.earlier v w later))} = In_places__Site_plain.earlier_def v w l
let (in_places__Site_plain_can @ total) (pick : int) (f : In_places__Form_spec.place) (l : In_places__Form_spec.line list) (v : int) : {ok : unit | In_places__Site_plain.can pick f l v === (if pick = 1 then In_places__Site_plain.meets f l v else In_places__Shapes_plain.is_some (In_places__Site_plain.lies f l v))} = In_places__Site_plain.can_def pick f l v
let (in_places__Site_plain_first_of @ total) (pick : int) (f : In_places__Form_spec.place) (l : In_places__Form_spec.line list) (v : int) (w : int) : {ok : unit | In_places__Site_plain.first_of pick f l v w === (if pick = 1 then In_places__Site_plain.earlier v w l else if In_places__Shapes_plain.is_more (In_places__Site_plain.lies f l v) (In_places__Site_plain.lies f l w) then true else v < w && not (In_places__Shapes_plain.is_more (In_places__Site_plain.lies f l w) (In_places__Site_plain.lies f l v)))} = In_places__Site_plain.first_of_def pick f l v w
let (in_places__Site_plain_no_one @ total) (pick : int) (f : In_places__Form_spec.place) (l : In_places__Form_spec.line list) (low : int) : {ok : unit | In_places__Site_plain.no_one pick f l low === (match In_places__Shapes_plain.after low l with None -> true | Some w -> not (In_places__Site_plain.can pick f l w) && In_places__Site_plain.no_one pick f l w)} = In_places__Site_plain.no_one_def pick f l low
let (in_places__Site_plain_no_better @ total) (pick : int) (f : In_places__Form_spec.place) (l : In_places__Form_spec.line list) (v : int) (low : int) : {ok : unit | In_places__Site_plain.no_better pick f l v low === (match In_places__Shapes_plain.after low l with None -> true | Some w -> (w = v || not (In_places__Site_plain.can pick f l w) || not (In_places__Site_plain.first_of pick f l w v)) && In_places__Site_plain.no_better pick f l v w)} = In_places__Site_plain.no_better_def pick f l v low
let (in_places__Site_plain_besides @ total) (f : In_places__Form_spec.place) (l : In_places__Form_spec.line list) (v : int) (low : int) : {ok : unit | In_places__Site_plain.besides f l v low === (match In_places__Shapes_plain.after low l with None -> 0Z | Some w -> Bigint.add (In_places__Site_plain.besides f l v w) (if w <> v && In_places__Shapes_plain.is_some (In_places__Site_plain.lies f l w) then 1Z else 0Z))} = In_places__Site_plain.besides_def f l v low
let (in_places__Site_plain_some_line @ total) (v : int) (l : In_places__Form_spec.line list) : {ok : unit | In_places__Site_plain.some_line v l === (match l with [] -> false | h :: later -> In_places__Site_plain.some_line v later || In_places__Shapes_plain.has v h)} = In_places__Site_plain.some_line_def v l
let (in_places__Site_plain_number_in @ total) (c : In_places__Shapes_plain.cell) : {ok : unit | In_places__Site_plain.number_in c === (match c with In_places__Shape_spec.M -> 0 | In_places__Shape_spec.N v -> (match Bigint.to_int_opt v with Some n -> n | None -> 0))} = In_places__Site_plain.number_in_def c
let (in_places__Site_plain_row_says @ total) (pick : int) (l : In_places__Form_spec.line list) (f : In_places__Form_spec.place) (r : In_places__Shapes_plain.cell list) : {ok : unit | In_places__Site_plain.row_says pick l f r === (match r with | [] -> false | state :: more -> (match more with | [] -> false | n :: more -> (match more with | [] -> false | share :: more -> (match more with | [] -> false | others :: more -> (match more with | [] -> if not (In_places__Site_plain.has_place f) then In_places__Shapes_plain.says state 3Z && In_places__Shapes_plain.says n 0Z && In_places__Shapes_plain.is_missing share && In_places__Shapes_plain.says others 0Z else if In_places__Site_plain.no_one pick f l 0 then In_places__Shapes_plain.says state 2Z && In_places__Shapes_plain.says n 0Z && In_places__Shapes_plain.is_missing share && In_places__Shapes_plain.says others 0Z else begin let v = In_places__Site_plain.number_in n in In_places__Shapes_plain.says state 1Z && In_places__Shapes_plain.says n (In_places__Shapes_plain.big v) && In_places__Site_plain.some_line v l && In_places__Site_plain.can pick f l v && In_places__Site_plain.no_better pick f l v 0 && In_places__Shapes_plain.is_share share (In_places__Site_plain.lies f l v) (In_places__Site_plain.all_of f) && In_places__Shapes_plain.says others (In_places__Site_plain.besides f l v 0) end | _ -> false)))))} = In_places__Site_plain.row_says_def pick l f r
let (in_places__Site_plain_answers @ total) (pick : int) (l : In_places__Form_spec.line list) (m : In_places__Form_spec.line list) (a : In_places__Shapes_plain.cell list list) : {ok : unit | In_places__Site_plain.answers pick l m a === (match m with [] -> (match a with [] -> true | _ -> false) | h :: later -> (match a with [] -> false | r :: rest -> In_places__Site_plain.row_says pick l h.In_places__Form_spec.place r && In_places__Site_plain.answers pick l later rest))} = In_places__Site_plain.answers_def pick l m a
END
# The same for the characters of a line.
cat > $out/letters.ml <<'END'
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
# A law for inputs that there are none of says nothing. So here are inputs, of any size that the rule allows, that meet the premises of the laws above.
cat > $out/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
(* A square with its corner at (0, 0), which has six things. *)
let (square @ total) (u : unit) : {o : Land_spec.outline | Land_plain.things_of o = 6Z && not (Land_plain.some_far o)} =
  let a = { Area_spec.x = 0Z; y = 0Z } in let b = { Area_spec.x = 1Z; y = 0Z } in let d = { Area_spec.x = 1Z; y = 1Z } in let e = { Area_spec.x = 0Z; y = 1Z } in
  let l3 = [ e ] in let l2 = d :: l3 in let l1 = b :: l2 in let r = a :: l1 in let p = [ r ] in let o = [ p ] in
  ghost_ (Land_plain.things_of_def o; Land_plain.things_of_def []; Land_plain.things_of_part_def p; Land_plain.things_of_part_def []; Land_plain.corners_of_def r; Land_plain.corners_of_def l1; Land_plain.corners_of_def l2; Land_plain.corners_of_def l3; Land_plain.corners_of_def [];
    Land_plain.some_far_def o; Land_plain.some_far_def []; Land_plain.part_far_def p; Land_plain.part_far_def []; Land_plain.ring_far_def r; Land_plain.ring_far_def l1; Land_plain.ring_far_def l2; Land_plain.ring_far_def l3; Land_plain.ring_far_def []; Land_plain.is_far_def a; Land_plain.is_far_def b; Land_plain.is_far_def d; Land_plain.is_far_def e); o
(* A question of section 2 with [n] watersheds that is not refused, for each number of them that the rule allows and each source. *)
let rec (lands_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) :
    {l : Area_spec.corner list list list option list | Areas_plain.lands_of_list l = n && Areas_plain.things_of_all l = Bigint.mul 6Z n && not (Areas_plain.one_far l)} =
  let l = if Bigint.( <= ) n 0Z then [] else (let o = square () in Some o :: lands_of (Bigint.sub n 1Z)) in ghost_ (Areas_plain.lands_of_list_def l; Areas_plain.things_of_all_def l; Areas_plain.one_far_def l); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (stored_of @ total) (l : Area_spec.corner list list list option list) : {s : Bigint.t option list | Areas_plain.same_long l s && not (Areas_plain.one_outside s)} =
  let s = (match l with [] -> [] | _ :: r -> Some 7Z :: stored_of r) in ghost_ (Areas_plain.same_long_def l s; Areas_plain.one_outside_def s; Plain.outside_def 0Z 7Z 100_000_000_000_000_000Z); s
let (met_areas @ total) (source : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 2Z}) (n : {n : Bigint.t | Bigint.( <= ) 0Z n && Bigint.( <= ) n 1_000_000Z}) :
    {q : Land_spec.sheds | q.Land_spec.source === source && Land_spec.many q.Land_spec.lands = n && Rule_plain.why_refused (Asked_form.Areas q) = 0Z} =
  let lands = lands_of n in let stored = stored_of lands in let q = { Land_spec.source; least = 0Z; lands; stored } in
  ghost_ (Areas_laws.lands_counted lands; Rule_plain.why_refused_def (Asked_form.Areas q); Rule_plain.refused_as_def (Areas_plain.bad_words q) (Areas_plain.too_many q) (Areas_plain.out_of_range q); Areas_plain.bad_words_def q; Areas_plain.too_many_def q; Areas_plain.out_of_range_def q;
    Plain.outside_def 0Z source 2Z; Plain.outside_def 0Z 0Z 100_000_000_000_000_000Z); q
(* The same for section 3, with as many settlements and wells as watersheds. *)
let rec (sheds_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) :
    {l : Land_spec.shed list | Villages_plain.how_many_sheds l = n && Villages_plain.things_of_sheds l = Bigint.mul 6Z n && not (Villages_plain.shed_outside l)} =
  let l = if Bigint.( <= ) n 0Z then [] else (let o = square () in { Land_spec.number = 1Z; land_ = o } :: sheds_of (Bigint.sub n 1Z)) in
  ghost_ (Villages_plain.how_many_sheds_def l; Villages_plain.things_of_sheds_def l; Villages_plain.shed_outside_def l; Plain.outside_def 1Z 1Z 1_000_000_000Z); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (places_of @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) : {l : Area_spec.corner option list | Villages_plain.how_many_places l = n && not (Villages_plain.place_outside l)} =
  let c = { Area_spec.x = 0Z; y = 0Z } in let l = if Bigint.( <= ) n 0Z then [] else Some c :: places_of (Bigint.sub n 1Z) in ghost_ (Villages_plain.how_many_places_def l; Villages_plain.place_outside_def l; Land_plain.is_far_def c); l
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let (met_villages @ total) (pick : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 1Z}) (among : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 1Z}) (n : {n : Bigint.t | Bigint.( <= ) 0Z n && Bigint.( <= ) n 10_000_000Z}) :
    {q : Land_spec.village | q.Land_spec.pick === pick && q.Land_spec.among === among && q.Land_spec.homes === q.Land_spec.wells && Villages_plain.how_many_sheds q.Land_spec.sheds = n && Villages_plain.how_many_places q.Land_spec.homes = n && Rule_plain.why_refused (Asked_form.Villages q) = 0Z} =
  let sheds = sheds_of n in let homes = places_of n in let wells = homes in let q = { Land_spec.pick; among; sheds; homes; wells } in
  ghost_ (Rule_plain.why_refused_def (Asked_form.Villages q); Rule_plain.refused_as_def (Villages_plain.no_words q) (Villages_plain.much q) (Villages_plain.out_of_reach q); Villages_plain.no_words_def q; Villages_plain.much_def q; Villages_plain.out_of_reach_def q;
    Plain.outside_def 0Z pick 1Z; Plain.outside_def 0Z among 1Z); q
END
voxc=$native/areas/voxc; strict="-O3 -w +228-222-226 -warn-error +228"; written="contract.ml words.ml older.ml letters.ml premises.ml"
# For each group a file with a line `module Name = In_places__Name` for each of its files. It is opened for them when they are compiled, so the name of a file in a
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
    ground/*|overlaps/*|near/*|outline/*|shapes/*|places/bytes_spec) shared+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
    *) own+=($b.ml); (cd $out; $voxc $strict "${set_[@]}" -c $b.ml) ;;
  esac
done
cp shape_chains/run.ml $out/; cd $out; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. The names at the end are those that it uses without one. The contract holds [reply], [question_in], [many], [on_side] and [crossing] by laws of
# their own, and native/overlaps proves in Lean what [area] and [shared] are.
"$python" -I -B $native/shape_chains/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml older.ml letters.ml -- plain.ml land_plain.ml areas_plain.ml villages_plain.ml rule_plain.ml answer_plain.ml kept_plain.ml -- \
  step_laws.ml land_spec.ml asked_form.ml handed.ml in_places__Shapes_plain.ml in_places__Site_plain.ml text_spec.ml text_laws.ml whole_laws.ml -- \
  Question_spec.reply Reading.question_in Land_spec.many Area_spec.area Area_spec.shared Number_spec.on_side Number_spec.crossing Areas_spec.judged_all Areas_spec.verdicts_out In_shapes__Map_spec.judged_all
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py, runner_test.py and long_lines.py did not run"; finish; }
# What stands in front of text_laws is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for g in $groups; do echo i${g#I}.cmx; done; for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "$(name $m).cmx"; done)); $voxc $strict "${cmx[@]}" run.ml -o shape_chains
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test long_lines; do "$python" -I -B -X pycache_prefix=$out/none $native/shape_chains/$t.py $out; done
if [ -e $native/shape_chains/against_reference.py ] && [ -d $native/../reference/shape_chains ]; then "$python" -I -B -X pycache_prefix=$out/none $native/shape_chains/against_reference.py 4 50; fi
finish
