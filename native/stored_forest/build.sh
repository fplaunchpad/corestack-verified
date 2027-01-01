#!/bin/bash -p
# Checks everything, links the runner to native/build/stored_forest/stored_forest, and tests it. order.txt has the files in their order: vox/ is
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/stored_forest; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec images/window_spec asked_spec stored_spec sheet_spec range_spec root_spec forest_spec question_spec index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/plain watershed_texts/place_laws images/common_plain images/common_laws reading_laws plain_range plain_forest rule_plain named_laws range_laws weather_laws feature_laws lead_laws side_laws walk_laws forest_laws rule_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws plain_stored word_laws stored_laws count_laws way_laws heart_laws node_laws said_laws"
[ "$(tr '\n' ' ' < stored_forest/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run
# here, and is held in the same way. What Lean proves speaks of the text of root_spec.ml: lean/check.py is a step of its own,
# and compares what Lean has read with lean/Said.txt by the two files of native/lean.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
6cb59a7f8a3cb31a641a494e6ec311a5d8080994f287e5077d71cc29bbf7c641 stored_forest/marks.py
d410e3b77bcd8f62f8c992ba899a15ea9860521ee8c836cb0bf7bd1e5675d695 stored_forest/model.py
0bae9126e2d6a7ca522ed1d29573bddadc9865c4348fa62a91ebbb99ab74bdb0 stored_forest/examples.py
f5ba9c759cf628890a0abe98c998a1fa7a66ad00593994bd7a0e1015c8db23f2 stored_forest/effects.py
07f9c7c5f63a4560a83d7620f2528c6e68050204cca5cfffac72d1d416bc0bdb stored_forest/runner_test.py
c16b28e49df670df69ffbb02496f00adf428454e09f6d2418f150baaa4f77f8b stored_forest/breaks.py
a4649a81267dbc6c5bb27d262230f690e9e076fe858788b17cc2aff4e2b12720 stored_forest/root_spec.ml
a3e7267d3e043f2698b3b24cb43f2e21023a2be37643ea9006116bf876e6a1bc stored_forest/lean/Root.lean
594c292660e86f0ec0cfebc9e57fcacda0d33efbd4ebcf159b5910780248d68f stored_forest/lean/check.py
edf96f92c00cdf3d0560bbe5921374cb71c18067b8f6bfe50308cf0dca210ae1 stored_forest/lean/Said.txt
be57340803a9638287572715381f6d4398b5c4096b4080c5a859390083b57411 lean/look.py
a4f1fd9a12ea1cb9c8664832158c128e326da6613407a404b391c5b953c877fc lean/Look.lean
END
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/stored_forest/'; grep -E '^(zones|watershed_texts|images)/' stored_forest/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / stored_forest/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo lean; echo __pycache__)
strange=$(ls -A stored_forest | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
strange=$(ls -A stored_forest/lean | grep -v -x -F -e Root.lean -e Said.txt -e check.py -e __pycache__ || true); [ -z "$strange" ] || { echo "a file in lean that build.sh does not know: $strange"; exit 1; }
for f in stored_forest images watershed_texts zones areas trusted.py $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#stored_forest/#' stored_forest/order.txt) stored_forest/run.ml stored_forest/{marks,model,examples,effects,runner_test,breaks}.py stored_forest/lean stored_forest/lean/{Root.lean,Said.txt,check.py}; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden, and for
# classes of OCaml, whose word stands in many comments here.
twice=$(sed 's#.*/##' stored_forest/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat stored_forest/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / stored_forest/order.txt) run; do f=stored_forest/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' stored_forest/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 stored_forest/run.ml)
[ "${run_sum%% *}" = 820e767ad1fc5a027268a590175021ad6137b615b5a16b486921de56c17d9ec6 ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# The files that come from native/watershed_texts and native/images are used as they are there: these are the texts that were read.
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
END
# The second program by another author is compared by against_reference.py. The build does not run it. It may be here with the one text that was read, whose
# checksum stands behind [reference=], and with no other.
reference=d8455c687658bf0091c35715eaf7db047b3dcc6404baea8cc6b7181d9c913304
if [ -e stored_forest/against_reference.py ] || [ -L stored_forest/against_reference.py ]; then
  sum=$(shasum -a 256 stored_forest/against_reference.py | cut -d ' ' -f 1); [ -n "$reference" ] && [ ! -L stored_forest/against_reference.py ] && [ "$sum" = "$reference" ] || { echo "against_reference.py is another one: $sum"; exit 1; }; fi
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' stored_forest/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws that a reader of the
# figures expects. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/stored_forest/contract.ml <<'END'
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
let (field_of @ total) (left : Bigint.t) (right : Bigint.t) (below : Bigint.t) (above : Bigint.t) : Asked_spec.place = { Asked_spec.left; right; below; above }
let (four_of @ total) (lower_left : Bigint.t option) (lower_right : Bigint.t option) (upper_left : Bigint.t option) (upper_right : Bigint.t option) : Asked_spec.four = { Asked_spec.lower_left; lower_right; upper_left; upper_right }
let (image_of @ total) (taken : Bigint.t) (quantities : Asked_spec.four list) : Asked_spec.image = { Asked_spec.taken; quantities }
let (split_of @ total) (feature : Bigint.t) (limit : Bigint.t) (at_most : Bigint.t) (beyond : Bigint.t) : Asked_spec.split = { Asked_spec.feature; limit; at_most; beyond }
let (leaf_of @ total) (v : Bigint.t) : Asked_spec.node = Asked_spec.Leaf v
let (node_of @ total) (s : Asked_spec.split) : Asked_spec.node = Asked_spec.Split s
let (node_is @ total) (v : Asked_spec.node) : bool = match v with Asked_spec.Leaf _ | Asked_spec.Split _ -> true
let (tree_of @ total) (nodes : Asked_spec.node list) : Asked_spec.tree = { Asked_spec.nodes }
let (forest_of @ total) (zone : Bigint.t) (trees : Asked_spec.tree list) : Asked_spec.forest = { Asked_spec.zone; trees }
let (pixel_of @ total) (x : Bigint.t) (y : Bigint.t) (b1 : Bigint.t option) (b2 : Bigint.t option) (b3 : Bigint.t option) (b4 : Bigint.t option) (b5 : Bigint.t option) (b6 : Bigint.t option) (b7 : Bigint.t option) (heat : Bigint.t option) : Asked_spec.pixel =
  { Asked_spec.x; y; b1; b2; b3; b4; b5; b6; b7; heat }
let (question_of @ total) (leave : bool) (scale : Asked_spec.scale) (time : Bigint.t) (place : Asked_spec.place) (zones : Bigint.t list) (images : Asked_spec.image list) (forests : Asked_spec.forest list) (pixels : Asked_spec.pixel list) : Asked_spec.question =
  { Asked_spec.leave; scale; time; place; zones; images; forests; pixels }
let (part_of @ total) (heavy : Bigint.t) (adds : Bigint.t) (known : Bigint.t) : Plain_forest.part = { Plain_forest.heavy; adds; known }

(* The types of a sheet and of a stored text. A sheet is what a line says: a question in which each tree is a list of nodes or a text. *)
let (stored_text_of @ total) (l : int list) : Stored_spec.signs = l
let (listed_of @ total) (v : Asked_spec.tree) : Sheet_spec.given = Sheet_spec.Listed v
let (stored_of @ total) (w : Stored_spec.signs) : Sheet_spec.given = Sheet_spec.Stored w
let (given_is @ total) (g : Sheet_spec.given) : bool = match g with Sheet_spec.Listed _ | Sheet_spec.Stored _ -> true
let (given_forest_of @ total) (of_zone : Bigint.t) (given : Sheet_spec.given list) : Sheet_spec.given_forest = { Sheet_spec.of_zone; given }
let (sheet_of @ total) (short : bool) (sizes : Asked_spec.scale) (at : Bigint.t) (field : Asked_spec.place) (near : Bigint.t list) (days : Asked_spec.image list) (stock : Sheet_spec.given_forest list) (seen : Asked_spec.pixel list) : Sheet_spec.sheet =
  { Sheet_spec.short; sizes; at; field; near; days; stock; seen }
let (unused_of @ total) (size : Stored_spec.signs) (error : Stored_spec.signs) : Plain_stored.unused = { Plain_stored.size; error }
let (end_of @ total) (end_unused : Plain_stored.unused) (leaf : Stored_spec.signs) : Plain_stored.drawn = Plain_stored.End { Plain_stored.end_unused; leaf }
let (fork_of @ total) (unused : Plain_stored.unused) (mean : Stored_spec.signs) (asks : Stored_spec.signs) (at_limit : Stored_spec.signs) (low : Plain_stored.drawn) (high : Plain_stored.drawn) : Plain_stored.drawn =
  Plain_stored.Fork ({ Plain_stored.unused; mean; asks; at_limit }, low, high)
let (drawn_is @ total) (d : Plain_stored.drawn) : bool = match d with Plain_stored.End _ | Plain_stored.Fork (_, _, _) -> true
let (picture_of @ total) (image : Stored_spec.signs) (tree : Plain_stored.drawn) : Plain_stored.picture = { Plain_stored.image; tree }

(* The format: a line that is written for a sheet is read as this one, and a line in which a sheet is read is written for it. A line has room for 17 quantities in each
   weather image and for the characters 0 to 255 in each text, so [is_whole] asks for that. *)
let (written_is_read @ total) (s : {s : Sheet_spec.sheet | Sheet_spec.is_whole s}) : {u : unit | Sheet_spec.reading (Sheet_spec.written s) === Some s} = Reading_laws.written_is_read s
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Sheet_spec.reading l with Some s -> l === Sheet_spec.written s && Sheet_spec.is_whole s | None -> true} = Reading_laws.read_is_written l
(* What is given for the words of a question is right for it, and nothing else is. The sheet of a question has its trees as lists of nodes. *)
let (right_for_it @ total) (q : {q : Asked_spec.question | Asked_spec.is_even q}) :
    {u : unit | Heart_laws.reply_to q === Question_spec.reply (Sheet_spec.written (Heart_laws.sheet_of q)) && Rule_plain.right_for q (Heart_laws.reply_to q)} =
  Heart_laws.reply_to_def q; Heart_laws.replied q; Rule_laws.answer_right q
let (no_other_for_it @ total) (q : {q : Asked_spec.question | Asked_spec.is_even q}) (a : {a : Bigint.t option list | Rule_plain.right_for q a}) : {u : unit | a === Heart_laws.reply_to q} =
  Heart_laws.replied q; Rule_laws.answer_right q; Rule_laws.answer_one q a (Heart_laws.reply_to q)

(* {1 The trees as text}  A picture is a tree with all words of its text: [text_of] writes it, and [list_of] makes its list of nodes. *)

(* A text that is written for a picture is read as the list of its nodes. *)
let (picture_is_read @ total) (p : {p : Plain_stored.picture | Plain_stored.is_picture p}) : {u : unit | Stored_spec.nodes_said (Plain_stored.text_of p) === Some (Plain_stored.list_of 0Z p.Plain_stored.tree [])} = Stored_laws.text_there p
(* A text in which nodes are read is the text of this picture, sign by sign, and the nodes are those of its tree. *)
let (read_is_a_picture @ total) (w : Stored_spec.signs) :
    {p : Plain_stored.picture | match Stored_spec.nodes_said w with Some nodes -> Plain_stored.is_picture p && w === Plain_stored.text_of p && nodes === Plain_stored.list_of 0Z p.Plain_stored.tree [] | None -> true} = Stored_laws.text_back w
(* The answer to a line with texts is the answer to the question with the lists of nodes that they say. *)
let (texts_as_lists @ total) (s : {s : Sheet_spec.sheet | Sheet_spec.is_whole s}) :
    {u : unit | Asked_spec.is_even (Sheet_spec.question_of s) && Question_spec.reply (Sheet_spec.written s) === Heart_laws.reply_to (Sheet_spec.question_of s)} = Heart_laws.texts_as_lists s
(* With a text that says no list, the answer is the name of a refusal alone: 17, or the one before it that holds too. *)
let (unread_refused @ total) (s : {s : Sheet_spec.sheet | Sheet_spec.is_whole s && Heart_laws.stock_unread s.Sheet_spec.stock}) :
    {u : unit | let q = Sheet_spec.question_of s in let why = Common_plain.first_reason (Plain_range.checks_of q) in
      Question_spec.reply (Sheet_spec.written s) === [ Some why ] && Bigint.( <= ) 11Z why && Bigint.( <= ) why 17Z
      && (Bigint.( = ) why 17Z || Bigint.( <= ) 101Z (Plain_range.amount_of q.Asked_spec.images) || Bigint.( <= ) 21Z (Plain_range.amount_of q.Asked_spec.zones) || Bigint.( <= ) 21Z (Plain_range.amount_of q.Asked_spec.forests) || Plain_range.bad_scene q.Asked_spec.pixels
        || Plain_range.bad_moment q.Asked_spec.time || Plain_range.bad_times q.Asked_spec.images || Plain_range.bad_weather q.Asked_spec.images || Plain_range.bad_place q.Asked_spec.place || Plain_range.some_outside q.Asked_spec.place q.Asked_spec.pixels
        || Plain_range.bad_zones q.Asked_spec.zones || Plain_range.bad_zones (Plain_range.zones_with q.Asked_spec.forests))} = Heart_laws.unread_refused s
(* The numbers in a text count by the places of their digits, a number that is not used has digits and at most one point, and a name leads to a place
   exactly when it stands there in the list: each of the 26 is found, and nothing else. *)
let (numbers_count @ total) (p : {p : Bigint.t | Bigint.( <= ) 0Z p}) (w : Stored_spec.signs) : {u : unit | Stored_spec.decimal p w === Plain_stored.plain_decimal p w} = Count_laws.decimal_is p w
let (unused_are @ total) (w : Stored_spec.signs) : {u : unit | Stored_spec.is_loose w === Plain_stored.plain_loose w} = Count_laws.loose_is w
let (names_are @ total) (n : Bigint.t) (w : Stored_spec.signs) : {u : unit | (Stored_spec.feature_of w === Some n) === (Plain_stored.name_at n (Stored_spec.names ()) === Some w)} = Count_laws.all_found n w

(* {1 The way through a tree}  For each pixel and each tree that is not refused there is a way: it begins at node 0, at each split it goes on as the pixel answers the question, it
   goes to later nodes only, so it never comes back, and it ends at a leaf. *)
let (a_way_ends @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (v : {v : Asked_spec.tree | not (Plain_range.bad_tree v)}) :
    {w : Bigint.t list | let l = v.Asked_spec.nodes in let e = Way_laws.last_of w in let n = Plain_range.amount_of l in Way_laws.is_way q p l 0Z w && Way_laws.goes_forward n w && Bigint.( <= ) 0Z e && Bigint.( < ) e n && Plain_forest.is_leaf_of q p l e
      && Plain_forest.leaf_sum q p l n === Plain_forest.number_of (Plain_forest.node_at l e)} = Way_laws.way_told q p v
(* It is the only one, and its leaf is the only one that is on no wrong side. *)
let (no_other_way @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (v : {v : Bigint.t list | Way_laws.is_way q p l 0Z v}) (w : {w : Bigint.t list | Way_laws.is_way q p l 0Z w}) : {u : unit | v === w} = Way_laws.one_way q p l 0Z v w
let (one_leaf @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (v : {v : Asked_spec.tree | not (Plain_range.bad_tree v)}) :
    {u : unit | Plain_forest.leaves_among q p v.Asked_spec.nodes (Plain_range.amount_of v.Asked_spec.nodes) === 1Z} = let _ = Way_laws.way_told q p v in ()
let (no_other_leaf @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (v : {v : Asked_spec.tree | not (Plain_range.bad_tree v)}) (w : {w : Bigint.t list | Way_laws.is_way q p v.Asked_spec.nodes 0Z w})
    (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Plain_range.amount_of v.Asked_spec.nodes) && Plain_forest.is_leaf_of q p v.Asked_spec.nodes i}) : {u : unit | i === Way_laws.last_of w} = Way_laws.no_other_leaf q p v w i
(* The second statement follows no way: a leaf is that of the pixel when no split has it on the side to which the answer does not lead. This is the leaf to which the answers lead. *)
let (sides_and_way @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (v : {v : Asked_spec.tree | not (Plain_range.bad_tree v)}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( < ) i (Plain_range.amount_of v.Asked_spec.nodes) && Lead_laws.is_leaf (Plain_forest.node_at v.Asked_spec.nodes i)}) :
    {u : unit | Plain_forest.is_leaf_of q p v.Asked_spec.nodes i === Lead_laws.leads q p v.Asked_spec.nodes 0Z i} = Way_laws.sides_and_way q p v i

(* Each node but node 0 is named by one split, and once. *)
let (named_once @ total) (v : {v : Asked_spec.tree | not (Plain_range.bad_tree v)}) (k : {k : Bigint.t | Bigint.( <= ) 1Z k && Bigint.( < ) k (Plain_range.amount_of v.Asked_spec.nodes)}) : {u : unit | Plain_range.times_named k v.Asked_spec.nodes === 1Z} = Way_laws.named_once v k

(* {1 The root}  Feature 0 is (2 near + 1 - the root of D) / 2. It is at most the limit exactly when 2 near + 1 - 2 limit is at most the root of D. For a limit that it is not above,
   this number is below each fraction whose square is above D; for a limit that it is above, it is above each fraction from 0 on whose square is at most D. Both can not hold at once. *)
let (below_the_root @ total) (red : {r : Bigint.t | Bigint.( <= ) 0Z r}) (near : Bigint.t) (limit : {l : Bigint.t | not (Plain_forest.root_above red near l)}) (u : {u : Bigint.t | Bigint.( <= ) 0Z u})
    (v : {v : Bigint.t | Bigint.( < ) 0Z v && Bigint.( < ) (Bigint.( * ) (Way_laws.below_root red near) (Bigint.( * ) v v)) (Bigint.( * ) u u)}) : {ok : unit | Bigint.( < ) (Bigint.( * ) (Way_laws.compared near limit) v) (Bigint.( * ) 1_000_000_000Z u)} =
  Way_laws.not_above_root red near limit u v
let (above_the_root @ total) (red : Bigint.t) (near : Bigint.t) (limit : {l : Bigint.t | Plain_forest.root_above red near l}) (u : {u : Bigint.t | Bigint.( <= ) 0Z u})
    (v : {v : Bigint.t | Bigint.( < ) 0Z v && Bigint.( <= ) (Bigint.( * ) u u) (Bigint.( * ) (Way_laws.below_root red near) (Bigint.( * ) v v))}) : {ok : unit | Bigint.( < ) (Bigint.( * ) 1_000_000_000Z u) (Bigint.( * ) (Way_laws.compared near limit) v)} =
  Way_laws.above_root red near limit u v
(* The text that lean/Root.lean speaks of says the same as the second statement. *)
let (for_lean @ total) (red : Bigint.t) (near : Bigint.t) (limit : Bigint.t) : {u : unit | Root_spec.root_at_most red near limit === not (Plain_forest.root_above red near limit)} = Feature_laws.root_is red near limit

(* {1 What a reader would expect} *)

(* A question about many pixels gives each what a question about this pixel alone gives, and that one is not refused. *)
let (pixel_alone @ total) (q : {q : Asked_spec.question | Heart_laws.is_asked q}) : {u : unit | Heart_laws.all_asked q q.Asked_spec.pixels && Heart_laws.reply_to q === Some 0Z :: Heart_laws.each_alone q q.Asked_spec.pixels} = Heart_laws.pixel_alone q
(* The number lies between the lowest and the highest leaf that is kept for the zone, each scaled and rounded as the answer is. *)
let (within_leaves @ total) (q : {q : Asked_spec.question | Heart_laws.is_asked q}) (p : {p : Asked_spec.pixel | q.Asked_spec.pixels === [ p ]}) (zone : {z : Bigint.t | Plain_forest.first_zone q === Some z}) (low : Bigint.t)
    (high : {h : Bigint.t | Heart_laws.zone_within low h zone q.Asked_spec.forests}) (least : {r : Bigint.t | Plain.is_nearest (Bigint.( * ) low q.Asked_spec.scale.Asked_spec.a) q.Asked_spec.scale.Asked_spec.b r})
    (most : {r : Bigint.t | Plain.is_nearest (Bigint.( * ) high q.Asked_spec.scale.Asked_spec.a) q.Asked_spec.scale.Asked_spec.b r}) :
    {u : unit | match Heart_laws.number_in (Heart_laws.reply_to q) with None -> true | Some n -> Bigint.( <= ) least n && Bigint.( <= ) n most} = Heart_laws.within_leaves q p zone low high least most
(* The number is between the ends of the range of a leaf, -10^9 and 10^9, scaled and rounded as the answer is. *)
let (within_range @ total) (q : {q : Asked_spec.question | Heart_laws.is_asked q}) (p : {p : Asked_spec.pixel | q.Asked_spec.pixels === [ p ]}) (zone : {z : Bigint.t | Plain_forest.first_zone q === Some z})
    (least : {r : Bigint.t | Plain.is_nearest (Bigint.( * ) (-1_000_000_000Z) q.Asked_spec.scale.Asked_spec.a) q.Asked_spec.scale.Asked_spec.b r}) (most : {r : Bigint.t | Plain.is_nearest (Bigint.( * ) 1_000_000_000Z q.Asked_spec.scale.Asked_spec.a) q.Asked_spec.scale.Asked_spec.b r}) :
    {u : unit | match Heart_laws.number_in (Heart_laws.reply_to q) with None -> true | Some n -> Bigint.( <= ) least n && Bigint.( <= ) n most} =
  Heart_laws.within_range q p zone least most
(* A quantity of the weather lies between the means of the cells that count: it is at most each limit from the highest on, and above each limit below the lowest. *)
let (quantity_within @ total) (q : {q : Asked_spec.question | Asked_spec.is_even q && not (Plain_range.bad_place q.Asked_spec.place)}) (p : {p : Asked_spec.pixel | not (Plain_range.some_outside q.Asked_spec.place [ p ])})
    (n : {n : Bigint.t | Bigint.( <= ) 9Z n && Bigint.( <= ) n 25Z}) (low : Bigint.t) (high : Bigint.t) (limit : Bigint.t) :
    {u : unit | let l = Plain_forest.parts_of q p (Bigint.( - ) n 9Z) in (not (Heart_laws.all_below high l && Bigint.( <= ) high limit) || not (Plain_forest.is_above q p n limit))
      && (not (Heart_laws.all_above low l && Bigint.( < ) limit low && not (Plain_forest.all_empty l)) || Plain_forest.is_above q p n limit)} = Heart_laws.quantity_within q p n low high limit
(* The trees of a forest in another order give the same answer, also when it is a refusal: [v] at any place among the others does what it does in front. *)
let (order_of_trees @ total) (q : {q : Asked_spec.question | Asked_spec.is_even q}) (zone : Bigint.t) (k : Bigint.t) (v : Asked_spec.tree) (l : Asked_spec.tree list) (rest : Asked_spec.forest list) :
    {u : unit | Asked_spec.is_even (Heart_laws.with_trees q zone (v :: l) rest) && Heart_laws.reply_to (Heart_laws.with_trees q zone (Heart_laws.put_at k v l) rest) === Heart_laws.reply_to (Heart_laws.with_trees q zone (v :: l) rest)} =
  Heart_laws.order_of_trees q zone k v l rest
(* These change nothing, when neither question is refused: an image outside the day, a forest of another zone than the first, and the zones behind the first. *)
let (other_day @ total) (q : {q : Asked_spec.question | Heart_laws.is_asked q}) (k : Bigint.t)
    (i : {i : Asked_spec.image | not (Plain_forest.in_day q.Asked_spec.time i.Asked_spec.taken) && Heart_laws.is_asked (Heart_laws.with_images q (Heart_laws.put_at k i q.Asked_spec.images))}) :
    {u : unit | Heart_laws.reply_to (Heart_laws.with_images q (Heart_laws.put_at k i q.Asked_spec.images)) === Heart_laws.reply_to q} = Heart_laws.other_day q k i
let (other_forest @ total) (q : {q : Asked_spec.question | Heart_laws.is_asked q}) (k : Bigint.t)
    (f : {f : Asked_spec.forest | Heart_laws.is_asked (Heart_laws.with_forests q (Heart_laws.put_at k f q.Asked_spec.forests)) && (match q.Asked_spec.zones with [] -> true | z :: _ -> not (f.Asked_spec.zone === z))}) :
    {u : unit | Heart_laws.reply_to (Heart_laws.with_forests q (Heart_laws.put_at k f q.Asked_spec.forests)) === Heart_laws.reply_to q} = Heart_laws.other_forest q k f
let (later_zones @ total) (q : Asked_spec.question) (z : Bigint.t) (l : {l : Bigint.t list | Heart_laws.is_asked (Heart_laws.with_zones q (z :: l))}) (m : {m : Bigint.t list | Heart_laws.is_asked (Heart_laws.with_zones q (z :: m))}) :
    {u : unit | Heart_laws.reply_to (Heart_laws.with_zones q (z :: l)) === Heart_laws.reply_to (Heart_laws.with_zones q (z :: m))} = Heart_laws.later_zones q z l m
(* Where [short] = none gives a number, [leave] gives the same. *)
let (leave_same @ total) (q : {q : Asked_spec.question | Heart_laws.is_asked q && not q.Asked_spec.leave && not (Heart_laws.number_in (Heart_laws.reply_to q) === None)}) (p : {p : Asked_spec.pixel | q.Asked_spec.pixels === [ p ]}) :
    {u : unit | Heart_laws.is_asked (Heart_laws.leaving q) && Heart_laws.reply_to (Heart_laws.leaving q) === Heart_laws.reply_to q} = Heart_laws.leave_same q p

(* {1 Step by step, in the numbers of the question}  From the words of a line to the reply for a pixel. What a node may be, the way at a split, a missing number and the order of the words are said here in numbers, so that a
   change that is made alike in both statements and in their laws is refused by a law, and not only by the text of the words below. From here on Bigint is open, for the signs of arithmetic. *)
open Bigint
(* The node at place [i] of [n] in front of the others: a leaf from -10^9 to 10^9, or a split of feature 0 to 25 at a limit from -10^18 to 10^18, whose two nodes stand behind it in the tree. *)
let (node_told @ total) (n : t) (i : t) (r : Asked_spec.node list) (leaf : t) (s : Asked_spec.split) :
    {ok : unit | Range_spec.nodes_in n i [] && Range_spec.nodes_in n i (Asked_spec.Leaf leaf :: r) === ((0Z - 1_000_000_000Z) <= leaf && leaf <= 1_000_000_000Z && Range_spec.nodes_in n (i + 1Z) r)
      && Range_spec.nodes_in n i (Asked_spec.Split s :: r) === (0Z <= s.Asked_spec.feature && s.Asked_spec.feature <= 25Z && (0Z - 1_000_000_000_000_000_000Z) <= s.Asked_spec.limit && s.Asked_spec.limit <= 1_000_000_000_000_000_000Z
        && i < s.Asked_spec.at_most && s.Asked_spec.at_most < n && i < s.Asked_spec.beyond && s.Asked_spec.beyond < n && Range_spec.nodes_in n (i + 1Z) r)} = Node_laws.node_told n i r leaf s
(* A tree has 1 to 100,000 nodes, and the splits name each node but the first once. A forest has 1 to 1,000 trees. *)
let (tree_told @ total) (v : Asked_spec.tree) (r : Asked_spec.tree list) :
    {ok : unit | let n = Node_laws.length v.Asked_spec.nodes in Range_spec.trees_in [] && Range_spec.trees_in (v :: r) === (1Z <= n && n <= 100_000Z && Range_spec.nodes_in n 0Z v.Asked_spec.nodes && not (Plain_range.some_misnamed (n - 1Z) v.Asked_spec.nodes) && Range_spec.trees_in r)} = Node_laws.tree_told v r
let (forest_told @ total) (f : Asked_spec.forest) (r : Asked_spec.forest list) :
    {ok : unit | let n = Node_laws.length f.Asked_spec.trees in Range_spec.forests_in [] && Range_spec.forests_in (f :: r) === (1Z <= n && n <= 1_000Z && Range_spec.trees_in f.Asked_spec.trees && Range_spec.forests_in r)} = Node_laws.forest_told f r
(* [walk f i k l] has the nodes [l] from node [i] on, and node [k] is the next one of the way. A node in front of it is passed over, a leaf ends the way, and a split goes on to its first node when
   the feature is at most the limit, and else to its second. *)
let (way_told @ total) (f : Forest_spec.feature_value list) (i : t) (k : t) (leaf : t) (s : Asked_spec.split) (r : Asked_spec.node list) :
    {ok : unit | (i < k || Forest_spec.walk f i k (Asked_spec.Leaf leaf :: r) === Some leaf) && (not (i < k) || Forest_spec.walk f i k (Asked_spec.Leaf leaf :: r) === Forest_spec.walk f (i + 1Z) k r) && (not (i < k) || Forest_spec.walk f i k (Asked_spec.Split s :: r) === Forest_spec.walk f (i + 1Z) k r)
      && (i < k || Forest_spec.walk f i k (Asked_spec.Split s :: r) === Forest_spec.walk f (i + 1Z) (if Forest_spec.at_most_limit (Forest_spec.feature_at s.Asked_spec.feature f) s.Asked_spec.limit then s.Asked_spec.at_most else s.Asked_spec.beyond) r)} = Node_laws.way_told f i k leaf s r
(* Each tree adds the leaf of its way, which begins at node 0, once. *)
let (tree_adds @ total) (f : Forest_spec.feature_value list) (v : Asked_spec.tree) (r : Asked_spec.tree list) (sum : t) :
    {ok : unit | Forest_spec.over_trees f [] sum = sum && Forest_spec.over_trees f (v :: r) sum = Forest_spec.over_trees f r (match Forest_spec.walk f 0Z 0Z v.Asked_spec.nodes with Some leaf -> sum + leaf | None -> sum)} = Node_laws.tree_adds f v r sum
(* When each of features 0 to 8 is at most a limit in billionths, in the eight stored numbers. Two bands u and v have (u - v) / (u + v), or 0 when both are 0. Feature 0 is above x when s = 2 B5 + 1 - 2 x is
   above 0 and its square above (2 B5 - 1)^2 + 8 B4. *)
let (features_told @ total) (v : Forest_spec.bands) (l : Forest_spec.feature_value list) (limit : t) :
    {ok : unit | let two (a : t) (b : t) : bool = if a + b = 0Z then 0Z <= limit else (a - b) * 1_000_000_000Z <= limit * (a + b) in let is (n : t) = Forest_spec.at_most_limit (Forest_spec.feature_at n (Forest_spec.nine v l)) limit in
      let b1 = v.Forest_spec.v1 in let b2 = v.Forest_spec.v2 in let b3 = v.Forest_spec.v3 in let b4 = v.Forest_spec.v4 in let b5 = v.Forest_spec.v5 in let b6 = v.Forest_spec.v6 in let b7 = v.Forest_spec.v7 in
      let s0 = 1_000_000_000Z * (2Z * b5 + 1Z) - 2Z * limit in is 0Z === not (0Z < s0 && 1_000_000_000_000_000_000Z * ((2Z * b5 - 1Z) * (2Z * b5 - 1Z) + 8Z * b4) < s0 * s0)
      && is 1Z === two b5 b6 && is 2Z === two b5 b4 && is 3Z === two b3 b5 && is 4Z === (3Z * (b5 - b4) * 1_000_000_000Z <= limit * (2Z * (b5 + b4) + 1Z)) && is 5Z === two b6 b5 && is 6Z === two b5 b7
      && is 7Z === ((356Z * b1 + 130Z * b2 + 373Z * b3 + 85Z * b4 + 72Z * b5 - 18Z) * 1_000_000_000Z <= limit * 1_016Z) && is 8Z === ((341_802Z * v.Forest_spec.v8 + 14_900_000_000Z) * 10Z <= limit)} = Node_laws.features_told v l limit
(* An image is of the day of the pixels from 12 hours before them on, and up to and without 12 hours after them. Only such an image adds its numbers, each to its own cell of its own quantity, and a missing one adds nothing. *)
let (image_adds @ total) (time : t) (i : Asked_spec.image) (r : Asked_spec.image list) (day : Forest_spec.held_four list) (h : Forest_spec.held_four) (d : Forest_spec.held_four list) (v : Asked_spec.four) (l : Asked_spec.four list) :
    {u : unit | let more (h : Forest_spec.held) (v : t option) : Forest_spec.held = (match v with None -> h | Some v -> { Forest_spec.total = h.Forest_spec.total + v; count = h.Forest_spec.count + 1Z }) in
      Forest_spec.day_over time [] day === day && Forest_spec.day_over time (i :: r) day === Forest_spec.day_over time r (if time - 43_200_000Z <= i.Asked_spec.taken && i.Asked_spec.taken < time + 43_200_000Z then Forest_spec.with_image day i.Asked_spec.quantities else day)
      && Forest_spec.with_image (h :: d) (v :: l)
        === { Forest_spec.h1 = more h.Forest_spec.h1 v.Asked_spec.lower_left; h2 = more h.Forest_spec.h2 v.Asked_spec.lower_right; h3 = more h.Forest_spec.h3 v.Asked_spec.upper_left; h4 = more h.Forest_spec.h4 v.Asked_spec.upper_right } :: Forest_spec.with_image d l} = Said_laws.image_adds time i r day h d v l
(* The weight of a cell is the piece on the other side of the pixel. A cell with a weight and a number adds weight times mean to the sum top / low, and one without a weight changes nothing. *)
let (cell_adds @ total) (p : Asked_spec.place) (x : t) (y : t) (z : Forest_spec.line) (w : t) (h : Forest_spec.held) :
    {u : unit | Forest_spec.weights_of p x y === { Forest_spec.w1 = (p.Asked_spec.right - x) * (p.Asked_spec.above - y); w2 = (x - p.Asked_spec.left) * (p.Asked_spec.above - y); w3 = (p.Asked_spec.right - x) * (y - p.Asked_spec.below); w4 = (x - p.Asked_spec.left) * (y - p.Asked_spec.below) }
      && (let n = Forest_spec.with_cell z w h in let s = z.Forest_spec.sum in if w = 0Z then n === z else if h.Forest_spec.count = 0Z then n.Forest_spec.sum === s && n.Forest_spec.weight = z.Forest_spec.weight && n.Forest_spec.lost
        else n.Forest_spec.sum.Forest_spec.top = s.Forest_spec.top * h.Forest_spec.count + w * h.Forest_spec.total * s.Forest_spec.low && n.Forest_spec.sum.Forest_spec.low = s.Forest_spec.low * h.Forest_spec.count && n.Forest_spec.weight = z.Forest_spec.weight + w)} = Said_laws.cell_adds p x y z w h
(* A quantity is missing: without [leave] when one cell with a weight has no number, and always when no cell has both. *)
let (quantity_missing @ total) (leave : bool) (w : {w : Forest_spec.weights | 0Z <= w.Forest_spec.w1 && 0Z <= w.Forest_spec.w2 && 0Z <= w.Forest_spec.w3 && 0Z <= w.Forest_spec.w4}) (h : Forest_spec.held_four) :
    {u : unit | let gap (w : t) (h : Forest_spec.held) : bool = w <> 0Z && h.Forest_spec.count = 0Z in let both (w : t) (h : Forest_spec.held) : bool = w <> 0Z && h.Forest_spec.count <> 0Z in
      (Forest_spec.between_four leave w h === None) === ((not leave && (gap w.Forest_spec.w1 h.Forest_spec.h1 || gap w.Forest_spec.w2 h.Forest_spec.h2 || gap w.Forest_spec.w3 h.Forest_spec.h3 || gap w.Forest_spec.w4 h.Forest_spec.h4))
        || not (both w.Forest_spec.w1 h.Forest_spec.h1 || both w.Forest_spec.w2 h.Forest_spec.h2 || both w.Forest_spec.w3 h.Forest_spec.h3 || both w.Forest_spec.w4 h.Forest_spec.h4))} = Said_laws.quantity_missing leave w h
(* The reasons for a pixel in their order: 3 when one of its eight stored numbers is missing, 4 when no image is of its day, 5 when a quantity is missing, and else 0. It has a number exactly with 0. *)
let (reason_told @ total) (q : Asked_spec.question) (day : Forest_spec.held_four list) (some : bool) (trees : Asked_spec.tree list) (p : Asked_spec.pixel) :
    {u : unit | let gone (v : t option) : bool = (match v with None -> true | Some _ -> false) in let a = Forest_spec.pixel_told q day some trees p in
      a.Forest_spec.why = (if gone p.Asked_spec.b1 || gone p.Asked_spec.b2 || gone p.Asked_spec.b3 || gone p.Asked_spec.b4 || gone p.Asked_spec.b5 || gone p.Asked_spec.b6 || gone p.Asked_spec.b7 || gone p.Asked_spec.heat then 3Z else if not some then 4Z
        else (match Forest_spec.quantities_at q.Asked_spec.leave (Forest_spec.weights_of q.Asked_spec.place p.Asked_spec.x p.Asked_spec.y) day with None -> 5Z | Some _ -> 0Z))
      && gone a.Forest_spec.number === (a.Forest_spec.why <> 0Z)} = Said_laws.reason_told q day some trees p
(* The number n is the whole number nearest to the sum of the leaves over the number of the trees, times a / b, and a half goes up. *)
let (mean_told @ total) (q : {q : Asked_spec.question | 1Z <= q.Asked_spec.scale.Asked_spec.b}) (day : Forest_spec.held_four list) (some : bool) (trees : {l : Asked_spec.tree list | 1Z <= Node_laws.length l}) (p : Asked_spec.pixel) :
    {u : unit | match (Forest_spec.pixel_told q day some trees p).Forest_spec.number with
      | None -> true
      | Some n ->
        (match p, Forest_spec.quantities_at q.Asked_spec.leave (Forest_spec.weights_of q.Asked_spec.place p.Asked_spec.x p.Asked_spec.y) day with
          | { Asked_spec.b1 = Some v1; b2 = Some v2; b3 = Some v3; b4 = Some v4; b5 = Some v5; b6 = Some v6; b7 = Some v7; heat = Some v8; _ }, Some l ->
            let sum = Forest_spec.over_trees (Forest_spec.nine { Forest_spec.v1; v2; v3; v4; v5; v6; v7; v8 } l) trees 0Z in let over = sum * q.Asked_spec.scale.Asked_spec.a in let under = Node_laws.length trees * q.Asked_spec.scale.Asked_spec.b in
            2Z * over - under < 2Z * (n * under) && 2Z * (n * under) <= 2Z * over + under
          | _ -> false)} = Said_laws.mean_told q day some trees p
(* The trees are those of the first forest with the zone. *)
let (forest_first @ total) (zone : t) (f : Asked_spec.forest) (r : Asked_spec.forest list) :
    {u : unit | Forest_spec.trees_for zone [] === None && Forest_spec.trees_for zone (f :: r) === (if f.Asked_spec.zone = zone then Some f.Asked_spec.trees else Forest_spec.trees_for zone r)} = Said_laws.forest_first zone f r
(* A question that is refused has the name of its refusal alone, and a line that is no question 2 alone. *)
let (refused_alone @ total) (q : Asked_spec.question) (l : {l : Word_spec.word list | Sheet_spec.reading l === None}) :
    {u : unit | (Range_spec.refusal_of q = 0Z || Question_spec.answer q === [ Some (Range_spec.refusal_of q) ]) && Question_spec.reply l === [ Some 2Z ]} = Said_laws.refused_alone q l
(* The reply for one pixel: a 0, the number, the reason and the zone, and nothing behind them. Without a zone the reason is 1, and without a forest for the first zone 2. *)
let (pixel_reply @ total) (q : {q : Asked_spec.question | Range_spec.refusal_of q = 0Z}) (p : {p : Asked_spec.pixel | q.Asked_spec.pixels === [ p ]}) :
    {u : unit | Question_spec.answer q === (match q.Asked_spec.zones with
      | [] -> [ Some 0Z; None; Some 1Z; None ]
      | zone :: _ ->
        (match Forest_spec.trees_for zone q.Asked_spec.forests with
          | None -> [ Some 0Z; None; Some 2Z; Some zone ]
          | Some trees -> let a = Forest_spec.pixel_told q (Forest_spec.day_over q.Asked_spec.time q.Asked_spec.images (Forest_spec.nothings 17Z)) (Forest_spec.has_day q.Asked_spec.time q.Asked_spec.images) trees p in [ Some 0Z; a.Forest_spec.number; Some a.Forest_spec.why; Some zone ]))} = Said_laws.pixel_reply q p
(* The names of the refusals in their order, whatever else the question has or has not: 11 Size, 12 Scene, 13 Time, 14 Weather, 15 Place, 16 Zone, 17 Tree and 18 Scale. *)
let (refused_as @ total) (q : Asked_spec.question) :
    {u : unit | let within (low : t) (v : t) (high : t) : bool = low <= v && v <= high in let p = q.Asked_spec.place in let far (v : t) : bool = within (-1_000_000_000_000Z) v 1_000_000_000_000Z in
      Range_spec.refusal_of q = (if 100Z < Node_laws.length q.Asked_spec.images || 20Z < Node_laws.length q.Asked_spec.zones || 20Z < Node_laws.length q.Asked_spec.forests then 11Z else if not (Range_spec.scenes_in q.Asked_spec.pixels) then 12Z
        else if not (within (-100_000_000_000_000Z) q.Asked_spec.time 100_000_000_000_000Z && Range_spec.times_rise (-100_000_000_000_001Z) q.Asked_spec.images) then 13Z else if not (Range_spec.weathers_in q.Asked_spec.images) then 14Z
        else if not (far p.Asked_spec.left && far p.Asked_spec.right && far p.Asked_spec.below && far p.Asked_spec.above && p.Asked_spec.left < p.Asked_spec.right && p.Asked_spec.below < p.Asked_spec.above && Range_spec.pixels_inside p q.Asked_spec.pixels) then 15Z
        else if not (Range_spec.zones_in q.Asked_spec.zones && Range_spec.zones_in (Range_spec.zones_of q.Asked_spec.forests)) then 16Z else if not (Range_spec.forests_in q.Asked_spec.forests) then 17Z
        else if not (within 1Z q.Asked_spec.scale.Asked_spec.a 1_000_000_000Z && within 1Z q.Asked_spec.scale.Asked_spec.b 1_000_000_000Z) then 18Z else 0Z)} = Said_laws.refused_as q
(* The pixels, the images and the zones are looked at one by one, each number of them: a stored number from 0 to 65,535, a time later than the one before it and up to 10^14, a number of the weather from
   -10^18 to 10^18, a pixel in the field, and a zone from 1 to 100 that is not there twice. The zones of the forests are those that stand in front of their trees. *)
let (all_looked_at @ total) (place : Asked_spec.place) (p : Asked_spec.pixel) (pixels : Asked_spec.pixel list) (last : t) (i : Asked_spec.image) (images : Asked_spec.image list) (v : Asked_spec.four) (l : Asked_spec.four list) (z : t) (w : t) (zones : t list) (f : Asked_spec.forest) (forests : Asked_spec.forest list) :
    {u : unit | let within (low : t) (v : t) (high : t) : bool = low <= v && v <= high in let stored (v : t option) : bool = (match v with None -> true | Some v -> within 0Z v 65_535Z) in
      let measured (v : t option) : bool = (match v with None -> true | Some v -> within (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z) in
      Range_spec.scenes_in [] && Range_spec.scenes_in (p :: pixels) === (stored p.Asked_spec.b1 && stored p.Asked_spec.b2 && stored p.Asked_spec.b3 && stored p.Asked_spec.b4 && stored p.Asked_spec.b5 && stored p.Asked_spec.b6 && stored p.Asked_spec.b7 && stored p.Asked_spec.heat && Range_spec.scenes_in pixels)
      && Range_spec.times_rise last [] && Range_spec.times_rise last (i :: images) === (last < i.Asked_spec.taken && i.Asked_spec.taken <= 100_000_000_000_000Z && Range_spec.times_rise i.Asked_spec.taken images)
      && Range_spec.weathers_in [] && Range_spec.weathers_in (i :: images) === (Range_spec.fours_in i.Asked_spec.quantities && Range_spec.weathers_in images)
      && Range_spec.fours_in [] && Range_spec.fours_in (v :: l) === (measured v.Asked_spec.lower_left && measured v.Asked_spec.lower_right && measured v.Asked_spec.upper_left && measured v.Asked_spec.upper_right && Range_spec.fours_in l)
      && Range_spec.pixels_inside place [] && Range_spec.pixels_inside place (p :: pixels) === (within place.Asked_spec.left p.Asked_spec.x place.Asked_spec.right && within place.Asked_spec.below p.Asked_spec.y place.Asked_spec.above && Range_spec.pixels_inside place pixels)
      && Range_spec.zones_in [] && Range_spec.zones_in (z :: zones) === (within 1Z z 100Z && Range_spec.is_new z zones && Range_spec.zones_in zones)
      && Range_spec.is_new z [] && Range_spec.is_new z (w :: zones) === (z <> w && Range_spec.is_new z zones) && Range_spec.zones_of [] === [] && Range_spec.zones_of (f :: forests) === f.Asked_spec.zone :: Range_spec.zones_of forests} = Said_laws.all_looked_at place p pixels last i images v l z w zones f forests
(* The words up to the lists, and the four lists in their order, each with its number in front. *)
let (words_are @ total) (s : Sheet_spec.sheet) :
    {u : unit | let w (v : t) = Word_spec.Word (Some v) in
      Sheet_spec.written s === w (if s.Sheet_spec.short then 1Z else 0Z) :: w s.Sheet_spec.sizes.Asked_spec.a :: w s.Sheet_spec.sizes.Asked_spec.b :: w s.Sheet_spec.at :: w s.Sheet_spec.field.Asked_spec.left :: w s.Sheet_spec.field.Asked_spec.right :: w s.Sheet_spec.field.Asked_spec.below :: w s.Sheet_spec.field.Asked_spec.above
        :: w (Node_laws.length s.Sheet_spec.near) :: Asked_spec.put_numbers s.Sheet_spec.near (w (Node_laws.length s.Sheet_spec.days) :: Asked_spec.put_images s.Sheet_spec.days (
          w (Node_laws.length s.Sheet_spec.stock) :: Sheet_spec.put_forests s.Sheet_spec.stock (w (Node_laws.length s.Sheet_spec.seen) :: Asked_spec.put_pixels s.Sheet_spec.seen [])))} = Said_laws.words_are s
(* A zone; an image, with its time and the quantities one after the other, the first one first, each as lower left, lower right, upper left and upper right; and a pixel. *)
let (list_words @ total) (z : t) (zones : t list) (i : Asked_spec.image) (images : Asked_spec.image list) (v : Asked_spec.four) (r : Asked_spec.four list) (p : Asked_spec.pixel) (pixels : Asked_spec.pixel list) (l : Word_spec.word list) :
    {u : unit | let w (v : t) = Word_spec.Word (Some v) in Asked_spec.put_numbers [] l === l && Asked_spec.put_numbers (z :: zones) l === w z :: Asked_spec.put_numbers zones l
      && Asked_spec.put_images [] l === l && Asked_spec.put_images (i :: images) l === w i.Asked_spec.taken :: Asked_spec.put_fours i.Asked_spec.quantities (Asked_spec.put_images images l)
      && Asked_spec.put_fours [] l === l && Asked_spec.put_fours (v :: r) l === Word_spec.Word v.Asked_spec.lower_left :: Word_spec.Word v.Asked_spec.lower_right :: Word_spec.Word v.Asked_spec.upper_left :: Word_spec.Word v.Asked_spec.upper_right :: Asked_spec.put_fours r l
      && Asked_spec.put_pixels [] l === l && Asked_spec.put_pixels (p :: pixels) l === w p.Asked_spec.x :: w p.Asked_spec.y :: Word_spec.Word p.Asked_spec.b1 :: Word_spec.Word p.Asked_spec.b2 :: Word_spec.Word p.Asked_spec.b3 :: Word_spec.Word p.Asked_spec.b4 :: Word_spec.Word p.Asked_spec.b5 :: Word_spec.Word p.Asked_spec.b6 :: Word_spec.Word p.Asked_spec.b7 :: Word_spec.Word p.Asked_spec.heat :: Asked_spec.put_pixels pixels l} = Said_laws.list_words z zones i images v r p pixels l
(* A forest is its zone and its trees. A tree is the number of its nodes and the nodes, a leaf 0 and its number, a split 1, the feature, the limit and its two nodes, or -1, the number of characters and the text. *)
let (tree_words @ total) (f : Sheet_spec.given_forest) (forests : Sheet_spec.given_forest list) (g : Sheet_spec.given) (trees : Sheet_spec.given list) (v : Asked_spec.tree) (text : Stored_spec.signs) (leaf : t) (s : Asked_spec.split) (r : Asked_spec.node list) (l : Word_spec.word list) :
    {u : unit | let w (v : t) = Word_spec.Word (Some v) in Sheet_spec.put_forests [] l === l && Sheet_spec.put_forests (f :: forests) l === w f.Sheet_spec.of_zone :: w (Node_laws.length f.Sheet_spec.given) :: Sheet_spec.put_trees f.Sheet_spec.given (Sheet_spec.put_forests forests l)
      && Sheet_spec.put_trees [] l === l && Sheet_spec.put_trees (g :: trees) l === Sheet_spec.put_given g (Sheet_spec.put_trees trees l)
      && Sheet_spec.put_given (Sheet_spec.Listed v) l === w (Node_laws.length v.Asked_spec.nodes) :: Asked_spec.put_nodes v.Asked_spec.nodes l && Sheet_spec.put_given (Sheet_spec.Stored text) l === w (-1Z) :: w (Node_laws.length text) :: Sheet_spec.put_text text l
      && Asked_spec.put_nodes [] l === l && Asked_spec.put_nodes (Asked_spec.Leaf leaf :: r) l === w 0Z :: w leaf :: Asked_spec.put_nodes r l && Asked_spec.put_nodes (Asked_spec.Split s :: r) l === w 1Z :: w s.Asked_spec.feature :: w s.Asked_spec.limit :: w s.Asked_spec.at_most :: w s.Asked_spec.beyond :: Asked_spec.put_nodes r l} = Said_laws.tree_words f forests g trees v text leaf s r l
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the places of the numbers and the order of the refusals are
# here. So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. The format and the words of
# the laws above have theirs too. Only Bigint is opened, for the signs of arithmetic, and no file of the proof gives another thing one of its names.
cat > build/stored_forest/words.ml <<'END'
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
let (common_plain_month_long @ total) (k : t) : {ok : unit | Common_plain.month_long k === (let m = k mod 12Z in
      if m = 1Z then (let y = k / 12Z in if y mod 100Z = 0Z then (if y mod 400Z = 0Z then 29Z else 28Z) else if y mod 4Z = 0Z then 29Z else 28Z)
      else if m = 3Z || m = 5Z || m = 8Z || m = 10Z then 30Z else 31Z)} = Common_plain.month_long_def k
let (common_plain_month_first @ total) (k : t) : {ok : unit | Common_plain.month_first k === (if k <= 23_640Z then 0Z else Common_plain.month_first (k - 1Z) + Common_plain.month_long (k - 1Z))} = Common_plain.month_first_def k
let (common_plain_local_day @ total) (zone : t) (time : t) : {ok : unit | Common_plain.local_day zone time === ((time + zone * 60_000Z) / 86_400_000Z)} = Common_plain.local_day_def zone time
let (common_plain_falls_in @ total) (from : t) (behind : t) (zone : t) (time : t) : {ok : unit | Common_plain.falls_in from behind zone time === (not (Plain.outside from (Common_plain.local_day zone time) (behind - 1Z)))} = Common_plain.falls_in_def from behind zone time
let (common_plain_no_window @ total) (from : t) (behind : t) : {ok : unit | Common_plain.no_window from behind === (Plain.outside 0Z from 84_005Z || Plain.outside 0Z behind 84_005Z || behind < from)} = Common_plain.no_window_def from behind
let (common_plain_no_zone @ total) (zone : t) : {ok : unit | Common_plain.no_zone zone === (zone <= -721Z || 841Z <= zone)} = Common_plain.no_zone_def zone
let (plain_range_off @ total) (low : t) (v : t) (high : t) : {ok : unit | Plain_range.off low v high === (v < low || high < v)} = Plain_range.off_def low v high
let (plain_range_off_known @ total) (low : t) (v : t option) (high : t) : {ok : unit | Plain_range.off_known low v high === (match v with Some v -> Plain_range.off low v high | None -> false)} = Plain_range.off_known_def low v high
let (plain_range_amount_of @ total) (l : ('a : immutable_data) list) : {ok : unit | Plain_range.amount_of l === (match l with [] -> 0Z | _ :: r -> Plain_range.amount_of r + 1Z)} = Plain_range.amount_of_def l
let (plain_range_bad_stored @ total) (v : t option) : {ok : unit | Plain_range.bad_stored v === (Plain_range.off_known 0Z v 65_535Z)} = Plain_range.bad_stored_def v
let (plain_range_bad_scene @ total) (l : Asked_spec.pixel list) : {ok : unit | Plain_range.bad_scene l === (match l with [] -> false | p :: r -> Plain_range.bad_scene r || Plain_range.bad_stored p.Asked_spec.heat || Plain_range.bad_stored p.Asked_spec.b7 || Plain_range.bad_stored p.Asked_spec.b6 || Plain_range.bad_stored p.Asked_spec.b5 || Plain_range.bad_stored p.Asked_spec.b4 || Plain_range.bad_stored p.Asked_spec.b3 || Plain_range.bad_stored p.Asked_spec.b2 || Plain_range.bad_stored p.Asked_spec.b1)} = Plain_range.bad_scene_def l
let (plain_range_bad_moment @ total) (v : t) : {ok : unit | Plain_range.bad_moment v === (Plain_range.off (-100_000_000_000_000Z) v 100_000_000_000_000Z)} = Plain_range.bad_moment_def v
let (plain_range_bad_times @ total) (l : Asked_spec.image list) : {ok : unit | Plain_range.bad_times l === (match l with [] -> false | i :: r -> Plain_range.bad_times r || Plain_range.bad_moment i.Asked_spec.taken || (match r with [] -> false | n :: _ -> n.Asked_spec.taken <= i.Asked_spec.taken))} = Plain_range.bad_times_def l
let (plain_range_bad_measure @ total) (v : t option) : {ok : unit | Plain_range.bad_measure v === (Plain_range.off_known (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z)} = Plain_range.bad_measure_def v
let (plain_range_bad_fours @ total) (l : Asked_spec.four list) : {ok : unit | Plain_range.bad_fours l === (match l with [] -> false | v :: r -> Plain_range.bad_fours r || Plain_range.bad_measure v.Asked_spec.upper_right || Plain_range.bad_measure v.Asked_spec.upper_left || Plain_range.bad_measure v.Asked_spec.lower_right || Plain_range.bad_measure v.Asked_spec.lower_left)} = Plain_range.bad_fours_def l
let (plain_range_bad_weather @ total) (l : Asked_spec.image list) : {ok : unit | Plain_range.bad_weather l === (match l with [] -> false | i :: r -> Plain_range.bad_weather r || Plain_range.bad_fours i.Asked_spec.quantities)} = Plain_range.bad_weather_def l
let (plain_range_bad_far @ total) (v : t) : {ok : unit | Plain_range.bad_far v === (Plain_range.off (-1_000_000_000_000Z) v 1_000_000_000_000Z)} = Plain_range.bad_far_def v
let (plain_range_bad_place @ total) (p : Asked_spec.place) : {ok : unit | Plain_range.bad_place p === (Plain_range.bad_far p.Asked_spec.left || Plain_range.bad_far p.Asked_spec.right || Plain_range.bad_far p.Asked_spec.below || Plain_range.bad_far p.Asked_spec.above || p.Asked_spec.right <= p.Asked_spec.left || p.Asked_spec.above <= p.Asked_spec.below)} = Plain_range.bad_place_def p
let (plain_range_some_outside @ total) (p : Asked_spec.place) (l : Asked_spec.pixel list) : {ok : unit | Plain_range.some_outside p l === (match l with [] -> false | v :: r -> Plain_range.some_outside p r || v.Asked_spec.x < p.Asked_spec.left || p.Asked_spec.right < v.Asked_spec.x || v.Asked_spec.y < p.Asked_spec.below || p.Asked_spec.above < v.Asked_spec.y)} = Plain_range.some_outside_def p l
let (plain_range_times_there @ total) (z : t) (l : t list) : {ok : unit | Plain_range.times_there z l === (match l with [] -> 0Z | w :: r -> Plain_range.times_there z r + (if w = z then 1Z else 0Z))} = Plain_range.times_there_def z l
let (plain_range_bad_zones @ total) (l : t list) : {ok : unit | Plain_range.bad_zones l === (match l with [] -> false | z :: r -> Plain_range.bad_zones r || Plain_range.off 1Z z 100Z || 1Z <= Plain_range.times_there z r)} = Plain_range.bad_zones_def l
let (plain_range_zones_with @ total) (l : Asked_spec.forest list) : {ok : unit | Plain_range.zones_with l === (match l with [] -> [] | f :: r -> f.Asked_spec.zone :: Plain_range.zones_with r)} = Plain_range.zones_with_def l
let (plain_range_bad_way @ total) (n : t) (i : t) (k : t) : {ok : unit | Plain_range.bad_way n i k === (k <= i || n <= k)} = Plain_range.bad_way_def n i k
let (plain_range_bad_node @ total) (n : t) (i : t) (v : Asked_spec.node) : {ok : unit | Plain_range.bad_node n i v === (match v with
      | Asked_spec.Leaf v -> Plain_range.off (-1_000_000_000Z) v 1_000_000_000Z
      | Asked_spec.Split s -> Plain_range.off 0Z s.Asked_spec.feature 25Z || Plain_range.off (-1_000_000_000_000_000_000Z) s.Asked_spec.limit 1_000_000_000_000_000_000Z || Plain_range.bad_way n i s.Asked_spec.at_most || Plain_range.bad_way n i s.Asked_spec.beyond)} = Plain_range.bad_node_def n i v
let (plain_range_bad_nodes @ total) (n : t) (i : t) (l : Asked_spec.node list) : {ok : unit | Plain_range.bad_nodes n i l === (match l with [] -> false | v :: r -> Plain_range.bad_nodes n (i + 1Z) r || Plain_range.bad_node n i v)} = Plain_range.bad_nodes_def n i l
let (plain_range_times_named @ total) (k : t) (l : Asked_spec.node list) : {ok : unit | Plain_range.times_named k l === (match l with [] -> 0Z | v :: r -> Plain_range.times_named k r + (match v with Asked_spec.Leaf _ -> 0Z | Asked_spec.Split s -> (if s.Asked_spec.at_most = k then 1Z else 0Z) + (if s.Asked_spec.beyond = k then 1Z else 0Z)))} = Plain_range.times_named_def k l
let (plain_range_some_misnamed @ total) (n : t) (l : Asked_spec.node list) : {ok : unit | Plain_range.some_misnamed n l === (0Z < n && (Plain_range.times_named n l <> 1Z || Plain_range.some_misnamed (n - 1Z) l))} = Plain_range.some_misnamed_def n l
let (plain_range_bad_tree @ total) (v : Asked_spec.tree) : {ok : unit | Plain_range.bad_tree v === (Plain_range.off 1Z (Plain_range.amount_of v.Asked_spec.nodes) 100_000Z || Plain_range.bad_nodes (Plain_range.amount_of v.Asked_spec.nodes) 0Z v.Asked_spec.nodes || Plain_range.some_misnamed (Plain_range.amount_of v.Asked_spec.nodes - 1Z) v.Asked_spec.nodes)} = Plain_range.bad_tree_def v
let (plain_range_bad_trees @ total) (l : Asked_spec.tree list) : {ok : unit | Plain_range.bad_trees l === (match l with [] -> false | v :: r -> Plain_range.bad_trees r || Plain_range.bad_tree v)} = Plain_range.bad_trees_def l
let (plain_range_bad_forests @ total) (l : Asked_spec.forest list) : {ok : unit | Plain_range.bad_forests l === (match l with [] -> false | f :: r -> Plain_range.bad_forests r || Plain_range.off 1Z (Plain_range.amount_of f.Asked_spec.trees) 1_000Z || Plain_range.bad_trees f.Asked_spec.trees)} = Plain_range.bad_forests_def l
let (plain_range_bad_scale @ total) (s : Asked_spec.scale) : {ok : unit | Plain_range.bad_scale s === (Plain_range.off 1Z s.Asked_spec.a 1_000_000_000Z || Plain_range.off 1Z s.Asked_spec.b 1_000_000_000Z)} = Plain_range.bad_scale_def s
let (plain_range_checks_of @ total) (q : Asked_spec.question) : {ok : unit | Plain_range.checks_of q === ([ { Common_plain.code = 11Z; Common_plain.holds_ = 101Z <= Plain_range.amount_of q.Asked_spec.images || 21Z <= Plain_range.amount_of q.Asked_spec.zones || 21Z <= Plain_range.amount_of q.Asked_spec.forests }; { Common_plain.code = 12Z; Common_plain.holds_ = Plain_range.bad_scene q.Asked_spec.pixels }; { Common_plain.code = 13Z; Common_plain.holds_ = Plain_range.bad_moment q.Asked_spec.time || Plain_range.bad_times q.Asked_spec.images };
      { Common_plain.code = 14Z; Common_plain.holds_ = Plain_range.bad_weather q.Asked_spec.images }; { Common_plain.code = 15Z; Common_plain.holds_ = Plain_range.bad_place q.Asked_spec.place || Plain_range.some_outside q.Asked_spec.place q.Asked_spec.pixels }; { Common_plain.code = 16Z; Common_plain.holds_ = Plain_range.bad_zones q.Asked_spec.zones || Plain_range.bad_zones (Plain_range.zones_with q.Asked_spec.forests) };
      { Common_plain.code = 17Z; Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests }; { Common_plain.code = 18Z; Common_plain.holds_ = Plain_range.bad_scale q.Asked_spec.scale } ])} = Plain_range.checks_of_def q
let (plain_forest_cell_of_four @ total) (is_right : bool) (is_upper : bool) (v : Asked_spec.four) : {ok : unit | Plain_forest.cell_of_four is_right is_upper v === (if is_upper then (if is_right then v.Asked_spec.upper_right else v.Asked_spec.upper_left) else if is_right then v.Asked_spec.lower_right else v.Asked_spec.lower_left)} = Plain_forest.cell_of_four_def is_right is_upper v
let (plain_forest_quantity @ total) (k : t) (l : Asked_spec.four list) : {ok : unit | Plain_forest.quantity k l === (match l with [] -> { Asked_spec.lower_left = None; Asked_spec.lower_right = None; Asked_spec.upper_left = None; Asked_spec.upper_right = None } | v :: r -> if k <= 0Z then v else Plain_forest.quantity (k - 1Z) r)} = Plain_forest.quantity_def k l
let (plain_forest_in_day @ total) (time : t) (taken : t) : {ok : unit | Plain_forest.in_day time taken === (not (Plain_range.off (-43_200_000Z) (taken - time) 43_199_999Z))} = Plain_forest.in_day_def time taken
let (plain_forest_images_in_day @ total) (time : t) (l : Asked_spec.image list) : {ok : unit | Plain_forest.images_in_day time l === (match l with [] -> 0Z | i :: r -> Plain_forest.images_in_day time r + (if Plain_forest.in_day time i.Asked_spec.taken then 1Z else 0Z))} = Plain_forest.images_in_day_def time l
let (plain_forest_known_in @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : Asked_spec.image list) : {ok : unit | Plain_forest.known_in time k is_right is_upper l === (match l with [] -> 0Z | i :: r -> Plain_forest.known_in time k is_right is_upper r + (if Plain_forest.in_day time i.Asked_spec.taken then (match Plain_forest.cell_of_four is_right is_upper (Plain_forest.quantity k i.Asked_spec.quantities) with Some _ -> 1Z | None -> 0Z) else 0Z))} = Plain_forest.known_in_def time k is_right is_upper l
let (plain_forest_total_in @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : Asked_spec.image list) : {ok : unit | Plain_forest.total_in time k is_right is_upper l === (match l with [] -> 0Z | i :: r -> Plain_forest.total_in time k is_right is_upper r + (if Plain_forest.in_day time i.Asked_spec.taken then (match Plain_forest.cell_of_four is_right is_upper (Plain_forest.quantity k i.Asked_spec.quantities) with Some v -> v | None -> 0Z) else 0Z))} = Plain_forest.total_in_def time k is_right is_upper l
let (plain_forest_weight_in @ total) (q : Asked_spec.place) (p : Asked_spec.pixel) (is_right : bool) (is_upper : bool) : {ok : unit | Plain_forest.weight_in q p is_right is_upper === ((if is_upper then p.Asked_spec.y - q.Asked_spec.below else q.Asked_spec.above - p.Asked_spec.y) * (if is_right then p.Asked_spec.x - q.Asked_spec.left else q.Asked_spec.right - p.Asked_spec.x))} = Plain_forest.weight_in_def q p is_right is_upper
let (plain_forest_part_in @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (k : t) (is_right : bool) (is_upper : bool) : {ok : unit | Plain_forest.part_in q p k is_right is_upper === ({ Plain_forest.heavy = Plain_forest.weight_in q.Asked_spec.place p is_right is_upper; Plain_forest.adds = Plain_forest.total_in q.Asked_spec.time k is_right is_upper q.Asked_spec.images; Plain_forest.known = Plain_forest.known_in q.Asked_spec.time k is_right is_upper q.Asked_spec.images })} = Plain_forest.part_in_def q p k is_right is_upper
let (plain_forest_parts_of @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (k : t) : {ok : unit | Plain_forest.parts_of q p k === ([ Plain_forest.part_in q p k false false; Plain_forest.part_in q p k true false; Plain_forest.part_in q p k false true; Plain_forest.part_in q p k true true ])} = Plain_forest.parts_of_def q p k
let (plain_forest_some_empty @ total) (l : Plain_forest.part list) : {ok : unit | Plain_forest.some_empty l === (match l with [] -> false | c :: r -> Plain_forest.some_empty r || (c.Plain_forest.heavy <> 0Z && c.Plain_forest.known = 0Z))} = Plain_forest.some_empty_def l
let (plain_forest_all_empty @ total) (l : Plain_forest.part list) : {ok : unit | Plain_forest.all_empty l === (match l with [] -> true | c :: r -> Plain_forest.all_empty r && (c.Plain_forest.heavy = 0Z || c.Plain_forest.known = 0Z))} = Plain_forest.all_empty_def l
let (plain_forest_is_missing @ total) (leave : bool) (l : Plain_forest.part list) : {ok : unit | Plain_forest.is_missing leave l === (if leave then Plain_forest.all_empty l else Plain_forest.some_empty l)} = Plain_forest.is_missing_def leave l
let (plain_forest_unders @ total) (l : Plain_forest.part list) : {ok : unit | Plain_forest.unders l === (match l with [] -> 1Z | c :: r -> if c.Plain_forest.heavy = 0Z || c.Plain_forest.known = 0Z then Plain_forest.unders r else c.Plain_forest.known * Plain_forest.unders r)} = Plain_forest.unders_def l
let (plain_forest_excess @ total) (limit : t) (l : Plain_forest.part list) : {ok : unit | Plain_forest.excess limit l === (match l with [] -> 0Z | c :: r -> if c.Plain_forest.heavy = 0Z || c.Plain_forest.known = 0Z then Plain_forest.excess limit r else c.Plain_forest.known * Plain_forest.excess limit r + c.Plain_forest.heavy * (c.Plain_forest.adds - limit * c.Plain_forest.known) * Plain_forest.unders r)} = Plain_forest.excess_def limit l
let (plain_forest_one_missing @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (n : t) : {ok : unit | Plain_forest.one_missing q p n === (0Z < n && (Plain_forest.is_missing q.Asked_spec.leave (Plain_forest.parts_of q p (n - 1Z)) || Plain_forest.one_missing q p (n - 1Z)))} = Plain_forest.one_missing_def q p n
let (plain_forest_band @ total) (v : t option) : {ok : unit | Plain_forest.band v === (match v with Some v -> v | None -> 0Z)} = Plain_forest.band_def v
let (plain_forest_apart_above @ total) (u : t) (v : t) (limit : t) : {ok : unit | Plain_forest.apart_above u v limit === (if u = 0Z && v = 0Z then limit < 0Z else limit * u + limit * v < 1_000_000_000Z * u - 1_000_000_000Z * v)} = Plain_forest.apart_above_def u v limit
let (plain_forest_root_above @ total) (red : t) (near : t) (limit : t) : {ok : unit | Plain_forest.root_above red near limit === (2Z * limit < 1_000_000_000Z * (2Z * near + 1Z) && 0Z < limit * limit - 1_000_000_000Z * (2Z * near + 1Z) * limit + 2_000_000_000_000_000_000Z * (near - red))} = Plain_forest.root_above_def red near limit
let (plain_forest_is_above @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (n : t) (limit : t) : {ok : unit | Plain_forest.is_above q p n limit === (if n = 0Z then Plain_forest.root_above (Plain_forest.band p.Asked_spec.b4) (Plain_forest.band p.Asked_spec.b5) limit
      else if n = 1Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b5) (Plain_forest.band p.Asked_spec.b6) limit
      else if n = 2Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b5) (Plain_forest.band p.Asked_spec.b4) limit
      else if n = 3Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b3) (Plain_forest.band p.Asked_spec.b5) limit
      else if n = 4Z then limit * (2Z * Plain_forest.band p.Asked_spec.b5 + 2Z * Plain_forest.band p.Asked_spec.b4 + 1Z) < 3_000_000_000Z * Plain_forest.band p.Asked_spec.b5 - 3_000_000_000Z * Plain_forest.band p.Asked_spec.b4
      else if n = 5Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b6) (Plain_forest.band p.Asked_spec.b5) limit
      else if n = 6Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b5) (Plain_forest.band p.Asked_spec.b7) limit
      else if n = 7Z then 1_016Z * limit < 1_000Z * (356_000_000Z * Plain_forest.band p.Asked_spec.b1 + 130_000_000Z * Plain_forest.band p.Asked_spec.b2 + 373_000_000Z * Plain_forest.band p.Asked_spec.b3 + 85_000_000Z * Plain_forest.band p.Asked_spec.b4 + 72_000_000Z * Plain_forest.band p.Asked_spec.b5 - 18_000_000Z)
      else if n = 8Z then limit < 3_418_020Z * Plain_forest.band p.Asked_spec.heat + 149_000_000_000Z
      else 0Z < Plain_forest.excess limit (Plain_forest.parts_of q p (n - 9Z)))} = Plain_forest.is_above_def q p n limit
let (plain_forest_node_at @ total) (l : Asked_spec.node list) (k : t) : {ok : unit | Plain_forest.node_at l k === (match l with [] -> None | v :: r -> if k <= 0Z then Some v else Plain_forest.node_at r (k - 1Z))} = Plain_forest.node_at_def l k
let (plain_forest_is_behind @ total) (l : Asked_spec.node list) (k : t) (i : t) : {ok : unit | Plain_forest.is_behind l k i === (k = i || (k < i && (match Plain_forest.node_at l k with Some (Asked_spec.Split s) -> (k < s.Asked_spec.at_most && Plain_forest.is_behind l s.Asked_spec.at_most i) || (k < s.Asked_spec.beyond && Plain_forest.is_behind l s.Asked_spec.beyond i) | Some (Asked_spec.Leaf _) | None -> false)))} = Plain_forest.is_behind_def l k i
let (plain_forest_not_wrong @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (k : t) (i : t) : {ok : unit | Plain_forest.not_wrong q p l k i === (match Plain_forest.node_at l k with Some (Asked_spec.Split s) -> not (Plain_forest.is_behind l (if Plain_forest.is_above q p s.Asked_spec.feature s.Asked_spec.limit then s.Asked_spec.at_most else s.Asked_spec.beyond) i) | Some (Asked_spec.Leaf _) | None -> true)} = Plain_forest.not_wrong_def q p l k i
let (plain_forest_never_wrong @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (n : t) (i : t) : {ok : unit | Plain_forest.never_wrong q p l n i === (n <= 0Z || (Plain_forest.not_wrong q p l (n - 1Z) i && Plain_forest.never_wrong q p l (n - 1Z) i))} = Plain_forest.never_wrong_def q p l n i
let (plain_forest_is_leaf_of @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (i : t) : {ok : unit | Plain_forest.is_leaf_of q p l i === (match Plain_forest.node_at l i with Some (Asked_spec.Leaf _) -> Plain_forest.never_wrong q p l (Plain_range.amount_of l) i | Some (Asked_spec.Split _) | None -> false)} = Plain_forest.is_leaf_of_def q p l i
let (plain_forest_leaves_among @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (n : t) : {ok : unit | Plain_forest.leaves_among q p l n === (if n <= 0Z then 0Z else Plain_forest.leaves_among q p l (n - 1Z) + (if Plain_forest.is_leaf_of q p l (n - 1Z) then 1Z else 0Z))} = Plain_forest.leaves_among_def q p l n
let (plain_forest_number_of @ total) (v : Asked_spec.node option) : {ok : unit | Plain_forest.number_of v === (match v with Some (Asked_spec.Leaf v) -> v | Some (Asked_spec.Split _) | None -> 0Z)} = Plain_forest.number_of_def v
let (plain_forest_leaf_sum @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (n : t) : {ok : unit | Plain_forest.leaf_sum q p l n === (if n <= 0Z then 0Z else Plain_forest.leaf_sum q p l (n - 1Z) + (if Plain_forest.is_leaf_of q p l (n - 1Z) then Plain_forest.number_of (Plain_forest.node_at l (n - 1Z)) else 0Z))} = Plain_forest.leaf_sum_def q p l n
let (plain_forest_trees_sum @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.tree list) : {ok : unit | Plain_forest.trees_sum q p l === (match l with [] -> 0Z | v :: r -> Plain_forest.trees_sum q p r + Plain_forest.leaf_sum q p v.Asked_spec.nodes (Plain_range.amount_of v.Asked_spec.nodes))} = Plain_forest.trees_sum_def q p l
let (plain_forest_trees_with @ total) (zone : t) (l : Asked_spec.forest list) : {ok : unit | Plain_forest.trees_with zone l === (match l with [] -> 0Z | f :: r -> Plain_forest.trees_with zone r + (if f.Asked_spec.zone = zone then Plain_range.amount_of f.Asked_spec.trees else 0Z))} = Plain_forest.trees_with_def zone l
let (plain_forest_zone_sum @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (zone : t) (l : Asked_spec.forest list) : {ok : unit | Plain_forest.zone_sum q p zone l === (match l with [] -> 0Z | f :: r -> Plain_forest.zone_sum q p zone r + (if f.Asked_spec.zone = zone then Plain_forest.trees_sum q p f.Asked_spec.trees else 0Z))} = Plain_forest.zone_sum_def q p zone l
let (plain_forest_first_zone @ total) (q : Asked_spec.question) : {ok : unit | Plain_forest.first_zone q === (match q.Asked_spec.zones with [] -> None | z :: _ -> Some z)} = Plain_forest.first_zone_def q
let (plain_forest_is_unknown @ total) (v : t option) : {ok : unit | Plain_forest.is_unknown v === (match v with None -> true | Some _ -> false)} = Plain_forest.is_unknown_def v
let (plain_forest_some_unknown @ total) (p : Asked_spec.pixel) : {ok : unit | Plain_forest.some_unknown p === (Plain_forest.is_unknown p.Asked_spec.heat || Plain_forest.is_unknown p.Asked_spec.b1 || Plain_forest.is_unknown p.Asked_spec.b2 || Plain_forest.is_unknown p.Asked_spec.b3 || Plain_forest.is_unknown p.Asked_spec.b4 || Plain_forest.is_unknown p.Asked_spec.b5 || Plain_forest.is_unknown p.Asked_spec.b6 || Plain_forest.is_unknown p.Asked_spec.b7)} = Plain_forest.some_unknown_def p
let (plain_forest_reason @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) : {ok : unit | Plain_forest.reason q p === (match Plain_forest.first_zone q with
      | None -> 1Z
      | Some z -> if Plain_range.times_there z (Plain_range.zones_with q.Asked_spec.forests) = 0Z then 2Z else if Plain_forest.some_unknown p then 3Z else if Plain_forest.images_in_day q.Asked_spec.time q.Asked_spec.images = 0Z then 4Z else if Plain_forest.one_missing q p 17Z then 5Z else 0Z)} = Plain_forest.reason_def q p
let (plain_forest_is_same @ total) (v : t option) (w : t option) : {ok : unit | Plain_forest.is_same v w === (match v, w with Some v, Some w -> v = w | None, None -> true | _ -> false)} = Plain_forest.is_same_def v w
let (plain_forest_says_pixel @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (n : t option) (why : t option) (zone : t option) : {ok : unit | Plain_forest.says_pixel q p n why zone === (Plain_forest.is_same zone (Plain_forest.first_zone q) && Plain_forest.is_same why (Some (Plain_forest.reason q p))
      && (match n, zone with
      | Some n, Some z -> Plain_forest.reason q p = 0Z && Plain.is_nearest (Plain_forest.zone_sum q p z q.Asked_spec.forests * q.Asked_spec.scale.Asked_spec.a) (Plain_forest.trees_with z q.Asked_spec.forests * q.Asked_spec.scale.Asked_spec.b) n
      | None, _ -> Plain_forest.reason q p <> 0Z
      | Some _, None -> false))} = Plain_forest.says_pixel_def q p n why zone
let (plain_forest_says_pixels @ total) (q : Asked_spec.question) (l : Asked_spec.pixel list) (a : t option list) : {ok : unit | Plain_forest.says_pixels q l a === (match l, a with [], [] -> true | p :: r, n :: why :: zone :: rest -> Plain_forest.says_pixel q p n why zone && Plain_forest.says_pixels q r rest | _ -> false)} = Plain_forest.says_pixels_def q l a
let (plain_forest_says_question @ total) (q : Asked_spec.question) (a : t option list) : {ok : unit | Plain_forest.says_question q a === (match a with _ :: r -> Plain_forest.says_pixels q q.Asked_spec.pixels r | [] -> false)} = Plain_forest.says_question_def q a
let (rule_plain_right_for @ total) (q : Asked_spec.question) (a : t option list) : {ok : unit | Rule_plain.right_for q a === (Common_plain.ends_right true (Plain_range.checks_of q) (Plain_forest.says_question q a) a)} = Rule_plain.right_for_def q a
let (rule_plain_right @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Sheet_spec.reading l with None -> Plain.alone a 2Z | Some s -> Rule_plain.right_for (Sheet_spec.question_of s) a)} = Rule_plain.right_def l a
let (asked_spec_many_from @ total) (k : t) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.many_from k l === (match l with [] -> k | _ :: r -> Asked_spec.many_from (k + 1Z) r)} = Asked_spec.many_from_def k l
let (asked_spec_many @ total) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.many l === (Asked_spec.many_from 0Z l)} = Asked_spec.many_def l
let (asked_spec_onto @ total) (front : ('a : immutable_data) list) (l : ('a : immutable_data) list) : {ok : unit | Asked_spec.onto front l === (match front with [] -> l | v :: r -> Asked_spec.onto r (v :: l))} = Asked_spec.onto_def front l
let (asked_spec_flag_word @ total) (b : bool) : {ok : unit | Asked_spec.flag_word b === (Word_spec.Word (Some (if b then 1Z else 0Z)))} = Asked_spec.flag_word_def b
let (asked_spec_put_numbers @ total) (n : t list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_numbers n l === (match n with [] -> l | v :: r -> Word_spec.Word (Some v) :: Asked_spec.put_numbers r l)} = Asked_spec.put_numbers_def n l
let (asked_spec_put_fours @ total) (n : Asked_spec.four list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_fours n l === (match n with [] -> l | v :: r -> Word_spec.Word v.Asked_spec.lower_left :: Word_spec.Word v.Asked_spec.lower_right :: Word_spec.Word v.Asked_spec.upper_left :: Word_spec.Word v.Asked_spec.upper_right :: Asked_spec.put_fours r l)} = Asked_spec.put_fours_def n l
let (asked_spec_put_images @ total) (n : Asked_spec.image list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_images n l === (match n with [] -> l | i :: r -> Word_spec.Word (Some i.Asked_spec.taken) :: Asked_spec.put_fours i.Asked_spec.quantities (Asked_spec.put_images r l))} = Asked_spec.put_images_def n l
let (asked_spec_put_node @ total) (n : Asked_spec.node) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_node n l === (match n with Asked_spec.Leaf v -> Word_spec.Word (Some 0Z) :: Word_spec.Word (Some v) :: l | Asked_spec.Split s -> Word_spec.Word (Some 1Z) :: Word_spec.Word (Some s.Asked_spec.feature) :: Word_spec.Word (Some s.Asked_spec.limit) :: Word_spec.Word (Some s.Asked_spec.at_most) :: Word_spec.Word (Some s.Asked_spec.beyond) :: l)} = Asked_spec.put_node_def n l
let (asked_spec_put_nodes @ total) (n : Asked_spec.node list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_nodes n l === (match n with [] -> l | v :: r -> Asked_spec.put_node v (Asked_spec.put_nodes r l))} = Asked_spec.put_nodes_def n l
let (asked_spec_put_pixels @ total) (n : Asked_spec.pixel list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_pixels n l === (match n with
      | [] -> l
      | p :: r -> Word_spec.Word (Some p.Asked_spec.x) :: Word_spec.Word (Some p.Asked_spec.y) :: Word_spec.Word p.Asked_spec.b1 :: Word_spec.Word p.Asked_spec.b2 :: Word_spec.Word p.Asked_spec.b3 :: Word_spec.Word p.Asked_spec.b4 :: Word_spec.Word p.Asked_spec.b5 :: Word_spec.Word p.Asked_spec.b6 :: Word_spec.Word p.Asked_spec.b7 :: Word_spec.Word p.Asked_spec.heat :: Asked_spec.put_pixels r l)} = Asked_spec.put_pixels_def n l
let (asked_spec_images_even @ total) (l : Asked_spec.image list) : {ok : unit | Asked_spec.images_even l === (match l with [] -> true | i :: r -> Asked_spec.many i.Asked_spec.quantities = 17Z && Asked_spec.images_even r)} = Asked_spec.images_even_def l
let (asked_spec_is_even @ total) (q : Asked_spec.question) : {ok : unit | Asked_spec.is_even q === (Asked_spec.images_even q.Asked_spec.images)} = Asked_spec.is_even_def q
let (asked_spec_flag_in @ total) (w : Word_spec.word) : {ok : unit | Asked_spec.flag_in w === (match w with Word_spec.Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None)} = Asked_spec.flag_in_def w
let (asked_spec_take_numbers @ total) (front : t list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_numbers front n l === (if n = 0Z then Some { Asked_spec.numbers_ = Asked_spec.onto front []; Asked_spec.behind_numbers = l } else match l with Word_spec.Word (Some v) :: r -> Asked_spec.take_numbers (v :: front) (n - 1Z) r | _ -> None)} = Asked_spec.take_numbers_def front n l
let (asked_spec_take_fours @ total) (front : Asked_spec.four list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_fours front n l === (if n = 0Z then Some { Asked_spec.fours_ = Asked_spec.onto front []; Asked_spec.behind_fours = l }
      else match l with
      | Word_spec.Word lower_left :: Word_spec.Word lower_right :: Word_spec.Word upper_left :: Word_spec.Word upper_right :: r -> Asked_spec.take_fours ({ Asked_spec.lower_left; Asked_spec.lower_right; Asked_spec.upper_left; Asked_spec.upper_right } :: front) (n - 1Z) r
      | _ -> None)} = Asked_spec.take_fours_def front n l
let (asked_spec_take_images @ total) (front : Asked_spec.image list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_images front n l === (if n <= 0Z then (if n = 0Z then Some { Asked_spec.images_ = Asked_spec.onto front []; Asked_spec.behind_images = l } else None)
      else match l with
      | Word_spec.Word (Some taken) :: r -> (match Asked_spec.take_fours [] 17Z r with Some g -> Asked_spec.take_images ({ Asked_spec.taken; Asked_spec.quantities = g.Asked_spec.fours_ } :: front) (n - 1Z) g.Asked_spec.behind_fours | None -> None)
      | _ -> None)} = Asked_spec.take_images_def front n l
let (asked_spec_take_nodes @ total) (front : Asked_spec.node list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_nodes front n l === (if n = 0Z then Some { Asked_spec.nodes_ = Asked_spec.onto front []; Asked_spec.behind_nodes = l }
      else match l with
      | Word_spec.Word (Some k) :: Word_spec.Word (Some v) :: r ->
      if k = 0Z then Asked_spec.take_nodes (Asked_spec.Leaf v :: front) (n - 1Z) r
      else if k = 1Z then (match r with Word_spec.Word (Some limit) :: Word_spec.Word (Some at_most) :: Word_spec.Word (Some beyond) :: r -> Asked_spec.take_nodes (Asked_spec.Split { Asked_spec.feature = v; Asked_spec.limit; Asked_spec.at_most; Asked_spec.beyond } :: front) (n - 1Z) r | _ -> None)
      else None
      | _ -> None)} = Asked_spec.take_nodes_def front n l
let (asked_spec_take_pixels @ total) (front : Asked_spec.pixel list) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_pixels front n l === (if n = 0Z then Some { Asked_spec.pixels_ = Asked_spec.onto front []; Asked_spec.behind_pixels = l }
      else match l with
      | Word_spec.Word (Some x) :: Word_spec.Word (Some y) :: Word_spec.Word b1 :: Word_spec.Word b2 :: Word_spec.Word b3 :: Word_spec.Word b4 :: Word_spec.Word b5 :: Word_spec.Word b6 :: Word_spec.Word b7 :: Word_spec.Word heat :: r -> Asked_spec.take_pixels ({ Asked_spec.x; Asked_spec.y; Asked_spec.b1; Asked_spec.b2; Asked_spec.b3; Asked_spec.b4; Asked_spec.b5; Asked_spec.b6; Asked_spec.b7; Asked_spec.heat } :: front) (n - 1Z) r
      | _ -> None)} = Asked_spec.take_pixels_def front n l
let (asked_spec_counted_numbers @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.counted_numbers l === (match l with Word_spec.Word (Some n) :: r -> Asked_spec.take_numbers [] n r | _ -> None)} = Asked_spec.counted_numbers_def l
let (asked_spec_counted_images @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.counted_images l === (match l with Word_spec.Word (Some n) :: r -> Asked_spec.take_images [] n r | _ -> None)} = Asked_spec.counted_images_def l
let (asked_spec_counted_pixels @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.counted_pixels l === (match l with Word_spec.Word (Some n) :: r -> (match Asked_spec.take_pixels [] n r with Some g -> (match g.Asked_spec.behind_pixels with [] -> Some g.Asked_spec.pixels_ | _ :: _ -> None) | None -> None) | _ -> None)} = Asked_spec.counted_pixels_def l
let (lead_laws_sent_to @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (s : Asked_spec.split) : {ok : unit | Lead_laws.sent_to q p s === (if Plain_forest.is_above q p s.Asked_spec.feature s.Asked_spec.limit then s.Asked_spec.beyond else s.Asked_spec.at_most)} = Lead_laws.sent_to_def q p s
let (lead_laws_leads @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (k : t) (i : t) : {ok : unit | Lead_laws.leads q p l k i === (k = i || (k < i && (match Plain_forest.node_at l k with Some (Asked_spec.Split s) -> k < Lead_laws.sent_to q p s && Lead_laws.leads q p l (Lead_laws.sent_to q p s) i | Some (Asked_spec.Leaf _) | None -> false)))} = Lead_laws.leads_def q p l k i
let (lead_laws_is_leaf @ total) (v : Asked_spec.node option) : {ok : unit | Lead_laws.is_leaf v === (match v with Some (Asked_spec.Leaf _) -> true | Some (Asked_spec.Split _) | None -> false)} = Lead_laws.is_leaf_def v
let (way_laws_is_way @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) (l : Asked_spec.node list) (k : t) (way : t list) : {ok : unit | Way_laws.is_way q p l k way === (match way with
      | [] -> false
      | i :: r -> i = k && (match Plain_forest.node_at l k with None -> false | Some (Asked_spec.Leaf _) -> (match r with [] -> true | _ :: _ -> false) | Some (Asked_spec.Split s) -> Way_laws.is_way q p l (Lead_laws.sent_to q p s) r))} = Way_laws.is_way_def q p l k way
let (way_laws_last_of @ total) (way : t list) : {ok : unit | Way_laws.last_of way === (match way with [] -> 0Z | i :: r -> (match r with [] -> i | _ :: _ -> Way_laws.last_of r))} = Way_laws.last_of_def way
let (way_laws_goes_forward @ total) (n : t) (way : t list) : {ok : unit | Way_laws.goes_forward n way === (match way with [] -> true | i :: r -> i < n && (match r with [] -> true | j :: _ -> i < j) && Way_laws.goes_forward n r)} = Way_laws.goes_forward_def n way
let (way_laws_below_root @ total) (red : t) (near : t) : {ok : unit | Way_laws.below_root red near === ((2Z * near + 1Z) * (2Z * near + 1Z) - 8Z * (near - red))} = Way_laws.below_root_def red near
let (way_laws_compared @ total) (near : t) (limit : t) : {ok : unit | Way_laws.compared near limit === ((2Z * near + 1Z) * 1_000_000_000Z - 2Z * limit)} = Way_laws.compared_def near limit
let (heart_laws_reply_to @ total) (q : Asked_spec.question) : {ok : unit | Heart_laws.reply_to q === (Question_spec.reply (Sheet_spec.written (Heart_laws.sheet_of q)))} = Heart_laws.reply_to_def q
let (heart_laws_is_asked @ total) (q : Asked_spec.question) : {ok : unit | Heart_laws.is_asked q === (Asked_spec.is_even q && Common_plain.first_reason (Plain_range.checks_of q) = 0Z)} = Heart_laws.is_asked_def q
let (heart_laws_is_fine @ total) (q : Asked_spec.question) : {ok : unit | Heart_laws.is_fine q === (not (101Z <= Plain_range.amount_of q.Asked_spec.images || 21Z <= Plain_range.amount_of q.Asked_spec.zones || 21Z <= Plain_range.amount_of q.Asked_spec.forests) && not (Plain_range.bad_scene q.Asked_spec.pixels) && not (Plain_range.bad_moment q.Asked_spec.time || Plain_range.bad_times q.Asked_spec.images) && not (Plain_range.bad_weather q.Asked_spec.images) && not (Plain_range.bad_place q.Asked_spec.place || Plain_range.some_outside q.Asked_spec.place q.Asked_spec.pixels)
      && not (Plain_range.bad_zones q.Asked_spec.zones || Plain_range.bad_zones (Plain_range.zones_with q.Asked_spec.forests)) && not (Plain_range.bad_forests q.Asked_spec.forests) && not (Plain_range.bad_scale q.Asked_spec.scale))} = Heart_laws.is_fine_def q
let (heart_laws_alone @ total) (q : Asked_spec.question) (p : Asked_spec.pixel) : {ok : unit | Heart_laws.alone q p === ({ q with Asked_spec.pixels = [ p ] })} = Heart_laws.alone_def q p
let (heart_laws_each_alone @ total) (q : Asked_spec.question) (l : Asked_spec.pixel list) : {ok : unit | Heart_laws.each_alone q l === (match l with [] -> [] | p :: r -> (match Heart_laws.reply_to (Heart_laws.alone q p) with [ _; n; why; zone ] -> n :: why :: zone :: Heart_laws.each_alone q r | _ -> []))} = Heart_laws.each_alone_def q l
let (heart_laws_all_asked @ total) (q : Asked_spec.question) (l : Asked_spec.pixel list) : {ok : unit | Heart_laws.all_asked q l === (match l with [] -> true | p :: r -> Heart_laws.is_asked (Heart_laws.alone q p) && Heart_laws.all_asked q r)} = Heart_laws.all_asked_def q l
let (heart_laws_put_at @ total) (k : t) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : {ok : unit | Heart_laws.put_at k v l === (match l with [] -> [ v ] | w :: r -> if k <= 0Z then v :: l else w :: Heart_laws.put_at (k - 1Z) v r)} = Heart_laws.put_at_def k v l
let (heart_laws_with_trees @ total) (q : Asked_spec.question) (zone : t) (l : Asked_spec.tree list) (rest : Asked_spec.forest list) : {ok : unit | Heart_laws.with_trees q zone l rest === ({ q with Asked_spec.forests = { Asked_spec.zone; Asked_spec.trees = l } :: rest })} = Heart_laws.with_trees_def q zone l rest
let (heart_laws_with_images @ total) (q : Asked_spec.question) (l : Asked_spec.image list) : {ok : unit | Heart_laws.with_images q l === ({ q with Asked_spec.images = l })} = Heart_laws.with_images_def q l
let (heart_laws_with_forests @ total) (q : Asked_spec.question) (l : Asked_spec.forest list) : {ok : unit | Heart_laws.with_forests q l === ({ q with Asked_spec.forests = l })} = Heart_laws.with_forests_def q l
let (heart_laws_with_zones @ total) (q : Asked_spec.question) (l : t list) : {ok : unit | Heart_laws.with_zones q l === ({ q with Asked_spec.zones = l })} = Heart_laws.with_zones_def q l
let (heart_laws_leaving @ total) (q : Asked_spec.question) : {ok : unit | Heart_laws.leaving q === ({ q with Asked_spec.leave = true })} = Heart_laws.leaving_def q
let (heart_laws_number_in @ total) (a : t option list) : {ok : unit | Heart_laws.number_in a === (Plain.out a 1Z)} = Heart_laws.number_in_def a
let (heart_laws_all_below @ total) (high : t) (l : Plain_forest.part list) : {ok : unit | Heart_laws.all_below high l === (match l with [] -> true | c :: r -> Heart_laws.all_below high r && (c.Plain_forest.heavy = 0Z || c.Plain_forest.known = 0Z || c.Plain_forest.adds <= high * c.Plain_forest.known))} = Heart_laws.all_below_def high l
let (heart_laws_all_above @ total) (low : t) (l : Plain_forest.part list) : {ok : unit | Heart_laws.all_above low l === (match l with [] -> true | c :: r -> Heart_laws.all_above low r && (c.Plain_forest.heavy = 0Z || c.Plain_forest.known = 0Z || low * c.Plain_forest.known <= c.Plain_forest.adds))} = Heart_laws.all_above_def low l
let (heart_laws_leaves_within @ total) (low : t) (high : t) (l : Asked_spec.node list) : {ok : unit | Heart_laws.leaves_within low high l === (match l with [] -> true | v :: r -> Heart_laws.leaves_within low high r && (match v with Asked_spec.Leaf n -> low <= n && n <= high | Asked_spec.Split _ -> true))} = Heart_laws.leaves_within_def low high l
let (heart_laws_trees_within @ total) (low : t) (high : t) (l : Asked_spec.tree list) : {ok : unit | Heart_laws.trees_within low high l === (match l with [] -> true | v :: r -> Heart_laws.trees_within low high r && Heart_laws.leaves_within low high v.Asked_spec.nodes)} = Heart_laws.trees_within_def low high l
let (heart_laws_zone_within @ total) (low : t) (high : t) (zone : t) (l : Asked_spec.forest list) : {ok : unit | Heart_laws.zone_within low high zone l === (match l with [] -> true | f :: r -> Heart_laws.zone_within low high zone r && (f.Asked_spec.zone <> zone || Heart_laws.trees_within low high f.Asked_spec.trees))} = Heart_laws.zone_within_def low high zone l
let (stored_spec_tens @ total) (p : t) : {ok : unit | Stored_spec.tens p === (if p <= 0Z then 1Z else 10Z * Stored_spec.tens (p - 1Z))} = Stored_spec.tens_def p
let (stored_spec_behind_point @ total) (p : t) (v : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.behind_point p v w === (match w with [] -> Some (v * Stored_spec.tens p) | c :: r -> if Stored_spec.is_numeral c && 0Z < p then Stored_spec.behind_point (p - 1Z) (10Z * v + Stored_spec.numeral c) r else None)} = Stored_spec.behind_point_def p v w
let (stored_spec_before_point @ total) (p : t) (v : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.before_point p v w === (match w with
      | [] -> Some (v * Stored_spec.tens p)
      | c :: r -> if Stored_spec.is_numeral c then Stored_spec.before_point p (10Z * v + Stored_spec.numeral c) r else if Stored_spec.is c 46 then (match r with [] -> None | _ :: _ -> Stored_spec.behind_point p v r) else None)} = Stored_spec.before_point_def p v w
let (stored_spec_starts_with_digit @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.starts_with_digit w === (match w with [] -> false | c :: _ -> Stored_spec.is_numeral c)} = Stored_spec.starts_with_digit_def w
let (stored_spec_unsigned @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.unsigned p w === (if Stored_spec.starts_with_digit w then Stored_spec.before_point p 0Z w else None)} = Stored_spec.unsigned_def p w
let (stored_spec_decimal @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.decimal p w === (match w with [] -> None | c :: r -> if Stored_spec.is c 45 then (match Stored_spec.unsigned p r with Some v -> Some (0Z - v) | None -> None) else Stored_spec.unsigned p w)} = Stored_spec.decimal_def p w
let (stored_spec_loose_from @ total) (seen : bool) (point : bool) (w : Stored_spec.signs) : {ok : unit | Stored_spec.loose_from seen point w === (match w with [] -> seen | c :: r -> if Stored_spec.is_numeral c then Stored_spec.loose_from true point r else Stored_spec.is c 46 && not point && Stored_spec.loose_from seen true r)} = Stored_spec.loose_from_def seen point w
let (stored_spec_is_loose @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_loose w === (Stored_spec.loose_from false false w)} = Stored_spec.is_loose_def w
let (stored_spec_is_loose_signed @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_loose_signed w === (match w with [] -> false | c :: r -> if Stored_spec.is c 45 then Stored_spec.is_loose r else Stored_spec.is_loose w)} = Stored_spec.is_loose_signed_def w
let (stored_spec_is_bracketed @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_bracketed w === (match w with [] -> false | c :: r -> Stored_spec.is c 40 && (match Asked_spec.onto r [] with [] -> false | d :: m -> Stored_spec.is d 41 && Stored_spec.is_loose m))} = Stored_spec.is_bracketed_def w
let (stored_spec_number_from @ total) (v : t) (w : Stored_spec.signs) : {ok : unit | Stored_spec.number_from v w === (match w with [] -> None | c :: r -> if Stored_spec.is_numeral c then Stored_spec.number_from (10Z * v + Stored_spec.numeral c) r else if Stored_spec.is c 41 then (match r with [] -> Some v | _ :: _ -> None) else None)} = Stored_spec.number_from_def v w
let (stored_spec_number_of @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.number_of w === (match w with [] -> None | c :: r -> if Stored_spec.is_numeral c && not (Stored_spec.is c 48) then Stored_spec.number_from (Stored_spec.numeral c) r else None)} = Stored_spec.number_of_def w
let (stored_spec_names @ total) (u : unit) : {ok : unit | Stored_spec.names () === ([ [ 77; 83; 65; 86; 73 ];
      [ 78; 68; 77; 73 ];
      [ 78; 68; 86; 73 ];
      [ 78; 68; 87; 73 ];
      [ 83; 65; 86; 73 ];
      [ 78; 68; 66; 73 ];
      [ 78; 68; 73; 73; 66; 55 ];
      [ 65; 108; 98; 101; 100; 111 ];
      [ 76; 83; 84 ];
      [ 82; 97; 105; 110; 102; 95; 116; 97; 118; 103 ];
      [ 82; 111; 111; 116; 77; 111; 105; 115; 116; 95; 105; 110; 115; 116 ];
      [ 83; 111; 105; 108; 77; 111; 105; 48; 95; 49; 48; 99; 109; 95; 105; 110; 115; 116 ];
      [ 67; 97; 110; 111; 112; 73; 110; 116; 95; 105; 110; 115; 116 ];
      [ 65; 118; 103; 83; 117; 114; 102; 84; 95; 105; 110; 115; 116 ];
      [ 81; 97; 105; 114; 95; 102; 95; 105; 110; 115; 116 ];
      [ 87; 105; 110; 100; 95; 102; 95; 105; 110; 115; 116 ];
      [ 80; 115; 117; 114; 102; 95; 102; 95; 105; 110; 115; 116 ];
      [ 83; 111; 105; 108; 84; 77; 80; 48; 95; 49; 48; 99; 109; 95; 105; 110; 115; 116 ];
      [ 81; 115; 98; 95; 97; 99; 99 ];
      [ 83; 119; 110; 101; 116; 95; 116; 97; 118; 103 ];
      [ 76; 119; 110; 101; 116; 95; 116; 97; 118; 103 ];
      [ 81; 103; 95; 116; 97; 118; 103 ];
      [ 81; 104; 95; 116; 97; 118; 103 ];
      [ 81; 108; 101; 95; 116; 97; 118; 103 ];
      [ 83; 87; 100; 111; 119; 110; 95; 102; 95; 116; 97; 118; 103 ];
      [ 84; 97; 105; 114; 95; 102; 95; 105; 110; 115; 116 ] ])} = Stored_spec.names_def ()
let (stored_spec_place_among @ total) (k : t) (l : Stored_spec.signs list) (w : Stored_spec.signs) : {ok : unit | Stored_spec.place_among k l w === (match l with [] -> None | v :: r -> if Stored_spec.same_text v w then Some k else Stored_spec.place_among (k + 1Z) r w)} = Stored_spec.place_among_def k l w
let (stored_spec_is_word @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_word w === (match w with [] -> true | c :: r -> not (Stored_spec.is c 32) && not (Stored_spec.is c 10) && Stored_spec.is_word r)} = Stored_spec.is_word_def w
let (stored_spec_feature_of @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.feature_of w === (if Stored_spec.is_word w then Stored_spec.place_among 0Z (Stored_spec.names ()) w else None)} = Stored_spec.feature_of_def w
let (stored_spec_empty_from @ total) (k : t) (l : Stored_spec.signs list) : {ok : unit | Stored_spec.empty_from k l === (match l with [] -> Some k | w :: r -> (match w with [] -> Stored_spec.empty_from (k + 1Z) r | _ :: _ -> None))} = Stored_spec.empty_from_def k l
let (stored_spec_is_asked @ total) (a : Stored_spec.asked) : {ok : unit | Stored_spec.is_asked a === ((match Stored_spec.feature_of a.Stored_spec.name with Some _ -> true | None -> false) && (match Stored_spec.decimal 9Z a.Stored_spec.bound with Some _ -> true | None -> false))} = Stored_spec.is_asked_def a
let (stored_spec_is_value @ total) (star : bool) (w : Stored_spec.signs) : {ok : unit | Stored_spec.is_value star w === (if star then (match Stored_spec.decimal 6Z w with Some _ -> true | None -> false) else Stored_spec.is_loose_signed w)} = Stored_spec.is_value_def star w
let (stored_spec_row_with @ total) (star : bool) (side : Stored_spec.side) (value : Stored_spec.signs) (spread : Stored_spec.signs) (count : Stored_spec.signs) (k : Stored_spec.signs) (l : Stored_spec.signs list) : {ok : unit | Stored_spec.row_with star side value spread count k l === (if Stored_spec.is_value star value && Stored_spec.is_loose spread && Stored_spec.is_loose count then
      (match Stored_spec.number_of k, Stored_spec.empty_from 0Z l with Some number, Some gap -> Some { Stored_spec.gap; Stored_spec.number; Stored_spec.side; Stored_spec.count; Stored_spec.spread; Stored_spec.value; Stored_spec.star } | _ -> None)
      else None)} = Stored_spec.row_with_def star side value spread count k l
let (stored_spec_row_before @ total) (star : bool) (l : Stored_spec.signs list) : {ok : unit | Stored_spec.row_before star l === (match l with
      | i :: value :: spread :: count :: r when Stored_spec.is_bracketed i -> (match r with [ 114; 111; 111; 116 ] :: k :: l -> Stored_spec.row_with star (Stored_spec.Root i) value spread count k l | _ -> None)
      | value :: spread :: count :: bound :: sign :: name :: k :: l ->
      if Stored_spec.is_asked { Stored_spec.name; Stored_spec.bound } then
      (match sign with [ 60; 61 ] -> Stored_spec.row_with star (Stored_spec.Upto { Stored_spec.name; Stored_spec.bound }) value spread count k l | [ 62 ] -> Stored_spec.row_with star (Stored_spec.Above { Stored_spec.name; Stored_spec.bound }) value spread count k l | _ -> None)
      else None
      | _ -> None)} = Stored_spec.row_before_def star l
let (stored_spec_row_in @ total) (l : Stored_spec.signs list) : {ok : unit | Stored_spec.row_in l === (match l with [ 42 ] :: r -> Stored_spec.row_before true r | _ -> Stored_spec.row_before false l)} = Stored_spec.row_in_def l
let (stored_spec_split_of @ total) (r : Stored_spec.row) (a : Stored_spec.stub) (b : Stored_spec.stub) : {ok : unit | Stored_spec.split_of r a b === (let u = a.Stored_spec.row in let v = b.Stored_spec.row in
      if u.Stored_spec.number = 2Z * r.Stored_spec.number && v.Stored_spec.number = 2Z * r.Stored_spec.number + 1Z && u.Stored_spec.gap = r.Stored_spec.gap + 2Z && v.Stored_spec.gap = r.Stored_spec.gap + 2Z then
      (match u.Stored_spec.side, v.Stored_spec.side with
      | Stored_spec.Upto x, Stored_spec.Above y ->
      if Stored_spec.same_text x.Stored_spec.name y.Stored_spec.name && Stored_spec.same_text x.Stored_spec.bound y.Stored_spec.bound then
      (match Stored_spec.feature_of x.Stored_spec.name, Stored_spec.decimal 9Z x.Stored_spec.bound with Some feature, Some limit -> Some (Asked_spec.Split { Asked_spec.feature; Asked_spec.limit; Asked_spec.at_most = a.Stored_spec.place; Asked_spec.beyond = b.Stored_spec.place }) | _ -> None)
      else None
      | _ -> None)
      else None)} = Stored_spec.split_of_def r a b
let (stored_spec_is_top @ total) (r : Stored_spec.row) : {ok : unit | Stored_spec.is_top r === (r.Stored_spec.number = 1Z && r.Stored_spec.gap = 0Z && (match r.Stored_spec.side with Stored_spec.Root _ -> true | Stored_spec.Upto _ | Stored_spec.Above _ -> false))} = Stored_spec.is_top_def r
let (stored_spec_nodes_from @ total) (i : t) (open_ : Stored_spec.stub list) (nodes : Asked_spec.node list) (lines : Stored_spec.signs list) : {ok : unit | Stored_spec.nodes_from i open_ nodes lines === (match lines with
      | [] -> (match open_ with [ s ] -> if Stored_spec.is_top s.Stored_spec.row then Some nodes else None | _ -> None)
      | w :: later ->
      (match Stored_spec.row_in (Stored_spec.cut_on 32 [] [] w) with
      | None -> None
      | Some r ->
      if r.Stored_spec.star then (match Stored_spec.decimal 6Z r.Stored_spec.value with Some v -> Stored_spec.nodes_from (i - 1Z) ({ Stored_spec.place = i; Stored_spec.row = r } :: open_) (Asked_spec.Leaf v :: nodes) later | None -> None)
      else
      (match open_ with
      | a :: b :: rest -> (match Stored_spec.split_of r a b with Some n -> Stored_spec.nodes_from (i - 1Z) ({ Stored_spec.place = i; Stored_spec.row = r } :: rest) (n :: nodes) later | None -> None)
      | _ -> None)))} = Stored_spec.nodes_from_def i open_ nodes lines
let (stored_spec_nodes_said @ total) (w : Stored_spec.signs) : {ok : unit | Stored_spec.nodes_said w === (match Stored_spec.cut_on 10 [] [] w with [] :: lines -> Stored_spec.nodes_from (Asked_spec.many lines - 1Z) [] [] lines | _ -> None)} = Stored_spec.nodes_said_def w
let (sheet_spec_tree_of @ total) (g : Sheet_spec.given) : {ok : unit | Sheet_spec.tree_of g === (match g with Sheet_spec.Listed v -> v | Sheet_spec.Stored w -> (match Stored_spec.nodes_said w with Some nodes -> { Asked_spec.nodes } | None -> { Asked_spec.nodes = [] }))} = Sheet_spec.tree_of_def g
let (sheet_spec_trees_of @ total) (l : Sheet_spec.given list) : {ok : unit | Sheet_spec.trees_of l === (match l with [] -> [] | g :: r -> let v = Sheet_spec.tree_of g in v :: Sheet_spec.trees_of r)} = Sheet_spec.trees_of_def l
let (sheet_spec_forests_of @ total) (l : Sheet_spec.given_forest list) : {ok : unit | Sheet_spec.forests_of l === (match l with [] -> [] | g :: r -> { Asked_spec.zone = g.Sheet_spec.of_zone; Asked_spec.trees = Sheet_spec.trees_of g.Sheet_spec.given } :: Sheet_spec.forests_of r)} = Sheet_spec.forests_of_def l
let (sheet_spec_question_of @ total) (s : Sheet_spec.sheet) : {ok : unit | Sheet_spec.question_of s === ({ Asked_spec.leave = s.Sheet_spec.short; Asked_spec.scale = s.Sheet_spec.sizes; Asked_spec.time = s.Sheet_spec.at; Asked_spec.place = s.Sheet_spec.field; Asked_spec.zones = s.Sheet_spec.near; Asked_spec.images = s.Sheet_spec.days; Asked_spec.forests = Sheet_spec.forests_of s.Sheet_spec.stock; Asked_spec.pixels = s.Sheet_spec.seen })} = Sheet_spec.question_of_def s
let (sheet_spec_put_text @ total) (n : Stored_spec.signs) (l : Word_spec.word list) : {ok : unit | Sheet_spec.put_text n l === (match n with [] -> l | c :: r -> Word_spec.Word (Some (of_int c)) :: Sheet_spec.put_text r l)} = Sheet_spec.put_text_def n l
let (sheet_spec_put_given @ total) (g : Sheet_spec.given) (l : Word_spec.word list) : {ok : unit | Sheet_spec.put_given g l === (match g with Sheet_spec.Listed v -> Word_spec.Word (Some (Asked_spec.many v.Asked_spec.nodes)) :: Asked_spec.put_nodes v.Asked_spec.nodes l | Sheet_spec.Stored w -> Word_spec.Word (Some (-1Z)) :: Word_spec.Word (Some (Asked_spec.many w)) :: Sheet_spec.put_text w l)} = Sheet_spec.put_given_def g l
let (sheet_spec_put_trees @ total) (n : Sheet_spec.given list) (l : Word_spec.word list) : {ok : unit | Sheet_spec.put_trees n l === (match n with [] -> l | v :: r -> Sheet_spec.put_given v (Sheet_spec.put_trees r l))} = Sheet_spec.put_trees_def n l
let (sheet_spec_put_forests @ total) (n : Sheet_spec.given_forest list) (l : Word_spec.word list) : {ok : unit | Sheet_spec.put_forests n l === (match n with [] -> l | v :: r -> Word_spec.Word (Some v.Sheet_spec.of_zone) :: Word_spec.Word (Some (Asked_spec.many v.Sheet_spec.given)) :: Sheet_spec.put_trees v.Sheet_spec.given (Sheet_spec.put_forests r l))} = Sheet_spec.put_forests_def n l
let (sheet_spec_put_lists @ total) (s : Sheet_spec.sheet) : {ok : unit | Sheet_spec.put_lists s === (Word_spec.Word (Some (Asked_spec.many s.Sheet_spec.near)) :: Asked_spec.put_numbers s.Sheet_spec.near (Word_spec.Word (Some (Asked_spec.many s.Sheet_spec.days)) :: Asked_spec.put_images s.Sheet_spec.days (Word_spec.Word (Some (Asked_spec.many s.Sheet_spec.stock)) :: Sheet_spec.put_forests s.Sheet_spec.stock (Word_spec.Word (Some (Asked_spec.many s.Sheet_spec.seen)) :: Asked_spec.put_pixels s.Sheet_spec.seen []))))} = Sheet_spec.put_lists_def s
let (sheet_spec_written @ total) (s : Sheet_spec.sheet) : {ok : unit | Sheet_spec.written s === (Asked_spec.flag_word s.Sheet_spec.short :: Word_spec.Word (Some s.Sheet_spec.sizes.Asked_spec.a) :: Word_spec.Word (Some s.Sheet_spec.sizes.Asked_spec.b) :: Word_spec.Word (Some s.Sheet_spec.at) :: Word_spec.Word (Some s.Sheet_spec.field.Asked_spec.left) :: Word_spec.Word (Some s.Sheet_spec.field.Asked_spec.right) :: Word_spec.Word (Some s.Sheet_spec.field.Asked_spec.below) :: Word_spec.Word (Some s.Sheet_spec.field.Asked_spec.above) :: Sheet_spec.put_lists s)} = Sheet_spec.written_def s
let (sheet_spec_is_character @ total) (v : t) : {ok : unit | Sheet_spec.is_character v === (0Z <= v && v <= 255Z)} = Sheet_spec.is_character_def v
let (sheet_spec_all_characters @ total) (w : Stored_spec.signs) : {ok : unit | Sheet_spec.all_characters w === (match w with [] -> true | c :: r -> Sheet_spec.is_character (of_int c) && Sheet_spec.all_characters r)} = Sheet_spec.all_characters_def w
let (sheet_spec_is_given @ total) (g : Sheet_spec.given) : {ok : unit | Sheet_spec.is_given g === (match g with Sheet_spec.Listed _ -> true | Sheet_spec.Stored w -> Sheet_spec.all_characters w)} = Sheet_spec.is_given_def g
let (sheet_spec_all_given @ total) (l : Sheet_spec.given list) : {ok : unit | Sheet_spec.all_given l === (match l with [] -> true | g :: r -> Sheet_spec.is_given g && Sheet_spec.all_given r)} = Sheet_spec.all_given_def l
let (sheet_spec_stock_given @ total) (l : Sheet_spec.given_forest list) : {ok : unit | Sheet_spec.stock_given l === (match l with [] -> true | g :: r -> Sheet_spec.all_given g.Sheet_spec.given && Sheet_spec.stock_given r)} = Sheet_spec.stock_given_def l
let (sheet_spec_is_whole @ total) (s : Sheet_spec.sheet) : {ok : unit | Sheet_spec.is_whole s === (Asked_spec.images_even s.Sheet_spec.days && Sheet_spec.stock_given s.Sheet_spec.stock)} = Sheet_spec.is_whole_def s
let (sheet_spec_take_text @ total) (front : Stored_spec.signs) (n : t) (l : Word_spec.word list) : {ok : unit | Sheet_spec.take_text front n l === (if n = 0Z then Some { Sheet_spec.text_ = Asked_spec.onto front []; Sheet_spec.behind_text = l }
      else match l with Word_spec.Word (Some v) :: r -> if Sheet_spec.is_character v then (match to_int_opt v with Some c -> Sheet_spec.take_text (c :: front) (n - 1Z) r | None -> None) else None | _ -> None)} = Sheet_spec.take_text_def front n l
let (sheet_spec_take_given @ total) (l : Word_spec.word list) : {ok : unit | Sheet_spec.take_given l === (match l with
      | Word_spec.Word (Some k) :: r ->
      if k = -1Z then
      (match r with Word_spec.Word (Some n) :: r -> (match Sheet_spec.take_text [] n r with Some g -> Some { Sheet_spec.given_ = Sheet_spec.Stored g.Sheet_spec.text_; Sheet_spec.behind_given = g.Sheet_spec.behind_text } | None -> None) | _ -> None)
      else (match Asked_spec.take_nodes [] k r with Some g -> Some { Sheet_spec.given_ = Sheet_spec.Listed { Asked_spec.nodes = g.Asked_spec.nodes_ }; Sheet_spec.behind_given = g.Asked_spec.behind_nodes } | None -> None)
      | _ -> None)} = Sheet_spec.take_given_def l
let (sheet_spec_take_trees @ total) (front : Sheet_spec.given list) (n : t) (l : Word_spec.word list) : {ok : unit | Sheet_spec.take_trees front n l === (if n <= 0Z then (if n = 0Z then Some { Sheet_spec.trees_ = Asked_spec.onto front []; Sheet_spec.behind_trees = l } else None)
      else match Sheet_spec.take_given l with Some g -> Sheet_spec.take_trees (g.Sheet_spec.given_ :: front) (n - 1Z) g.Sheet_spec.behind_given | None -> None)} = Sheet_spec.take_trees_def front n l
let (sheet_spec_take_forests @ total) (front : Sheet_spec.given_forest list) (n : t) (l : Word_spec.word list) : {ok : unit | Sheet_spec.take_forests front n l === (if n <= 0Z then (if n = 0Z then Some { Sheet_spec.forests_ = Asked_spec.onto front []; Sheet_spec.behind_forests = l } else None)
      else match l with
      | Word_spec.Word (Some of_zone) :: Word_spec.Word (Some k) :: r -> (match Sheet_spec.take_trees [] k r with Some g -> Sheet_spec.take_forests ({ Sheet_spec.of_zone; Sheet_spec.given = g.Sheet_spec.trees_ } :: front) (n - 1Z) g.Sheet_spec.behind_trees | None -> None)
      | _ -> None)} = Sheet_spec.take_forests_def front n l
let (sheet_spec_counted_forests @ total) (l : Word_spec.word list) : {ok : unit | Sheet_spec.counted_forests l === (match l with Word_spec.Word (Some n) :: r -> Sheet_spec.take_forests [] n r | _ -> None)} = Sheet_spec.counted_forests_def l
let (sheet_spec_lists_in @ total) (s : Sheet_spec.sheet) (l : Word_spec.word list) : {ok : unit | Sheet_spec.lists_in s l === (match Asked_spec.counted_numbers l with
      | Some z ->
      (match Asked_spec.counted_images z.Asked_spec.behind_numbers with
      | Some i ->
      (match Sheet_spec.counted_forests i.Asked_spec.behind_images with
      | Some f -> (match Asked_spec.counted_pixels f.Sheet_spec.behind_forests with Some seen -> Some { s with Sheet_spec.near = z.Asked_spec.numbers_; Sheet_spec.days = i.Asked_spec.images_; Sheet_spec.stock = f.Sheet_spec.forests_; Sheet_spec.seen } | None -> None)
      | None -> None)
      | None -> None)
      | None -> None)} = Sheet_spec.lists_in_def s l
let (sheet_spec_reading @ total) (l : Word_spec.word list) : {ok : unit | Sheet_spec.reading l === (match l with
      | s :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: Word_spec.Word (Some at) :: Word_spec.Word (Some left) :: Word_spec.Word (Some right) :: Word_spec.Word (Some below) :: Word_spec.Word (Some above) :: r ->
      (match Asked_spec.flag_in s with Some short -> Sheet_spec.lists_in { Sheet_spec.short; Sheet_spec.sizes = { Asked_spec.a; Asked_spec.b }; Sheet_spec.at; Sheet_spec.field = { Asked_spec.left; Asked_spec.right; Asked_spec.below; Asked_spec.above }; Sheet_spec.near = []; Sheet_spec.days = []; Sheet_spec.stock = []; Sheet_spec.seen = [] } r | None -> None)
      | _ -> None)} = Sheet_spec.reading_def l
let (plain_stored_with_between @ total) (c : int) (l : Stored_spec.signs list) : {ok : unit | Plain_stored.with_between c l === (match l with [] -> [] | w :: r -> (match r with [] -> w | _ :: _ -> Text_laws.append w (c :: Plain_stored.with_between c r)))} = Plain_stored.with_between_def c l
let (plain_stored_with_newlines @ total) (l : Stored_spec.signs list) : {ok : unit | Plain_stored.with_newlines l === (match l with [] -> [] | w :: r -> Text_laws.append w (10 :: Plain_stored.with_newlines r))} = Plain_stored.with_newlines_def l
let (plain_stored_size_of @ total) (d : Plain_stored.drawn) : {ok : unit | Plain_stored.size_of d === (match d with Plain_stored.End _ -> 1Z | Plain_stored.Fork (f, low, high) -> 1Z + Plain_stored.size_of low + Plain_stored.size_of high)} = Plain_stored.size_of_def d
let (plain_stored_list_of @ total) (i : t) (d : Plain_stored.drawn) (later : Asked_spec.node list) : {ok : unit | Plain_stored.list_of i d later === (match d with
      | Plain_stored.End e -> (match Stored_spec.decimal 6Z e.Plain_stored.leaf with Some v -> Asked_spec.Leaf v :: later | None -> later)
      | Plain_stored.Fork (f, low, high) ->
      (match Stored_spec.feature_of f.Plain_stored.asks, Stored_spec.decimal 9Z f.Plain_stored.at_limit with
      | Some feature, Some limit ->
      let second = i + 1Z + Plain_stored.size_of low in
      Asked_spec.Split { Asked_spec.feature; limit; at_most = i + 1Z; beyond = second } :: Plain_stored.list_of (i + 1Z) low (Plain_stored.list_of second high later)
      | _ -> later))} = Plain_stored.list_of_def i d later
let (plain_stored_gaps @ total) (n : t) (l : Stored_spec.signs list) : {ok : unit | Plain_stored.gaps n l === (if n <= 0Z then l else [] :: Plain_stored.gaps (n - 1Z) l)} = Plain_stored.gaps_def n l
let (plain_stored_star_word @ total) (star : bool) : {ok : unit | Plain_stored.star_word star === (if star then [ [ 42 ] ] else [])} = Plain_stored.star_word_def star
let (plain_stored_words_from @ total) (side : Stored_spec.side) (u : Plain_stored.unused) (value : Stored_spec.signs) (star : bool) : {ok : unit | Plain_stored.words_from side u value star === (match side with
      | Stored_spec.Root image -> [ 114; 111; 111; 116 ] :: u.Plain_stored.size :: u.Plain_stored.error :: value :: image :: Plain_stored.star_word star
      | Stored_spec.Upto a -> a.Stored_spec.name :: [ 60; 61 ] :: a.Stored_spec.bound :: u.Plain_stored.size :: u.Plain_stored.error :: value :: Plain_stored.star_word star
      | Stored_spec.Above a -> a.Stored_spec.name :: [ 62 ] :: a.Stored_spec.bound :: u.Plain_stored.size :: u.Plain_stored.error :: value :: Plain_stored.star_word star)} = Plain_stored.words_from_def side u value star
let (plain_stored_line_of @ total) (k : t) (n : t) (side : Stored_spec.side) (u : Plain_stored.unused) (value : Stored_spec.signs) (star : bool) : {ok : unit | Plain_stored.line_of k n side u value star === (Plain_stored.with_between 32 (Plain_stored.gaps n (Text_spec.digits k [ 41 ] :: Plain_stored.words_from side u value star)))} = Plain_stored.line_of_def k n side u value star
let (plain_stored_lines_of @ total) (k : t) (n : t) (side : Stored_spec.side) (d : Plain_stored.drawn) (later : Stored_spec.signs list) : {ok : unit | Plain_stored.lines_of k n side d later === (match d with
      | Plain_stored.End e -> Plain_stored.line_of k n side e.Plain_stored.end_unused e.Plain_stored.leaf true :: later
      | Plain_stored.Fork (f, low, high) ->
      Plain_stored.line_of k n side f.Plain_stored.unused f.Plain_stored.mean false
      :: Plain_stored.lines_of (2Z * k) (n + 2Z) (Stored_spec.Upto { Stored_spec.name = f.Plain_stored.asks; Stored_spec.bound = f.Plain_stored.at_limit }) low (Plain_stored.lines_of (2Z * k + 1Z) (n + 2Z) (Stored_spec.Above { Stored_spec.name = f.Plain_stored.asks; Stored_spec.bound = f.Plain_stored.at_limit }) high later))} = Plain_stored.lines_of_def k n side d later
let (plain_stored_text_of @ total) (p : Plain_stored.picture) : {ok : unit | Plain_stored.text_of p === (Plain_stored.with_newlines (Plain_stored.lines_of 1Z 0Z (Stored_spec.Root p.Plain_stored.image) p.Plain_stored.tree []))} = Plain_stored.text_of_def p
let (plain_stored_is_unused @ total) (u : Plain_stored.unused) : {ok : unit | Plain_stored.is_unused u === (Stored_spec.is_loose u.Plain_stored.size && Stored_spec.is_loose u.Plain_stored.error)} = Plain_stored.is_unused_def u
let (plain_stored_is_drawn @ total) (d : Plain_stored.drawn) : {ok : unit | Plain_stored.is_drawn d === (match d with
      | Plain_stored.End e -> Plain_stored.is_unused e.Plain_stored.end_unused && (match Stored_spec.decimal 6Z e.Plain_stored.leaf with Some _ -> true | None -> false)
      | Plain_stored.Fork (f, low, high) ->
      Plain_stored.is_unused f.Plain_stored.unused && Stored_spec.is_loose_signed f.Plain_stored.mean && (match Stored_spec.feature_of f.Plain_stored.asks with Some _ -> true | None -> false)
      && (match Stored_spec.decimal 9Z f.Plain_stored.at_limit with Some _ -> true | None -> false)
      && Plain_stored.is_drawn low && Plain_stored.is_drawn high)} = Plain_stored.is_drawn_def d
let (plain_stored_is_picture @ total) (p : Plain_stored.picture) : {ok : unit | Plain_stored.is_picture p === (Stored_spec.is_bracketed p.Plain_stored.image && Plain_stored.is_drawn p.Plain_stored.tree)} = Plain_stored.is_picture_def p
let (plain_stored_until @ total) (c : int) (w : Stored_spec.signs) : {ok : unit | Plain_stored.until c w === (match w with [] -> [] | d :: r -> if Stored_spec.is d c then [] else d :: Plain_stored.until c r)} = Plain_stored.until_def c w
let (plain_stored_beyond @ total) (c : int) (w : Stored_spec.signs) : {ok : unit | Plain_stored.beyond c w === (match w with [] -> None | d :: r -> if Stored_spec.is d c then Some r else Plain_stored.beyond c r)} = Plain_stored.beyond_def c w
let (plain_stored_has_some @ total) (w : Stored_spec.signs) : {ok : unit | Plain_stored.has_some w === (match w with [] -> false | _ :: _ -> true)} = Plain_stored.has_some_def w
let (plain_stored_times_tens @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Plain_stored.times_tens p w === (match Text_laws.value w with Some v -> Some (v * Stored_spec.tens p) | None -> None)} = Plain_stored.times_tens_def p w
let (plain_stored_plain_unsigned @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Plain_stored.plain_unsigned p w === (let whole = Plain_stored.until 46 w in
      match Plain_stored.beyond 46 w with
      | None -> if Plain_stored.has_some whole then Plain_stored.times_tens p whole else None
      | Some part ->
      let n = Asked_spec.many part in
      if Plain_stored.has_some whole && Plain_stored.has_some part && n <= p then Plain_stored.times_tens (p - n) (Text_laws.append whole part) else None)} = Plain_stored.plain_unsigned_def p w
let (plain_stored_plain_decimal @ total) (p : t) (w : Stored_spec.signs) : {ok : unit | Plain_stored.plain_decimal p w === (match w with [] -> None | c :: r -> if Stored_spec.is c 45 then (match Plain_stored.plain_unsigned p r with Some v -> Some (0Z - v) | None -> None) else Plain_stored.plain_unsigned p w)} = Plain_stored.plain_decimal_def p w
let (plain_stored_how_many @ total) (c : int) (w : Stored_spec.signs) : {ok : unit | Plain_stored.how_many c w === (match w with [] -> 0Z | d :: r -> (if Stored_spec.is d c then 1Z else 0Z) + Plain_stored.how_many c r)} = Plain_stored.how_many_def c w
let (plain_stored_digits_and_points @ total) (w : Stored_spec.signs) : {ok : unit | Plain_stored.digits_and_points w === (match w with [] -> true | c :: r -> (Stored_spec.is_numeral c || Stored_spec.is c 46) && Plain_stored.digits_and_points r)} = Plain_stored.digits_and_points_def w
let (plain_stored_plain_loose @ total) (w : Stored_spec.signs) : {ok : unit | Plain_stored.plain_loose w === (Plain_stored.digits_and_points w && Plain_stored.how_many 46 w <= 1Z && Plain_stored.how_many 46 w < Asked_spec.many w)} = Plain_stored.plain_loose_def w
let (plain_stored_name_at @ total) (k : t) (l : Stored_spec.signs list) : {ok : unit | Plain_stored.name_at k l === (match l with [] -> None | w :: r -> if k = 0Z then Some w else Plain_stored.name_at (k - 1Z) r)} = Plain_stored.name_at_def k l
let (heart_laws_trees_listed @ total) (l : Asked_spec.tree list) : {ok : unit | Heart_laws.trees_listed l === (match l with [] -> [] | v :: r -> Sheet_spec.Listed v :: Heart_laws.trees_listed r)} = Heart_laws.trees_listed_def l
let (heart_laws_forests_listed @ total) (l : Asked_spec.forest list) : {ok : unit | Heart_laws.forests_listed l === (match l with [] -> [] | v :: r -> { Sheet_spec.of_zone = v.Asked_spec.zone; Sheet_spec.given = Heart_laws.trees_listed v.Asked_spec.trees } :: Heart_laws.forests_listed r)} = Heart_laws.forests_listed_def l
let (heart_laws_sheet_of @ total) (q : Asked_spec.question) : {ok : unit | Heart_laws.sheet_of q === ({ Sheet_spec.short = q.Asked_spec.leave; Sheet_spec.sizes = q.Asked_spec.scale; Sheet_spec.at = q.Asked_spec.time; Sheet_spec.field = q.Asked_spec.place; Sheet_spec.near = q.Asked_spec.zones; Sheet_spec.days = q.Asked_spec.images; Sheet_spec.stock = Heart_laws.forests_listed q.Asked_spec.forests; Sheet_spec.seen = q.Asked_spec.pixels })} = Heart_laws.sheet_of_def q
let (heart_laws_is_unread @ total) (g : Sheet_spec.given) : {ok : unit | Heart_laws.is_unread g === (match g with Sheet_spec.Listed _ -> false | Sheet_spec.Stored w -> (match Stored_spec.nodes_said w with Some _ -> false | None -> true))} = Heart_laws.is_unread_def g
let (heart_laws_some_unread @ total) (l : Sheet_spec.given list) : {ok : unit | Heart_laws.some_unread l === (match l with [] -> false | g :: r -> Heart_laws.is_unread g || Heart_laws.some_unread r)} = Heart_laws.some_unread_def l
let (heart_laws_stock_unread @ total) (l : Sheet_spec.given_forest list) : {ok : unit | Heart_laws.stock_unread l === (match l with [] -> false | g :: r -> Heart_laws.some_unread g.Sheet_spec.given || Heart_laws.stock_unread r)} = Heart_laws.stock_unread_def l
let (range_spec_in_ @ total) (low : t) (v : t) (high : t) : {ok : unit | Range_spec.in_ low v high === (low <= v && v <= high)} = Range_spec.in__def low v high
let (range_spec_in_or_missing @ total) (low : t) (v : t option) (high : t) : {ok : unit | Range_spec.in_or_missing low v high === (match v with None -> true | Some v -> Range_spec.in_ low v high)} = Range_spec.in_or_missing_def low v high
let (range_spec_stored_in @ total) (v : t option) : {ok : unit | Range_spec.stored_in v === (Range_spec.in_or_missing 0Z v 65_535Z)} = Range_spec.stored_in_def v
let (range_spec_scenes_in @ total) (l : Asked_spec.pixel list) : {ok : unit | Range_spec.scenes_in l === (match l with [] -> true | p :: r -> Range_spec.stored_in p.Asked_spec.b1 && Range_spec.stored_in p.Asked_spec.b2 && Range_spec.stored_in p.Asked_spec.b3 && Range_spec.stored_in p.Asked_spec.b4 && Range_spec.stored_in p.Asked_spec.b5 && Range_spec.stored_in p.Asked_spec.b6 && Range_spec.stored_in p.Asked_spec.b7 && Range_spec.stored_in p.Asked_spec.heat && Range_spec.scenes_in r)} = Range_spec.scenes_in_def l
let (range_spec_time_in @ total) (v : t) : {ok : unit | Range_spec.time_in v === (Range_spec.in_ (-100_000_000_000_000Z) v 100_000_000_000_000Z)} = Range_spec.time_in_def v
let (range_spec_times_rise @ total) (last : t) (l : Asked_spec.image list) : {ok : unit | Range_spec.times_rise last l === (match l with [] -> true | i :: r -> last < i.Asked_spec.taken && i.Asked_spec.taken <= 100_000_000_000_000Z && Range_spec.times_rise i.Asked_spec.taken r)} = Range_spec.times_rise_def last l
let (range_spec_weather_in @ total) (v : t option) : {ok : unit | Range_spec.weather_in v === (Range_spec.in_or_missing (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z)} = Range_spec.weather_in_def v
let (range_spec_fours_in @ total) (l : Asked_spec.four list) : {ok : unit | Range_spec.fours_in l === (match l with [] -> true | v :: r -> Range_spec.weather_in v.Asked_spec.lower_left && Range_spec.weather_in v.Asked_spec.lower_right && Range_spec.weather_in v.Asked_spec.upper_left && Range_spec.weather_in v.Asked_spec.upper_right && Range_spec.fours_in r)} = Range_spec.fours_in_def l
let (range_spec_weathers_in @ total) (l : Asked_spec.image list) : {ok : unit | Range_spec.weathers_in l === (match l with [] -> true | i :: r -> Range_spec.fours_in i.Asked_spec.quantities && Range_spec.weathers_in r)} = Range_spec.weathers_in_def l
let (range_spec_far_in @ total) (v : t) : {ok : unit | Range_spec.far_in v === (Range_spec.in_ (-1_000_000_000_000Z) v 1_000_000_000_000Z)} = Range_spec.far_in_def v
let (range_spec_place_in @ total) (p : Asked_spec.place) : {ok : unit | Range_spec.place_in p === (Range_spec.far_in p.Asked_spec.left && Range_spec.far_in p.Asked_spec.right && Range_spec.far_in p.Asked_spec.below && Range_spec.far_in p.Asked_spec.above && p.Asked_spec.left < p.Asked_spec.right && p.Asked_spec.below < p.Asked_spec.above)} = Range_spec.place_in_def p
let (range_spec_pixels_inside @ total) (p : Asked_spec.place) (l : Asked_spec.pixel list) : {ok : unit | Range_spec.pixels_inside p l === (match l with [] -> true | v :: r -> Range_spec.in_ p.Asked_spec.left v.Asked_spec.x p.Asked_spec.right && Range_spec.in_ p.Asked_spec.below v.Asked_spec.y p.Asked_spec.above && Range_spec.pixels_inside p r)} = Range_spec.pixels_inside_def p l
let (range_spec_is_new @ total) (v : t) (l : t list) : {ok : unit | Range_spec.is_new v l === (match l with [] -> true | w :: r -> v <> w && Range_spec.is_new v r)} = Range_spec.is_new_def v l
let (range_spec_zones_in @ total) (l : t list) : {ok : unit | Range_spec.zones_in l === (match l with [] -> true | z :: r -> Range_spec.in_ 1Z z 100Z && Range_spec.is_new z r && Range_spec.zones_in r)} = Range_spec.zones_in_def l
let (range_spec_zones_of @ total) (l : Asked_spec.forest list) : {ok : unit | Range_spec.zones_of l === (match l with [] -> [] | f :: r -> f.Asked_spec.zone :: Range_spec.zones_of r)} = Range_spec.zones_of_def l
let (range_spec_node_in @ total) (n : t) (i : t) (v : Asked_spec.node) : {ok : unit | Range_spec.node_in n i v === (match v with | Asked_spec.Leaf v -> Range_spec.in_ (-1_000_000_000Z) v 1_000_000_000Z | Asked_spec.Split s -> Range_spec.in_ 0Z s.Asked_spec.feature 25Z && Range_spec.in_ (-1_000_000_000_000_000_000Z) s.Asked_spec.limit 1_000_000_000_000_000_000Z && i < s.Asked_spec.at_most && s.Asked_spec.at_most < n && i < s.Asked_spec.beyond && s.Asked_spec.beyond < n)} = Range_spec.node_in_def n i v
let (range_spec_nodes_in @ total) (n : t) (i : t) (l : Asked_spec.node list) : {ok : unit | Range_spec.nodes_in n i l === (match l with [] -> true | v :: r -> Range_spec.node_in n i v && Range_spec.nodes_in n (i + 1Z) r)} = Range_spec.nodes_in_def n i l
let (range_spec_children_of @ total) (l : Asked_spec.node list) (front : t list) : {ok : unit | Range_spec.children_of l front === (match l with [] -> front | v :: r -> Range_spec.children_of r (match v with Asked_spec.Leaf _ -> front | Asked_spec.Split s -> s.Asked_spec.at_most :: s.Asked_spec.beyond :: front))} = Range_spec.children_of_def l front
let (range_spec_cut_at @ total) (m : t) (l : t list) (h : Range_spec.halves) : {ok : unit | Range_spec.cut_at m l h === (match l with [] -> h | v :: r -> Range_spec.cut_at m r (if v < m then { Range_spec.under = v :: h.Range_spec.under; over = h.Range_spec.over } else { Range_spec.under = h.Range_spec.under; over = v :: h.Range_spec.over }))} = Range_spec.cut_at_def m l h
let (range_spec_each_once @ total) (low : t) (size : t) (l : t list) : {ok : unit | Range_spec.each_once low size l === (if size <= 0Z then (match l with [] -> true | _ -> false) else if size = 1Z then (match l with [ v ] -> v = low | _ -> false) else let half = size / 2Z in let h = Range_spec.cut_at (low + half) l { Range_spec.under = []; over = [] } in Range_spec.each_once low half h.Range_spec.under && Range_spec.each_once (low + half) (size - half) h.Range_spec.over)} = Range_spec.each_once_def low size l
let (range_spec_trees_in @ total) (l : Asked_spec.tree list) : {ok : unit | Range_spec.trees_in l === (match l with [] -> true | v :: r -> let n = Asked_spec.many v.Asked_spec.nodes in Range_spec.in_ 1Z n 100_000Z && Range_spec.nodes_in n 0Z v.Asked_spec.nodes && Range_spec.each_once 1Z (n - 1Z) (Range_spec.children_of v.Asked_spec.nodes []) && Range_spec.trees_in r)} = Range_spec.trees_in_def l
let (range_spec_forests_in @ total) (l : Asked_spec.forest list) : {ok : unit | Range_spec.forests_in l === (match l with [] -> true | f :: r -> Range_spec.in_ 1Z (Asked_spec.many f.Asked_spec.trees) 1_000Z && Range_spec.trees_in f.Asked_spec.trees && Range_spec.forests_in r)} = Range_spec.forests_in_def l
let (range_spec_scale_in @ total) (s : Asked_spec.scale) : {ok : unit | Range_spec.scale_in s === (Range_spec.in_ 1Z s.Asked_spec.a 1_000_000_000Z && Range_spec.in_ 1Z s.Asked_spec.b 1_000_000_000Z)} = Range_spec.scale_in_def s
let (range_spec_refusal_of @ total) (q : Asked_spec.question) : {ok : unit | Range_spec.refusal_of q === (if not (Asked_spec.many q.Asked_spec.images <= 100Z && Asked_spec.many q.Asked_spec.zones <= 20Z && Asked_spec.many q.Asked_spec.forests <= 20Z) then 11Z else if not (Range_spec.scenes_in q.Asked_spec.pixels) then 12Z else if not (Range_spec.time_in q.Asked_spec.time && Range_spec.times_rise (-100_000_000_000_001Z) q.Asked_spec.images) then 13Z else if not (Range_spec.weathers_in q.Asked_spec.images) then 14Z else if not (Range_spec.place_in q.Asked_spec.place && Range_spec.pixels_inside q.Asked_spec.place q.Asked_spec.pixels) then 15Z else if not (Range_spec.zones_in q.Asked_spec.zones && Range_spec.zones_in (Range_spec.zones_of q.Asked_spec.forests)) then 16Z else if not (Range_spec.forests_in q.Asked_spec.forests) then 17Z else if not (Range_spec.scale_in q.Asked_spec.scale) then 18Z else 0Z)} = Range_spec.refusal_of_def q
let (root_spec_root_at_most @ total) (red : t) (near : t) (limit : t) : {ok : unit | Root_spec.root_at_most red near limit === (let s = (2Z * near + 1Z) * 1_000_000_000Z - 2Z * limit in s <= 0Z || s * s <= ((2Z * near - 1Z) * (2Z * near - 1Z) + 8Z * red) * 1_000_000_000_000_000_000Z)} = Root_spec.root_at_most_def red near limit
let (forest_spec_with_number @ total) (h : Forest_spec.held) (v : t option) : {ok : unit | Forest_spec.with_number h v === (match v with None -> h | Some v -> { Forest_spec.total = h.Forest_spec.total + v; count = h.Forest_spec.count + 1Z })} = Forest_spec.with_number_def h v
let (forest_spec_with_image @ total) (day : Forest_spec.held_four list) (l : Asked_spec.four list) : {ok : unit | Forest_spec.with_image day l === (match day, l with | h :: d, v :: r -> { Forest_spec.h1 = Forest_spec.with_number h.Forest_spec.h1 v.Asked_spec.lower_left; h2 = Forest_spec.with_number h.Forest_spec.h2 v.Asked_spec.lower_right; h3 = Forest_spec.with_number h.Forest_spec.h3 v.Asked_spec.upper_left; h4 = Forest_spec.with_number h.Forest_spec.h4 v.Asked_spec.upper_right } :: Forest_spec.with_image d r | _ -> [])} = Forest_spec.with_image_def day l
let (forest_spec_nothing @ total) (u : unit) : {ok : unit | Forest_spec.nothing () === (let n = { Forest_spec.total = 0Z; count = 0Z } in { Forest_spec.h1 = n; h2 = n; h3 = n; h4 = n })} = Forest_spec.nothing_def ()
let (forest_spec_nothings @ total) (n : t) : {ok : unit | Forest_spec.nothings n === (if n <= 0Z then [] else Forest_spec.nothing () :: Forest_spec.nothings (n - 1Z))} = Forest_spec.nothings_def n
let (forest_spec_is_of_day @ total) (time : t) (i : Asked_spec.image) : {ok : unit | Forest_spec.is_of_day time i === (time - 43_200_000Z <= i.Asked_spec.taken && i.Asked_spec.taken < time + 43_200_000Z)} = Forest_spec.is_of_day_def time i
let (forest_spec_day_over @ total) (time : t) (l : Asked_spec.image list) (day : Forest_spec.held_four list) : {ok : unit | Forest_spec.day_over time l day === (match l with [] -> day | i :: r -> Forest_spec.day_over time r (if Forest_spec.is_of_day time i then Forest_spec.with_image day i.Asked_spec.quantities else day))} = Forest_spec.day_over_def time l day
let (forest_spec_has_day @ total) (time : t) (l : Asked_spec.image list) : {ok : unit | Forest_spec.has_day time l === (match l with [] -> false | i :: r -> Forest_spec.is_of_day time i || Forest_spec.has_day time r)} = Forest_spec.has_day_def time l
let (forest_spec_weights_of @ total) (p : Asked_spec.place) (x : t) (y : t) : {ok : unit | Forest_spec.weights_of p x y === ({ Forest_spec.w1 = (p.Asked_spec.right - x) * (p.Asked_spec.above - y); w2 = (x - p.Asked_spec.left) * (p.Asked_spec.above - y); w3 = (p.Asked_spec.right - x) * (y - p.Asked_spec.below); w4 = (x - p.Asked_spec.left) * (y - p.Asked_spec.below) })} = Forest_spec.weights_of_def p x y
let (forest_spec_with_cell @ total) (y : Forest_spec.line) (w : t) (h : Forest_spec.held) : {ok : unit | Forest_spec.with_cell y w h === (if w = 0Z then y else if h.Forest_spec.count = 0Z then { Forest_spec.sum = y.Forest_spec.sum; weight = y.Forest_spec.weight; lost = true } else { Forest_spec.sum = { Forest_spec.top = y.Forest_spec.sum.Forest_spec.top * h.Forest_spec.count + w * h.Forest_spec.total * y.Forest_spec.sum.Forest_spec.low; low = y.Forest_spec.sum.Forest_spec.low * h.Forest_spec.count }; weight = y.Forest_spec.weight + w; lost = y.Forest_spec.lost })} = Forest_spec.with_cell_def y w h
let (forest_spec_between_four @ total) (leave : bool) (w : Forest_spec.weights) (h : Forest_spec.held_four) : {ok : unit | Forest_spec.between_four leave w h === (let y = Forest_spec.with_cell (Forest_spec.with_cell (Forest_spec.with_cell (Forest_spec.with_cell { Forest_spec.sum = { Forest_spec.top = 0Z; low = 1Z }; weight = 0Z; lost = false } w.Forest_spec.w1 h.Forest_spec.h1) w.Forest_spec.w2 h.Forest_spec.h2) w.Forest_spec.w3 h.Forest_spec.h3) w.Forest_spec.w4 h.Forest_spec.h4 in if y.Forest_spec.weight = 0Z || (y.Forest_spec.lost && not leave) then None else Some { Forest_spec.top = y.Forest_spec.sum.Forest_spec.top; low = y.Forest_spec.sum.Forest_spec.low * y.Forest_spec.weight })} = Forest_spec.between_four_def leave w h
let (forest_spec_bands_of @ total) (p : Asked_spec.pixel) : {ok : unit | Forest_spec.bands_of p === (match p.Asked_spec.b1, p.Asked_spec.b2, p.Asked_spec.b3, p.Asked_spec.b4 with | Some v1, Some v2, Some v3, Some v4 -> (match p.Asked_spec.b5, p.Asked_spec.b6, p.Asked_spec.b7, p.Asked_spec.heat with Some v5, Some v6, Some v7, Some v8 -> Some { Forest_spec.v1; v2; v3; v4; v5; v6; v7; v8 } | _ -> None) | _ -> None)} = Forest_spec.bands_of_def p
let (forest_spec_apart @ total) (u : t) (v : t) : {ok : unit | Forest_spec.apart u v === (if u + v = 0Z then Forest_spec.Part { Forest_spec.top = 0Z; low = 1Z } else Forest_spec.Part { Forest_spec.top = (u - v) * 1_000_000_000Z; low = u + v })} = Forest_spec.apart_def u v
let (forest_spec_adjusted @ total) (red : t) (near : t) : {ok : unit | Forest_spec.adjusted red near === (Forest_spec.Part { Forest_spec.top = 3Z * (near - red) * 1_000_000_000Z; low = 2Z * (near + red) + 1Z })} = Forest_spec.adjusted_def red near
let (forest_spec_brightness @ total) (v : Forest_spec.bands) : {ok : unit | Forest_spec.brightness v === (Forest_spec.Part { Forest_spec.top = (356Z * v.Forest_spec.v1 + 130Z * v.Forest_spec.v2 + 373Z * v.Forest_spec.v3 + 85Z * v.Forest_spec.v4 + 72Z * v.Forest_spec.v5 - 18Z) * 1_000_000_000Z; low = 1_016Z })} = Forest_spec.brightness_def v
let (forest_spec_warmth @ total) (heat : t) : {ok : unit | Forest_spec.warmth heat === (Forest_spec.Part { Forest_spec.top = (341_802Z * heat + 14_900_000_000Z) * 10Z; low = 1Z })} = Forest_spec.warmth_def heat
let (forest_spec_nine @ total) (v : Forest_spec.bands) (l : Forest_spec.feature_value list) : {ok : unit | Forest_spec.nine v l === (Forest_spec.Root { Forest_spec.red = v.Forest_spec.v4; near = v.Forest_spec.v5 } :: Forest_spec.apart v.Forest_spec.v5 v.Forest_spec.v6 :: Forest_spec.apart v.Forest_spec.v5 v.Forest_spec.v4 :: Forest_spec.apart v.Forest_spec.v3 v.Forest_spec.v5 :: Forest_spec.adjusted v.Forest_spec.v4 v.Forest_spec.v5 :: Forest_spec.apart v.Forest_spec.v6 v.Forest_spec.v5 :: Forest_spec.apart v.Forest_spec.v5 v.Forest_spec.v7 :: Forest_spec.brightness v :: Forest_spec.warmth v.Forest_spec.v8 :: l)} = Forest_spec.nine_def v l
let (forest_spec_quantities_at @ total) (leave : bool) (w : Forest_spec.weights) (day : Forest_spec.held_four list) : {ok : unit | Forest_spec.quantities_at leave w day === (match day with | [] -> Some [] | h :: r -> (match Forest_spec.between_four leave w h with None -> None | Some f -> (match Forest_spec.quantities_at leave w r with None -> None | Some l -> Some (Forest_spec.Part f :: l))))} = Forest_spec.quantities_at_def leave w day
let (forest_spec_at_most_limit @ total) (f : Forest_spec.feature_value) (limit : t) : {ok : unit | Forest_spec.at_most_limit f limit === (match f with Forest_spec.Root r -> Root_spec.root_at_most r.Forest_spec.red r.Forest_spec.near limit | Forest_spec.Part f -> f.Forest_spec.top <= limit * f.Forest_spec.low)} = Forest_spec.at_most_limit_def f limit
let (forest_spec_feature_at @ total) (n : t) (l : Forest_spec.feature_value list) : {ok : unit | Forest_spec.feature_at n l === (match l with [] -> Forest_spec.Part { Forest_spec.top = 0Z; low = 1Z } | f :: r -> if n <= 0Z then f else Forest_spec.feature_at (n - 1Z) r)} = Forest_spec.feature_at_def n l
let (forest_spec_walk @ total) (features : Forest_spec.feature_value list) (i : t) (k : t) (l : Asked_spec.node list) : {ok : unit | Forest_spec.walk features i k l === (match l with | [] -> None | v :: r -> if i < k then Forest_spec.walk features (i + 1Z) k r else (match v with Asked_spec.Leaf v -> Some v | Asked_spec.Split s -> Forest_spec.walk features (i + 1Z) (if Forest_spec.at_most_limit (Forest_spec.feature_at s.Asked_spec.feature features) s.Asked_spec.limit then s.Asked_spec.at_most else s.Asked_spec.beyond) r))} = Forest_spec.walk_def features i k l
let (forest_spec_over_trees @ total) (features : Forest_spec.feature_value list) (l : Asked_spec.tree list) (sum : t) : {ok : unit | Forest_spec.over_trees features l sum === (match l with [] -> sum | v :: r -> Forest_spec.over_trees features r (match Forest_spec.walk features 0Z 0Z v.Asked_spec.nodes with Some n -> sum + n | None -> sum))} = Forest_spec.over_trees_def features l sum
let (forest_spec_trees_for @ total) (zone : t) (l : Asked_spec.forest list) : {ok : unit | Forest_spec.trees_for zone l === (match l with [] -> None | f :: r -> if f.Asked_spec.zone = zone then Some f.Asked_spec.trees else Forest_spec.trees_for zone r)} = Forest_spec.trees_for_def zone l
let (forest_spec_without @ total) (why : t) : {ok : unit | Forest_spec.without why === ({ Forest_spec.number = None; why })} = Forest_spec.without_def why
let (forest_spec_pixel_told @ total) (q : Asked_spec.question) (day : Forest_spec.held_four list) (some : bool) (trees : Asked_spec.tree list) (p : Asked_spec.pixel) : {ok : unit | Forest_spec.pixel_told q day some trees p === (match Forest_spec.bands_of p with | None -> Forest_spec.without 3Z | Some v -> if not some then Forest_spec.without 4Z else (match Forest_spec.quantities_at q.Asked_spec.leave (Forest_spec.weights_of q.Asked_spec.place p.Asked_spec.x p.Asked_spec.y) day with | None -> Forest_spec.without 5Z | Some l -> { Forest_spec.number = Some (Cell_spec.nearest (Forest_spec.over_trees (Forest_spec.nine v l) trees 0Z * q.Asked_spec.scale.Asked_spec.a) (Asked_spec.many trees * q.Asked_spec.scale.Asked_spec.b)); why = 0Z }))} = Forest_spec.pixel_told_def q day some trees p
let (forest_spec_over_pixels @ total) (q : Asked_spec.question) (day : Forest_spec.held_four list) (some : bool) (trees : Asked_spec.tree list) (zone : t) (l : Asked_spec.pixel list) (front : t option list) : {ok : unit | Forest_spec.over_pixels q day some trees zone l front === (match l with [] -> Asked_spec.onto front [] | p :: r -> let a = Forest_spec.pixel_told q day some trees p in Forest_spec.over_pixels q day some trees zone r (Some zone :: Some a.Forest_spec.why :: a.Forest_spec.number :: front))} = Forest_spec.over_pixels_def q day some trees zone l front
let (forest_spec_each_without @ total) (why : t) (zone : t option) (l : Asked_spec.pixel list) (front : t option list) : {ok : unit | Forest_spec.each_without why zone l front === (match l with [] -> Asked_spec.onto front [] | _ :: r -> Forest_spec.each_without why zone r (zone :: Some why :: None :: front))} = Forest_spec.each_without_def why zone l front
let (forest_spec_figures @ total) (q : Asked_spec.question) : {ok : unit | Forest_spec.figures q === (match q.Asked_spec.zones with | [] -> Forest_spec.each_without 1Z None q.Asked_spec.pixels [] | zone :: _ -> (match Forest_spec.trees_for zone q.Asked_spec.forests with None -> Forest_spec.each_without 2Z (Some zone) q.Asked_spec.pixels [] | Some trees -> Forest_spec.over_pixels q (Forest_spec.day_over q.Asked_spec.time q.Asked_spec.images (Forest_spec.nothings 17Z)) (Forest_spec.has_day q.Asked_spec.time q.Asked_spec.images) trees zone q.Asked_spec.pixels []))} = Forest_spec.figures_def q
let (node_laws_length @ total) (l : ('a : immutable_data) list) : {ok : unit | Node_laws.length l === (match l with [] -> 0Z | _ :: r -> 1Z + Node_laws.length r)} = Node_laws.length_def l
END
# The same for the characters: how a line is cut into words, what a word means, and how a value has to be written.
cat > build/stored_forest/letters.ml <<'END'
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
let (stored_spec_cut_on @ total) (c : int) (word : Stored_spec.signs) (front : Stored_spec.signs list) (w : Stored_spec.signs) : {ok : unit | Stored_spec.cut_on c word front w === (match w with [] -> Asked_spec.onto word [] :: front | d :: r -> if d = c then Stored_spec.cut_on c [] (Asked_spec.onto word [] :: front) r else Stored_spec.cut_on c (d :: word) front r)} = Stored_spec.cut_on_def c word front w
let (stored_spec_numeral @ total) (c : int) : {ok : unit | Stored_spec.numeral c === (Bigint.of_int (c - 48))} = Stored_spec.numeral_def c
let (stored_spec_is @ total) (c : int) (d : int) : {ok : unit | Stored_spec.is c d === (c = d)} = Stored_spec.is_def c d
let (stored_spec_is_numeral @ total) (c : int) : {ok : unit | Stored_spec.is_numeral c === (48 <= c && c <= 57)} = Stored_spec.is_numeral_def c
let (stored_spec_same_text @ total) (v : Stored_spec.signs) (w : Stored_spec.signs) : {ok : unit | Stored_spec.same_text v w === (match v, w with [], [] -> true | c :: v, d :: w -> c = d && Stored_spec.same_text v w | _ -> false)} = Stored_spec.same_text_def v w
END
# A law for inputs that do not exist says nothing. Here are inputs of any size for each condition that a law above has.
cat > build/stored_forest/premises.ml <<'END'
(* The conditions of the laws in contract.ml are met: by questions with any scale, [short], limit and leaves and any number of pixels, that are not refused. For one pixel they give a
   number. *)
open Bigint
open Asked_spec
open Plain_range
open Plain_forest

(* [n] things that are alike. *)
let[@def] rec copies (n : t) (v : ('a : immutable_data)) : 'a list = if n <= 0Z then [] else v :: copies (n - 1Z) v
[@@decreases if n <= 0Z then 0Z else n]
let rec (copied @ total) (n : {n : t | 0Z <= n}) (v : ('a : immutable_data)) : {u : unit | amount_of (copies n v) = n} = copies_def n v; amount_of_def (copies n v); if n = 0Z then () else copied (n - 1Z) v
[@@decreases n]
let[@def] some_four (v : t option) : four = { lower_left = v; lower_right = v; upper_left = v; upper_right = v }
let[@def] some_pixel (v : t option) : pixel = { x = 2Z; y = 2Z; b1 = v; b2 = v; b3 = v; b4 = v; b5 = v; b6 = v; b7 = v; heat = v }
let[@def] some_place (u : unit) : place = { left = 0Z; right = 4Z; below = 0Z; above = 4Z }
let[@def] some_image (taken : t) (v : t option) : image = { taken; quantities = copies 17Z (some_four v) }
let[@def] some_nodes (feature : t) (limit : t) (m : t) (n : t) : node list = [ Split { feature; limit; at_most = 1Z; beyond = 2Z }; Leaf m; Leaf n ]
let[@def] some_tree (feature : t) (limit : t) (m : t) (n : t) : tree = { nodes = some_nodes feature limit m n }
let[@def] some_forest (zone : t) (v : tree) : forest = { zone; trees = [ v ] }
let[@def] sample (leave : bool) (scale : scale) (v : tree) (n : t) (p : pixel) : question =
  { leave; scale; time = 0Z; place = some_place (); zones = [ 7Z ]; images = [ some_image 0Z (Some 0Z) ]; forests = [ some_forest 7Z v ]; pixels = copies n p }

let[@def] fits (v : t option) (low : t) (high : t) : bool = match v with None -> true | Some v -> low <= v && v <= high
let (stored @ total) (v : {v : t option | fits v 0Z 65_535Z}) : {u : unit | not (bad_stored v)} = fits_def v 0Z 65_535Z; bad_stored_def v; off_known_def 0Z v 65_535Z; match v with Some v -> off_def 0Z v 65_535Z | None -> ()
let rec (scene @ total) (n : t) (v : {v : t option | fits v 0Z 65_535Z}) : {u : unit | let l = copies n (some_pixel v) in not (bad_scene l) && not (some_outside (some_place ()) l)} =
  let p = some_pixel v in let l = copies n p in copies_def n p; some_pixel_def v; some_place_def (); bad_scene_def l; some_outside_def (some_place ()) l; stored v; if n <= 0Z then () else scene (n - 1Z) v
[@@decreases if n <= 0Z then 0Z else n]
let rec (weather @ total) (n : t) (v : {v : t option | fits v (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z}) : {u : unit | not (bad_fours (copies n (some_four v)))} =
  let f = some_four v in let l = copies n f in copies_def n f; some_four_def v; bad_fours_def l; fits_def v (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z; bad_measure_def v; off_known_def (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z;
  (match v with Some v -> off_def (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z | None -> ()); if n <= 0Z then () else weather (n - 1Z) v
[@@decreases if n <= 0Z then 0Z else n]
let (many_copies @ total) (n : {n : t | 0Z <= n}) (v : ('a : immutable_data)) : {u : unit | many (copies n v) = n} = copied n v; Range_laws.amount_is (copies n v)
let (image_fits @ total) (taken : {k : t | -100_000_000_000_000Z <= k && k <= 100_000_000_000_000Z}) (v : {v : t option | fits v (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z}) :
    {u : unit | let i = some_image taken v in many i.quantities = 17Z && not (bad_fours i.quantities) && not (bad_moment taken)} = some_image_def taken v; many_copies 17Z (some_four v); weather 17Z v; bad_moment_def taken; off_def (-100_000_000_000_000Z) taken 100_000_000_000_000Z
(* A tree with one question of any feature and limit, and any two leaves. *)
let[@def] is_node (feature : t) (limit : t) (m : t) (n : t) : bool = 0Z <= feature && feature <= 25Z && fits (Some limit) (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z && fits (Some m) (-1_000_000_000Z) 1_000_000_000Z && fits (Some n) (-1_000_000_000Z) 1_000_000_000Z
let (tree_fits @ total) (feature : t) (limit : t) (m : t) (n : {n : t | is_node feature limit m n}) : {u : unit | not (bad_tree (some_tree feature limit m n))} =
  is_node_def feature limit m n; fits_def (Some limit) (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z; fits_def (Some m) (-1_000_000_000Z) 1_000_000_000Z; fits_def (Some n) (-1_000_000_000Z) 1_000_000_000Z;
  let v = some_tree feature limit m n in let l = some_nodes feature limit m n in some_tree_def feature limit m n; some_nodes_def feature limit m n; bad_tree_def v; amount_of_def l; let s = Split { feature; limit; at_most = 1Z; beyond = 2Z } in
  amount_of_def [ Leaf m; Leaf n ]; amount_of_def [ Leaf n ]; amount_of_def ([] : node list); off_def 1Z 3Z 100_000Z; bad_nodes_def 3Z 0Z l; bad_nodes_def 3Z 1Z [ Leaf m; Leaf n ]; bad_nodes_def 3Z 2Z [ Leaf n ]; bad_nodes_def 3Z 3Z [];
  bad_node_def 3Z 0Z s; bad_node_def 3Z 1Z (Leaf m); bad_node_def 3Z 2Z (Leaf n); off_def 0Z feature 25Z; off_def (-1_000_000_000_000_000_000Z) limit 1_000_000_000_000_000_000Z; bad_way_def 3Z 0Z 1Z; bad_way_def 3Z 0Z 2Z;
  off_def (-1_000_000_000Z) m 1_000_000_000Z; off_def (-1_000_000_000Z) n 1_000_000_000Z;
  some_misnamed_def 2Z l; some_misnamed_def 1Z l; some_misnamed_def 0Z l; times_named_def 2Z l; times_named_def 1Z l; times_named_def 2Z [ Leaf m; Leaf n ]; times_named_def 1Z [ Leaf m; Leaf n ]; times_named_def 2Z [ Leaf n ]; times_named_def 1Z [ Leaf n ];
  times_named_def 2Z []; times_named_def 1Z []

(* The parts of a question that are the same in all that follow. *)
let (one_forest @ total) (zone : t) (v : {v : tree | not (bad_tree v)}) (rest : forest list) : {u : unit | bad_forests (some_forest zone v :: rest) === bad_forests rest && zones_with (some_forest zone v :: rest) === zone :: zones_with rest} =
  let f = some_forest zone v in some_forest_def zone v; bad_forests_def (f :: rest); zones_with_def (f :: rest); amount_of_def [ v ]; amount_of_def ([] : tree list); off_def 1Z 1Z 1_000Z; bad_trees_def [ v ]; bad_trees_def []
let (zones_fit @ total) (z : {z : t | 1Z <= z && z <= 100Z}) (y : {y : t | 1Z <= y && y <= 100Z && y <> z}) : {u : unit | not (bad_zones [ z ]) && not (bad_zones [ z; y ])} =
  bad_zones_def [ z; y ]; bad_zones_def [ z ]; bad_zones_def [ y ]; bad_zones_def []; off_def 1Z z 100Z; off_def 1Z y 100Z; times_there_def z [ y ]; times_there_def z []; times_there_def y []
let (place_fits @ total) (u : unit) : {u : unit | not (bad_place (some_place ()))} =
  let p = some_place () in some_place_def (); bad_place_def p; bad_far_def 0Z; bad_far_def 4Z; off_def (-1_000_000_000_000Z) 0Z 1_000_000_000_000Z; off_def (-1_000_000_000_000Z) 4Z 1_000_000_000_000Z
let (one_amount @ total) (v : ('a : immutable_data)) (w : ('a : immutable_data)) : {u : unit | amount_of [ v ] = 1Z && amount_of [ v; w ] = 2Z} = amount_of_def [ v; w ]; amount_of_def [ v ]; amount_of_def [ w ]; amount_of_def ([] : 'a list)

(* Any number of pixels, each with any number for its bands or none. *)
let (met_asked @ total) (leave : bool) (scale : {s : scale | not (bad_scale s)}) (v : {v : tree | not (bad_tree v)}) (n : t) (b : {v : t option | fits v 0Z 65_535Z}) : {u : unit | Heart_laws.is_asked (sample leave scale v n (some_pixel b))} =
  let p = some_pixel b in let q = sample leave scale v n p in sample_def leave scale v n p; Heart_laws.is_asked_def q; Heart_laws.fine_is q; Heart_laws.is_fine_def q; is_even_def q; let i = some_image 0Z (Some 0Z) in some_image_def 0Z (Some 0Z); images_even_def [ i ]; images_even_def [];
  fits_def (Some 0Z) (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z; image_fits 0Z (Some 0Z); scene n b; bad_times_def [ i ]; bad_times_def []; bad_weather_def [ i ]; bad_weather_def []; place_fits (); zones_fit 7Z 8Z; one_forest 7Z v []; bad_forests_def []; zones_with_def [];
  one_amount i i; one_amount 7Z 7Z; let f = some_forest 7Z v in one_amount f f

(* One pixel with all its bands has a number. *)
let rec (four_there @ total) (k : {k : t | 0Z <= k}) (n : {n : t | k < n}) (f : four) : {u : unit | quantity k (copies n f) === f} = copies_def n f; quantity_def k (copies n f); if k = 0Z then () else four_there (k - 1Z) (n - 1Z) f
[@@decreases k]
let (one_known @ total) (q : {q : question | q.time = 0Z && q.images === [ some_image 0Z (Some 0Z) ]}) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) : {u : unit | known_in q.time k is_right is_upper q.images = 1Z} =
  let i = some_image 0Z (Some 0Z) in some_image_def 0Z (Some 0Z); let f = some_four (Some 0Z) in some_four_def (Some 0Z); four_there k 17Z f; known_in_def 0Z k is_right is_upper [ i ]; known_in_def 0Z k is_right is_upper []; in_day_def 0Z 0Z; off_def (-43_200_000Z) 0Z 43_199_999Z;
  cell_of_four_def is_right is_upper f
let rec (none_missing @ total) (q : question) (p : pixel) (v : {v : tree | q === sample q.leave q.scale v 1Z p}) (b : {b : t option | p === some_pixel b}) (n : {n : t | n <= 17Z}) : {u : unit | not (one_missing q p n)} =
  one_missing_def q p n;
  if n <= 0Z then () else begin
    let k = n - 1Z in sample_def q.leave q.scale v 1Z p; some_pixel_def b; some_place_def (); some_image_def 0Z (Some 0Z); let f = some_four (Some 0Z) in some_four_def (Some 0Z); four_there k 17Z f; let l = parts_of q p k in parts_of_def q p k; is_missing_def q.leave l;
    in_day_def 0Z 0Z; off_def (-43_200_000Z) 0Z 43_199_999Z;
    one_known q k false false; one_known q k true false; one_known q k false true; one_known q k true true;
    part_in_def q p k false false; part_in_def q p k true false; part_in_def q p k false true; part_in_def q p k true true; weight_in_def q.place p false false; weight_in_def q.place p true false; weight_in_def q.place p false true; weight_in_def q.place p true true;
    (match l with [ a; b; c; d ] -> all_empty_def [ a; b; c; d ]; all_empty_def [ b; c; d ]; all_empty_def [ c; d ]; all_empty_def [ d ]; some_empty_def [ a; b; c; d ]; some_empty_def [ b; c; d ]; some_empty_def [ c; d ]; some_empty_def [ d ]; some_empty_def [] | _ -> ());
    none_missing q p v b k end
[@@decreases if n <= 0Z then 0Z else n]
let (met_number @ total) (leave : bool) (scale : {s : scale | not (bad_scale s)}) (v : {v : tree | not (bad_tree v)}) (b : {b : t | 0Z <= b && b <= 65_535Z}) :
    {u : unit | let q = sample leave scale v 1Z (some_pixel (Some b)) in Heart_laws.is_asked q && not (Heart_laws.number_in (Heart_laws.reply_to q) === None) && q.pixels === [ some_pixel (Some b) ] && first_zone q === Some 7Z} =
  let p = some_pixel (Some b) in let q = sample leave scale v 1Z p in sample_def leave scale v 1Z p; fits_def (Some b) 0Z 65_535Z; met_asked leave scale v 1Z (Some b); Heart_laws.asked_is q; copies_def 1Z p; copies_def 0Z p; none_missing q p v (Some b) 17Z;
  first_zone_def q; reason_def q p; some_forest_def 7Z v; zones_with_def q.forests; zones_with_def []; times_there_def 7Z [ 7Z ]; times_there_def 7Z []; some_unknown_def p; some_pixel_def (Some b); is_unknown_def (Some b); some_image_def 0Z (Some 0Z);
  images_in_day_def 0Z q.images; images_in_day_def 0Z []; in_day_def 0Z 0Z; off_def (-43_200_000Z) 0Z 43_199_999Z; Forest_laws.all_ready_def q [ p ]; Forest_laws.told_right q p; let t = Forest_laws.told_for q p in says_pixel_def q p t.Forest_spec.number (Some t.Forest_spec.why) (first_zone q);
  Forest_laws.values_for_def q [ p ]; let a = Heart_laws.reply_to q in Heart_laws.number_in_def a; Plain.out_def a 1Z; (match a with _ :: r -> Plain.out_def r 0Z | [] -> ())
(* The same question with an image half a day later, with a forest of another zone, and with a zone behind the first. *)
let (met_others @ total) (leave : bool) (scale : {s : scale | not (bad_scale s)}) (v : {v : tree | not (bad_tree v)}) (w : {w : tree | not (bad_tree w)}) (n : t) (b : {v : t option | fits v 0Z 65_535Z}) (c : {v : t option | fits v (-1_000_000_000_000_000_000Z) 1_000_000_000_000_000_000Z})
    (taken : {k : t | 43_200_000Z <= k && k <= 100_000_000_000_000Z}) (zone : {z : t | 1Z <= z && z <= 100Z && z <> 7Z}) :
    {u : unit | let q = sample leave scale v n (some_pixel b) in Heart_laws.is_asked q && not (in_day q.time (some_image taken c).taken) && Heart_laws.is_asked (Heart_laws.with_images q (Heart_laws.put_at 1Z (some_image taken c) q.images))
      && Heart_laws.is_asked (Heart_laws.with_forests q (Heart_laws.put_at 1Z (some_forest zone w) q.forests)) && Heart_laws.is_asked (Heart_laws.with_zones q (7Z :: [ zone ])) && Heart_laws.is_asked (Heart_laws.with_zones q (7Z :: []))} =
  let p = some_pixel b in let q = sample leave scale v n p in met_asked leave scale v n b; Heart_laws.asked_is q; Heart_laws.is_fine_def q; sample_def leave scale v n p;
  let i = some_image 0Z (Some 0Z) in let j = some_image taken c in some_image_def 0Z (Some 0Z); some_image_def taken c; image_fits taken c; in_day_def 0Z taken; off_def (-43_200_000Z) taken 43_199_999Z; one_amount i j;
  Heart_laws.put_at_def 1Z j [ i ]; Heart_laws.put_at_def 0Z j []; let r = Heart_laws.with_images q [ i; j ] in Heart_laws.with_images_def q [ i; j ]; Heart_laws.is_asked_def r; Heart_laws.fine_is r; Heart_laws.is_fine_def r; is_even_def r; is_even_def q;
  images_even_def [ i; j ]; images_even_def [ i ]; images_even_def [ j ]; images_even_def []; bad_times_def [ i; j ]; bad_times_def [ i ]; bad_times_def [ j ]; bad_times_def []; bad_weather_def [ i; j ]; bad_weather_def [ i ]; bad_weather_def [ j ]; bad_weather_def [];
  let f = some_forest 7Z v in let g = some_forest zone w in one_amount f g; Heart_laws.put_at_def 1Z g [ f ]; Heart_laws.put_at_def 0Z g []; let r = Heart_laws.with_forests q [ f; g ] in Heart_laws.with_forests_def q [ f; g ]; Heart_laws.is_asked_def r; Heart_laws.fine_is r;
  Heart_laws.is_fine_def r; is_even_def r; one_forest 7Z v [ g ]; one_forest zone w []; zones_with_def []; bad_forests_def []; zones_fit 7Z zone;
  let r = Heart_laws.with_zones q [ 7Z; zone ] in Heart_laws.with_zones_def q [ 7Z; zone ]; Heart_laws.is_asked_def r; Heart_laws.fine_is r; Heart_laws.is_fine_def r; is_even_def r; one_amount 7Z zone;
  let r = Heart_laws.with_zones q [ 7Z ] in Heart_laws.with_zones_def q [ 7Z ]; Heart_laws.is_asked_def r; Heart_laws.fine_is r; Heart_laws.is_fine_def r; is_even_def r
(* The leaves of this tree lie between the lower and the higher of them. *)
let (met_within @ total) (feature : t) (limit : t) (m : t) (n : {n : t | m <= n}) : {u : unit | Heart_laws.zone_within m n 7Z [ some_forest 7Z (some_tree feature limit m n) ]} =
  let v = some_tree feature limit m n in let l = [ some_forest 7Z v ] in some_forest_def 7Z v; some_tree_def feature limit m n; some_nodes_def feature limit m n; Heart_laws.zone_within_def m n 7Z l; Heart_laws.zone_within_def m n 7Z []; Heart_laws.trees_within_def m n [ v ];
  Heart_laws.trees_within_def m n []; Heart_laws.leaves_within_def m n v.nodes; Heart_laws.leaves_within_def m n [ Leaf m; Leaf n ]; Heart_laws.leaves_within_def m n [ Leaf n ]; Heart_laws.leaves_within_def m n []
(* For each number there is one that is nearest. *)
let (met_nearest @ total) (p : t) (n : {n : t | 0Z < n}) : {f : t | Plain.is_nearest p n f} = Place_laws.nearest_is p n; Cell_spec.nearest p n
(* Some cell of this question counts, and its mean, 0, is what each quantity is between. *)
let (met_parts @ total) (v : tree) (scale : scale) (leave : bool) (b : t option) (k : {k : t | 0Z <= k && k < 17Z}) : {u : unit | let p = some_pixel b in let q = sample leave scale v 1Z p in not (all_empty (parts_of q p k)) && not (some_outside q.place [ p ]) && not (bad_place q.place)} =
  let p = some_pixel b in let q = sample leave scale v 1Z p in sample_def leave scale v 1Z p; some_pixel_def b; some_place_def (); place_fits (); some_outside_def q.place [ p ]; some_outside_def q.place []; one_known q k true true; parts_of_def q p k; part_in_def q p k true true; weight_in_def q.place p true true;
  match parts_of q p k with [ a; b; c; d ] -> all_empty_def [ a; b; c; d ]; all_empty_def [ b; c; d ]; all_empty_def [ c; d ]; all_empty_def [ d ] | _ -> ()
(* Fractions on both sides of each root, for each limit: u / 1 above it, and 0 / 1 when the number below the root is not below 0. *)
let (met_root @ total) (red : {r : t | 0Z <= r}) (near : t) : {u : t | 0Z <= u && Way_laws.below_root red near * (1Z * 1Z) < u * u && 0Z * 0Z <= Way_laws.below_root red near * (1Z * 1Z)} =
  Way_laws.never_below_0 red near; let d = Way_laws.below_root red near in let _ : {u : unit | (d + 1Z) * (d + 1Z) = d * d + 2Z * d + 1Z && 0Z <= d * d} = () in d + 1Z
let (met_limits @ total) (red : {r : t | 0Z <= r}) (near : {n : t | 0Z <= n}) : {u : unit | not (root_above red near ((near + 1Z) * 1_000_000_000Z)) && root_above red near ((2Z * red + 1Z) * (0Z - 1_000_000_000Z))} =
  let k = 2Z * red + 1Z in root_above_def red near ((near + 1Z) * 1_000_000_000Z); root_above_def red near (k * (0Z - 1_000_000_000Z)); Heart_laws.product_up near k; Heart_laws.product_up k k;
  let _ : {u : unit | (k * (0Z - 1_000_000_000Z)) * (k * (0Z - 1_000_000_000Z)) - 1_000_000_000Z * (2Z * near + 1Z) * (k * (0Z - 1_000_000_000Z)) + 2_000_000_000_000_000_000Z * (near - red)
    = 1_000_000_000_000_000_000Z * (k * k + 2Z * (near * k) + 2Z * near + 1Z)} = () in ()
(* A tree of one leaf, a tree with any two trees below it, and a text that says no tree. *)
let (met_one @ total) (u : unit) : {w : Stored_spec.signs | w === [ 49 ] && Stored_spec.is_loose w && Stored_spec.is_loose_signed w && Stored_spec.decimal 6Z w === Some 1_000_000Z && Stored_spec.decimal 9Z w === Some 1_000_000_000Z} =
  let w : Stored_spec.signs = [ 49 ] in let open Stored_spec in is_loose_def w; loose_from_def false false w; loose_from_def true false []; is_numeral_def 49; numeral_def 49; is_def 49 45; is_loose_signed_def w; decimal_def 6Z w; decimal_def 9Z w; unsigned_def 6Z w; unsigned_def 9Z w; starts_with_digit_def w;
  before_point_def 6Z 0Z w; before_point_def 9Z 0Z w; before_point_def 6Z 1Z []; before_point_def 9Z 1Z []; tens_def 0Z; tens_def 1Z; tens_def 2Z; tens_def 3Z; tens_def 4Z; tens_def 5Z; tens_def 6Z; tens_def 7Z; tens_def 8Z; tens_def 9Z; w
let (met_picture @ total) (u : unit) : {p : Plain_stored.picture | Plain_stored.is_picture p && p.Plain_stored.tree === Plain_stored.End { Plain_stored.end_unused = { Plain_stored.size = [ 49 ]; error = [ 49 ] }; leaf = [ 49 ] }} =
  let w = met_one () in let i : Stored_spec.signs = [ 40; 49; 41 ] in let open Stored_spec in let n = { Plain_stored.size = w; error = w } in let d = Plain_stored.End { Plain_stored.end_unused = n; leaf = w } in
  is_bracketed_def i; is_def 40 40; is_def 41 41; onto_def [ 49; 41 ] ([] : signs); onto_def [ 41 ] [ 49 ]; onto_def [] [ 41; 49 ]; let p = { Plain_stored.image = i; tree = d } in Plain_stored.is_unused_def n; Plain_stored.is_drawn_def d; Plain_stored.is_picture_def p; p
let (met_fork @ total) (low : {d : Plain_stored.drawn | Plain_stored.is_drawn d}) (high : {d : Plain_stored.drawn | Plain_stored.is_drawn d}) :
    {d : Plain_stored.drawn | Plain_stored.is_drawn d && (match d with Plain_stored.Fork (_, x, y) -> x === low && y === high | Plain_stored.End _ -> false)} =
  let w = met_one () in let asks : Stored_spec.signs = [ 77; 83; 65; 86; 73 ] in let n = { Plain_stored.size = w; error = w } in let f = { Plain_stored.unused = n; mean = w; asks; at_limit = w } in let d = Plain_stored.Fork (f, low, high) in let open Stored_spec in
  feature_of_def asks; names_def (); (match names () with [] -> () | _ :: _ -> place_among_def 0Z (names ()) asks); Word_laws.same_is asks asks; let free (c : int) (r : {r : signs | is_word r}) : {u : unit | c === 32 || c === 10 || is_word (c :: r)} = is_word_def (c :: r); is_def c 32; is_def c 10 in
  is_word_def []; free 73 []; free 86 [ 73 ]; free 65 [ 86; 73 ]; free 83 [ 65; 86; 73 ]; free 77 [ 83; 65; 86; 73 ]; Plain_stored.is_unused_def n; Plain_stored.is_drawn_def d; d
let (met_unread @ total) (zone : t) : {u : unit | Heart_laws.stock_unread [ { Sheet_spec.of_zone = zone; given = [ Sheet_spec.Stored [] ] } ]} =
  let g = Sheet_spec.Stored [] in Heart_laws.stock_unread_def [ { Sheet_spec.of_zone = zone; given = [ g ] } ]; Heart_laws.some_unread_def [ g ]; Heart_laws.is_unread_def g; let open Stored_spec in nodes_said_def []; cut_on_def 10 [] [] []; onto_def [] ([] : signs);
  many_def ([] : signs list); many_from_def 0Z ([] : signs list); nodes_from_def (-1Z) [] [] []
(* A line without a word is no question, and what the laws above call asked is not refused, so one pixel has a reply as [pixel_reply] says. *)
let (met_no_question @ total) (u : unit) : {l : Word_spec.word list | Sheet_spec.reading l === None} = Sheet_spec.reading_def []; []
let (met_taken @ total) (q : {q : question | Heart_laws.is_asked q}) : {u : unit | Range_spec.refusal_of q = 0Z} = Heart_laws.is_asked_def q; Range_laws.refused_is q
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat stored_forest/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/*|images/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp stored_forest/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp stored_forest/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Two names of the definition are used without one: [right_values] and [no_other_values] hold Question_spec.reply, and [mean_told] holds Cell_spec.nearest.
"$python" -I -B $native/stored_forest/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml common_plain.ml plain_range.ml plain_forest.ml rule_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml asked_spec.ml stored_spec.ml sheet_spec.ml plain_stored.ml lead_laws.ml way_laws.ml heart_laws.ml range_spec.ml root_spec.ml forest_spec.ml node_laws.ml -- Question_spec.reply Cell_spec.nearest
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only what stands in front of text_laws in order.txt is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o stored_forest
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/stored_forest/$t.py $out/stored_forest; done
finish
