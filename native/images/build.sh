#!/bin/bash -p
# Checks everything, links the runner to native/build/images/images, and tests it. order.txt has the files in their order: vox/ is the array library of
# Vox, zones/ is native/zones, watershed_texts/ is native/watershed_texts, and the others are in this folder.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/images; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec window_spec figure_spec class_spec month_spec value_spec gap_spec figures_spec months_spec question_spec watershed_texts/text_spec watershed_texts/plain watershed_texts/place_laws common_plain window_plain figure_plain common_laws rank_laws sorting index watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/text_laws window_laws figure_laws class_plain class_laws quotient_laws month_plain month_laws value_plain value_laws gap_plain gap_laws figures_plain months_plain rule_plain heart_laws figures_laws months_laws together_laws meaning_laws rule_laws watershed_texts/whole_laws watershed_texts/same_laws"
[ "$(tr '\n' ' ' < images/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/images/'; grep -E '^(zones|watershed_texts)/' images/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / images/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo __pycache__)
strange=$(ls -A images | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in images watershed_texts zones areas trusted.py $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#images/#' images/order.txt) images/run.ml images/{marks,model,examples,effects,runner_test,breaks,against_reference}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden, and for
# classes of OCaml, whose word stands in many comments here.
twice=$(sed 's#.*/##' images/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat images/order.txt) run contract meaning words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / images/order.txt) run; do f=images/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' images/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 images/run.ml)
[ "${run_sum%% *}" = 1d8c575c7cb63c3d6ae2cd04e26e02bc5f6442eb0331efd2bfa0c4e844423d0b ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# The files that come from native/watershed_texts are used as they are there: these are the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of native/watershed_texts has changed: $file $sum"; exit 1; }; done <<END
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
END
# The tests, marks.py and breaks.py end without an error when they are empty, so each has the checksum of the text that was read.
while read -r known file; do sum=$(shasum -a 256 "images/$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
d9551191504fc9fd430ed0aed95a37497fa184c9f753426d6194124341ee3749 examples.py
ebb0ba240cc87b4a6f1182fa0d3dd934e949ea227fbe02ed5c669afdd703cc0a effects.py
9b28cb1999252405de243682f6f75f8cf0fb18930a3a10ffd562ee4ab4b1c112 runner_test.py
bf82a8e48fb8063fd9b4280f7bdabaa0eaa0638f2326101b28b6182c508e6ca3 model.py
6cb59a7f8a3cb31a641a494e6ec311a5d8080994f287e5077d71cc29bbf7c641 marks.py
082d1a8de0c6dbcb80e717e7aef9e5e23542d12a68c4d147f5db5a376d35f66f breaks.py
00659dcc2a2563915845187f90da2165382a49ee573306f36b86dc203a9cacbf against_reference.py
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' images/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws that a reader of the
# figures expects. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/images/contract.ml <<'END'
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
let (window_of @ total) (from : Bigint.t) (behind : Bigint.t) : Window_spec.window = { Window_spec.from; behind }
let (image_of @ total) (time : Bigint.t) (value : Bigint.t option) : Window_spec.image = { Window_spec.time; value }
let (sum_of @ total) (first_ : Bigint.t) (value_ : Bigint.t option) (span : Bigint.t) : Month_spec.sum = { Month_spec.first_; value_; span }
let (point_of @ total) (on : Bigint.t) (v_ : Bigint.t) : Gap_spec.point = { Gap_spec.on; v_ }
let (dated_of @ total) (day : Bigint.t) (worth : Bigint.t option) (mark : Bigint.t) : Gap_spec.dated = { Gap_spec.day; worth; mark }
let (series_of @ total) (method_ : Bigint.t) (x : Bigint.t) (y : Bigint.t) (marked : Bigint.t) (least_ : Bigint.t) (by_ : Bigint.t) (over_by : Bigint.t) : Gap_spec.series = { Gap_spec.method_; x; y; marked; least_; by_; over_by }
let (front_of @ total) (what_is : Bigint.t) (p_is : Bigint.t) (how_is : Bigint.t) (limit_is : Bigint.t option) (why_is : Bigint.t) (image_is : Bigint.t) (value_is : Bigint.t) (kept_is : Bigint.t) (a_is : Bigint.t) (b_is : Bigint.t) : Heart_laws.front =
  { Heart_laws.what_is; p_is; how_is; limit_is; why_is; image_is; value_is; kept_is; a_is; b_is }
(* The lines that the laws speak of: the words of a question about a figure, a class or the images of a window, for any images. *)
let (figure_line_is @ total) (f : Heart_laws.front) (l : Bigint.t option list) : {u : unit | Heart_laws.figure_line f l ===
      Word_spec.Word (Some 3Z) :: Word_spec.Word (Some f.Heart_laws.what_is) :: Word_spec.Word (Some f.Heart_laws.p_is) :: Word_spec.Word (Some f.Heart_laws.how_is) :: Word_spec.Word f.Heart_laws.limit_is :: Word_spec.Word (Some f.Heart_laws.why_is) :: Word_spec.Word (Some f.Heart_laws.image_is)
      :: Word_spec.Word (Some f.Heart_laws.value_is) :: Word_spec.Word (Some f.Heart_laws.kept_is) :: Word_spec.Word (Some f.Heart_laws.a_is) :: Word_spec.Word (Some f.Heart_laws.b_is) :: Word_spec.Word (Some (Figure_spec.all_of l)) :: Heart_laws.value_words l} = Heart_laws.figure_line_def f l
let (value_words_is @ total) (l : Bigint.t option list) : {u : unit | Heart_laws.value_words l === (match l with [] -> [] | v :: rest -> Word_spec.Word v :: Heart_laws.value_words rest)} = Heart_laws.value_words_def l
let (class_line_is @ total) (from : Bigint.t) (behind : Bigint.t) (zone : Bigint.t) (tie : Bigint.t) (l : Window_spec.image list) : {u : unit | Heart_laws.class_line from behind zone tie l ===
      Word_spec.Word (Some 4Z) :: Word_spec.Word (Some from) :: Word_spec.Word (Some behind) :: Word_spec.Word (Some zone) :: Word_spec.Word (Some tie) :: Word_spec.Word (Some (Window_spec.many l)) :: Heart_laws.image_words l} = Heart_laws.class_line_def from behind zone tie l
let (images_line_is @ total) (from : Bigint.t) (behind : Bigint.t) (zone : Bigint.t) (l : Window_spec.image list) : {u : unit | Heart_laws.images_line from behind zone l ===
      Word_spec.Word (Some 2Z) :: Word_spec.Word (Some from) :: Word_spec.Word (Some behind) :: Word_spec.Word (Some zone) :: Word_spec.Word (Some (Window_spec.many l)) :: Heart_laws.image_words l} = Heart_laws.images_line_def from behind zone l
let (image_words_is @ total) (l : Window_spec.image list) : {u : unit | Heart_laws.image_words l === (match l with [] -> [] | x :: rest -> Word_spec.Word (Some x.Window_spec.time) :: Word_spec.Word x.Window_spec.value :: Heart_laws.image_words rest)} = Heart_laws.image_words_def l
(* Two neighbours change places, once for each place of a list; and one image is put in at a place. *)
let (swap_values_is @ total) (l : Bigint.t option list) (i : Bigint.t) : {u : unit | Heart_laws.swap_values l i === (match l with x :: y :: rest -> if Bigint.( <= ) i 0Z then y :: x :: rest else x :: Heart_laws.swap_values (y :: rest) (Bigint.( - ) i 1Z) | _ -> l)} = Heart_laws.swap_values_def l i
let (swap_images_is @ total) (l : Window_spec.image list) (i : Bigint.t) : {u : unit | Heart_laws.swap_images l i === (match l with x :: y :: rest -> if Bigint.( <= ) i 0Z then y :: x :: rest else x :: Heart_laws.swap_images (y :: rest) (Bigint.( - ) i 1Z) | _ -> l)} = Heart_laws.swap_images_def l i
let (swaps_values_is @ total) (l : Bigint.t option list) (places : Bigint.t list) : {u : unit | Heart_laws.swaps_values l places === (match places with [] -> l | i :: more -> Heart_laws.swaps_values (Heart_laws.swap_values l i) more)} = Heart_laws.swaps_values_def l places
let (swaps_images_is @ total) (l : Window_spec.image list) (places : Bigint.t list) : {u : unit | Heart_laws.swaps_images l places === (match places with [] -> l | i :: more -> Heart_laws.swaps_images (Heart_laws.swap_images l i) more)} = Heart_laws.swaps_images_def l places
let (put_image_is @ total) (x : Window_spec.image) (i : Bigint.t) (l : Window_spec.image list) : {u : unit | Heart_laws.put_image x i l === (match l with [] -> [ x ] | y :: rest -> if Bigint.( <= ) i 0Z then x :: l else y :: Heart_laws.put_image x (Bigint.( - ) i 1Z) rest)} = Heart_laws.put_image_def x i l
let (put_sum_is @ total) (x : Month_spec.sum) (i : Bigint.t) (l : Month_spec.sum list) : {u : unit | Heart_laws.put_sum x i l === (match l with [] -> [ x ] | y :: rest -> if Bigint.( <= ) i 0Z then x :: l else y :: Heart_laws.put_sum x (Bigint.( - ) i 1Z) rest)} = Heart_laws.put_sum_def x i l
let (points_within_is @ total) (low : Bigint.t) (high : Bigint.t) (l : Gap_spec.point list) : {u : unit | Heart_laws.points_within low high l === (match l with [] -> true | p :: rest -> Bigint.( <= ) low p.Gap_spec.v_ && Bigint.( <= ) p.Gap_spec.v_ high && Heart_laws.points_within low high rest)} = Heart_laws.points_within_def low high l

(* The laws. The order of the images changes no figure and no class, refusals among them. *)
let (order_of_values @ total) (f : Heart_laws.front) (l : Bigint.t option list) (places : Bigint.t list) : {u : unit | Question_spec.reply (Heart_laws.figure_line f (Heart_laws.swaps_values l places)) === Question_spec.reply (Heart_laws.figure_line f l)} = Heart_laws.order_figure_line f l places
let (order_of_images @ total) (from : Bigint.t) (behind : Bigint.t) (zone : Bigint.t) (tie : Bigint.t) (l : Window_spec.image list) (places : Bigint.t list) :
    {u : unit | Question_spec.reply (Heart_laws.class_line from behind zone tie (Heart_laws.swaps_images l places)) === Question_spec.reply (Heart_laws.class_line from behind zone tie l)} = Heart_laws.order_class_line from behind zone tie l places
(* An image outside the window changes nothing. The list has room for it, and its time and class are in their ranges, or the line would be refused. *)
let (outside_for_class @ total) (from : Bigint.t) (behind : Bigint.t) (zone : Bigint.t) (tie : Bigint.t) (l : {l : Window_spec.image list | Bigint.( < ) (Window_spec.many l) 100_000Z})
    (x : {x : Window_spec.image | not (Window_spec.is_in zone { Window_spec.from; behind } x.Window_spec.time) && Bigint.( <= ) 0Z x.Window_spec.time && Bigint.( <= ) x.Window_spec.time 10_000_000_000_000Z && (match x.Window_spec.value with Some c -> Bigint.( <= ) 0Z c && Bigint.( <= ) c 255Z | None -> true)}) (i : Bigint.t) :
    {u : unit | Question_spec.reply (Heart_laws.class_line from behind zone tie (Heart_laws.put_image x i l)) === Question_spec.reply (Heart_laws.class_line from behind zone tie l)} =
  Window_spec.is_time_def x.Window_spec.time; Window_spec.from_to_def 0Z x.Window_spec.time 10_000_000_000_000Z; (match x.Window_spec.value with Some c -> Window_spec.from_to_def 0Z c 255Z | None -> ()); Heart_laws.outside_class_line from behind zone tie l x i
let (outside_for_images @ total) (from : Bigint.t) (behind : Bigint.t) (zone : Bigint.t) (l : {l : Window_spec.image list | Bigint.( < ) (Window_spec.many l) 100_000Z})
    (x : {x : Window_spec.image | not (Window_spec.is_in zone { Window_spec.from; behind } x.Window_spec.time) && Bigint.( <= ) 0Z x.Window_spec.time && Bigint.( <= ) x.Window_spec.time 10_000_000_000_000Z}) (i : Bigint.t) :
    {u : unit | Question_spec.reply (Heart_laws.images_line from behind zone (Heart_laws.put_image x i l)) === Question_spec.reply (Heart_laws.images_line from behind zone l)} =
  Window_spec.is_time_def x.Window_spec.time; Window_spec.from_to_def 0Z x.Window_spec.time 10_000_000_000_000Z; Heart_laws.outside_images_line from behind zone l x i
let (outside_for_month @ total) (by : Bigint.t) (w : Window_spec.window) (x : {x : Month_spec.sum | Month_spec.days_counted by w x === 0Z}) (i : Bigint.t) (l : Month_spec.sum list) : {u : unit | Month_spec.found_in by w (Heart_laws.put_sum x i l) === Month_spec.found_in by w l} = Heart_laws.outside_month by w x i l
(* What two windows side by side hold is what one over both holds. *)
let (windows_add @ total) (zone : Bigint.t) (p : Bigint.t) (q : {q : Bigint.t | Bigint.( <= ) p q}) (r : {r : Bigint.t | Bigint.( <= ) q r}) (l : Window_spec.image list) :
    {u : unit | Bigint.( + ) (Window_spec.many (Window_spec.inside zone { Window_spec.from = p; behind = q } l)) (Window_spec.many (Window_spec.inside zone { Window_spec.from = q; behind = r } l)) === Window_spec.many (Window_spec.inside zone { Window_spec.from = p; behind = r } l)} = Heart_laws.side_by_side zone p q r l
(* 2 is the mean, 3 the largest and 4 a percentile. Each lies between the least and the largest value, as it is and with a scale. *)
let (figure_between @ total) (what : {w : Bigint.t | w === 2Z || w === 3Z || w === 4Z}) (p : {p : Bigint.t | Bigint.( <= ) 0Z p && Bigint.( <= ) p 100Z}) (low : Bigint.t) (high : Bigint.t) (v : Bigint.t) (rest : {r : Bigint.t list | Figure_spec.all_within low high (v :: r)}) (a : {a : Bigint.t | Bigint.( <= ) 1Z a}) (b : {b : Bigint.t | Bigint.( <= ) 1Z b}) :
    {u : unit | let l = v :: rest in let e = Figure_spec.figure_of what p l (Figure_spec.in_order l) in Bigint.( <= ) 1Z e.Figure_spec.under && Bigint.( <= ) (Bigint.( * ) low e.Figure_spec.under) e.Figure_spec.over_ && Bigint.( <= ) e.Figure_spec.over_ (Bigint.( * ) high e.Figure_spec.under)
      && Bigint.( <= ) (Cell_spec.nearest (Bigint.( * ) low a) b) (Figure_spec.scaled a b e) && Bigint.( <= ) (Figure_spec.scaled a b e) (Cell_spec.nearest (Bigint.( * ) high a) b)} = Heart_laws.figure_between what p low high (v :: rest) a b
let (sum_is_mean_times_count @ total) (p : Bigint.t) (l : Bigint.t list) (s : Bigint.t list) :
    {u : unit | let sum = Figure_spec.figure_of 0Z p l s in let count = Figure_spec.figure_of 1Z p l s in let mean = Figure_spec.figure_of 2Z p l s in
      Bigint.( * ) sum.Figure_spec.over_ mean.Figure_spec.under === Bigint.( * ) mean.Figure_spec.over_ count.Figure_spec.over_ && sum.Figure_spec.under === 1Z && count.Figure_spec.under === 1Z} = Heart_laws.sum_is_mean_times_count p l s
(* A higher limit keeps no more, what is kept is known, and what is known is an image. *)
let (fewer_above @ total) (low : Bigint.t) (high : {h : Bigint.t | Bigint.( <= ) low h}) (l : Bigint.t option list) :
    {u : unit | let known = Figure_spec.known_values l in Bigint.( <= ) (Figure_spec.long_ (Figure_spec.kept_values (Figure_spec.Above high) known)) (Figure_spec.long_ (Figure_spec.kept_values (Figure_spec.Above low) known))
      && Bigint.( <= ) (Figure_spec.long_ (Figure_spec.kept_values (Figure_spec.Above low) known)) (Figure_spec.long_ known) && Bigint.( <= ) (Figure_spec.long_ known) (Figure_spec.all_of l)} = Heart_laws.fewer_kept low high l
let (days_fit @ total) (w : {w : Window_spec.window | Bigint.( <= ) w.Window_spec.from w.Window_spec.behind}) (l : {l : Month_spec.sum list | Month_spec.sums_fine l}) :
    {u : unit | let c = (Month_spec.found_in 1Z w l).Month_spec.days in Bigint.( <= ) 0Z c && Bigint.( <= ) c (Bigint.( - ) w.Window_spec.behind w.Window_spec.from)} = Heart_laws.days_fit w l
(* A value that is there and not dropped stays, with way 0 and number 0; at a scale of 1 it is given out as it is. *)
let (known_stays @ total) (q : Gap_spec.series) (l : Gap_spec.point list) (day : Bigint.t) (mark : {m : Bigint.t | not (q.Gap_spec.marked === 1Z) || Bigint.( <= ) q.Gap_spec.least_ m}) (v : Bigint.t) :
    {u : unit | let f = Gap_spec.fill q l { Gap_spec.day; worth = Some v; mark } in f.Gap_spec.way === 0Z && f.Gap_spec.number_of_days === 0Z && Gap_spec.result_of q f === Some (Cell_spec.nearest (Bigint.( * ) v q.Gap_spec.by_) q.Gap_spec.over_by)
      && (not (q.Gap_spec.by_ === 1Z && q.Gap_spec.over_by === 1Z) || Gap_spec.result_of q f === Some v)} =
  let d = { Gap_spec.day; worth = Some v; mark } in Gap_spec.kept_value_def q d; Heart_laws.known_stays q l d
(* A value filled by a line from two sides lies between its two neighbours, and each filled value between the least and the largest of the known ones. *)
let (between_neighbours @ total) (q : {q : Gap_spec.series | q.Gap_spec.method_ === 1Z && Bigint.( <= ) 1Z q.Gap_spec.by_ && Bigint.( <= ) 1Z q.Gap_spec.over_by}) (l : Gap_spec.point list) (day : Bigint.t) (mark : Bigint.t) :
    {u : unit | let near = Gap_spec.latest_before (Bigint.( - ) day q.Gap_spec.x) day l in let next = Gap_spec.earliest_after day (Bigint.( + ) day q.Gap_spec.x) l in match near, next, (Gap_spec.fill q l { Gap_spec.day; worth = None; mark }).Gap_spec.result with
      | Some p, Some r, Some e -> let low = Month_spec.smaller p.Gap_spec.v_ r.Gap_spec.v_ in let high = Month_spec.larger p.Gap_spec.v_ r.Gap_spec.v_ in Bigint.( <= ) 1Z e.Figure_spec.under && Bigint.( <= ) (Bigint.( * ) low e.Figure_spec.under) e.Figure_spec.over_ && Bigint.( <= ) e.Figure_spec.over_ (Bigint.( * ) high e.Figure_spec.under)
        && Bigint.( <= ) (Cell_spec.nearest (Bigint.( * ) low q.Gap_spec.by_) q.Gap_spec.over_by) (Figure_spec.scaled q.Gap_spec.by_ q.Gap_spec.over_by e) && Bigint.( <= ) (Figure_spec.scaled q.Gap_spec.by_ q.Gap_spec.over_by e) (Cell_spec.nearest (Bigint.( * ) high q.Gap_spec.by_) q.Gap_spec.over_by)
      | Some _, Some _, None -> false
      | _ -> true} =
  let d = { Gap_spec.day; worth = None; mark } in Gap_spec.kept_value_def q d; Heart_laws.line_fill_between q l d
let (between_known @ total) (q : {q : Gap_spec.series | Bigint.( <= ) 1Z q.Gap_spec.by_ && Bigint.( <= ) 1Z q.Gap_spec.over_by}) (low : Bigint.t) (high : Bigint.t) (l : {l : Gap_spec.point list | Heart_laws.points_within low high l}) (day : Bigint.t) (mark : Bigint.t) :
    {u : unit | match (Gap_spec.fill q l { Gap_spec.day; worth = None; mark }).Gap_spec.result with None -> true
      | Some e -> Bigint.( <= ) (Bigint.( * ) low e.Figure_spec.under) e.Figure_spec.over_ && Bigint.( <= ) e.Figure_spec.over_ (Bigint.( * ) high e.Figure_spec.under)
        && Bigint.( <= ) (Cell_spec.nearest (Bigint.( * ) low q.Gap_spec.by_) q.Gap_spec.over_by) (Figure_spec.scaled q.Gap_spec.by_ q.Gap_spec.over_by e) && Bigint.( <= ) (Figure_spec.scaled q.Gap_spec.by_ q.Gap_spec.over_by e) (Cell_spec.nearest (Bigint.( * ) high q.Gap_spec.by_) q.Gap_spec.over_by)} =
  let d = { Gap_spec.day; worth = None; mark } in Gap_spec.kept_value_def q d; Heart_laws.fill_between q low high l d
(* The speed is above a whole limit exactly when the square of the true speed is above that of the limit. *)
let (speed_above @ total) (u : {u : Bigint.t | Bigint.( <= ) (-500_000_000Z) u && Bigint.( <= ) u 500_000_000Z}) (v : {v : Bigint.t | Bigint.( <= ) (-500_000_000Z) v && Bigint.( <= ) v 500_000_000Z}) (limit : {l : Bigint.t | Bigint.( <= ) 0Z l}) :
    {x : unit | match Value_spec.speed (Some u) (Some v) with Some r -> Bigint.( < ) limit r === Bigint.( < ) (Bigint.( * ) limit limit) (Bigint.( + ) (Bigint.( * ) u u) (Bigint.( * ) v v)) | None -> false} = Heart_laws.speed_above u v limit
let (difference_between @ total) (both : Bigint.t) (p : Bigint.t option) (q : Bigint.t option) : {u : unit | match Value_spec.difference both p q with Some r -> Bigint.( <= ) (-1_000_000Z) r && Bigint.( <= ) r 1_000_000Z | None -> true} = Heart_laws.difference_between both p q
END
# The laws of the two questions that begin with the images: they are the other questions put together. Every word that they use and that Meaning_laws gives a
# meaning stands here with its equation. The last two functions show that there are lines of which the laws speak, for any images and any pixels. Bigint is
# opened for the signs of arithmetic.
cat > build/images/meaning.ml <<'END'
open Bigint
(* The types that the laws below speak of. Each can be made of any parts. *)
let (shot_of @ total) (at : t) (one_ : t option) (two_ : t option) : Figures_spec.shot = { Figures_spec.at; one_; two_ }
let (making_of @ total) (step_ : t) (c_ : t) (d_ : t) : Figures_spec.making = { Figures_spec.step_; c_; d_ }
let (choice_of @ total) (what_of : t) (p_of : t) (how_of : t) (limit_is : t option) (why_is : t) (image_is : t) (value_is : t) (kept_is : t) (a_of : t) (b_of : t) : Figures_spec.choice =
  { Figures_spec.what_of; p_of; how_of; limit_is; why_is; image_is; value_is; kept_is; a_of; b_of }
let (pixel_of @ total) (weight_ : t) (sums : Month_spec.sum list) (numbers : t option list) : Months_spec.pixel = { Months_spec.weight_; sums; numbers }
(* What the questions are that are asked one after the other. *)
let (ask_is @ total) (l : Word_spec.word list) : {ok : unit | Meaning_laws.ask l === (Figures_spec.behind_first (Question_spec.reply l))} = Meaning_laws.ask_def l
let (value_line_is @ total) (m : Figures_spec.making) (x : Figures_spec.shot) : {ok : unit | Meaning_laws.value_line m x === (if m.Figures_spec.step_ = 1Z then [ Word_spec.Word (Some 6Z); Word_spec.Word (Some m.Figures_spec.c_); Word_spec.Word x.Figures_spec.one_; Word_spec.Word x.Figures_spec.two_ ] else if m.Figures_spec.step_ = 2Z then [ Word_spec.Word (Some 7Z); Word_spec.Word x.Figures_spec.one_; Word_spec.Word x.Figures_spec.two_ ] else [ Word_spec.Word (Some 8Z); Word_spec.Word (Some m.Figures_spec.c_); Word_spec.Word (Some m.Figures_spec.d_); Word_spec.Word x.Figures_spec.one_ ])} = Meaning_laws.value_line_def m x
let (value_asked_is @ total) (m : Figures_spec.making) (x : Figures_spec.shot) : {ok : unit | Meaning_laws.value_asked m x === (if m.Figures_spec.step_ = 0Z then x.Figures_spec.one_ else match Meaning_laws.ask (Meaning_laws.value_line m x) with [ v ] -> v | _ -> None)} = Meaning_laws.value_asked_def m x
let (images_with_is @ total) (m : Figures_spec.making) (l : Figures_spec.shot list) : {ok : unit | Meaning_laws.images_with m l === (match l with [] -> [] | x :: rest -> { Window_spec.time = x.Figures_spec.at; Window_spec.value = Meaning_laws.value_asked m x } :: Meaning_laws.images_with m rest)} = Meaning_laws.images_with_def m l
let (seconds_is @ total) (a : t option list) : {ok : unit | Meaning_laws.seconds a === (match a with _ :: later -> (match later with v :: rest -> v :: Meaning_laws.seconds rest | [] -> []) | [] -> [])} = Meaning_laws.seconds_def a
let (values_asked_is @ total) (m : Figures_spec.making) (zone : t) (w : Window_spec.window) (l : Figures_spec.shot list) : {ok : unit | Meaning_laws.values_asked m zone w l === (Meaning_laws.seconds (Figures_spec.behind_first (Meaning_laws.ask (Heart_laws.images_line w.Window_spec.from w.Window_spec.behind zone (Meaning_laws.images_with m l)))))} = Meaning_laws.values_asked_def m zone w l
let (figure_asked_is @ total) (q : Figures_spec.choice) (m : Figures_spec.making) (zone : t) (w : Window_spec.window) (l : Figures_spec.shot list) : {ok : unit | Meaning_laws.figure_asked q m zone w l === (Meaning_laws.ask (Figures_spec.line_for q (Meaning_laws.values_asked m zone w l)))} = Meaning_laws.figure_asked_def q m zone w l
let (each_asked_is @ total) (q : Figures_spec.choice) (m : Figures_spec.making) (zone : t) (l : Figures_spec.shot list) (days : t option list) : {ok : unit | Meaning_laws.each_asked q m zone l days === (match days with Some from :: Some behind :: more -> Figures_spec.joined (Meaning_laws.figure_asked q m zone { Window_spec.from; Window_spec.behind } l) (Meaning_laws.each_asked q m zone l more) | _ -> [])} = Meaning_laws.each_asked_def q m zone l days
let (windows_line_is @ total) (l : Word_spec.word list) : {ok : unit | Meaning_laws.windows_line l === (match Figures_spec.first_of l with
  | Some g -> [ Word_spec.Word (Some 1Z); Word_spec.Word (Some g.Figures_spec.way_); Word_spec.Word (Some g.Figures_spec.p_); Word_spec.Word (Some g.Figures_spec.q_); Word_spec.Word (Some g.Figures_spec.r_); Word_spec.Word (Some g.Figures_spec.s_); Word_spec.Word (Some g.Figures_spec.end_); Word_spec.Word (Some g.Figures_spec.zone_) ]
  | None -> [])} = Meaning_laws.windows_line_def l
let (figures_asked_is @ total) (l : Word_spec.word list) (q : Figures_spec.drawn) (shots : Figures_spec.shot list) : {ok : unit | Meaning_laws.figures_asked l q shots === (let windows = Meaning_laws.ask (Meaning_laws.windows_line l) in let days = Figures_spec.behind_first windows in let zone = q.Figures_spec.zone_of in let m = q.Figures_spec.making in
  Some 0Z :: Figures_spec.joined windows (if Figures_spec.is_other q then (let a = Meaning_laws.figure_asked q.Figures_spec.up m zone q.Figures_spec.frame shots in Figures_spec.joined a (Meaning_laws.each_asked (Figures_spec.above_other q.Figures_spec.asked_ a) m zone shots days)) else Meaning_laws.each_asked q.Figures_spec.asked_ m zone shots days))} = Meaning_laws.figures_asked_def l q shots
let (sum_words_is @ total) (l : Month_spec.sum list) : {ok : unit | Meaning_laws.sum_words l === (match l with [] -> [] | x :: rest -> Word_spec.Word (Some x.Month_spec.first_) :: Word_spec.Word x.Month_spec.value_ :: Word_spec.Word (Some x.Month_spec.span) :: Meaning_laws.sum_words rest)} = Meaning_laws.sum_words_def l
let (month_line_is @ total) (g : Months_spec.month_group) (w : Window_spec.window) (l : Month_spec.sum list) : {ok : unit | Meaning_laws.month_line g w l === (Word_spec.Word (Some 5Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some w.Window_spec.from) :: Word_spec.Word (Some w.Window_spec.behind) :: Word_spec.Word (Some g.Months_spec.by_) :: Word_spec.Word (Some g.Months_spec.what_by) :: Word_spec.Word (Some g.Months_spec.least_) :: Word_spec.Word (Some g.Months_spec.a_month) :: Word_spec.Word (Some g.Months_spec.b_month) :: Word_spec.Word (Some (Month_spec.sums_many l)) :: Meaning_laws.sum_words l)} = Meaning_laws.month_line_def g w l
let (pixels_asked_is @ total) (g : Months_spec.month_group) (w : Window_spec.window) (l : Months_spec.pixel list) (r : t option list) : {ok : unit | Meaning_laws.pixels_asked g w l r === (match l with [] -> r | x :: rest -> Figures_spec.joined (Meaning_laws.ask (Meaning_laws.month_line g w x.Months_spec.sums)) (Meaning_laws.pixels_asked g w rest r))} = Meaning_laws.pixels_asked_def g w l r
let (cells_asked_is @ total) (q : Months_spec.cell_asked) (l : Months_spec.pixel list) (days : t option list) : {ok : unit | Meaning_laws.cells_asked q l days === (match days with
  | Some from :: Some behind :: more -> let w = { Window_spec.from; Window_spec.behind } in Figures_spec.joined (Months_spec.cell_values q.Months_spec.cell_in (Months_spec.gathered_in q.Months_spec.month_in w l)) (Meaning_laws.pixels_asked q.Months_spec.month_in w l (Meaning_laws.cells_asked q l more))
  | _ -> [])} = Meaning_laws.cells_asked_def q l days
let (zoneless_is @ total) (l : Word_spec.word list) : {ok : unit | Meaning_laws.zoneless l === (match Months_spec.ways_first l with
  | Some g -> [ Word_spec.Word (Some 1Z); Word_spec.Word (Some g.Months_spec.way_); Word_spec.Word (Some g.Months_spec.p_); Word_spec.Word (Some g.Months_spec.q_); Word_spec.Word (Some g.Months_spec.r_); Word_spec.Word (Some g.Months_spec.s_); Word_spec.Word (Some g.Months_spec.end_); Word_spec.Word (Some 0Z) ]
  | None -> [])} = Meaning_laws.zoneless_def l
let (months_asked_is @ total) (l : Word_spec.word list) (q : Months_spec.cell_asked) (p : Months_spec.pixel list) : {ok : unit | Meaning_laws.months_asked l q p === (let windows = Meaning_laws.ask (Meaning_laws.zoneless l) in Some 0Z :: Figures_spec.joined windows (Meaning_laws.cells_asked q p (Figures_spec.behind_first windows)))} = Meaning_laws.months_asked_def l q p
let (swap_shots_is @ total) (l : Figures_spec.shot list) (i : t) : {ok : unit | Meaning_laws.swap_shots l i === (match l with x :: later -> (match later with y :: rest -> if i <= 0Z then y :: x :: rest else x :: Meaning_laws.swap_shots later (i - 1Z) | [] -> l) | [] -> l)} = Meaning_laws.swap_shots_def l i
let (swaps_shots_is @ total) (l : Figures_spec.shot list) (places : t list) : {ok : unit | Meaning_laws.swaps_shots l places === (match places with [] -> l | i :: more -> Meaning_laws.swaps_shots (Meaning_laws.swap_shots l i) more)} = Meaning_laws.swaps_shots_def l places
(* The laws. A line about figures from images that is not refused has the answer that the questions about windows, the value of an image, the images of a window
   and a figure give, asked one after the other. *)
let (figures_put_together @ total) (rest : Word_spec.word list) (r : {r : Figures_spec.drawn_reading | Figures_spec.drawn_read (Word_spec.Word (Some 10Z) :: rest) === Some r && Figures_spec.drawn_refusal r.Figures_spec.drawn r.Figures_spec.shots = 0Z}) :
    {u : unit | let l = Word_spec.Word (Some 10Z) :: rest in Question_spec.reply l === Meaning_laws.figures_asked l r.Figures_spec.drawn r.Figures_spec.shots} = Meaning_laws.figures_put_together (Word_spec.Word (Some 10Z) :: rest) r
(* The same for months from images and the questions about windows and months. The four values of the cell are those of the definition. *)
let (months_put_together @ total) (rest : Word_spec.word list) (r : {r : Months_spec.cell_reading | Months_spec.cell_read (Word_spec.Word (Some 11Z) :: rest) === Some r && Months_spec.cell_refusal r.Months_spec.cell_asked r.Months_spec.days_in r.Months_spec.pixels = 0Z}) :
    {u : unit | let l = Word_spec.Word (Some 11Z) :: rest in Question_spec.reply l === Meaning_laws.months_asked l r.Months_spec.cell_asked r.Months_spec.pixels} = Meaning_laws.months_put_together (Word_spec.Word (Some 11Z) :: rest) r
(* What a stored number of a pixel becomes with [valid] is the answer of the question about it. *)
let (valid_is_asked @ total) (low : {l : t | -1_000_000_000Z <= l}) (high : {h : t | low <= h && h <= 1_000_000_000Z}) (v : {v : t option | match v with Some v -> -1_000_000_000Z <= v && v <= 1_000_000_000Z | None -> true}) :
    {u : unit | Meaning_laws.ask [ Word_spec.Word (Some 8Z); Word_spec.Word (Some low); Word_spec.Word (Some high); Word_spec.Word v ] === [ Months_spec.taken_as { Months_spec.looked_at = true; low; high } v ]} =
  Window_spec.from_to_def (-1_000_000_000Z) low 1_000_000_000Z; Window_spec.from_to_def (-1_000_000_000Z) high 1_000_000_000Z; Value_spec.is_up_to_def 1_000_000_000Z v; (match v with Some v -> Window_spec.from_to_def (-1_000_000_000Z) v 1_000_000_000Z | None -> ()); Meaning_laws.taken_is_asked low high v
(* A cell with one pixel, and with the scale of the pixel: its figure is that of the pixel, whatever the weight. *)
let (one_pixel @ total) (g : {g : Months_spec.month_group | 1Z <= g.Months_spec.least_ && 1Z <= g.Months_spec.b_month}) (c : {c : Months_spec.cell_group | c.Months_spec.a_cell = g.Months_spec.a_month && c.Months_spec.b_cell = g.Months_spec.b_month}) (w : Window_spec.window)
    (weight : {k : t | 1Z <= k}) (sums : Month_spec.sum list) (numbers : t option list) :
    {u : unit | let x = { Months_spec.weight_ = weight; sums; numbers } in match Months_spec.cell_values c (Months_spec.gathered_in g w [ x ]), Month_spec.month_answer (Months_spec.asked_of g w) sums with
      | [ v; Some why; Some n; Some k ], [ v'; Some why'; _; _ ] -> v === v' && (if why' = 0Z then why = 0Z && n = 1Z && k = weight else why = 1Z && n = 0Z)
      | _ -> false} = Meaning_laws.one_pixel g c w { Months_spec.weight_ = weight; sums; numbers }
(* Two lines that ask the same of the same images, in another order, have one answer, also when it is a refusal. *)
let (order_of_figures @ total) (places : t list) (rest : Word_spec.word list) (other : Word_spec.word list)
    (r : {r : Figures_spec.drawn_reading | Figures_spec.drawn_read (Word_spec.Word (Some 10Z) :: rest) === Some r && Figures_spec.drawn_read (Word_spec.Word (Some 10Z) :: other) === Some { Figures_spec.drawn = r.Figures_spec.drawn; shots = Meaning_laws.swaps_shots r.Figures_spec.shots places }}) :
    {u : unit | Question_spec.reply (Word_spec.Word (Some 10Z) :: other) === Question_spec.reply (Word_spec.Word (Some 10Z) :: rest)} = Meaning_laws.order_figures places (Word_spec.Word (Some 10Z) :: rest) (Word_spec.Word (Some 10Z) :: other) r
(* There are such lines for any images: here the first difference of two bands, its mean over the window from day 0 to day 84,005. They are not refused when there
   are at most 10,000 images and their times and numbers are in their ranges. *)
let rec (shot_words @ total) (l : Figures_spec.shot list) : {w : Word_spec.word list | Figures_spec.are_shots w && Figures_spec.shots_of w === l} =
  let w = match l with [] -> [] | x :: rest -> Word_spec.Word (Some x.Figures_spec.at) :: Word_spec.Word x.Figures_spec.one_ :: Word_spec.Word x.Figures_spec.two_ :: shot_words rest in ghost_ (Figures_spec.are_shots_def w; Figures_spec.shots_of_def w); w
let rec (not_more @ total) (zone : t) (w : Window_spec.window) (l : Figures_spec.shot list) : {u : unit | Figures_spec.shots_in zone w l <= Figures_spec.shots_many l} =
  Figures_spec.shots_in_def zone w l; Figures_spec.shots_many_def l; match l with [] -> () | _ :: rest -> not_more zone w rest
let (met_figures @ total) (l : Figures_spec.shot list) : {w : Word_spec.word list | match Figures_spec.drawn_read (Word_spec.Word (Some 10Z) :: w) with
      | Some r -> r.Figures_spec.shots === l && (Figures_spec.drawn_refusal r.Figures_spec.drawn l = 0Z || 10_000Z < Figures_spec.shots_many l || not (Figures_spec.times_fine l) || not (Figures_spec.stored_fine 1_000_000_000Z l))
      | None -> false} =
  let n (v : t) : {w : Word_spec.word | w === Word_spec.Word (Some v)} = Word_spec.Word (Some v) in let o = n 0Z in let i = shot_words l in
  let w4 = o :: o :: o :: n 1Z :: n 1Z :: n (Figures_spec.shots_many l) :: i in let w3 = o :: o :: o :: o :: o :: o :: w4 in let w2 = n 1Z :: o :: o :: n 2Z :: o :: o :: o :: w3 in let w = o :: o :: n 84_005Z :: o :: o :: o :: o :: w2 in
  ghost_ (let line = Word_spec.Word (Some 10Z) :: w in Figures_spec.drawn_read_def line; Figures_spec.first_of_def line; Figures_spec.second_of_def w2; Figures_spec.third_of_def w3; Figures_spec.fourth_of_def w4;
    let x = { Window_spec.from = 0Z; behind = 84_005Z } in Window_spec.way_of_def 0Z 0Z 84_005Z 0Z 0Z 0Z; Window_spec.from_to_def 0Z 0Z 84_005Z; Window_spec.from_to_def 0Z 84_005Z 84_005Z; Window_spec.is_day_def 0Z; Window_spec.is_day_def 84_005Z; Window_spec.is_window_def x; Window_spec.is_zone_def 0Z; Window_spec.from_to_def (-720Z) 0Z 840Z;
    match Figures_spec.first_of line, Window_spec.way_of 0Z 0Z 84_005Z 0Z 0Z 0Z, Figures_spec.second_of w2, Figures_spec.third_of w3, Figures_spec.fourth_of w4 with
    | Some g, Some y, Some h, Some u, Some e ->
      let q = Figures_spec.drawn_of g y h u e in Figures_spec.drawn_of_def g y h u e; let m = q.Figures_spec.making in Figures_spec.is_drawn_def q; Figures_spec.is_making_def m; Figures_spec.fits_def m l; Figures_spec.is_nought_def (Some 0Z); Figure_spec.is_choice_def 0Z; Window_spec.from_to_def 0Z 0Z 1Z; Window_spec.from_to_def 0Z 2Z 4Z; Window_spec.from_to_def 0Z 0Z 2Z;
      Window_spec.bad_ways_def y; Window_spec.bad_number_def y; Window_spec.windows_of_def y; Figures_spec.drawn_refusal_def q l; Figures_spec.is_other_def q; Figures_spec.some_crowded_def 0Z [ x ] l; Figures_spec.some_crowded_def 0Z [] l; not_more 0Z x l; Figures_spec.largest_stored_def m; Figures_spec.ends_fine_def m;
      Value_spec.is_up_to_def 2_000_000_000Z (Some 0Z); Window_spec.from_to_def (-2_000_000_000Z) 0Z 2_000_000_000Z; Figures_spec.is_percent_def q.Figures_spec.asked_; Figures_spec.is_percent_def q.Figures_spec.up; Window_spec.is_factor_def 1Z; Window_spec.from_to_def 1Z 1Z 100_000Z
    | _ -> ());
  w
(* And there are lines about months for any pixels, each given here as an image of its weight and its stored number on day 0: the totals in the window from day 0 to
   day 84,005. They are not refused with 1 to 1,000 pixels whose weights and numbers are in their ranges. *)
let[@def] rec pixels_with (l : Window_spec.image list) : Months_spec.pixel list =
  match l with [] -> [] | x :: rest -> { Months_spec.weight_ = x.Window_spec.time; sums = [ { Month_spec.first_ = 0Z; value_ = x.Window_spec.value; span = 1Z } ]; numbers = [ x.Window_spec.value ] } :: pixels_with rest
let rec (pixel_words @ total) (l : Window_spec.image list) :
    {w : Word_spec.word list | 0Z <= Window_spec.many l && Months_spec.pixels_of { Months_spec.looked_at = false; low = 0Z; high = 0Z } [ { Months_spec.begins = 0Z; lasts = 1Z } ] (Window_spec.many l) w === Some (pixels_with l)} =
  let w = match l with [] -> [] | x :: rest -> Word_spec.Word (Some x.Window_spec.time) :: Word_spec.Word x.Window_spec.value :: pixel_words rest in
  ghost_ (let x = { Months_spec.looked_at = false; low = 0Z; high = 0Z } in let d = [ { Months_spec.begins = 0Z; lasts = 1Z } ] in Window_spec.many_def l; pixels_with_def l; Months_spec.pixels_of_def x d (Window_spec.many l) w;
    match l, w with p :: _, _ :: more -> let v = p.Window_spec.value in Months_spec.series_of_def x d more; Months_spec.taken_as_def x v; (match more with _ :: later -> Months_spec.series_of_def x [] later | [] -> ()) | _ -> ());
  w
let (met_months @ total) (l : Window_spec.image list) : {w : Word_spec.word list | match Months_spec.cell_read (Word_spec.Word (Some 11Z) :: w) with
      | Some r -> r.Months_spec.pixels === pixels_with l
        && (Months_spec.cell_refusal r.Months_spec.cell_asked r.Months_spec.days_in (pixels_with l) = 0Z || l === [] || 1_000Z < Window_spec.many l || not (Months_spec.pixels_fine (pixels_with l)) || not (Months_spec.weights_fine (pixels_with l)))
      | None -> false} =
  let n (v : t) : {w : Word_spec.word | w === Word_spec.Word (Some v)} = Word_spec.Word (Some v) in let o = n 0Z in let i = n 1Z in let p = pixel_words l in let k = Window_spec.many l in
  let w4 = o :: i :: p in let w3 = i :: i :: n k :: i :: w4 in let w2 = o :: o :: o :: o :: o :: i :: i :: i :: w3 in let w = o :: o :: n 84_005Z :: o :: o :: o :: w2 in
  ghost_ (let line = Word_spec.Word (Some 11Z) :: w in Months_spec.cell_read_def line; Months_spec.ways_first_def line; Months_spec.month_second_def w2; Months_spec.cell_third_def w3; Months_spec.dates_of_def 1Z w4; Months_spec.dates_of_def 0Z p;
    let x = { Window_spec.from = 0Z; behind = 84_005Z } in Window_spec.way_of_def 0Z 0Z 84_005Z 0Z 0Z 0Z; Window_spec.from_to_def 0Z 0Z 84_005Z; Window_spec.from_to_def 0Z 84_005Z 84_005Z; Window_spec.is_day_def 0Z; Window_spec.is_day_def 84_005Z; Window_spec.is_window_def x; Window_spec.many_def l; (match l with [] -> () | _ :: rest -> Window_laws.many_up rest);
    let d = [ { Months_spec.begins = 0Z; lasts = 1Z } ] in Months_spec.dates_fine_def d; Months_spec.dates_fine_def []; Window_spec.from_to_def 1Z 1Z 8Z; Window_spec.from_to_def 1Z 1Z 366Z; Window_spec.from_to_def 1Z k 1_000Z; Window_spec.is_factor_def 1Z; Window_spec.from_to_def 1Z 1Z 100_000Z; Figure_spec.is_choice_def 0Z; Window_spec.from_to_def 0Z 0Z 1Z;
    match Months_spec.month_second w2, Months_spec.cell_third w3, Window_spec.way_of 0Z 0Z 84_005Z 0Z 0Z 0Z with
    | Some g, Some c, Some y ->
      Months_spec.is_month_group_def g; Months_spec.validity_of_def g; let v = Months_spec.validity_of g in Months_spec.validity_fine_def v; Window_spec.from_to_def (-1_000_000_000Z) 0Z 1_000_000_000Z; Window_spec.bad_ways_def y; Window_spec.bad_number_def y;
      Months_spec.cell_refusal_def { Months_spec.ways_in = y; month_in = g; cell_in = c } d (pixels_with l)
    | _ -> ());
  w
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the places of the numbers and the order of the refusals are
# here. So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake. Only
# Bigint is opened, for the signs of arithmetic, and no file of the proof gives another thing one of its names.
cat > build/images/words.ml <<'END'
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
let (some_odd_is @ total) (w : Word_spec.word list) : {ok : unit | Figure_plain.some_odd w === (match w with [] -> false | v :: rest -> (match v with Word_spec.Odd -> true | Word_spec.Word _ -> Figure_plain.some_odd rest))} = Figure_plain.some_odd_def w
let (is_flag_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Figure_plain.is_flag l i === (Plain.is_number l i && (Plain.number_at l i = 0Z || Plain.number_at l i = 1Z))} = Figure_plain.is_flag_def l i
let (limit_question_is @ total) (l : Word_spec.word list) : {ok : unit | Figure_plain.limit_question l === (let why = Plain.number_at l 5Z in Plain.is_number l 5Z
  && (if Plain.is_mark l 4Z then Plain.number_at l 3Z = 2Z && (why = 1Z || why = 2Z || why = 3Z)
      else Plain.is_number l 4Z && ((Plain.number_at l 3Z = 0Z && Plain.number_at l 4Z = 0Z && why = 0Z) || (Plain.number_at l 3Z = 1Z && why = 0Z) || (Plain.number_at l 3Z = 2Z && not (Plain.outside 0Z why 3Z)))))} = Figure_plain.limit_question_def l
let (figure_question_is @ total) (l : Word_spec.word list) : {ok : unit | Figure_plain.figure_question l === (Plain.is_number l 1Z && not (Plain.outside 0Z (Plain.number_at l 1Z) 4Z) && Plain.is_number l 2Z && Plain.is_number l 3Z && Figure_plain.limit_question l && Figure_plain.is_flag l 6Z && Figure_plain.is_flag l 7Z && Figure_plain.is_flag l 8Z
  && Plain.is_number l 9Z && Plain.is_number l 10Z && Plain.is_number l 11Z && Plain.amount l = 12Z + Plain.number_at l 11Z && not (Figure_plain.some_odd (Common_plain.words_from l 12Z)))} = Figure_plain.figure_question_def l
let (some_outside_is @ total) (w : Word_spec.word list) (low : t) (high : t) : {ok : unit | Figure_plain.some_outside w low high === (match w with [] -> false | v :: rest -> (match v with Word_spec.Word (Some x) -> Plain.outside low x high | _ -> false) || Figure_plain.some_outside rest low high)} = Figure_plain.some_outside_def w low high
let (odd_scale_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Figure_plain.odd_scale l i === (Plain.number_at l i <= 0Z || 100_001Z <= Plain.number_at l i || Plain.number_at l (i + 1Z) <= 0Z || 100_001Z <= Plain.number_at l (i + 1Z))} = Figure_plain.odd_scale_def l i
let (figure_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Figure_plain.figure_checks l === ([ { Common_plain.code = 13Z; Common_plain.holds_ = 10_001Z <= Plain.number_at l 11Z };
    { Common_plain.code = 15Z; Common_plain.holds_ = Figure_plain.some_outside (Common_plain.words_from l 12Z) (-1_000_000_000Z) 1_000_000_000Z || Plain.outside (-2_000_000_000Z) (Plain.number_at l 4Z) 2_000_000_000Z };
    { Common_plain.code = 16Z; Common_plain.holds_ = Plain.number_at l 1Z = 4Z && Plain.outside 0Z (Plain.number_at l 2Z) 100Z }; { Common_plain.code = 17Z; Common_plain.holds_ = Figure_plain.odd_scale l 9Z } ])} = Figure_plain.figure_checks_def l
let (counts_is @ total) (x : Figure_plain.bar) (v : t) : {ok : unit | Figure_plain.counts x v === (x.Figure_plain.free || x.Figure_plain.twice < v + v)} = Figure_plain.counts_def x v
let (there_is @ total) (w : Word_spec.word list) : {ok : unit | Figure_plain.there w === (match w with [] -> 0Z | v :: rest -> (match v with Word_spec.Word (Some _) -> Figure_plain.there rest + 1Z | _ -> Figure_plain.there rest))} = Figure_plain.there_def w
let (counted_is @ total) (x : Figure_plain.bar) (w : Word_spec.word list) : {ok : unit | Figure_plain.counted x w === (match w with [] -> 0Z | v :: rest -> (match v with Word_spec.Word (Some v) -> Figure_plain.counted x rest + Plain.flag (Figure_plain.counts x v) | _ -> Figure_plain.counted x rest))} = Figure_plain.counted_def x w
let (added_is @ total) (x : Figure_plain.bar) (w : Word_spec.word list) : {ok : unit | Figure_plain.added x w === (match w with [] -> 0Z | v :: rest -> (match v with Word_spec.Word (Some v) -> Figure_plain.added x rest + (if Figure_plain.counts x v then v else 0Z) | _ -> Figure_plain.added x rest))} = Figure_plain.added_def x w
let (below_is @ total) (x : Figure_plain.bar) (y : t) (w : Word_spec.word list) : {ok : unit | Figure_plain.below x y w === (match w with [] -> 0Z | v :: rest -> (match v with Word_spec.Word (Some v) -> Figure_plain.below x y rest + Plain.flag (Figure_plain.counts x v && v < y) | _ -> Figure_plain.below x y rest))} = Figure_plain.below_def x y w
let (beyond_is @ total) (x : Figure_plain.bar) (y : t) (w : Word_spec.word list) : {ok : unit | Figure_plain.beyond x y w === (match w with [] -> 0Z | v :: rest -> (match v with Word_spec.Word (Some v) -> Figure_plain.beyond x y rest + Plain.flag (Figure_plain.counts x v && y < v) | _ -> Figure_plain.beyond x y rest))} = Figure_plain.beyond_def x y w
let (has_rank_is @ total) (x : Figure_plain.bar) (all : Word_spec.word list) (j : t) (y : t) : {ok : unit | Figure_plain.has_rank x all j y === (Figure_plain.below x y all < j && Figure_plain.beyond x y all <= Figure_plain.counted x all - j)} = Figure_plain.has_rank_def x all j y
let (of_rank_is @ total) (x : Figure_plain.bar) (all : Word_spec.word list) (j : t) (w : Word_spec.word list) : {ok : unit | Figure_plain.of_rank x all j w === (match w with [] -> 0Z | v :: rest -> (match v with Word_spec.Word (Some v) -> if Figure_plain.counts x v && Figure_plain.has_rank x all j v then v else Figure_plain.of_rank x all j rest | _ -> Figure_plain.of_rank x all j rest))} = Figure_plain.of_rank_def x all j w
let (lower_rank_is @ total) (k : t) (p : t) : {ok : unit | Figure_plain.lower_rank k p === (if p = 0Z then 1Z else 0Z - (0Z - k * p) / 100Z)} = Figure_plain.lower_rank_def k p
let (upper_rank_is @ total) (k : t) (p : t) : {ok : unit | Figure_plain.upper_rank k p === (if p = 100Z then k else k * p / 100Z + 1Z)} = Figure_plain.upper_rank_def k p
let (is_result_is @ total) (l : Word_spec.word list) (x : Figure_plain.bar) (r : t) : {ok : unit | Figure_plain.is_result l x r === (let w = Common_plain.words_from l 12Z in let what = Plain.number_at l 1Z in let p = Plain.number_at l 2Z in let k = Figure_plain.counted x w in let a = Plain.number_at l 9Z in let b = Plain.number_at l 10Z in
  if what = 0Z then Plain.is_nearest (Figure_plain.added x w * a) b r
  else if what = 1Z then Plain.is_nearest (k * a) b r
  else if what = 2Z then Plain.is_nearest (Figure_plain.added x w * a) (k * b) r
  else if what = 3Z then Plain.is_nearest (Figure_plain.of_rank x w k w * a) b r
  else Plain.is_nearest ((Figure_plain.of_rank x w (Figure_plain.lower_rank k p) w + Figure_plain.of_rank x w (Figure_plain.upper_rank k p) w) * a) (2Z * b) r)} = Figure_plain.is_result_def l x r
let (is_value_is @ total) (v : t option) (w : t) : {ok : unit | Figure_plain.is_value v w === (match v with Some v -> v = w | None -> false)} = Figure_plain.is_value_def v w
let (is_gone_is @ total) (v : t option) : {ok : unit | Figure_plain.is_gone v === (match v with Some _ -> false | None -> true)} = Figure_plain.is_gone_def v
let (figure_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Figure_plain.figure_say l a === (let w = Common_plain.words_from l 12Z in let x = { Figure_plain.free = Plain.number_at l 3Z = 0Z; Figure_plain.twice = Plain.number_at l 4Z } in
  match a with
  | [ _; v; why; images; known; kept ] ->
    if Plain.is_mark l 4Z then Figure_plain.is_gone v && Figure_plain.is_value why (Plain.number_at l 5Z) && Figure_plain.is_gone images && Figure_plain.is_gone known && Figure_plain.is_gone kept
    else
      Figure_plain.is_value images (Plain.number_at l 11Z) && Figure_plain.is_value known (Figure_plain.there w) && Figure_plain.is_value kept (Figure_plain.counted x w)
      && (let reason = if Plain.number_at l 11Z = 0Z then 1Z else if Figure_plain.there w = 0Z then 2Z else if Figure_plain.counted x w = 0Z then 3Z else 0Z in
          Figure_plain.is_value why reason
          && (if reason = 0Z then (match v with Some r -> Figure_plain.is_result l x r | None -> false) else if Plain.number_at l (5Z + reason) = 1Z then Figure_plain.is_value v 0Z else Figure_plain.is_gone v))
  | _ -> false)} = Figure_plain.figure_say_def l a
let (figure_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Figure_plain.figure_right l a === (Common_plain.ends_right (Figure_plain.figure_question l) (Figure_plain.figure_checks l) (Figure_plain.figure_say l a) a)} = Figure_plain.figure_right_def l a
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
let (window_first_is @ total) (l : Word_spec.word list) : {ok : unit | Month_plain.window_first l === (if Plain.number_at l 1Z = 0Z then Plain.number_at l 2Z else Common_plain.month_first (12Z * Plain.number_at l 2Z + Plain.number_at l 3Z - 1Z))} = Month_plain.window_first_def l
let (window_behind_is @ total) (l : Word_spec.word list) : {ok : unit | Month_plain.window_behind l === (if Plain.number_at l 1Z = 0Z then Plain.number_at l 3Z else (let k = 12Z * Plain.number_at l 2Z + Plain.number_at l 3Z - 1Z in Common_plain.month_first k + Common_plain.month_long k))} = Month_plain.window_behind_def l
let (days_among_is @ total) (first : t) (behind : t) (day : t) (n : t) : {ok : unit | Month_plain.days_among first behind day n === (if n <= 0Z then 0Z else Plain.flag (first <= day && day < behind) + Month_plain.days_among first behind (day + 1Z) (n - 1Z))} = Month_plain.days_among_def first behind day n
let (weight_is @ total) (x : Month_plain.frame) (day : t) (span : t) : {ok : unit | Month_plain.weight x day span === (if x.Month_plain.by_days then Month_plain.days_among x.Month_plain.start x.Month_plain.stop day span else span * Plain.flag (x.Month_plain.start <= day && day < x.Month_plain.stop))} = Month_plain.weight_def x day span
let (belonging_is @ total) (x : Month_plain.frame) (w : Word_spec.word list) : {ok : unit | Month_plain.belonging x w === (match w with Word_spec.Word (Some day) :: Word_spec.Word _ :: Word_spec.Word (Some span) :: rest -> Month_plain.belonging x rest + Plain.flag (1Z <= Month_plain.weight x day span) | _ -> 0Z)} = Month_plain.belonging_def x w
let (with_value_is @ total) (x : Month_plain.frame) (w : Word_spec.word list) : {ok : unit | Month_plain.with_value x w === (match w with Word_spec.Word (Some day) :: Word_spec.Word v :: Word_spec.Word (Some span) :: rest -> Month_plain.with_value x rest + (match v with Some _ -> Plain.flag (1Z <= Month_plain.weight x day span) | None -> 0Z) | _ -> 0Z)} = Month_plain.with_value_def x w
let (weights_is @ total) (x : Month_plain.frame) (w : Word_spec.word list) : {ok : unit | Month_plain.weights x w === (match w with Word_spec.Word (Some day) :: Word_spec.Word v :: Word_spec.Word (Some span) :: rest -> Month_plain.weights x rest + (match v with Some _ -> Month_plain.weight x day span | None -> 0Z) | _ -> 0Z)} = Month_plain.weights_def x w
let (sum_of_shares_is @ total) (x : Month_plain.frame) (w : Word_spec.word list) : {ok : unit | Month_plain.sum_of_shares x w === (match w with
  | Word_spec.Word (Some day) :: Word_spec.Word v :: Word_spec.Word (Some span) :: rest ->
    let f = Month_plain.sum_of_shares x rest in
    (match v with Some v -> { Month_plain.above_ = f.Month_plain.above_ * span + v * Month_plain.weight x day span * f.Month_plain.below_; Month_plain.below_ = f.Month_plain.below_ * span } | None -> f)
  | _ -> { Month_plain.above_ = 0Z; Month_plain.below_ = 1Z })} = Month_plain.sum_of_shares_def x w
let (are_threes_is @ total) (w : Word_spec.word list) : {ok : unit | Month_plain.are_threes w === (match w with [] -> true | day :: rest -> (match day, rest with Word_spec.Word (Some _), Word_spec.Word _ :: Word_spec.Word (Some _) :: more -> Month_plain.are_threes more | _ -> false))} = Month_plain.are_threes_def w
let (is_switch_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Month_plain.is_switch l i === (Plain.number_at l i = 0Z || Plain.number_at l i = 1Z)} = Month_plain.is_switch_def l i
let (month_question_is @ total) (l : Word_spec.word list) : {ok : unit | Month_plain.month_question l === (Common_plain.all_numbers l 1Z 9Z && Month_plain.is_switch l 1Z && Month_plain.is_switch l 4Z && Month_plain.is_switch l 5Z && Plain.amount l = 10Z + 3Z * Plain.number_at l 9Z && Month_plain.are_threes (Common_plain.words_from l 10Z))} = Month_plain.month_question_def l
let (month_window_wrong_is @ total) (l : Word_spec.word list) : {ok : unit | Month_plain.month_window_wrong l === (let p = Plain.number_at l 2Z in let q = Plain.number_at l 3Z in
  if Plain.number_at l 1Z = 0Z then Common_plain.no_window p q else Plain.outside 1_970Z p 2_199Z || Plain.outside 1Z q 12Z || (p = 2_199Z && q = 12Z))} = Month_plain.month_window_wrong_def l
let (some_misplaced_is @ total) (w : Word_spec.word list) : {ok : unit | Month_plain.some_misplaced w === (match w with
  | Word_spec.Word (Some day) :: Word_spec.Word _ :: Word_spec.Word (Some span) :: rest ->
    Plain.outside 0Z day 84_005Z || Plain.outside 1Z span 8Z || (match rest with Word_spec.Word (Some next) :: _ -> next < day + span | _ -> false) || Month_plain.some_misplaced rest
  | _ -> false)} = Month_plain.some_misplaced_def w
let (some_large_is @ total) (w : Word_spec.word list) : {ok : unit | Month_plain.some_large w === (match w with Word_spec.Word (Some _) :: Word_spec.Word v :: Word_spec.Word (Some _) :: rest -> (match v with Some v -> Plain.outside (-1_000_000Z) v 1_000_000Z | None -> false) || Month_plain.some_large rest | _ -> false)} = Month_plain.some_large_def w
let (month_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Month_plain.month_checks l === (let w = Common_plain.words_from l 10Z in
  [ { Common_plain.code = 11Z; Common_plain.holds_ = Month_plain.month_window_wrong l }; { Common_plain.code = 13Z; Common_plain.holds_ = 1_001Z <= Plain.number_at l 9Z }; { Common_plain.code = 19Z; Common_plain.holds_ = Month_plain.some_misplaced w }; { Common_plain.code = 15Z; Common_plain.holds_ = Month_plain.some_large w };
    { Common_plain.code = 20Z; Common_plain.holds_ = Plain.outside 1Z (Plain.number_at l 6Z) 366Z }; { Common_plain.code = 17Z; Common_plain.holds_ = Figure_plain.odd_scale l 7Z } ])} = Month_plain.month_checks_def l
let (month_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Month_plain.month_say l a === (let w = Common_plain.words_from l 10Z in let x = { Month_plain.by_days = Plain.number_at l 4Z = 1Z; Month_plain.start = Month_plain.window_first l; Month_plain.stop = Month_plain.window_behind l } in
  let n = Month_plain.with_value x w in let c = Month_plain.weights x w in let f = Month_plain.sum_of_shares x w in
  let reason = if Month_plain.belonging x w = 0Z then 1Z else if n = 0Z then 2Z else if x.Month_plain.by_days && c < Plain.number_at l 6Z then 3Z else 0Z in
  let over = if Plain.number_at l 5Z = 0Z then 1Z else if x.Month_plain.by_days then c else 8Z * n in
  match a with
  | [ _; v; why; number; days ] ->
    Figure_plain.is_value why reason && Figure_plain.is_value number n && Figure_plain.is_value days c
    && (match v with None -> reason <> 0Z | Some r -> reason = 0Z && Plain.is_nearest (f.Month_plain.above_ * Plain.number_at l 7Z) (f.Month_plain.below_ * (over * Plain.number_at l 8Z)) r)
  | _ -> false)} = Month_plain.month_say_def l a
let (month_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Month_plain.month_right l a === (Common_plain.ends_right (Month_plain.month_question l) (Month_plain.month_checks l) (Month_plain.month_say l a) a)} = Month_plain.month_right_def l a
let (is_word_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Value_plain.is_word l i === (Plain.is_number l i || Plain.is_mark l i)} = Value_plain.is_word_def l i
let (too_far_is @ total) (l : Word_spec.word list) (i : t) (most : t) : {ok : unit | Value_plain.too_far l i most === (Plain.is_number l i && (most < Plain.number_at l i || Plain.number_at l i < 0Z - most))} = Value_plain.too_far_def l i most
let (difference_question_is @ total) (l : Word_spec.word list) : {ok : unit | Value_plain.difference_question l === (Plain.amount l = 4Z && Plain.is_number l 1Z && (Plain.number_at l 1Z = 0Z || Plain.number_at l 1Z = 1Z) && Value_plain.is_word l 2Z && Value_plain.is_word l 3Z)} = Value_plain.difference_question_def l
let (difference_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Value_plain.difference_say l a === (let p = Plain.number_at l 2Z in let q = Plain.number_at l 3Z in
  let none = Plain.is_mark l 2Z || Plain.is_mark l 3Z || p < 0Z || q < 0Z || (p = 0Z && q = 0Z && Plain.number_at l 1Z = 0Z) in
  match a with
  | [ _; v ] -> (match v with None -> none | Some r -> not none && (if p = 0Z && q = 0Z then r = 0Z else Plain.is_nearest (1_000_000Z * p - 1_000_000Z * q) (p + q) r))
  | _ -> false)} = Value_plain.difference_say_def l a
let (difference_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Value_plain.difference_right l a === (Common_plain.ends_right (Value_plain.difference_question l) [ { Common_plain.code = 15Z; Common_plain.holds_ = Value_plain.too_far l 2Z 1_000_000_000Z || Value_plain.too_far l 3Z 1_000_000_000Z } ] (Value_plain.difference_say l a) a)} = Value_plain.difference_right_def l a
let (speed_question_is @ total) (l : Word_spec.word list) : {ok : unit | Value_plain.speed_question l === (Plain.amount l = 3Z && Value_plain.is_word l 1Z && Value_plain.is_word l 2Z)} = Value_plain.speed_question_def l
let (speed_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Value_plain.speed_say l a === (let s = Plain.number_at l 1Z * Plain.number_at l 1Z + Plain.number_at l 2Z * Plain.number_at l 2Z in
  match a with
  | [ _; v ] -> (match v with None -> Plain.is_mark l 1Z || Plain.is_mark l 2Z | Some r -> Plain.is_number l 1Z && Plain.is_number l 2Z && 0Z <= r && s <= r * r && (r = 0Z || (r - 1Z) * (r - 1Z) < s))
  | _ -> false)} = Value_plain.speed_say_def l a
let (speed_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Value_plain.speed_right l a === (Common_plain.ends_right (Value_plain.speed_question l) [ { Common_plain.code = 15Z; Common_plain.holds_ = Value_plain.too_far l 1Z 500_000_000Z || Value_plain.too_far l 2Z 500_000_000Z } ] (Value_plain.speed_say l a) a)} = Value_plain.speed_right_def l a
let (valid_question_is @ total) (l : Word_spec.word list) : {ok : unit | Value_plain.valid_question l === (Plain.amount l = 4Z && Plain.is_number l 1Z && Plain.is_number l 2Z && Value_plain.is_word l 3Z)} = Value_plain.valid_question_def l
let (valid_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Value_plain.valid_say l a === (let x = Plain.number_at l 3Z in let none = Plain.is_mark l 3Z || Plain.outside (Plain.number_at l 1Z) x (Plain.number_at l 2Z) in
  match a with [ _; v ] -> (match v with None -> none | Some r -> not none && r = x) | _ -> false)} = Value_plain.valid_say_def l a
let (valid_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Value_plain.valid_right l a === (Common_plain.ends_right (Value_plain.valid_question l)
    [ { Common_plain.code = 15Z; Common_plain.holds_ = Value_plain.too_far l 1Z 1_000_000_000Z || Value_plain.too_far l 2Z 1_000_000_000Z || Plain.number_at l 2Z < Plain.number_at l 1Z || Value_plain.too_far l 3Z 1_000_000_000Z } ] (Value_plain.valid_say l a) a)} = Value_plain.valid_right_def l a
let (none_between_is @ total) (least : t) (u : t) (v : t) (w : Word_spec.word list) : {ok : unit | Gap_plain.none_between least u v w === (match w with Word_spec.Word (Some day) :: Word_spec.Word x :: Word_spec.Word (Some mark) :: rest -> (match x with Some _ -> mark < least || day <= u || v <= day | None -> true) && Gap_plain.none_between least u v rest | _ -> true)} = Gap_plain.none_between_def least u v w
let (next_before_is @ total) (least : t) (all : Word_spec.word list) (day : t) (w : Word_spec.word list) : {ok : unit | Gap_plain.next_before least all day w === (match w with
  | Word_spec.Word (Some on_) :: Word_spec.Word x :: Word_spec.Word (Some mark) :: rest ->
    (match x with Some worth_ -> if least <= mark && on_ < day && Gap_plain.none_between least on_ day all then Some { Gap_plain.on_; Gap_plain.worth_ } else Gap_plain.next_before least all day rest | None -> Gap_plain.next_before least all day rest)
  | _ -> None)} = Gap_plain.next_before_def least all day w
let (next_behind_is @ total) (least : t) (all : Word_spec.word list) (day : t) (w : Word_spec.word list) : {ok : unit | Gap_plain.next_behind least all day w === (match w with
  | Word_spec.Word (Some on_) :: Word_spec.Word x :: Word_spec.Word (Some mark) :: rest ->
    (match x with Some worth_ -> if least <= mark && day < on_ && Gap_plain.none_between least day on_ all then Some { Gap_plain.on_; Gap_plain.worth_ } else Gap_plain.next_behind least all day rest | None -> Gap_plain.next_behind least all day rest)
  | _ -> None)} = Gap_plain.next_behind_def least all day w
let (is_near_is @ total) (low : t) (high : t) (day : t) (u : t) : {ok : unit | Gap_plain.is_near low high day u === (day - u <= low && u - day < high)} = Gap_plain.is_near_def low high day u
let (near_sum_is @ total) (least : t) (low : t) (high : t) (day : t) (w : Word_spec.word list) : {ok : unit | Gap_plain.near_sum least low high day w === (match w with Word_spec.Word (Some u) :: Word_spec.Word x :: Word_spec.Word (Some mark) :: rest -> Gap_plain.near_sum least low high day rest + (match x with Some v -> if least <= mark && Gap_plain.is_near low high day u then v else 0Z | None -> 0Z) | _ -> 0Z)} = Gap_plain.near_sum_def least low high day w
let (near_number_is @ total) (least : t) (low : t) (high : t) (day : t) (w : Word_spec.word list) : {ok : unit | Gap_plain.near_number least low high day w === (match w with Word_spec.Word (Some u) :: Word_spec.Word x :: Word_spec.Word (Some mark) :: rest -> Gap_plain.near_number least low high day rest + (match x with Some _ -> Plain.flag (least <= mark && Gap_plain.is_near low high day u) | None -> 0Z) | _ -> 0Z)} = Gap_plain.near_number_def least low high day w
let (is_said_is @ total) (v : t option) (way : t option) (number : t option) (value : bool) (a_way : t) (a_number : t) : {ok : unit | Gap_plain.is_said v way number value a_way a_number === ((match v with Some _ -> value | None -> not value) && (match way with Some w -> w = a_way | None -> false) && (match number with Some n -> n = a_number | None -> false))} = Gap_plain.is_said_def v way number value a_way a_number
let (is_worth_is @ total) (l : Word_spec.word list) (v : t option) (p : t) (q : t) : {ok : unit | Gap_plain.is_worth l v p q === (match v with Some r -> Plain.is_nearest (p * Plain.number_at l 6Z) (q * Plain.number_at l 7Z) r | None -> false)} = Gap_plain.is_worth_def l v p q
let (mean_says_is @ total) (l : Word_spec.word list) (day : t) (v : t option) (way : t option) (number : t option) : {ok : unit | Gap_plain.mean_says l day v way number === (let w = Common_plain.words_from l 9Z in let k = Gap_plain.near_number (Plain.number_at l 5Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z) day w in
  if k = 0Z then Gap_plain.is_said v way number false 4Z 0Z else Gap_plain.is_said v way number true 1Z k && Gap_plain.is_worth l v (Gap_plain.near_sum (Plain.number_at l 5Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z) day w) k)} = Gap_plain.mean_says_def l day v way number
let (line_says_is @ total) (l : Word_spec.word list) (day : t) (v : t option) (way : t option) (number : t option) : {ok : unit | Gap_plain.line_says l day v way number === (let w = Common_plain.words_from l 9Z in let least = Plain.number_at l 5Z in let reach = Plain.number_at l 2Z in
  let one = (match Gap_plain.next_before least w day w with Some s -> if day - s.Gap_plain.on_ <= reach then Some s else None | None -> None) in
  let two = (match Gap_plain.next_behind least w day w with Some s -> if s.Gap_plain.on_ - day <= reach then Some s else None | None -> None) in
  match one, two with
  | None, None -> Gap_plain.is_said v way number false 4Z 0Z
  | Some s, Some e -> Gap_plain.is_said v way number true 1Z (e.Gap_plain.on_ - s.Gap_plain.on_) && Gap_plain.is_worth l v (s.Gap_plain.worth_ * (e.Gap_plain.on_ - day) + e.Gap_plain.worth_ * (day - s.Gap_plain.on_)) (e.Gap_plain.on_ - s.Gap_plain.on_)
  | Some s, None -> if Plain.number_at l 3Z = 1Z then Gap_plain.is_said v way number false 5Z 0Z else Gap_plain.is_said v way number true 2Z (day - s.Gap_plain.on_) && Gap_plain.is_worth l v s.Gap_plain.worth_ 1Z
  | None, Some e -> if Plain.number_at l 3Z = 1Z then Gap_plain.is_said v way number false 5Z 0Z else Gap_plain.is_said v way number true 3Z (e.Gap_plain.on_ - day) && Gap_plain.is_worth l v e.Gap_plain.worth_ 1Z)} = Gap_plain.line_says_def l day v way number
let (date_says_is @ total) (l : Word_spec.word list) (day : t) (x : t option) (mark : t) (v : t option) (way : t option) (number : t option) : {ok : unit | Gap_plain.date_says l day x mark v way number === (let gap = if Plain.number_at l 1Z = 0Z then Gap_plain.mean_says l day v way number else Gap_plain.line_says l day v way number in
  match x with Some y -> if mark < Plain.number_at l 5Z then gap else Gap_plain.is_said v way number true 0Z 0Z && Gap_plain.is_worth l v y 1Z | None -> gap)} = Gap_plain.date_says_def l day x mark v way number
let (dates_say_is @ total) (l : Word_spec.word list) (w : Word_spec.word list) (r : t option list) : {ok : unit | Gap_plain.dates_say l w r === (match w with
  | Word_spec.Word (Some day) :: Word_spec.Word x :: Word_spec.Word (Some mark) :: rest -> (match r with v :: way :: number :: more -> Gap_plain.date_says l day x mark v way number && Gap_plain.dates_say l rest more | _ -> false)
  | _ -> (match r with [] -> true | _ -> false))} = Gap_plain.dates_say_def l w r
let (some_mark_is @ total) (w : Word_spec.word list) (high : t) : {ok : unit | Gap_plain.some_mark w high === (match w with Word_spec.Word (Some _) :: Word_spec.Word _ :: Word_spec.Word (Some mark) :: rest -> Plain.outside 0Z mark high || Gap_plain.some_mark rest high | _ -> false)} = Gap_plain.some_mark_def w high
let (wrong_days_is @ total) (w : Word_spec.word list) : {ok : unit | Gap_plain.wrong_days w === (match w with Word_spec.Word (Some day) :: Word_spec.Word _ :: Word_spec.Word (Some _) :: rest -> Plain.outside 0Z day 84_005Z || (match rest with Word_spec.Word (Some next) :: _ -> next <= day | _ -> false) || Gap_plain.wrong_days rest | _ -> false)} = Gap_plain.wrong_days_def w
let (wrong_worths_is @ total) (w : Word_spec.word list) : {ok : unit | Gap_plain.wrong_worths w === (match w with Word_spec.Word (Some _) :: Word_spec.Word x :: Word_spec.Word (Some _) :: rest -> (match x with Some v -> Plain.outside (-1_000_000_000Z) v 1_000_000_000Z | None -> false) || Gap_plain.wrong_worths rest | _ -> false)} = Gap_plain.wrong_worths_def w
let (gap_question_is @ total) (l : Word_spec.word list) : {ok : unit | Gap_plain.gap_question l === (let v (i : t) = Plain.number_at l i in let two (i : t) = Plain.number_at l i = 0Z || Plain.number_at l i = 1Z in
  Common_plain.all_numbers l 1Z 8Z && two 1Z && two 4Z && (v 1Z = 0Z || two 3Z) && Plain.amount l = 9Z + 3Z * v 8Z && Month_plain.are_threes (Common_plain.words_from l 9Z) && (v 4Z = 1Z || (v 5Z = 0Z && not (Gap_plain.some_mark (Common_plain.words_from l 9Z) 0Z))))} = Gap_plain.gap_question_def l
let (gap_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Gap_plain.gap_checks l === (let w = Common_plain.words_from l 9Z in let v (i : t) = Plain.number_at l i in
  [ { Common_plain.code = 13Z; Common_plain.holds_ = Plain.outside 1Z (v 8Z) 1_000Z }; { Common_plain.code = 21Z; Common_plain.holds_ = Gap_plain.wrong_days w }; { Common_plain.code = 15Z; Common_plain.holds_ = Gap_plain.wrong_worths w }; { Common_plain.code = 22Z; Common_plain.holds_ = Gap_plain.some_mark w 10Z || Plain.outside 0Z (v 5Z) 10Z };
    { Common_plain.code = 23Z; Common_plain.holds_ = Plain.outside 0Z (v 2Z) 400Z || (v 1Z = 0Z && Plain.outside 0Z (v 3Z) 400Z) }; { Common_plain.code = 17Z; Common_plain.holds_ = Figure_plain.odd_scale l 6Z } ])} = Gap_plain.gap_checks_def l
let (gap_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Gap_plain.gap_say l a === (match a with _ :: r -> Gap_plain.dates_say l (Common_plain.words_from l 9Z) r | [] -> false)} = Gap_plain.gap_say_def l a
let (gap_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Gap_plain.gap_right l a === (Common_plain.ends_right (Gap_plain.gap_question l) (Gap_plain.gap_checks l) (Gap_plain.gap_say l a) a)} = Gap_plain.gap_right_def l a
let (copied_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Figures_plain.copied l i === (Word_spec.Word (Some (Plain.number_at l i)))} = Figures_plain.copied_def l i
let (root_from_is @ total) (s : t) (r : t) : {ok : unit | Figures_plain.root_from s r === (if s <= r * r || s <= r then r else Figures_plain.root_from s (r + 1Z))} = Figures_plain.root_from_def s r
let (index_of_is @ total) (both : t) (p : t) (q : t) : {ok : unit | Figures_plain.index_of both p q === (if p < 0Z || q < 0Z then None else if p = 0Z && q = 0Z then (if both = 0Z then None else Some 0Z) else Some ((2_000_000Z * p - 2_000_000Z * q + p + q) / (2Z * p + 2Z * q)))} = Figures_plain.index_of_def both p q
let (image_value_is @ total) (l : Word_spec.word list) (x : t option) (y : t option) : {ok : unit | Figures_plain.image_value l x y === (let step = Plain.number_at l 8Z in let c = Plain.number_at l 9Z in
  if step = 0Z then x
  else
    match x with
    | None -> None
    | Some p -> if step = 3Z then (if Plain.outside c p (Plain.number_at l 10Z) then None else x) else (match y with None -> None | Some q -> if step = 1Z then Figures_plain.index_of c p q else Some (Figures_plain.root_from (p * p + q * q) 0Z)))} = Figures_plain.image_value_def l x y
let (window_values_is @ total) (l : Word_spec.word list) (from : t) (behind : t) (w : Word_spec.word list) : {ok : unit | Figures_plain.window_values l from behind w === (match w with Word_spec.Word (Some time) :: Word_spec.Word x :: Word_spec.Word y :: rest -> if Common_plain.falls_in from behind (Plain.number_at l 7Z) time then Word_spec.Word (Figures_plain.image_value l x y) :: Figures_plain.window_values l from behind rest else Figures_plain.window_values l from behind rest | _ -> [])} = Figures_plain.window_values_def l from behind w
let (ways_line_is @ total) (l : Word_spec.word list) : {ok : unit | Figures_plain.ways_line l === ([ Word_spec.Word (Some 1Z); Figures_plain.copied l 1Z; Figures_plain.copied l 2Z; Figures_plain.copied l 3Z; Figures_plain.copied l 4Z; Figures_plain.copied l 5Z; Figures_plain.copied l 6Z; Figures_plain.copied l 7Z ])} = Figures_plain.ways_line_def l
let (figure_line_is @ total) (l : Word_spec.word list) (x : Figures_plain.ceiling) (values : Word_spec.word list) : {ok : unit | Figures_plain.figure_line l x values === (Word_spec.Word (Some 3Z) :: Figures_plain.copied l 11Z :: Figures_plain.copied l 12Z :: Word_spec.Word (Some x.Figures_plain.given_as) :: Word_spec.Word x.Figures_plain.double :: Word_spec.Word (Some x.Figures_plain.because) :: Figures_plain.copied l 21Z :: Figures_plain.copied l 22Z :: Figures_plain.copied l 23Z :: Figures_plain.copied l 24Z :: Figures_plain.copied l 25Z :: Word_spec.Word (Some (Plain.amount values)) :: values)} = Figures_plain.figure_line_def l x values
let (other_line_is @ total) (l : Word_spec.word list) (values : Word_spec.word list) : {ok : unit | Figures_plain.other_line l values === (Word_spec.Word (Some 3Z) :: Figures_plain.copied l 17Z :: Figures_plain.copied l 18Z :: Figures_plain.copied l 19Z :: Figures_plain.copied l 20Z :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some 2Z) :: Word_spec.Word (Some 1Z) :: Word_spec.Word (Some (Plain.amount values)) :: values)} = Figures_plain.other_line_def l values
let (are_triples_is @ total) (w : Word_spec.word list) : {ok : unit | Figures_plain.are_triples w === (match w with [] -> true | time :: rest -> (match time, rest with Word_spec.Word (Some _), Word_spec.Word _ :: Word_spec.Word _ :: more -> Figures_plain.are_triples more | _ -> false))} = Figures_plain.are_triples_def w
let (some_second_is @ total) (w : Word_spec.word list) : {ok : unit | Figures_plain.some_second w === (match w with _ :: _ :: y :: rest -> (match y with Word_spec.Word None -> Figures_plain.some_second rest | _ -> true) | _ -> false)} = Figures_plain.some_second_def w
let (step_question_is @ total) (l : Word_spec.word list) : {ok : unit | Figures_plain.step_question l === (let step = Plain.number_at l 8Z in let c = Plain.number_at l 9Z in let d = Plain.number_at l 10Z in
  if step = 0Z then c = 0Z && d = 0Z && not (Figures_plain.some_second (Common_plain.words_from l 27Z)) else if step = 1Z then (c = 0Z || c = 1Z) && d = 0Z else if step = 2Z then c = 0Z && d = 0Z else step = 3Z && not (Figures_plain.some_second (Common_plain.words_from l 27Z)))} = Figures_plain.step_question_def l
let (is_nil_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Figures_plain.is_nil l i === (Plain.number_at l i = 0Z)} = Figures_plain.is_nil_def l i
let (is_yes_or_no_is @ total) (l : Word_spec.word list) (i : t) : {ok : unit | Figures_plain.is_yes_or_no l i === (Plain.number_at l i = 0Z || Plain.number_at l i = 1Z)} = Figures_plain.is_yes_or_no_def l i
let (ceiling_question_is @ total) (l : Word_spec.word list) : {ok : unit | Figures_plain.ceiling_question l === (let how = Plain.number_at l 13Z in
  if how = 2Z then Figures_plain.is_nil l 14Z && not (Plain.outside 2Z (Plain.number_at l 17Z) 4Z) && Figures_plain.is_yes_or_no l 19Z && (Plain.number_at l 19Z = 1Z || Figures_plain.is_nil l 20Z)
  else (how = 1Z || (how = 0Z && Figures_plain.is_nil l 14Z)) && Figures_plain.is_nil l 15Z && Figures_plain.is_nil l 16Z && Figures_plain.is_nil l 17Z && Figures_plain.is_nil l 18Z && Figures_plain.is_nil l 19Z && Figures_plain.is_nil l 20Z)} = Figures_plain.ceiling_question_def l
let (figures_question_is @ total) (l : Word_spec.word list) : {ok : unit | Figures_plain.figures_question l === (Common_plain.all_numbers l 1Z 26Z && Window_plain.windows_question (Figures_plain.ways_line l) && Plain.amount l = 27Z + 3Z * Plain.number_at l 26Z && Figures_plain.are_triples (Common_plain.words_from l 27Z) && Figures_plain.step_question l && not (Plain.outside 0Z (Plain.number_at l 11Z) 4Z) && Figures_plain.ceiling_question l
  && Figures_plain.is_yes_or_no l 21Z && Figures_plain.is_yes_or_no l 22Z && Figures_plain.is_yes_or_no l 23Z)} = Figures_plain.figures_question_def l
let (within_window_is @ total) (l : Word_spec.word list) (from : t) (behind : t) (w : Word_spec.word list) : {ok : unit | Figures_plain.within_window l from behind w === (match w with Word_spec.Word (Some time) :: _ :: _ :: rest -> Figures_plain.within_window l from behind rest + Plain.flag (Common_plain.falls_in from behind (Plain.number_at l 7Z) time) | _ -> 0Z)} = Figures_plain.within_window_def l from behind w
let (is_crowded_is @ total) (l : Word_spec.word list) (from : t) (behind : t) : {ok : unit | Figures_plain.is_crowded l from behind === (10_001Z <= Figures_plain.within_window l from behind (Common_plain.words_from l 27Z))} = Figures_plain.is_crowded_def l from behind
let (month_crowded_is @ total) (l : Word_spec.word list) (k : t) (n : t) : {ok : unit | Figures_plain.month_crowded l k n === (1Z <= n && (Figures_plain.is_crowded l (Common_plain.month_first k) (Common_plain.month_first k + Common_plain.month_long k) || Figures_plain.month_crowded l (k + 1Z) (n - 1Z)))} = Figures_plain.month_crowded_def l k n
let (step_crowded_is @ total) (l : Word_spec.word list) (from : t) : {ok : unit | Figures_plain.step_crowded l from === (let last = Plain.number_at l 3Z in let stop = from + Plain.number_at l 5Z in
  from <= last && 1Z <= Plain.number_at l 4Z
  && ((if Plain.number_at l 6Z = 0Z && last < stop then Figures_plain.is_crowded l from last else (Plain.number_at l 6Z <> 2Z || stop <= last) && Figures_plain.is_crowded l from stop) || Figures_plain.step_crowded l (from + Plain.number_at l 4Z)))} = Figures_plain.step_crowded_def l from
let (some_window_crowded_is @ total) (l : Word_spec.word list) : {ok : unit | Figures_plain.some_window_crowded l === (let way = Plain.number_at l 1Z in let y = Plain.number_at l 2Z in
  if way = 0Z then Figures_plain.is_crowded l y (Plain.number_at l 3Z)
  else if way = 1Z then Figures_plain.month_crowded l (12Z * y + Plain.number_at l 3Z - 1Z) (Plain.number_at l 4Z)
  else if way = 2Z then Figures_plain.is_crowded l (Common_plain.month_first (12Z * y + 6Z)) (Common_plain.month_first (12Z * y + 18Z))
  else Figures_plain.step_crowded l y)} = Figures_plain.some_window_crowded_def l
let (odd_moment_is @ total) (w : Word_spec.word list) : {ok : unit | Figures_plain.odd_moment w === (match w with Word_spec.Word (Some time) :: _ :: _ :: rest -> Plain.outside 0Z time 10_000_000_000_000Z || Figures_plain.odd_moment rest | _ -> false)} = Figures_plain.odd_moment_def w
let (beyond_most_is @ total) (most : t) (v : t option) : {ok : unit | Figures_plain.beyond_most most v === (match v with Some v -> most < v || v < 0Z - most | None -> false)} = Figures_plain.beyond_most_def most v
let (odd_stored_is @ total) (most : t) (w : Word_spec.word list) : {ok : unit | Figures_plain.odd_stored most w === (match w with Word_spec.Word (Some _) :: Word_spec.Word x :: Word_spec.Word y :: rest -> Figures_plain.beyond_most most x || Figures_plain.beyond_most most y || Figures_plain.odd_stored most rest | _ -> false)} = Figures_plain.odd_stored_def most w
let (odd_ends_is @ total) (l : Word_spec.word list) : {ok : unit | Figures_plain.odd_ends l === (let lo = Plain.number_at l 9Z in let hi = Plain.number_at l 10Z in Plain.number_at l 8Z = 3Z && (Plain.outside (-1_000_000_000Z) lo 1_000_000_000Z || Plain.outside (-1_000_000_000Z) hi 1_000_000_000Z || hi < lo))} = Figures_plain.odd_ends_def l
let (figures_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Figures_plain.figures_checks l === (let other = Plain.number_at l 13Z = 2Z in let wl = Figures_plain.ways_line l in
  [ { Common_plain.code = 11Z; Common_plain.holds_ = Window_plain.windows_window wl || (other && Common_plain.no_window (Plain.number_at l 15Z) (Plain.number_at l 16Z)) };
    { Common_plain.code = 12Z; Common_plain.holds_ = Common_plain.no_zone (Plain.number_at l 7Z) };
    { Common_plain.code = 13Z; Common_plain.holds_ = Window_plain.windows_size wl || 100_001Z <= Plain.number_at l 26Z || Figures_plain.some_window_crowded l || (other && Figures_plain.is_crowded l (Plain.number_at l 15Z) (Plain.number_at l 16Z)) };
    { Common_plain.code = 14Z; Common_plain.holds_ = Figures_plain.odd_moment (Common_plain.words_from l 27Z) };
    { Common_plain.code = 15Z; Common_plain.holds_ = Figures_plain.odd_stored (if Plain.number_at l 8Z = 2Z then 500_000_000Z else 1_000_000_000Z) (Common_plain.words_from l 27Z) || Figures_plain.odd_ends l || Plain.outside (-2_000_000_000Z) (Plain.number_at l 14Z) 2_000_000_000Z || Plain.outside (-2_000_000_000Z) (Plain.number_at l 20Z) 2_000_000_000Z };
    { Common_plain.code = 16Z; Common_plain.holds_ = (Plain.number_at l 11Z = 4Z && Plain.outside 0Z (Plain.number_at l 12Z) 100Z) || (Plain.number_at l 17Z = 4Z && Plain.outside 0Z (Plain.number_at l 18Z) 100Z) };
    { Common_plain.code = 17Z; Common_plain.holds_ = Figure_plain.odd_scale l 24Z } ])} = Figures_plain.figures_checks_def l
let (front_of_is @ total) (a : t option list) (n : t) : {ok : unit | Figures_plain.front_of a n === (if n <= 0Z then [] else match a with [] -> [] | v :: rest -> v :: Figures_plain.front_of rest (n - 1Z))} = Figures_plain.front_of_def a n
let (back_of_is @ total) (a : t option list) (n : t) : {ok : unit | Figures_plain.back_of a n === (if n <= 0Z then a else match a with [] -> [] | _ :: rest -> Figures_plain.back_of rest (n - 1Z))} = Figures_plain.back_of_def a n
let (windows_part_is @ total) (a : t option list) : {ok : unit | Figures_plain.windows_part a === (Figures_plain.front_of a (2Z + 2Z * Plain.value a 1Z))} = Figures_plain.windows_part_def a
let (figures_part_is @ total) (a : t option list) : {ok : unit | Figures_plain.figures_part a === (Figures_plain.back_of a (2Z + 2Z * Plain.value a 1Z))} = Figures_plain.figures_part_def a
let (each_right_is @ total) (l : Word_spec.word list) (x : Figures_plain.ceiling) (days : t option list) (r : t option list) : {ok : unit | Figures_plain.each_right l x days r === (match days with
  | Some from :: Some behind :: more ->
    (match r with v :: why :: images :: known :: kept :: later -> Figure_plain.figure_right (Figures_plain.figure_line l x (Figures_plain.window_values l from behind (Common_plain.words_from l 27Z))) [ Some 0Z; v; why; images; known; kept ] && Figures_plain.each_right l x more later | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false))} = Figures_plain.each_right_def l x days r
let (figures_behind_is @ total) (l : Word_spec.word list) (days : t option list) (r : t option list) : {ok : unit | Figures_plain.figures_behind l days r === (if Plain.number_at l 13Z = 2Z then
    (match r with
     | v :: why :: images :: known :: kept :: later ->
       Figure_plain.figure_right (Figures_plain.other_line l (Figures_plain.window_values l (Plain.number_at l 15Z) (Plain.number_at l 16Z) (Common_plain.words_from l 27Z))) [ Some 0Z; v; why; images; known; kept ]
       && Figures_plain.each_right l { Figures_plain.given_as = 2Z; Figures_plain.double = v; Figures_plain.because = (match why with Some why -> why | None -> 0Z) } days later
     | _ -> false)
  else Figures_plain.each_right l { Figures_plain.given_as = Plain.number_at l 13Z; Figures_plain.double = Some (Plain.number_at l 14Z); Figures_plain.because = 0Z } days r)} = Figures_plain.figures_behind_def l days r
let (figures_say_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Figures_plain.figures_say l a === (Window_plain.windows_right (Figures_plain.ways_line l) (Figures_plain.windows_part a) && Figures_plain.figures_behind l (Figures_plain.back_of (Figures_plain.windows_part a) 2Z) (Figures_plain.figures_part a))} = Figures_plain.figures_say_def l a
let (figures_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Figures_plain.figures_right l a === (Common_plain.ends_right (Figures_plain.figures_question l) (Figures_plain.figures_checks l) (Figures_plain.figures_say l a) a)} = Figures_plain.figures_right_def l a
let (zoneless_line_is @ total) (l : Word_spec.word list) : {ok : unit | Months_plain.zoneless_line l === ([ Word_spec.Word (Some 1Z); Figures_plain.copied l 1Z; Figures_plain.copied l 2Z; Figures_plain.copied l 3Z; Figures_plain.copied l 4Z; Figures_plain.copied l 5Z; Figures_plain.copied l 6Z; Word_spec.Word (Some 0Z) ])} = Months_plain.zoneless_line_def l
let (valid_word_is @ total) (l : Word_spec.word list) (v : t option) : {ok : unit | Months_plain.valid_word l v === (match v with Some x -> if Plain.number_at l 7Z = 1Z && Plain.outside (Plain.number_at l 8Z) x (Plain.number_at l 9Z) then None else v | None -> None)} = Months_plain.valid_word_def l v
let (braided_is @ total) (l : Word_spec.word list) (d : Word_spec.word list) (w : Word_spec.word list) (n : t) : {ok : unit | Months_plain.braided l d w n === (if n <= 0Z then [] else match d, w with day :: span :: days, Word_spec.Word v :: more -> day :: Word_spec.Word (Months_plain.valid_word l v) :: span :: Months_plain.braided l days more (n - 1Z) | _ -> [])} = Months_plain.braided_def l d w n
let (pixel_line_is @ total) (l : Word_spec.word list) (from : t) (behind : t) (o : t) : {ok : unit | Months_plain.pixel_line l from behind o === (Word_spec.Word (Some 5Z) :: Word_spec.Word (Some 0Z) :: Word_spec.Word (Some from) :: Word_spec.Word (Some behind) :: Figures_plain.copied l 10Z :: Figures_plain.copied l 11Z :: Figures_plain.copied l 12Z :: Figures_plain.copied l 13Z :: Figures_plain.copied l 14Z :: Figures_plain.copied l 18Z
  :: Months_plain.braided l (Common_plain.words_from l 19Z) (Common_plain.words_from l (o + 1Z)) (Plain.number_at l 18Z))} = Months_plain.pixel_line_def l from behind o
let (all_words_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Months_plain.all_words l i n === (n <= 0Z || (Value_plain.is_word l i && Months_plain.all_words l (i + 1Z) (n - 1Z)))} = Months_plain.all_words_def l i n
let (are_pixels_is @ total) (l : Word_spec.word list) (o : t) (m : t) (n : t) : {ok : unit | Months_plain.are_pixels l o m n === (m <= 0Z || (Plain.is_number l o && Months_plain.all_words l (o + 1Z) n && Months_plain.are_pixels l (o + 1Z + n) (m - 1Z) n))} = Months_plain.are_pixels_def l o m n
let (pixels_at_is @ total) (l : Word_spec.word list) : {ok : unit | Months_plain.pixels_at l === (19Z + 2Z * Plain.number_at l 18Z)} = Months_plain.pixels_at_def l
let (months_question_is @ total) (l : Word_spec.word list) : {ok : unit | Months_plain.months_question l === (let m = Plain.number_at l 17Z in let n = Plain.number_at l 18Z in
  Common_plain.all_numbers l 1Z 18Z && Window_plain.windows_question (Months_plain.zoneless_line l) && Figures_plain.is_yes_or_no l 7Z && (Plain.number_at l 7Z = 1Z || (Figures_plain.is_nil l 8Z && Figures_plain.is_nil l 9Z)) && Figures_plain.is_yes_or_no l 10Z && Figures_plain.is_yes_or_no l 11Z
  && 0Z <= m && 0Z <= n && Plain.amount l = Months_plain.pixels_at l + m * (n + 1Z) && Common_plain.all_numbers l 19Z (2Z * n) && Months_plain.are_pixels l (Months_plain.pixels_at l) m n)} = Months_plain.months_question_def l
let (dates_wrong_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Months_plain.dates_wrong l i n === (1Z <= n
  && (Plain.outside 0Z (Plain.number_at l i) 84_005Z || Plain.outside 1Z (Plain.number_at l (i + 1Z)) 8Z || (2Z <= n && Plain.number_at l (i + 2Z) < Plain.number_at l i + Plain.number_at l (i + 1Z)) || Months_plain.dates_wrong l (i + 2Z) (n - 1Z)))} = Months_plain.dates_wrong_def l i n
let (some_too_far_is @ total) (l : Word_spec.word list) (i : t) (n : t) : {ok : unit | Months_plain.some_too_far l i n === (1Z <= n && (Value_plain.too_far l i 1_000_000Z || Months_plain.some_too_far l (i + 1Z) (n - 1Z)))} = Months_plain.some_too_far_def l i n
let (odd_numbers_is @ total) (l : Word_spec.word list) (o : t) (m : t) (n : t) : {ok : unit | Months_plain.odd_numbers l o m n === (1Z <= m && (Months_plain.some_too_far l (o + 1Z) n || Months_plain.odd_numbers l (o + 1Z + n) (m - 1Z) n))} = Months_plain.odd_numbers_def l o m n
let (odd_weights_is @ total) (l : Word_spec.word list) (o : t) (m : t) (n : t) : {ok : unit | Months_plain.odd_weights l o m n === (1Z <= m && (Plain.outside 1Z (Plain.number_at l o) 1_000_000_000_000Z || Months_plain.odd_weights l (o + 1Z + n) (m - 1Z) n))} = Months_plain.odd_weights_def l o m n
let (months_checks_is @ total) (l : Word_spec.word list) : {ok : unit | Months_plain.months_checks l === (let m = Plain.number_at l 17Z in let n = Plain.number_at l 18Z in let wl = Months_plain.zoneless_line l in let lo = Plain.number_at l 8Z in let hi = Plain.number_at l 9Z in
  [ { Common_plain.code = 11Z; Common_plain.holds_ = Window_plain.windows_window wl }; { Common_plain.code = 13Z; Common_plain.holds_ = Window_plain.windows_size wl || 1_001Z <= n || Plain.outside 1Z m 1_000Z }; { Common_plain.code = 19Z; Common_plain.holds_ = Months_plain.dates_wrong l 19Z n };
    { Common_plain.code = 15Z; Common_plain.holds_ = Months_plain.odd_numbers l (Months_plain.pixels_at l) m n || Plain.outside (-1_000_000_000Z) lo 1_000_000_000Z || Plain.outside (-1_000_000_000Z) hi 1_000_000_000Z || hi < lo };
    { Common_plain.code = 20Z; Common_plain.holds_ = Plain.outside 1Z (Plain.number_at l 12Z) 366Z }; { Common_plain.code = 17Z; Common_plain.holds_ = Figure_plain.odd_scale l 13Z || Figure_plain.odd_scale l 15Z }; { Common_plain.code = 31Z; Common_plain.holds_ = Months_plain.odd_weights l (Months_plain.pixels_at l) m n } ])} = Months_plain.months_checks_def l
let (true_figure_is @ total) (l : Word_spec.word list) (from : t) (behind : t) (w : Word_spec.word list) : {ok : unit | Months_plain.true_figure l from behind w === (let by_days = Plain.number_at l 10Z = 1Z in let x = { Month_plain.by_days; start = from; stop = behind } in let f = Month_plain.sum_of_shares x w in
  let over = if Plain.number_at l 11Z = 0Z then 1Z else if by_days then Month_plain.weights x w else 8Z * Month_plain.with_value x w in
  { Month_plain.above_ = f.Month_plain.above_; below_ = f.Month_plain.below_ * over })} = Months_plain.true_figure_def l from behind w
let (pixels_right_is @ total) (l : Word_spec.word list) (from : t) (behind : t) (o : t) (m : t) (r : t option list) : {ok : unit | Months_plain.pixels_right l from behind o m r === (m <= 0Z || (match r with v :: why :: number :: days :: more -> Month_plain.month_right (Months_plain.pixel_line l from behind o) [ Some 0Z; v; why; number; days ] && Months_plain.pixels_right l from behind (o + 1Z + Plain.number_at l 18Z) (m - 1Z) more | _ -> false))} = Months_plain.pixels_right_def l from behind o m r
let (together_of_is @ total) (l : Word_spec.word list) (from : t) (behind : t) (o : t) (m : t) (r : t option list) : {ok : unit | Months_plain.together_of l from behind o m r === (if m <= 0Z then { Months_plain.known_ = 0Z; Months_plain.heavy = 0Z; Months_plain.share = { Month_plain.above_ = 0Z; below_ = 1Z } }
  else
    match r with
    | _ :: why :: _ :: _ :: more ->
      let s = Months_plain.together_of l from behind (o + 1Z + Plain.number_at l 18Z) (m - 1Z) more in
      if Figure_plain.is_value why 0Z then begin
        let g = Plain.number_at l o in let f = s.Months_plain.share in let e = Months_plain.true_figure l from behind (Months_plain.braided l (Common_plain.words_from l 19Z) (Common_plain.words_from l (o + 1Z)) (Plain.number_at l 18Z)) in
        { Months_plain.known_ = s.Months_plain.known_ + 1Z; Months_plain.heavy = s.Months_plain.heavy + g; Months_plain.share = { Month_plain.above_ = f.Month_plain.above_ * e.Month_plain.below_ + g * e.Month_plain.above_ * f.Month_plain.below_; below_ = f.Month_plain.below_ * e.Month_plain.below_ } }
      end
      else s
    | _ -> { Months_plain.known_ = 0Z; Months_plain.heavy = 0Z; Months_plain.share = { Month_plain.above_ = 0Z; below_ = 1Z } })} = Months_plain.together_of_def l from behind o m r
let (cell_right_is @ total) (l : Word_spec.word list) (s : Months_plain.together) (v : t option) (why : t option) (number : t option) (weight : t option) : {ok : unit | Months_plain.cell_right l s v why number weight === (Figure_plain.is_value number s.Months_plain.known_ && Figure_plain.is_value weight s.Months_plain.heavy && Figure_plain.is_value why (if s.Months_plain.known_ = 0Z then 1Z else 0Z)
  && (match v with None -> s.Months_plain.known_ = 0Z | Some r -> s.Months_plain.known_ <> 0Z && Plain.is_nearest (s.Months_plain.share.Month_plain.above_ * Plain.number_at l 15Z) (s.Months_plain.share.Month_plain.below_ * (s.Months_plain.heavy * Plain.number_at l 16Z)) r))} = Months_plain.cell_right_def l s v why number weight
let (cells_right_is @ total) (l : Word_spec.word list) (days : t option list) (r : t option list) : {ok : unit | Months_plain.cells_right l days r === (let m = Plain.number_at l 17Z in
  match days with
  | Some from :: Some behind :: more ->
    (match r with
     | v :: why :: number :: weight :: later ->
       Months_plain.pixels_right l from behind (Months_plain.pixels_at l) m later && Months_plain.cell_right l (Months_plain.together_of l from behind (Months_plain.pixels_at l) m later) v why number weight && 4Z * m <= Plain.size later && Months_plain.cells_right l more (Figures_plain.back_of later (4Z * m))
     | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false))} = Months_plain.cells_right_def l days r
let (months_right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Months_plain.months_right l a === (Common_plain.ends_right (Months_plain.months_question l) (Months_plain.months_checks l) (Window_plain.windows_right (Months_plain.zoneless_line l) (Figures_plain.windows_part a) && Months_plain.cells_right l (Figures_plain.back_of (Figures_plain.windows_part a) 2Z) (Figures_plain.figures_part a)) a)} = Months_plain.months_right_def l a
let (right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (let k = Plain.number_at l 0Z in
  if k = 1Z then Window_plain.windows_right l a
  else if k = 2Z then Window_plain.images_right l a
  else if k = 3Z then Figure_plain.figure_right l a
  else if k = 4Z then Class_plain.class_right l a
  else if k = 5Z then Month_plain.month_right l a
  else if k = 6Z then Value_plain.difference_right l a
  else if k = 7Z then Value_plain.speed_right l a
  else if k = 8Z then Value_plain.valid_right l a
  else if k = 9Z then Gap_plain.gap_right l a
  else if k = 10Z then Figures_plain.figures_right l a
  else if k = 11Z then Months_plain.months_right l a
  else Plain.alone a 2Z)} = Rule_plain.right_def l a
END
# The same for the characters: how a line is cut into words, what a word means, and how a value has to be written.
cat > build/images/letters.ml <<'END'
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
cat > build/images/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
(* For each input there are lines into which it can be cut, and for each line there are words. *)
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
(* For each list of words there are right values. *)
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
(* A place for each number from 0 to the length of an input, also for an empty one. *)
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }
(* Lists of any length whose values lie from [low] to [high]: [n] times the value [v], for figures and for gaps. *)
let rec (met_values_between @ total) (low : Bigint.t) (v : {v : Bigint.t | Bigint.( <= ) low v}) (high : {h : Bigint.t | Bigint.( <= ) v h}) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) : {l : Bigint.t list | Figure_spec.all_within low high l && Figure_spec.long_ l === n} =
  let l = if Bigint.( <= ) n 0Z then [] else v :: met_values_between low v high (Bigint.( - ) n 1Z) in ghost_ (Figure_spec.all_within_def low high l; Figure_spec.long__def l; Window_spec.from_to_def low v high); l
[@@decreases n]
let rec (met_points @ total) (low : Bigint.t) (v : {v : Bigint.t | Bigint.( <= ) low v}) (high : {h : Bigint.t | Bigint.( <= ) v h}) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) : {l : Gap_spec.point list | Heart_laws.points_within low high l && (Bigint.( <= ) n 0Z || (match l with [] -> false | p :: _ -> p.Gap_spec.on === n))} =
  let l = if Bigint.( <= ) n 0Z then [] else { Gap_spec.on = n; v_ = v } :: met_points low v high (Bigint.( - ) n 1Z) in ghost_ (Heart_laws.points_within_def low high l); l
[@@decreases n]
(* An image that is in no window that begins after day 0, for each value, and one of a month that has no day in it. *)
let (met_outside @ total) (from : {f : Bigint.t | Bigint.( <= ) 1Z f}) (behind : Bigint.t) (value : Bigint.t option) : {x : Window_spec.image | not (Window_spec.is_in 0Z { Window_spec.from; behind } x.Window_spec.time) && x.Window_spec.value === value} =
  Window_spec.is_in_def 0Z { Window_spec.from; behind } 0Z; { Window_spec.time = 0Z; value }
let (met_outside_month @ total) (from : {f : Bigint.t | Bigint.( <= ) 8Z f}) (behind : Bigint.t) (value_ : Bigint.t option) : {x : Month_spec.sum | Month_spec.days_counted 0Z { Window_spec.from; behind } x === 0Z && Month_spec.days_counted 1Z { Window_spec.from; behind } x === 0Z && x.Month_spec.value_ === value_} =
  let x = { Month_spec.first_ = 0Z; value_; span = 8Z } in let w = { Window_spec.from; behind } in
  ghost_ (Month_spec.days_counted_def 0Z w x; Month_spec.days_counted_def 1Z w x; Month_spec.shared_days_def w x; Month_spec.larger_def 0Z from; Month_spec.smaller_def 8Z behind; Month_spec.larger_def 0Z (Bigint.( - ) (Month_spec.smaller 8Z behind) (Month_spec.larger 0Z from))); x
(* Images side by side from day [d] on, [n] of them with one day each, as far as day 84,005. *)
let rec (met_sums @ total) (d : {d : Bigint.t | Bigint.( <= ) 0Z d}) (n : {n : Bigint.t | Bigint.( <= ) 0Z n && Bigint.( <= ) (Bigint.( + ) d n) 84_005Z}) : {l : Month_spec.sum list | Month_spec.sums_fine l && Month_spec.sums_many l === n && (match l with [] -> true | x :: _ -> x.Month_spec.first_ === d)} =
  let l = if Bigint.( <= ) n 0Z then [] else { Month_spec.first_ = d; value_ = Some n; span = 1Z } :: met_sums (Bigint.( + ) d 1Z) (Bigint.( - ) n 1Z) in
  ghost_ (Month_spec.sums_fine_def l; Month_spec.sums_many_def l; Window_spec.is_day_def d; Window_spec.from_to_def 0Z d 84_005Z; Window_spec.from_to_def 1Z 1Z 8Z); l
[@@decreases n]
(* A gap with a known date on both sides, so the law of the two neighbours speaks of something. *)
let (met_neighbours @ total) (v : Bigint.t) (r : Bigint.t) : {u : unit | let l = { Gap_spec.on = 0Z; v_ = v } :: { Gap_spec.on = 2Z; v_ = r } :: [] in Gap_spec.latest_before 0Z 1Z l === Some { Gap_spec.on = 0Z; v_ = v } && Gap_spec.earliest_after 1Z 2Z l === Some { Gap_spec.on = 2Z; v_ = r }} =
  let b = { Gap_spec.on = 2Z; v_ = r } :: [] in let l = { Gap_spec.on = 0Z; v_ = v } :: b in Gap_spec.latest_before_def 0Z 1Z l; Gap_spec.latest_before_def 0Z 1Z b; Gap_spec.latest_before_def 0Z 1Z []; Gap_spec.earliest_after_def 1Z 2Z l; Gap_spec.earliest_after_def 1Z 2Z b; Gap_spec.earliest_after_def 1Z 2Z []
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat images/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp images/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp images/run.ml $out/; cd $out; written="contract.ml meaning.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Question_spec.reply is the one name of the definition that they use without one: [right_values] and [no_other_values] hold it.
"$python" -I -B $native/images/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml *_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml -- Question_spec.reply
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only what stands in front of text_laws in order.txt is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o images
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/images/$t.py $out/images; done
# Another program for the same rules, by another author, is in reference/images. This is a small run of the comparison; its own run is a longer one.
if [ -d $native/../reference/images ]; then "$python" -I -B -X pycache_prefix=$out/none $native/images/against_reference.py 1 50
else echo "reference/images is not there, so against_reference.py did not run"; fi
finish
