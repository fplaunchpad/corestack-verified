#!/bin/bash -p
# Checks everything, links the runner to native/build/image_fits/image_fits, and tests it. order.txt has the files in their order: vox/ is
# the array library of Vox, zones/ is native/zones, watershed_texts/ is native/watershed_texts, images/ is native/images, and the others are in
# this folder.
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/image_fits; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec watershed_texts/word_spec watershed_texts/cell_spec images/window_spec images/figure_spec images/value_spec frac_spec line_spec asked_spec curve_spec series_spec rings_spec cells_spec fits_spec question_spec order_laws sorting watershed_texts/plain images/quotient_laws up_laws index watershed_texts/text_spec watershed_texts/scan watershed_texts/writing watershed_texts/program watershed_texts/place_laws images/common_plain images/window_plain images/common_laws plain_middle plain_line plain_curve plain_series plain_rings plain_cells rule_plain middle_laws products line_laws least_laws best_line_laws curve_laws best_laws near_laws reading_laws series_laws rings_laws cells_laws answer_laws rule_laws watershed_texts/text_laws watershed_texts/whole_laws watershed_texts/same_laws any_order_laws unit_laws raised_laws heart_laws"
[ "$(tr '\n' ' ' < image_fits/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. breaks.py does not run here,
# and is held in the same way.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
6cb59a7f8a3cb31a641a494e6ec311a5d8080994f287e5077d71cc29bbf7c641 image_fits/marks.py
d4e19dd94f48e016634001dc02a5d2e54ee77b53634103db614f885a82349cdf image_fits/model.py
4581a091c73d31c27d1c59d992376fc5631901e14d6cb4ef21fa33b3704e83ae image_fits/examples.py
0c5f23fc4a21299bf85f2605d00b0c1aff9ec57e4d09e8c0e7d632b650501d06 image_fits/effects.py
fffedc69f8617913fc16093da8ff9cb490a22fb7e603e61f6d36784c751c75c2 image_fits/runner_test.py
ff6dddcc5d23d94edceb42fffda7c52bafc13f7e801a91ebfd591d7541d6a5ef image_fits/breaks.py
END
# against_reference.py asks a program that another author wrote from the words of the rule. It may be missing; when it is here, it has this checksum.
reference=4a2201ddee73318ee53c24ba7acf058a7fbeef4ad3ab6e2fa470db0317c0cc90
if [ -e image_fits/against_reference.py ] || [ -L image_fits/against_reference.py ]; then
  sum=$(shasum -a 256 image_fits/against_reference.py | cut -d ' ' -f 1); [ "$sum" = "$reference" ] && [ ! -L image_fits/against_reference.py ] || { echo "image_fits/against_reference.py is another one: $sum"; exit 1; }; fi
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/image_fits/'; grep -E '^(zones|watershed_texts|images)/' image_fits/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / image_fits/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo __pycache__)
strange=$(ls -A image_fits | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in image_fits images watershed_texts zones areas trusted.py $(sed '/^vox/d; s/$/.ml/; /^[a-z_]*\//!s#^#image_fits/#' image_fits/order.txt) image_fits/run.ml image_fits/{marks,model,examples,effects,runner_test,breaks}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden, and for
# classes of OCaml, whose word stands in many comments here.
twice=$(sed 's#.*/##' image_fits/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat image_fits/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / image_fits/order.txt) run; do f=image_fits/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' image_fits/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 image_fits/run.ml)
[ "${run_sum%% *}" = 64e955d5b3c91c83dc60b5c946d3a3c2a92dd828ecf7235f2b51582aae67e99a ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# The files that come from native/watershed_texts and native/images are used as they are there: these are the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "a file of another folder has changed: $file $sum"; exit 1; }; done <<END
efa25436cd628a1dbd9ab5d2a4d5c00db68fd052d7990bb678895b18537c3e3b watershed_texts/word_spec.ml
5d4caddb9eaa024fbd7fcf5957977e15ef27b16705338011e16ca2cef5bd89b2 watershed_texts/cell_spec.ml
f476100bd23818af1f997dbdc71b82d8f32e9d4999cb4b2f15b0974006ec07bc images/window_spec.ml
a6434e92c9a82651651dc2c3c59665fc9c7e13fedfa01a868ebcc198df2c3457 images/figure_spec.ml
6d759319c9a042fb0f1f6983e35e83ae7d277824836404c4ca61372674b338b5 images/value_spec.ml
a2a86c441abde2317755d9155774e4161c691e5e218b9e5c5164a9650142fe32 watershed_texts/plain.ml
ff5862608d06cef7b4c4082f4fba0112d73ecf6dab8d9530f3c9f034ae505911 images/quotient_laws.ml
0119a1ffcc5783a4e5287556fab8d8d7a92a2922f9bbbad93631084c393aedc4 watershed_texts/text_spec.ml
4c0d69339daf288d96cfacecaf98e6b5c3aab2f0b63593a0a358a57fc90d77b6 watershed_texts/scan.ml
bd66959e20501e4f15fc6a7cbeebe703135613146e5c102a030e4a92772781e8 watershed_texts/writing.ml
efc5dd5ccf0d917dcc76cb0d8a8fdaccc7693078e15671ad0849ce2d58c4edcf watershed_texts/program.ml
f6a8ba3f18f4472500f8b2b12e31e2bae0a9ea85bc2df01e5199a3167a7ebceb watershed_texts/place_laws.ml
862d9b8dc7af800484441f0337f4e042ca999c701ea348c11d0b411b6dc87f31 images/common_plain.ml
2096b581f55cde31cbc61440ff355deb86d7aa7f62abad3da17ed5546a02e1e0 images/window_plain.ml
94ea5018aad26b8cf58bc1a610eb3ee8daa4163f5f14872a81828cb7047a9f06 images/common_laws.ml
f847fc8044a9a3686482982e2e27120d5fe002d2c3b4cbd39817c097f4e45738 watershed_texts/text_laws.ml
6f8a8b0061e0eac83ea0c6739127cffb9dc2fcd5a194b9d28105df0d0e497c6d watershed_texts/whole_laws.ml
f66bd3e5a010aa8f187c457ec190b2b95dd7bd3f40e5f741fc5c3b2f54a615a0 watershed_texts/same_laws.ml
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' image_fits/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then the laws that a reader of the
# figures expects. Each name is in full, so that nothing in the other files can stand for something else here.
cat > build/image_fits/contract.ml <<'END'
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
let (scale_of @ total) (a : Bigint.t) (b : Bigint.t) : Frac_spec.scale = { Frac_spec.a; b }
let (frac_of @ total) (top : Bigint.t) (low : Bigint.t) : Frac_spec.frac = { Frac_spec.top; low }
let (pair_of @ total) (x : Frac_spec.frac) (y : Frac_spec.frac) : Line_spec.pair = { Line_spec.x; y }
let (shot_of @ total) (time : Bigint.t) (near : Bigint.t option) (red : Bigint.t option) : Asked_spec.shot = { Asked_spec.time; near; red }
let (seen_of @ total) (taken : Bigint.t) (green : Bigint.t option) (quality : Bigint.t option) : Asked_spec.seen = { Asked_spec.taken; green; quality }
let (series_of @ total) (first : Bigint.t) (last : Bigint.t) (step : Bigint.t) (length : Bigint.t) (cut : bool) (ahead : Bigint.t) (behind : Bigint.t) (worst : bool) (fit_to : Bigint.t) (least : Bigint.t) (zeroed : bool) (series_scale : Frac_spec.scale)
    (shots : Asked_spec.shot list) (seens : Asked_spec.seen list) : Asked_spec.series = { Asked_spec.first; last; step; length; cut; ahead; behind; worst; fit_to; least; zeroed; series_scale; shots; seens }
let (start_of @ total) (k : Asked_spec.start) : bool = match k with Asked_spec.First | Asked_spec.Third | Asked_spec.Best -> true
let (rings_of @ total) (threshold : Bigint.t) (degree : Bigint.t) (start : Asked_spec.start) (inner : Bigint.t) (width : Bigint.t) (rings_scale : Frac_spec.scale) (profile : Bigint.t option list) : Asked_spec.rings =
  { Asked_spec.threshold; degree; start; inner; width; rings_scale; profile }
let (cell_of @ total) (actual : Bigint.t) (predicted : Bigint.t) : Asked_spec.cell = { Asked_spec.actual; predicted }
let (cells_of @ total) (whole_cell : Bigint.t) (at_least : Bigint.t) (ratio : Frac_spec.scale) (area : Frac_spec.scale) (pairs : Asked_spec.cell list) : Asked_spec.cells = { Asked_spec.whole_cell; at_least; ratio; area; pairs }
let (question_of @ total) (n : Asked_spec.question) : bool = match n with Asked_spec.Series _ | Asked_spec.Rings _ | Asked_spec.Cells _ -> true

(* The format: a line that is written for a question is read as this one, and a line in which a question is read is written for it. So each line has one
   question at most, and one that is written for none has none. *)
let (written_is_read @ total) (n : Asked_spec.question) : {u : unit | Asked_spec.reading (Asked_spec.written n) === Some n} = Reading_laws.written_is_read n
let (read_is_written @ total) (l : Word_spec.word list) : {u : unit | match Asked_spec.reading l with Some n -> l === Asked_spec.written n | None -> true} = Reading_laws.read_is_written l
(* What is given for the words of a question is right for it, and nothing else is. *)
let (right_for_it @ total) (n : Asked_spec.question) : {u : unit | Heart_laws.reply_to n === Question_spec.reply (Asked_spec.written n) && Rule_plain.right_for n (Heart_laws.reply_to n)} =
  Heart_laws.reply_to_def n; Heart_laws.replied n; Answer_laws.answer_right n
let (no_other_for_it @ total) (n : Asked_spec.question) (a : {a : Bigint.t option list | Rule_plain.right_for n a}) : {u : unit | a === Heart_laws.reply_to n} = Heart_laws.replied n; Answer_laws.answer_right n; Answer_laws.answer_one n a (Heart_laws.reply_to n)

(* {1 The line by least squares} *)

(* For every slope [a] and every offset [b], both fractions: the sum of (y - a x - b)^2 is larger than that of the line of the program, or it is the same line. *)
let (least_line @ total) (l : {l : Line_spec.pair list | Least_laws.proper l && not (Line_spec.e_of (Line_spec.sums_of l) === 0Z)}) (a : {a : Frac_spec.frac | Bigint.( < ) 0Z a.Frac_spec.low}) (b : {b : Frac_spec.frac | Bigint.( < ) 0Z b.Frac_spec.low}) :
    {u : unit | let s = Line_spec.sums_of l in let best = Least_laws.sum_of_squares (Line_spec.slope s) (Line_spec.offset s) l in let other = Least_laws.sum_of_squares a b l in
      Bigint.( < ) 0Z (Line_spec.slope s).Frac_spec.low && Bigint.( < ) 0Z (Line_spec.offset s).Frac_spec.low && Bigint.( < ) 0Z best.Frac_spec.low && Bigint.( < ) 0Z other.Frac_spec.low
      && (Best_line_laws.less best other || (Best_line_laws.same best other && Best_line_laws.same a (Line_spec.slope s) && Best_line_laws.same b (Line_spec.offset s)))} = Best_line_laws.least l a b
(* E is 0 exactly when all x are equal: when they have one value, and, for a list that begins with [q], when all have that of [q]. *)
let (equal_x_no_line @ total) (l : {l : Line_spec.pair list | Least_laws.proper l}) (v : {v : Frac_spec.frac | Bigint.( < ) 0Z v.Frac_spec.low && Best_line_laws.all_x_are v l}) : {u : unit | Line_spec.e_of (Line_spec.sums_of l) === 0Z} = Best_line_laws.equal_no_line l v
let (no_line_equal_x @ total) (q : Line_spec.pair) (r : {r : Line_spec.pair list | Least_laws.proper (q :: r) && Line_spec.e_of (Line_spec.sums_of (q :: r)) === 0Z}) : {u : unit | Best_line_laws.all_x_are q.Line_spec.x (q :: r)} = Best_line_laws.no_line_equal q r
(* The square lies from 0 to 1. *)
let (square_from_0_to_1 @ total) (l : {l : Line_spec.pair list | not (Line_spec.e_of (Line_spec.sums_of l) === 0Z)}) : {u : unit | let v = Line_spec.square (Line_spec.sums_of l) in Bigint.( <= ) 0Z v.Frac_spec.top && Bigint.( <= ) v.Frac_spec.top v.Frac_spec.low} = Best_line_laws.square_in l

(* {1 A series filled from another one} *)

(* [i] is the number of a date, the first is 0, and [date_part] has its four values in the answer. A date with an own value keeps it. *)
let (own_value_kept @ total) (q : {q : Asked_spec.series | Heart_laws.is_asked (Asked_spec.Series q)})
    (i : {i : Bigint.t | Bigint.( <= ) 0Z i && (let d = Bigint.( + ) q.Asked_spec.first (Bigint.( * ) i q.Asked_spec.step) in Bigint.( <= ) d q.Asked_spec.last && not (Plain_series.none_in (Plain_series.own_values q d)))}) :
    {u : unit | let l = Plain_series.own_values q (Bigint.( + ) q.Asked_spec.first (Bigint.( * ) i q.Asked_spec.step)) in
      Heart_laws.date_part (Heart_laws.reply_to (Asked_spec.Series q)) i === [ Some (Frac_spec.rounded (Plain_middle.centre l) q.Asked_spec.series_scale); Some 0Z; Some 10Z; Some (Plain_middle.size_of l) ]} =
  Heart_laws.replied (Asked_spec.Series q); Heart_laws.own_value_kept q i
(* A filled value is the one of the line, slope x + offset, at the value x of MODIS. The line is that of [least_line] for the pairs [used]. *)
let (filled_on_the_line @ total) (q : {q : Asked_spec.series | Heart_laws.is_asked (Asked_spec.Series q)})
    (i : {i : Bigint.t | Bigint.( <= ) 0Z i && Bigint.( <= ) (Bigint.( + ) q.Asked_spec.first (Bigint.( * ) i q.Asked_spec.step)) q.Asked_spec.last && (match Heart_laws.date_part (Heart_laws.reply_to (Asked_spec.Series q)) i with _ :: Some way :: _ -> way === 1Z | _ -> false)}) :
    {u : unit | let d = Bigint.( + ) q.Asked_spec.first (Bigint.( * ) i q.Asked_spec.step) in let s = Line_spec.sums_of (Plain_series.used q q.Asked_spec.first) in
      Plain_series.none_in (Plain_series.own_values q d) && not (Plain_series.none_in (Plain_series.seen_values q d)) && not (Line_spec.e_of s === 0Z) && Bigint.( <= ) q.Asked_spec.least s.Line_spec.n && Least_laws.proper (Plain_series.used q q.Asked_spec.first)
      && (match Heart_laws.date_part (Heart_laws.reply_to (Asked_spec.Series q)) i with
          | v :: _ -> v === Some (Frac_spec.rounded (Frac_spec.sum_of (Frac_spec.product_of (Line_spec.slope s) (Plain_middle.centre (Plain_series.seen_values q d))) (Line_spec.offset s)) q.Asked_spec.series_scale)
          | _ -> false)} =
  Heart_laws.replied (Asked_spec.Series q); Heart_laws.filled_on_line q i; Heart_laws.line_of_def q; Series_laws.pairs_are q q.Asked_spec.first
(* A date without an own value gives no pair. *)
let (filled_takes_no_part @ total) (q : Asked_spec.series) (d : {d : Bigint.t | Plain_series.none_in (Plain_series.own_values q d)}) : {u : unit | not (Plain_series.is_pair q d)} = Heart_laws.filled_no_part q d
(* Both lists of images in any other order: the same answer, also a refusal. *)
let (any_order_of_images @ total) (q : Asked_spec.series) (shots : {l : Asked_spec.shot list | Any_order_laws.shots_order q.Asked_spec.shots l}) (seens : {l : Asked_spec.seen list | Any_order_laws.seens_order q.Asked_spec.seens l}) :
    {u : unit | Heart_laws.reply_to (Asked_spec.Series q) === Heart_laws.reply_to (Asked_spec.Series { q with Asked_spec.shots; seens })} =
  Heart_laws.replied (Asked_spec.Series q); Heart_laws.replied (Asked_spec.Series { q with Asked_spec.shots; seens }); Any_order_laws.series_any_order q shots seens
(* All values of MODIS times a whole number [k] above 0: the same answer. *)
let (any_unit_of_modis @ total) (k : {k : Bigint.t | Bigint.( < ) 0Z k})
    (q : {q : Asked_spec.series | Heart_laws.is_asked (Asked_spec.Series q) && Heart_laws.is_asked (Asked_spec.Series { q with Asked_spec.seens = Unit_laws.all_times k q.Asked_spec.seens })}) :
    {u : unit | Heart_laws.reply_to (Asked_spec.Series { q with Asked_spec.seens = Unit_laws.all_times k q.Asked_spec.seens }) === Heart_laws.reply_to (Asked_spec.Series q)} =
  let p = { q with Asked_spec.seens = Unit_laws.all_times k q.Asked_spec.seens } in Heart_laws.replied (Asked_spec.Series q); Heart_laws.replied (Asked_spec.Series p); Heart_laws.asked_is (Asked_spec.Series q); Heart_laws.asked_is (Asked_spec.Series p); Unit_laws.series_any_unit k q
(* The square in an answer is from 0 to 1,000,000 millionths. *)
let (square_in_millionths @ total) (q : {q : Asked_spec.series | Heart_laws.is_asked (Asked_spec.Series q)}) :
    {u : unit | match Heart_laws.reply_to (Asked_spec.Series q) with _ :: _ :: _ :: _ :: Some v :: _ -> Bigint.( <= ) 0Z v && Bigint.( <= ) v 1_000_000Z | _ -> true} = Heart_laws.replied (Asked_spec.Series q); Heart_laws.square_of_series q
(* The value of one image, rounded to millionths, is what native/images proves for its question 6. *)
let (as_in_images @ total) (zeroed : bool) (s : Asked_spec.shot) :
    {u : unit | (if Plain_series.no_index zeroed s then None else Some (Frac_spec.rounded (Plain_series.index_of s) { Frac_spec.a = 1_000_000Z; b = 1Z })) === Value_spec.difference (if zeroed then 1Z else 0Z) s.Asked_spec.near s.Asked_spec.red} =
  Heart_laws.as_in_images zeroed s; Series_spec.shot_value_def zeroed s; Plain_series.no_index_def zeroed s; Plain_series.index_of_def s; Frac_spec.whole_def 0Z

(* {1 A profile over rings} *)

(* The smoothed profile is a polynomial p / u of degree at most g, and for every other one, q / w of degree at most g, the sum of the squares of (ring - q(i) / w) is larger, or
   both have the same value at each place [j]. [misfit rings p u 0] is the sum of the squares of (u ring - p(i)). *)
let (best_polynomial @ total) (rings : Bigint.t list) (g : {g : Bigint.t | Bigint.( <= ) 0Z g && Bigint.( < ) g (Curve_spec.long rings)}) (q : {q : Bigint.t list | Bigint.( <= ) (Curve_spec.long q) (Bigint.( + ) g 1Z)}) (w : {w : Bigint.t | Bigint.( < ) 0Z w})
    (j : {j : Bigint.t | Bigint.( <= ) 0Z j && Bigint.( < ) j (Curve_spec.long rings)}) :
    {u : unit | let c = Curve_spec.stage rings (Curve_spec.long rings) g in let p = c.Curve_spec.best in let u_ = c.Curve_spec.under in
      let this = Bigint.( * ) (Bigint.( * ) w w) (Best_laws.misfit rings p u_ 0Z) in let other = Bigint.( * ) (Bigint.( * ) u_ u_) (Best_laws.misfit rings q w 0Z) in
      Plain_curve.is_best rings g p u_ && Bigint.( < ) 0Z u_ && Bigint.( <= ) (Curve_spec.long p) (Bigint.( + ) g 1Z)
      && (Bigint.( < ) this other || (this === other && Bigint.( * ) w (Curve_spec.at p j) === Bigint.( * ) u_ (Curve_spec.at q j)))} =
  let c = Curve_spec.stage rings (Curve_spec.long rings) g in Best_laws.stage_is_best rings g; Best_laws.best_long rings g c.Curve_spec.best c.Curve_spec.under; Best_laws.least_misfit rings g c.Curve_spec.best c.Curve_spec.under q w j
(* What the second statement asks for has one polynomial only: any two that it takes have the same value at each place. *)
let (one_best_polynomial @ total) (rings : Bigint.t list) (g : {g : Bigint.t | Bigint.( <= ) 0Z g}) (p : Bigint.t list) (u_ : {v : Bigint.t | Plain_curve.is_best rings g p v}) (q : Bigint.t list) (w : {w : Bigint.t | Plain_curve.is_best rings g q w})
    (j : {j : Bigint.t | Bigint.( <= ) 0Z j && Bigint.( < ) j (Curve_spec.long rings)}) : {u : unit | Bigint.( * ) w (Curve_spec.at p j) === Bigint.( * ) u_ (Curve_spec.at q j)} = Best_laws.best_alone rings g p u_ q w j
(* Rings that are the values q(i) / w of a polynomial of degree at most g are not changed: u ring = p(i) at each place. *)
let (polynomial_kept @ total) (rings : {l : Bigint.t list | not (l === [])}) (g : {g : Bigint.t | Bigint.( <= ) 0Z g && Bigint.( < ) g (Curve_spec.long rings)}) (q : {q : Bigint.t list | Bigint.( <= ) (Curve_spec.long q) (Bigint.( + ) g 1Z)})
    (w : {w : Bigint.t | Bigint.( < ) 0Z w && Best_laws.follows rings q w 0Z}) : {u : unit | let c = Curve_spec.stage rings (Curve_spec.long rings) g in Best_laws.follows rings c.Curve_spec.best c.Curve_spec.under 0Z} = Heart_laws.profile_kept rings g q w
(* The slope of a piece of four, three and two places is that of the line by least squares for the pairs (0, a), (1, b), (2, c) and (3, d). [is_slope l v]: it is v / 10. *)
let (piece_slopes @ total) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) (d : Bigint.t) :
    {u : unit | let p = Heart_laws.step_pair 0Z a in let q = Heart_laws.step_pair 1Z b in let r = Heart_laws.step_pair 2Z c in let s = Heart_laws.step_pair 3Z d in
      Heart_laws.is_slope [ p; q; r; s ] (Bigint.( - ) (Bigint.( - ) (Bigint.( + ) (Bigint.( * ) 3Z d) c) b) (Bigint.( * ) 3Z a)) && Heart_laws.is_slope [ p; q; r ] (Bigint.( * ) 5Z (Bigint.( - ) c a)) && Heart_laws.is_slope [ p; q ] (Bigint.( * ) 10Z (Bigint.( - ) b a))} =
  Heart_laws.piece_slopes a b c d
(* The same number [c] added to all rings: the same answer. *)
let (any_level @ total) (q : {q : Asked_spec.rings | Heart_laws.is_asked (Asked_spec.Rings q)}) (c : {c : Bigint.t | Heart_laws.is_asked (Asked_spec.Rings { q with Asked_spec.profile = Raised_laws.all_more q.Asked_spec.profile c })}) :
    {u : unit | Heart_laws.reply_to (Asked_spec.Rings { q with Asked_spec.profile = Raised_laws.all_more q.Asked_spec.profile c }) === Heart_laws.reply_to (Asked_spec.Rings q)} =
  let p = { q with Asked_spec.profile = Raised_laws.all_more q.Asked_spec.profile c } in Heart_laws.replied (Asked_spec.Rings q); Heart_laws.replied (Asked_spec.Rings p); Heart_laws.asked_is (Asked_spec.Rings q); Heart_laws.asked_is (Asked_spec.Rings p); Raised_laws.rings_any_level q c
(* The distance, against any start [l] and piece [m] that is looked at: the pieces [k_] to [j_] reach the threshold, give the distance, and those from [l] to [m] do not go before
   them. When there is no distance, those from [l] to [m] do not reach the threshold. *)
let (best_distance @ total) (q : {q : Asked_spec.rings | Heart_laws.is_asked (Asked_spec.Rings q) && not (Plain_rings.one_missing q.Asked_spec.profile)}) (l : {l : Bigint.t | Plain_rings.is_start q.Asked_spec.start l})
    (m : {m : Bigint.t | Bigint.( <= ) l m && Bigint.( <= ) m (Bigint.( - ) (Plain_rings.pieces (Asked_spec.many_rings q.Asked_spec.profile)) 2Z)}) :
    {r : Heart_laws.held | let n = Asked_spec.many_rings q.Asked_spec.profile in let c = Curve_spec.stage (Plain_rings.numbers q.Asked_spec.profile) n (if Bigint.( <= ) n q.Asked_spec.degree then Bigint.( - ) n 1Z else q.Asked_spec.degree) in let p = c.Curve_spec.best in
      let bar = Bigint.( * ) q.Asked_spec.threshold (Bigint.( * ) 10Z c.Curve_spec.under) in let k = r.Heart_laws.pieces_.Rings_laws.k_ in let j = r.Heart_laws.pieces_.Rings_laws.j_ in
      match Heart_laws.reply_to (Asked_spec.Rings q) with
      | [ _; distance; reason; _; _ ] ->
        if r.Heart_laws.found then reason === Some 0Z && Plain_rings.is_start q.Asked_spec.start k && Bigint.( <= ) k j && Bigint.( <= ) j (Bigint.( - ) (Plain_rings.pieces n) 2Z) && Bigint.( <= ) bar (Plain_rings.score_at p n k j)
          && distance === Some (Bigint.( + ) q.Asked_spec.inner (Bigint.( * ) (Bigint.( * ) 3Z q.Asked_spec.width) (Bigint.( + ) j 1Z))) && not (Plain_rings.goes_before (Plain_rings.score_at p n l m) l m (Plain_rings.score_at p n k j) k j)
        else reason === Some 2Z && distance === None && Bigint.( < ) (Plain_rings.score_at p n l m) bar
      | _ -> false} @ ghost = ghost_ (Heart_laws.replied (Asked_spec.Rings q); Rings_laws.fitted_def q; Heart_laws.best_distance q l m)
(* The flag, in both directions. Pieces [k] and [j] are looked at when [k] is one of the first three, [j] lies two to five behind it, and a ring lies behind the one at which piece [j]
   begins. With 1 two such pieces reach the threshold, and with 0 none do: [l] and [m] are any numbers. *)
let (flag_both_ways @ total) (q : {q : Asked_spec.rings | Heart_laws.is_asked (Asked_spec.Rings q) && not (Plain_rings.one_missing q.Asked_spec.profile)}) (l : Bigint.t) (m : Bigint.t) :
    {r : Heart_laws.held | let n = Asked_spec.many_rings q.Asked_spec.profile in let c = Curve_spec.stage (Plain_rings.numbers q.Asked_spec.profile) n (if Bigint.( <= ) n q.Asked_spec.degree then Bigint.( - ) n 1Z else q.Asked_spec.degree) in let p = c.Curve_spec.best in
      let bar = Bigint.( * ) q.Asked_spec.threshold (Bigint.( * ) 10Z c.Curve_spec.under) in let k = r.Heart_laws.pieces_.Rings_laws.k_ in let j = r.Heart_laws.pieces_.Rings_laws.j_ in
      match Heart_laws.reply_to (Asked_spec.Rings q) with
      | [ _; _; _; flag; _ ] ->
        if r.Heart_laws.found then flag === Some 1Z && ((k = 0Z || k = 1Z || k = 2Z) && (Bigint.( - ) j k = 2Z || Bigint.( - ) j k = 3Z || Bigint.( - ) j k = 4Z || Bigint.( - ) j k = 5Z) && Bigint.( < ) (Bigint.( + ) (Bigint.( * ) 3Z j) 1Z) n) && Bigint.( <= ) bar (Plain_rings.score_at p n k j)
        else flag === Some 0Z && (not ((l = 0Z || l = 1Z || l = 2Z) && (Bigint.( - ) m l = 2Z || Bigint.( - ) m l = 3Z || Bigint.( - ) m l = 4Z || Bigint.( - ) m l = 5Z) && Bigint.( < ) (Bigint.( + ) (Bigint.( * ) 3Z m) 1Z) n) || Bigint.( < ) (Plain_rings.score_at p n l m) bar)
      | _ -> false} @ ghost = ghost_ (Heart_laws.replied (Asked_spec.Rings q); Rings_laws.fitted_def q; Heart_laws.looked_at_def (Asked_spec.many_rings q.Asked_spec.profile) l m;
        let r = Heart_laws.flag_both_ways q l m in Heart_laws.looked_at_def (Asked_spec.many_rings q.Asked_spec.profile) r.Heart_laws.pieces_.Rings_laws.k_ r.Heart_laws.pieces_.Rings_laws.j_; r)

(* {1 Two columns} *)

(* The pairs in any other order: the same answer, also a refusal. *)
let (any_order_of_pairs @ total) (q : Asked_spec.cells) (pairs : {l : Asked_spec.cell list | Any_order_laws.cells_order q.Asked_spec.pairs l}) : {u : unit | Heart_laws.reply_to (Asked_spec.Cells q) === Heart_laws.reply_to (Asked_spec.Cells { q with Asked_spec.pairs })} =
  Heart_laws.replied (Asked_spec.Cells q); Heart_laws.replied (Asked_spec.Cells { q with Asked_spec.pairs }); Any_order_laws.cells_any_order q pairs
(* The median [centre] of any list: at most half of the numbers are smaller, and at most half are larger. So it is for the errors, the slopes and all others. *)
let (median_in_the_middle @ total) (l : {l : Frac_spec.frac list | Order_laws.all_up l && not (l === [])}) :
    {u : unit | let k = Plain_middle.size_of l in let m = Plain_middle.centre l in Bigint.( <= ) (Bigint.( * ) 2Z (Heart_laws.many_smaller m l)) k && Bigint.( <= ) (Bigint.( * ) 2Z (Heart_laws.many_larger m l)) k} =
  Middle_laws.centre_is l; Middle_laws.counts_are (Frac_spec.whole 0Z) l; Heart_laws.median_halves l
END
# What each word of the second statement says, by an equation for all its arguments: the limits, the places of the numbers and the order of the refusals are
# here. So a second statement that says less, or another limit, ends the build, also when the definition has the same mistake.
# The words of the laws above that are no part of it have theirs too. Only Bigint is opened, for the signs of arithmetic, and no file of the proof gives another thing one of its names.
cat > build/image_fits/words.ml <<'END'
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
let (first_reason_is @ total) (l : Common_plain.check list) : {ok : unit | Common_plain.first_reason l === (match l with [] -> 0Z | c :: rest -> if c.holds_ then c.code else Common_plain.first_reason rest)} = Common_plain.first_reason_def l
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
let (nearest_is @ total) (a : t) (b : t) : {ok : unit | Cell_spec.nearest a b === ((2Z * a + b) / (2Z * b))} = Cell_spec.nearest_def a b
let (one_if_is @ total) (b : bool) : {ok : unit | Cell_spec.one_if b === (if b then 1Z else 0Z)} = Cell_spec.one_if_def b
let (holds_is @ total) (op : t) (x : t) (y : t) : {ok : unit | Cell_spec.holds op x y === (if op = 1Z then x = y else if op = 2Z then x <> y else if op = 3Z then y < x else if op = 4Z then x < y else if op = 5Z then y <= x else x <= y)} = Cell_spec.holds_def op x y
let (words_is @ total) (l : Word_spec.word list) : {ok : unit | Cell_spec.words l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.words rest)} = Cell_spec.words_def l
let (number_is @ total) (w : Word_spec.word) : {ok : unit | Cell_spec.number w === (match w with Word_spec.Word (Some v) -> v | Word_spec.Word None | Word_spec.Odd -> 0Z)} = Cell_spec.number_def w
let (is_from_to_is @ total) (low : t) (w : Word_spec.word) (high : t) : {ok : unit | Cell_spec.is_from_to low w high === (match w with Word_spec.Word (Some v) -> low <= v && v <= high | Word_spec.Word None | Word_spec.Odd -> false)} = Cell_spec.is_from_to_def low w high
let (refuse_is @ total) (why : t) : {ok : unit | Cell_spec.refuse why === ([ Some why ])} = Cell_spec.refuse_def why
let (known_is @ total) (v : t) : {ok : unit | Cell_spec.known v === ({ Cell_spec.v = Some v; why = 0Z })} = Cell_spec.known_def v
let (missing_is @ total) (why : t) : {ok : unit | Cell_spec.missing why === ({ Cell_spec.v = None; why })} = Cell_spec.missing_def why
let (over_is @ total) (why : t) (v : t) : {ok : unit | Cell_spec.over why v === (if why <> 0Z then Cell_spec.missing why else Cell_spec.known v)} = Cell_spec.over_def why v
let (num_is @ total) (c : Cell_spec.cell) : {ok : unit | Cell_spec.num c === (match c.v with Some v -> v | None -> 0Z)} = Cell_spec.num_def c
let (cell_of_is @ total) (v : Word_spec.word) (r : Word_spec.word) : {ok : unit | Cell_spec.cell_of v r === (match v, r with Word_spec.Word v, Word_spec.Word (Some why) -> { Cell_spec.v; why } | _ -> { Cell_spec.v = None; why = -1Z })} = Cell_spec.cell_of_def v r
let (cells_of_is @ total) (l : Word_spec.word list) : {ok : unit | Cell_spec.cells_of l === (match l with v :: r :: rest -> Cell_spec.cell_of v r :: Cell_spec.cells_of rest | _ -> [])} = Cell_spec.cells_of_def l
let (is_cell_is @ total) (low : t) (high : t) (c : Cell_spec.cell) : {ok : unit | Cell_spec.is_cell low high c === (0Z <= c.why && c.why <= 5Z && (match c.v with None -> c.why <> 0Z | Some v -> c.why = 0Z && low <= v && v <= high))} = Cell_spec.is_cell_def low high c
let (are_cells_is @ total) (low : t) (high : t) (l : Cell_spec.cell list) : {ok : unit | Cell_spec.are_cells low high l === (match l with [] -> true | c :: rest -> Cell_spec.is_cell low high c && Cell_spec.are_cells low high rest)} = Cell_spec.are_cells_def low high l
let (count_is @ total) (l : Cell_spec.cell list) : {ok : unit | Cell_spec.count l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.count rest)} = Cell_spec.count_def l
let (knowns_is @ total) (l : Cell_spec.cell list) : {ok : unit | Cell_spec.knowns l === (match l with [] -> 0Z | c :: rest -> Cell_spec.one_if (c.why = 0Z) + Cell_spec.knowns rest)} = Cell_spec.knowns_def l
let (first_cells_is @ total) (n : t) (l : Cell_spec.cell list) : {ok : unit | Cell_spec.first_cells n l === (if n <= 0Z then [] else match l with [] -> [] | c :: rest -> c :: Cell_spec.first_cells (n - 1Z) rest)} = Cell_spec.first_cells_def n l
let (cells_behind_is @ total) (n : t) (l : Cell_spec.cell list) : {ok : unit | Cell_spec.cells_behind n l === (if n <= 0Z then l else match l with [] -> [] | _ :: rest -> Cell_spec.cells_behind (n - 1Z) rest)} = Cell_spec.cells_behind_def n l
let (first_missing_is @ total) (l : Cell_spec.cell list) : {ok : unit | Cell_spec.first_missing l === (match l with [] -> 0Z | c :: rest -> if c.why <> 0Z then c.why else Cell_spec.first_missing rest)} = Cell_spec.first_missing_def l
let (sum_is @ total) (l : Cell_spec.cell list) : {ok : unit | Cell_spec.sum l === (match l with [] -> 0Z | c :: rest -> Cell_spec.num c + Cell_spec.sum rest)} = Cell_spec.sum_def l
let (figure_is @ total) (cells : Cell_spec.cell list) (answer : bool) (v : t) : {ok : unit | Cell_spec.figure cells answer v === (let why = Cell_spec.first_missing cells in Cell_spec.over (if why <> 0Z then why else if answer then 0Z else 5Z) v)} = Cell_spec.figure_def cells answer v
let (gap_reason_is @ total) (gaps : t) (l : Cell_spec.cell list) : {ok : unit | Cell_spec.gap_reason gaps l === (match l with [] -> 5Z | _ :: _ -> let why = Cell_spec.first_missing l in if why <> 0Z && gaps = 1Z && Cell_spec.knowns l <> 0Z then 0Z else why)} = Cell_spec.gap_reason_def gaps l
let (put_is @ total) (f : Cell_spec.cell) (rest : t option list) : {ok : unit | Cell_spec.put f rest === (f.v :: Some f.why :: rest)} = Cell_spec.put_def f rest
let (from_to_is @ total) (low : t) (v : t) (high : t) : {ok : unit | Window_spec.from_to low v high === (low <= v && v <= high)} = Window_spec.from_to_def low v high
let (is_day_is @ total) (d : t) : {ok : unit | Window_spec.is_day d === (Window_spec.from_to 0Z d 84_005Z)} = Window_spec.is_day_def d
let (is_time_is @ total) (t : t) : {ok : unit | Window_spec.is_time t === (Window_spec.from_to 0Z t 10_000_000_000_000Z)} = Window_spec.is_time_def t
let (is_zone_is @ total) (z : t) : {ok : unit | Window_spec.is_zone z === (Window_spec.from_to (-720Z) z 840Z)} = Window_spec.is_zone_def z
let (is_factor_is @ total) (a : t) : {ok : unit | Window_spec.is_factor a === (Window_spec.from_to 1Z a 100_000Z)} = Window_spec.is_factor_def a
let (is_leap_is @ total) (y : t) : {ok : unit | Window_spec.is_leap y === ((y mod 4Z = 0Z && y mod 100Z <> 0Z) || y mod 400Z = 0Z)} = Window_spec.is_leap_def y
let (year_start_is @ total) (y : t) : {ok : unit | Window_spec.year_start y === (365Z * (y - 1_970Z) + ((y - 1Z) / 4Z - 492Z) - ((y - 1Z) / 100Z - 19Z) + ((y - 1Z) / 400Z - 4Z))} = Window_spec.year_start_def y
let (days_before_is @ total) (y : t) (m : t) : {ok : unit | Window_spec.days_before y m === (let e = if Window_spec.is_leap y then 1Z else 0Z in
    if m <= 1Z then 0Z else if m = 2Z then 31Z else if m = 3Z then 59Z + e else if m = 4Z then 90Z + e else if m = 5Z then 120Z + e else if m = 6Z then 151Z + e else if m = 7Z then 181Z + e
    else if m = 8Z then 212Z + e else if m = 9Z then 243Z + e else if m = 10Z then 273Z + e else if m = 11Z then 304Z + e else 334Z + e)} = Window_spec.days_before_def y m
let (count_of_is @ total) (y : t) (m : t) : {ok : unit | Window_spec.count_of y m === (12Z * y + m - 1Z)} = Window_spec.count_of_def y m
let (month_start_is @ total) (k : t) : {ok : unit | Window_spec.month_start k === (Window_spec.year_start (k / 12Z) + Window_spec.days_before (k / 12Z) (k mod 12Z + 1Z))} = Window_spec.month_start_def k
let (is_window_is @ total) (w : Window_spec.window) : {ok : unit | Window_spec.is_window w === (Window_spec.is_day w.from && Window_spec.is_day w.behind && w.from <= w.behind)} = Window_spec.is_window_def w
let (is_in_is @ total) (zone : t) (w : Window_spec.window) (t : t) : {ok : unit | Window_spec.is_in zone w t === (w.from * 86_400_000Z - zone * 60_000Z <= t && t < w.behind * 86_400_000Z - zone * 60_000Z)} = Window_spec.is_in_def zone w t
let (month_window_is @ total) (k : t) (l : t) : {ok : unit | Window_spec.month_window k l === ({ Window_spec.from = Window_spec.month_start k; behind = Window_spec.month_start l })} = Window_spec.month_window_def k l
let (months_from_is @ total) (k : t) (n : t) : {ok : unit | Window_spec.months_from k n === (if n <= 0Z then [] else Window_spec.month_window k (k + 1Z) :: Window_spec.months_from (k + 1Z) (n - 1Z))} = Window_spec.months_from_def k n
let (year_window_is @ total) (y : t) : {ok : unit | Window_spec.year_window y === (Window_spec.month_window (Window_spec.count_of y 7Z) (Window_spec.count_of (y + 1Z) 7Z))} = Window_spec.year_window_def y
let (steps_from_is @ total) (s : Window_spec.steps) (at : t) : {ok : unit | Window_spec.steps_from s at === (if s.last < at || s.step <= 0Z then []
    else
    let stop = at + s.length in let later = Window_spec.steps_from s (at + s.step) in
    if s.how = 2Z && s.last < stop then later else { Window_spec.from = at; behind = (if s.how = 0Z && s.last < stop then s.last else stop) } :: later)} = Window_spec.steps_from_def s at
let (windows_of_is @ total) (x : Window_spec.ways) : {ok : unit | Window_spec.windows_of x === (match x with Window_spec.One w -> [ w ] | Window_spec.Months (y, m, n) -> Window_spec.months_from (Window_spec.count_of y m) n | Window_spec.Year y -> [ Window_spec.year_window y ] | Window_spec.Steps s -> Window_spec.steps_from s s.first)} = Window_spec.windows_of_def x
let (begun_is @ total) (s : Window_spec.steps) : {ok : unit | Window_spec.begun s === ((s.last - s.first) / s.step + 1Z)} = Window_spec.begun_def s
let (bad_ways_is @ total) (x : Window_spec.ways) : {ok : unit | Window_spec.bad_ways x === (match x with
    | Window_spec.One w -> not (Window_spec.is_window w)
    | Window_spec.Months (y, m, n) -> not (Window_spec.from_to 1_970Z y 2_199Z && Window_spec.from_to 1Z m 12Z) || (1Z <= n && 84_005Z < Window_spec.month_start (Window_spec.count_of y m + n))
    | Window_spec.Year y -> not (Window_spec.from_to 1_970Z y 2_199Z) || 84_005Z < (Window_spec.year_window y).behind
    | Window_spec.Steps s ->
    not (Window_spec.is_window { Window_spec.from = s.first; behind = s.last } && Window_spec.from_to 1Z s.step 366Z && Window_spec.from_to 1Z s.length 366Z)
    || (s.how = 1Z && 84_005Z < s.first + (Window_spec.begun s - 1Z) * s.step + s.length))} = Window_spec.bad_ways_def x
let (bad_number_is @ total) (x : Window_spec.ways) : {ok : unit | Window_spec.bad_number x === (match x with Window_spec.One _ | Window_spec.Year _ -> false | Window_spec.Months (_, _, n) -> not (Window_spec.from_to 1Z n 1_000Z) | Window_spec.Steps s -> not (Window_spec.from_to 1Z (Window_spec.begun s) 1_000Z))} = Window_spec.bad_number_def x
let (way_of_is @ total) (way : t) (p : t) (q : t) (r : t) (s : t) (how : t) : {ok : unit | Window_spec.way_of way p q r s how === (if way = 0Z && r = 0Z && s = 0Z && how = 0Z then Some (Window_spec.One { Window_spec.from = p; behind = q })
    else if way = 1Z && s = 0Z && how = 0Z then Some (Window_spec.Months (p, q, r))
    else if way = 2Z && q = 0Z && r = 0Z && s = 0Z && how = 0Z then Some (Window_spec.Year p)
    else if way = 3Z && Window_spec.from_to 0Z how 2Z then Some (Window_spec.Steps { Window_spec.first = p; last = q; step = r; length = s; how })
    else None)} = Window_spec.way_of_def way p q r s how
let (amount_of_is @ total) (l : Window_spec.window list) : {ok : unit | Window_spec.amount_of l === (match l with [] -> 0Z | _ :: rest -> 1Z + Window_spec.amount_of rest)} = Window_spec.amount_of_def l
let (days_of_is @ total) (l : Window_spec.window list) : {ok : unit | Window_spec.days_of l === (match l with [] -> [] | w :: rest -> Some w.from :: Some w.behind :: Window_spec.days_of rest)} = Window_spec.days_of_def l
let (windows_reply_is @ total) (l : Word_spec.word list) : {ok : unit | Window_spec.windows_reply l === (match l with
    | [ _; Word_spec.Word (Some way); Word_spec.Word (Some p); Word_spec.Word (Some q); Word_spec.Word (Some r); Word_spec.Word (Some s); Word_spec.Word (Some how); Word_spec.Word (Some zone) ] ->
    (match Window_spec.way_of way p q r s how with
    | None -> Cell_spec.refuse 2Z
    | Some x -> if Window_spec.bad_ways x then Cell_spec.refuse 11Z else if not (Window_spec.is_zone zone) then Cell_spec.refuse 12Z else if Window_spec.bad_number x then Cell_spec.refuse 13Z else let w = Window_spec.windows_of x in Some 0Z :: Some (Window_spec.amount_of w) :: Window_spec.days_of w)
    | _ -> Cell_spec.refuse 2Z)} = Window_spec.windows_reply_def l
let (are_images_is @ total) (l : Word_spec.word list) : {ok : unit | Window_spec.are_images l === (match l with [] -> true | Word_spec.Word (Some _) :: Word_spec.Word _ :: rest -> Window_spec.are_images rest | _ -> false)} = Window_spec.are_images_def l
let (images_of_is @ total) (l : Word_spec.word list) : {ok : unit | Window_spec.images_of l === (match l with Word_spec.Word (Some time) :: Word_spec.Word value :: rest -> { Window_spec.time; value } :: Window_spec.images_of rest | _ -> [])} = Window_spec.images_of_def l
let (are_times_is @ total) (l : Window_spec.image list) : {ok : unit | Window_spec.are_times l === (match l with [] -> true | x :: rest -> Window_spec.is_time x.time && Window_spec.are_times rest)} = Window_spec.are_times_def l
let (inside_is @ total) (zone : t) (w : Window_spec.window) (l : Window_spec.image list) : {ok : unit | Window_spec.inside zone w l === (match l with [] -> [] | x :: rest -> if Window_spec.is_in zone w x.time then x :: Window_spec.inside zone w rest else Window_spec.inside zone w rest)} = Window_spec.inside_def zone w l
let (many_is @ total) (l : Window_spec.image list) : {ok : unit | Window_spec.many l === (match l with [] -> 0Z | _ :: rest -> 1Z + Window_spec.many rest)} = Window_spec.many_def l
let (images_put_is @ total) (l : Window_spec.image list) : {ok : unit | Window_spec.images_put l === (match l with [] -> [] | x :: rest -> Some x.time :: x.value :: Window_spec.images_put rest)} = Window_spec.images_put_def l
let (images_reply_is @ total) (l : Word_spec.word list) : {ok : unit | Window_spec.images_reply l === (match l with
    | _ :: Word_spec.Word (Some from) :: Word_spec.Word (Some behind) :: Word_spec.Word (Some zone) :: Word_spec.Word (Some n) :: rest ->
    let w = { Window_spec.from; behind } in let images = Window_spec.images_of rest in
    if not (Window_spec.are_images rest && Window_spec.many images = n) then Cell_spec.refuse 2Z
    else if not (Window_spec.is_window w) then Cell_spec.refuse 11Z
    else if not (Window_spec.is_zone zone) then Cell_spec.refuse 12Z
    else if not (n <= 100_000Z) then Cell_spec.refuse 13Z
    else if not (Window_spec.are_times images) then Cell_spec.refuse 14Z
    else let found = Window_spec.inside zone w images in Some 0Z :: Some (Window_spec.many found) :: Window_spec.images_put found
    | _ -> Cell_spec.refuse 2Z)} = Window_spec.images_reply_def l
let (whole_is @ total) (v : t) : {ok : unit | Frac_spec.whole v === ({ Frac_spec.top = v; low = 1Z })} = Frac_spec.whole_def v
let (sum_of_is @ total) (x : Frac_spec.frac) (y : Frac_spec.frac) : {ok : unit | Frac_spec.sum_of x y === ({ Frac_spec.top = x.top * y.low + y.top * x.low; low = x.low * y.low })} = Frac_spec.sum_of_def x y
let (product_of_is @ total) (x : Frac_spec.frac) (y : Frac_spec.frac) : {ok : unit | Frac_spec.product_of x y === ({ Frac_spec.top = x.top * y.top; low = x.low * y.low })} = Frac_spec.product_of_def x y
let (mean_of_is @ total) (x : Frac_spec.frac) (y : Frac_spec.frac) : {ok : unit | Frac_spec.mean_of x y === ({ Frac_spec.top = x.top * y.low + y.top * x.low; low = 2Z * (x.low * y.low) })} = Frac_spec.mean_of_def x y
let (rounded_is @ total) (v : Frac_spec.frac) (s : Frac_spec.scale) : {ok : unit | Frac_spec.rounded v s === (Cell_spec.nearest (v.top * s.a) (v.low * s.b))} = Frac_spec.rounded_def v s
let (before_is @ total) (x : Frac_spec.frac) (y : Frac_spec.frac) : {ok : unit | Frac_spec.before x y === (let u = x.top * y.low in let v = y.top * x.low in u < v || (u = v && x.low < y.low))} = Frac_spec.before_def x y
let (put_in_is @ total) (v : Frac_spec.frac) (l : Frac_spec.frac list) : {ok : unit | Frac_spec.put_in v l === (match l with [] -> [ v ] | w :: r -> if Frac_spec.before w v then w :: Frac_spec.put_in v r else v :: l)} = Frac_spec.put_in_def v l
let (in_order_is @ total) (l : Frac_spec.frac list) : {ok : unit | Frac_spec.in_order l === (match l with [] -> [] | v :: r -> Frac_spec.put_in v (Frac_spec.in_order r))} = Frac_spec.in_order_def l
let (frac_spec_many_is @ total) (l : Frac_spec.frac list) : {ok : unit | Frac_spec.many l === (match l with [] -> 0Z | _ :: r -> 1Z + Frac_spec.many r)} = Frac_spec.many_def l
let (frac_spec_number_is @ total) (l : Frac_spec.frac list) (j : t) : {ok : unit | Frac_spec.number l j === (match l with [] -> { Frac_spec.top = 0Z; low = 1Z } | v :: r -> if j <= 1Z then v else Frac_spec.number r (j - 1Z))} = Frac_spec.number_def l j
let (middle_in_is @ total) (s : Frac_spec.frac list) (k : t) : {ok : unit | Frac_spec.middle_in s k === (let h = k / 2Z in if k mod 2Z = 1Z then Frac_spec.number s (h + 1Z) else Frac_spec.mean_of (Frac_spec.number s h) (Frac_spec.number s (h + 1Z)))} = Frac_spec.middle_in_def s k
let (middle_is @ total) (l : Frac_spec.frac list) : {ok : unit | Frac_spec.middle l === (Frac_spec.middle_in (Frac_spec.in_order l) (Frac_spec.many l))} = Frac_spec.middle_def l
let (highest_in_is @ total) (s : Frac_spec.frac list) (k : t) : {ok : unit | Frac_spec.highest_in s k === (Frac_spec.number s k)} = Frac_spec.highest_in_def s k
let (no_sums_is @ total) (u : unit) : {ok : unit | Line_spec.no_sums () === ({ Line_spec.n = 0Z; x_low = 1Z; y_low = 1Z; sx = 0Z; sy = 0Z; sxx = 0Z; sxy = 0Z; syy = 0Z })} = Line_spec.no_sums_def ()
let (with_pair_is @ total) (p : Line_spec.pair) (s : Line_spec.sums) : {ok : unit | Line_spec.with_pair p s === (let c = p.x.low in let d = p.y.low in let x = p.x.top * s.x_low in let y = p.y.top * s.y_low in
    { Line_spec.n = 1Z + s.n; x_low = c * s.x_low; y_low = d * s.y_low; sx = x + c * s.sx; sy = y + d * s.sy; sxx = x * x + c * c * s.sxx; sxy = x * y + c * d * s.sxy; syy = y * y + d * d * s.syy })} = Line_spec.with_pair_def p s
let (sums_of_is @ total) (l : Line_spec.pair list) : {ok : unit | Line_spec.sums_of l === (match l with [] -> Line_spec.no_sums () | p :: r -> Line_spec.with_pair p (Line_spec.sums_of r))} = Line_spec.sums_of_def l
let (e_of_is @ total) (s : Line_spec.sums) : {ok : unit | Line_spec.e_of s === (s.n * s.sxx - s.sx * s.sx)} = Line_spec.e_of_def s
let (c_of_is @ total) (s : Line_spec.sums) : {ok : unit | Line_spec.c_of s === (s.n * s.sxy - s.sx * s.sy)} = Line_spec.c_of_def s
let (f_of_is @ total) (s : Line_spec.sums) : {ok : unit | Line_spec.f_of s === (s.n * s.syy - s.sy * s.sy)} = Line_spec.f_of_def s
let (slope_is @ total) (s : Line_spec.sums) : {ok : unit | Line_spec.slope s === ({ Frac_spec.top = Line_spec.c_of s * s.x_low; low = Line_spec.e_of s * s.y_low })} = Line_spec.slope_def s
let (offset_is @ total) (s : Line_spec.sums) : {ok : unit | Line_spec.offset s === ({ Frac_spec.top = s.sy * Line_spec.e_of s - Line_spec.c_of s * s.sx; low = s.n * (Line_spec.e_of s * s.y_low) })} = Line_spec.offset_def s
let (square_is @ total) (s : Line_spec.sums) : {ok : unit | Line_spec.square s === ({ Frac_spec.top = Line_spec.c_of s * Line_spec.c_of s; low = Line_spec.e_of s * Line_spec.f_of s })} = Line_spec.square_def s
let (on_line_is @ total) (s : Line_spec.sums) (x : Frac_spec.frac) : {ok : unit | Line_spec.on_line s x === (Frac_spec.sum_of (Frac_spec.product_of (Line_spec.slope s) x) (Line_spec.offset s))} = Line_spec.on_line_def s x
let (flag_word_is @ total) (b : bool) : {ok : unit | Asked_spec.flag_word b === (Word_spec.Word (Some (if b then 1Z else 0Z)))} = Asked_spec.flag_word_def b
let (start_word_is @ total) (k : Asked_spec.start) : {ok : unit | Asked_spec.start_word k === (Word_spec.Word (Some (match k with Asked_spec.First -> 0Z | Asked_spec.Third -> 1Z | Asked_spec.Best -> 2Z)))} = Asked_spec.start_word_def k
let (many_shots_is @ total) (l : Asked_spec.shot list) : {ok : unit | Asked_spec.many_shots l === (match l with [] -> 0Z | _ :: r -> 1Z + Asked_spec.many_shots r)} = Asked_spec.many_shots_def l
let (many_seens_is @ total) (l : Asked_spec.seen list) : {ok : unit | Asked_spec.many_seens l === (match l with [] -> 0Z | _ :: r -> 1Z + Asked_spec.many_seens r)} = Asked_spec.many_seens_def l
let (many_rings_is @ total) (l : t option list) : {ok : unit | Asked_spec.many_rings l === (match l with [] -> 0Z | _ :: r -> 1Z + Asked_spec.many_rings r)} = Asked_spec.many_rings_def l
let (many_cells_is @ total) (l : Asked_spec.cell list) : {ok : unit | Asked_spec.many_cells l === (match l with [] -> 0Z | _ :: r -> 1Z + Asked_spec.many_cells r)} = Asked_spec.many_cells_def l
let (put_shots_is @ total) (n : Asked_spec.shot list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_shots n l === (match n with [] -> l | s :: r -> Word_spec.Word (Some s.time) :: Word_spec.Word s.near :: Word_spec.Word s.red :: Asked_spec.put_shots r l)} = Asked_spec.put_shots_def n l
let (put_seens_is @ total) (n : Asked_spec.seen list) (l : Word_spec.word list) : {ok : unit | Asked_spec.put_seens n l === (match n with [] -> l | s :: r -> Word_spec.Word (Some s.taken) :: Word_spec.Word s.green :: Word_spec.Word s.quality :: Asked_spec.put_seens r l)} = Asked_spec.put_seens_def n l
let (put_rings_is @ total) (n : t option list) : {ok : unit | Asked_spec.put_rings n === (match n with [] -> [] | v :: r -> Word_spec.Word v :: Asked_spec.put_rings r)} = Asked_spec.put_rings_def n
let (put_cells_is @ total) (n : Asked_spec.cell list) : {ok : unit | Asked_spec.put_cells n === (match n with [] -> [] | c :: r -> Word_spec.Word (Some c.actual) :: Word_spec.Word (Some c.predicted) :: Asked_spec.put_cells r)} = Asked_spec.put_cells_def n
let (written_series_is @ total) (q : Asked_spec.series) : {ok : unit | Asked_spec.written_series q === (Word_spec.Word (Some 1Z) :: Word_spec.Word (Some q.first) :: Word_spec.Word (Some q.last) :: Word_spec.Word (Some q.step) :: Word_spec.Word (Some q.length) :: Asked_spec.flag_word q.cut :: Word_spec.Word (Some q.ahead) :: Word_spec.Word (Some q.behind) :: Asked_spec.flag_word q.worst :: Word_spec.Word (Some q.fit_to) :: Word_spec.Word (Some q.least)
    :: Asked_spec.flag_word q.zeroed :: Word_spec.Word (Some q.series_scale.a) :: Word_spec.Word (Some q.series_scale.b) :: Word_spec.Word (Some (Asked_spec.many_shots q.shots)) :: Word_spec.Word (Some (Asked_spec.many_seens q.seens)) :: Asked_spec.put_shots q.shots (Asked_spec.put_seens q.seens []))} = Asked_spec.written_series_def q
let (written_rings_is @ total) (q : Asked_spec.rings) : {ok : unit | Asked_spec.written_rings q === (Word_spec.Word (Some 2Z) :: Word_spec.Word (Some q.threshold) :: Word_spec.Word (Some q.degree) :: Asked_spec.start_word q.start :: Word_spec.Word (Some q.inner) :: Word_spec.Word (Some q.width) :: Word_spec.Word (Some q.rings_scale.a) :: Word_spec.Word (Some q.rings_scale.b) :: Word_spec.Word (Some (Asked_spec.many_rings q.profile)) :: Asked_spec.put_rings q.profile)} = Asked_spec.written_rings_def q
let (written_cells_is @ total) (q : Asked_spec.cells) : {ok : unit | Asked_spec.written_cells q === (Word_spec.Word (Some 3Z) :: Word_spec.Word (Some q.whole_cell) :: Word_spec.Word (Some q.at_least) :: Word_spec.Word (Some q.ratio.a) :: Word_spec.Word (Some q.ratio.b) :: Word_spec.Word (Some q.area.a) :: Word_spec.Word (Some q.area.b) :: Word_spec.Word (Some (Asked_spec.many_cells q.pairs)) :: Asked_spec.put_cells q.pairs)} = Asked_spec.written_cells_def q
let (written_is @ total) (n : Asked_spec.question) : {ok : unit | Asked_spec.written n === (match n with Asked_spec.Series q -> Asked_spec.written_series q | Asked_spec.Rings q -> Asked_spec.written_rings q | Asked_spec.Cells q -> Asked_spec.written_cells q)} = Asked_spec.written_def n
let (flag_in_is @ total) (w : Word_spec.word) : {ok : unit | Asked_spec.flag_in w === (match w with Word_spec.Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None)} = Asked_spec.flag_in_def w
let (start_in_is @ total) (w : Word_spec.word) : {ok : unit | Asked_spec.start_in w === (match w with Word_spec.Word (Some v) -> if v = 0Z then Some Asked_spec.First else if v = 1Z then Some Asked_spec.Third else if v = 2Z then Some Asked_spec.Best else None | _ -> None)} = Asked_spec.start_in_def w
let (take_shots_is @ total) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_shots n l === (if n = 0Z then Some { Asked_spec.shots_ = []; behind_shots = l }
    else match l with
    | Word_spec.Word (Some time) :: Word_spec.Word near :: Word_spec.Word red :: r -> (match Asked_spec.take_shots (n - 1Z) r with Some g -> Some { Asked_spec.shots_ = { Asked_spec.time; near; red } :: g.shots_; behind_shots = g.behind_shots } | None -> None)
    | _ -> None)} = Asked_spec.take_shots_def n l
let (take_seens_is @ total) (n : t) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_seens n l === (if n = 0Z then Some { Asked_spec.seens_ = []; behind_seens = l }
    else match l with
    | Word_spec.Word (Some taken) :: Word_spec.Word green :: Word_spec.Word quality :: r -> (match Asked_spec.take_seens (n - 1Z) r with Some g -> Some { Asked_spec.seens_ = { Asked_spec.taken; green; quality } :: g.seens_; behind_seens = g.behind_seens } | None -> None)
    | _ -> None)} = Asked_spec.take_seens_def n l
let (take_rings_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_rings l === (match l with [] -> Some [] | Word_spec.Word v :: r -> (match Asked_spec.take_rings r with Some g -> Some (v :: g) | None -> None) | Word_spec.Odd :: _ -> None)} = Asked_spec.take_rings_def l
let (take_cells_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.take_cells l === (match l with [] -> Some [] | Word_spec.Word (Some actual) :: Word_spec.Word (Some predicted) :: r -> (match Asked_spec.take_cells r with Some g -> Some ({ Asked_spec.actual; predicted } :: g) | None -> None) | _ -> None)} = Asked_spec.take_cells_def l
let (reading_series_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.reading_series l === (match l with
    | Word_spec.Word (Some first) :: Word_spec.Word (Some last) :: Word_spec.Word (Some step) :: Word_spec.Word (Some length) :: c :: Word_spec.Word (Some ahead) :: Word_spec.Word (Some behind) :: w :: Word_spec.Word (Some fit_to) :: Word_spec.Word (Some least) :: z :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: Word_spec.Word (Some n) :: Word_spec.Word (Some m) :: r ->
    (match Asked_spec.flag_in c, Asked_spec.flag_in w, Asked_spec.flag_in z with
    | Some cut, Some worst, Some zeroed ->
    (match Asked_spec.take_shots n r with
    | Some g -> (match Asked_spec.take_seens m g.behind_shots with
    | Some h -> (match h.behind_seens with
    | [] -> Some (Asked_spec.Series { Asked_spec.first; last; step; length; cut; ahead; behind; worst; fit_to; least; zeroed; series_scale = { Frac_spec.a; b }; shots = g.shots_; seens = h.seens_ })
    | _ :: _ -> None)
    | None -> None)
    | None -> None)
    | _ -> None)
    | _ -> None)} = Asked_spec.reading_series_def l
let (reading_rings_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.reading_rings l === (match l with
    | Word_spec.Word (Some threshold) :: Word_spec.Word (Some degree) :: s :: Word_spec.Word (Some inner) :: Word_spec.Word (Some width) :: Word_spec.Word (Some a) :: Word_spec.Word (Some b) :: Word_spec.Word (Some n) :: r ->
    (match Asked_spec.start_in s, Asked_spec.take_rings r with
    | Some start, Some profile -> if Asked_spec.many_rings profile = n then Some (Asked_spec.Rings { Asked_spec.threshold; degree; start; inner; width; rings_scale = { Frac_spec.a; b }; profile }) else None
    | _ -> None)
    | _ -> None)} = Asked_spec.reading_rings_def l
let (reading_cells_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.reading_cells l === (match l with
    | Word_spec.Word (Some whole_cell) :: Word_spec.Word (Some at_least) :: Word_spec.Word (Some ra) :: Word_spec.Word (Some rb) :: Word_spec.Word (Some aa) :: Word_spec.Word (Some ab) :: Word_spec.Word (Some n) :: r ->
    (match Asked_spec.take_cells r with
    | Some pairs -> if Asked_spec.many_cells pairs = n then Some (Asked_spec.Cells { Asked_spec.whole_cell; at_least; ratio = { Frac_spec.a = ra; b = rb }; area = { Frac_spec.a = aa; b = ab }; pairs }) else None
    | None -> None)
    | _ -> None)} = Asked_spec.reading_cells_def l
let (reading_is @ total) (l : Word_spec.word list) : {ok : unit | Asked_spec.reading l === (match l with Word_spec.Word (Some k) :: r -> if k = 1Z then Asked_spec.reading_series r else if k = 2Z then Asked_spec.reading_rings r else if k = 3Z then Asked_spec.reading_cells r else None | _ -> None)} = Asked_spec.reading_def l
let (at_is @ total) (p : t list) (i : t) : {ok : unit | Curve_spec.at p i === (match p with [] -> 0Z | c :: r -> c + i * Curve_spec.at r i)} = Curve_spec.at_def p i
let (long_is @ total) (p : t list) : {ok : unit | Curve_spec.long p === (match p with [] -> 0Z | _ :: r -> 1Z + Curve_spec.long r)} = Curve_spec.long_def p
let (added_is @ total) (p : t list) (q : t list) : {ok : unit | Curve_spec.added p q === (match p with [] -> q | c :: r -> (match q with [] -> p | d :: s -> c + d :: Curve_spec.added r s))} = Curve_spec.added_def p q
let (times_is @ total) (v : t) (p : t list) : {ok : unit | Curve_spec.times v p === (match p with [] -> [] | c :: r -> v * c :: Curve_spec.times v r)} = Curve_spec.times_def v p
let (products_is @ total) (p : t list) (q : t list) (i : t) (n : t) : {ok : unit | Curve_spec.products p q i n === (if n <= i then 0Z else Curve_spec.at p i * Curve_spec.at q i + Curve_spec.products p q (i + 1Z) n)} = Curve_spec.products_def p q i n
let (along_is @ total) (rings : t list) (p : t list) (i : t) : {ok : unit | Curve_spec.along rings p i === (match rings with [] -> 0Z | v :: r -> v * Curve_spec.at p i + Curve_spec.along r p (i + 1Z))} = Curve_spec.along_def rings p i
let (size_of_is @ total) (v : t) : {ok : unit | Curve_spec.size_of v === (if v < 0Z then 0Z - v else v)} = Curve_spec.size_of_def v
let (divisor_is @ total) (a : t) (b : t) : {ok : unit | Curve_spec.divisor a b === (if b <= 0Z then a else Curve_spec.divisor b (a mod b))} = Curve_spec.divisor_def a b
let (divisor_of_is @ total) (p : t list) : {ok : unit | Curve_spec.divisor_of p === (match p with [] -> 0Z | c :: r -> Curve_spec.divisor (Curve_spec.divisor_of r) (Curve_spec.size_of c))} = Curve_spec.divisor_of_def p
let (divides_is @ total) (v : t) (p : t list) : {ok : unit | Curve_spec.divides v p === (match p with [] -> true | c :: r -> c mod v = 0Z && Curve_spec.divides v r)} = Curve_spec.divides_def v p
let (divided_is @ total) (v : t) (p : t list) : {ok : unit | Curve_spec.divided v p === (match p with [] -> [] | c :: r -> c / v :: Curve_spec.divided v r)} = Curve_spec.divided_def v p
let (lighter_is @ total) (p : t list) : {ok : unit | Curve_spec.lighter p === (let v = Curve_spec.divisor_of p in if 1Z < v && Curve_spec.divides v p then Curve_spec.divided v p else p)} = Curve_spec.lighter_def p
let (following_is @ total) (s : Curve_spec.stage) (n : t) : {ok : unit | Curve_spec.following s n === (let m = Curve_spec.products (0Z :: s.now) s.now 0Z n in let k = Curve_spec.products (0Z :: s.now) s.was 0Z n in
    Curve_spec.added (Curve_spec.times (s.now_size * s.was_size) (0Z :: s.now)) (Curve_spec.added (Curve_spec.times (0Z - m * s.was_size) s.now) (Curve_spec.times (0Z - k * s.now_size) s.was)))} = Curve_spec.following_def s n
let (first_stage_is @ total) (rings : t list) (n : t) : {ok : unit | Curve_spec.first_stage rings n === (let one = [ 1Z ] in let size = Curve_spec.products one one 0Z n in { Curve_spec.now = one; now_size = size; was = []; was_size = 1Z; best = [ Curve_spec.along rings one 0Z ]; under = size })} = Curve_spec.first_stage_def rings n
let (stage_is @ total) (rings : t list) (n : t) (k : t) : {ok : unit | Curve_spec.stage rings n k === (if k <= 0Z then Curve_spec.first_stage rings n
    else
    let s = Curve_spec.stage rings n (k - 1Z) in let b = Curve_spec.lighter (Curve_spec.following s n) in let size = Curve_spec.products b b 0Z n in let w = Curve_spec.along rings b 0Z in
    { Curve_spec.now = b; now_size = size; was = s.now; was_size = s.now_size; best = Curve_spec.added (Curve_spec.times size s.best) (Curve_spec.times (w * s.under) b); under = s.under * size })} = Curve_spec.stage_def rings n k
let (shot_value_is @ total) (zeroed : bool) (s : Asked_spec.shot) : {ok : unit | Series_spec.shot_value zeroed s === (match s.near, s.red with
    | Some p, Some q -> if p < 0Z || q < 0Z then None else if p + q = 0Z then (if zeroed then Some (Frac_spec.whole 0Z) else None) else Some { Frac_spec.top = p - q; low = p + q }
    | _ -> None)} = Series_spec.shot_value_def zeroed s
let (own_in_is @ total) (w : Window_spec.window) (zeroed : bool) (l : Asked_spec.shot list) : {ok : unit | Series_spec.own_in w zeroed l === (match l with [] -> [] | s :: r -> let v = Series_spec.own_in w zeroed r in if Window_spec.is_in 0Z w s.time then (match Series_spec.shot_value zeroed s with Some x -> x :: v | None -> v) else v)} = Series_spec.own_in_def w zeroed l
let (greens_in_is @ total) (w : Window_spec.window) (l : Asked_spec.seen list) : {ok : unit | Series_spec.greens_in w l === (match l with [] -> [] | s :: r -> let v = Series_spec.greens_in w r in if Window_spec.is_in 0Z w s.taken then (match s.green with Some x -> Frac_spec.whole x :: v | None -> v) else v)} = Series_spec.greens_in_def w l
let (qualities_in_is @ total) (w : Window_spec.window) (l : Asked_spec.seen list) : {ok : unit | Series_spec.qualities_in w l === (match l with [] -> [] | s :: r -> let v = Series_spec.qualities_in w r in if Window_spec.is_in 0Z w s.taken then (match s.quality with Some x -> Frac_spec.whole x :: v | None -> v) else v)} = Series_spec.qualities_in_def w l
let (own_window_is @ total) (q : Asked_spec.series) (d : t) : {ok : unit | Series_spec.own_window q d === (let e = d + q.length in { Window_spec.from = d; behind = (if q.cut && q.last < e then q.last else e) })} = Series_spec.own_window_def q d
let (seen_window_is @ total) (q : Asked_spec.series) (d : t) : {ok : unit | Series_spec.seen_window q d === ({ Window_spec.from = d - q.ahead; behind = d + q.behind })} = Series_spec.seen_window_def q d
let (middle_or_none_is @ total) (l : Frac_spec.frac list) : {ok : unit | Series_spec.middle_or_none l === (match l with [] -> None | _ :: _ -> Some (Frac_spec.middle l))} = Series_spec.middle_or_none_def l
let (quality_of_is @ total) (worst : bool) (l : Frac_spec.frac list) : {ok : unit | Series_spec.quality_of worst l === (match l with [] -> Frac_spec.whole 3Z | _ :: _ -> if worst then Frac_spec.highest_in (Frac_spec.in_order l) (Frac_spec.many l) else Frac_spec.middle l)} = Series_spec.quality_of_def worst l
let (date_of_is @ total) (q : Asked_spec.series) (d : t) : {ok : unit | Series_spec.date_of q d === (let l = Series_spec.own_in (Series_spec.own_window q d) q.zeroed q.shots in let w = Series_spec.seen_window q d in
    { Series_spec.own = Series_spec.middle_or_none l; count = Frac_spec.many l; seen = Series_spec.middle_or_none (Series_spec.greens_in w q.seens); grade = Series_spec.quality_of q.worst (Series_spec.qualities_in w q.seens) })} = Series_spec.date_of_def q d
let (dates_from_is @ total) (q : Asked_spec.series) (d : t) : {ok : unit | Series_spec.dates_from q d === (if q.last < d || q.step <= 0Z then [] else Series_spec.date_of q d :: Series_spec.dates_from q (d + q.step))} = Series_spec.dates_from_def q d
let (pair_of_is @ total) (fit_to : t) (e : Series_spec.date) : {ok : unit | Series_spec.pair_of fit_to e === (match e.seen, e.own with Some x, Some y -> if e.grade.top <= fit_to * e.grade.low then Some { Line_spec.x; y } else None | _ -> None)} = Series_spec.pair_of_def fit_to e
let (pairs_of_is @ total) (fit_to : t) (l : Series_spec.date list) : {ok : unit | Series_spec.pairs_of fit_to l === (match l with [] -> [] | e :: r -> let p = Series_spec.pairs_of fit_to r in (match Series_spec.pair_of fit_to e with Some x -> x :: p | None -> p))} = Series_spec.pairs_of_def fit_to l
let (because_is @ total) (least : t) (s : Line_spec.sums) : {ok : unit | Series_spec.because least s === (if s.n < least then 1Z else if Line_spec.e_of s = 0Z then 2Z else 0Z)} = Series_spec.because_def least s
let (mark_is @ total) (g : Frac_spec.frac) : {ok : unit | Series_spec.mark g === (if g.top = 0Z then 8Z else if g.top = g.low then 5Z else if 2Z * g.low <= g.top then 2Z else 10Z)} = Series_spec.mark_def g
let (date_figures_is @ total) (q : Asked_spec.series) (s : Line_spec.sums) (e : Series_spec.date) : {ok : unit | Series_spec.date_figures q s e === (match e.own with
    | Some v -> [ Some (Frac_spec.rounded v q.series_scale); Some 0Z; Some 10Z; Some e.count ]
    | None ->
    (match e.seen with
    | None -> [ None; Some 2Z; None; Some 0Z ]
    | Some x -> if Series_spec.because q.least s <> 0Z then [ None; Some 3Z; None; Some 0Z ] else [ Some (Frac_spec.rounded (Line_spec.on_line s x) q.series_scale); Some 1Z; Some (Series_spec.mark e.grade); Some 0Z ]))} = Series_spec.date_figures_def q s e
let (four_is @ total) (a : t option list) (l : t option list) : {ok : unit | Series_spec.four a l === (match a with [] -> l | v :: r -> v :: Series_spec.four r l)} = Series_spec.four_def a l
let (dates_figures_is @ total) (q : Asked_spec.series) (s : Line_spec.sums) (l : Series_spec.date list) : {ok : unit | Series_spec.dates_figures q s l === (match l with [] -> [] | e :: r -> Series_spec.four (Series_spec.date_figures q s e) (Series_spec.dates_figures q s r))} = Series_spec.dates_figures_def q s l
let (sign_of_is @ total) (v : t) : {ok : unit | Series_spec.sign_of v === (if v < 0Z then -1Z else if v = 0Z then 0Z else 1Z)} = Series_spec.sign_of_def v
let (line_figures_is @ total) (least : t) (s : Line_spec.sums) : {ok : unit | Series_spec.line_figures least s === (let why = Series_spec.because least s in
    if why <> 0Z then [ Some s.n; Some why; None; None ] else [ Some s.n; Some 0Z; Some (Series_spec.sign_of (Line_spec.c_of s)); (if Line_spec.f_of s = 0Z then None else Some (Frac_spec.rounded (Line_spec.square s) { Frac_spec.a = 1_000_000Z; b = 1Z })) ])} = Series_spec.line_figures_def least s
let (series_figures_is @ total) (q : Asked_spec.series) (l : Series_spec.date list) : {ok : unit | Series_spec.series_figures q l === (let s = Line_spec.sums_of (Series_spec.pairs_of q.fit_to l) in Series_spec.four (Series_spec.line_figures q.least s) (Series_spec.dates_figures q s l))} = Series_spec.series_figures_def q l
let (pairs_in_is @ total) (l : Asked_spec.cell list) : {ok : unit | Cells_spec.pairs_in l === (match l with [] -> [] | c :: r -> { Line_spec.x = Frac_spec.whole c.actual; y = Frac_spec.whole c.predicted } :: Cells_spec.pairs_in r)} = Cells_spec.pairs_in_def l
let (errors_is @ total) (l : Asked_spec.cell list) : {ok : unit | Cells_spec.errors l === (match l with [] -> [] | c :: r -> let e = c.actual - c.predicted in Frac_spec.whole (if e < 0Z then 0Z - e else e) :: Cells_spec.errors r)} = Cells_spec.errors_def l
let (all_x_is @ total) (l : Asked_spec.cell list) : {ok : unit | Cells_spec.all_x l === (match l with [] -> [] | c :: r -> Frac_spec.whole c.actual :: Cells_spec.all_x r)} = Cells_spec.all_x_def l
let (all_y_is @ total) (l : Asked_spec.cell list) : {ok : unit | Cells_spec.all_y l === (match l with [] -> [] | c :: r -> Frac_spec.whole c.predicted :: Cells_spec.all_y r)} = Cells_spec.all_y_def l
let (slope_of_is @ total) (c : Asked_spec.cell) (d : Asked_spec.cell) : {ok : unit | Cells_spec.slope_of c d === (if c.actual < d.actual then Some { Frac_spec.top = d.predicted - c.predicted; low = d.actual - c.actual } else if d.actual < c.actual then Some { Frac_spec.top = c.predicted - d.predicted; low = c.actual - d.actual } else None)} = Cells_spec.slope_of_def c d
let (slopes_with_is @ total) (c : Asked_spec.cell) (r : Asked_spec.cell list) (l : Frac_spec.frac list) : {ok : unit | Cells_spec.slopes_with c r l === (match r with [] -> l | d :: r -> Cells_spec.slopes_with c r (match Cells_spec.slope_of c d with Some v -> v :: l | None -> l))} = Cells_spec.slopes_with_def c r l
let (slopes_in_is @ total) (r : Asked_spec.cell list) (l : Frac_spec.frac list) : {ok : unit | Cells_spec.slopes_in r l === (match r with [] -> l | c :: r -> Cells_spec.slopes_in r (Cells_spec.slopes_with c r l))} = Cells_spec.slopes_in_def r l
let (middle_offset_is @ total) (v : Frac_spec.frac) (x : Frac_spec.frac) (y : Frac_spec.frac) : {ok : unit | Cells_spec.middle_offset v x y === (let p = Frac_spec.product_of v x in Frac_spec.sum_of y { Frac_spec.top = 0Z - p.top; low = p.low })} = Cells_spec.middle_offset_def v x y
let (given_is @ total) (why : t) (v : Frac_spec.frac) (s : Frac_spec.scale) (l : t option list) : {ok : unit | Cells_spec.given why v s l === (if why <> 0Z then None :: Some why :: l else Some (Frac_spec.rounded v s) :: Some 0Z :: l)} = Cells_spec.given_def why v s l
let (cells_figures_is @ total) (q : Asked_spec.cells) : {ok : unit | Cells_spec.cells_figures q === (let s = Line_spec.sums_of (Cells_spec.pairs_in q.pairs) in let error = Frac_spec.middle (Cells_spec.errors q.pairs) in
    let why = if s.n < q.at_least then 1Z else if Line_spec.e_of s = 0Z then 2Z else 0Z in let why_square = if why = 0Z && Line_spec.f_of s = 0Z then 3Z else why in
    let v = Frac_spec.middle (Cells_spec.slopes_in q.pairs []) in let w = Cells_spec.middle_offset v (Frac_spec.middle (Cells_spec.all_x q.pairs)) (Frac_spec.middle (Cells_spec.all_y q.pairs)) in
    Cells_spec.given why (Line_spec.slope s) q.ratio (Cells_spec.given why (Line_spec.offset s) q.area (Cells_spec.given why_square (Line_spec.square s) q.ratio (Cells_spec.given why v q.ratio (Cells_spec.given why w q.area
    (Cells_spec.given 0Z error q.area (Cells_spec.given 0Z error { Frac_spec.a = 10_000Z; b = q.whole_cell } [])))))))} = Cells_spec.cells_figures_def q
let (same_value_is @ total) (v : Frac_spec.frac) (w : Frac_spec.frac) : {ok : unit | Plain_middle.same_value v w === (v.top * w.low = w.top * v.low)} = Plain_middle.same_value_def v w
let (smaller_value_is @ total) (v : Frac_spec.frac) (w : Frac_spec.frac) : {ok : unit | Plain_middle.smaller_value v w === (v.top * w.low < w.top * v.low)} = Plain_middle.smaller_value_def v w
let (in_front_of_is @ total) (v : Frac_spec.frac) (w : Frac_spec.frac) : {ok : unit | Plain_middle.in_front_of v w === (Plain_middle.smaller_value v w || (Plain_middle.same_value v w && v.low < w.low))} = Plain_middle.in_front_of_def v w
let (plain_middle_size_of_is @ total) (l : Frac_spec.frac list) : {ok : unit | Plain_middle.size_of l === (match l with [] -> 0Z | _ :: r -> Plain_middle.size_of r + 1Z)} = Plain_middle.size_of_def l
let (in_front_is @ total) (w : Frac_spec.frac) (l : Frac_spec.frac list) : {ok : unit | Plain_middle.in_front w l === (match l with [] -> 0Z | v :: r -> Plain_middle.in_front w r + Plain.flag (Plain_middle.in_front_of v w))} = Plain_middle.in_front_def w l
let (at_back_is @ total) (w : Frac_spec.frac) (l : Frac_spec.frac list) : {ok : unit | Plain_middle.at_back w l === (match l with [] -> 0Z | v :: r -> Plain_middle.at_back w r + Plain.flag (Plain_middle.in_front_of w v))} = Plain_middle.at_back_def w l
let (has_place_is @ total) (l : Frac_spec.frac list) (j : t) (w : Frac_spec.frac) : {ok : unit | Plain_middle.has_place l j w === (Plain_middle.in_front w l < j && Plain_middle.at_back w l <= Plain_middle.size_of l - j)} = Plain_middle.has_place_def l j w
let (at_place_is @ total) (all : Frac_spec.frac list) (j : t) (l : Frac_spec.frac list) : {ok : unit | Plain_middle.at_place all j l === (match l with [] -> { Frac_spec.top = 0Z; low = 1Z } | v :: r -> if Plain_middle.has_place all j v then v else Plain_middle.at_place all j r)} = Plain_middle.at_place_def all j l
let (centre_is @ total) (l : Frac_spec.frac list) : {ok : unit | Plain_middle.centre l === (let k = Plain_middle.size_of l in let i = (k + 1Z) / 2Z in let j = k / 2Z + 1Z in
    if i = j then Plain_middle.at_place l i l else (let v = Plain_middle.at_place l i l in let w = Plain_middle.at_place l j l in { Frac_spec.top = v.top * w.low + w.top * v.low; low = 2Z * (v.low * w.low) }))} = Plain_middle.centre_def l
let (x_unit_is @ total) (l : Line_spec.pair list) : {ok : unit | Plain_line.x_unit l === (match l with [] -> 1Z | p :: r -> Plain_line.x_unit r * p.x.low)} = Plain_line.x_unit_def l
let (y_unit_is @ total) (l : Line_spec.pair list) : {ok : unit | Plain_line.y_unit l === (match l with [] -> 1Z | p :: r -> Plain_line.y_unit r * p.y.low)} = Plain_line.y_unit_def l
let (widened_is @ total) (c : t) (d : t) (l : Plain_line.point list) : {ok : unit | Plain_line.widened c d l === (match l with [] -> [] | p :: r -> { Plain_line.px = c * p.px; py = d * p.py } :: Plain_line.widened c d r)} = Plain_line.widened_def c d l
let (points_is @ total) (l : Line_spec.pair list) : {ok : unit | Plain_line.points l === (match l with [] -> [] | p :: r -> { Plain_line.px = p.x.top * Plain_line.x_unit r; py = p.y.top * Plain_line.y_unit r } :: Plain_line.widened p.x.low p.y.low (Plain_line.points r))} = Plain_line.points_def l
let (how_many_is @ total) (l : Plain_line.point list) : {ok : unit | Plain_line.how_many l === (match l with [] -> 0Z | _ :: r -> Plain_line.how_many r + 1Z)} = Plain_line.how_many_def l
let (total_x_is @ total) (l : Plain_line.point list) : {ok : unit | Plain_line.total_x l === (match l with [] -> 0Z | p :: r -> Plain_line.total_x r + p.px)} = Plain_line.total_x_def l
let (total_y_is @ total) (l : Plain_line.point list) : {ok : unit | Plain_line.total_y l === (match l with [] -> 0Z | p :: r -> Plain_line.total_y r + p.py)} = Plain_line.total_y_def l
let (spread_x_is @ total) (l : Plain_line.point list) (k : t) (a : t) : {ok : unit | Plain_line.spread_x l k a === (match l with [] -> 0Z | p :: r -> Plain_line.spread_x r k a + (k * p.px - a) * (k * p.px - a))} = Plain_line.spread_x_def l k a
let (spread_y_is @ total) (l : Plain_line.point list) (k : t) (b : t) : {ok : unit | Plain_line.spread_y l k b === (match l with [] -> 0Z | p :: r -> Plain_line.spread_y r k b + (k * p.py - b) * (k * p.py - b))} = Plain_line.spread_y_def l k b
let (spread_both_is @ total) (l : Plain_line.point list) (k : t) (a : t) (b : t) : {ok : unit | Plain_line.spread_both l k a b === (match l with [] -> 0Z | p :: r -> Plain_line.spread_both r k a b + (k * p.px - a) * (k * p.py - b))} = Plain_line.spread_both_def l k a b
let (fit_of_is @ total) (l : Line_spec.pair list) : {ok : unit | Plain_line.fit_of l === (let p = Plain_line.points l in let k = Plain_line.how_many p in let a = Plain_line.total_x p in let b = Plain_line.total_y p in
    { Plain_line.k; xs = Plain_line.x_unit l; ys = Plain_line.y_unit l; mean_x = a; mean_y = b; wide = Plain_line.spread_x p k a; high = Plain_line.spread_y p k b; joint = Plain_line.spread_both p k a b })} = Plain_line.fit_of_def l
let (steepness_is @ total) (f : Plain_line.fit) : {ok : unit | Plain_line.steepness f === ({ Frac_spec.top = f.joint * f.xs; low = f.wide * f.ys })} = Plain_line.steepness_def f
let (height_is @ total) (f : Plain_line.fit) (x : Frac_spec.frac) : {ok : unit | Plain_line.height f x === ({ Frac_spec.top = f.mean_y * f.wide * x.low + f.joint * (f.k * f.xs * x.top - f.mean_x * x.low); low = f.k * f.ys * f.wide * x.low })} = Plain_line.height_def f x
let (closeness_is @ total) (f : Plain_line.fit) : {ok : unit | Plain_line.closeness f === ({ Frac_spec.top = f.joint * f.joint; low = f.wide * f.high })} = Plain_line.closeness_def f
let (no_line_is @ total) (f : Plain_line.fit) (least : t) : {ok : unit | Plain_line.no_line f least === (if least <= f.k then (if f.wide = 0Z then 2Z else 0Z) else 1Z)} = Plain_line.no_line_def f least
let (power_is @ total) (i : t) (k : t) : {ok : unit | Plain_curve.power i k === (if k <= 0Z then 1Z else Plain_curve.power i (k - 1Z) * i)} = Plain_curve.power_def i k
let (poly_is @ total) (p : t list) (i : t) (k : t) : {ok : unit | Plain_curve.poly p i k === (match p with [] -> 0Z | c :: r -> Plain_curve.poly r i (k + 1Z) + c * Plain_curve.power i k)} = Plain_curve.poly_def p i k
let (no_more_than_is @ total) (p : t list) (m : t) : {ok : unit | Plain_curve.no_more_than p m === (match p with [] -> true | _ :: r -> 1Z <= m && Plain_curve.no_more_than r (m - 1Z))} = Plain_curve.no_more_than_def p m
let (left_over_is @ total) (rings : t list) (p : t list) (under : t) (k : t) (i : t) : {ok : unit | Plain_curve.left_over rings p under k i === (match rings with [] -> 0Z | v :: r -> Plain_curve.left_over r p under k (i + 1Z) + (under * v - Plain_curve.poly p i 0Z) * Plain_curve.power i k)} = Plain_curve.left_over_def rings p under k i
let (none_left_is @ total) (rings : t list) (p : t list) (under : t) (g : t) : {ok : unit | Plain_curve.none_left rings p under g === (g < 0Z || (Plain_curve.left_over rings p under g 0Z = 0Z && Plain_curve.none_left rings p under (g - 1Z)))} = Plain_curve.none_left_def rings p under g
let (is_best_is @ total) (rings : t list) (g : t) (p : t list) (under : t) : {ok : unit | Plain_curve.is_best rings g p under === (0Z < under && Plain_curve.no_more_than p (g + 1Z) && Plain_curve.none_left rings p under g)} = Plain_curve.is_best_def rings g p under
let (no_index_is @ total) (zeroed : bool) (s : Asked_spec.shot) : {ok : unit | Plain_series.no_index zeroed s === (match s.near with None -> true | Some p -> (match s.red with None -> true | Some q -> p <= -1Z || q <= -1Z || (p = 0Z && q = 0Z && not zeroed)))} = Plain_series.no_index_def zeroed s
let (index_of_is @ total) (s : Asked_spec.shot) : {ok : unit | Plain_series.index_of s === (match s.near, s.red with Some p, Some q -> if p = 0Z && q = 0Z then { Frac_spec.top = 0Z; low = 1Z } else { Frac_spec.top = p - q; low = q + p } | _ -> { Frac_spec.top = 0Z; low = 1Z })} = Plain_series.index_of_def s
let (indices_is @ total) (from : t) (stop : t) (zeroed : bool) (l : Asked_spec.shot list) : {ok : unit | Plain_series.indices from stop zeroed l === (match l with [] -> [] | s :: r -> if not (Common_plain.falls_in from stop 0Z s.time) || Plain_series.no_index zeroed s then Plain_series.indices from stop zeroed r else Plain_series.index_of s :: Plain_series.indices from stop zeroed r)} = Plain_series.indices_def from stop zeroed l
let (greens_is @ total) (from : t) (stop : t) (l : Asked_spec.seen list) : {ok : unit | Plain_series.greens from stop l === (match l with [] -> [] | s :: r -> (match s.green with Some v -> if Common_plain.falls_in from stop 0Z s.taken then { Frac_spec.top = v; low = 1Z } :: Plain_series.greens from stop r else Plain_series.greens from stop r | None -> Plain_series.greens from stop r))} = Plain_series.greens_def from stop l
let (grades_is @ total) (from : t) (stop : t) (l : Asked_spec.seen list) : {ok : unit | Plain_series.grades from stop l === (match l with [] -> [] | s :: r -> (match s.quality with Some v -> if Common_plain.falls_in from stop 0Z s.taken then { Frac_spec.top = v; low = 1Z } :: Plain_series.grades from stop r else Plain_series.grades from stop r | None -> Plain_series.grades from stop r))} = Plain_series.grades_def from stop l
let (none_in_is @ total) (l : Frac_spec.frac list) : {ok : unit | Plain_series.none_in l === (match l with [] -> true | _ :: _ -> false)} = Plain_series.none_in_def l
let (own_values_is @ total) (q : Asked_spec.series) (d : t) : {ok : unit | Plain_series.own_values q d === (Plain_series.indices d (if q.cut && q.last <= d + q.length then q.last else d + q.length) q.zeroed q.shots)} = Plain_series.own_values_def q d
let (seen_values_is @ total) (q : Asked_spec.series) (d : t) : {ok : unit | Plain_series.seen_values q d === (Plain_series.greens (d - q.ahead) (d + q.behind) q.seens)} = Plain_series.seen_values_def q d
let (grade_at_is @ total) (q : Asked_spec.series) (d : t) : {ok : unit | Plain_series.grade_at q d === (let l = Plain_series.grades (d - q.ahead) (d + q.behind) q.seens in if Plain_series.none_in l then { Frac_spec.top = 3Z; low = 1Z } else if q.worst then Plain_middle.at_place l (Plain_middle.size_of l) l else Plain_middle.centre l)} = Plain_series.grade_at_def q d
let (is_pair_is @ total) (q : Asked_spec.series) (d : t) : {ok : unit | Plain_series.is_pair q d === (not (Plain_series.none_in (Plain_series.own_values q d)) && not (Plain_series.none_in (Plain_series.seen_values q d)) && not (q.fit_to * (Plain_series.grade_at q d).low < (Plain_series.grade_at q d).top))} = Plain_series.is_pair_def q d
let (used_is @ total) (q : Asked_spec.series) (d : t) : {ok : unit | Plain_series.used q d === (if q.step <= 0Z || q.last < d then []
    else if Plain_series.is_pair q d then { Line_spec.x = Plain_middle.centre (Plain_series.seen_values q d); y = Plain_middle.centre (Plain_series.own_values q d) } :: Plain_series.used q (d + q.step) else Plain_series.used q (d + q.step))} = Plain_series.used_def q d
let (is__is @ total) (v : t option) (w : t) : {ok : unit | Plain_series.is_ v w === (match v with Some v -> v = w | None -> false)} = Plain_series.is__def v w
let (is_gone_is @ total) (v : t option) : {ok : unit | Plain_series.is_gone v === (match v with Some _ -> false | None -> true)} = Plain_series.is_gone_def v
let (is_near_is @ total) (v : t option) (x : Frac_spec.frac) (s : Frac_spec.scale) : {ok : unit | Plain_series.is_near v x s === (match v with Some v -> Plain.is_nearest (x.top * s.a) (x.low * s.b) v | None -> false)} = Plain_series.is_near_def v x s
let (mark_for_is @ total) (g : Frac_spec.frac) : {ok : unit | Plain_series.mark_for g === (if g.top = 0Z then 8Z else if g.top < g.low then 10Z else if g.top = g.low then 5Z else if g.top < 2Z * g.low then 10Z else 2Z)} = Plain_series.mark_for_def g
let (says_date_is @ total) (q : Asked_spec.series) (f : Plain_line.fit) (d : t) (v : t option) (way : t option) (mark : t option) (count : t option) : {ok : unit | Plain_series.says_date q f d v way mark count === (if not (Plain_series.none_in (Plain_series.own_values q d)) then Plain_series.is_near v (Plain_middle.centre (Plain_series.own_values q d)) q.series_scale && Plain_series.is_ way 0Z && Plain_series.is_ mark 10Z && Plain_series.is_ count (Plain_middle.size_of (Plain_series.own_values q d))
    else Plain_series.is_ count 0Z
    && (if Plain_series.none_in (Plain_series.seen_values q d) then Plain_series.is_gone v && Plain_series.is_ way 2Z && Plain_series.is_gone mark
    else if Plain_line.no_line f q.least <> 0Z then Plain_series.is_gone v && Plain_series.is_ way 3Z && Plain_series.is_gone mark
    else Plain_series.is_near v (Plain_line.height f (Plain_middle.centre (Plain_series.seen_values q d))) q.series_scale && Plain_series.is_ way 1Z && Plain_series.is_ mark (Plain_series.mark_for (Plain_series.grade_at q d))))} = Plain_series.says_date_def q f d v way mark count
let (says_dates_is @ total) (q : Asked_spec.series) (f : Plain_line.fit) (d : t) (a : t option list) : {ok : unit | Plain_series.says_dates q f d a === (if q.step <= 0Z || q.last < d then (match a with [] -> true | _ :: _ -> false)
    else match a with v :: way :: mark :: count :: r -> Plain_series.says_date q f d v way mark count && Plain_series.says_dates q f (d + q.step) r | _ -> false)} = Plain_series.says_dates_def q f d a
let (says_series_is @ total) (q : Asked_spec.series) (a : t option list) : {ok : unit | Plain_series.says_series q a === (let f = Plain_line.fit_of (Plain_series.used q q.first) in let why = Plain_line.no_line f q.least in
    match a with
    | _ :: pairs :: because :: sign :: square :: r ->
    Plain_series.is_ pairs f.k && Plain_series.is_ because why
    && (if why <> 0Z then Plain_series.is_gone sign && Plain_series.is_gone square
    else Plain_series.is_ sign (if 0Z < f.joint then 1Z else if f.joint < 0Z then -1Z else 0Z) && (if f.high = 0Z then Plain_series.is_gone square else Plain_series.is_near square (Plain_line.closeness f) { Frac_spec.a = 1_000_000Z; b = 1Z }))
    && Plain_series.says_dates q f q.first r
    | _ -> false)} = Plain_series.says_series_def q a
let (off_or_none_is @ total) (low : t) (v : t option) (high : t) : {ok : unit | Plain_series.off_or_none low v high === (match v with None -> false | Some v -> Plain.outside low v high)} = Plain_series.off_or_none_def low v high
let (bad_time_is @ total) (v : t) : {ok : unit | Plain_series.bad_time v === (v <= -1Z || 10_000_000_000_001Z <= v)} = Plain_series.bad_time_def v
let (bad_scale_is @ total) (s : Frac_spec.scale) : {ok : unit | Plain_series.bad_scale s === (s.a <= 0Z || 1_000_000_001Z <= s.a || s.b <= 0Z || 1_000_000_001Z <= s.b)} = Plain_series.bad_scale_def s
let (too_large_is @ total) (v : t option) : {ok : unit | Plain_series.too_large v === (Plain_series.off_or_none (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z)} = Plain_series.too_large_def v
let (band_too_large_is @ total) (v : t option) : {ok : unit | Plain_series.band_too_large v === (Plain_series.off_or_none (-10_000_000_000_000_000_000_000_000_000_000_000_000_000Z) v 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z)} = Plain_series.band_too_large_def v
let (shot_too_late_is @ total) (l : Asked_spec.shot list) : {ok : unit | Plain_series.shot_too_late l === (match l with [] -> false | s :: r -> Plain_series.shot_too_late r || Plain_series.bad_time s.time)} = Plain_series.shot_too_late_def l
let (seen_too_late_is @ total) (l : Asked_spec.seen list) : {ok : unit | Plain_series.seen_too_late l === (match l with [] -> false | s :: r -> Plain_series.seen_too_late r || Plain_series.bad_time s.taken)} = Plain_series.seen_too_late_def l
let (bad_band_is @ total) (l : Asked_spec.shot list) : {ok : unit | Plain_series.bad_band l === (match l with [] -> false | s :: r -> Plain_series.bad_band r || Plain_series.band_too_large s.near || Plain_series.band_too_large s.red)} = Plain_series.bad_band_def l
let (bad_green_is @ total) (l : Asked_spec.seen list) : {ok : unit | Plain_series.bad_green l === (match l with [] -> false | s :: r -> Plain_series.bad_green r || Plain_series.off_or_none (-1_000_000_000Z) s.green 1_000_000_000Z)} = Plain_series.bad_green_def l
let (bad_quality_is @ total) (l : Asked_spec.seen list) : {ok : unit | Plain_series.bad_quality l === (match l with [] -> false | s :: r -> Plain_series.bad_quality r || Plain_series.off_or_none 0Z s.quality 3Z)} = Plain_series.bad_quality_def l
let (shot_count_is @ total) (l : Asked_spec.shot list) : {ok : unit | Plain_series.shot_count l === (match l with [] -> 0Z | _ :: r -> Plain_series.shot_count r + 1Z)} = Plain_series.shot_count_def l
let (seen_count_is @ total) (l : Asked_spec.seen list) : {ok : unit | Plain_series.seen_count l === (match l with [] -> 0Z | _ :: r -> Plain_series.seen_count r + 1Z)} = Plain_series.seen_count_def l
let (series_checks_is @ total) (q : Asked_spec.series) : {ok : unit | Plain_series.series_checks q === ([ { Common_plain.code = 11Z; holds_ = Plain.outside 0Z q.first 84_005Z || Plain.outside 0Z q.last 84_005Z || q.last < q.first || Plain.outside 1Z q.step 366Z || Plain.outside 1Z q.length 366Z || Plain.outside 0Z q.ahead 366Z || Plain.outside 0Z q.behind 366Z };
    { Common_plain.code = 12Z; holds_ = q.first + 400Z * q.step <= q.last || 10_001Z <= Plain_series.shot_count q.shots || 10_001Z <= Plain_series.seen_count q.seens };
    { Common_plain.code = 13Z; holds_ = Plain_series.shot_too_late q.shots || Plain_series.seen_too_late q.seens }; { Common_plain.code = 14Z; holds_ = Plain_series.bad_band q.shots || Plain_series.bad_green q.seens };
    { Common_plain.code = 15Z; holds_ = Plain_series.bad_quality q.seens || Plain.outside 0Z q.fit_to 3Z }; { Common_plain.code = 16Z; holds_ = Plain.outside 2Z q.least 400Z }; { Common_plain.code = 17Z; holds_ = Plain_series.bad_scale q.series_scale } ])} = Plain_series.series_checks_def q
let (one_missing_is @ total) (l : t option list) : {ok : unit | Plain_rings.one_missing l === (match l with [] -> false | v :: r -> Plain_rings.one_missing r || Plain_series.is_gone v)} = Plain_rings.one_missing_def l
let (ring_count_is @ total) (l : t option list) : {ok : unit | Plain_rings.ring_count l === (match l with [] -> 0Z | _ :: r -> Plain_rings.ring_count r + 1Z)} = Plain_rings.ring_count_def l
let (numbers_is @ total) (l : t option list) : {ok : unit | Plain_rings.numbers l === (match l with [] -> [] | v :: r -> (match v with None -> 0Z | Some v -> v) :: Plain_rings.numbers r)} = Plain_rings.numbers_def l
let (pieces_is @ total) (n : t) : {ok : unit | Plain_rings.pieces n === (0Z - (1Z - n) / 3Z)} = Plain_rings.pieces_def n
let (slope_at_is @ total) (p : t list) (n : t) (j : t) : {ok : unit | Plain_rings.slope_at p n j === (let s (i : t) = Plain_curve.poly p (3Z * j + i) 0Z in let behind = n - 3Z * j in
    if 4Z <= behind then 3Z * s 3Z + s 2Z - s 1Z - 3Z * s 0Z else if behind = 3Z then 5Z * s 2Z - 5Z * s 0Z else 10Z * s 1Z - 10Z * s 0Z)} = Plain_rings.slope_at_def p n j
let (score_at_is @ total) (p : t list) (n : t) (k : t) (j : t) : {ok : unit | Plain_rings.score_at p n k j === (if j < k then 0Z else Plain_rings.score_at p n k (j - 1Z) - Plain_rings.slope_at p n j)} = Plain_rings.score_at_def p n k j
let (is_start_is @ total) (start : Asked_spec.start) (k : t) : {ok : unit | Plain_rings.is_start start k === (match start with Asked_spec.First -> k = 0Z | Asked_spec.Third -> k = 2Z | Asked_spec.Best -> k = 0Z || k = 1Z || k = 2Z)} = Plain_rings.is_start_def start k
let (goes_before_is @ total) (s : t) (k : t) (j : t) (t_ : t) (l : t) (m : t) : {ok : unit | Plain_rings.goes_before s k j t_ l m === (t_ < s || (s = t_ && (k < l || (k = l && m < j))))} = Plain_rings.goes_before_def s k j t_ l m
let (beaten_from_is @ total) (p : t list) (n : t) (bar : t) (k : t) (j : t) (l : t) (m : t) : {ok : unit | Plain_rings.beaten_from p n bar k j l m === (m <= Plain_rings.pieces n - 2Z && ((bar <= Plain_rings.score_at p n l m && Plain_rings.goes_before (Plain_rings.score_at p n l m) l m (Plain_rings.score_at p n k j) k j) || Plain_rings.beaten_from p n bar k j l (m + 1Z)))} = Plain_rings.beaten_from_def p n bar k j l m
let (beaten_is @ total) (p : t list) (n : t) (bar : t) (start : Asked_spec.start) (k : t) (j : t) : {ok : unit | Plain_rings.beaten p n bar start k j === ((Plain_rings.is_start start 0Z && Plain_rings.beaten_from p n bar k j 0Z 0Z) || (Plain_rings.is_start start 1Z && Plain_rings.beaten_from p n bar k j 1Z 1Z) || (Plain_rings.is_start start 2Z && Plain_rings.beaten_from p n bar k j 2Z 2Z))} = Plain_rings.beaten_def p n bar start k j
let (is_taken_is @ total) (p : t list) (n : t) (bar : t) (start : Asked_spec.start) (k : t) (j : t) : {ok : unit | Plain_rings.is_taken p n bar start k j === (Plain_rings.is_start start k && k <= j && j <= Plain_rings.pieces n - 2Z && bar <= Plain_rings.score_at p n k j && not (Plain_rings.beaten p n bar start k j))} = Plain_rings.is_taken_def p n bar start k j
let (reached_is @ total) (p : t list) (n : t) (bar : t) (l : t) (m : t) : {ok : unit | Plain_rings.reached p n bar l m === (m <= Plain_rings.pieces n - 2Z && (bar <= Plain_rings.score_at p n l m || Plain_rings.reached p n bar l (m + 1Z)))} = Plain_rings.reached_def p n bar l m
let (any_reached_is @ total) (p : t list) (n : t) (bar : t) (start : Asked_spec.start) : {ok : unit | Plain_rings.any_reached p n bar start === ((Plain_rings.is_start start 0Z && Plain_rings.reached p n bar 0Z 0Z) || (Plain_rings.is_start start 1Z && Plain_rings.reached p n bar 1Z 1Z) || (Plain_rings.is_start start 2Z && Plain_rings.reached p n bar 2Z 2Z))} = Plain_rings.any_reached_def p n bar start
let (falls_by_is @ total) (p : t list) (n : t) (bar : t) (k : t) (j : t) : {ok : unit | Plain_rings.falls_by p n bar k j === (j < Plain_rings.pieces n && bar <= Plain_rings.score_at p n k j)} = Plain_rings.falls_by_def p n bar k j
let (has_impact_is @ total) (p : t list) (n : t) (bar : t) (k : t) : {ok : unit | Plain_rings.has_impact p n bar k === (Plain_rings.falls_by p n bar k (k + 2Z) || Plain_rings.falls_by p n bar k (k + 3Z) || Plain_rings.falls_by p n bar k (k + 4Z) || Plain_rings.falls_by p n bar k (k + 5Z))} = Plain_rings.has_impact_def p n bar k
let (says_taken_is @ total) (q : Asked_spec.rings) (p : t list) (n : t) (low : t) (k : t) (j : t) (distance : t option) (score : t option) : {ok : unit | Plain_rings.says_taken q p n low k j distance score === (Plain_rings.is_taken p n (q.threshold * low) q.start k j && Plain_series.is_ distance (q.inner + 3Z * q.width * (j + 1Z)) && Plain_series.is_near score { Frac_spec.top = Plain_rings.score_at p n k j; low } q.rings_scale)} = Plain_rings.says_taken_def q p n low k j distance score
let (says_some_is @ total) (q : Asked_spec.rings) (p : t list) (n : t) (low : t) (k : t) (j : t) (distance : t option) (score : t option) : {ok : unit | Plain_rings.says_some q p n low k j distance score === (j <= Plain_rings.pieces n - 2Z && (Plain_rings.says_taken q p n low k j distance score || Plain_rings.says_some q p n low k (j + 1Z) distance score))} = Plain_rings.says_some_def q p n low k j distance score
let (says_rings_is @ total) (q : Asked_spec.rings) (a : t option list) : {ok : unit | Plain_rings.says_rings q a === (match a with
    | [ _; distance; reason; flag; score ] ->
    if Plain_rings.one_missing q.profile then Plain_series.is_gone distance && Plain_series.is_ reason 1Z && Plain_series.is_gone flag && Plain_series.is_gone score
    else
    let l = Plain_rings.numbers q.profile in let n = Plain_rings.ring_count q.profile in let g = if n <= q.degree then n - 1Z else q.degree in
    let c = Curve_spec.stage l n g in let p = c.Curve_spec.best in let low = 10Z * c.Curve_spec.under in let bar = q.threshold * low in
    Plain_curve.is_best l g p c.Curve_spec.under
    && Plain_series.is_ flag (if Plain_rings.has_impact p n bar 0Z || Plain_rings.has_impact p n bar 1Z || Plain_rings.has_impact p n bar 2Z then 1Z else 0Z)
    && (if Plain_rings.any_reached p n bar q.start then Plain_series.is_ reason 0Z && (Plain_rings.says_some q p n low 0Z 0Z distance score || Plain_rings.says_some q p n low 1Z 1Z distance score || Plain_rings.says_some q p n low 2Z 2Z distance score)
    else Plain_series.is_gone distance && Plain_series.is_ reason 2Z && Plain_series.is_gone score)
    | _ -> false)} = Plain_rings.says_rings_def q a
let (bad_ring_is @ total) (l : t option list) : {ok : unit | Plain_rings.bad_ring l === (match l with [] -> false | v :: r -> Plain_rings.bad_ring r || Plain_series.too_large v)} = Plain_rings.bad_ring_def l
let (rings_checks_is @ total) (q : Asked_spec.rings) : {ok : unit | Plain_rings.rings_checks q === ([ { Common_plain.code = 12Z; holds_ = Plain_rings.ring_count q.profile <= 3Z || 65Z <= Plain_rings.ring_count q.profile }; { Common_plain.code = 14Z; holds_ = Plain_rings.bad_ring q.profile }; { Common_plain.code = 18Z; holds_ = Plain.outside 1Z q.threshold 1_000_000_000_000_000Z };
    { Common_plain.code = 19Z; holds_ = Plain.outside 0Z q.degree 12Z }; { Common_plain.code = 20Z; holds_ = Plain.outside 0Z q.inner 1_000_000Z || Plain.outside 1Z q.width 1_000_000Z }; { Common_plain.code = 17Z; holds_ = Plain_series.bad_scale q.rings_scale } ])} = Plain_rings.rings_checks_def q
let (both_is @ total) (l : Asked_spec.cell list) : {ok : unit | Plain_cells.both l === (match l with [] -> [] | c :: r -> { Line_spec.x = { Frac_spec.top = c.actual; low = 1Z }; y = { Frac_spec.top = c.predicted; low = 1Z } } :: Plain_cells.both r)} = Plain_cells.both_def l
let (apart_by_is @ total) (l : Asked_spec.cell list) : {ok : unit | Plain_cells.apart_by l === (match l with [] -> [] | c :: r -> { Frac_spec.top = (if c.predicted < c.actual then c.actual - c.predicted else c.predicted - c.actual); low = 1Z } :: Plain_cells.apart_by r)} = Plain_cells.apart_by_def l
let (actuals_is @ total) (l : Asked_spec.cell list) : {ok : unit | Plain_cells.actuals l === (match l with [] -> [] | c :: r -> { Frac_spec.top = c.actual; low = 1Z } :: Plain_cells.actuals r)} = Plain_cells.actuals_def l
let (predictions_is @ total) (l : Asked_spec.cell list) : {ok : unit | Plain_cells.predictions l === (match l with [] -> [] | c :: r -> { Frac_spec.top = c.predicted; low = 1Z } :: Plain_cells.predictions r)} = Plain_cells.predictions_def l
let (from_one_is @ total) (c : Asked_spec.cell) (all : Asked_spec.cell list) (l : Frac_spec.frac list) : {ok : unit | Plain_cells.from_one c all l === (match all with [] -> l | d :: r -> if c.actual < d.actual then { Frac_spec.top = d.predicted - c.predicted; low = d.actual - c.actual } :: Plain_cells.from_one c r l else Plain_cells.from_one c r l)} = Plain_cells.from_one_def c all l
let (from_each_is @ total) (cs : Asked_spec.cell list) (all : Asked_spec.cell list) : {ok : unit | Plain_cells.from_each cs all === (match cs with [] -> [] | c :: r -> Plain_cells.from_one c all (Plain_cells.from_each r all))} = Plain_cells.from_each_def cs all
let (says_figure_is @ total) (why : t) (v : t option) (reason : t option) (x : Frac_spec.frac) (s : Frac_spec.scale) : {ok : unit | Plain_cells.says_figure why v reason x s === (Plain_series.is_ reason why && (if why = 0Z then Plain_series.is_near v x s else Plain_series.is_gone v))} = Plain_cells.says_figure_def why v reason x s
let (says_cells_is @ total) (q : Asked_spec.cells) (a : t option list) : {ok : unit | Plain_cells.says_cells q a === (let l = q.pairs in let f = Plain_line.fit_of (Plain_cells.both l) in let why = Plain_line.no_line f q.at_least in let error = Plain_middle.centre (Plain_cells.apart_by l) in
    let m = Plain_middle.centre (Plain_cells.from_each l l) in let x = Plain_middle.centre (Plain_cells.actuals l) in let y = Plain_middle.centre (Plain_cells.predictions l) in
    match a with
    | [ _; slope; w1; offset; w2; square; w3; middle; w4; middle_offset; w5; error_; w6; percent; w7 ] ->
    Plain_cells.says_figure why slope w1 (Plain_line.steepness f) q.ratio && Plain_cells.says_figure why offset w2 (Plain_line.height f { Frac_spec.top = 0Z; low = 1Z }) q.area && Plain_cells.says_figure (if why = 0Z && f.high = 0Z then 3Z else why) square w3 (Plain_line.closeness f) q.ratio
    && Plain_cells.says_figure why middle w4 m q.ratio && Plain_cells.says_figure why middle_offset w5 { Frac_spec.top = y.top * (m.low * x.low) - m.top * x.top * y.low; low = y.low * (m.low * x.low) } q.area
    && Plain_cells.says_figure 0Z error_ w6 error q.area && Plain_cells.says_figure 0Z percent w7 { Frac_spec.top = error.top * 10_000Z; low = error.low * q.whole_cell } { Frac_spec.a = 1Z; b = 1Z }
    | _ -> false)} = Plain_cells.says_cells_def q a
let (cell_count_is @ total) (l : Asked_spec.cell list) : {ok : unit | Plain_cells.cell_count l === (match l with [] -> 0Z | _ :: r -> Plain_cells.cell_count r + 1Z)} = Plain_cells.cell_count_def l
let (bad_cell_value_is @ total) (l : Asked_spec.cell list) : {ok : unit | Plain_cells.bad_cell_value l === (match l with [] -> false | c :: r -> Plain_cells.bad_cell_value r || Plain_series.too_large (Some c.actual) || Plain_series.too_large (Some c.predicted))} = Plain_cells.bad_cell_value_def l
let (cells_checks_is @ total) (q : Asked_spec.cells) : {ok : unit | Plain_cells.cells_checks q === ([ { Common_plain.code = 12Z; holds_ = Plain_cells.cell_count q.pairs <= 0Z || 1_001Z <= Plain_cells.cell_count q.pairs }; { Common_plain.code = 14Z; holds_ = Plain_cells.bad_cell_value q.pairs }; { Common_plain.code = 21Z; holds_ = Plain.outside 1Z q.whole_cell 1_000_000_000_000_000_000Z };
    { Common_plain.code = 16Z; holds_ = Plain.outside 2Z q.at_least 1_000Z }; { Common_plain.code = 17Z; holds_ = Plain_series.bad_scale q.ratio || Plain_series.bad_scale q.area } ])} = Plain_cells.cells_checks_def q
let (checks_of_is @ total) (n : Asked_spec.question) : {ok : unit | Rule_plain.checks_of n === (match n with Asked_spec.Series q -> Plain_series.series_checks q | Asked_spec.Rings q -> Plain_rings.rings_checks q | Asked_spec.Cells q -> Plain_cells.cells_checks q)} = Rule_plain.checks_of_def n
let (says_is @ total) (n : Asked_spec.question) (a : t option list) : {ok : unit | Rule_plain.says n a === (match n with Asked_spec.Series q -> Plain_series.says_series q a | Asked_spec.Rings q -> Plain_rings.says_rings q a | Asked_spec.Cells q -> Plain_cells.says_cells q a)} = Rule_plain.says_def n a
let (right_for_is @ total) (n : Asked_spec.question) (a : t option list) : {ok : unit | Rule_plain.right_for n a === (Common_plain.ends_right true (Rule_plain.checks_of n) (Rule_plain.says n a) a)} = Rule_plain.right_for_def n a
let (right_is @ total) (l : Word_spec.word list) (a : t option list) : {ok : unit | Rule_plain.right l a === (match Asked_spec.reading l with None -> Plain.alone a 2Z | Some n -> Rule_plain.right_for n a)} = Rule_plain.right_def l a
let (is_up_is @ total) (x : Frac_spec.frac) : {ok : unit | Order_laws.is_up x === (0Z < x.low)} = Order_laws.is_up_def x
let (all_up_is @ total) (l : Frac_spec.frac list) : {ok : unit | Order_laws.all_up l === (match l with [] -> true | v :: r -> Order_laws.is_up v && Order_laws.all_up r)} = Order_laws.all_up_def l
let (upto_is @ total) (x : Frac_spec.frac) (y : Frac_spec.frac) : {ok : unit | Order_laws.upto x y === (not (Frac_spec.before y x))} = Order_laws.upto_def x y
let (from_on_is @ total) (v : Frac_spec.frac) (l : Frac_spec.frac list) : {ok : unit | Order_laws.from_on v l === (match l with [] -> true | w :: r -> Order_laws.upto v w && Order_laws.from_on v r)} = Order_laws.from_on_def v l
let (rising_is @ total) (l : Frac_spec.frac list) : {ok : unit | Order_laws.rising l === (match l with [] -> true | v :: r -> Order_laws.from_on v r && Order_laws.rising r)} = Order_laws.rising_def l
let (before_many_is @ total) (y : Frac_spec.frac) (l : Frac_spec.frac list) : {ok : unit | Order_laws.before_many y l === (match l with [] -> 0Z | v :: r -> (if Frac_spec.before v y then 1Z else 0Z) + Order_laws.before_many y r)} = Order_laws.before_many_def y l
let (behind_many_is @ total) (y : Frac_spec.frac) (l : Frac_spec.frac list) : {ok : unit | Order_laws.behind_many y l === (match l with [] -> 0Z | v :: r -> (if Frac_spec.before y v then 1Z else 0Z) + Order_laws.behind_many y r)} = Order_laws.behind_many_def y l
let (order_laws_holds_is @ total) (y : Frac_spec.frac) (l : Frac_spec.frac list) : {ok : unit | Order_laws.holds y l === (match l with [] -> false | v :: r -> (v.top = y.top && v.low = y.low) || Order_laws.holds y r)} = Order_laws.holds_def y l
let (ranked_is @ total) (l : Frac_spec.frac list) (j : t) (y : Frac_spec.frac) : {ok : unit | Order_laws.ranked l j y === (Order_laws.before_many y l < j && Order_laws.behind_many y l <= Frac_spec.many l - j)} = Order_laws.ranked_def l j y
let (gap_is @ total) (p : Plain_line.point) (u_ : t) (v : t) (w : t) : {ok : unit | Least_laws.gap p u_ v w === (w * p.py - u_ * p.px - v)} = Least_laws.gap_def p u_ v w
let (missed_is @ total) (l : Plain_line.point list) (u_ : t) (v : t) (w : t) : {ok : unit | Least_laws.missed l u_ v w === (match l with [] -> 0Z | p :: r -> Least_laws.gap p u_ v w * Least_laws.gap p u_ v w + Least_laws.missed r u_ v w)} = Least_laws.missed_def l u_ v w
let (by_sums_is @ total) (u_ : t) (v : t) (w : t) (yy : t) (xy : t) (sy : t) (xx : t) (sx : t) (n : t) : {ok : unit | Least_laws.by_sums u_ v w yy xy sy xx sx n === (w * w * yy - 2Z * (w * u_) * xy - 2Z * (w * v) * sy + u_ * u_ * xx + 2Z * (u_ * v) * sx + n * (v * v))} = Least_laws.by_sums_def u_ v w yy xy sy xx sx n
let (turned_sign_is @ total) (x : Frac_spec.frac) : {ok : unit | Least_laws.turned_sign x === ({ Frac_spec.top = 0Z - x.top; low = x.low })} = Least_laws.turned_sign_def x
let (miss_is @ total) (a : Frac_spec.frac) (b : Frac_spec.frac) (p : Line_spec.pair) : {ok : unit | Least_laws.miss a b p === (Frac_spec.sum_of p.y (Least_laws.turned_sign (Frac_spec.sum_of (Frac_spec.product_of a p.x) b)))} = Least_laws.miss_def a b p
let (sum_of_squares_is @ total) (a : Frac_spec.frac) (b : Frac_spec.frac) (l : Line_spec.pair list) : {ok : unit | Least_laws.sum_of_squares a b l === (match l with [] -> Frac_spec.whole 0Z | p :: r -> let m = Least_laws.miss a b p in Frac_spec.sum_of (Frac_spec.product_of m m) (Least_laws.sum_of_squares a b r))} = Least_laws.sum_of_squares_def a b l
let (proper_is @ total) (l : Line_spec.pair list) : {ok : unit | Least_laws.proper l === (match l with [] -> true | p :: r -> 0Z < p.x.low && 0Z < p.y.low && Least_laws.proper r)} = Least_laws.proper_def l
let (in_units_is @ total) (a : Frac_spec.frac) (b : Frac_spec.frac) (xs : t) (ys : t) : {ok : unit | Least_laws.in_units a b xs ys === ({ Least_laws.u_ = a.top * b.low * ys; v = b.top * a.low * (xs * ys); w = a.low * b.low * xs })} = Least_laws.in_units_def a b xs ys
let (same_is @ total) (v : Frac_spec.frac) (w : Frac_spec.frac) : {ok : unit | Best_line_laws.same v w === (v.top * w.low = w.top * v.low)} = Best_line_laws.same_def v w
let (less_is @ total) (v : Frac_spec.frac) (w : Frac_spec.frac) : {ok : unit | Best_line_laws.less v w === (v.top * w.low < w.top * v.low)} = Best_line_laws.less_def v w
let (all_x_are_is @ total) (v : Frac_spec.frac) (l : Line_spec.pair list) : {ok : unit | Best_line_laws.all_x_are v l === (match l with [] -> true | p :: r -> Best_line_laws.same p.x v && Best_line_laws.all_x_are v r)} = Best_line_laws.all_x_are_def v l
let (at_the_mean_is @ total) (l : Plain_line.point list) (k : t) (a : t) : {ok : unit | Best_line_laws.at_the_mean l k a === (match l with [] -> true | p :: r -> k * p.px = a && Best_line_laws.at_the_mean r k a)} = Best_line_laws.at_the_mean_def l k a
let (left_with_is @ total) (rings : t list) (p : t list) (under : t) (q : t list) (k : t) (i : t) : {ok : unit | Best_laws.left_with rings p under q k i === (match rings with [] -> 0Z | v :: r -> Best_laws.left_with r p under q k (i + 1Z) + (under * v - Plain_curve.poly p i 0Z) * Plain_curve.poly q i k)} = Best_laws.left_with_def rings p under q k i
let (power_of_is @ total) (k : t) : {ok : unit | Best_laws.power_of k === (if k <= 0Z then [ 1Z ] else 0Z :: Best_laws.power_of (k - 1Z))} = Best_laws.power_of_def k
let (misfit_is @ total) (rings : t list) (p : t list) (u_ : t) (i : t) : {ok : unit | Best_laws.misfit rings p u_ i === (match rings with [] -> 0Z | v :: r -> let e = u_ * v - Curve_spec.at p i in e * e + Best_laws.misfit r p u_ (i + 1Z))} = Best_laws.misfit_def rings p u_ i
let (between_is @ total) (p : t list) (u_ : t) (q : t list) (w : t) : {ok : unit | Best_laws.between p u_ q w === (Curve_spec.added (Curve_spec.times w p) (Curve_spec.times (0Z - u_) q))} = Best_laws.between_def p u_ q w
let (follows_is @ total) (rings : t list) (q : t list) (w : t) (i : t) : {ok : unit | Best_laws.follows rings q w i === (match rings with [] -> true | v :: r -> w * v = Curve_spec.at q i && Best_laws.follows r q w (i + 1Z))} = Best_laws.follows_def rings q w i
let (raised_is @ total) (rings : t list) (c : t) : {ok : unit | Best_laws.raised rings c === (match rings with [] -> [] | v :: r -> v + c :: Best_laws.raised r c)} = Best_laws.raised_def rings c
let (stand_is @ total) (p : t list) (n : t) (j : t) (m : t list) : {ok : unit | Rings_laws.stand p n j m === (ghost_ (match m with [] -> Plain_rings.pieces n <= j | v :: r -> j < Plain_rings.pieces n && v = Plain_rings.slope_at p n j && Rings_laws.stand p n (j + 1Z) r))} = Rings_laws.stand_def p n j m
let (is_found_is @ total) (p : t list) (n : t) (bar : t) (r : Rings_spec.taken option) : {ok : unit | Rings_laws.is_found p n bar r === (match r with None -> true | Some x -> x.from_piece <= x.to_piece && x.to_piece <= Plain_rings.pieces n - 2Z && x.score = Plain_rings.score_at p n x.from_piece x.to_piece && bar <= x.score)} = Rings_laws.is_found_def p n bar r
let (wins_is @ total) (p : t list) (n : t) (bar : t) (r : Rings_spec.taken option) (l : t) (m : t) : {ok : unit | Rings_laws.wins p n bar r l m === (match r with None -> not (Plain_rings.reached p n bar l m) | Some x -> not (Plain_rings.beaten_from p n bar x.from_piece x.to_piece l m))} = Rings_laws.wins_def p n bar r l m
let (is_sound_is @ total) (q : Asked_spec.rings) : {ok : unit | Rings_laws.is_sound q === (4Z <= Asked_spec.many_rings q.profile && 0Z <= q.degree && 0Z < q.rings_scale.b)} = Rings_laws.is_sound_def q
let (fitted_is @ total) (q : Asked_spec.rings) : {ok : unit | Rings_laws.fitted q === (let n = Asked_spec.many_rings q.profile in Curve_spec.stage (Plain_rings.numbers q.profile) n (if n <= q.degree then n - 1Z else q.degree))} = Rings_laws.fitted_def q
let (counts_is @ total) (y : Frac_spec.frac) (kind : t) (v : Frac_spec.frac) : {ok : unit | Cells_laws.counts y kind v === (if kind = 0Z then 1Z else if kind = 1Z then (if Frac_spec.before v y then 1Z else 0Z) else if Frac_spec.before y v then 1Z else 0Z)} = Cells_laws.counts_def y kind v
let (total_is @ total) (y : Frac_spec.frac) (kind : t) (l : Frac_spec.frac list) : {ok : unit | Cells_laws.total y kind l === (match l with [] -> 0Z | v :: r -> Cells_laws.counts y kind v + Cells_laws.total y kind r)} = Cells_laws.total_def y kind l
let (rising_slope_is @ total) (c : Asked_spec.cell) (d : Asked_spec.cell) : {ok : unit | Cells_laws.rising_slope c d === ({ Frac_spec.top = d.predicted - c.predicted; low = d.actual - c.actual })} = Cells_laws.rising_slope_def c d
let (out_of_is @ total) (y : Frac_spec.frac) (kind : t) (c : Asked_spec.cell) (all : Asked_spec.cell list) : {ok : unit | Cells_laws.out_of y kind c all === (match all with [] -> 0Z | d :: r -> (if c.actual < d.actual then Cells_laws.counts y kind (Cells_laws.rising_slope c d) else 0Z) + Cells_laws.out_of y kind c r)} = Cells_laws.out_of_def y kind c all
let (into_is @ total) (y : Frac_spec.frac) (kind : t) (cs : Asked_spec.cell list) (d : Asked_spec.cell) : {ok : unit | Cells_laws.into y kind cs d === (match cs with [] -> 0Z | c :: r -> (if c.actual < d.actual then Cells_laws.counts y kind (Cells_laws.rising_slope c d) else 0Z) + Cells_laws.into y kind r d)} = Cells_laws.into_def y kind cs d
let (cells_laws_is_sound_is @ total) (q : Asked_spec.cells) : {ok : unit | Cells_laws.is_sound q === (1Z <= Asked_spec.many_cells q.pairs && 0Z < q.whole_cell && 0Z < q.ratio.b && 0Z < q.area.b)} = Cells_laws.is_sound_def q
let (offset_at_is @ total) (m : Frac_spec.frac) (x : Frac_spec.frac) (y : Frac_spec.frac) : {ok : unit | Cells_laws.offset_at m x y === ({ Frac_spec.top = y.top * (m.low * x.low) - m.top * x.top * y.low; low = y.low * (m.low * x.low) })} = Cells_laws.offset_at_def m x y
let (has_shot_is @ total) (s : Asked_spec.shot) (m : Asked_spec.shot list) : {ok : unit | Any_order_laws.has_shot s m === (ghost_ (match m with [] -> false | v :: r -> v === s || Any_order_laws.has_shot s r))} = Any_order_laws.has_shot_def s m
let (less_shot_is @ total) (s : Asked_spec.shot) (m : Asked_spec.shot list) : {ok : unit | Any_order_laws.less_shot s m === (ghost_ (match m with [] -> [] | v :: r -> if v === s then r else v :: Any_order_laws.less_shot s r))} = Any_order_laws.less_shot_def s m
let (shots_order_is @ total) (l : Asked_spec.shot list) (m : Asked_spec.shot list) : {ok : unit | Any_order_laws.shots_order l m === (ghost_ (match l with [] -> m === [] | s :: r -> Any_order_laws.has_shot s m && Any_order_laws.shots_order r (Any_order_laws.less_shot s m)))} = Any_order_laws.shots_order_def l m
let (own_order_is @ total) (w : Window_spec.window) (zeroed : bool) (l : Asked_spec.shot list) : {ok : unit | Any_order_laws.own_order w zeroed l === (Frac_spec.in_order (Series_spec.own_in w zeroed l))} = Any_order_laws.own_order_def w zeroed l
let (has_seen_is @ total) (s : Asked_spec.seen) (m : Asked_spec.seen list) : {ok : unit | Any_order_laws.has_seen s m === (ghost_ (match m with [] -> false | v :: r -> v === s || Any_order_laws.has_seen s r))} = Any_order_laws.has_seen_def s m
let (less_seen_is @ total) (s : Asked_spec.seen) (m : Asked_spec.seen list) : {ok : unit | Any_order_laws.less_seen s m === (ghost_ (match m with [] -> [] | v :: r -> if v === s then r else v :: Any_order_laws.less_seen s r))} = Any_order_laws.less_seen_def s m
let (seens_order_is @ total) (l : Asked_spec.seen list) (m : Asked_spec.seen list) : {ok : unit | Any_order_laws.seens_order l m === (ghost_ (match l with [] -> m === [] | s :: r -> Any_order_laws.has_seen s m && Any_order_laws.seens_order r (Any_order_laws.less_seen s m)))} = Any_order_laws.seens_order_def l m
let (part_of_is @ total) (q : bool) (s : Asked_spec.seen) : {ok : unit | Any_order_laws.part_of q s === (match (if q then s.quality else s.green) with Some v -> Some (Frac_spec.whole v) | None -> None)} = Any_order_laws.part_of_def q s
let (seen_order_is @ total) (w : Window_spec.window) (q : bool) (l : Asked_spec.seen list) : {ok : unit | Any_order_laws.seen_order w q l === (Frac_spec.in_order (if q then Series_spec.qualities_in w l else Series_spec.greens_in w l))} = Any_order_laws.seen_order_def w q l
let (has_cell_is @ total) (s : Asked_spec.cell) (m : Asked_spec.cell list) : {ok : unit | Any_order_laws.has_cell s m === (ghost_ (match m with [] -> false | v :: r -> v === s || Any_order_laws.has_cell s r))} = Any_order_laws.has_cell_def s m
let (less_cell_is @ total) (s : Asked_spec.cell) (m : Asked_spec.cell list) : {ok : unit | Any_order_laws.less_cell s m === (ghost_ (match m with [] -> [] | v :: r -> if v === s then r else v :: Any_order_laws.less_cell s r))} = Any_order_laws.less_cell_def s m
let (cells_order_is @ total) (l : Asked_spec.cell list) (m : Asked_spec.cell list) : {ok : unit | Any_order_laws.cells_order l m === (ghost_ (match l with [] -> m === [] | s :: r -> Any_order_laws.has_cell s m && Any_order_laws.cells_order r (Any_order_laws.less_cell s m)))} = Any_order_laws.cells_order_def l m
let (pair_in_is @ total) (c : Asked_spec.cell) : {ok : unit | Any_order_laws.pair_in c === ({ Line_spec.x = Frac_spec.whole c.actual; y = Frac_spec.whole c.predicted })} = Any_order_laws.pair_in_def c
let (cell_sums_is @ total) (l : Asked_spec.cell list) : {ok : unit | Any_order_laws.cell_sums l === (Line_spec.sums_of (Cells_spec.pairs_in l))} = Any_order_laws.cell_sums_def l
let (entry_is @ total) (kind : t) (c : Asked_spec.cell) : {ok : unit | Any_order_laws.entry kind c === (if kind = 0Z then Frac_spec.whole (if c.actual - c.predicted < 0Z then 0Z - (c.actual - c.predicted) else c.actual - c.predicted) else if kind = 1Z then Frac_spec.whole c.actual else Frac_spec.whole c.predicted)} = Any_order_laws.entry_def kind c
let (column_is @ total) (kind : t) (l : Asked_spec.cell list) : {ok : unit | Any_order_laws.column kind l === (if kind = 0Z then Cells_spec.errors l else if kind = 1Z then Cells_spec.all_x l else Cells_spec.all_y l)} = Any_order_laws.column_def kind l
let (beside_is @ total) (y : Frac_spec.frac) (kind : t) (c : Asked_spec.cell) (r : Asked_spec.cell list) : {ok : unit | Any_order_laws.beside y kind c r === (Cells_laws.out_of y kind c r + Cells_laws.into y kind r c)} = Any_order_laws.beside_def y kind c r
let (one_slope_is @ total) (y : Frac_spec.frac) (kind : t) (c : Asked_spec.cell) (d : Asked_spec.cell) : {ok : unit | Any_order_laws.one_slope y kind c d === (if c.actual < d.actual then Cells_laws.counts y kind (Cells_laws.rising_slope c d) else if d.actual < c.actual then Cells_laws.counts y kind (Cells_laws.rising_slope d c) else 0Z)} = Any_order_laws.one_slope_def y kind c d
let (slope_count_is @ total) (y : Frac_spec.frac) (kind : t) (l : Asked_spec.cell list) : {ok : unit | Any_order_laws.slope_count y kind l === (Cells_laws.total y kind (Cells_spec.slopes_in l []))} = Any_order_laws.slope_count_def y kind l
let (grown_is @ total) (k : t) (x : Frac_spec.frac) : {ok : unit | Unit_laws.grown k x === ({ Frac_spec.top = k * x.top; low = x.low })} = Unit_laws.grown_def k x
let (all_grown_is @ total) (k : t) (l : Frac_spec.frac list) : {ok : unit | Unit_laws.all_grown k l === (match l with [] -> [] | v :: r -> Unit_laws.grown k v :: Unit_laws.all_grown k r)} = Unit_laws.all_grown_def k l
let (times_k_is @ total) (k : t) (v : t option) : {ok : unit | Unit_laws.times_k k v === (match v with None -> None | Some v -> Some (k * v))} = Unit_laws.times_k_def k v
let (all_times_is @ total) (k : t) (l : Asked_spec.seen list) : {ok : unit | Unit_laws.all_times k l === (match l with [] -> [] | s :: r -> { s with green = Unit_laws.times_k k s.green } :: Unit_laws.all_times k r)} = Unit_laws.all_times_def k l
let (grown_or_none_is @ total) (k : t) (v : Frac_spec.frac option) : {ok : unit | Unit_laws.grown_or_none k v === (match v with None -> None | Some v -> Some (Unit_laws.grown k v))} = Unit_laws.grown_or_none_def k v
let (date_grown_is @ total) (k : t) (e : Series_spec.date) : {ok : unit | Unit_laws.date_grown k e === ({ e with seen = Unit_laws.grown_or_none k e.seen })} = Unit_laws.date_grown_def k e
let (dates_grown_is @ total) (k : t) (l : Series_spec.date list) : {ok : unit | Unit_laws.dates_grown k l === (match l with [] -> [] | e :: r -> Unit_laws.date_grown k e :: Unit_laws.dates_grown k r)} = Unit_laws.dates_grown_def k l
let (pairs_grown_is @ total) (k : t) (l : Line_spec.pair list) : {ok : unit | Unit_laws.pairs_grown k l === (match l with [] -> [] | p :: r -> { Line_spec.x = Unit_laws.grown k p.x; y = p.y } :: Unit_laws.pairs_grown k r)} = Unit_laws.pairs_grown_def k l
let (is_grown_is @ total) (k : t) (s : Line_spec.sums) (r : Line_spec.sums) : {ok : unit | Unit_laws.is_grown k s r === (ghost_ (r.n = s.n && r.x_low = s.x_low && r.y_low = s.y_low && r.sx = k * s.sx && r.sy = s.sy && Line_spec.e_of r = k * k * Line_spec.e_of s && Line_spec.c_of r = k * Line_spec.c_of s && Line_spec.f_of r = Line_spec.f_of s))} = Unit_laws.is_grown_def k s r
let (seen_up_is @ total) (l : Series_spec.date list) : {ok : unit | Unit_laws.seen_up l === (match l with [] -> true | e :: r -> (match e.seen with Some x -> 0Z < x.low | None -> true) && Unit_laws.seen_up r)} = Unit_laws.seen_up_def l
let (all_more_is @ total) (l : t option list) (c : t) : {ok : unit | Raised_laws.all_more l c === (match l with [] -> [] | v :: r -> (match v with Some v -> Some (v + c) | None -> None) :: Raised_laws.all_more r c)} = Raised_laws.all_more_def l c
let (is_asked_is @ total) (n : Asked_spec.question) : {ok : unit | Heart_laws.is_asked n === (Common_plain.first_reason (Rule_plain.checks_of n) = 0Z)} = Heart_laws.is_asked_def n
let (many_smaller_is @ total) (v : Frac_spec.frac) (l : Frac_spec.frac list) : {ok : unit | Heart_laws.many_smaller v l === (match l with [] -> 0Z | w :: r -> (if Best_line_laws.less w v then 1Z else 0Z) + Heart_laws.many_smaller v r)} = Heart_laws.many_smaller_def v l
let (many_larger_is @ total) (v : Frac_spec.frac) (l : Frac_spec.frac list) : {ok : unit | Heart_laws.many_larger v l === (match l with [] -> 0Z | w :: r -> (if Best_line_laws.less v w then 1Z else 0Z) + Heart_laws.many_larger v r)} = Heart_laws.many_larger_def v l
let (from_place_is @ total) (a : t option list) (i : t) : {ok : unit | Heart_laws.from_place a i === (if i <= 0Z then a else match a with _ :: _ :: _ :: _ :: r -> Heart_laws.from_place r (i - 1Z) | _ -> [])} = Heart_laws.from_place_def a i
let (date_part_is @ total) (a : t option list) (i : t) : {ok : unit | Heart_laws.date_part a i === (match a with _ :: _ :: _ :: _ :: _ :: r -> (match Heart_laws.from_place r i with v :: way :: mark :: count :: _ -> [ v; way; mark; count ] | _ -> []) | _ -> [])} = Heart_laws.date_part_def a i
let (line_of_is @ total) (q : Asked_spec.series) : {ok : unit | Heart_laws.line_of q === (Line_spec.sums_of (Plain_series.used q q.first))} = Heart_laws.line_of_def q
let (step_pair_is @ total) (i : t) (v : t) : {ok : unit | Heart_laws.step_pair i v === ({ Line_spec.x = Frac_spec.whole i; y = Frac_spec.whole v })} = Heart_laws.step_pair_def i v
let (is_slope_is @ total) (l : Line_spec.pair list) (ten : t) : {ok : unit | Heart_laws.is_slope l ten === (let v = Line_spec.slope (Line_spec.sums_of l) in Line_spec.e_of (Line_spec.sums_of l) <> 0Z && 0Z < v.low && 10Z * v.top = ten * v.low)} = Heart_laws.is_slope_def l ten
let (looked_at_is @ total) (n : t) (k : t) (j : t) : {ok : unit | Heart_laws.looked_at n k j === ((k = 0Z || k = 1Z || k = 2Z) && (j - k = 2Z || j - k = 3Z || j - k = 4Z || j - k = 5Z) && 3Z * j + 1Z < n)} = Heart_laws.looked_at_def n k j
let (reply_to_is @ total) (n : Asked_spec.question) : {ok : unit | Heart_laws.reply_to n === (Question_spec.reply (Asked_spec.written n))} = Heart_laws.reply_to_def n
END
# The same for the characters: how a line is cut into words, what a word means, and how a value has to be written.
cat > build/image_fits/letters.ml <<'END'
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
cat > build/image_fits/premises.ml <<'END'
(* For each list of lines there are right ones, so for one of any length, also for none. *)
let (met_lines @ total) (l : Text_spec.text list) : {x : Text_spec.text list | Whole_laws.all_right l x} = ghost_ (Whole_laws.all_told l); Text_spec.answers l
let (met_cuts @ total) (b : Text_spec.characters) (t : Text_spec.text) : {u : unit | Text_laws.cut_into b (Text_spec.lines_from b 0) && Text_laws.is_cut t (Text_spec.cut t)} = Text_laws.cut_told b; Text_laws.cut_is t
let (met_values @ total) (l : Word_spec.word list) : {a : Bigint.t option list | Rule_plain.right l a} = Rule_laws.reply_is_right l; Question_spec.reply l
let (met_places @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (Vox_string_view.contents s)}) : {p : Program.place | 0 <= p.Program.from && p.Program.from <= Iarray.length (Vox_string_view.contents s)} @ unique = { Program.from = i }

(* Questions that are not refused. A list of images is sound when each part of each image is in its range; none is, and one image more keeps it so, with any numbers of their range
   or missing ones. *)
let (up_to @ total) (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) : {r : bool | r === (Bigint.( <= ) low v && Bigint.( <= ) v high)} = Bigint.( <= ) low v && Bigint.( <= ) v high
let (or_none @ total) (low : Bigint.t) (v : Bigint.t option) (high : Bigint.t) : {r : bool | r === (match v with None -> true | Some v -> Bigint.( <= ) low v && Bigint.( <= ) v high)} = match v with None -> true | Some v -> Bigint.( <= ) low v && Bigint.( <= ) v high
let (is_band @ total) (v : Bigint.t option) : {r : bool | r === (match v with None -> true | Some v -> Bigint.( <= ) (-10_000_000_000_000_000_000_000_000_000_000_000_000_000Z) v && Bigint.( <= ) v 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z)} = or_none (-10_000_000_000_000_000_000_000_000_000_000_000_000_000Z) v 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z
let (is_ring @ total) (v : Bigint.t option) : {r : bool | r === (match v with None -> true | Some v -> Bigint.( <= ) (-1_000_000_000_000_000Z) v && Bigint.( <= ) v 1_000_000_000_000_000Z)} = or_none (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let (is_scale @ total) (s : Frac_spec.scale) : {r : bool | r === (Bigint.( <= ) 1Z s.Frac_spec.a && Bigint.( <= ) s.Frac_spec.a 1_000_000_000Z && Bigint.( <= ) 1Z s.Frac_spec.b && Bigint.( <= ) s.Frac_spec.b 1_000_000_000Z)} =
  Bigint.( <= ) 1Z s.Frac_spec.a && Bigint.( <= ) s.Frac_spec.a 1_000_000_000Z && Bigint.( <= ) 1Z s.Frac_spec.b && Bigint.( <= ) s.Frac_spec.b 1_000_000_000Z
let (sound_shots @ total) (l : Asked_spec.shot list) : {r : bool | r === (not (Plain_series.shot_too_late l) && not (Plain_series.bad_band l))} = not (Plain_series.shot_too_late l) && not (Plain_series.bad_band l)
let (sound_seens @ total) (l : Asked_spec.seen list) : {r : bool | r === (not (Plain_series.seen_too_late l) && not (Plain_series.bad_green l) && not (Plain_series.bad_quality l))} = not (Plain_series.seen_too_late l) && not (Plain_series.bad_green l) && not (Plain_series.bad_quality l)
let (met_none @ total) (u : unit) : {u : unit | sound_shots [] && sound_seens [] && Plain_series.shot_count [] === 0Z && Plain_series.seen_count [] === 0Z} =
  Plain_series.shot_too_late_def []; Plain_series.bad_band_def []; Plain_series.seen_too_late_def []; Plain_series.bad_green_def []; Plain_series.bad_quality_def []; Plain_series.shot_count_def []; Plain_series.seen_count_def []
let (band_met @ total) (v : {v : Bigint.t option | is_band v}) : {u : unit | not (Plain_series.band_too_large v)} = Plain_series.band_too_large_def v; Plain_series.off_or_none_def (-10_000_000_000_000_000_000_000_000_000_000_000_000_000Z) v 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z; match v with Some v -> Plain.outside_def (-10_000_000_000_000_000_000_000_000_000_000_000_000_000Z) v 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z | None -> ()
let (ring_met @ total) (v : {v : Bigint.t option | is_ring v}) : {u : unit | not (Plain_series.too_large v)} = Plain_series.too_large_def v; Plain_series.off_or_none_def (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z; match v with Some v -> Plain.outside_def (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z | None -> ()
let (met_shot @ total) (time : {t : Bigint.t | up_to 0Z t 10_000_000_000_000Z}) (near : {v : Bigint.t option | is_band v}) (red : {v : Bigint.t option | is_band v}) (l : {l : Asked_spec.shot list | sound_shots l}) :
    {u : unit | let m = { Asked_spec.time; near; red } :: l in sound_shots m && Plain_series.shot_count m === Bigint.( + ) 1Z (Plain_series.shot_count l)} =
  let m = { Asked_spec.time; near; red } :: l in Plain_series.shot_too_late_def m; Plain_series.bad_band_def m; Plain_series.shot_count_def m; Plain_series.bad_time_def time; band_met near; band_met red
let (met_seen @ total) (taken : {t : Bigint.t | up_to 0Z t 10_000_000_000_000Z}) (green : {v : Bigint.t option | or_none (-1_000_000_000Z) v 1_000_000_000Z}) (quality : {v : Bigint.t option | or_none 0Z v 3Z}) (l : {l : Asked_spec.seen list | sound_seens l}) :
    {u : unit | let m = { Asked_spec.taken; green; quality } :: l in sound_seens m && Plain_series.seen_count m === Bigint.( + ) 1Z (Plain_series.seen_count l)} =
  let m = { Asked_spec.taken; green; quality } :: l in Plain_series.seen_too_late_def m; Plain_series.bad_green_def m; Plain_series.bad_quality_def m; Plain_series.seen_count_def m; Plain_series.bad_time_def taken;
  Plain_series.off_or_none_def (-1_000_000_000Z) green 1_000_000_000Z; Plain_series.off_or_none_def 0Z quality 3Z; (match green with Some v -> Plain.outside_def (-1_000_000_000Z) v 1_000_000_000Z | None -> ()); match quality with Some v -> Plain.outside_def 0Z v 3Z | None -> ()
let (no_reason @ total) (l : {l : Common_plain.check list | match l with
      | [ a; b; c; d; e ] -> not a.Common_plain.holds_ && not b.Common_plain.holds_ && not c.Common_plain.holds_ && not d.Common_plain.holds_ && not e.Common_plain.holds_
      | [ a; b; c; d; e; f ] -> not a.Common_plain.holds_ && not b.Common_plain.holds_ && not c.Common_plain.holds_ && not d.Common_plain.holds_ && not e.Common_plain.holds_ && not f.Common_plain.holds_
      | [ a; b; c; d; e; f; g ] -> not a.Common_plain.holds_ && not b.Common_plain.holds_ && not c.Common_plain.holds_ && not d.Common_plain.holds_ && not e.Common_plain.holds_ && not f.Common_plain.holds_ && not g.Common_plain.holds_
      | _ -> false}) : {u : unit | Common_plain.first_reason l === 0Z} =
  Common_plain.first_reason_def l; Common_plain.first_reason_def [];
  match l with
  | [ _; b; c; d; e ] -> Common_plain.first_reason_def [ b; c; d; e ]; Common_plain.first_reason_def [ c; d; e ]; Common_plain.first_reason_def [ d; e ]; Common_plain.first_reason_def [ e ]
  | [ _; b; c; d; e; f ] -> Common_plain.first_reason_def [ b; c; d; e; f ]; Common_plain.first_reason_def [ c; d; e; f ]; Common_plain.first_reason_def [ d; e; f ]; Common_plain.first_reason_def [ e; f ]; Common_plain.first_reason_def [ f ]
  | [ _; b; c; d; e; f; g ] -> Common_plain.first_reason_def [ b; c; d; e; f; g ]; Common_plain.first_reason_def [ c; d; e; f; g ]; Common_plain.first_reason_def [ d; e; f; g ]; Common_plain.first_reason_def [ e; f; g ]; Common_plain.first_reason_def [ f; g ]; Common_plain.first_reason_def [ g ]
  | _ -> ()
let (met_scale @ total) (s : {s : Frac_spec.scale | is_scale s}) : {u : unit | not (Plain_series.bad_scale s)} = Plain_series.bad_scale_def s
(* One year of dates 16 days apart, with any flags, any scale and any sound lists of at most 10,000 images. *)
let (met_series @ total) (cut : bool) (worst : bool) (zeroed : bool) (fit_to : {v : Bigint.t | up_to 0Z v 3Z}) (least : {v : Bigint.t | up_to 2Z v 400Z}) (series_scale : {s : Frac_spec.scale | is_scale s})
    (shots : {l : Asked_spec.shot list | sound_shots l && Bigint.( <= ) (Plain_series.shot_count l) 10_000Z}) (seens : {l : Asked_spec.seen list | sound_seens l && Bigint.( <= ) (Plain_series.seen_count l) 10_000Z}) :
    {u : unit | Heart_laws.is_asked (Asked_spec.Series { Asked_spec.first = 0Z; last = 364Z; step = 16Z; length = 16Z; cut; ahead = 16Z; behind = 16Z; worst; fit_to; least; zeroed; series_scale; shots; seens })} =
  let q = { Asked_spec.first = 0Z; last = 364Z; step = 16Z; length = 16Z; cut; ahead = 16Z; behind = 16Z; worst; fit_to; least; zeroed; series_scale; shots; seens } in
  Heart_laws.is_asked_def (Asked_spec.Series q); Rule_plain.checks_of_def (Asked_spec.Series q); Plain_series.series_checks_def q; Plain.outside_def 0Z 0Z 84_005Z; Plain.outside_def 0Z 364Z 84_005Z; Plain.outside_def 1Z 16Z 366Z; Plain.outside_def 0Z 16Z 366Z;
  Plain.outside_def 0Z fit_to 3Z; Plain.outside_def 2Z least 400Z; met_scale series_scale; no_reason (Plain_series.series_checks q)
(* Rings: one ring more keeps a list sound; and any sound profile of 4 to 64 rings is asked. *)
let (met_ring @ total) (v : {v : Bigint.t option | is_ring v}) (l : {l : Bigint.t option list | not (Plain_rings.bad_ring l)}) : {u : unit | not (Plain_rings.bad_ring (v :: l)) && Plain_rings.ring_count (v :: l) === Bigint.( + ) 1Z (Plain_rings.ring_count l)} =
  Plain_rings.bad_ring_def (v :: l); Plain_rings.ring_count_def (v :: l); ring_met v
let (met_no_ring @ total) (u : unit) : {u : unit | not (Plain_rings.bad_ring []) && Plain_rings.ring_count [] === 0Z && not (Plain_rings.one_missing [])} = Plain_rings.bad_ring_def []; Plain_rings.ring_count_def []; Plain_rings.one_missing_def []
let (met_there @ total) (v : Bigint.t) (l : {l : Bigint.t option list | not (Plain_rings.one_missing l)}) : {u : unit | not (Plain_rings.one_missing (Some v :: l))} = Plain_rings.one_missing_def (Some v :: l); Plain_series.is_gone_def (Some v)
let (met_rings @ total) (threshold : {v : Bigint.t | up_to 1Z v 1_000_000_000_000_000Z}) (degree : {v : Bigint.t | up_to 0Z v 12Z}) (start : Asked_spec.start) (inner : {v : Bigint.t | up_to 0Z v 1_000_000Z}) (width : {v : Bigint.t | up_to 1Z v 1_000_000Z})
    (rings_scale : {s : Frac_spec.scale | is_scale s}) (profile : {l : Bigint.t option list | not (Plain_rings.bad_ring l) && Bigint.( <= ) 4Z (Plain_rings.ring_count l) && Bigint.( <= ) (Plain_rings.ring_count l) 64Z}) :
    {u : unit | Heart_laws.is_asked (Asked_spec.Rings { Asked_spec.threshold; degree; start; inner; width; rings_scale; profile })} =
  let q = { Asked_spec.threshold; degree; start; inner; width; rings_scale; profile } in Heart_laws.is_asked_def (Asked_spec.Rings q); Rule_plain.checks_of_def (Asked_spec.Rings q); Plain_rings.rings_checks_def q;
  Plain.outside_def 1Z threshold 1_000_000_000_000_000Z; Plain.outside_def 0Z degree 12Z; Plain.outside_def 0Z inner 1_000_000Z; Plain.outside_def 1Z width 1_000_000Z; met_scale rings_scale; no_reason (Plain_rings.rings_checks q)
(* Adding [c] to a profile of one ring more. *)
let (met_raised @ total) (v : Bigint.t) (c : Bigint.t) (l : Bigint.t option list) : {u : unit | Raised_laws.all_more (Some v :: l) c === Some (Bigint.( + ) v c) :: Raised_laws.all_more l c && Raised_laws.all_more [] c === []} = Raised_laws.all_more_def (Some v :: l) c; Raised_laws.all_more_def [] c
let (met_cell @ total) (actual : {v : Bigint.t | is_ring (Some v)}) (predicted : {v : Bigint.t | is_ring (Some v)}) (l : {l : Asked_spec.cell list | not (Plain_cells.bad_cell_value l)}) :
    {u : unit | let m = { Asked_spec.actual; predicted } :: l in not (Plain_cells.bad_cell_value m) && Plain_cells.cell_count m === Bigint.( + ) 1Z (Plain_cells.cell_count l) && not (Plain_cells.bad_cell_value []) && Plain_cells.cell_count [] === 0Z} =
  let m = { Asked_spec.actual; predicted } :: l in Plain_cells.bad_cell_value_def m; Plain_cells.bad_cell_value_def []; Plain_cells.cell_count_def m; Plain_cells.cell_count_def []; ring_met (Some actual); ring_met (Some predicted)
let (met_cells @ total) (whole_cell : {v : Bigint.t | up_to 1Z v 1_000_000_000_000_000_000Z}) (at_least : {v : Bigint.t | up_to 2Z v 1_000Z}) (ratio : {s : Frac_spec.scale | is_scale s}) (area : {s : Frac_spec.scale | is_scale s})
    (pairs : {l : Asked_spec.cell list | not (Plain_cells.bad_cell_value l) && Bigint.( <= ) 1Z (Plain_cells.cell_count l) && Bigint.( <= ) (Plain_cells.cell_count l) 1_000Z}) :
    {u : unit | Heart_laws.is_asked (Asked_spec.Cells { Asked_spec.whole_cell; at_least; ratio; area; pairs })} =
  let q = { Asked_spec.whole_cell; at_least; ratio; area; pairs } in Heart_laws.is_asked_def (Asked_spec.Cells q); Rule_plain.checks_of_def (Asked_spec.Cells q); Plain_cells.cells_checks_def q;
  Plain.outside_def 1Z whole_cell 1_000_000_000_000_000_000Z; Plain.outside_def 2Z at_least 1_000Z; met_scale ratio; met_scale area; no_reason (Plain_cells.cells_checks q)
(* Lists of images and of pairs in another order, and each list in its own. *)
let (met_shots_order @ total) (a : Asked_spec.shot) (b : Asked_spec.shot) : {u : unit | Any_order_laws.shots_order [ a; b ] [ b; a ]} @ ghost =
  ghost_ (let m = [ b; a ] in Any_order_laws.shots_order_def [ a; b ] m; Any_order_laws.has_shot_def a m; Any_order_laws.has_shot_def a [ a ]; Any_order_laws.less_shot_def a m; Any_order_laws.less_shot_def a [ a ]; let r = Any_order_laws.less_shot a m in
    Any_order_laws.shots_order_def [ b ] r; Any_order_laws.has_shot_def b r; Any_order_laws.less_shot_def b r; Any_order_laws.shots_order_def [] (Any_order_laws.less_shot b r))
let (met_seens_order @ total) (a : Asked_spec.seen) (b : Asked_spec.seen) : {u : unit | Any_order_laws.seens_order [ a; b ] [ b; a ]} @ ghost =
  ghost_ (let m = [ b; a ] in Any_order_laws.seens_order_def [ a; b ] m; Any_order_laws.has_seen_def a m; Any_order_laws.has_seen_def a [ a ]; Any_order_laws.less_seen_def a m; Any_order_laws.less_seen_def a [ a ]; let r = Any_order_laws.less_seen a m in
    Any_order_laws.seens_order_def [ b ] r; Any_order_laws.has_seen_def b r; Any_order_laws.less_seen_def b r; Any_order_laws.seens_order_def [] (Any_order_laws.less_seen b r))
let (met_cells_order @ total) (a : Asked_spec.cell) (b : Asked_spec.cell) : {u : unit | Any_order_laws.cells_order [ a; b ] [ b; a ]} @ ghost =
  ghost_ (let m = [ b; a ] in Any_order_laws.cells_order_def [ a; b ] m; Any_order_laws.has_cell_def a m; Any_order_laws.has_cell_def a [ a ]; Any_order_laws.less_cell_def a m; Any_order_laws.less_cell_def a [ a ]; let r = Any_order_laws.less_cell a m in
    Any_order_laws.cells_order_def [ b ] r; Any_order_laws.has_cell_def b r; Any_order_laws.less_cell_def b r; Any_order_laws.cells_order_def [] (Any_order_laws.less_cell b r))
(* All values of MODIS times [k]. *)
let (met_times @ total) (k : Bigint.t) (taken : Bigint.t) (v : Bigint.t) (quality : Bigint.t option) (l : Asked_spec.seen list) :
    {u : unit | Unit_laws.all_times k ({ Asked_spec.taken; green = Some v; quality } :: l) === { Asked_spec.taken; green = Some (Bigint.( * ) k v); quality } :: Unit_laws.all_times k l && Unit_laws.all_times k [] === []} =
  Unit_laws.all_times_def k ({ Asked_spec.taken; green = Some v; quality } :: l); Unit_laws.all_times_def k []; Unit_laws.times_k_def k (Some v)
(* Two pairs of whole numbers: their lower numbers are above 0, and E is the square of what the two x are apart. *)
let (met_pairs @ total) (x : Bigint.t) (y : Bigint.t) (v : Bigint.t) (w : Bigint.t) :
    {u : unit | let one (n : Bigint.t) : Frac_spec.frac = { Frac_spec.top = n; low = 1Z } in let l = [ { Line_spec.x = one x; y = one y }; { Line_spec.x = one v; y = one w } ] in Least_laws.proper l && Line_spec.e_of (Line_spec.sums_of l) === Bigint.( * ) (Bigint.( - ) x v) (Bigint.( - ) x v)} =
  let one (n : Bigint.t) : {f : Frac_spec.frac | f === ({ Frac_spec.top = n; low = 1Z })} = { Frac_spec.top = n; low = 1Z } in let p = { Line_spec.x = one x; y = one y } in let q = { Line_spec.x = one v; y = one w } in
  Least_laws.proper_def [ p; q ]; Least_laws.proper_def [ q ]; Least_laws.proper_def []; Line_spec.sums_of_def [ p; q ]; Line_spec.sums_of_def [ q ]; Line_spec.sums_of_def []; Line_spec.no_sums_def (); let s = Line_spec.no_sums () in let r = Line_spec.with_pair q s in
  Line_spec.with_pair_def q s; Line_spec.with_pair_def p r; Line_spec.e_of_def (Line_spec.with_pair p r)
(* A profile of the values of the polynomial [c] of one coefficient. *)
let (met_follows @ total) (c : Bigint.t) (i : Bigint.t) (l : {l : Bigint.t list | Best_laws.follows l [ c ] 1Z (Bigint.( + ) i 1Z)}) : {u : unit | Best_laws.follows (c :: l) [ c ] 1Z i && Best_laws.follows [] [ c ] 1Z i} =
  Best_laws.follows_def (c :: l) [ c ] 1Z i; Best_laws.follows_def [] [ c ] 1Z i; Curve_spec.at_def [ c ] i; Curve_spec.at_def [] i
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat image_fits/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    watershed_texts/*|images/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    *) cp image_fits/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp image_fits/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the second statement has its
# equation above. Question_spec.reply is the one name of the definition that they use without one: [right_values] and [no_other_values] hold it.
"$python" -I -B $native/image_fits/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml common_plain.ml plain_middle.ml plain_line.ml plain_curve.ml plain_series.ml plain_rings.ml plain_cells.ml rule_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml cell_spec.ml window_spec.ml frac_spec.ml line_spec.ml asked_spec.ml curve_spec.ml series_spec.ml cells_spec.ml order_laws.ml least_laws.ml best_line_laws.ml best_laws.ml rings_laws.ml cells_laws.ml any_order_laws.ml unit_laws.ml raised_laws.ml heart_laws.ml -- Question_spec.reply
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only what stands in front of text_laws in order.txt is linked: the definition, the code, and the statements and laws that its proofs name.
cmx=($(for m in $files; do [ "$m" = watershed_texts/text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o image_fits
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/image_fits/$t.py $out/image_fits; done
# A few questions against the program that another author wrote from the words of the rule.
if [ -e $native/image_fits/against_reference.py ] && [ -d $native/../reference/image_fits ]; then "$python" -I -B -X pycache_prefix=$out/none $native/image_fits/against_reference.py 4 50
else echo "no program of another author was compared"; fi
finish
