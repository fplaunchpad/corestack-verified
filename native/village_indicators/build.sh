#!/bin/bash -p
# Checks everything, links the runner to native/build/village_indicators/village_indicators, and tests it. order.txt has the files in their order:
# vox/ is the array library of Vox, zones/ is native/zones, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no words. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings. Called as "bash build.sh" it has read both when it comes
# here. In posix mode [unset] is that of bash all the same, and it takes away the functions that stand for what is used up to [exec].
POSIXLY_CORRECT=1; \unset -f unset set exec exit unalias; unset POSIXLY_CORRECT; set +o posix; unalias -a
unset -f echo command export [ builtin /usr/bin/env /usr/bin/sed /usr/bin/grep; unset CDPATH
path=/opt/homebrew/bin:/usr/bin:/bin; [ "$PATH" = $path ] && same=1 || same=; export PATH=$path
[ $# = 0 ] || { echo "build.sh takes no words"; exit 1; }
case "$HOME$TMPDIR$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ -z "$same" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH=$path VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0"
fi
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/village_indicators; vox=$native/../.tools/vox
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
# The interpreter of trusted.py, marks.py and the tests is the one at this place. It has no checksum, as it is made of many files.
python=/opt/homebrew/bin/python3; [ -z "$PYTHON" ] || [ "$PYTHON" = $python ] || { python=$PYTHON; other="$other python $PYTHON"; }
echo "$python $("$python" -I --version)"
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler, solver or interpreter:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0; }
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec cell_spec rule_spec question_spec text_spec tree sort index scan writing program text_laws plain place_laws refusal_laws cell_laws row_laws village_laws feature_laws height_laws panchayat_laws answer_laws heart_laws whole_laws unique_laws same_laws"
[ "$(tr '\n' ' ' < village_indicators/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/village_indicators/'; grep '^zones/' village_indicators/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / village_indicators/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo said.txt; echo README.md; echo __pycache__)
strange=$(ls -A village_indicators | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in village_indicators zones areas trusted.py said.py $(sed '/^vox/d; s/$/.ml/; /^zones/!s#^#village_indicators/#' village_indicators/order.txt) village_indicators/run.ml village_indicators/said.txt village_indicators/{marks,model,examples,effects,runner_test}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
twice=$(sed 's#.*/##' village_indicators/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat village_indicators/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / village_indicators/order.txt) run; do f=village_indicators/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|class|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' village_indicators/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 village_indicators/run.ml)
[ "${run_sum%% *}" = 8573d3171103c1105b6a505711ca0ead66d60d43ad467b6e3032aa61ba417565 ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# marks.py and said.py could end without an error and look at nothing. These are the checksums of the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "${file##*/} is another one: $sum"; exit 1; }; done <<END
4ba568a110f490d85d1773602d9a93d52a5da8d30b30aa0da705951c83216ac1 village_indicators/marks.py
63381d2231e9ce164bbe4b1d5253c366e2fecd8f6e60c018905ccdbced79a369 said.py
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' village_indicators/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then section 2: that a missing
# value has a reason, and which reason each figure has. Then the limits of the rule. Nothing is opened and each name is in full, so that nothing in the
# other files can stand for something else here.
cat > build/village_indicators/contract.ml <<'END'
let rec (given @ total) (s : string) (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p.Program.from} @ unique) :
    {r : Text_spec.text list | r === Text_spec.answers (Text_spec.lines_from (Vox_string_view.contents s) p.Program.from)} =
  match Program.next s p with Program.Done -> [] | Program.Line (t, later) -> let more = given s later in t :: more
[@@decreases Stdlib.( - ) (Vox_string_view.length s) p.Program.from]
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in r === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l r} =
  let r = given s (Program.first s) in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Whole_laws.all_says_def b (Text_spec.lines_from b 0) e; Text_spec.output_def b); r
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) : {u : unit | x === y} = Same_laws.only_one l x y
let (no_other_lines @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Same_laws.one_cutting b l m)
let (no_other_words @ total) (t : Text_spec.text) (a : {a : Text_spec.text list | Text_laws.is_cut t a}) (b : {b : Text_spec.text list | Text_laws.is_cut t b}) : {u : unit | a === b} = Same_laws.one_cut t a b
let (words_of_a_line @ total) (t : Text_spec.text) (x : {x : Text_spec.text | Whole_laws.line_right t x}) :
    {u : unit | Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare x) (Text_spec.cut (Text_laws.bare x))} = Whole_laws.line_right_def t x
(* A half goes up, also below 0. *)
let (rounded @ total) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) :
    {u : unit | let r = Cell_spec.nearest a b in Bigint.( < ) (Bigint.( - ) (Bigint.( * ) 2Z a) b) (Bigint.( * ) 2Z (Bigint.( * ) r b)) && Bigint.( <= ) (Bigint.( * ) 2Z (Bigint.( * ) r b)) (Bigint.( + ) (Bigint.( * ) 2Z a) b)} =
  Row_laws.nearest_is a b; Plain.is_nearest_def a b (Cell_spec.nearest a b)
(* Every figure of an accepted question is M and has a reason, or is another number and has none. In section 6 the gram panchayat is M exactly in a row of
   kind 3. What [says_missing] asks for stands in words.ml, for each section. *)
let (no_silent_gap @ total) (l : Bigint.t option list) (q : {q : Question_spec.question | Question_spec.read l === Some q && Bigint.( = ) (Question_spec.refusal q) 0Z}) :
    {u : unit | Heart_laws.says_missing (Heart_laws.kind_of q) (Question_spec.answer q)} = Heart_laws.figures_honest l q
(* The reason of each figure, as the first that holds in the order of the rule. Section 3: the figures of a village name their cells in this order. *)
let (reasons_of_a_village @ total) (of_ : Bigint.t) (layer : Cell_spec.layer) (v : Bigint.t) :
    {u : unit | let c (j : Bigint.t) = (Cell_spec.cell layer v j).Cell_spec.why in
      (Rule_spec.of_village 1Z of_ layer v).Cell_spec.reason === (if Bigint.( <> ) (c 0Z) 0Z then c 0Z else if Bigint.( <> ) (c 1Z) 0Z then c 1Z else c 2Z) && (Rule_spec.of_village 2Z of_ layer v).Cell_spec.reason === c 3Z
      && (Rule_spec.of_village 3Z of_ layer v).Cell_spec.reason === (if Bigint.( <> ) (c 0Z) 0Z then c 0Z else c 1Z) && (Rule_spec.of_village 4Z of_ layer v).Cell_spec.reason === c 0Z} = Heart_laws.village_reasons of_ layer v
(* The four of a watershed: the cell of the list, no village in it, and then the villages. *)
let (reasons_3 @ total) (l : Bigint.t option list) (s : {s : Question_spec.section_3 | Question_spec.read l === Some (Question_spec.Villages s) && Bigint.( = ) (Question_spec.refusal (Question_spec.Villages s)) 0Z}) (w : Bigint.t) (rest : Bigint.t list) :
    {u : unit | let list = Cell_spec.cell s.Question_spec.lists w 0Z in
      let why (what : Bigint.t) (layer : Cell_spec.layer) = (let f = Question_spec.of_villages what s.Question_spec.of_ layer (Rule_spec.villages (Cell_spec.entries list)) in
        if Bigint.( <> ) list.Cell_spec.why 0Z then list.Cell_spec.why
        else match f with
          | [] -> 5Z
          | first :: _ -> if Bigint.( = ) s.Question_spec.over 0Z then first.Cell_spec.reason else if Bigint.( = ) s.Question_spec.gaps 1Z && Bigint.( <= ) 1Z (Cell_spec.knowns (Rule_spec.reasons f)) then 0Z else Cell_spec.first_reason (Rule_spec.reasons f)) in
      match Question_spec.watershed s.Question_spec.of_ s.Question_spec.over s.Question_spec.gaps list s.Question_spec.distances s.Question_spec.animals s.Question_spec.people rest with
      | _ :: bank :: _ :: _ :: _ :: cooperative :: _ :: _ :: _ :: animals :: _ :: _ :: _ :: groups :: _ :: _ :: more ->
        bank === why 1Z s.Question_spec.distances && cooperative === why 2Z s.Question_spec.distances && animals === why 3Z s.Question_spec.animals && groups === why 4Z s.Question_spec.people && more === rest
      | _ -> false} =
  let list = Cell_spec.cell s.Question_spec.lists w 0Z in let of_ = s.Question_spec.of_ in let over = s.Question_spec.over in let gaps = s.Question_spec.gaps in
  let d = s.Question_spec.distances in let b = s.Question_spec.animals in let g = s.Question_spec.people in Question_spec.refusal_def (Question_spec.Villages s); Question_spec.zero_or_one_def over; Heart_laws.watershed_told of_ over gaps list d b g rest;
  Heart_laws.at_villages_def 1Z of_ d list; Heart_laws.at_villages_def 2Z of_ d list; Heart_laws.at_villages_def 3Z of_ b list; Heart_laws.at_villages_def 4Z of_ g list;
  Heart_laws.why_over_def over gaps list (Heart_laws.at_villages 1Z of_ d list); Heart_laws.why_over_def over gaps list (Heart_laws.at_villages 2Z of_ d list); Heart_laws.why_over_def over gaps list (Heart_laws.at_villages 3Z of_ b list); Heart_laws.why_over_def over gaps list (Heart_laws.at_villages 4Z of_ g list)
(* Section 4: every figure has reason 1 when the layer is absent, or has lines and none is full, and else none has a reason. *)
let (reasons_4 @ total) (s : Question_spec.section_4) :
    {u : unit | Heart_laws.all_reason (match s.Question_spec.layer with Cell_spec.Absent -> 1Z | Cell_spec.Lines [] -> 0Z | Cell_spec.Lines l -> if Rule_spec.some_full l then 0Z else 1Z) (Question_spec.answer (Question_spec.Features s))} =
  Question_spec.answer_def (Question_spec.Features s); Heart_laws.features_honest s.Question_spec.w s.Question_spec.s s.Question_spec.layer; Rule_spec.is_there_def s.Question_spec.layer
(* Section 5: the mean has the reasons of its places, each [m] and then the area, in the order of [gaps], and then a sum of areas of 0. Behind it relief has
   those of [hi], [lo] and of a [hi] below [lo], and the relative height that of [m] and then that of the mean, watershed after watershed. *)
let (reasons_5 @ total) (l : Bigint.t option list) (s : {s : Question_spec.section_5 | Question_spec.read l === Some (Question_spec.Heights s) && Bigint.( = ) (Question_spec.refusal (Question_spec.Heights s)) 0Z}) :
    {u : unit | let x = Rule_spec.spots s.Question_spec.heights s.Question_spec.areas 1Z s.Question_spec.w in let r = Rule_spec.whys s.Question_spec.weigh x in let nothing = if Bigint.( = ) (Rule_spec.weights s.Question_spec.weigh x) 0Z then 5Z else 0Z in
      match Question_spec.answer (Question_spec.Heights s) with
      | _ :: mean :: _ :: _ :: rest ->
        mean === (if Bigint.( = ) s.Question_spec.gaps 1Z && Bigint.( <= ) 1Z (Cell_spec.knowns r) then nothing else if Bigint.( <> ) (Cell_spec.first_reason r) 0Z then Cell_spec.first_reason r else nothing) && Heart_laws.pairs_reason mean x rest
      | _ -> false} =
  Place_laws.read_stands l; Height_laws.fits_def l s; Question_spec.answer_def (Question_spec.Heights s); Heart_laws.tehsil_honest l s; Heart_laws.some_spots s; Heart_laws.mean_reason s.Question_spec.gaps s.Question_spec.weigh (Rule_spec.spots s.Question_spec.heights s.Question_spec.areas 1Z s.Question_spec.w)
let (reasons_of_a_place @ total) (mean : Bigint.t) (weigh : Bigint.t) (x : Rule_spec.spot) :
    {u : unit | let or_ (a : Bigint.t) (b : Bigint.t) = (if Bigint.( <> ) a 0Z then a else b) in let m = x.Rule_spec.mean.Cell_spec.why in
      Rule_spec.why_spot weigh x === or_ m (if Bigint.( = ) weigh 1Z then x.Rule_spec.area.Cell_spec.why else 0Z) && Heart_laws.why_relative mean x === or_ m mean
      && Heart_laws.why_relief x === or_ x.Rule_spec.hi.Cell_spec.why (or_ x.Rule_spec.lo.Cell_spec.why (if Bigint.( < ) (Cell_spec.num x.Rule_spec.hi) (Cell_spec.num x.Rule_spec.lo) then 5Z else 0Z))} =
  Rule_spec.why_spot_def weigh x; Heart_laws.why_relative_def mean x; Heart_laws.why_relief_def x; Cell_spec.first_missing_def [ x.Rule_spec.mean; x.Rule_spec.area ]; Cell_spec.first_missing_def [ x.Rule_spec.area ]; Cell_spec.first_missing_def [ x.Rule_spec.mean ]; Cell_spec.first_missing_def []
(* {1 Limits of the rule, written out}  Section 7: what refuses each question, in this order, and nothing else does. *)
let (refused @ total) (q : Question_spec.question) :
    {u : unit | let from (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) = Bigint.( <= ) low v && Bigint.( <= ) v high in let choice (v : Bigint.t) = Bigint.( = ) v 0Z || Bigint.( = ) v 1Z in
      let argument, size, range = (match q with
        | Question_spec.Villages s ->
          not (choice s.Question_spec.of_ && choice s.Question_spec.over && choice s.Question_spec.gaps && Question_spec.all_from_to 1Z s.Question_spec.w s.Question_spec.asked),
          Bigint.( < ) 100_000Z s.Question_spec.w || not (Question_spec.layer_small s.Question_spec.lists) || not (Question_spec.layer_small s.Question_spec.distances) || not (Question_spec.layer_small s.Question_spec.animals) || not (Question_spec.layer_small s.Question_spec.people),
          not (Question_spec.layer_right Question_spec.Lists s.Question_spec.lists) || not (Question_spec.layer_right Question_spec.Distances s.Question_spec.distances) || not (Question_spec.layer_right Question_spec.Animals s.Question_spec.animals) || not (Question_spec.layer_right Question_spec.People s.Question_spec.people)
        | Question_spec.Features s ->
          not (from 0Z s.Question_spec.s 1_000Z) || s.Question_spec.odd_w, not (from 1Z s.Question_spec.w 100_000Z) || not (Question_spec.layer_small s.Question_spec.layer), not (Question_spec.layer_right (Question_spec.Kinds s.Question_spec.s) s.Question_spec.layer)
        | Question_spec.Heights s ->
          let by_area = Bigint.( = ) s.Question_spec.weigh 1Z in
          not (choice s.Question_spec.gaps && choice s.Question_spec.weigh) || s.Question_spec.odd_w,
          not (from 1Z s.Question_spec.w 100_000Z) || not (Question_spec.layer_small s.Question_spec.heights) || (by_area && not (Question_spec.layer_small s.Question_spec.areas)),
          not (Question_spec.layer_right Question_spec.Height s.Question_spec.heights) || (by_area && not (Question_spec.layer_right Question_spec.Areas s.Question_spec.areas))
        | Question_spec.Panchayats s ->
          false, Bigint.( < ) 10_000_000Z (Cell_spec.length s.Question_spec.ours) || Bigint.( < ) 10_000_000Z (Question_spec.how_many s.Question_spec.source), s.Question_spec.odd || not (Question_spec.none_odd s.Question_spec.source)) in
      Question_spec.refusal q === (if argument then 11Z else if size then 12Z else if range then 13Z else 0Z)} =
  Question_spec.refusal_def q;
  match q with
  | Question_spec.Villages s -> Question_spec.zero_or_one_def s.Question_spec.of_; Question_spec.zero_or_one_def s.Question_spec.over; Question_spec.zero_or_one_def s.Question_spec.gaps
  | Question_spec.Features s -> Question_spec.from_to_def 0Z s.Question_spec.s 1_000Z; Question_spec.from_to_def 1Z s.Question_spec.w 100_000Z
  | Question_spec.Heights s -> Question_spec.zero_or_one_def s.Question_spec.gaps; Question_spec.zero_or_one_def s.Question_spec.weigh; Question_spec.from_to_def 1Z s.Question_spec.w 100_000Z
  | Question_spec.Panchayats _ -> ()
(* 10,000,000 lines in each layer, and 1,000 entries in a list, in each line. *)
let (sizes_are @ total) (x : Cell_spec.line) (l : Cell_spec.line list) (v : Cell_spec.value) (e : Bigint.t list) (f : Cell_spec.value list) :
    {u : unit | Question_spec.layer_small (Cell_spec.Lines l) === (Bigint.( <= ) (Question_spec.how_many l) 10_000_000Z && Question_spec.lines_short l) && Question_spec.how_many (x :: l) === Bigint.( + ) 1Z (Question_spec.how_many l)
      && Question_spec.lines_short (x :: l) === (Question_spec.values_short x.Cell_spec.fields && Question_spec.lines_short l) && Question_spec.values_short (v :: f) === (Question_spec.value_short v && Question_spec.values_short f)
      && Question_spec.value_short (Cell_spec.Entries e) === Bigint.( <= ) (Cell_spec.length e) 1_000Z} =
  Question_spec.layer_small_def (Cell_spec.Lines l); Question_spec.how_many_def (x :: l); Question_spec.lines_short_def (x :: l); Question_spec.values_short_def (v :: f); Question_spec.value_short_def (Cell_spec.Entries e)
(* Section 1: the range of a known number in each layer. In a layer of features field 0 is [full], and the others the sector, from 1 to S. M is in each range,
   but [full] is never M. *)
let (ranges_are @ total) (s : Bigint.t) (j : Bigint.t) (v : Bigint.t) :
    {u : unit | let from (low : Bigint.t) (high : Bigint.t) = Bigint.( <= ) low v && Bigint.( <= ) v high in let right (k : Question_spec.topic) = Question_spec.value_right k j (Cell_spec.Num v) in let blank (k : Question_spec.topic) = Question_spec.value_right k j Cell_spec.Blank in
      right Question_spec.Lists && right Question_spec.Distances === from 0Z 100_000_000Z && right Question_spec.Animals === from 0Z 10_000_000Z && right Question_spec.People === from 0Z 10_000Z
      && right (Question_spec.Kinds s) === (if Bigint.( = ) j 0Z then from 0Z 1Z else from 1Z s) && right Question_spec.Height === from (-1_000_000Z) 10_000_000Z && right Question_spec.Areas === from 0Z 10_000_000_000_000Z
      && blank Question_spec.Lists && blank Question_spec.Distances && blank Question_spec.Animals && blank Question_spec.People && blank Question_spec.Height && blank Question_spec.Areas && blank (Question_spec.Kinds s) === Bigint.( <> ) j 0Z} =
  Question_spec.from_to_def 0Z v 100_000_000Z; Question_spec.from_to_def 0Z v 10_000_000Z; Question_spec.from_to_def 0Z v 10_000Z; Question_spec.from_to_def 0Z v 1Z; Question_spec.from_to_def 1Z v s; Question_spec.from_to_def (-1_000_000Z) v 10_000_000Z; Question_spec.from_to_def 0Z v 10_000_000_000_000Z;
  Question_spec.value_right_def Question_spec.Lists j (Cell_spec.Num v); Question_spec.value_right_def Question_spec.Lists j Cell_spec.Blank; Question_spec.value_right_def Question_spec.Distances j (Cell_spec.Num v); Question_spec.value_right_def Question_spec.Distances j Cell_spec.Blank; Question_spec.value_right_def Question_spec.Animals j (Cell_spec.Num v); Question_spec.value_right_def Question_spec.Animals j Cell_spec.Blank; Question_spec.value_right_def Question_spec.People j (Cell_spec.Num v); Question_spec.value_right_def Question_spec.People j Cell_spec.Blank; Question_spec.value_right_def (Question_spec.Kinds s) j (Cell_spec.Num v); Question_spec.value_right_def (Question_spec.Kinds s) j Cell_spec.Blank; Question_spec.value_right_def Question_spec.Height j (Cell_spec.Num v); Question_spec.value_right_def Question_spec.Height j Cell_spec.Blank; Question_spec.value_right_def Question_spec.Areas j (Cell_spec.Num v); Question_spec.value_right_def Question_spec.Areas j Cell_spec.Blank
(* Each line and each field is held to its range, wherever it stands, and a key is 1 or more. *)
let (ranges_hold @ total) (k : Question_spec.topic) (j : Bigint.t) (x : Cell_spec.line) (l : Cell_spec.line list) (c : Cell_spec.value) (f : Cell_spec.value list) :
    {u : unit | Question_spec.layer_right k (Cell_spec.Lines l) === Question_spec.lines_right k l && Question_spec.lines_right k (x :: l) === (not x.Cell_spec.odd && Bigint.( <= ) 1Z x.Cell_spec.key && Question_spec.values_right k 0Z x.Cell_spec.fields && Question_spec.lines_right k l)
      && Question_spec.values_right k j (c :: f) === (Question_spec.value_right k j c && Question_spec.values_right k (Bigint.( + ) j 1Z) f)} =
  Question_spec.layer_right_def k (Cell_spec.Lines l); Question_spec.lines_right_def k (x :: l); Question_spec.values_right_def k j (c :: f)
(* {1 The types}  A type could carry a condition, and then a law about all its things would be about the few that it leaves. A thing of each type that a law
   ranges over can be made from any parts, and those with several forms have no others than these. *)
let (any_characters @ total) (l : char iarray) : {r : Text_spec.characters | r === l} = l
let (any_text @ total) (l : int list) : {r : Text_spec.text | r === l} = l
let (any_word @ total) (v : Bigint.t option) : {r : Question_spec.word | r === v} = v
let (any_value @ total) (v : Bigint.t) (l : Bigint.t list) : Cell_spec.value list = [ Cell_spec.Blank; Cell_spec.Num v; Cell_spec.Entries l ]
let (forms_of_values @ total) (v : Cell_spec.value) : int = match v with Cell_spec.Blank -> 0 | Cell_spec.Num _ -> 1 | Cell_spec.Entries _ -> 2
let (any_line @ total) (key : Bigint.t) (fields : Cell_spec.value list) (odd : bool) : {r : Cell_spec.line | r.Cell_spec.key = key && r.Cell_spec.fields === fields && r.Cell_spec.odd = odd} = { Cell_spec.key; fields; odd }
let (any_layer @ total) (l : Cell_spec.line list) : Cell_spec.layer list = [ Cell_spec.Absent; Cell_spec.Lines l ]
let (forms_of_layers @ total) (l : Cell_spec.layer) : int = match l with Cell_spec.Absent -> 0 | Cell_spec.Lines _ -> 1
let (any_cell @ total) (value : Cell_spec.value) (why : Bigint.t) : {r : Cell_spec.cell | r.Cell_spec.value === value && r.Cell_spec.why = why} = { Cell_spec.value; why }
let (any_figure @ total) (v : Bigint.t) (reason : Bigint.t) : {r : Cell_spec.figure | r.Cell_spec.v = v && r.Cell_spec.reason = reason} = { Cell_spec.v; reason }
let (any_spot @ total) (lo : Cell_spec.cell) (hi : Cell_spec.cell) (mean : Cell_spec.cell) (area : Cell_spec.cell) :
    {r : Rule_spec.spot | r.Rule_spec.lo === lo && r.Rule_spec.hi === hi && r.Rule_spec.mean === mean && r.Rule_spec.area === area} = { Rule_spec.lo; hi; mean; area }
let (any_row @ total) (kind : Bigint.t) (village : Bigint.t) (gp : Bigint.t) :
    {r : Rule_spec.row | r.Rule_spec.kind = kind && r.Rule_spec.at.Rule_spec.village = village && r.Rule_spec.at.Rule_spec.gp = gp} = { Rule_spec.kind; at = { Rule_spec.village; gp } }
let (any_pair @ total) (village : Bigint.t) (gp : Bigint.t) : {r : Rule_spec.pair | r.Rule_spec.village = village && r.Rule_spec.gp = gp} = { Rule_spec.village; gp }
let (any_section_3 @ total) (of_ : Bigint.t) (over : Bigint.t) (gaps : Bigint.t) (w : Bigint.t) (asked : Bigint.t list) (lists : Cell_spec.layer) (distances : Cell_spec.layer) (animals : Cell_spec.layer) (people : Cell_spec.layer) :
    {r : Question_spec.section_3 | r.Question_spec.of_ = of_ && r.Question_spec.over = over && r.Question_spec.gaps = gaps && r.Question_spec.w = w && r.Question_spec.asked === asked && r.Question_spec.lists === lists && r.Question_spec.distances === distances
      && r.Question_spec.animals === animals && r.Question_spec.people === people} = { Question_spec.of_; over; gaps; w; asked; lists; distances; animals; people }
let (any_section_4 @ total) (s : Bigint.t) (w : Bigint.t) (odd_w : bool) (layer : Cell_spec.layer) :
    {r : Question_spec.section_4 | r.Question_spec.s = s && r.Question_spec.w = w && r.Question_spec.odd_w = odd_w && r.Question_spec.layer === layer} = { Question_spec.s; w; odd_w; layer }
let (any_section_5 @ total) (gaps : Bigint.t) (weigh : Bigint.t) (w : Bigint.t) (odd_w : bool) (heights : Cell_spec.layer) (areas : Cell_spec.layer) :
    {r : Question_spec.section_5 | r.Question_spec.gaps = gaps && r.Question_spec.weigh = weigh && r.Question_spec.w = w && r.Question_spec.odd_w = odd_w && r.Question_spec.heights === heights && r.Question_spec.areas === areas} =
  { Question_spec.gaps; weigh; w; odd_w; heights; areas }
let (any_section_6 @ total) (ours : Bigint.t list) (odd : bool) (source : Cell_spec.line list) :
    {r : Question_spec.section_6 | r.Question_spec.ours === ours && r.Question_spec.odd = odd && r.Question_spec.source === source} = { Question_spec.ours; odd; source }
let (any_question @ total) (a : Question_spec.section_3) (b : Question_spec.section_4) (c : Question_spec.section_5) (d : Question_spec.section_6) : Question_spec.question list =
  [ Question_spec.Villages a; Question_spec.Features b; Question_spec.Heights c; Question_spec.Panchayats d ]
let (forms_of_questions @ total) (q : Question_spec.question) : int = match q with Question_spec.Villages _ -> 3 | Question_spec.Features _ -> 4 | Question_spec.Heights _ -> 5 | Question_spec.Panchayats _ -> 6
let (any_topic @ total) (s : Bigint.t) : Question_spec.topic list = [ Question_spec.Lists; Question_spec.Distances; Question_spec.Animals; Question_spec.People; Question_spec.Kinds s; Question_spec.Height; Question_spec.Areas ]
let (forms_of_topics @ total) (k : Question_spec.topic) : int =
  match k with Question_spec.Lists -> 1 | Question_spec.Distances -> 2 | Question_spec.Animals -> 3 | Question_spec.People -> 4 | Question_spec.Kinds _ -> 5 | Question_spec.Height -> 6 | Question_spec.Areas -> 7
let (any_split @ total) (a : Bigint.t option list) (b : Bigint.t option list) (x : Cell_spec.line) (l : Cell_spec.line list) (y : Cell_spec.layer) :
    Question_spec.split list * Question_spec.line_read list * Question_spec.lines_read list * Question_spec.layer_read list =
  ([ Question_spec.Split (a, b); Question_spec.Short ], [ Question_spec.Line (x, b); Question_spec.No_line ], [ Question_spec.Lines_of (l, b); Question_spec.No_lines ], [ Question_spec.Layer (y, b); Question_spec.No_layer ])
let (forms_of_splits @ total) (a : Question_spec.split) (b : Question_spec.line_read) (c : Question_spec.lines_read) (d : Question_spec.layer_read) : bool list =
  [ (match a with Question_spec.Split (_, _) -> true | Question_spec.Short -> false); (match b with Question_spec.Line (_, _) -> true | Question_spec.No_line -> false);
    (match c with Question_spec.Lines_of (_, _) -> true | Question_spec.No_lines -> false); (match d with Question_spec.Layer (_, _) -> true | Question_spec.No_layer -> false) ]
let (any_view @ total) (l : Bigint.t option list) (p : Bigint.t) (f : Bigint.t) (key : Bigint.t) : {r : Plain.view | r.Plain.l === l && r.Plain.p = p && r.Plain.f = f && r.Plain.key = key} = { Plain.l; p; f; key }
let (any_triple @ total) (k : Bigint.t) (v : Bigint.t) (g : Bigint.t) : {r : Plain.triple | r.Plain.k = k && r.Plain.v = v && r.Plain.g = g} = { Plain.k; v; g }
let (any_sort @ total) (d : Bigint.t) : Text_laws.sort list = [ Text_laws.Between; Text_laws.Feed; Text_laws.Minus; Text_laws.Digit d; Text_laws.Other ]
let (forms_of_sorts @ total) (s : Text_laws.sort) : int = match s with Text_laws.Between -> 0 | Text_laws.Feed -> 1 | Text_laws.Minus -> 2 | Text_laws.Digit _ -> 3 | Text_laws.Other -> 4
let (any_place @ total) (from : int) : {r : Program.place | r.Program.from = from} = { Program.from }
let (any_step @ total) (t : Text_spec.text) (p : Program.place) : Program.step list = [ Program.Done; Program.Line (t, p) ]
let (forms_of_steps @ total) (s : Program.step) : int = match s with Program.Done -> 0 | Program.Line (_, _) -> 1
END
# What each word of the second statement and of the definition means, as an equation: plain.ml, whole_laws.ml, heart_laws.ml, cell_spec.ml, rule_spec.ml and
# question_spec.ml, and in letters.ml the words about characters, which are numbers of the machine: text_spec.ml, program.ml and text_laws.ml. So a word that
# says less, or that says something else in the definition and in the second statement alike, ends the build. Only Bigint of the library of OCaml is opened.
cat > build/village_indicators/words.ml <<'END'
open Bigint
(* Plain: the numbers of a line and of its answer. *)
let (gone_is @ total) (u : unit) : {u : unit | Plain.gone () === (-1_000_000_000_000Z)} = ()
let (amount_is @ total) (l : t option list) : {u : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)} = Plain.amount_def l
let (number_at_is @ total) (l : t option list) (i : t) : {u : unit | Plain.number_at l i === (match l with [] -> 0Z | w :: rest -> if i <= 0Z then (match w with None -> Plain.gone () | Some v -> v) else Plain.number_at rest (i - 1Z))} = Plain.number_at_def l i
let (odd_at_is @ total) (l : t option list) (i : t) : {u : unit | Plain.odd_at l i === (match l with [] -> false | w :: rest -> if i <= 0Z then (match w with None -> true | Some _ -> false) else Plain.odd_at rest (i - 1Z))} = Plain.odd_at_def l i
let (size_is @ total) (a : t list) : {u : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (out_is @ total) (a : t list) (i : t) : {u : unit | Plain.out a i === (match a with [] -> 0Z | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (outside_is @ total) (low : t) (v : t) (high : t) : {u : unit | Plain.outside low v high === (v < low || high < v)} = ()
let (behind_line_is @ total) (l : t option list) (p : t) (f : t) : {u : unit | Plain.behind_line l p f === (if not (f < 0Z) then (if Plain.amount l < p + 1Z + f then -1Z else p + 1Z + f)
      else
      let count = Plain.number_at l (p + 1Z) in
      if Plain.amount l <= p + 1Z || Plain.odd_at l (p + 1Z) then -1Z
      else if count = Plain.gone () then p + 2Z
      else if count < 0Z || Plain.amount l < p + 2Z + count then -1Z
      else p + 2Z + count)} = Plain.behind_line_def l p f
let (behind_lines_is @ total) (l : t option list) (p : t) (f : t) (m : t) : {u : unit | Plain.behind_lines l p f m === (if m <= 0Z then p else let next = Plain.behind_line l p f in if next < 0Z then -1Z else Plain.behind_lines l next f (m - 1Z))} = Plain.behind_lines_def l p f m
let (behind_layer_is @ total) (l : t option list) (p : t) (f : t) : {u : unit | Plain.behind_layer l p f === (if p < 0Z || Plain.amount l <= p || Plain.odd_at l p then -1Z
      else if Plain.number_at l p = 0Z then p + 1Z
      else if Plain.number_at l p <> 1Z || Plain.amount l <= p + 1Z || Plain.odd_at l (p + 1Z) || Plain.number_at l (p + 1Z) < 0Z then -1Z
      else Plain.behind_lines l (p + 2Z) f (Plain.number_at l (p + 1Z)))} = Plain.behind_layer_def l p f
let (lists_from_is @ total) (l : t option list) : {u : unit | Plain.lists_from l === (6Z + Plain.number_at l 5Z)} = Plain.lists_from_def l
let (distances_from_is @ total) (l : t option list) : {u : unit | Plain.distances_from l === (Plain.behind_layer l (Plain.lists_from l) (-1Z))} = Plain.distances_from_def l
let (animals_from_is @ total) (l : t option list) : {u : unit | Plain.animals_from l === (Plain.behind_layer l (Plain.distances_from l) 4Z)} = Plain.animals_from_def l
let (people_from_is @ total) (l : t option list) : {u : unit | Plain.people_from l === (Plain.behind_layer l (Plain.animals_from l) 2Z)} = Plain.people_from_def l
let (areas_from_is @ total) (l : t option list) : {u : unit | Plain.areas_from l === (Plain.behind_layer l 4Z 3Z)} = Plain.areas_from_def l
let (source_from_is @ total) (l : t option list) : {u : unit | Plain.source_from l === (3Z + Plain.number_at l 1Z)} = Plain.source_from_def l
let (is_question_is @ total) (l : t option list) : {u : unit | Plain.is_question l === (let kind = Plain.number_at l 0Z in let n = Plain.amount l in
      if kind = 3Z then not (Plain.odd_at l 5Z) && 1Z <= Plain.number_at l 5Z && Plain.behind_layer l (Plain.people_from l) 1Z = n
      else if kind = 4Z then Plain.behind_layer l 3Z 2Z = n
      else if kind = 5Z then Plain.behind_layer l (Plain.areas_from l) 1Z = n
      else
      kind = 6Z && not (Plain.odd_at l 1Z) && 0Z <= Plain.number_at l 1Z && Plain.source_from l <= n && not (Plain.odd_at l (Plain.source_from l - 1Z)) && 0Z <= Plain.number_at l (Plain.source_from l - 1Z)
      && Plain.behind_lines l (Plain.source_from l) 1Z (Plain.number_at l (Plain.source_from l - 1Z)) = n)} = Plain.is_question_def l
let (some_outside_is @ total) (l : t option list) (i : t) (stop : t) (low : t) (high : t) : {u : unit | Plain.some_outside l i stop low high === (i < stop && (Plain.outside low (Plain.number_at l i) high || Plain.some_outside l (i + 1Z) stop low high))} = Plain.some_outside_def l i stop low high
let (some_long_is @ total) (l : t option list) (p : t) (m : t) : {u : unit | Plain.some_long l p m === (0Z < m && (1_000Z < Plain.number_at l (p + 1Z) || Plain.some_long l (Plain.behind_line l p (-1Z)) (m - 1Z)))} = Plain.some_long_def l p m
let (too_many_is @ total) (l : t option list) (p : t) : {u : unit | Plain.too_many l p === (Plain.number_at l p <> 0Z && 10_000_001Z <= Plain.number_at l (p + 1Z))} = Plain.too_many_def l p
let (lowest_is @ total) (which : t) (j : t) : {u : unit | Plain.lowest which j === (if which = 6Z then -1_000_000Z else if which = 5Z && 1Z <= j then 1Z else 0Z)} = Plain.lowest_def which j
let (highest_is @ total) (which : t) (j : t) (sectors : t) : {u : unit | Plain.highest which j sectors === (if which = 2Z then 100_000_000Z else if which = 3Z || which = 6Z then 10_000_000Z else if which = 4Z then 10_000Z
      else if which = 7Z then 10_000_000_000_000Z else if j <= 0Z then 1Z else sectors)} = Plain.highest_def which j sectors
let (bad_value_is @ total) (l : t option list) (i : t) (which : t) (j : t) (sectors : t) : {u : unit | Plain.bad_value l i which j sectors === (if Plain.number_at l i = Plain.gone () then which = 5Z && j = 0Z else Plain.outside (Plain.lowest which j) (Plain.number_at l i) (Plain.highest which j sectors))} = Plain.bad_value_def l i which j sectors
let (some_bad_is @ total) (l : t option list) (i : t) (stop : t) (which : t) (j : t) (sectors : t) : {u : unit | Plain.some_bad l i stop which j sectors === (i < stop && (Plain.bad_value l i which j sectors || Plain.some_bad l (i + 1Z) stop which (j + 1Z) sectors))} = Plain.some_bad_def l i stop which j sectors
let (some_odd_word_is @ total) (l : t option list) (i : t) (stop : t) : {u : unit | Plain.some_odd_word l i stop === (i < stop && (Plain.odd_at l i || Plain.some_odd_word l (i + 1Z) stop))} = Plain.some_odd_word_def l i stop
let (some_bad_line_is @ total) (l : t option list) (p : t) (f : t) (m : t) (which : t) (sectors : t) : {u : unit | Plain.some_bad_line l p f m which sectors === (0Z < m
      && (Plain.number_at l p <= 0Z || Plain.some_odd_word l p (Plain.behind_line l p f) || (which <> 1Z && Plain.some_bad l (p + 1Z) (Plain.behind_line l p f) which 0Z sectors) || Plain.some_bad_line l (Plain.behind_line l p f) f (m - 1Z) which sectors))} = Plain.some_bad_line_def l p f m which sectors
let (bad_layer_is @ total) (l : t option list) (p : t) (f : t) (which : t) (sectors : t) : {u : unit | Plain.bad_layer l p f which sectors === (Plain.number_at l p <> 0Z && Plain.some_bad_line l (p + 2Z) f (Plain.number_at l (p + 1Z)) which sectors)} = Plain.bad_layer_def l p f which sectors
let (wrong_is @ total) (l : t option list) (why : t) : {u : unit | Plain.wrong l why === (let kind = Plain.number_at l 0Z in let v (i : t) = Plain.number_at l i in
      if kind = 3Z then
      (if why = 11Z then Plain.outside 0Z (v 1Z) 1Z || Plain.outside 0Z (v 2Z) 1Z || Plain.outside 0Z (v 3Z) 1Z || Plain.some_outside l 6Z (Plain.lists_from l) 1Z (v 4Z)
      else if why = 12Z then
      100_001Z <= v 4Z || Plain.too_many l (Plain.lists_from l) || (v (Plain.lists_from l) <> 0Z && Plain.some_long l (Plain.lists_from l + 2Z) (v (Plain.lists_from l + 1Z)))
      || Plain.too_many l (Plain.distances_from l) || Plain.too_many l (Plain.animals_from l) || Plain.too_many l (Plain.people_from l)
      else
      why = 13Z && (Plain.bad_layer l (Plain.lists_from l) (-1Z) 1Z 0Z || Plain.bad_layer l (Plain.distances_from l) 4Z 2Z 0Z || Plain.bad_layer l (Plain.animals_from l) 2Z 3Z 0Z || Plain.bad_layer l (Plain.people_from l) 1Z 4Z 0Z))
      else if kind = 4Z then
      (if why = 11Z then Plain.outside 0Z (v 1Z) 1_000Z || Plain.odd_at l 2Z
      else if why = 12Z then Plain.outside 1Z (v 2Z) 100_000Z || Plain.too_many l 3Z
      else why = 13Z && Plain.bad_layer l 3Z 2Z 5Z (v 1Z))
      else if kind = 5Z then
      (if why = 11Z then Plain.outside 0Z (v 1Z) 1Z || Plain.outside 0Z (v 2Z) 1Z || Plain.odd_at l 3Z
      else if why = 12Z then Plain.outside 1Z (v 3Z) 100_000Z || Plain.too_many l 4Z || (v 2Z = 1Z && Plain.too_many l (Plain.areas_from l))
      else why = 13Z && (Plain.bad_layer l 4Z 3Z 6Z 0Z || (v 2Z = 1Z && Plain.bad_layer l (Plain.areas_from l) 1Z 7Z 0Z)))
      else
      (if why = 11Z then false
      else if why = 12Z then 10_000_001Z <= v 1Z || 10_000_001Z <= v (Plain.source_from l - 1Z)
      else why = 13Z && (Plain.some_odd_word l 2Z (Plain.source_from l - 1Z) || Plain.some_odd_word l (Plain.source_from l) (Plain.amount l))))} = Plain.wrong_def l why
let (none_holds_is @ total) (l : t option list) (from : t) (last : t) : {u : unit | Plain.none_holds l from last === (last < from || (not (Plain.wrong l from) && Plain.none_holds l (from + 1Z) last))} = Plain.none_holds_def l from last
let (is_refused_is @ total) (l : t option list) (why : t) : {u : unit | Plain.is_refused l why === (11Z <= why && why <= 13Z && Plain.wrong l why && Plain.none_holds l 11Z (why - 1Z))} = Plain.is_refused_def l why
let (is_accepted_is @ total) (l : t option list) : {u : unit | Plain.is_accepted l === (Plain.none_holds l 11Z 13Z)} = Plain.is_accepted_def l
let (last_line_is @ total) (l : t option list) (p : t) (f : t) (m : t) (key : t) : {u : unit | Plain.last_line l p f m key === (if m <= 0Z then -1Z else let later = Plain.last_line l (Plain.behind_line l p f) f (m - 1Z) key in if 0Z <= later then later else if Plain.number_at l p = key then p else -1Z)} = Plain.last_line_def l p f m key
let (home_is @ total) (v : Plain.view) : {u : unit | Plain.home v === (Plain.last_line v.l (v.p + 2Z) v.f (Plain.number_at v.l (v.p + 1Z)) v.key)} = Plain.home_def v
let (runs_differ_is @ total) (l : t option list) (i : t) (k : t) (n : t) : {u : unit | Plain.runs_differ l i k n === (0Z < n && (Plain.number_at l i <> Plain.number_at l k || Plain.runs_differ l (i + 1Z) (k + 1Z) (n - 1Z)))} = Plain.runs_differ_def l i k n
let (field_differs_is @ total) (l : t option list) (f : t) (j : t) (q : t) (h : t) : {u : unit | Plain.field_differs l f j q h === (Plain.number_at l (q + 1Z + j) <> Plain.number_at l (h + 1Z + j) || (f < 0Z && Plain.runs_differ l (q + 2Z) (h + 2Z) (Plain.number_at l (h + 1Z))))} = Plain.field_differs_def l f j q h
let (some_other_is @ total) (l : t option list) (p : t) (f : t) (m : t) (key : t) (j : t) (h : t) : {u : unit | Plain.some_other l p f m key j h === (0Z < m && ((Plain.number_at l p = key && Plain.field_differs l f j p h) || Plain.some_other l (Plain.behind_line l p f) f (m - 1Z) key j h))} = Plain.some_other_def l p f m key j h
let (seen_is @ total) (v : Plain.view) (j : t) : {u : unit | Plain.seen v j === (Plain.number_at v.l (Plain.home v + 1Z + j))} = Plain.seen_def v j
let (why_is @ total) (v : Plain.view) (j : t) : {u : unit | Plain.why v j === (if Plain.number_at v.l v.p = 0Z then 1Z
      else if Plain.home v < 0Z then 2Z
      else if Plain.some_other v.l (v.p + 2Z) v.f (Plain.number_at v.l (v.p + 1Z)) v.key j (Plain.home v) then 3Z
      else if Plain.seen v j = Plain.gone () then 4Z
      else 0Z)} = Plain.why_def v j
let (or_else_is @ total) (r : t) (s : t) : {u : unit | Plain.or_else r s === (if r = 0Z then s else r)} = ()
let (is_figure_is @ total) (a : t list) (o : t) (reason : t) (v : t) : {u : unit | Plain.is_figure a o reason v === (Plain.out a (o + 1Z) = reason && Plain.out a o = (if reason = 0Z then v else Plain.gone ()))} = Plain.is_figure_def a o reason v
let (is_nearest_is @ total) (p : t) (q : t) (r : t) : {u : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (is_quotient_is @ total) (a : t list) (o : t) (reason : t) (p : t) (q : t) : {u : unit | Plain.is_quotient a o reason p q === (Plain.out a (o + 1Z) = reason && (if reason = 0Z then Plain.is_nearest p q (Plain.out a o) else Plain.out a o = Plain.gone ()))} = Plain.is_quotient_def a o reason p q
let (village_at_is @ total) (y : Plain.view) (i : t) : {u : unit | Plain.village_at y i === ({ Plain.l = y.l; p = y.p; f = y.f; key = Plain.number_at y.l i })} = Plain.village_at_def y i
let (village_why_is @ total) (what : t) (y : Plain.view) : {u : unit | Plain.village_why what y === (if what = 1Z then Plain.or_else (Plain.why y 0Z) (Plain.or_else (Plain.why y 1Z) (Plain.why y 2Z)) else if what = 2Z then Plain.why y 3Z else if what = 3Z then Plain.or_else (Plain.why y 0Z) (Plain.why y 1Z) else Plain.why y 0Z)} = Plain.village_why_def what y
let (village_value_is @ total) (what : t) (is_any : bool) (y : Plain.view) : {u : unit | Plain.village_value what is_any y === (let a = Plain.seen y 0Z in let b = Plain.seen y 1Z in let c = Plain.seen y 2Z in
      if what = 1Z then
      (if is_any then (if a <= b && a <= c then a else if b <= c then b else c) else if b <= a && c <= a then a else if c <= b then b else c)
      else if what = 2Z then Plain.seen y 3Z
      else if what = 3Z then b + a * 3Z
      else a)} = Plain.village_value_def what is_any y
let (comes_again_is @ total) (l : t option list) (v : t) (i : t) (stop : t) : {u : unit | Plain.comes_again l v i stop === (i < stop && (Plain.number_at l i = v || Plain.comes_again l v (i + 1Z) stop))} = Plain.comes_again_def l v i stop
let (count_all_is @ total) (l : t option list) (i : t) (stop : t) : {u : unit | Plain.count_all l i stop === (if stop <= i then 0Z else Plain.count_all l (i + 1Z) stop + (if Plain.number_at l i < 1Z || Plain.comes_again l (Plain.number_at l i) (i + 1Z) stop then 0Z else 1Z))} = Plain.count_all_def l i stop
let (count_known_is @ total) (what : t) (y : Plain.view) (i : t) (stop : t) : {u : unit | Plain.count_known what y i stop === (if stop <= i then 0Z
      else Plain.count_known what y (i + 1Z) stop + (if Plain.number_at y.l i < 1Z || Plain.comes_again y.l (Plain.number_at y.l i) (i + 1Z) stop || Plain.village_why what (Plain.village_at y i) <> 0Z then 0Z else 1Z))} = Plain.count_known_def what y i stop
let (first_village_is @ total) (l : t option list) (i : t) (stop : t) : {u : unit | Plain.first_village l i stop === (if stop <= i then -1Z else if 1Z <= Plain.number_at l i then i else Plain.first_village l (i + 1Z) stop)} = Plain.first_village_def l i stop
let (first_lost_is @ total) (what : t) (y : Plain.view) (i : t) (stop : t) : {u : unit | Plain.first_lost what y i stop === (if stop <= i then 0Z else if 1Z <= Plain.number_at y.l i && Plain.village_why what (Plain.village_at y i) <> 0Z then Plain.village_why what (Plain.village_at y i) else Plain.first_lost what y (i + 1Z) stop)} = Plain.first_lost_def what y i stop
let (some_has_is @ total) (what : t) (is_any : bool) (y : Plain.view) (v : t) (i : t) (stop : t) : {u : unit | Plain.some_has what is_any y v i stop === (i < stop && ((1Z <= Plain.number_at y.l i && Plain.village_why what (Plain.village_at y i) = 0Z && Plain.village_value what is_any (Plain.village_at y i) = v) || Plain.some_has what is_any y v (i + 1Z) stop))} = Plain.some_has_def what is_any y v i stop
let (some_above_is @ total) (what : t) (is_any : bool) (y : Plain.view) (v : t) (i : t) (stop : t) : {u : unit | Plain.some_above what is_any y v i stop === (i < stop && ((1Z <= Plain.number_at y.l i && Plain.village_why what (Plain.village_at y i) = 0Z && v < Plain.village_value what is_any (Plain.village_at y i)) || Plain.some_above what is_any y v (i + 1Z) stop))} = Plain.some_above_def what is_any y v i stop
let (figure_says_is @ total) (what : t) (x : Plain.view) (y : Plain.view) (a : t list) (o : t) : {u : unit | Plain.figure_says what x y a o === (let i = Plain.home x + 2Z in let stop = Plain.home x + 2Z + Plain.seen x 0Z in
      let is_any = Plain.number_at x.l 1Z = 1Z in let n = Plain.count_all x.l i stop in let k = Plain.count_known what y i stop in
      if Plain.why x 0Z <> 0Z then Plain.out a o = Plain.gone () && Plain.out a (o + 1Z) = Plain.why x 0Z && Plain.out a (o + 2Z) = 0Z && Plain.out a (o + 3Z) = 0Z
      else if n = 0Z then Plain.out a o = Plain.gone () && Plain.out a (o + 1Z) = 5Z && Plain.out a (o + 2Z) = 0Z && Plain.out a (o + 3Z) = 0Z
      else if Plain.number_at x.l 2Z = 0Z then
      (let z = Plain.village_at y (Plain.first_village x.l i stop) in
      Plain.is_figure a o (Plain.village_why what z) (Plain.village_value what is_any z) && Plain.out a (o + 2Z) = (if Plain.village_why what z = 0Z then 1Z else 0Z) && Plain.out a (o + 3Z) = n)
      else
      (let reason = if Plain.number_at x.l 3Z = 1Z && 1Z <= k then 0Z else Plain.first_lost what y i stop in
      Plain.out a (o + 1Z) = reason && (if reason = 0Z then Plain.some_has what is_any y (Plain.out a o) i stop && not (Plain.some_above what is_any y (Plain.out a o) i stop) else Plain.out a o = Plain.gone ())
      && Plain.out a (o + 2Z) = k && Plain.out a (o + 3Z) = n))} = Plain.figure_says_def what x y a o
let (watershed_says_is @ total) (l : t option list) (w : t) (a : t list) (o : t) : {u : unit | Plain.watershed_says l w a o === (let x = { Plain.l; p = Plain.lists_from l; f = -1Z; key = w } in
      let d = { Plain.l; p = Plain.distances_from l; f = 4Z; key = 0Z } in let b = { Plain.l; p = Plain.animals_from l; f = 2Z; key = 0Z } in let g = { Plain.l; p = Plain.people_from l; f = 1Z; key = 0Z } in
      Plain.figure_says 1Z x d a o && Plain.figure_says 2Z x d a (o + 4Z) && Plain.figure_says 3Z x b a (o + 8Z) && Plain.figure_says 4Z x g a (o + 12Z))} = Plain.watershed_says_def l w a o
let (watersheds_say_is @ total) (l : t option list) (i : t) (a : t list) (o : t) : {u : unit | Plain.watersheds_say l i a o === (if Plain.lists_from l <= i then Plain.size a = o else Plain.watershed_says l (Plain.number_at l i) a o && Plain.watersheds_say l (i + 1Z) a (o + 16Z))} = Plain.watersheds_say_def l i a o
let (some_is_full_is @ total) (l : t option list) (p : t) (m : t) : {u : unit | Plain.some_is_full l p m === (0Z < m && (Plain.number_at l (p + 1Z) = 1Z || Plain.some_is_full l (p + 3Z) (m - 1Z)))} = Plain.some_is_full_def l p m
let (lines_of_key_is @ total) (l : t option list) (p : t) (m : t) (v : t) : {u : unit | Plain.lines_of_key l p m v === (if m <= 0Z then 0Z else Plain.lines_of_key l (p + 3Z) (m - 1Z) v + (if Plain.number_at l p = v && Plain.number_at l (p + 1Z) = 1Z then 1Z else 0Z))} = Plain.lines_of_key_def l p m v
let (lines_of_sector_is @ total) (l : t option list) (p : t) (m : t) (w : t) (s : t) : {u : unit | Plain.lines_of_sector l p m w s === (if m <= 0Z then 0Z
      else Plain.lines_of_sector l (p + 3Z) (m - 1Z) w s + (if Plain.number_at l (p + 1Z) <> 1Z || Plain.outside 1Z (Plain.number_at l p) w || Plain.number_at l (p + 2Z) <> s then 0Z else 1Z))} = Plain.lines_of_sector_def l p m w s
let (why_features_is @ total) (l : t option list) : {u : unit | Plain.why_features l === (if Plain.number_at l 3Z = 0Z then 1Z else if 1Z <= Plain.number_at l 4Z && not (Plain.some_is_full l 5Z (Plain.number_at l 4Z)) then 1Z else 0Z)} = Plain.why_features_def l
let (sectors_say_is @ total) (l : t option list) (s : t) (a : t list) (o : t) : {u : unit | Plain.sectors_say l s a o === (let n (sector : t) = Plain.lines_of_sector l 5Z (Plain.number_at l 4Z) (Plain.number_at l 2Z) sector in
      if Plain.number_at l 1Z < s then Plain.is_figure a o (Plain.why_features l) (n (Plain.gone ())) && Plain.size a = o + 2Z else Plain.is_figure a o (Plain.why_features l) (n s) && Plain.sectors_say l (s + 1Z) a (o + 2Z))} = Plain.sectors_say_def l s a o
let (flags_say_is @ total) (l : t option list) (v : t) (a : t list) (o : t) : {u : unit | Plain.flags_say l v a o === (if Plain.number_at l 2Z < v then Plain.sectors_say l 1Z a o
      else
      let n = Plain.lines_of_key l 5Z (Plain.number_at l 4Z) v in
      Plain.is_figure a o (Plain.why_features l) (if n = 0Z then 0Z else 1Z) && Plain.is_figure a (o + 2Z) (Plain.why_features l) n && Plain.flags_say l (v + 1Z) a (o + 4Z))} = Plain.flags_say_def l v a o
let (heights_at_is @ total) (l : t option list) (v : t) : {u : unit | Plain.heights_at l v === ({ Plain.l; p = 4Z; f = 3Z; key = v })} = Plain.heights_at_def l v
let (area_at_is @ total) (l : t option list) (v : t) : {u : unit | Plain.area_at l v === ({ Plain.l; p = Plain.areas_from l; f = 1Z; key = v })} = Plain.area_at_def l v
let (by_area_is @ total) (l : t option list) : {u : unit | Plain.by_area l === (Plain.number_at l 2Z = 1Z)} = Plain.by_area_def l
let (place_why_is @ total) (l : t option list) (v : t) : {u : unit | Plain.place_why l v === (Plain.or_else (Plain.why (Plain.heights_at l v) 2Z) (if Plain.by_area l then Plain.why (Plain.area_at l v) 0Z else 0Z))} = Plain.place_why_def l v
let (weighs_is @ total) (l : t option list) (v : t) : {u : unit | Plain.weighs l v === (if Plain.by_area l then Plain.seen (Plain.area_at l v) 0Z else 1Z)} = Plain.weighs_def l v
let (places_known_is @ total) (l : t option list) (v : t) (w : t) : {u : unit | Plain.places_known l v w === (if w < v then 0Z else Plain.places_known l (v + 1Z) w + (if Plain.place_why l v = 0Z then 1Z else 0Z))} = Plain.places_known_def l v w
let (sum_heights_is @ total) (l : t option list) (v : t) (w : t) : {u : unit | Plain.sum_heights l v w === (if w < v then 0Z else Plain.sum_heights l (v + 1Z) w + (if Plain.place_why l v = 0Z then Plain.weighs l v * Plain.seen (Plain.heights_at l v) 2Z else 0Z))} = Plain.sum_heights_def l v w
let (sum_weights_is @ total) (l : t option list) (v : t) (w : t) : {u : unit | Plain.sum_weights l v w === (if w < v then 0Z else Plain.sum_weights l (v + 1Z) w + (if Plain.place_why l v = 0Z then Plain.weighs l v else 0Z))} = Plain.sum_weights_def l v w
let (place_lost_is @ total) (l : t option list) (v : t) (w : t) : {u : unit | Plain.place_lost l v w === (if w < v then 0Z else if Plain.place_why l v <> 0Z then Plain.place_why l v else Plain.place_lost l (v + 1Z) w)} = Plain.place_lost_def l v w
let (mean_why_is @ total) (l : t option list) : {u : unit | Plain.mean_why l === (let w = Plain.number_at l 3Z in
      Plain.or_else (if Plain.number_at l 1Z = 1Z && 1Z <= Plain.places_known l 1Z w then 0Z else Plain.place_lost l 1Z w) (if Plain.sum_weights l 1Z w = 0Z then 5Z else 0Z))} = Plain.mean_why_def l
let (heights_say_is @ total) (l : t option list) (v : t) (a : t list) (o : t) : {u : unit | Plain.heights_say l v a o === (let w = Plain.number_at l 3Z in
      if w < v then Plain.size a = o
      else
      let x = Plain.heights_at l v in let lo = Plain.seen x 0Z in let hi = Plain.seen x 1Z in let d = Plain.sum_weights l 1Z w in
      Plain.is_figure a o (Plain.or_else (Plain.why x 1Z) (Plain.or_else (Plain.why x 0Z) (if hi < lo then 5Z else 0Z))) (hi - lo)
      && Plain.is_quotient a (o + 2Z) (Plain.or_else (Plain.why x 2Z) (Plain.mean_why l)) (d * Plain.seen x 2Z - Plain.sum_heights l 1Z w) d && Plain.heights_say l (v + 1Z) a (o + 4Z))} = Plain.heights_say_def l v a o
let (tehsil_says_is @ total) (l : t option list) (a : t list) : {u : unit | Plain.tehsil_says l a === (let w = Plain.number_at l 3Z in
      Plain.is_quotient a 1Z (Plain.mean_why l) (Plain.sum_heights l 1Z w) (Plain.sum_weights l 1Z w) && Plain.out a 3Z = Plain.places_known l 1Z w && Plain.out a 4Z = w && Plain.heights_say l 1Z a 5Z)} = Plain.tehsil_says_def l a
let (ours_end_is @ total) (l : t option list) : {u : unit | Plain.ours_end l === (2Z + Plain.number_at l 1Z)} = Plain.ours_end_def l
let (is_ours_is @ total) (l : t option list) (v : t) : {u : unit | Plain.is_ours l v === (1Z <= v && Plain.comes_again l v 2Z (Plain.ours_end l))} = Plain.is_ours_def l v
let (has_line_is @ total) (l : t option list) (i : t) (v : t) (g : t) : {u : unit | Plain.has_line l i v g === (i + 1Z < Plain.amount l && ((Plain.number_at l i = v && Plain.number_at l (i + 1Z) = g) || Plain.has_line l (i + 2Z) v g))} = Plain.has_line_def l i v g
let (has_gp_is @ total) (l : t option list) (i : t) (v : t) : {u : unit | Plain.has_gp l i v === (i + 1Z < Plain.amount l && ((Plain.number_at l i = v && 1Z <= Plain.number_at l (i + 1Z)) || Plain.has_gp l (i + 2Z) v))} = Plain.has_gp_def l i v
let (is_our_gp_is @ total) (l : t option list) (i : t) (g : t) : {u : unit | Plain.is_our_gp l i g === (i + 1Z < Plain.amount l && ((Plain.number_at l (i + 1Z) = g && Plain.is_ours l (Plain.number_at l i)) || Plain.is_our_gp l (i + 2Z) g))} = Plain.is_our_gp_def l i g
let (triples_is @ total) (a : t list) : {u : unit | Plain.triples a === (match a with k :: v :: g :: rest -> { Plain.k; v; g } :: Plain.triples rest | _ -> [])} = Plain.triples_def a
let (in_threes_is @ total) (a : t list) : {u : unit | Plain.in_threes a === (match a with [] -> true | _ :: _ :: _ :: rest -> Plain.in_threes rest | _ -> false)} = Plain.in_threes_def a
let (row_right_is @ total) (l : t option list) (r : Plain.triple) : {u : unit | Plain.row_right l r === (let s = Plain.source_from l in
      if r.k = 1Z then Plain.is_ours l r.v && 1Z <= r.g && Plain.has_line l s r.v r.g
      else if r.k = 2Z then 1Z <= r.v && not (Plain.is_ours l r.v) && 1Z <= r.g && Plain.has_line l s r.v r.g && Plain.is_our_gp l s r.g
      else r.k = 3Z && Plain.is_ours l r.v && r.g = Plain.gone () && not (Plain.has_gp l s r.v))} = Plain.row_right_def l r
let (rows_right_is @ total) (l : t option list) (rows : Plain.triple list) : {u : unit | Plain.rows_right l rows === (match rows with [] -> true | r :: rest -> Plain.row_right l r && Plain.rows_right l rest)} = Plain.rows_right_def l rows
let (comes_before_is @ total) (r : Plain.triple) (s : Plain.triple) : {u : unit | Plain.comes_before r s === (if r.g = s.g then r.v < s.v || (r.v = s.v && r.k < s.k) else r.g <> Plain.gone () && (s.g = Plain.gone () || r.g < s.g))} = Plain.comes_before_def r s
let (in_order_is @ total) (rows : Plain.triple list) : {u : unit | Plain.in_order rows === (match rows with r :: rest -> (match rest with s :: _ -> Plain.comes_before r s | [] -> true) && Plain.in_order rest | [] -> true)} = Plain.in_order_def rows
let (has_row_is @ total) (rows : Plain.triple list) (k : t) (v : t) (g : t) : {u : unit | Plain.has_row rows k v g === (match rows with [] -> false | r :: rest -> (r.k = k && r.v = v && r.g = g) || Plain.has_row rest k v g)} = Plain.has_row_def rows k v g
let (source_is_in_is @ total) (l : t option list) (i : t) (rows : Plain.triple list) : {u : unit | Plain.source_is_in l i rows === (Plain.amount l <= i + 1Z
      || (let v = Plain.number_at l i in let g = Plain.number_at l (i + 1Z) in
      (v < 1Z || g < 1Z || (if Plain.is_ours l v then Plain.has_row rows 1Z v g else not (Plain.is_our_gp l (Plain.source_from l) g) || Plain.has_row rows 2Z v g)) && Plain.source_is_in l (i + 2Z) rows))} = Plain.source_is_in_def l i rows
let (ours_are_in_is @ total) (l : t option list) (i : t) (rows : Plain.triple list) : {u : unit | Plain.ours_are_in l i rows === (Plain.ours_end l <= i || (let v = Plain.number_at l i in (v < 1Z || Plain.has_gp l (Plain.source_from l) v || Plain.has_row rows 3Z v (Plain.gone ())) && Plain.ours_are_in l (i + 1Z) rows))} = Plain.ours_are_in_def l i rows
let (no_numbers_is @ total) (l : t option list) (i : t) : {u : unit | Plain.no_numbers l i === (if Plain.ours_end l <= i then 0Z else Plain.no_numbers l (i + 1Z) + (if Plain.number_at l i < 1Z then 1Z else 0Z))} = Plain.no_numbers_def l i
let (has_other_is @ total) (l : t option list) (i : t) (v : t) (g : t) : {u : unit | Plain.has_other l i v g === (i + 1Z < Plain.amount l && ((Plain.number_at l i = v && 1Z <= Plain.number_at l (i + 1Z) && Plain.number_at l (i + 1Z) <> g) || Plain.has_other l (i + 2Z) v g))} = Plain.has_other_def l i v g
let (has_two_gps_is @ total) (l : t option list) (i : t) (v : t) : {u : unit | Plain.has_two_gps l i v === (i + 1Z < Plain.amount l && ((Plain.number_at l i = v && 1Z <= Plain.number_at l (i + 1Z) && Plain.has_other l (i + 2Z) v (Plain.number_at l (i + 1Z))) || Plain.has_two_gps l (i + 2Z) v))} = Plain.has_two_gps_def l i v
let (in_two_is @ total) (l : t option list) (i : t) : {u : unit | Plain.in_two l i === (if Plain.ours_end l <= i then 0Z
      else let v = Plain.number_at l i in Plain.in_two l (i + 1Z) + (if 1Z <= v && not (Plain.comes_again l v (i + 1Z) (Plain.ours_end l)) && Plain.has_two_gps l (Plain.source_from l) v then 1Z else 0Z))} = Plain.in_two_def l i
let (panchayats_say_is @ total) (l : t option list) (a : t list) : {u : unit | Plain.panchayats_say l a === (match a with
      | _ :: missing :: two :: more ->
      let rows = Plain.triples more in
      missing = Plain.no_numbers l 2Z && two = Plain.in_two l 2Z && Plain.in_threes more && Plain.rows_right l rows && Plain.in_order rows && Plain.source_is_in l (Plain.source_from l) rows && Plain.ours_are_in l 2Z rows
      | _ -> false)} = Plain.panchayats_say_def l a
let (answer_says_is @ total) (l : t option list) (a : t list) : {u : unit | Plain.answer_says l a === (let kind = Plain.number_at l 0Z in
      Plain.out a 0Z = 0Z
      && (if kind = 3Z then Plain.watersheds_say l 6Z a 1Z else if kind = 4Z then Plain.flags_say l 1Z a 1Z else if kind = 5Z then Plain.tehsil_says l a else Plain.panchayats_say l a))} = Plain.answer_says_def l a
(* Whole_laws: a line and its answer, and all lines. *)
let (kept_is @ total) (l : t option list) : {u : unit | Whole_laws.kept l === (match l with [] -> [] | w :: later -> (match w with Some v -> v :: Whole_laws.kept later | None -> Whole_laws.kept later))} = Whole_laws.kept_def l
let (all_there_is @ total) (l : t option list) : {u : unit | Whole_laws.all_there l === (match l with [] -> true | w :: later -> (match w with Some _ -> Whole_laws.all_there later | None -> false))} = Whole_laws.all_there_def l
let (line_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) : {u : unit | Whole_laws.line_right t out === ((
      let l = Text_laws.said (Text_spec.cut t) in let a = Whole_laws.kept (Text_laws.said (Text_spec.cut (Text_laws.bare out))) in
      Text_laws.one_line out && Text_laws.neat 0 out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Whole_laws.all_there (Text_laws.said (Text_spec.cut (Text_laws.bare out)))
      && (if not (Plain.is_question l) then a === [ 2Z ] else if Plain.is_accepted l then Plain.answer_says l a else Plain.size a = 1Z && Plain.is_refused l (Plain.out a 0Z))))} = Whole_laws.line_right_def t out
let (all_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {u : unit | Whole_laws.all_right l out === ((
      match l, out with [], [] -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false))} = Whole_laws.all_right_def l out
let (all_says_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) (out : Text_spec.text list) : {u : unit | Whole_laws.all_says b l out === ((out === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l out))} = Whole_laws.all_says_def b l out
(* Heart_laws: a missing value has a reason, and which one. *)
let (agree_is @ total) (a : bool) (b : bool) : {u : unit | Heart_laws.agree a b === (if a then b else not b)} = ()
let (honest_is @ total) (f : Cell_spec.figure) : {u : unit | Heart_laws.honest f === (((f.v = Cell_spec.m ()) === (f.reason <> 0Z)))} = Heart_laws.honest_def f
let (all_honest_is @ total) (l : t list) : {u : unit | Heart_laws.all_honest l === (match l with [] -> true | v :: reason :: rest -> Heart_laws.agree (v = Cell_spec.m ()) (reason <> 0Z) && Heart_laws.all_honest rest | _ -> false)} = Heart_laws.all_honest_def l
let (all_counted_is @ total) (l : t list) : {u : unit | Heart_laws.all_counted l === (match l with [] -> true | v :: reason :: k :: n :: rest -> Heart_laws.agree (v = Cell_spec.m ()) (reason <> 0Z) && 0Z <= k && k <= n && (reason <> 0Z || 1Z <= k) && Heart_laws.all_counted rest | _ -> false)} = Heart_laws.all_counted_def l
let (all_rows_honest_is @ total) (l : t list) : {u : unit | Heart_laws.all_rows_honest l === (match l with [] -> true | kind :: _ :: g :: rest -> Heart_laws.agree (g = Cell_spec.m ()) (kind = 3Z) && Heart_laws.all_rows_honest rest | _ -> false)} = Heart_laws.all_rows_honest_def l
let (says_missing_is @ total) (kind : t) (l : t list) : {u : unit | Heart_laws.says_missing kind l === (if kind = 3Z then Heart_laws.all_counted l
      else if kind = 4Z then Heart_laws.all_honest l
      else if kind = 5Z then (match l with v :: reason :: _ :: _ :: rest -> Heart_laws.all_honest [ v; reason ] && Heart_laws.all_honest rest | _ -> false)
      else match l with _ :: _ :: rest -> Heart_laws.all_rows_honest rest | _ -> false)} = Heart_laws.says_missing_def kind l
let (sort_of_is @ total) (what : t) : {u : unit | Heart_laws.sort_of what === (if what = 1Z || what = 2Z then Question_spec.Distances else if what = 3Z then Question_spec.Animals else Question_spec.People)} = Heart_laws.sort_of_def what
let (why_over_is @ total) (over : t) (gaps : t) (list : Cell_spec.cell) (l : Cell_spec.figure list) : {u : unit | Heart_laws.why_over over gaps list l === (if list.why <> 0Z then list.why else match l with [] -> 5Z | f :: _ -> if over = 1Z then (if gaps = 1Z && 1Z <= Cell_spec.knowns (Rule_spec.reasons l) then 0Z else Cell_spec.first_reason (Rule_spec.reasons l)) else f.reason)} = Heart_laws.why_over_def over gaps list l
let (at_villages_is @ total) (what : t) (of_ : t) (layer : Cell_spec.layer) (list : Cell_spec.cell) : {u : unit | Heart_laws.at_villages what of_ layer list === (Question_spec.of_villages what of_ layer (Rule_spec.villages (Cell_spec.entries list)))} = Heart_laws.at_villages_def what of_ layer list
let (all_reason_is @ total) (why : t) (l : t list) : {u : unit | Heart_laws.all_reason why l === (match l with [] -> true | _ :: reason :: rest -> reason = why && Heart_laws.all_reason why rest | _ -> false)} = Heart_laws.all_reason_def why l
let (why_relief_is @ total) (x : Rule_spec.spot) : {u : unit | Heart_laws.why_relief x === (if x.hi.why <> 0Z then x.hi.why else if x.lo.why <> 0Z then x.lo.why else if Cell_spec.num x.hi < Cell_spec.num x.lo then 5Z else 0Z)} = Heart_laws.why_relief_def x
let (why_relative_is @ total) (mean : t) (x : Rule_spec.spot) : {u : unit | Heart_laws.why_relative mean x === (if x.mean.why <> 0Z then x.mean.why else mean)} = Heart_laws.why_relative_def mean x
let (pairs_reason_is @ total) (mean : t) (l : Rule_spec.spot list) (a : t list) : {u : unit | Heart_laws.pairs_reason mean l a === (match l, a with [], [] -> true | x :: l, _ :: r :: _ :: s :: a -> r = Heart_laws.why_relief x && s = Heart_laws.why_relative mean x && Heart_laws.pairs_reason mean l a | _ -> false)} = Heart_laws.pairs_reason_def mean l a
let (gone_in_is @ total) (l : Rule_spec.pair list) : {u : unit | Heart_laws.gone_in l === (match l with [] -> true | p :: rest -> p.gp = Cell_spec.m () && Heart_laws.gone_in rest)} = Heart_laws.gone_in_def l
let (known_in_is @ total) (l : Rule_spec.pair list) : {u : unit | Heart_laws.known_in l === (match l with [] -> true | p :: rest -> 1Z <= p.gp && Heart_laws.known_in rest)} = Heart_laws.known_in_def l
let (row_honest_is @ total) (r : Rule_spec.row) : {u : unit | Heart_laws.row_honest r === (Heart_laws.agree (r.at.gp = Cell_spec.m ()) (r.kind = 3Z))} = Heart_laws.row_honest_def r
let (rows_honest_is @ total) (l : Rule_spec.row list) : {u : unit | Heart_laws.rows_honest l === (match l with [] -> true | r :: rest -> Heart_laws.row_honest r && Heart_laws.rows_honest rest)} = Heart_laws.rows_honest_def l
let (kind_of_is @ total) (q : Question_spec.question) : {u : unit | Heart_laws.kind_of q === (match q with Question_spec.Villages _ -> 3Z | Question_spec.Features _ -> 4Z | Question_spec.Heights _ -> 5Z | Question_spec.Panchayats _ -> 6Z)} = Heart_laws.kind_of_def q
(* Cell_spec: sections 1 and 2 of the definition, which the laws on missing values speak of. *)
let (m_is @ total) (u : unit) : {u : unit | Cell_spec.m () === (-1_000_000_000_000Z)} = ()
let (nearest_is @ total) (a : t) (b : t) : {u : unit | Cell_spec.nearest a b === ((2Z * a + b) / (2Z * b))} = Cell_spec.nearest_def a b
let (one_if_is @ total) (b : bool) : {u : unit | Cell_spec.one_if b === (if b then 1Z else 0Z)} = Cell_spec.one_if_def b
let (length_is @ total) (l : t list) : {u : unit | Cell_spec.length l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.length rest)} = Cell_spec.length_def l
let (is_in_is @ total) (v : t) (l : t list) : {u : unit | Cell_spec.is_in v l === (match l with [] -> false | w :: rest -> v = w || Cell_spec.is_in v rest)} = Cell_spec.is_in_def v l
let (same_list_is @ total) (a : t list) (b : t list) : {u : unit | Cell_spec.same_list a b === (match a, b with [], [] -> true | v :: a, w :: b -> v = w && Cell_spec.same_list a b | _ -> false)} = Cell_spec.same_list_def a b
let (same_value_is @ total) (a : Cell_spec.value) (b : Cell_spec.value) : {u : unit | Cell_spec.same_value a b === (match a, b with Cell_spec.Blank, Cell_spec.Blank -> true | Cell_spec.Num v, Cell_spec.Num w -> v = w | Cell_spec.Entries v, Cell_spec.Entries w -> Cell_spec.same_list v w | _ -> false)} = Cell_spec.same_value_def a b
let (missing_is @ total) (why : t) : {u : unit | Cell_spec.missing why === ({ Cell_spec.value = Cell_spec.Blank; why })} = Cell_spec.missing_def why
let (field_is @ total) (l : Cell_spec.value list) (j : t) : {u : unit | Cell_spec.field l j === (match l with [] -> Cell_spec.Blank | v :: rest -> if j <= 0Z then v else Cell_spec.field rest (j - 1Z))} = Cell_spec.field_def l j
let (found_is @ total) (key : t) (j : t) (l : Cell_spec.line list) : {u : unit | Cell_spec.found key j l === (match l with [] -> [] | x :: rest -> if x.key = key then Cell_spec.field x.fields j :: Cell_spec.found key j rest else Cell_spec.found key j rest)} = Cell_spec.found_def key j l
let (all_same_is @ total) (v : Cell_spec.value) (l : Cell_spec.value list) : {u : unit | Cell_spec.all_same v l === (match l with [] -> true | w :: rest -> Cell_spec.same_value v w && Cell_spec.all_same v rest)} = Cell_spec.all_same_def v l
let (cell_is @ total) (layer : Cell_spec.layer) (key : t) (j : t) : {u : unit | Cell_spec.cell layer key j === (match layer with
      | Cell_spec.Absent -> Cell_spec.missing 1Z
      | Cell_spec.Lines l ->
      (match Cell_spec.found key j l with
      | [] -> Cell_spec.missing 2Z
      | v :: rest -> if not (Cell_spec.all_same v rest) then Cell_spec.missing 3Z else (match v with Cell_spec.Blank -> Cell_spec.missing 4Z | Cell_spec.Num _ | Cell_spec.Entries _ -> { Cell_spec.value = v; why = 0Z })))} = Cell_spec.cell_def layer key j
let (num_is @ total) (c : Cell_spec.cell) : {u : unit | Cell_spec.num c === (match c.value with Cell_spec.Num v -> v | Cell_spec.Blank | Cell_spec.Entries _ -> 0Z)} = Cell_spec.num_def c
let (entries_is @ total) (c : Cell_spec.cell) : {u : unit | Cell_spec.entries c === (match c.value with Cell_spec.Entries l -> l | Cell_spec.Blank | Cell_spec.Num _ -> [])} = Cell_spec.entries_def c
let (known_is @ total) (v : t) : {u : unit | Cell_spec.known v === ({ Cell_spec.v; reason = 0Z })} = Cell_spec.known_def v
let (none_is @ total) (reason : t) : {u : unit | Cell_spec.none reason === ({ Cell_spec.v = Cell_spec.m (); reason })} = Cell_spec.none_def reason
let (unless_is @ total) (reason : t) (v : t) : {u : unit | Cell_spec.unless reason v === (if reason <> 0Z then Cell_spec.none reason else Cell_spec.known v)} = Cell_spec.unless_def reason v
let (first_missing_is @ total) (l : Cell_spec.cell list) : {u : unit | Cell_spec.first_missing l === (match l with [] -> 0Z | c :: rest -> if c.why <> 0Z then c.why else Cell_spec.first_missing rest)} = Cell_spec.first_missing_def l
let (figure_is @ total) (cells : Cell_spec.cell list) (v : t) : {u : unit | Cell_spec.figure cells v === (Cell_spec.unless (Cell_spec.first_missing cells) v)} = Cell_spec.figure_def cells v
let (figure_if_is @ total) (cells : Cell_spec.cell list) (answer : bool) (v : t) : {u : unit | Cell_spec.figure_if cells answer v === (let why = Cell_spec.first_missing cells in Cell_spec.unless (if why <> 0Z then why else if answer then 0Z else 5Z) v)} = Cell_spec.figure_if_def cells answer v
let (knowns_is @ total) (l : t list) : {u : unit | Cell_spec.knowns l === (match l with [] -> 0Z | why :: rest -> Cell_spec.one_if (why = 0Z) + Cell_spec.knowns rest)} = Cell_spec.knowns_def l
let (first_reason_is @ total) (l : t list) : {u : unit | Cell_spec.first_reason l === (match l with [] -> 0Z | why :: rest -> if why <> 0Z then why else Cell_spec.first_reason rest)} = Cell_spec.first_reason_def l
let (gap_reason_is @ total) (gaps : t) (l : t list) : {u : unit | Cell_spec.gap_reason gaps l === (if Cell_spec.length l = 0Z then 5Z else if gaps = 1Z then (if Cell_spec.knowns l = 0Z then Cell_spec.first_reason l else 0Z) else Cell_spec.first_reason l)} = Cell_spec.gap_reason_def gaps l
(* Rule_spec: sections 3 to 6 of the definition. *)
let (put_is @ total) (f : Cell_spec.figure) (rest : t list) : {u : unit | Rule_spec.put f rest === (f.v :: f.reason :: rest)} = Rule_spec.put_def f rest
let (larger_is @ total) (a : t) (b : t) : {u : unit | Rule_spec.larger a b === (if a <= b then b else a)} = Rule_spec.larger_def a b
let (smaller_is @ total) (a : t) (b : t) : {u : unit | Rule_spec.smaller a b === (if a <= b then a else b)} = Rule_spec.smaller_def a b
let (without_is @ total) (v : t) (l : t list) : {u : unit | Rule_spec.without v l === (match l with [] -> [] | w :: rest -> if w = v then Rule_spec.without v rest else w :: Rule_spec.without v rest)} = Rule_spec.without_def v l
let (villages_is @ total) (l : t list) : {u : unit | Rule_spec.villages l === (match l with [] -> [] | v :: rest -> if v < 1Z then Rule_spec.villages rest else v :: Rule_spec.without v (Rule_spec.villages rest))} = Rule_spec.villages_def l
let (of_village_is @ total) (what : t) (of_ : t) (layer : Cell_spec.layer) (v : t) : {u : unit | Rule_spec.of_village what of_ layer v === (if what = 1Z then
      (let a = Cell_spec.cell layer v 0Z in let b = Cell_spec.cell layer v 1Z in let c = Cell_spec.cell layer v 2Z in
      Cell_spec.figure [ a; b; c ] (if of_ = 1Z then Rule_spec.smaller (Rule_spec.smaller (Cell_spec.num a) (Cell_spec.num b)) (Cell_spec.num c) else Rule_spec.larger (Rule_spec.larger (Cell_spec.num a) (Cell_spec.num b)) (Cell_spec.num c)))
      else if what = 2Z then (let o = Cell_spec.cell layer v 3Z in Cell_spec.figure [ o ] (Cell_spec.num o))
      else if what = 3Z then (let l = Cell_spec.cell layer v 0Z in let s = Cell_spec.cell layer v 1Z in Cell_spec.figure [ l; s ] (3Z * Cell_spec.num l + Cell_spec.num s))
      else (let g = Cell_spec.cell layer v 0Z in Cell_spec.figure [ g ] (Cell_spec.num g)))} = Rule_spec.of_village_def what of_ layer v
let (reasons_is @ total) (l : Cell_spec.figure list) : {u : unit | Rule_spec.reasons l === (match l with [] -> [] | f :: rest -> f.reason :: Rule_spec.reasons rest)} = Rule_spec.reasons_def l
let (largest_known_is @ total) (l : Cell_spec.figure list) : {u : unit | Rule_spec.largest_known l === (match l with [] -> None | f :: rest -> let later = Rule_spec.largest_known rest in if f.reason <> 0Z then later else Some (match later with None -> f.v | Some v -> Rule_spec.larger f.v v))} = Rule_spec.largest_known_def l
let (counted_is @ total) (f : Cell_spec.figure) (k : t) (n : t) (rest : t list) : {u : unit | Rule_spec.counted f k n rest === (f.v :: f.reason :: k :: n :: rest)} = Rule_spec.counted_def f k n rest
let (over_villages_is @ total) (over : t) (gaps : t) (list : Cell_spec.cell) (l : Cell_spec.figure list) (rest : t list) : {u : unit | Rule_spec.over_villages over gaps list l rest === (let r = Rule_spec.reasons l in
      if list.why <> 0Z then Rule_spec.counted (Cell_spec.none list.why) 0Z 0Z rest
      else if over = 1Z then Rule_spec.counted (Cell_spec.unless (Cell_spec.gap_reason gaps r) (match Rule_spec.largest_known l with Some v -> v | None -> 0Z)) (Cell_spec.knowns r) (Cell_spec.length r) rest
      else match l with [] -> Rule_spec.counted (Cell_spec.none 5Z) 0Z 0Z rest | f :: _ -> Rule_spec.counted f (Cell_spec.one_if (f.reason = 0Z)) (Cell_spec.length r) rest)} = Rule_spec.over_villages_def over gaps list l rest
let (is_full_is @ total) (x : Cell_spec.line) : {u : unit | Rule_spec.is_full x === (Cell_spec.same_value (Cell_spec.field x.fields 0Z) (Cell_spec.Num 1Z))} = Rule_spec.is_full_def x
let (some_full_is @ total) (l : Cell_spec.line list) : {u : unit | Rule_spec.some_full l === (match l with [] -> false | x :: rest -> Rule_spec.is_full x || Rule_spec.some_full rest)} = Rule_spec.some_full_def l
let (full_is @ total) (l : Cell_spec.line list) : {u : unit | Rule_spec.full l === (match l with [] -> [] | x :: rest -> if Rule_spec.is_full x then x :: Rule_spec.full rest else Rule_spec.full rest)} = Rule_spec.full_def l
let (inside_is @ total) (w : t) (l : Cell_spec.line list) : {u : unit | Rule_spec.inside w l === (match l with [] -> [] | x :: rest -> if 1Z <= x.key && x.key <= w then x :: Rule_spec.inside w rest else Rule_spec.inside w rest)} = Rule_spec.inside_def w l
let (with_key_is @ total) (l : Cell_spec.line list) (key : t) : {u : unit | Rule_spec.with_key l key === (match l with [] -> 0Z | x :: rest -> Cell_spec.one_if (x.key = key) + Rule_spec.with_key rest key)} = Rule_spec.with_key_def l key
let (with_sector_is @ total) (l : Cell_spec.line list) (sector : Cell_spec.value) : {u : unit | Rule_spec.with_sector l sector === (match l with [] -> 0Z | x :: rest -> Cell_spec.one_if (Cell_spec.same_value (Cell_spec.field x.fields 1Z) sector) + Rule_spec.with_sector rest sector)} = Rule_spec.with_sector_def l sector
let (is_there_is @ total) (layer : Cell_spec.layer) : {u : unit | Rule_spec.is_there layer === (match layer with Cell_spec.Absent -> false | Cell_spec.Lines l -> (match l with [] -> true | _ -> Rule_spec.some_full l))} = Rule_spec.is_there_def layer
let (feature_is @ total) (there : bool) (v : t) : {u : unit | Rule_spec.feature there v === (Cell_spec.unless (if there then 0Z else 1Z) v)} = Rule_spec.feature_def there v
let (flags_is @ total) (there : bool) (l : Cell_spec.line list) (v : t) (w : t) (rest : t list) : {u : unit | Rule_spec.flags there l v w rest === (if w < v then rest else let n = Rule_spec.with_key l v in Rule_spec.put (Rule_spec.feature there (Cell_spec.one_if (1Z <= n))) (Rule_spec.put (Rule_spec.feature there n) (Rule_spec.flags there l (v + 1Z) w rest)))} = Rule_spec.flags_def there l v w rest
let (sectors_is @ total) (there : bool) (l : Cell_spec.line list) (i : t) (s : t) : {u : unit | Rule_spec.sectors there l i s === (if s < i then Rule_spec.put (Rule_spec.feature there (Rule_spec.with_sector l Cell_spec.Blank)) [] else Rule_spec.put (Rule_spec.feature there (Rule_spec.with_sector l (Cell_spec.Num i))) (Rule_spec.sectors there l (i + 1Z) s))} = Rule_spec.sectors_def there l i s
let (features_is @ total) (w : t) (s : t) (layer : Cell_spec.layer) : {u : unit | Rule_spec.features w s layer === (let l = (match layer with Cell_spec.Absent -> [] | Cell_spec.Lines l -> Rule_spec.full l) in let there = Rule_spec.is_there layer in Rule_spec.flags there l 1Z w (Rule_spec.sectors there (Rule_spec.inside w l) 1Z s))} = Rule_spec.features_def w s layer
let (spot_is @ total) (heights : Cell_spec.layer) (areas : Cell_spec.layer) (v : t) : {u : unit | Rule_spec.spot heights areas v === ({ Rule_spec.lo = Cell_spec.cell heights v 0Z; hi = Cell_spec.cell heights v 1Z; mean = Cell_spec.cell heights v 2Z; area = Cell_spec.cell areas v 0Z })} = Rule_spec.spot_def heights areas v
let (spots_is @ total) (heights : Cell_spec.layer) (areas : Cell_spec.layer) (v : t) (w : t) : {u : unit | Rule_spec.spots heights areas v w === (if w < v then [] else Rule_spec.spot heights areas v :: Rule_spec.spots heights areas (v + 1Z) w)} = Rule_spec.spots_def heights areas v w
let (why_spot_is @ total) (weigh : t) (x : Rule_spec.spot) : {u : unit | Rule_spec.why_spot weigh x === (Cell_spec.first_missing (if weigh = 1Z then [ x.mean; x.area ] else [ x.mean ]))} = Rule_spec.why_spot_def weigh x
let (weight_is @ total) (weigh : t) (x : Rule_spec.spot) : {u : unit | Rule_spec.weight weigh x === (if weigh = 1Z then Cell_spec.num x.area else 1Z)} = Rule_spec.weight_def weigh x
let (whys_is @ total) (weigh : t) (l : Rule_spec.spot list) : {u : unit | Rule_spec.whys weigh l === (match l with [] -> [] | x :: rest -> Rule_spec.why_spot weigh x :: Rule_spec.whys weigh rest)} = Rule_spec.whys_def weigh l
let (weighed_is @ total) (weigh : t) (l : Rule_spec.spot list) : {u : unit | Rule_spec.weighed weigh l === (match l with [] -> 0Z | x :: rest -> (if Rule_spec.why_spot weigh x = 0Z then Cell_spec.num x.mean * Rule_spec.weight weigh x else 0Z) + Rule_spec.weighed weigh rest)} = Rule_spec.weighed_def weigh l
let (weights_is @ total) (weigh : t) (l : Rule_spec.spot list) : {u : unit | Rule_spec.weights weigh l === (match l with [] -> 0Z | x :: rest -> (if Rule_spec.why_spot weigh x = 0Z then Rule_spec.weight weigh x else 0Z) + Rule_spec.weights weigh rest)} = Rule_spec.weights_def weigh l
let (why_mean_is @ total) (gaps : t) (weigh : t) (l : Rule_spec.spot list) : {u : unit | Rule_spec.why_mean gaps weigh l === (let why = Cell_spec.gap_reason gaps (Rule_spec.whys weigh l) in if why <> 0Z then why else if Rule_spec.weights weigh l = 0Z then 5Z else 0Z)} = Rule_spec.why_mean_def gaps weigh l
let (relief_is @ total) (x : Rule_spec.spot) : {u : unit | Rule_spec.relief x === (Cell_spec.figure_if [ x.hi; x.lo ] (Cell_spec.num x.lo <= Cell_spec.num x.hi) (Cell_spec.num x.hi - Cell_spec.num x.lo))} = Rule_spec.relief_def x
let (relative_is @ total) (why : t) (b : t) (d : t) (x : Rule_spec.spot) : {u : unit | Rule_spec.relative why b d x === (Cell_spec.unless (if x.mean.why <> 0Z then x.mean.why else why) (Cell_spec.nearest (Cell_spec.num x.mean * d - b) d))} = Rule_spec.relative_def why b d x
let (heights_of_is @ total) (why : t) (b : t) (d : t) (l : Rule_spec.spot list) : {u : unit | Rule_spec.heights_of why b d l === (match l with [] -> [] | x :: rest -> Rule_spec.put (Rule_spec.relief x) (Rule_spec.put (Rule_spec.relative why b d x) (Rule_spec.heights_of why b d rest)))} = Rule_spec.heights_of_def why b d l
let (relief_and_height_is @ total) (gaps : t) (weigh : t) (l : Rule_spec.spot list) : {u : unit | Rule_spec.relief_and_height gaps weigh l === (let r = Rule_spec.whys weigh l in let b = Rule_spec.weighed weigh l in let d = Rule_spec.weights weigh l in let why = Rule_spec.why_mean gaps weigh l in
      Rule_spec.counted (Cell_spec.unless why (Cell_spec.nearest b d)) (Cell_spec.knowns r) (Cell_spec.length r) (Rule_spec.heights_of why b d l))} = Rule_spec.relief_and_height_def gaps weigh l
let (pairs_is @ total) (l : Cell_spec.line list) : {u : unit | Rule_spec.pairs l === (match l with [] -> [] | x :: rest -> (match Cell_spec.field x.fields 0Z with Cell_spec.Num g when 1Z <= x.key && 1Z <= g -> { Rule_spec.village = x.key; gp = g } :: Rule_spec.pairs rest | _ -> Rule_spec.pairs rest))} = Rule_spec.pairs_def l
let (numbered_is @ total) (l : t list) : {u : unit | Rule_spec.numbered l === (match l with [] -> [] | v :: rest -> if 1Z <= v then v :: Rule_spec.numbered rest else Rule_spec.numbered rest)} = Rule_spec.numbered_def l
let (unnumbered_is @ total) (l : t list) : {u : unit | Rule_spec.unnumbered l === (match l with [] -> 0Z | v :: rest -> Cell_spec.one_if (v < 1Z) + Rule_spec.unnumbered rest)} = Rule_spec.unnumbered_def l
let (ours_of_is @ total) (ours : t list) (l : Rule_spec.pair list) : {u : unit | Rule_spec.ours_of ours l === (match l with [] -> [] | p :: rest -> if Cell_spec.is_in p.village ours then p :: Rule_spec.ours_of ours rest else Rule_spec.ours_of ours rest)} = Rule_spec.ours_of_def ours l
let (villages_in_is @ total) (l : Rule_spec.pair list) : {u : unit | Rule_spec.villages_in l === (match l with [] -> [] | p :: rest -> p.village :: Rule_spec.villages_in rest)} = Rule_spec.villages_in_def l
let (gps_in_is @ total) (l : Rule_spec.pair list) : {u : unit | Rule_spec.gps_in l === (match l with [] -> [] | p :: rest -> p.gp :: Rule_spec.gps_in rest)} = Rule_spec.gps_in_def l
let (added_is @ total) (ours : t list) (gps : t list) (l : Rule_spec.pair list) : {u : unit | Rule_spec.added ours gps l === (match l with [] -> [] | p :: rest -> if not (Cell_spec.is_in p.village ours) && Cell_spec.is_in p.gp gps then p :: Rule_spec.added ours gps rest else Rule_spec.added ours gps rest)} = Rule_spec.added_def ours gps l
let (left_out_is @ total) (covered : t list) (ours : t list) : {u : unit | Rule_spec.left_out covered ours === (match ours with [] -> [] | v :: rest -> if Cell_spec.is_in v covered then Rule_spec.left_out covered rest else { Rule_spec.village = v; gp = Cell_spec.m () } :: Rule_spec.left_out covered rest)} = Rule_spec.left_out_def covered ours
let (before_is @ total) (r : Rule_spec.row) (s : Rule_spec.row) : {u : unit | Rule_spec.before r s === (if r.at.gp = s.at.gp then (if r.at.village = s.at.village then r.kind < s.kind else r.at.village < s.at.village)
      else if s.at.gp = Cell_spec.m () then true else if r.at.gp = Cell_spec.m () then false else r.at.gp < s.at.gp)} = Rule_spec.before_def r s
let (same_row_is @ total) (r : Rule_spec.row) (s : Rule_spec.row) : {u : unit | Rule_spec.same_row r s === (r.kind = s.kind && r.at.village = s.at.village && r.at.gp = s.at.gp)} = Rule_spec.same_row_def r s
let (insert_is @ total) (r : Rule_spec.row) (l : Rule_spec.row list) : {u : unit | Rule_spec.insert r l === (match l with [] -> [ r ] | x :: rest -> if Rule_spec.same_row r x then l else if Rule_spec.before r x then r :: l else x :: Rule_spec.insert r rest)} = Rule_spec.insert_def r l
let (sorted_is @ total) (l : Rule_spec.row list) : {u : unit | Rule_spec.sorted l === (match l with [] -> [] | r :: rest -> Rule_spec.insert r (Rule_spec.sorted rest))} = Rule_spec.sorted_def l
let (rows_is @ total) (kind : t) (l : Rule_spec.pair list) (rest : Rule_spec.row list) : {u : unit | Rule_spec.rows kind l rest === (match l with [] -> rest | p :: more -> { Rule_spec.kind; at = p } :: Rule_spec.rows kind more rest)} = Rule_spec.rows_def kind l rest
let (gps_of_is @ total) (v : t) (l : Rule_spec.pair list) : {u : unit | Rule_spec.gps_of v l === (match l with [] -> [] | p :: rest -> if p.village = v then p.gp :: Rule_spec.gps_of v rest else Rule_spec.gps_of v rest)} = Rule_spec.gps_of_def v l
let (some_unlike_is @ total) (g : t) (l : t list) : {u : unit | Rule_spec.some_unlike g l === (match l with [] -> false | h :: rest -> h <> g || Rule_spec.some_unlike g rest)} = Rule_spec.some_unlike_def g l
let (has_two_is @ total) (l : t list) : {u : unit | Rule_spec.has_two l === (match l with [] -> false | g :: rest -> Rule_spec.some_unlike g rest)} = Rule_spec.has_two_def l
let (with_two_is @ total) (l : Rule_spec.pair list) (ours : t list) : {u : unit | Rule_spec.with_two l ours === (match ours with [] -> 0Z | v :: rest -> Cell_spec.one_if (not (Cell_spec.is_in v rest) && Rule_spec.has_two (Rule_spec.gps_of v l)) + Rule_spec.with_two l rest)} = Rule_spec.with_two_def l ours
let (told_is @ total) (l : Rule_spec.row list) : {u : unit | Rule_spec.told l === (match l with [] -> [] | r :: rest -> r.kind :: r.at.village :: r.at.gp :: Rule_spec.told rest)} = Rule_spec.told_def l
let (all_rows_is @ total) (ours : t list) (source : Rule_spec.pair list) : {u : unit | Rule_spec.all_rows ours source === (let one = Rule_spec.ours_of ours source in Rule_spec.rows 1Z one (Rule_spec.rows 2Z (Rule_spec.added ours (Rule_spec.gps_in one) source) (Rule_spec.rows 3Z (Rule_spec.left_out (Rule_spec.villages_in one) ours) [])))} = Rule_spec.all_rows_def ours source
let (panchayats_is @ total) (list : t list) (source : Cell_spec.line list) : {u : unit | Rule_spec.panchayats list source === (let ours = Rule_spec.numbered list in let l = Rule_spec.pairs source in Rule_spec.unnumbered list :: Rule_spec.with_two (Rule_spec.ours_of ours l) ours :: Rule_spec.told (Rule_spec.sorted (Rule_spec.all_rows ours l)))} = Rule_spec.panchayats_def list source
(* Question_spec: reading, refusing and answering. *)
let (number_is @ total) (w : Question_spec.word) : {u : unit | Question_spec.number w === (match w with Some v -> v | None -> Cell_spec.m ())} = Question_spec.number_def w
let (is_odd_is @ total) (w : Question_spec.word) : {u : unit | Question_spec.is_odd w === (match w with Some _ -> false | None -> true)} = Question_spec.is_odd_def w
let (numbers_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.numbers l === (match l with [] -> [] | w :: rest -> Question_spec.number w :: Question_spec.numbers rest)} = Question_spec.numbers_def l
let (some_odd_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.some_odd l === (match l with [] -> false | w :: rest -> Question_spec.is_odd w || Question_spec.some_odd rest)} = Question_spec.some_odd_def l
let (words_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.words l === (match l with [] -> 0Z | _ :: rest -> 1Z + Question_spec.words rest)} = Question_spec.words_def l
let (split_is @ total) (n : t) (l : Question_spec.word list) : {u : unit | Question_spec.split n l === (if n <= 0Z then Question_spec.Split ([], l) else match l with [] -> Question_spec.Short | w :: rest -> (match Question_spec.split (n - 1Z) rest with Question_spec.Split (a, b) -> Question_spec.Split (w :: a, b) | Question_spec.Short -> Question_spec.Short))} = Question_spec.split_def n l
let (value_of_is @ total) (w : Question_spec.word) : {u : unit | Question_spec.value_of w === (let v = Question_spec.number w in if v = Cell_spec.m () then Cell_spec.Blank else Cell_spec.Num v)} = Question_spec.value_of_def w
let (values_of_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.values_of l === (match l with [] -> [] | w :: rest -> Question_spec.value_of w :: Question_spec.values_of rest)} = Question_spec.values_of_def l
let (line_of_is @ total) (f : t) (l : Question_spec.word list) : {u : unit | Question_spec.line_of f l === (match l with
      | [] -> Question_spec.No_line
      | key :: l ->
      if 0Z <= f then (match Question_spec.split f l with Question_spec.Split (a, b) -> Question_spec.Line ({ Cell_spec.key = Question_spec.number key; fields = Question_spec.values_of a; odd = Question_spec.is_odd key || Question_spec.some_odd a }, b) | Question_spec.Short -> Question_spec.No_line)
      else match l with
      | Some n :: l ->
      if n = Cell_spec.m () then Question_spec.Line ({ Cell_spec.key = Question_spec.number key; fields = [ Cell_spec.Blank ]; odd = Question_spec.is_odd key }, l)
      else if n < 0Z then Question_spec.No_line
      else (match Question_spec.split n l with Question_spec.Split (a, b) -> Question_spec.Line ({ Cell_spec.key = Question_spec.number key; fields = [ Cell_spec.Entries (Question_spec.numbers a) ]; odd = Question_spec.is_odd key || Question_spec.some_odd a }, b) | Question_spec.Short -> Question_spec.No_line)
      | _ -> Question_spec.No_line)} = Question_spec.line_of_def f l
let (lines_of_is @ total) (f : t) (n : t) (l : Question_spec.word list) : {u : unit | Question_spec.lines_of f n l === (if n <= 0Z then Question_spec.Lines_of ([], l)
      else match Question_spec.line_of f l with Question_spec.No_line -> Question_spec.No_lines | Question_spec.Line (x, l) -> (match Question_spec.lines_of f (n - 1Z) l with Question_spec.Lines_of (xs, l) -> Question_spec.Lines_of (x :: xs, l) | Question_spec.No_lines -> Question_spec.No_lines))} = Question_spec.lines_of_def f n l
let (layer_of_is @ total) (f : t) (l : Question_spec.word list) : {u : unit | Question_spec.layer_of f l === (match l with
      | Some there :: l ->
      if there = 0Z then Question_spec.Layer (Cell_spec.Absent, l)
      else if there = 1Z then
      (match l with Some n :: l -> if n < 0Z then Question_spec.No_layer else (match Question_spec.lines_of f n l with Question_spec.Lines_of (xs, l) -> Question_spec.Layer (Cell_spec.Lines xs, l) | Question_spec.No_lines -> Question_spec.No_layer) | _ -> Question_spec.No_layer)
      else Question_spec.No_layer
      | _ -> Question_spec.No_layer)} = Question_spec.layer_of_def f l
let (last_layer_is @ total) (f : t) (l : Question_spec.word list) : {u : unit | Question_spec.last_layer f l === (match Question_spec.layer_of f l with Question_spec.Layer (x, []) -> Some x | _ -> None)} = Question_spec.last_layer_def f l
let (read_villages_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.read_villages l === (match l with
      | of_ :: over :: gaps :: w :: Some q :: l ->
      if q < 1Z then None
      else
      (match Question_spec.split q l with
      | Question_spec.Short -> None
      | Question_spec.Split (asked, l) ->
      (match Question_spec.layer_of (-1Z) l with
      | Question_spec.No_layer -> None
      | Question_spec.Layer (lists, l) ->
      (match Question_spec.layer_of 4Z l with
      | Question_spec.No_layer -> None
      | Question_spec.Layer (distances, l) ->
      (match Question_spec.layer_of 2Z l with
      | Question_spec.No_layer -> None
      | Question_spec.Layer (animals, l) ->
      (match Question_spec.last_layer 1Z l with
      | None -> None
      | Some people -> Some (Question_spec.Villages { Question_spec.of_ = Question_spec.number of_; over = Question_spec.number over; gaps = Question_spec.number gaps; w = Question_spec.number w; asked = Question_spec.numbers asked; lists; distances; animals; people }))))))
      | _ -> None)} = Question_spec.read_villages_def l
let (read_features_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.read_features l === (match l with
      | s :: w :: l -> (match Question_spec.last_layer 2Z l with None -> None | Some layer -> Some (Question_spec.Features { Question_spec.s = Question_spec.number s; w = Question_spec.number w; odd_w = Question_spec.is_odd w; layer }))
      | _ -> None)} = Question_spec.read_features_def l
let (read_heights_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.read_heights l === (match l with
      | gaps :: weigh :: w :: l ->
      (match Question_spec.layer_of 3Z l with
      | Question_spec.No_layer -> None
      | Question_spec.Layer (heights, l) ->
      (match Question_spec.last_layer 1Z l with None -> None | Some areas -> Some (Question_spec.Heights { Question_spec.gaps = Question_spec.number gaps; weigh = Question_spec.number weigh; w = Question_spec.number w; odd_w = Question_spec.is_odd w; heights; areas })))
      | _ -> None)} = Question_spec.read_heights_def l
let (read_panchayats_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.read_panchayats l === (match l with
      | Some n :: l ->
      if n < 0Z then None
      else
      (match Question_spec.split n l with
      | Question_spec.Split (ours, Some m :: l) ->
      if m < 0Z then None else (match Question_spec.lines_of 1Z m l with Question_spec.Lines_of (source, []) -> Some (Question_spec.Panchayats { Question_spec.ours = Question_spec.numbers ours; odd = Question_spec.some_odd ours; source }) | _ -> None)
      | _ -> None)
      | _ -> None)} = Question_spec.read_panchayats_def l
let (read_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.read l === (match l with
      | Some kind :: l -> if kind = 3Z then Question_spec.read_villages l else if kind = 4Z then Question_spec.read_features l else if kind = 5Z then Question_spec.read_heights l else if kind = 6Z then Question_spec.read_panchayats l else None
      | _ -> None)} = Question_spec.read_def l
let (from_to_is @ total) (low : t) (v : t) (high : t) : {u : unit | Question_spec.from_to low v high === (low <= v && v <= high)} = Question_spec.from_to_def low v high
let (zero_or_one_is @ total) (a : t) : {u : unit | Question_spec.zero_or_one a === (a = 0Z || a = 1Z)} = Question_spec.zero_or_one_def a
let (all_from_to_is @ total) (low : t) (high : t) (l : t list) : {u : unit | Question_spec.all_from_to low high l === (match l with [] -> true | v :: rest -> Question_spec.from_to low v high && Question_spec.all_from_to low high rest)} = Question_spec.all_from_to_def low high l
let (value_short_is @ total) (v : Cell_spec.value) : {u : unit | Question_spec.value_short v === (match v with Cell_spec.Entries l -> Cell_spec.length l <= 1_000Z | Cell_spec.Blank | Cell_spec.Num _ -> true)} = Question_spec.value_short_def v
let (values_short_is @ total) (l : Cell_spec.value list) : {u : unit | Question_spec.values_short l === (match l with [] -> true | v :: rest -> Question_spec.value_short v && Question_spec.values_short rest)} = Question_spec.values_short_def l
let (lines_short_is @ total) (l : Cell_spec.line list) : {u : unit | Question_spec.lines_short l === (match l with [] -> true | x :: rest -> Question_spec.values_short x.fields && Question_spec.lines_short rest)} = Question_spec.lines_short_def l
let (how_many_is @ total) (l : Cell_spec.line list) : {u : unit | Question_spec.how_many l === (match l with [] -> 0Z | _ :: rest -> 1Z + Question_spec.how_many rest)} = Question_spec.how_many_def l
let (layer_small_is @ total) (l : Cell_spec.layer) : {u : unit | Question_spec.layer_small l === (match l with Cell_spec.Absent -> true | Cell_spec.Lines l -> Question_spec.how_many l <= 10_000_000Z && Question_spec.lines_short l)} = Question_spec.layer_small_def l
let (value_right_is @ total) (sort : Question_spec.topic) (j : t) (v : Cell_spec.value) : {u : unit | Question_spec.value_right sort j v === (match v with
      | Cell_spec.Blank -> (match sort with Question_spec.Kinds _ -> j <> 0Z | _ -> true)                      
      | Cell_spec.Entries _ -> true
      | Cell_spec.Num v ->
      (match sort with
      | Question_spec.Lists -> true
      | Question_spec.Distances -> Question_spec.from_to 0Z v 100_000_000Z                                     
      | Question_spec.Animals -> Question_spec.from_to 0Z v 10_000_000Z                                        
      | Question_spec.People -> Question_spec.from_to 0Z v 10_000Z                                             
      | Question_spec.Kinds s -> if j = 0Z then Question_spec.from_to 0Z v 1Z else Question_spec.from_to 1Z v s              
      | Question_spec.Height -> Question_spec.from_to (-1_000_000Z) v 10_000_000Z                              
      | Question_spec.Areas -> Question_spec.from_to 0Z v 10_000_000_000_000Z))} = Question_spec.value_right_def sort j v
let (values_right_is @ total) (sort : Question_spec.topic) (j : t) (l : Cell_spec.value list) : {u : unit | Question_spec.values_right sort j l === (match l with [] -> true | v :: rest -> Question_spec.value_right sort j v && Question_spec.values_right sort (j + 1Z) rest)} = Question_spec.values_right_def sort j l
let (lines_right_is @ total) (sort : Question_spec.topic) (l : Cell_spec.line list) : {u : unit | Question_spec.lines_right sort l === (match l with [] -> true | x :: rest -> not x.odd && 1Z <= x.key && Question_spec.values_right sort 0Z x.fields && Question_spec.lines_right sort rest)} = Question_spec.lines_right_def sort l
let (layer_right_is @ total) (sort : Question_spec.topic) (l : Cell_spec.layer) : {u : unit | Question_spec.layer_right sort l === (match l with Cell_spec.Absent -> true | Cell_spec.Lines l -> Question_spec.lines_right sort l)} = Question_spec.layer_right_def sort l
let (none_odd_is @ total) (l : Cell_spec.line list) : {u : unit | Question_spec.none_odd l === (match l with [] -> true | x :: rest -> not x.odd && Question_spec.none_odd rest)} = Question_spec.none_odd_def l
let (refusal_is @ total) (q : Question_spec.question) : {u : unit | Question_spec.refusal q === (match q with
      | Question_spec.Villages v ->
      if not (Question_spec.zero_or_one v.of_ && Question_spec.zero_or_one v.over && Question_spec.zero_or_one v.gaps && Question_spec.all_from_to 1Z v.w v.asked) then 11Z
      else if 100_000Z < v.w || not (Question_spec.layer_small v.lists && Question_spec.layer_small v.distances && Question_spec.layer_small v.animals && Question_spec.layer_small v.people) then 12Z
      else if not (Question_spec.layer_right Question_spec.Lists v.lists && Question_spec.layer_right Question_spec.Distances v.distances && Question_spec.layer_right Question_spec.Animals v.animals && Question_spec.layer_right Question_spec.People v.people) then 13Z
      else 0Z
      | Question_spec.Features f ->
      if not (Question_spec.from_to 0Z f.s 1_000Z && not f.odd_w) then 11Z
      else if not (Question_spec.from_to 1Z f.w 100_000Z && Question_spec.layer_small f.layer) then 12Z
      else if not (Question_spec.layer_right (Question_spec.Kinds f.s) f.layer) then 13Z
      else 0Z
      | Question_spec.Heights h ->
      if not (Question_spec.zero_or_one h.gaps && Question_spec.zero_or_one h.weigh && not h.odd_w) then 11Z
      else if not (Question_spec.from_to 1Z h.w 100_000Z && Question_spec.layer_small h.heights && (h.weigh = 0Z || Question_spec.layer_small h.areas)) then 12Z
      else if not (Question_spec.layer_right Question_spec.Height h.heights && (h.weigh = 0Z || Question_spec.layer_right Question_spec.Areas h.areas)) then 13Z
      else 0Z
      | Question_spec.Panchayats p -> if 10_000_000Z < Cell_spec.length p.ours || 10_000_000Z < Question_spec.how_many p.source then 12Z else if p.odd || not (Question_spec.none_odd p.source) then 13Z else 0Z)} = Question_spec.refusal_def q
let (of_villages_is @ total) (what : t) (of_ : t) (layer : Cell_spec.layer) (l : t list) : {u : unit | Question_spec.of_villages what of_ layer l === (match l with [] -> [] | v :: rest -> Rule_spec.of_village what of_ layer v :: Question_spec.of_villages what of_ layer rest)} = Question_spec.of_villages_def what of_ layer l
let (watershed_is @ total) (of_ : t) (over : t) (gaps : t) (list : Cell_spec.cell) (distances : Cell_spec.layer) (animals : Cell_spec.layer) (people : Cell_spec.layer) (rest : t list) : {u : unit | Question_spec.watershed of_ over gaps list distances animals people rest === (let l = Rule_spec.villages (Cell_spec.entries list) in let figure (what : t) (layer : Cell_spec.layer) (rest : t list) = Rule_spec.over_villages over gaps list (Question_spec.of_villages what of_ layer l) rest in
      figure 1Z distances (figure 2Z distances (figure 3Z animals (figure 4Z people rest))))} = Question_spec.watershed_def of_ over gaps list distances animals people rest
let (watersheds_is @ total) (of_ : t) (over : t) (gaps : t) (lists : Cell_spec.layer) (distances : Cell_spec.layer) (animals : Cell_spec.layer) (people : Cell_spec.layer) (asked : t list) : {u : unit | Question_spec.watersheds of_ over gaps lists distances animals people asked === (match asked with [] -> [] | w :: rest -> Question_spec.watershed of_ over gaps (Cell_spec.cell lists w 0Z) distances animals people (Question_spec.watersheds of_ over gaps lists distances animals people rest))} = Question_spec.watersheds_def of_ over gaps lists distances animals people asked
let (answer_is @ total) (q : Question_spec.question) : {u : unit | Question_spec.answer q === (match q with
      | Question_spec.Villages v -> Question_spec.watersheds v.of_ v.over v.gaps v.lists v.distances v.animals v.people v.asked
      | Question_spec.Features f -> Rule_spec.features f.w f.s f.layer
      | Question_spec.Heights h -> Rule_spec.relief_and_height h.gaps h.weigh (Rule_spec.spots h.heights h.areas 1Z h.w)
      | Question_spec.Panchayats p -> Rule_spec.panchayats p.ours p.source)} = Question_spec.answer_def q
let (reply_is @ total) (l : Question_spec.word list) : {u : unit | Question_spec.reply l === (match Question_spec.read l with None -> [ 2Z ] | Some q -> let why = Question_spec.refusal q in if why <> 0Z then [ why ] else 0Z :: Question_spec.answer q)} = Question_spec.reply_def l
END
cat > build/village_indicators/letters.ml <<'END'
let (at_is @ total) (b : Text_spec.characters) (i : int) : {u : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
let (line_end_is @ total) (b : Text_spec.characters) (i : int) : {u : unit | Text_spec.line_end b i === (if 0 <= i && i < Iarray.length b && Text_spec.at b i <> 10 then Text_spec.line_end b (i + 1) else i)} = Text_spec.line_end_def b i
let (chars_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {u : unit | Text_spec.chars b i stop === (if 0 <= i && i < stop then Text_spec.at b i :: Text_spec.chars b (i + 1) stop else [])} = Text_spec.chars_def b i stop
let (lines_from_is @ total) (b : Text_spec.characters) (i : int) : {u : unit | Text_spec.lines_from b i === (if 0 <= i && i < Iarray.length b then begin
      let e : int = Text_spec.line_end b i in
      Text_spec.chars b i e :: (if i <= e && e < Iarray.length b then Text_spec.lines_from b (e + 1) else [])
      end else [])} = Text_spec.lines_from_def b i
let (blank_is @ total) (c : int) : {u : unit | Text_spec.blank c === (c = 32 || c = 9 || c = 13)} = Text_spec.blank_def c
let (cut_is @ total) (t : Text_spec.text) : {u : unit | Text_spec.cut t === (match t with [] -> [ [] ] | c :: later -> (match Text_spec.cut later with [] -> [] | w :: more -> if Text_spec.blank c then [] :: w :: more else (c :: w) :: more))} = Text_spec.cut_def t
let (is_digit_is @ total) (c : int) : {u : unit | Text_spec.is_digit c === (48 <= c && c <= 57)} = Text_spec.is_digit_def c
let (digit_is @ total) (c : int) : {u : unit | Text_spec.digit c === (Bigint.of_int (c - 48))} = Text_spec.digit_def c
let (digits_from_is @ total) (v : Bigint.t) (w : Text_spec.text) : {u : unit | Text_spec.digits_from v w === (match w with [] -> Some v | c :: later -> if Text_spec.is_digit c then Text_spec.digits_from (Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c)) later else None)} = Text_spec.digits_from_def v w
let (number_in_is @ total) (w : Text_spec.text) : {u : unit | Text_spec.number_in w === (match w with
      | [] -> None
      | c :: later -> if c = 45 then (match later with [] -> None | _ -> (match Text_spec.digits_from 0Z later with Some v -> Some (Bigint.sub 0Z v) | None -> None)) else Text_spec.digits_from 0Z w)} = Text_spec.number_in_def w
let (words_of_is @ total) (l : Text_spec.text list) : {u : unit | Text_spec.words_of l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_spec.words_of later | _ -> Text_spec.number_in w :: Text_spec.words_of later))} = Text_spec.words_of_def l
let (last_digit_is @ total) (v : Bigint.t) : {u : unit | Text_spec.last_digit v === (48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0))} = Text_spec.last_digit_def v
let (digits_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {u : unit | Text_spec.digits v rest === (if Bigint.( < ) v 10Z then Text_spec.last_digit v :: rest else Text_spec.digits (Bigint.div v 10Z) (Text_spec.last_digit v :: rest))} = Text_spec.digits_def v rest
let (written_is @ total) (v : Bigint.t) (rest : Text_spec.text) : {u : unit | Text_spec.written v rest === (if Bigint.( < ) v 0Z then 45 :: Text_spec.digits (Bigint.neg v) rest else Text_spec.digits v rest)} = Text_spec.written_def v rest
let (line_text_is @ total) (l : Bigint.t list) : {u : unit | Text_spec.line_text l === (match l with [] -> [ 10 ] | v :: later -> (match later with [] -> Text_spec.written v [ 10 ] | _ -> Text_spec.written v (32 :: Text_spec.line_text later)))} = Text_spec.line_text_def l
let (answer_line_is @ total) (t : Text_spec.text) : {u : unit | Text_spec.answer_line t === (Text_spec.line_text (Question_spec.reply (Text_spec.words_of (Text_spec.cut t))))} = Text_spec.answer_line_def t
let (answers_is @ total) (l : Text_spec.text list) : {u : unit | Text_spec.answers l === (match l with [] -> [] | t :: later -> Text_spec.answer_line t :: Text_spec.answers later)} = Text_spec.answers_def l
let (output_is @ total) (b : Text_spec.characters) : {u : unit | Text_spec.output b === (Text_spec.answers (Text_spec.lines_from b 0))} = Text_spec.output_def b
let (is_place_is @ total) (b : Text_spec.characters) (i : int) : {u : unit | Program.is_place b i === (0 <= i && i <= Iarray.length b)} = ()
let (sort_of_is @ total) (c : int) : {u : unit | Text_laws.sort_of c === (match c with
      | 32 | 9 | 13 -> Text_laws.Between | 10 -> Text_laws.Feed | 45 -> Text_laws.Minus
      | 48 -> Text_laws.Digit 0Z | 49 -> Text_laws.Digit 1Z | 50 -> Text_laws.Digit 2Z | 51 -> Text_laws.Digit 3Z | 52 -> Text_laws.Digit 4Z | 53 -> Text_laws.Digit 5Z | 54 -> Text_laws.Digit 6Z | 55 -> Text_laws.Digit 7Z | 56 -> Text_laws.Digit 8Z | 57 -> Text_laws.Digit 9Z
      | _ -> Text_laws.Other)} = Text_laws.sort_of_def c
let (bytes_is @ total) (b : Text_spec.characters) (i : int) (stop : int) : {u : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (append_is @ total) (a : Text_spec.text) (b : Text_spec.text) : {u : unit | Text_laws.append a b === (match a with [] -> b | c :: later -> c :: Text_laws.append later b)} = Text_laws.append_def a b
let (glued_is @ total) (l : Text_spec.text list) : {u : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later -> Text_laws.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_is @ total) (w : Text_spec.text) : {u : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (no_feeds_is @ total) (l : Text_spec.text list) : {u : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_is @ total) (b : Text_spec.characters) : {u : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {u : unit | Text_laws.cut_into b l === ((Text_laws.no_feeds l && Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b)))} = Text_laws.cut_into_def b l
let (solid_is @ total) (w : Text_spec.text) : {u : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with Text_laws.Between -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_is @ total) (t : Text_spec.text) (w : Text_spec.text) : {u : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more -> (match t with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (is_cut_is @ total) (t : Text_spec.text) (l : Text_spec.text list) : {u : unit | Text_laws.is_cut t l === (match l with
      | [] -> false
      | w :: more ->
      Text_laws.solid w
      && (match Text_laws.after t w with
      | None -> false
      | Some [] -> (match more with [] -> true | _ -> false)
      | Some (c :: later) -> (match Text_laws.sort_of c with Text_laws.Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (places_is @ total) (w : Text_spec.text) : {u : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places later) 10Z)} = Text_laws.places_def w
let (value_is @ total) (w : Text_spec.text) : {u : unit | Text_laws.value w === (match w with
      | [] -> Some 0Z
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
let (stands_for_is @ total) (w : Text_spec.text) : {u : unit | Text_laws.stands_for w === (match w with
      | [] -> None
      | [ _ ] -> Text_laws.value w
      | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} = Text_laws.stands_for_def w
let (said_is @ total) (l : Text_spec.text list) : {u : unit | Text_laws.said l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_laws.said later | _ -> Text_laws.stands_for w :: Text_laws.said later))} = Text_laws.said_def l
let (spoken_is @ total) (l : Bigint.t list) : {u : unit | Text_laws.spoken l === (match l with [] -> [] | v :: later -> (match later with [] -> Text_spec.written v [] | _ -> Text_spec.written v (32 :: Text_laws.spoken later)))} = Text_laws.spoken_def l
let (whole_is @ total) (l : Bigint.t list) : {u : unit | Text_laws.whole l === (match l with [] -> [] | v :: later -> Some v :: Text_laws.whole later)} = Text_laws.whole_def l
let (neat_is @ total) (place : int) (t : Text_spec.text) : {u : unit | Text_laws.neat place t === (match t with
      | [ 10 ] -> 2 <= place
      | 32 :: rest -> 2 <= place && Text_laws.neat 0 rest
      | 45 :: rest -> place = 0 && Text_laws.neat 1 rest
      | 48 :: rest -> place <> 1 && place <> 3 && Text_laws.neat (if place = 0 then 3 else 2) rest
      | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && Text_laws.neat 2 rest
      | _ -> false)} = Text_laws.neat_def place t
let (bare_is @ total) (t : Text_spec.text) : {u : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c :: Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_is @ total) (t : Text_spec.text) : {u : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later with [] -> c = 10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
let (is_line_of_is @ total) (l : Bigint.t list) (out : Text_spec.text) : {u : unit | Text_laws.is_line_of l out === ((Text_laws.neat 0 out && Text_laws.one_line out && Text_laws.said (Text_spec.cut (Text_laws.bare out)) === Text_laws.whole l))} = Text_laws.is_line_of_def l out
END
# A law for inputs that do not exist, or for few, says little. Here are inputs of any size that meet the conditions of the laws above.
cat > build/village_indicators/premises.ml <<'END'
open Bigint
open Cell_spec
open Question_spec
(* Accepted questions of any size, up to the limits of the rule: any number of lines in each layer, entries in each list, watersheds and watersheds that are
   asked for. All their numbers are 1. *)
let[@def] rec ones (n : t) : t list = if n <= 0Z then [] else 1Z :: ones (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec one_values (n : t) : value list = if n <= 0Z then [] else Num 1Z :: one_values (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
(* The words of [n] ones, and then the others. *)
let[@def] rec one_words (n : t) (rest : word list) : word list = if n <= 0Z then rest else Some 1Z :: one_words (n - 1Z) rest
[@@decreases if n < 0Z then 0Z else n]
let rec (ones_read @ total) (n : {n : t | 0Z <= n}) (rest : word list) :
    {u : unit | split n (one_words n rest) === Split (one_words n [], rest) && numbers (one_words n []) === ones n && values_of (one_words n []) === one_values n && not (some_odd (one_words n [])) && length (ones n) = n} =
  let a = one_words n [] in split_def n (one_words n rest); one_words_def n rest; one_words_def n []; numbers_def a; values_of_def a; some_odd_def a; ones_def n; one_values_def n; length_def (ones n);
  number_def (Some 1Z); value_of_def (Some 1Z); is_odd_def (Some 1Z); if n = 0Z then () else ones_read (n - 1Z) rest
[@@decreases n]
let rec (ones_asked @ total) (w : {w : t | 1Z <= w}) (n : t) : {u : unit | all_from_to 1Z w (ones n)} = ones_def n; all_from_to_def 1Z w (ones n); from_to_def 1Z 1Z w; if n <= 0Z then () else ones_asked w (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (ones_right @ total) (k : {k : topic | match k with Kinds s -> 1Z <= s | _ -> true}) (j : t) (f : t) : {u : unit | values_right k j (one_values f) && values_short (one_values f)} =
  one_values_def f; values_right_def k j (one_values f); values_short_def (one_values f); value_right_def k j (Num 1Z); value_short_def (Num 1Z);
  from_to_def 0Z 1Z 100_000_000Z; from_to_def 0Z 1Z 10_000_000Z; from_to_def 0Z 1Z 10_000Z; from_to_def 0Z 1Z 1Z; from_to_def (-1_000_000Z) 1Z 10_000_000Z; from_to_def 0Z 1Z 10_000_000_000_000Z; (match k with Kinds s -> from_to_def 1Z 1Z s | _ -> ());
  if f <= 0Z then () else ones_right k (j + 1Z) (f - 1Z)
[@@decreases if f < 0Z then 0Z else f]

(* A line with key 1: [f] numbers, or with an [f] below 0 a list of [e] entries. *)
let[@def] one_line (f : t) (e : t) : line = { key = 1Z; fields = (if f < 0Z then [ Entries (ones e) ] else one_values f); odd = false }
let[@def] line_words (f : t) (e : t) (rest : word list) : word list = Some 1Z :: (if f < 0Z then Some e :: one_words e rest else one_words f rest)
let (line_reads @ total) (f : t) (e : {e : t | 0Z <= e}) (rest : word list) : {u : unit | line_of f (line_words f e rest) === Line (one_line f e, rest)} =
  line_words_def f e rest; one_line_def f e; line_of_def f (line_words f e rest); number_def (Some 1Z); is_odd_def (Some 1Z); if f < 0Z then ones_read e rest else ones_read f rest
let[@def] rec same_lines (f : t) (e : t) (n : t) : line list = if n <= 0Z then [] else one_line f e :: same_lines f e (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec lines_words (f : t) (e : t) (n : t) (rest : word list) : word list = if n <= 0Z then rest else line_words f e (lines_words f e (n - 1Z) rest)
[@@decreases if n < 0Z then 0Z else n]
let rec (lines_read @ total) (f : t) (e : {e : t | 0Z <= e}) (n : {n : t | 0Z <= n}) (rest : word list) : {u : unit | lines_of f n (lines_words f e n rest) === Lines_of (same_lines f e n, rest) && how_many (same_lines f e n) = n} =
  same_lines_def f e n; lines_words_def f e n rest; lines_of_def f n (lines_words f e n rest); how_many_def (same_lines f e n);
  if n = 0Z then () else begin lines_read f e (n - 1Z) rest; line_reads f e (lines_words f e (n - 1Z) rest) end
[@@decreases n]
let rec (lines_fine @ total) (k : {k : topic | match k with Kinds s -> 1Z <= s | _ -> true}) (f : t) (e : {e : t | 0Z <= e && e <= 1_000Z}) (n : t) :
    {u : unit | let l = same_lines f e n in lines_short l && lines_right k l && none_odd l} =
  let l = same_lines f e n in same_lines_def f e n; lines_short_def l; lines_right_def k l; none_odd_def l; one_line_def f e; ones_right k 0Z f; ones_read e [];
  let x = Entries (ones e) in values_short_def [ x ]; values_short_def []; value_short_def x; values_right_def k 0Z [ x ]; values_right_def k 1Z []; value_right_def k 0Z x;
  if n <= 0Z then () else lines_fine k f e (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]

(* A layer of [n] such lines, or for an [n] below 0 an absent one. *)
let[@def] layer_words (f : t) (e : t) (n : t) (rest : word list) : word list = if n < 0Z then Some 0Z :: rest else Some 1Z :: Some n :: lines_words f e n rest
let[@def] same_layer (f : t) (e : t) (n : t) : layer = if n < 0Z then Absent else Lines (same_lines f e n)
let (layer_reads @ total) (k : {k : topic | match k with Kinds s -> 1Z <= s | _ -> true}) (f : t) (e : {e : t | 0Z <= e && e <= 1_000Z}) (n : {n : t | -1Z <= n && n <= 10_000_000Z}) (rest : word list) :
    {u : unit | let x = same_layer f e n in layer_of f (layer_words f e n rest) === Layer (x, rest) && layer_small x && layer_right k x && (match rest with [] -> last_layer f (layer_words f e n rest) === Some x | _ -> true)} =
  layer_words_def f e n rest; same_layer_def f e n; layer_of_def f (layer_words f e n rest); (if n < 0Z then () else begin lines_read f e n rest; lines_fine k f e n end); layer_small_def (same_layer f e n); layer_right_def k (same_layer f e n); last_layer_def f (layer_words f e n rest)

(* {1 The four sections} *)

let[@def transparent] zero_or_1 (v : t) : bool = v = 0Z || v = 1Z
let[@def transparent] most (n : t) : bool = -1Z <= n && n <= 10_000_000Z
let[@def] words_3 (of_ : t) (over : t) (gaps : t) (w : t) (q : t) (e : t) (a : t) (b : t) (c : t) (d : t) : word list =
  Some 3Z :: Some of_ :: Some over :: Some gaps :: Some w :: Some q :: one_words q (layer_words (-1Z) e a (layer_words 4Z 0Z b (layer_words 2Z 0Z c (layer_words 1Z 0Z d []))))
let (met_3 @ total) (of_ : {v : t | zero_or_1 v}) (over : {v : t | zero_or_1 v}) (gaps : {v : t | zero_or_1 v}) (w : {w : t | 1Z <= w && w <= 100_000Z}) (q : {q : t | 1Z <= q}) (e : {e : t | 0Z <= e && e <= 1_000Z})
    (a : {n : t | most n}) (b : {n : t | most n}) (c : {n : t | most n}) (d : {n : t | most n}) :
    {u : unit | let s = { of_; over; gaps; w; asked = ones q; lists = same_layer (-1Z) e a; distances = same_layer 4Z 0Z b; animals = same_layer 2Z 0Z c; people = same_layer 1Z 0Z d } in
      read (words_3 of_ over gaps w q e a b c d) === Some (Villages s) && refusal (Villages s) = 0Z} =
  let s = { of_; over; gaps; w; asked = ones q; lists = same_layer (-1Z) e a; distances = same_layer 4Z 0Z b; animals = same_layer 2Z 0Z c; people = same_layer 1Z 0Z d } in
  let r4 = layer_words 1Z 0Z d [] in let r3 = layer_words 2Z 0Z c r4 in let r2 = layer_words 4Z 0Z b r3 in let r1 = layer_words (-1Z) e a r2 in
  layer_reads People 1Z 0Z d []; layer_reads Animals 2Z 0Z c r4; layer_reads Distances 4Z 0Z b r3; layer_reads Lists (-1Z) e a r2; ones_read q r1; ones_asked w q;
  let l = words_3 of_ over gaps w q e a b c d in words_3_def of_ over gaps w q e a b c d; read_def l; read_villages_def (Some of_ :: Some over :: Some gaps :: Some w :: Some q :: one_words q r1);
  number_def (Some of_); number_def (Some over); number_def (Some gaps); number_def (Some w); refusal_def (Villages s); zero_or_one_def of_; zero_or_one_def over; zero_or_one_def gaps
let[@def] words_4 (s : t) (w : t) (n : t) : word list = Some 4Z :: Some s :: Some w :: layer_words 2Z 0Z n []
let (met_4 @ total) (s : {s : t | 1Z <= s && s <= 1_000Z}) (w : {w : t | 1Z <= w && w <= 100_000Z}) (n : {n : t | most n}) :
    {u : unit | let x = { s; w; odd_w = false; layer = same_layer 2Z 0Z n } in read (words_4 s w n) === Some (Features x) && refusal (Features x) = 0Z} =
  let x = { s; w; odd_w = false; layer = same_layer 2Z 0Z n } in let r = layer_words 2Z 0Z n [] in
  layer_reads (Kinds s) 2Z 0Z n []; words_4_def s w n; read_def (words_4 s w n); read_features_def (Some s :: Some w :: r); number_def (Some s); number_def (Some w); is_odd_def (Some w);
  refusal_def (Features x); from_to_def 0Z s 1_000Z; from_to_def 1Z w 100_000Z
(* With any [S], and with one of 0, for which no sector is allowed: each line has none. An [n] below 0 is an absent layer again. *)
let[@def] none_line (u : unit) : line = { key = 1Z; fields = [ Num 1Z; Blank ]; odd = false }
let[@def] rec none_lines (n : t) : line list = if n <= 0Z then [] else none_line () :: none_lines (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec none_words (n : t) : word list = if n <= 0Z then [] else Some 1Z :: Some 1Z :: Some (m ()) :: none_words (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (none_read @ total) (s : t) (n : {n : t | 0Z <= n}) : {u : unit | let l = none_lines n in lines_of 2Z n (none_words n) === Lines_of (l, []) && how_many l = n && lines_short l && lines_right (Kinds s) l} =
  let l = none_lines n in let r = none_words (n - 1Z) in let a : word list = [ Some 1Z; Some (m ()) ] in let b : word list = [ Some (m ()) ] in
  none_lines_def n; none_words_def n; lines_of_def 2Z n (none_words n); how_many_def l; lines_short_def l; lines_right_def (Kinds s) l; none_line_def ();
  if n = 0Z then () else begin
    none_read s (n - 1Z); line_of_def 2Z (none_words n); split_def 2Z (Some 1Z :: Some (m ()) :: r); split_def 1Z (Some (m ()) :: r); split_def 0Z r;
    number_def (Some 1Z); number_def (Some (m ())); is_odd_def (Some 1Z); is_odd_def (Some (m ())); some_odd_def a; some_odd_def b; some_odd_def []; values_of_def a; values_of_def b; values_of_def []; value_of_def (Some 1Z); value_of_def (Some (m ()));
    let x = Num 1Z in values_short_def [ x; Blank ]; values_short_def [ Blank ]; values_short_def []; value_short_def x; value_short_def Blank;
    values_right_def (Kinds s) 0Z [ x; Blank ]; values_right_def (Kinds s) 1Z [ Blank ]; values_right_def (Kinds s) 2Z []; value_right_def (Kinds s) 0Z x; value_right_def (Kinds s) 1Z Blank; from_to_def 0Z 1Z 1Z end
[@@decreases n]
let[@def] words_4_none (s : t) (w : t) (n : t) : word list = Some 4Z :: Some s :: Some w :: (if n < 0Z then [ Some 0Z ] else Some 1Z :: Some n :: none_words n)
let (met_4_none @ total) (s : {s : t | 0Z <= s && s <= 1_000Z}) (w : {w : t | 1Z <= w && w <= 100_000Z}) (n : {n : t | most n}) :
    {u : unit | let x = { s; w; odd_w = false; layer = (if n < 0Z then Absent else Lines (none_lines n)) } in read (words_4_none s w n) === Some (Features x) && refusal (Features x) = 0Z} =
  let y = if n < 0Z then Absent else Lines (none_lines n) in let x = { s; w; odd_w = false; layer = y } in let r : word list = if n < 0Z then [ Some 0Z ] else Some 1Z :: Some n :: none_words n in
  (if n < 0Z then () else none_read s n); number_def (Some 0Z); number_def (Some n); is_odd_def (Some 0Z); layer_of_def 2Z r; last_layer_def 2Z r; layer_small_def y; layer_right_def (Kinds s) y; words_4_none_def s w n; read_def (words_4_none s w n); read_features_def (Some s :: Some w :: r); number_def (Some s); number_def (Some w); is_odd_def (Some w);
  refusal_def (Features x); from_to_def 0Z s 1_000Z; from_to_def 1Z w 100_000Z
let[@def] words_5 (gaps : t) (weigh : t) (w : t) (a : t) (b : t) : word list = Some 5Z :: Some gaps :: Some weigh :: Some w :: layer_words 3Z 0Z a (layer_words 1Z 0Z b [])
let (met_5 @ total) (gaps : {v : t | zero_or_1 v}) (weigh : {v : t | zero_or_1 v}) (w : {w : t | 1Z <= w && w <= 100_000Z}) (a : {n : t | most n}) (b : {n : t | most n}) :
    {u : unit | let x = { gaps; weigh; w; odd_w = false; heights = same_layer 3Z 0Z a; areas = same_layer 1Z 0Z b } in read (words_5 gaps weigh w a b) === Some (Heights x) && refusal (Heights x) = 0Z} =
  let x = { gaps; weigh; w; odd_w = false; heights = same_layer 3Z 0Z a; areas = same_layer 1Z 0Z b } in let r = layer_words 1Z 0Z b [] in
  layer_reads Areas 1Z 0Z b []; layer_reads Height 3Z 0Z a r; words_5_def gaps weigh w a b; read_def (words_5 gaps weigh w a b); read_heights_def (Some gaps :: Some weigh :: Some w :: layer_words 3Z 0Z a r);
  number_def (Some gaps); number_def (Some weigh); number_def (Some w); is_odd_def (Some w); refusal_def (Heights x); zero_or_one_def gaps; zero_or_one_def weigh; from_to_def 1Z w 100_000Z
let[@def] words_6 (n : t) (a : t) : word list = Some 6Z :: Some n :: one_words n (Some a :: lines_words 1Z 0Z a [])
let (met_6 @ total) (n : {n : t | 0Z <= n && n <= 10_000_000Z}) (a : {n : t | 0Z <= n && n <= 10_000_000Z}) :
    {u : unit | let x = { ours = ones n; odd = false; source = same_lines 1Z 0Z a } in read (words_6 n a) === Some (Panchayats x) && refusal (Panchayats x) = 0Z} =
  let x = { ours = ones n; odd = false; source = same_lines 1Z 0Z a } in let r = Some a :: lines_words 1Z 0Z a [] in
  ones_read n r; lines_read 1Z 0Z a []; lines_fine Lists 1Z 0Z a; words_6_def n a; read_def (words_6 n a); read_panchayats_def (Some n :: one_words n r); refusal_def (Panchayats x)
(* What [contract] and [no_other] ask of the lines that are given out holds of those of the definition, for every input. *)
let (met_right @ total) (s : string) : {u : unit | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in Text_laws.cut_into b l && Whole_laws.all_right l (Text_spec.output b)} =
  ghost_ (let b = Vox_string_view.contents s in Whole_laws.all_says_def b (Text_spec.lines_from b 0) (Whole_laws.everything s); Text_spec.output_def b)
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat village_indicators/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp village_indicators/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp village_indicators/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the definition and of the
# second statement has its equation above, and so has each of the laws on missing values.
"$python" -I -B $native/village_indicators/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml cell_spec.ml rule_spec.ml question_spec.ml -- text_spec.ml text_laws.ml whole_laws.ml heart_laws.ml -- -- program.ml
# said.txt is what the compiler reads in the statements of contract.ml, with the types and words that they reach. It was read, and has to stay as it is.
# program.ml is among the files with statements, as run.ml asks `Program.next` for each line: its type says what that gives.
"$python" -I -B $native/said.py $native/village_indicators/said.txt "${own[@]}" "${shared[@]}" -- contract.ml premises.ml program.ml -- words.ml letters.ml -- -- Bigint Iarray Iarray.Refined Int.Refined Vox_iarray Vox_string_view -- contract.ml program.ml
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only the definition and the code are linked, and not the laws.
cmx=($(for m in $files; do [ "$m" = text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o village_indicators
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/village_indicators/$t.py $out/village_indicators; done
finish
