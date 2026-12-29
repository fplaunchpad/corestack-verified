#!/bin/bash -p
# Checks everything, links the runner to native/build/village_records/village_records, and tests it. order.txt has the files in their order:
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/village_records; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec cell_spec rule_spec column_spec question_spec text_spec tree sort index scan writing program text_laws plain place_laws name_laws refusal_laws cell_laws heart_laws matching_laws village_laws shed_laws height_laws column_laws group_laws answer_laws whole_laws unique_laws same_laws"
[ "$(tr '\n' ' ' < village_records/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/village_records/'; grep '^zones/' village_records/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / village_records/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo __pycache__)
strange=$(ls -A village_records | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in village_records zones areas trusted.py $(sed '/^vox/d; s/$/.ml/; /^zones/!s#^#village_records/#' village_records/order.txt) village_records/run.ml village_records/{marks,model,examples,effects,runner_test}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
twice=$(sed 's#.*/##' village_records/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat village_records/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / village_records/order.txt) run; do f=village_records/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|class|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' village_records/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 village_records/run.ml)
[ "${run_sum%% *}" = 65435edbde35c239eec07c89cd19d31d75db960d9eb8a7f36c3b7e8eddffc384 ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' village_records/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then section 2: what each
# figure says of a missing cell. Then the limits and the lists of the rule. Nothing is opened at the top and each name is in full, so that nothing in the
# other files can stand for something else here.
cat > build/village_records/contract.ml <<'END'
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
  Cell_laws.nearest_is a b; Plain.is_nearest_def a b (Cell_spec.nearest a b)
(* Section 2. A figure is honest when its value is M exactly when its reason is not 0. It rests on some cells when it is honest and has the reason of the first
   missing one, and 0 when none is missing. *)
let (honest_is @ total) (f : Cell_spec.figure) : {u : unit | Heart_laws.honest f === ((f.Cell_spec.v === (-1_000_000_000_000Z)) === not (f.Cell_spec.why === 0Z))} = Heart_laws.honest_def f
let (rests_on_is @ total) (l : Cell_spec.figure list) (f : Cell_spec.figure) : {u : unit | Heart_laws.rests_on l f === (Heart_laws.honest f && f.Cell_spec.why === Cell_spec.first_missing l)} = Heart_laws.rests_on_def l f
let (first_missing_is @ total) (c : Cell_spec.figure) (l : Cell_spec.figure list) :
    {u : unit | Cell_spec.first_missing [] = 0Z && Cell_spec.first_missing (c :: l) === (if Bigint.( = ) c.Cell_spec.why 0Z then Cell_spec.first_missing l else c.Cell_spec.why)} = Cell_spec.first_missing_def []; Cell_spec.first_missing_def (c :: l)
(* A cell: 1 no layer, 7 no number, 2 no line, 3 lines that differ, 4 a blank, in this order. A number is matched when it has a line. *)
let (cells @ total) (layer : Cell_spec.layer) (key : Bigint.t) (j : Bigint.t) :
    {u : unit | let c = Cell_spec.cell layer key j in let s = Cell_spec.state layer key in Heart_laws.honest c
      && (if Bigint.( = ) s 0Z then c.Cell_spec.why === 0Z || c.Cell_spec.why === 3Z || c.Cell_spec.why === 4Z else c.Cell_spec.why === s)
      && s === (match layer with Cell_spec.Absent -> 1Z | Cell_spec.Lines l -> if Bigint.( < ) key 1Z then 7Z else if Cell_spec.has_line key l then 0Z else 2Z)} =
  Heart_laws.cell_honest layer key j; Heart_laws.state_first layer key j; Cell_spec.state_def layer key
let (cell_reasons @ total) (l : Cell_spec.line list) (key : {k : Bigint.t | Bigint.( <= ) 1Z k}) (j : Bigint.t) :
    {u : unit | (Cell_spec.cell (Cell_spec.Lines l) key j).Cell_spec.why === (match Cell_spec.found key j l with [] -> 2Z | v :: rest -> if not (Cell_spec.all_same v rest) then 3Z else if Bigint.( = ) v (-1_000_000_000_000Z) then 4Z else 0Z)} =
  Cell_spec.cell_def (Cell_spec.Lines l) key j; Cell_spec.missing_def 2Z; Cell_spec.missing_def 3Z; Cell_spec.missing_def 4Z; match Cell_spec.found key j l with [] -> () | v :: _ -> Cell_spec.known_def v
(* The layers of an accepted question are such as the next laws ask for: [is_fine kind table n] says that each line is in the ranges and has [n] fields. *)
let (accepted_is_fine @ total) (l : Bigint.t option list) (q : {q : Question_spec.question | Question_spec.read l === Some q && Question_spec.refusal q === 0Z}) :
    {u : unit | let k = q.Question_spec.kind in (not (k === 4Z) || Heart_laws.is_fine 4Z 2Z 10Z q.Question_spec.two) && (not (k === 6Z) || Heart_laws.is_fine 6Z 2Z 4Z q.Question_spec.two)
      && (not (k === 8Z) || Question_spec.lines_right 8Z 1Z (Question_spec.lines_in q.Question_spec.one))} = Answer_laws.fine_told l q
let (section_3_coverage @ total) (there : bool) (part : {p : Bigint.t | Bigint.( <= ) 0Z p}) (whole : {w : Bigint.t | Bigint.( <= ) 0Z w}) :
    {u : unit | let f = Rule_spec.coverage there part whole in Heart_laws.honest f && f.Cell_spec.why === (if not there then 1Z else if Bigint.( = ) whole 0Z then 5Z else 0Z)} = Heart_laws.coverage_departs there part whole
let (section_4_quiet @ total) (quiet : Bigint.t) (c : Cell_spec.figure) :
    {u : unit | let d = Rule_spec.hush quiet c in if Bigint.( = ) quiet 1Z && Bigint.( = ) c.Cell_spec.why 4Z then d.Cell_spec.v === 0Z && d.Cell_spec.why === 0Z else d === c} = Heart_laws.quiet_departs quiet c
let (section_4_sums @ total) (quiet : Bigint.t) (counts : {x : Cell_spec.layer | Heart_laws.is_fine 4Z 2Z 10Z x}) (village : Bigint.t) (j : Bigint.t) (n : Bigint.t) :
    {u : unit | let l = Rule_spec.part (Rule_spec.hushed quiet (Cell_spec.look counts 10Z village).Cell_spec.cells) j n in Heart_laws.rests_on l (Cell_spec.total l)} = Heart_laws.herd_keeps quiet counts village j n
let (sections_6_and_8_gaps @ total) (gaps : Bigint.t) (l : Cell_spec.figure list) :
    {u : unit | let why = Cell_spec.gap_reason gaps l in
      if Bigint.( = ) (Cell_spec.count l) 0Z then why === 5Z else if Bigint.( = ) gaps 1Z && Bigint.( <= ) 1Z (Cell_spec.knowns l) then why === 0Z else why === Cell_spec.first_missing l && (Bigint.( <> ) gaps 1Z || Bigint.( <> ) why 0Z)} = Heart_laws.gaps_depart gaps l
let (section_6_product @ total) (x : {x : Cell_spec.figure | Heart_laws.honest x && Heart_laws.is_up x}) (p : {p : Cell_spec.figure | Heart_laws.honest p && Heart_laws.is_up p}) : {u : unit | Heart_laws.rests_on [ x; p ] (Rule_spec.product x p)} = Heart_laws.product_keeps x p
let (is_up_is @ total) (c : Cell_spec.figure) : {u : unit | Heart_laws.is_up c === (Bigint.( <> ) c.Cell_spec.why 0Z || Bigint.( <= ) 0Z c.Cell_spec.v)} = Heart_laws.is_up_def c
let (section_6_figures @ total) (gaps : Bigint.t) (weigh : Bigint.t) (records : {x : Cell_spec.layer | Heart_laws.is_fine 6Z 2Z 4Z x}) (keys : Bigint.t list) :
    {u : unit | let l = Cell_spec.looks records 4Z keys in let a = Rule_spec.column 0Z l in let x = if Bigint.( = ) weigh 1Z then Rule_spec.products l else Rule_spec.column 1Z l in let why = Cell_spec.gap_reason gaps x in
      let f = Cell_spec.over (Cell_spec.gap_reason gaps a) (Cell_spec.known_sum a) in let g = Rule_spec.mean gaps weigh l in
      Heart_laws.honest f && f.Cell_spec.why === Cell_spec.gap_reason gaps a && Heart_laws.honest g && g.Cell_spec.why === (if Bigint.( <> ) why 0Z then why else if Bigint.( = ) weigh 1Z && Bigint.( = ) (Rule_spec.weights l) 0Z then 5Z else 0Z)} =
  Heart_laws.group_departs gaps weigh records keys
let (section_7_area @ total) (from : {f : Bigint.t | Bigint.( <= ) 0Z f && Bigint.( <= ) f 3Z}) (column : bool) (s : Rule_spec.shed) :
    {u : unit | Rule_spec.area from column s === (if from === 0Z || (from === 2Z && s.Rule_spec.own.Cell_spec.why === 0Z) || (from === 3Z && column) then s.Rule_spec.own else s.Rule_spec.shape)} = Heart_laws.area_departs from column s
let (section_7_flag @ total) (least : Bigint.t) (area : {a : Cell_spec.figure | Heart_laws.honest a}) (label : {b : Cell_spec.figure | Heart_laws.honest b}) (yes : bool) :
    {u : unit | let f = Rule_spec.flag least area label yes in Heart_laws.honest f
      && f.Cell_spec.why === (if Bigint.( <> ) area.Cell_spec.why 0Z then area.Cell_spec.why else if Bigint.( <= ) area.Cell_spec.v least then 0Z else label.Cell_spec.why)
      && (not (f.Cell_spec.why === 0Z) || f.Cell_spec.v === (if Bigint.( < ) least area.Cell_spec.v && yes then 1Z else 0Z))} = Heart_laws.flag_departs least area label yes
let (section_8_figures @ total) (gaps : Bigint.t) (xs : {xs : Cell_spec.line list | Question_spec.lines_right 8Z 1Z xs}) :
    {u : unit | let l = Rule_spec.pixels xs in let why = Cell_spec.gap_reason gaps l in let low = Cell_spec.over why (Bigint.( * ) 10Z (Rule_spec.lowest l)) in let high = Cell_spec.over why (Bigint.( * ) 10Z (Rule_spec.highest l)) in
      let mean = if Bigint.( <> ) why 0Z then Cell_spec.missing why else Cell_spec.known (Cell_spec.nearest (Bigint.( * ) 10Z (Cell_spec.known_sum l)) (Cell_spec.knowns l)) in
      Heart_laws.honest low && low.Cell_spec.why === why && Heart_laws.honest high && high.Cell_spec.why === why && Heart_laws.honest mean && mean.Cell_spec.why === why} =
  Heart_laws.relief_departs gaps xs; let l = Rule_spec.pixels xs in let why = Cell_spec.gap_reason gaps l in Heart_laws.is_height_def why (Cell_spec.over why (Bigint.( * ) 10Z (Rule_spec.lowest l))); Heart_laws.is_height_def why (Cell_spec.over why (Bigint.( * ) 10Z (Rule_spec.highest l)));
  Heart_laws.is_height_def why (if Bigint.( <> ) why 0Z then Cell_spec.missing why else Cell_spec.known (Cell_spec.nearest (Bigint.( * ) 10Z (Cell_spec.known_sum l)) (Cell_spec.knowns l)))
(* {1 Limits and lists of the rule, written out}  A mistake that stands in the definition and in the second statement alike fails here, and so does one
   that stands in words.ml too. *)
(* Section 9: the order of the refusals. *)
let (refused @ total) (q : Question_spec.question) :
    {u : unit | Question_spec.refusal q === (if not (Question_spec.arguments_right q) then 11Z else if not (Question_spec.sizes_right q) then 12Z
      else if not (Question_spec.lines_right q.Question_spec.kind 1Z (Question_spec.lines_in q.Question_spec.one) && Question_spec.lines_right q.Question_spec.kind 2Z (Question_spec.lines_in q.Question_spec.two)) then 13Z else 0Z)} = Question_spec.refusal_def q
let (arguments_are @ total) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) (d : Bigint.t) (one : Cell_spec.layer) (two : Cell_spec.layer) :
    {u : unit | let right (kind : Bigint.t) = Question_spec.arguments_right { Question_spec.kind; a; b; c; d; odd_ = false; one; two } in let choice (v : Bigint.t) = v === 0Z || v === 1Z in
      let limit (has : Bigint.t) (v : Bigint.t) = (has === 0Z && v === 0Z) || (has === 1Z && Bigint.( <= ) (-1_000_000_000_000_000_000Z) v && Bigint.( <= ) v 1_000_000_000_000_000_000Z) in let l = Question_spec.lines_in one in
      right 3Z === (Bigint.( <= ) 0Z a && Bigint.( <= ) a 1_000Z) && right 4Z === (choice a && Question_spec.all_from_to 1Z 1_000_000_000Z (Question_spec.keys_of l))
      && right 51Z === (limit a b && limit c d && (a === 0Z || c === 0Z || Bigint.( <= ) b d))
      && right 52Z === (Bigint.( <= ) 1Z (Question_spec.how_many l) && Bigint.( <= ) (Question_spec.how_many l) 100Z && Question_spec.none_odd l && Column_spec.names_right (Column_spec.all_called l))
      && right 6Z === (choice a && choice b && choice c) && right 8Z === choice a
      && right 7Z === (Bigint.( <= ) 1Z a && Bigint.( <= ) a 100_000Z && Bigint.( <= ) 0Z b && Bigint.( <= ) b 3Z && Bigint.( <= ) 0Z c && Bigint.( <= ) c 100_000_000_000_000Z)} =
  let q (kind : Bigint.t) : {q : Question_spec.question | q === { Question_spec.kind; a; b; c; d; odd_ = false; one; two }} = { Question_spec.kind; a; b; c; d; odd_ = false; one; two } in
  Question_spec.arguments_right_def (q 3Z); Question_spec.arguments_right_def (q 4Z); Question_spec.arguments_right_def (q 51Z); Question_spec.arguments_right_def (q 52Z); Question_spec.arguments_right_def (q 6Z); Question_spec.arguments_right_def (q 7Z); Question_spec.arguments_right_def (q 8Z);
  Question_spec.from_to_def 0Z a 1_000Z; Question_spec.choice_def a; Question_spec.choice_def b; Question_spec.choice_def c; Question_spec.limit_right_def a b; Question_spec.limit_right_def c d; Question_spec.names_fine_def (Question_spec.lines_in one);
  Question_spec.from_to_def (-1_000_000_000_000_000_000Z) b 1_000_000_000_000_000_000Z; Question_spec.from_to_def (-1_000_000_000_000_000_000Z) d 1_000_000_000_000_000_000Z; Question_spec.from_to_def 1Z (Question_spec.how_many (Question_spec.lines_in one)) 100Z;
  Question_spec.from_to_def 1Z a 100_000Z; Question_spec.from_to_def 0Z b 3Z; Question_spec.from_to_def 0Z c 100_000_000_000_000Z
(* A name has to be there, and to differ from each other one. *)
let (names_are @ total) (t : Bigint.t list) (l : Bigint.t list list) :
    {u : unit | Column_spec.names_right (t :: l) === (not (t === []) && not (Column_spec.is_among t l) && Column_spec.names_right l) && Column_spec.is_among t (t :: l) && not (Column_spec.is_among t [])} =
  Column_spec.names_right_def (t :: l); Column_spec.is_among_def t (t :: l); Column_spec.is_among_def t []; Name_laws.same_is t t
let (sizes_are @ total) (q : Question_spec.question) :
    {u : unit | let k = q.Question_spec.kind in let one = Question_spec.how_many (Question_spec.lines_in q.Question_spec.one) in let two = Question_spec.how_many (Question_spec.lines_in q.Question_spec.two) in
      Question_spec.sizes_right q === ((k === 4Z || k === 52Z || Bigint.( <= ) one (if k === 8Z then 1_000_000_000Z else 10_000_000Z)) && Bigint.( <= ) two 10_000_000Z
        && (not (k === 3Z) || Question_spec.all_with q.Question_spec.a (Question_spec.lines_in q.Question_spec.two))
        && (not (k === 52Z) || (Question_spec.all_short (Question_spec.lines_in q.Question_spec.one) && Question_spec.all_short (Question_spec.lines_in q.Question_spec.two))))} =
  Question_spec.sizes_right_def q; Question_spec.most_of_first_def q.Question_spec.kind; Question_spec.few_def (Question_spec.most_of_first q.Question_spec.kind) q.Question_spec.one; Question_spec.few_def 10_000_000Z q.Question_spec.two
let (short_is @ total) (x : Cell_spec.line) (l : Cell_spec.line list) :
    {u : unit | Question_spec.all_short (x :: l) === (Bigint.( <= ) (Cell_spec.length x.Cell_spec.fields) 1_000Z && Question_spec.all_short l) && Question_spec.how_many (x :: l) === Bigint.( + ) 1Z (Question_spec.how_many l)} = Question_spec.all_short_def (x :: l); Question_spec.how_many_def (x :: l)
(* Sections 1 and 9, what may stand in each place. [fits_is] says what a span means: M is in With_gaps. *)
let (spans_are @ total) (j : Bigint.t) :
    {u : unit | let village = Question_spec.Always (1Z, 1_000_000_000Z) in let row = Question_spec.With_gaps (-1_000_000_000Z, 1_000_000_000Z) in let value = Question_spec.With_gaps (-1_000_000_000_000_000_000Z, 1_000_000_000_000_000_000Z) in
      Question_spec.key_span 3Z 1Z === row && Question_spec.key_span 3Z 2Z === village && Question_spec.key_span 4Z 2Z === village && Question_spec.key_span 6Z 1Z === row && Question_spec.key_span 6Z 2Z === village && Question_spec.key_span 7Z 1Z === village && Question_spec.key_span 7Z 2Z === village
      && Question_spec.key_span 8Z 1Z === Question_spec.With_gaps (-100_000Z, 1_000_000Z) && Question_spec.key_span 52Z 1Z === Question_spec.Any && Question_spec.key_span 52Z 2Z === Question_spec.Any && Question_spec.key_span 51Z 1Z === Question_spec.Any && Question_spec.key_span 4Z 1Z === Question_spec.Any
      && Question_spec.field_span 3Z 2Z j === value && Question_spec.field_span 51Z 1Z j === value && Question_spec.field_span 52Z 1Z j === Question_spec.Any && Question_spec.field_span 52Z 2Z j === Question_spec.Any
      && Question_spec.field_span 4Z 2Z j === Question_spec.With_gaps (0Z, 10_000_000Z) && Question_spec.field_span 6Z 1Z j === Question_spec.With_gaps (1Z, 1_000_000_000Z)
      && Question_spec.field_span 6Z 2Z 0Z === Question_spec.With_gaps (0Z, 100_000_000Z) && Question_spec.field_span 6Z 2Z 1Z === Question_spec.With_gaps (0Z, 1_000_000Z) && Question_spec.field_span 6Z 2Z 2Z === Question_spec.With_gaps (0Z, 100_000_000Z) && Question_spec.field_span 6Z 2Z 3Z === Question_spec.With_gaps (1Z, 3Z)
      && Question_spec.field_span 7Z 1Z j === Question_spec.With_gaps (0Z, 100_000_000_000_000Z) && Question_spec.field_span 7Z 2Z j === Question_spec.With_gaps (0Z, 3Z)} =
  Question_spec.key_span_def 3Z 1Z; Question_spec.key_span_def 3Z 2Z; Question_spec.key_span_def 4Z 1Z; Question_spec.key_span_def 4Z 2Z; Question_spec.key_span_def 6Z 1Z; Question_spec.key_span_def 6Z 2Z; Question_spec.key_span_def 7Z 1Z; Question_spec.key_span_def 7Z 2Z;
  Question_spec.key_span_def 8Z 1Z; Question_spec.key_span_def 52Z 1Z; Question_spec.key_span_def 52Z 2Z; Question_spec.key_span_def 51Z 1Z; Question_spec.field_span_def 3Z 2Z j; Question_spec.field_span_def 51Z 1Z j; Question_spec.field_span_def 52Z 1Z j; Question_spec.field_span_def 52Z 2Z j;
  Question_spec.field_span_def 4Z 2Z j; Question_spec.field_span_def 6Z 1Z j; Question_spec.field_span_def 6Z 2Z 0Z; Question_spec.field_span_def 6Z 2Z 1Z; Question_spec.field_span_def 6Z 2Z 2Z; Question_spec.field_span_def 6Z 2Z 3Z; Question_spec.field_span_def 7Z 1Z j; Question_spec.field_span_def 7Z 2Z j
let (fits_is @ total) (low : Bigint.t) (high : Bigint.t) (v : Bigint.t) :
    {u : unit | let within = Bigint.( <= ) low v && Bigint.( <= ) v high in Question_spec.fits Question_spec.Any v && Question_spec.fits (Question_spec.Always (low, high)) v === within && Question_spec.fits (Question_spec.With_gaps (low, high)) v === (v === (-1_000_000_000_000Z) || within)} =
  Question_spec.fits_def Question_spec.Any v; Question_spec.fits_def (Question_spec.Always (low, high)) v; Question_spec.fits_def (Question_spec.With_gaps (low, high)) v; Question_spec.from_to_def low v high
(* Section 5: the signs that change, with every other sign as it is; and what is missing. *)
let (signs_are @ total) (c : Bigint.t) :
    {u : unit | Column_spec.plain_sign c === (if Bigint.( <= ) 65Z c && Bigint.( <= ) c 90Z then Bigint.( + ) c 32Z else if c === 9Z || c === 10Z || c === 13Z || c === 45Z || c === 95Z then 32Z else c)} = Column_spec.plain_sign_def c
let (missing_names @ total) (x : Cell_spec.line) :
    {u : unit | let t = Column_spec.tidy x.Cell_spec.fields in Column_spec.called x === (if Bigint.( = ) x.Cell_spec.key 0Z || t === [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] then [] else t)} =
  Column_spec.called_def x; Column_spec.no_data_def (); Name_laws.same_is (Column_spec.tidy x.Cell_spec.fields) (Column_spec.no_data ())
(* {1 The types}  A type could carry a condition, and then a law about all its things would be about the few that it leaves. A thing of each type that a law
   ranges over can be made from any parts, and those with several forms have no others than these. *)
let (any_characters @ total) (l : char iarray) : {r : Text_spec.characters | r === l} = l
let (any_text @ total) (l : int list) : {r : Text_spec.text | r === l} = l
let (any_word @ total) (v : Bigint.t option) : {r : Question_spec.word | r === v} = v
let (any_line @ total) (key : Bigint.t) (fields : Bigint.t list) (odd : bool) : {r : Cell_spec.line | r.Cell_spec.key = key && r.Cell_spec.fields === fields && r.Cell_spec.odd = odd} = { Cell_spec.key; fields; odd }
let (any_layer @ total) (l : Cell_spec.line list) : Cell_spec.layer list = [ Cell_spec.Absent; Cell_spec.Lines l ]
let (forms_of_layers @ total) (l : Cell_spec.layer) : int = match l with Cell_spec.Absent -> 0 | Cell_spec.Lines _ -> 1
let (any_figure @ total) (v : Bigint.t) (why : Bigint.t) : {r : Cell_spec.figure | r.Cell_spec.v = v && r.Cell_spec.why = why} = { Cell_spec.v; why }
let (any_look @ total) (key_ : Bigint.t) (state_ : Bigint.t) (cells : Cell_spec.figure list) : {r : Cell_spec.look | r.Cell_spec.key_ = key_ && r.Cell_spec.state_ = state_ && r.Cell_spec.cells === cells} = { Cell_spec.key_; state_; cells }
let (any_shed @ total) (own : Cell_spec.figure) (shape : Cell_spec.figure) (label : Cell_spec.figure) : {r : Rule_spec.shed | r.Rule_spec.own === own && r.Rule_spec.shape === shape && r.Rule_spec.label === label} = { Rule_spec.own; shape; label }
let (any_question @ total) (kind : Bigint.t) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) (d : Bigint.t) (odd_ : bool) (one : Cell_spec.layer) (two : Cell_spec.layer) :
    {r : Question_spec.question | r.Question_spec.kind = kind && r.Question_spec.a = a && r.Question_spec.b = b && r.Question_spec.c = c && r.Question_spec.d = d && r.Question_spec.odd_ = odd_ && r.Question_spec.one === one && r.Question_spec.two === two} =
  { Question_spec.kind; a; b; c; d; odd_; one; two }
let (any_span @ total) (low : Bigint.t) (high : Bigint.t) : Question_spec.span list = [ Question_spec.Any; Question_spec.With_gaps (low, high); Question_spec.Always (low, high) ]
let (forms_of_spans @ total) (s : Question_spec.span) : int = match s with Question_spec.Any -> 0 | Question_spec.With_gaps (_, _) -> 1 | Question_spec.Always (_, _) -> 2
let (any_view @ total) (l : Bigint.t option list) (p : Bigint.t) (f : Bigint.t) (key : Bigint.t) : {r : Plain.view | r.Plain.l === l && r.Plain.p = p && r.Plain.f = f && r.Plain.key = key} = { Plain.l; p; f; key }
let (any_sort @ total) (d : Bigint.t) : Text_laws.sort list = [ Text_laws.Between; Text_laws.Feed; Text_laws.Minus; Text_laws.Digit d; Text_laws.Other ]
let (forms_of_sorts @ total) (s : Text_laws.sort) : int = match s with Text_laws.Between -> 0 | Text_laws.Feed -> 1 | Text_laws.Minus -> 2 | Text_laws.Digit _ -> 3 | Text_laws.Other -> 4
let (any_place @ total) (from : int) : {r : Program.place | r.Program.from = from} = { Program.from }
let (any_step @ total) (t : Text_spec.text) (p : Program.place) : Program.step list = [ Program.Done; Program.Line (t, p) ]
END
# What each word of the second statement and of the definition means, as an equation: plain.ml, the four files of the definition, whole_laws.ml, and in
# letters.ml the words about characters, which are numbers of the machine. So a word that says less, or that says something else in the definition and in the
# second statement alike, ends the build. Only Bigint of the library of OCaml is opened, for its signs.
cat > build/village_records/words.ml <<'END'
open Bigint
(* Plain. *)
let (gone_is @ total) (u : unit) : {r_ : unit | Plain.gone () === (-1_000_000_000_000Z)} = ()
let (amount_is @ total) (l : t option list) : {r_ : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)} = Plain.amount_def l
let (number_at_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain.number_at l i === (match l with [] -> 0Z | w :: rest -> if i <= 0Z then (match w with None -> Plain.gone () | Some v -> v) else Plain.number_at rest (i - 1Z))} = Plain.number_at_def l i
let (odd_at_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain.odd_at l i === (match l with [] -> false | w :: rest -> if i <= 0Z then (match w with None -> true | Some _ -> false) else Plain.odd_at rest (i - 1Z))} = Plain.odd_at_def l i
let (size_is @ total) (a : t list) : {r_ : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (out_is @ total) (a : t list) (i : t) : {r_ : unit | Plain.out a i === (match a with [] -> 0Z | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (agree_is @ total) (a : bool) (b : bool) : {r_ : unit | Plain.agree a b === (if a then b else not b)} = ()
let (outside_is @ total) (low : t) (v : t) (high : t) : {r_ : unit | Plain.outside low v high === (v < low || high < v)} = ()
let (behind_line_is @ total) (l : t option list) (p : t) (f : t) : {r_ : unit | Plain.behind_line l p f === (if not (f < 0Z) then (if Plain.amount l < p + 1Z + f then -1Z else p + 1Z + f)
  else
    let count = Plain.number_at l (p + 1Z) in
    if Plain.amount l <= p + 1Z || Plain.odd_at l (p + 1Z) || count < 0Z || Plain.amount l < p + 2Z + count then -1Z else p + 2Z + count)} = Plain.behind_line_def l p f
let (behind_lines_is @ total) (l : t option list) (p : t) (f : t) (m : t) : {r_ : unit | Plain.behind_lines l p f m === (if m <= 0Z then p else let next = Plain.behind_line l p f in if next < 0Z then -1Z else Plain.behind_lines l next f (m - 1Z))} = Plain.behind_lines_def l p f m
let (behind_table_is @ total) (l : t option list) (p : t) (f : t) : {r_ : unit | Plain.behind_table l p f === (if p < 0Z || Plain.amount l <= p || Plain.odd_at l p then -1Z
  else if Plain.number_at l p = 0Z then p + 1Z
  else if Plain.number_at l p <> 1Z || Plain.amount l <= p + 1Z || Plain.odd_at l (p + 1Z) || Plain.number_at l (p + 1Z) < 0Z then -1Z
  else Plain.behind_lines l (p + 2Z) f (Plain.number_at l (p + 1Z)))} = Plain.behind_table_def l p f
let (first_field_is @ total) (p : t) (f : t) : {r_ : unit | Plain.first_field p f === (if f < 0Z then p + 2Z else p + 1Z)} = Plain.first_field_def p f
let (first_shape_is @ total) (kind : t) : {r_ : unit | Plain.first_shape kind === (if kind = 3Z || kind = 4Z || kind = 8Z then 0Z else if kind = 6Z || kind = 51Z then 1Z else if kind = 7Z then 2Z else -1Z)} = Plain.first_shape_def kind
let (second_shape_is @ total) (kind : t) : {r_ : unit | Plain.second_shape kind === (if kind = 8Z || kind = 51Z then 0Z else if kind = 7Z then 1Z else if kind = 6Z then 4Z else if kind = 4Z then 10Z else -1Z)} = Plain.second_shape_def kind
let (second_is @ total) (l : t option list) : {r_ : unit | Plain.second l === (Plain.behind_table l 5Z (Plain.first_shape (Plain.number_at l 0Z)))} = Plain.second_def l
let (line_count_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain.line_count l p === (if Plain.number_at l p = 0Z then 0Z else Plain.number_at l (p + 1Z))} = Plain.line_count_def l p
let (only_zeros_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.only_zeros l i stop === (stop <= i || (Plain.number_at l i = 0Z && Plain.only_zeros l (i + 1Z) stop))} = Plain.only_zeros_def l i stop
let (entries_fine_is @ total) (l : t option list) (kind : t) (p : t) (f : t) (m : t) : {r_ : unit | Plain.entries_fine l kind p f m === (m <= 0Z
  || ((let key = Plain.number_at l p in
       key = 1Z || (if kind = 52Z then key = 0Z && Plain.number_at l (p + 1Z) = 0Z else (key = 0Z || key = 2Z) && Plain.only_zeros l (Plain.first_field p f) (Plain.behind_line l p f)))
    && Plain.entries_fine l kind (Plain.behind_line l p f) f (m - 1Z)))} = Plain.entries_fine_def l kind p f m
let (table_fine_is @ total) (l : t option list) (kind : t) (p : t) (f : t) : {r_ : unit | Plain.table_fine l kind p f === (Plain.number_at l p = 0Z || Plain.entries_fine l kind (p + 2Z) f (Plain.number_at l (p + 1Z)))} = Plain.table_fine_def l kind p f
let (is_question_is @ total) (l : t option list) : {r_ : unit | Plain.is_question l === (let kind = Plain.number_at l 0Z in let v (i : t) = Plain.number_at l i in
  7Z <= Plain.amount l && not (Plain.odd_at l 0Z)
  && (kind = 3Z || kind = 4Z || kind = 6Z || kind = 7Z || kind = 8Z || kind = 51Z || kind = 52Z)
  && (kind <> 52Z || v 1Z = 0Z) && (kind = 6Z || kind = 7Z || kind = 51Z || (v 2Z = 0Z && v 3Z = 0Z)) && (kind = 51Z || v 4Z = 0Z)
  && Plain.behind_table l (Plain.second l) (Plain.second_shape kind) = Plain.amount l
  && (kind = 7Z || kind = 8Z || kind = 51Z || v 5Z = 1Z) && ((kind <> 8Z && kind <> 51Z) || v (Plain.second l) = 0Z)
  && ((kind <> 51Z && kind <> 52Z) || (Plain.table_fine l kind 5Z (Plain.first_shape kind) && Plain.table_fine l kind (Plain.second l) (Plain.second_shape kind))))} = Plain.is_question_def l
let (is_gap_is @ total) (c : t) : {r_ : unit | Plain.is_gap c === (c = 32Z || c = 45Z || c = 95Z || c = 13Z || (9Z <= c && c <= 10Z))} = Plain.is_gap_def c
let (is_sign_is @ total) (c : t) (d : t) : {r_ : unit | Plain.is_sign c d === (c = d || (65Z <= c && c <= 90Z && d - c = 32Z) || (65Z <= d && d <= 90Z && c - d = 32Z))} = Plain.is_sign_def c d
let (past_gaps_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.past_gaps l i stop === (if i < stop && Plain.is_gap (Plain.number_at l i) then Plain.past_gaps l (i + 1Z) stop else i)} = Plain.past_gaps_def l i stop
let (alike_is @ total) (l : t option list) (i : t) (stop : t) (k : t) (last : t) (inside : bool) : {r_ : unit | Plain.alike l i stop k last inside === (let x = Plain.past_gaps l i stop in let y = Plain.past_gaps l k last in
  if stop <= x || last <= y then stop <= x && last <= y
  else (not inside || Plain.agree (i < x) (k < y)) && Plain.is_sign (Plain.number_at l x) (Plain.number_at l y) && Plain.alike l (x + 1Z) stop (y + 1Z) last true)} = Plain.alike_def l i stop k last inside
let (is_small_is @ total) (c : t) (d : t) : {r_ : unit | Plain.is_small c d === (if 65Z <= c && c <= 90Z then c - 65Z = d - 97Z else c = d)} = Plain.is_small_def c d
let (reads_is @ total) (l : t option list) (i : t) (stop : t) (name : t list) (state : t) : {r_ : unit | Plain.reads l i stop name state === (if stop <= i then (match name with [] -> true | _ -> false)
  else
    let c = Plain.number_at l i in
    if Plain.is_gap c then Plain.reads l (i + 1Z) stop name (if state = 0Z then 0Z else 2Z)
    else
      match name with
      | [] -> false
      | d :: rest -> if state = 2Z then (d = 32Z && (match rest with [] -> false | e :: rest -> Plain.is_small c e && Plain.reads l (i + 1Z) stop rest 1Z)) else Plain.is_small c d && Plain.reads l (i + 1Z) stop rest 1Z)} = Plain.reads_def l i stop name state
let (no_data__is @ total) (u : unit) : {r_ : unit | Plain.no_data_ () === ([ 96Z + 14Z; 96Z + 15Z; 32Z; 96Z + 4Z; 96Z + 1Z; 96Z + 20Z; 96Z + 1Z ])} = Plain.no_data__def ()
let (says_nothing_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.says_nothing l i stop === (Plain.reads l i stop [] 0Z || Plain.reads l i stop (Plain.no_data_ ()) 0Z)} = Plain.says_nothing_def l i stop
let (nameless_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain.nameless l p === (Plain.number_at l p = 0Z || Plain.says_nothing l (p + 2Z) (Plain.behind_line l p (-1Z)))} = Plain.nameless_def l p
let (same_name_is @ total) (l : t option list) (p : t) (q : t) : {r_ : unit | Plain.same_name l p q === (Plain.alike l (p + 2Z) (Plain.behind_line l p (-1Z)) (q + 2Z) (Plain.behind_line l q (-1Z)) false)} = Plain.same_name_def l p q
let (name_among_is @ total) (l : t option list) (p : t) (q : t) (m : t) : {r_ : unit | Plain.name_among l p q m === (0Z < m && (Plain.same_name l p q || Plain.name_among l p (Plain.behind_line l q (-1Z)) (m - 1Z)))} = Plain.name_among_def l p q m
let (some_outside_is @ total) (l : t option list) (i : t) (stop : t) (low : t) (high : t) : {r_ : unit | Plain.some_outside l i stop low high === (i < stop && (Plain.outside low (Plain.number_at l i) high || Plain.some_outside l (i + 1Z) stop low high))} = Plain.some_outside_def l i stop low high
let (some_odd_word_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.some_odd_word l i stop === (i < stop && (Plain.odd_at l i || Plain.some_odd_word l (i + 1Z) stop))} = Plain.some_odd_word_def l i stop
let (bad_names_is @ total) (l : t option list) (p : t) (m : t) : {r_ : unit | Plain.bad_names l p m === (0Z < m && (let next = Plain.behind_line l p (-1Z) in Plain.some_odd_word l p next || Plain.nameless l p || Plain.name_among l p next (m - 1Z) || Plain.bad_names l next (m - 1Z)))} = Plain.bad_names_def l p m
let (bad_limit_is @ total) (has : t) (v : t) : {r_ : unit | Plain.bad_limit has v === (if has = 0Z then v <> 0Z else has <> 1Z || Plain.outside (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z)} = Plain.bad_limit_def has v
let (not_named_is @ total) (v : t) : {r_ : unit | Plain.not_named v === (v <> 0Z && v <> 1Z)} = Plain.not_named_def v
let (bad_argument_is @ total) (l : t option list) : {r_ : unit | Plain.bad_argument l === (let kind = Plain.number_at l 0Z in let v (i : t) = Plain.number_at l i in
  Plain.some_odd_word l 1Z 5Z
  || (if kind = 3Z then v 1Z <= -1Z || 1_001Z <= v 1Z
      else if kind = 4Z then Plain.not_named (v 1Z) || Plain.some_outside l 7Z (Plain.second l) 1Z 1_000_000_000Z
      else if kind = 6Z then Plain.not_named (v 1Z) || Plain.not_named (v 2Z) || Plain.not_named (v 3Z)
      else if kind = 7Z then v 1Z <= 0Z || 100_001Z <= v 1Z || v 2Z <= -1Z || 4Z <= v 2Z || Plain.outside 0Z (v 3Z) 100_000_000_000_000Z
      else if kind = 8Z then Plain.not_named (v 1Z)
      else if kind = 51Z then Plain.bad_limit (v 1Z) (v 2Z) || Plain.bad_limit (v 3Z) (v 4Z) || (v 1Z = 1Z && v 3Z = 1Z && v 4Z < v 2Z)
      else v 6Z <= 0Z || 101Z <= v 6Z || Plain.bad_names l 7Z (v 6Z)))} = Plain.bad_argument_def l
let (some_uneven_is @ total) (l : t option list) (p : t) (m : t) (low : t) (high : t) : {r_ : unit | Plain.some_uneven l p m low high === (0Z < m && (Plain.outside low (Plain.number_at l (p + 1Z)) high || Plain.some_uneven l (Plain.behind_line l p (-1Z)) (m - 1Z) low high))} = Plain.some_uneven_def l p m low high
let (bad_size_is @ total) (l : t option list) : {r_ : unit | Plain.bad_size l === (let kind = Plain.number_at l 0Z in let e = Plain.second l in let m = Plain.line_count l e in
  10_000_001Z <= m
  || (kind <> 4Z && kind <> 52Z && (if kind = 8Z then 1_000_000_001Z else 10_000_001Z) <= Plain.line_count l 5Z)
  || (kind = 3Z && Plain.some_uneven l (e + 2Z) m (Plain.number_at l 1Z) (Plain.number_at l 1Z))
  || (kind = 52Z && (Plain.some_uneven l 7Z (Plain.number_at l 6Z) 0Z 1_000Z || Plain.some_uneven l (e + 2Z) m 0Z 1_000Z)))} = Plain.bad_size_def l
let (key_fits_is @ total) (kind : t) (is_second : bool) (v : t) : {r_ : unit | Plain.key_fits kind is_second v === (if kind = 52Z || ((kind = 4Z || kind = 51Z) && not is_second) then true
  else if is_second || kind = 7Z then not (Plain.outside 1Z v 1_000_000_000Z)
  else v = Plain.gone () || (if kind = 8Z then not (Plain.outside (-100_000Z) v 1_000_000Z) else not (Plain.outside (-1_000_000_000Z) v 1_000_000_000Z)))} = Plain.key_fits_def kind is_second v
let (field_fits_is @ total) (kind : t) (is_second : bool) (j : t) (v : t) : {r_ : unit | Plain.field_fits kind is_second j v === (v = Plain.gone () || kind = 52Z || kind = 8Z
  || (if kind = 4Z then not (Plain.outside 0Z v 10_000_000Z)
      else if kind = 6Z then
        (if not is_second then not (Plain.outside 1Z v 1_000_000_000Z) else if j = 1Z then not (Plain.outside 0Z v 1_000_000Z) else if j = 0Z || j = 2Z then not (Plain.outside 0Z v 100_000_000Z) else v = 1Z || v = 2Z || v = 3Z)
      else if kind = 7Z then (if is_second then v = 0Z || v = 1Z || v = 2Z || v = 3Z else not (Plain.outside 0Z v 100_000_000_000_000Z))
      else not (Plain.outside (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z)))} = Plain.field_fits_def kind is_second j v
let (some_misfit_is @ total) (l : t option list) (i : t) (stop : t) (kind : t) (is_second : bool) (j : t) : {r_ : unit | Plain.some_misfit l i stop kind is_second j === (i < stop && (not (Plain.field_fits kind is_second j (Plain.number_at l i)) || Plain.some_misfit l (i + 1Z) stop kind is_second (j + 1Z)))} = Plain.some_misfit_def l i stop kind is_second j
let (bad_lines_is @ total) (l : t option list) (p : t) (f : t) (m : t) (kind : t) (is_second : bool) : {r_ : unit | Plain.bad_lines l p f m kind is_second === (0Z < m
  && (let next = Plain.behind_line l p f in
      Plain.some_odd_word l p next || not (Plain.key_fits kind is_second (Plain.number_at l p)) || Plain.some_misfit l (Plain.first_field p f) next kind is_second 0Z || Plain.bad_lines l next f (m - 1Z) kind is_second))} = Plain.bad_lines_def l p f m kind is_second
let (bad_range_is @ total) (l : t option list) : {r_ : unit | Plain.bad_range l === (let kind = Plain.number_at l 0Z in let e = Plain.second l in
  Plain.bad_lines l 7Z (Plain.first_shape kind) (Plain.line_count l 5Z) kind false || Plain.bad_lines l (e + 2Z) (Plain.second_shape kind) (Plain.line_count l e) kind true)} = Plain.bad_range_def l
let (is_refused_is @ total) (l : t option list) (why : t) : {r_ : unit | Plain.is_refused l why === ((why = 11Z && Plain.bad_argument l) || (why = 12Z && Plain.bad_size l && not (Plain.bad_argument l)) || (why = 13Z && Plain.bad_range l && not (Plain.bad_size l) && not (Plain.bad_argument l)))} = Plain.is_refused_def l why
let (is_accepted_is @ total) (l : t option list) : {r_ : unit | Plain.is_accepted l === (not (Plain.bad_argument l || Plain.bad_size l || Plain.bad_range l))} = Plain.is_accepted_def l
let (last_line_is @ total) (l : t option list) (p : t) (f : t) (m : t) (key : t) : {r_ : unit | Plain.last_line l p f m key === (if m <= 0Z then -1Z else let later = Plain.last_line l (Plain.behind_line l p f) f (m - 1Z) key in if 0Z <= later then later else if Plain.number_at l p = key then p else -1Z)} = Plain.last_line_def l p f m key
let (home_is @ total) (v : Plain.view) : {r_ : unit | Plain.home v === (Plain.last_line v.l (v.p + 2Z) v.f (Plain.number_at v.l (v.p + 1Z)) v.key)} = Plain.home_def v
let (some_other_is @ total) (l : t option list) (p : t) (f : t) (m : t) (key : t) (j : t) (x : t) : {r_ : unit | Plain.some_other l p f m key j x === (0Z < m && ((Plain.number_at l p = key && Plain.number_at l (Plain.first_field p f + j) <> x) || Plain.some_other l (Plain.behind_line l p f) f (m - 1Z) key j x))} = Plain.some_other_def l p f m key j x
let (seen_is @ total) (v : Plain.view) (j : t) : {r_ : unit | Plain.seen v j === (Plain.number_at v.l (Plain.first_field (Plain.home v) v.f + j))} = Plain.seen_def v j
let (match__is @ total) (v : Plain.view) : {r_ : unit | Plain.match_ v === (if Plain.number_at v.l v.p = 0Z then 1Z else if v.key <= 0Z then 7Z else if Plain.home v < 0Z then 2Z else 0Z)} = Plain.match__def v
let (why_is @ total) (v : Plain.view) (j : t) : {r_ : unit | Plain.why v j === (if Plain.match_ v <> 0Z then Plain.match_ v
  else if Plain.some_other v.l (v.p + 2Z) v.f (Plain.number_at v.l (v.p + 1Z)) v.key j (Plain.seen v j) then 3Z
  else if Plain.seen v j = Plain.gone () then 4Z
  else 0Z)} = Plain.why_def v j
let (is_figure_is @ total) (a : t list) (o : t) (reason : t) (v : t) : {r_ : unit | Plain.is_figure a o reason v === (Plain.out a (o + 1Z) = reason && Plain.out a o = (if reason = 0Z then v else Plain.gone ()))} = Plain.is_figure_def a o reason v
let (is_nearest_is @ total) (p : t) (q : t) (r : t) : {r_ : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (is_quotient_is @ total) (a : t list) (o : t) (reason : t) (p : t) (q : t) : {r_ : unit | Plain.is_quotient a o reason p q === (Plain.out a (o + 1Z) = reason && (if reason = 0Z then Plain.is_nearest p q (Plain.out a o) else Plain.out a o = Plain.gone ()))} = Plain.is_quotient_def a o reason p q
let (or_else_is @ total) (r : t) (s : t) : {r_ : unit | Plain.or_else r s === (if r = 0Z then s else r)} = ()
let (why_gaps_is @ total) (gaps : t) (n : t) (k : t) (first : t) : {r_ : unit | Plain.why_gaps gaps n k first === (if n = 0Z then 5Z else if k = n || (gaps = 1Z && 1Z <= k) then 0Z else first)} = ()
let (record_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain.record l i === ({ Plain.l; p = Plain.second l; f = -1Z; key = Plain.number_at l i })} = Plain.record_def l i
let (comes_again_is @ total) (l : t option list) (v : t) (i : t) (stop : t) : {r_ : unit | Plain.comes_again l v i stop === (i < stop && (Plain.number_at l i = v || Plain.comes_again l v (i + 1Z) stop))} = Plain.comes_again_def l v i stop
let (no_number_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.no_number l i stop === (if stop <= i then 0Z else Plain.no_number l (i + 1Z) stop + (if Plain.number_at l i <= 0Z then 1Z else 0Z))} = Plain.no_number_def l i stop
let (with_record_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.with_record l i stop === (if stop <= i then 0Z else Plain.with_record l (i + 1Z) stop + (if Plain.match_ (Plain.record l i) = 0Z then 1Z else 0Z))} = Plain.with_record_def l i stop
let (last_ones_is @ total) (l : t option list) (i : t) (stop : t) (only_matched : bool) : {r_ : unit | Plain.last_ones l i stop only_matched === (if stop <= i then 0Z
  else Plain.last_ones l (i + 1Z) stop only_matched + (if Plain.number_at l i <= 0Z || Plain.comes_again l (Plain.number_at l i) (i + 1Z) stop || (only_matched && Plain.match_ (Plain.record l i) <> 0Z) then 0Z else 1Z))} = Plain.last_ones_def l i stop only_matched
let (in_no_row_is @ total) (l : t option list) (p : t) (m : t) : {r_ : unit | Plain.in_no_row l p m === (if m <= 0Z then 0Z
  else let next = Plain.behind_line l p (-1Z) in Plain.in_no_row l next (m - 1Z) + (if Plain.last_line l next (-1Z) (m - 1Z) (Plain.number_at l p) < 0Z && not (Plain.comes_again l (Plain.number_at l p) 7Z (7Z + Plain.number_at l 6Z)) then 1Z else 0Z))} = Plain.in_no_row_def l p m
let (fields_say_is @ total) (v : Plain.view) (j : t) (n : t) (a : t list) (o : t) : {r_ : unit | Plain.fields_say v j n a o === (n <= j || (Plain.is_figure a o (Plain.why v j) (Plain.seen v j) && Plain.fields_say v (j + 1Z) n a (o + 2Z)))} = Plain.fields_say_def v j n a o
let (rows_say_is @ total) (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : {r_ : unit | Plain.rows_say l i stop a o === (if stop <= i then Plain.size a = o
  else Plain.out a o = Plain.match_ (Plain.record l i) && Plain.fields_say (Plain.record l i) 0Z (Plain.number_at l 1Z) a (o + 1Z) && Plain.rows_say l (i + 1Z) stop a (o + 1Z + 2Z * Plain.number_at l 1Z))} = Plain.rows_say_def l i stop a o
let (matching_says_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain.matching_says l a === (let n = Plain.number_at l 6Z in let stop = 7Z + n in let e = Plain.second l in let absent = Plain.number_at l e = 0Z in
  let why_not (whole : t) = if absent then 1Z else if whole = 0Z then 5Z else 0Z in
  let found = Plain.with_record l 7Z stop in let all = Plain.last_ones l 7Z stop false in let some = Plain.last_ones l 7Z stop true in
  Plain.out a 1Z = n && Plain.out a 2Z = Plain.no_number l 7Z stop && Plain.out a 3Z = found && Plain.is_quotient a 4Z (why_not n) (1_000_000Z * found) n
  && Plain.out a 6Z = all && Plain.out a 7Z = some && Plain.is_quotient a 8Z (why_not all) (1_000_000Z * some) all && Plain.out a 10Z = Plain.in_no_row l (e + 2Z) (Plain.line_count l e)
  && Plain.rows_say l 7Z stop a 11Z)} = Plain.matching_says_def l a
let (why_heads_is @ total) (v : Plain.view) (quiet : t) (j : t) : {r_ : unit | Plain.why_heads v quiet j === (if quiet = 1Z && Plain.why v j = 4Z then 0Z else Plain.why v j)} = Plain.why_heads_def v quiet j
let (heads_is @ total) (v : Plain.view) (j : t) : {r_ : unit | Plain.heads v j === (if Plain.why v j = 0Z then Plain.seen v j else 0Z)} = Plain.heads_def v j
let (why_herd_is @ total) (v : Plain.view) (quiet : t) (j : t) (stop : t) : {r_ : unit | Plain.why_herd v quiet j stop === (if stop <= j then 0Z else Plain.or_else (Plain.why_heads v quiet j) (Plain.why_herd v quiet (j + 1Z) stop))} = Plain.why_herd_def v quiet j stop
let (all_heads_is @ total) (v : Plain.view) (j : t) (stop : t) : {r_ : unit | Plain.all_heads v j stop === (if stop <= j then 0Z else Plain.all_heads v (j + 1Z) stop + Plain.heads v j)} = Plain.all_heads_def v j stop
let (known_counts_is @ total) (v : Plain.view) (j : t) (stop : t) : {r_ : unit | Plain.known_counts v j stop === (if stop <= j then 0Z else Plain.known_counts v (j + 1Z) stop + (if Plain.why v j = 0Z then 1Z else 0Z))} = Plain.known_counts_def v j stop
let (herd_says_is @ total) (v : Plain.view) (quiet : t) (j : t) (stop : t) (a : t list) (o : t) : {r_ : unit | Plain.herd_says v quiet j stop a o === (Plain.is_figure a o (Plain.why_herd v quiet j stop) (Plain.all_heads v j stop))} = Plain.herd_says_def v quiet j stop a o
let (village_says_is @ total) (v : Plain.view) (quiet : t) (a : t list) (o : t) : {r_ : unit | Plain.village_says v quiet a o === (Plain.herd_says v quiet 0Z 2Z a o && Plain.herd_says v quiet 2Z 4Z a (o + 2Z) && Plain.herd_says v quiet 4Z 6Z a (o + 4Z) && Plain.herd_says v quiet 6Z 8Z a (o + 6Z) && Plain.herd_says v quiet 8Z 10Z a (o + 8Z)
  && Plain.herd_says v quiet 0Z 4Z a (o + 10Z) && Plain.herd_says v quiet 4Z 10Z a (o + 12Z) && Plain.herd_says v quiet 0Z 10Z a (o + 14Z) && Plain.out a (o + 16Z) = Plain.known_counts v 0Z 10Z)} = Plain.village_says_def v quiet a o
let (villages_say_is @ total) (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : {r_ : unit | Plain.villages_say l i stop a o === (if stop <= i then Plain.size a = o else Plain.village_says { Plain.l; p = Plain.second l; f = 10Z; key = Plain.number_at l i } (Plain.number_at l 1Z) a o && Plain.villages_say l (i + 1Z) stop a (o + 17Z))} = Plain.villages_say_def l i stop a o
let (too_low_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain.too_low l i === (Plain.number_at l i = 1Z && Plain.number_at l 1Z = 1Z && Plain.number_at l (i + 1Z) < Plain.number_at l 2Z)} = Plain.too_low_def l i
let (too_high_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain.too_high l i === (Plain.number_at l i = 1Z && Plain.number_at l 3Z = 1Z && Plain.number_at l 4Z < Plain.number_at l (i + 1Z))} = Plain.too_high_def l i
let (is_such_is @ total) (l : t option list) (what : t) (i : t) : {r_ : unit | Plain.is_such l what i === (if what = 3Z then Plain.too_low l i else if what = 4Z then Plain.too_high l i else Plain.number_at l i = what)} = Plain.is_such_def l what i
let (such_is @ total) (l : t option list) (what : t) (i : t) (stop : t) : {r_ : unit | Plain.such l what i stop === (if stop <= i then 0Z else Plain.such l what (i + 2Z) stop + (if Plain.is_such l what i then 1Z else 0Z))} = Plain.such_def l what i stop
let (is_wrong_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain.is_wrong l i === (Plain.number_at l i = 2Z || Plain.too_low l i || Plain.too_high l i)} = Plain.is_wrong_def l i
let (first_wrong_is @ total) (l : t option list) (i : t) (stop : t) (k : t) : {r_ : unit | Plain.first_wrong l i stop k === (if stop <= i then 0Z else if Plain.is_wrong l i then k else Plain.first_wrong l (i + 2Z) stop (k + 1Z))} = Plain.first_wrong_def l i stop k
let (numbers_say_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain.numbers_say l a === (let stop = 7Z + 2Z * Plain.number_at l 6Z in
  if Plain.number_at l 5Z = 0Z then Plain.size a = 3Z && Plain.is_figure a 1Z 1Z 0Z
  else
    Plain.size a = 8Z && Plain.out a 3Z = Plain.such l 0Z 7Z stop && Plain.out a 4Z = Plain.such l 2Z 7Z stop && Plain.out a 5Z = Plain.such l 3Z 7Z stop && Plain.out a 6Z = Plain.such l 4Z 7Z stop && Plain.out a 7Z = Plain.first_wrong l 7Z stop 1Z
    && Plain.is_figure a 1Z 0Z (if Plain.out a 4Z = 0Z && Plain.out a 5Z = 0Z && Plain.out a 6Z = 0Z then 1Z else 0Z))} = Plain.numbers_say_def l a
let (how_nameless_is @ total) (l : t option list) (p : t) (m : t) : {r_ : unit | Plain.how_nameless l p m === (if m <= 0Z then 0Z else Plain.how_nameless l (Plain.behind_line l p (-1Z)) (m - 1Z) + (if Plain.nameless l p then 1Z else 0Z))} = Plain.how_nameless_def l p m
let (how_named_is @ total) (l : t option list) (q : t) (p : t) (m : t) : {r_ : unit | Plain.how_named l q p m === (if m <= 0Z then 0Z else Plain.how_named l q (Plain.behind_line l p (-1Z)) (m - 1Z) + (if not (Plain.nameless l p) && Plain.same_name l p q then 1Z else 0Z))} = Plain.how_named_def l q p m
let (is_stray_is @ total) (l : t option list) (n : t) (p : t) : {r_ : unit | Plain.is_stray l n p === (not (Plain.nameless l p || Plain.name_among l p 7Z n))} = Plain.is_stray_def l n p
let (strays_is @ total) (l : t option list) (n : t) (p : t) (m : t) : {r_ : unit | Plain.strays l n p m === (if m <= 0Z then 0Z else Plain.strays l n (Plain.behind_line l p (-1Z)) (m - 1Z) + (if Plain.is_stray l n p then 1Z else 0Z))} = Plain.strays_def l n p m
let (first_stray_is @ total) (l : t option list) (n : t) (p : t) (m : t) (k : t) : {r_ : unit | Plain.first_stray l n p m k === (if m <= 0Z then 0Z else if Plain.is_stray l n p then k else Plain.first_stray l n (Plain.behind_line l p (-1Z)) (m - 1Z) (k + 1Z))} = Plain.first_stray_def l n p m k
let (each_name_says_is @ total) (l : t option list) (q : t) (n : t) (a : t list) (o : t) : {r_ : unit | Plain.each_name_says l q n a o === (n <= 0Z || (Plain.out a o = Plain.how_named l q (Plain.second l + 2Z) (Plain.line_count l (Plain.second l)) && Plain.each_name_says l (Plain.behind_line l q (-1Z)) (n - 1Z) a (o + 1Z)))} = Plain.each_name_says_def l q n a o
let (names_say_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain.names_say l a === (let e = Plain.second l in let m = Plain.line_count l e in let n = Plain.number_at l 6Z in
  if Plain.number_at l e = 0Z then Plain.size a = 3Z && Plain.is_figure a 1Z 1Z 0Z
  else
    Plain.size a = 6Z + n && Plain.each_name_says l 7Z n a 3Z && Plain.out a (3Z + n) = Plain.how_nameless l (e + 2Z) m && Plain.out a (4Z + n) = Plain.strays l n (e + 2Z) m && Plain.out a (5Z + n) = Plain.first_stray l n (e + 2Z) m 1Z
    && Plain.is_figure a 1Z 0Z (if Plain.out a (4Z + n) = 0Z then 1Z else 0Z))} = Plain.names_say_def l a
let (facts_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain.facts l i === ({ Plain.l; p = Plain.second l; f = 4Z; key = Plain.number_at l i })} = Plain.facts_def l i
let (earlier_is @ total) (l : t option list) (v : t) (g : t) (i : t) : {r_ : unit | Plain.earlier l v g i === (9Z <= i && ((Plain.number_at l (i - 2Z) = v && Plain.number_at l (i - 1Z) = g) || Plain.earlier l v g (i - 2Z)))} = Plain.earlier_def l v g i
let (is_place_is @ total) (l : t option list) (g : t) (i : t) : {r_ : unit | Plain.is_place l g i === (Plain.number_at l (i + 1Z) = g && (Plain.number_at l 1Z = 1Z || Plain.number_at l i <= 0Z || not (Plain.earlier l (Plain.number_at l i) g i)))} = Plain.is_place_def l g i
let (why_place_is @ total) (l : t option list) (what : t) (i : t) : {r_ : unit | Plain.why_place l what i === (let v = Plain.facts l i in if what = 1Z then Plain.why v 0Z else if Plain.number_at l 3Z = 1Z then Plain.or_else (Plain.why v 1Z) (Plain.why v 2Z) else Plain.why v 1Z)} = Plain.why_place_def l what i
let (adds_is @ total) (l : t option list) (what : t) (i : t) : {r_ : unit | Plain.adds l what i === (let v = Plain.facts l i in if what = 1Z then Plain.seen v 0Z else if Plain.number_at l 3Z = 1Z then Plain.seen v 1Z * Plain.seen v 2Z else Plain.seen v 1Z)} = Plain.adds_def l what i
let (share_is @ total) (l : t option list) (g : t) (n : t) (i : t) : {r_ : unit | Plain.share l g n i === (let v = Plain.facts l i in let one (b : bool) = if b then 1Z else 0Z in
  if n = 1Z then one (Plain.number_at l (i + 1Z) = g)
  else if not (Plain.is_place l g i) then 0Z
  else if n = 2Z then 1Z
  else if n = 3Z then one (Plain.match_ v = 0Z)
  else if n = 4Z then one (Plain.why_place l 1Z i = 0Z)
  else if n = 5Z then (if Plain.why_place l 1Z i = 0Z then Plain.adds l 1Z i else 0Z)
  else if n = 6Z then one (Plain.why_place l 2Z i = 0Z)
  else if n = 7Z then (if Plain.why_place l 2Z i = 0Z then Plain.adds l 2Z i else 0Z)
  else if n = 8Z then (if Plain.why_place l 2Z i = 0Z then (if Plain.number_at l 3Z = 1Z then Plain.seen v 2Z else 1Z) else 0Z)
  else if n = 12Z then one (Plain.why v 3Z <> 0Z)
  else one (Plain.why v 3Z = 0Z && Plain.seen v 3Z = n - 8Z))} = Plain.share_def l g n i
let (added_is @ total) (l : t option list) (g : t) (n : t) (i : t) (stop : t) : {r_ : unit | Plain.added l g n i stop === (if stop <= i then 0Z else Plain.added l g n (i + 2Z) stop + Plain.share l g n i)} = Plain.added_def l g n i stop
let (first_gap_is @ total) (l : t option list) (g : t) (what : t) (i : t) (stop : t) : {r_ : unit | Plain.first_gap l g what i stop === (if stop <= i then 0Z else if Plain.is_place l g i && Plain.why_place l what i <> 0Z then Plain.why_place l what i else Plain.first_gap l g what (i + 2Z) stop)} = Plain.first_gap_def l g what i stop
let (group_says_is @ total) (l : t option list) (g : t) (a : t list) (o : t) : {r_ : unit | Plain.group_says l g a o === (let stop = 7Z + 2Z * Plain.number_at l 6Z in let gaps = Plain.number_at l 2Z in let sum (n : t) = Plain.added l g n 7Z stop in
  let why_mean = Plain.why_gaps gaps (sum 2Z) (sum 6Z) (Plain.first_gap l g 2Z 7Z stop) in
  Plain.out a o = g && Plain.out a (o + 1Z) = sum 1Z && Plain.out a (o + 2Z) = sum 2Z && Plain.out a (o + 3Z) = sum 3Z
  && Plain.is_figure a (o + 4Z) (Plain.why_gaps gaps (sum 2Z) (sum 4Z) (Plain.first_gap l g 1Z 7Z stop)) (sum 5Z) && Plain.out a (o + 6Z) = sum 4Z
  && Plain.is_quotient a (o + 7Z) (Plain.or_else why_mean (if sum 8Z = 0Z then 5Z else 0Z)) (sum 7Z) (sum 8Z) && Plain.out a (o + 9Z) = sum 6Z
  && Plain.out a (o + 10Z) = sum 9Z && Plain.out a (o + 11Z) = sum 10Z && Plain.out a (o + 12Z) = sum 11Z && Plain.out a (o + 13Z) = sum 12Z)} = Plain.group_says_def l g a o
let (next_group_is @ total) (l : t option list) (g : t) (i : t) (stop : t) : {r_ : unit | Plain.next_group l g i stop === (if stop <= i || g = Plain.gone () then 0Z
  else
    let h = Plain.number_at l (i + 1Z) in let other = Plain.next_group l g (i + 2Z) stop in
    if h = Plain.gone () then (if other = 0Z then h else other) else if h <= g then other else if other = 0Z || other = Plain.gone () || h < other then h else other)} = Plain.next_group_def l g i stop
let (groups_say_is @ total) (l : t option list) (g : t) (a : t list) (o : t) : {r_ : unit | Plain.groups_say l g a o === (let next = Plain.next_group l g 7Z (7Z + 2Z * Plain.number_at l 6Z) in
  if next = 0Z then Plain.size a = o else o + 14Z <= Plain.size a && Plain.group_says l next a o && Plain.groups_say l next a (o + 14Z))} = Plain.groups_say_def l g a o
let (own_known_is @ total) (l : t option list) (w : t) (last : t) : {r_ : unit | Plain.own_known l w last === (w <= last && (Plain.why { Plain.l; p = 5Z; f = 2Z; key = w } 0Z = 0Z || Plain.own_known l (w + 1Z) last))} = Plain.own_known_def l w last
let (which_area_is @ total) (l : t option list) (w : t) : {r_ : unit | Plain.which_area l w === (let from = Plain.number_at l 2Z in
  if from = 2Z then (if Plain.why { Plain.l; p = 5Z; f = 2Z; key = w } 0Z = 0Z then 0Z else 1Z) else if from = 3Z then (if Plain.own_known l 1Z (Plain.number_at l 1Z) then 0Z else 1Z) else from)} = Plain.which_area_def l w
let (shed_says_is @ total) (l : t option list) (w : t) (a : t list) (o : t) : {r_ : unit | Plain.shed_says l w a o === (let v = { Plain.l; p = 5Z; f = 2Z; key = w } in let u = { Plain.l; p = Plain.second l; f = 1Z; key = w } in let j = Plain.which_area l w in
  let small = Plain.seen v j <= Plain.number_at l 3Z in let reason = if Plain.why v j <> 0Z then Plain.why v j else if small then 0Z else Plain.why u 0Z in let label = Plain.seen u 0Z in
  let other = Plain.outside 0Z label 3Z in
  Plain.is_figure a o (Plain.why v j) (Plain.seen v j) && Plain.is_figure a (o + 2Z) reason (if small || label = 2Z || other then 0Z else 1Z) && Plain.is_figure a (o + 4Z) reason (if small || label = 1Z || label = 2Z || other then 0Z else 1Z))} = Plain.shed_says_def l w a o
let (sheds_say_is @ total) (l : t option list) (w : t) (a : t list) (o : t) : {r_ : unit | Plain.sheds_say l w a o === (if Plain.number_at l 1Z < w then Plain.size a = o else Plain.shed_says l w a o && Plain.sheds_say l (w + 1Z) a (o + 6Z))} = Plain.sheds_say_def l w a o
let (known_heights_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.known_heights l i stop === (if stop <= i then 0Z else Plain.known_heights l (i + 1Z) stop + (if Plain.number_at l i = Plain.gone () then 0Z else 1Z))} = Plain.known_heights_def l i stop
let (sum_of_heights_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.sum_of_heights l i stop === (if stop <= i then 0Z else Plain.sum_of_heights l (i + 1Z) stop + (if Plain.number_at l i = Plain.gone () then 0Z else Plain.number_at l i))} = Plain.sum_of_heights_def l i stop
let (some_height_is @ total) (l : t option list) (i : t) (stop : t) (r : t) : {r_ : unit | Plain.some_height l i stop r === (i < stop && ((Plain.number_at l i <> Plain.gone () && 10Z * Plain.number_at l i = r) || Plain.some_height l (i + 1Z) stop r))} = Plain.some_height_def l i stop r
let (none_lower_is @ total) (l : t option list) (i : t) (stop : t) (r : t) : {r_ : unit | Plain.none_lower l i stop r === (stop <= i || ((Plain.number_at l i = Plain.gone () || r <= 10Z * Plain.number_at l i) && Plain.none_lower l (i + 1Z) stop r))} = Plain.none_lower_def l i stop r
let (none_higher_is @ total) (l : t option list) (i : t) (stop : t) (r : t) : {r_ : unit | Plain.none_higher l i stop r === (stop <= i || ((Plain.number_at l i = Plain.gone () || 10Z * Plain.number_at l i <= r) && Plain.none_higher l (i + 1Z) stop r))} = Plain.none_higher_def l i stop r
let (heights_say_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain.heights_say l a === (let n = Plain.line_count l 5Z in let stop = 7Z + n in let k = Plain.known_heights l 7Z stop in
  let reason = if Plain.number_at l 5Z = 0Z then 1Z else Plain.why_gaps (Plain.number_at l 1Z) n k 4Z in
  Plain.size a = 9Z && Plain.out a 2Z = reason && Plain.out a 4Z = reason
  && (if reason = 0Z then Plain.some_height l 7Z stop (Plain.out a 1Z) && Plain.none_lower l 7Z stop (Plain.out a 1Z) && Plain.some_height l 7Z stop (Plain.out a 3Z) && Plain.none_higher l 7Z stop (Plain.out a 3Z) else Plain.out a 1Z = Plain.gone () && Plain.out a 3Z = Plain.gone ())
  && Plain.is_quotient a 5Z reason (10Z * Plain.sum_of_heights l 7Z stop) k && Plain.out a 7Z = (if Plain.number_at l 5Z = 0Z then 0Z else k) && Plain.out a 8Z = n)} = Plain.heights_say_def l a
let (answer_says_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain.answer_says l a === (let kind = Plain.number_at l 0Z in
  Plain.out a 0Z = 0Z
  && (if kind = 3Z then Plain.matching_says l a else if kind = 4Z then Plain.villages_say l 7Z (7Z + Plain.number_at l 6Z) a 1Z else if kind = 6Z then Plain.groups_say l 0Z a 1Z
      else if kind = 7Z then Plain.sheds_say l 1Z a 1Z else if kind = 8Z then Plain.heights_say l a else if kind = 51Z then Plain.numbers_say l a else Plain.names_say l a))} = Plain.answer_says_def l a
(* Cell_spec: sections 1 and 2. *)
let (c_m_is @ total) (u : unit) : {r_ : unit | Cell_spec.m () === (-1_000_000_000_000Z)} = ()
let (c_nearest_is @ total) (a : t) (b : t) : {r_ : unit | Cell_spec.nearest a b === ((2Z * a + b) / (2Z * b))} = Cell_spec.nearest_def a b
let (c_one_if_is @ total) (b : bool) : {r_ : unit | Cell_spec.one_if b === (if b then 1Z else 0Z)} = Cell_spec.one_if_def b
let (c_length_is @ total) (l : t list) : {r_ : unit | Cell_spec.length l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.length rest)} = Cell_spec.length_def l
let (c_is_in_is @ total) (v : t) (l : t list) : {r_ : unit | Cell_spec.is_in v l === (match l with [] -> false | w :: rest -> v = w || Cell_spec.is_in v rest)} = Cell_spec.is_in_def v l
let (c_known_is @ total) (v : t) : {r_ : unit | Cell_spec.known v === ({ Cell_spec.v; why = 0Z })} = Cell_spec.known_def v
let (c_missing_is @ total) (why : t) : {r_ : unit | Cell_spec.missing why === ({ Cell_spec.v = Cell_spec.m (); why })} = Cell_spec.missing_def why
let (c_field_is @ total) (l : t list) (j : t) : {r_ : unit | Cell_spec.field l j === (match l with [] -> Cell_spec.m () | v :: rest -> if j <= 0Z then v else Cell_spec.field rest (j - 1Z))} = Cell_spec.field_def l j
let (c_found_is @ total) (key : t) (j : t) (l : Cell_spec.line list) : {r_ : unit | Cell_spec.found key j l === (match l with [] -> [] | x :: rest -> if x.key = key then Cell_spec.field x.fields j :: Cell_spec.found key j rest else Cell_spec.found key j rest)} = Cell_spec.found_def key j l
let (c_all_same_is @ total) (v : t) (l : t list) : {r_ : unit | Cell_spec.all_same v l === (match l with [] -> true | w :: rest -> v = w && Cell_spec.all_same v rest)} = Cell_spec.all_same_def v l
let (c_cell_is @ total) (layer : Cell_spec.layer) (key : t) (j : t) : {r_ : unit | Cell_spec.cell layer key j === (match layer with
  | Cell_spec.Absent -> Cell_spec.missing 1Z
  | Cell_spec.Lines l ->
    if key < 1Z then Cell_spec.missing 7Z
    else (match Cell_spec.found key j l with [] -> Cell_spec.missing 2Z | v :: rest -> if not (Cell_spec.all_same v rest) then Cell_spec.missing 3Z else if v = Cell_spec.m () then Cell_spec.missing 4Z else Cell_spec.known v))} = Cell_spec.cell_def layer key j
let (c_has_line_is @ total) (key : t) (l : Cell_spec.line list) : {r_ : unit | Cell_spec.has_line key l === (match l with [] -> false | x :: rest -> x.key = key || Cell_spec.has_line key rest)} = Cell_spec.has_line_def key l
let (c_state_is @ total) (layer : Cell_spec.layer) (key : t) : {r_ : unit | Cell_spec.state layer key === (match layer with Cell_spec.Absent -> 1Z | Cell_spec.Lines l -> if key < 1Z then 7Z else if Cell_spec.has_line key l then 0Z else 2Z)} = Cell_spec.state_def layer key
let (c_row_is @ total) (layer : Cell_spec.layer) (key : t) (j : t) (n : t) : {r_ : unit | Cell_spec.row layer key j n === (if j < n then Cell_spec.cell layer key j :: Cell_spec.row layer key (j + 1Z) n else [])} = Cell_spec.row_def layer key j n
let (c_look_is @ total) (layer : Cell_spec.layer) (n : t) (key : t) : {r_ : unit | Cell_spec.look layer n key === ({ Cell_spec.key_ = key; state_ = Cell_spec.state layer key; cells = Cell_spec.row layer key 0Z n })} = Cell_spec.look_def layer n key
let (c_looks_is @ total) (layer : Cell_spec.layer) (n : t) (keys : t list) : {r_ : unit | Cell_spec.looks layer n keys === (match keys with [] -> [] | key :: rest -> Cell_spec.look layer n key :: Cell_spec.looks layer n rest)} = Cell_spec.looks_def layer n keys
let (c_at_is @ total) (l : Cell_spec.figure list) (j : t) : {r_ : unit | Cell_spec.at l j === (match l with [] -> Cell_spec.missing 4Z | c :: rest -> if j <= 0Z then c else Cell_spec.at rest (j - 1Z))} = Cell_spec.at_def l j
let (c_count_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.count l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.count rest)} = Cell_spec.count_def l
let (c_knowns_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.knowns l === (match l with [] -> 0Z | c :: rest -> Cell_spec.one_if (c.why = 0Z) + Cell_spec.knowns rest)} = Cell_spec.knowns_def l
let (c_known_sum_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.known_sum l === (match l with [] -> 0Z | c :: rest -> (if c.why = 0Z then c.v else 0Z) + Cell_spec.known_sum rest)} = Cell_spec.known_sum_def l
let (c_first_missing_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.first_missing l === (match l with [] -> 0Z | c :: rest -> if c.why <> 0Z then c.why else Cell_spec.first_missing rest)} = Cell_spec.first_missing_def l
let (c_total_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.total l === (let why = Cell_spec.first_missing l in if why <> 0Z then Cell_spec.missing why else Cell_spec.known (Cell_spec.known_sum l))} = Cell_spec.total_def l
let (c_gap_reason_is @ total) (gaps : t) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.gap_reason gaps l === (if Cell_spec.count l = 0Z then 5Z else if gaps = 1Z && Cell_spec.knowns l <> 0Z then 0Z else Cell_spec.first_missing l)} = Cell_spec.gap_reason_def gaps l
let (c_over_is @ total) (why : t) (v : t) : {r_ : unit | Cell_spec.over why v === (if why <> 0Z then Cell_spec.missing why else Cell_spec.known v)} = Cell_spec.over_def why v
let (c_put_is @ total) (f : Cell_spec.figure) (rest : t list) : {r_ : unit | Cell_spec.put f rest === (f.v :: f.why :: rest)} = Cell_spec.put_def f rest
(* Rule_spec: sections 3, 4, 6, 7 and 8. *)
let (r_coverage_is @ total) (there : bool) (part : t) (whole : t) : {r_ : unit | Rule_spec.coverage there part whole === (if not there then Cell_spec.missing 1Z else if whole = 0Z then Cell_spec.missing 5Z else Cell_spec.known (Cell_spec.nearest (1_000_000Z * part) whole))} = Rule_spec.coverage_def there part whole
let (r_rows_is @ total) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.rows l === (match l with [] -> 0Z | _ :: rest -> 1Z + Rule_spec.rows rest)} = Rule_spec.rows_def l
let (r_unnumbered_is @ total) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.unnumbered l === (match l with [] -> 0Z | x :: rest -> Cell_spec.one_if (x.key_ < 1Z) + Rule_spec.unnumbered rest)} = Rule_spec.unnumbered_def l
let (r_matched_is @ total) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.matched l === (match l with [] -> 0Z | x :: rest -> Cell_spec.one_if (x.state_ = 0Z) + Rule_spec.matched rest)} = Rule_spec.matched_def l
let (r_comes_is @ total) (v : t) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.comes v l === (match l with [] -> false | x :: rest -> v = x.key_ || Rule_spec.comes v rest)} = Rule_spec.comes_def v l
let (r_villages_is @ total) (only : bool) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.villages only l === (match l with [] -> 0Z | x :: rest -> Cell_spec.one_if (1Z <= x.key_ && (not only || x.state_ = 0Z) && not (Rule_spec.comes x.key_ rest)) + Rule_spec.villages only rest)} = Rule_spec.villages_def only l
let (r_unused_is @ total) (rows : Cell_spec.look list) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.unused rows l === (match l with [] -> 0Z | x :: rest -> Cell_spec.one_if (not (Cell_spec.has_line x.key rest) && not (Rule_spec.comes x.key rows)) + Rule_spec.unused rows rest)} = Rule_spec.unused_def rows l
let (r_values_is @ total) (l : Cell_spec.figure list) (rest : t list) : {r_ : unit | Rule_spec.values l rest === (match l with [] -> rest | c :: l -> Cell_spec.put c (Rule_spec.values l rest))} = Rule_spec.values_def l rest
let (r_row_values_is @ total) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.row_values l === (match l with [] -> [] | x :: rest -> x.state_ :: Rule_spec.values x.cells (Rule_spec.row_values rest))} = Rule_spec.row_values_def l
let (r_matching_is @ total) (records : Cell_spec.layer) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.matching records l === (let there = (match records with Cell_spec.Absent -> false | Cell_spec.Lines _ -> true) in
  Rule_spec.rows l :: Rule_spec.unnumbered l :: Rule_spec.matched l :: Cell_spec.put (Rule_spec.coverage there (Rule_spec.matched l) (Rule_spec.rows l))
    (Rule_spec.villages false l :: Rule_spec.villages true l :: Cell_spec.put (Rule_spec.coverage there (Rule_spec.villages true l) (Rule_spec.villages false l)) ((match records with Cell_spec.Absent -> 0Z | Cell_spec.Lines r -> Rule_spec.unused l r) :: Rule_spec.row_values l)))} = Rule_spec.matching_def records l
let (r_hush_is @ total) (quiet : t) (c : Cell_spec.figure) : {r_ : unit | Rule_spec.hush quiet c === (if quiet = 1Z && c.why = 4Z then Cell_spec.known 0Z else c)} = Rule_spec.hush_def quiet c
let (r_hushed_is @ total) (quiet : t) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.hushed quiet l === (match l with [] -> [] | c :: rest -> Rule_spec.hush quiet c :: Rule_spec.hushed quiet rest)} = Rule_spec.hushed_def quiet l
let (r_part_is @ total) (l : Cell_spec.figure list) (j : t) (n : t) : {r_ : unit | Rule_spec.part l j n === (if j < n then Cell_spec.at l j :: Rule_spec.part l (j + 1Z) n else [])} = Rule_spec.part_def l j n
let (r_herd_is @ total) (quiet : t) (x : Cell_spec.look) (rest : t list) : {r_ : unit | Rule_spec.herd quiet x rest === (let l = Rule_spec.hushed quiet x.cells in let sum (j : t) (n : t) = Cell_spec.total (Rule_spec.part l j n) in
  Cell_spec.put (sum 0Z 2Z) (Cell_spec.put (sum 2Z 4Z) (Cell_spec.put (sum 4Z 6Z) (Cell_spec.put (sum 6Z 8Z) (Cell_spec.put (sum 8Z 10Z)       
    (Cell_spec.put (sum 0Z 4Z) (Cell_spec.put (sum 4Z 10Z) (Cell_spec.put (sum 0Z 10Z) (Cell_spec.knowns x.cells :: rest)))))))))} = Rule_spec.herd_def quiet x rest
let (r_herds_is @ total) (quiet : t) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.herds quiet l === (match l with [] -> [] | x :: rest -> Rule_spec.herd quiet x (Rule_spec.herds quiet rest))} = Rule_spec.herds_def quiet l
let (r_group_of_is @ total) (x : Cell_spec.line) : {r_ : unit | Rule_spec.group_of x === (Cell_spec.field x.fields 0Z)} = Rule_spec.group_of_def x
let (r_before_is @ total) (g : t) (h : t) : {r_ : unit | Rule_spec.before g h === (if g = Cell_spec.m () then false else h = Cell_spec.m () || g < h)} = Rule_spec.before_def g h
let (r_insert_is @ total) (g : t) (l : t list) : {r_ : unit | Rule_spec.insert g l === (match l with [] -> [ g ] | h :: rest -> if g = h then l else if Rule_spec.before g h then g :: l else h :: Rule_spec.insert g rest)} = Rule_spec.insert_def g l
let (r_sorted_is @ total) (l : t list) : {r_ : unit | Rule_spec.sorted l === (match l with [] -> [] | g :: rest -> Rule_spec.insert g (Rule_spec.sorted rest))} = Rule_spec.sorted_def l
let (r_groups_in_is @ total) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.groups_in l === (match l with [] -> [] | x :: rest -> Rule_spec.group_of x :: Rule_spec.groups_in rest)} = Rule_spec.groups_in_def l
let (r_villages_of_is @ total) (g : t) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.villages_of g l === (match l with [] -> [] | x :: rest -> if Rule_spec.group_of x = g then x.key :: Rule_spec.villages_of g rest else Rule_spec.villages_of g rest)} = Rule_spec.villages_of_def g l
let (r_places_of_is @ total) (each : t) (seen : t list) (l : t list) : {r_ : unit | Rule_spec.places_of each seen l === (match l with [] -> [] | v :: rest -> if each <> 1Z && 1Z <= v && Cell_spec.is_in v seen then Rule_spec.places_of each seen rest else v :: Rule_spec.places_of each (v :: seen) rest)} = Rule_spec.places_of_def each seen l
let (r_column_is @ total) (j : t) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.column j l === (match l with [] -> [] | x :: rest -> Cell_spec.at x.cells j :: Rule_spec.column j rest)} = Rule_spec.column_def j l
let (r_product_is @ total) (x : Cell_spec.figure) (p : Cell_spec.figure) : {r_ : unit | Rule_spec.product x p === (if x.why <> 0Z then Cell_spec.missing x.why else if p.why <> 0Z then Cell_spec.missing p.why else Cell_spec.known (x.v * p.v))} = Rule_spec.product_def x p
let (r_products_is @ total) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.products l === (match l with [] -> [] | x :: rest -> Rule_spec.product (Cell_spec.at x.cells 1Z) (Cell_spec.at x.cells 2Z) :: Rule_spec.products rest)} = Rule_spec.products_def l
let (r_weights_is @ total) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.weights l === (match l with [] -> 0Z | x :: rest -> (if (Cell_spec.at x.cells 1Z).why = 0Z && (Cell_spec.at x.cells 2Z).why = 0Z then (Cell_spec.at x.cells 2Z).v else 0Z) + Rule_spec.weights rest)} = Rule_spec.weights_def l
let (r_mean_is @ total) (gaps : t) (weigh : t) (l : Cell_spec.look list) : {r_ : unit | Rule_spec.mean gaps weigh l === (if weigh = 1Z then
    (let c = Rule_spec.products l in let why = Cell_spec.gap_reason gaps c in let p = Rule_spec.weights l in
      if why <> 0Z then Cell_spec.missing why else if p = 0Z then Cell_spec.missing 5Z else Cell_spec.known (Cell_spec.nearest (Cell_spec.known_sum c) p))
  else (let c = Rule_spec.column 1Z l in let why = Cell_spec.gap_reason gaps c in if why <> 0Z then Cell_spec.missing why else Cell_spec.known (Cell_spec.nearest (Cell_spec.known_sum c) (Cell_spec.knowns c))))} = Rule_spec.mean_def gaps weigh l
let (r_in_class_is @ total) (k : t) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.in_class k l === (match l with [] -> 0Z | c :: rest -> Cell_spec.one_if (c.why = 0Z && c.v = k) + Rule_spec.in_class k rest)} = Rule_spec.in_class_def k l
let (r_group_numbers_is @ total) (gaps : t) (weigh : t) (g : t) (n : t) (l : Cell_spec.look list) (rest : t list) : {r_ : unit | Rule_spec.group_numbers gaps weigh g n l rest === (let a = Rule_spec.column 0Z l in let x = if weigh = 1Z then Rule_spec.products l else Rule_spec.column 1Z l in let c = Rule_spec.column 3Z l in
  g :: n :: Rule_spec.rows l :: Rule_spec.matched l :: Cell_spec.put (Cell_spec.over (Cell_spec.gap_reason gaps a) (Cell_spec.known_sum a)) (Cell_spec.knowns a :: Cell_spec.put (Rule_spec.mean gaps weigh l)
    (Cell_spec.knowns x :: Rule_spec.in_class 1Z c :: Rule_spec.in_class 2Z c :: Rule_spec.in_class 3Z c :: Cell_spec.count c - Cell_spec.knowns c :: rest)))} = Rule_spec.group_numbers_def gaps weigh g n l rest
let (r_group_is @ total) (each : t) (gaps : t) (weigh : t) (lines : Cell_spec.line list) (records : Cell_spec.layer) (g : t) (rest : t list) : {r_ : unit | Rule_spec.group each gaps weigh lines records g rest === (let v = Rule_spec.villages_of g lines in Rule_spec.group_numbers gaps weigh g (Cell_spec.length v) (Cell_spec.looks records 4Z (Rule_spec.places_of each [] v)) rest)} = Rule_spec.group_def each gaps weigh lines records g rest
let (r_groups_is @ total) (each : t) (gaps : t) (weigh : t) (lines : Cell_spec.line list) (records : Cell_spec.layer) (l : t list) : {r_ : unit | Rule_spec.groups each gaps weigh lines records l === (match l with [] -> [] | g :: rest -> Rule_spec.group each gaps weigh lines records g (Rule_spec.groups each gaps weigh lines records rest))} = Rule_spec.groups_def each gaps weigh lines records l
let (r_sheds_is @ total) (areas : Cell_spec.layer) (terrain : Cell_spec.layer) (w : t) (last : t) : {r_ : unit | Rule_spec.sheds areas terrain w last === (if w <= last then { Rule_spec.own = Cell_spec.cell areas w 0Z; shape = Cell_spec.cell areas w 1Z; label = Cell_spec.cell terrain w 0Z } :: Rule_spec.sheds areas terrain (w + 1Z) last else [])} = Rule_spec.sheds_def areas terrain w last
let (r_some_own_is @ total) (l : Rule_spec.shed list) : {r_ : unit | Rule_spec.some_own l === (match l with [] -> false | s :: rest -> s.own.why = 0Z || Rule_spec.some_own rest)} = Rule_spec.some_own_def l
let (r_area_is @ total) (from : t) (column : bool) (s : Rule_spec.shed) : {r_ : unit | Rule_spec.area from column s === (if from = 0Z then s.own else if from = 1Z then s.shape else if from = 2Z then (if s.own.why = 0Z then s.own else s.shape) else if column then s.own else s.shape)} = Rule_spec.area_def from column s
let (r_flag_is @ total) (least : t) (area : Cell_spec.figure) (label : Cell_spec.figure) (yes : bool) : {r_ : unit | Rule_spec.flag least area label yes === (if area.why <> 0Z then Cell_spec.missing area.why else if area.v <= least then Cell_spec.known 0Z else if label.why <> 0Z then Cell_spec.missing label.why else Cell_spec.known (Cell_spec.one_if yes))} = Rule_spec.flag_def least area label yes
let (r_labelled_is @ total) (from : t) (least : t) (column : bool) (l : Rule_spec.shed list) : {r_ : unit | Rule_spec.labelled from least column l === (match l with
  | [] -> []
  | s :: rest ->
    let a = Rule_spec.area from column s in let k = s.label.v in
    Cell_spec.put a (Cell_spec.put (Rule_spec.flag least a s.label (k = 0Z || k = 1Z || k = 3Z)) (Cell_spec.put (Rule_spec.flag least a s.label (k = 0Z || k = 3Z)) (Rule_spec.labelled from least column rest))))} = Rule_spec.labelled_def from least column l
let (r_pixel_is @ total) (h : t) : {r_ : unit | Rule_spec.pixel h === (if h = Cell_spec.m () then Cell_spec.missing 4Z else Cell_spec.known h)} = Rule_spec.pixel_def h
let (r_pixels_is @ total) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.pixels l === (match l with [] -> [] | x :: rest -> Rule_spec.pixel x.key :: Rule_spec.pixels rest)} = Rule_spec.pixels_def l
let (r_lowest_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.lowest l === (match l with [] -> Cell_spec.m () | c :: rest -> let other = Rule_spec.lowest rest in if c.why <> 0Z then other else if other = Cell_spec.m () || c.v < other then c.v else other)} = Rule_spec.lowest_def l
let (r_highest_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.highest l === (match l with [] -> Cell_spec.m () | c :: rest -> let other = Rule_spec.highest rest in if c.why <> 0Z then other else if other = Cell_spec.m () || other < c.v then c.v else other)} = Rule_spec.highest_def l
let (r_relief_is @ total) (gaps : t) (map : Cell_spec.layer) : {r_ : unit | Rule_spec.relief gaps map === (match map with
  | Cell_spec.Absent -> Cell_spec.put (Cell_spec.missing 1Z) (Cell_spec.put (Cell_spec.missing 1Z) (Cell_spec.put (Cell_spec.missing 1Z) [ 0Z; 0Z ]))
  | Cell_spec.Lines l ->
    let l = Rule_spec.pixels l in let why = Cell_spec.gap_reason gaps l in
    Cell_spec.put (Cell_spec.over why (10Z * Rule_spec.lowest l)) (Cell_spec.put (Cell_spec.over why (10Z * Rule_spec.highest l)) (Cell_spec.put (if why <> 0Z then Cell_spec.missing why else Cell_spec.known (Cell_spec.nearest (10Z * Cell_spec.known_sum l) (Cell_spec.knowns l))) [ Cell_spec.knowns l; Cell_spec.count l ])))} = Rule_spec.relief_def gaps map
(* Column_spec: section 5. *)
let (c_fault_is @ total) (has_low : t) (low : t) (has_high : t) (high : t) (x : Cell_spec.line) : {r_ : unit | Column_spec.fault has_low low has_high high x === (let v = Cell_spec.field x.fields 0Z in
  if x.key = 0Z then 1Z else if x.key = 2Z then 2Z else if has_low = 1Z && v < low then 3Z else if has_high = 1Z && v > high then 4Z else 0Z)} = Column_spec.fault_def has_low low has_high high x
let (c_faults_is @ total) (has_low : t) (low : t) (has_high : t) (high : t) (l : Cell_spec.line list) : {r_ : unit | Column_spec.faults has_low low has_high high l === (match l with [] -> [] | x :: rest -> Column_spec.fault has_low low has_high high x :: Column_spec.faults has_low low has_high high rest)} = Column_spec.faults_def has_low low has_high high l
let (c_how_often_is @ total) (k : t) (l : t list) : {r_ : unit | Column_spec.how_often k l === (match l with [] -> 0Z | v :: rest -> Cell_spec.one_if (v = k) + Column_spec.how_often k rest)} = Column_spec.how_often_def k l
let (c_first_from_is @ total) (k : t) (i : t) (l : t list) : {r_ : unit | Column_spec.first_from k i l === (match l with [] -> 0Z | v :: rest -> if k <= v then i else Column_spec.first_from k (i + 1Z) rest)} = Column_spec.first_from_def k i l
let (c_checked_numbers_is @ total) (has_low : t) (low : t) (has_high : t) (high : t) (column : Cell_spec.layer) : {r_ : unit | Column_spec.checked_numbers has_low low has_high high column === (match column with
  | Cell_spec.Absent -> Cell_spec.put (Cell_spec.missing 1Z) []
  | Cell_spec.Lines l ->
    let f = Column_spec.faults has_low low has_high high l in let first = Column_spec.first_from 2Z 1Z f in
    Cell_spec.put (Cell_spec.known (Cell_spec.one_if (first = 0Z))) [ Column_spec.how_often 1Z f; Column_spec.how_often 2Z f; Column_spec.how_often 3Z f; Column_spec.how_often 4Z f; first ])} = Column_spec.checked_numbers_def has_low low has_high high column
let (c_plain_sign_is @ total) (c : t) : {r_ : unit | Column_spec.plain_sign c === (if 65Z <= c && c <= 90Z then c + 32Z else if c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z then 32Z else c)} = Column_spec.plain_sign_def c
let (c_plain_signs_is @ total) (l : t list) : {r_ : unit | Column_spec.plain_signs l === (match l with [] -> [] | c :: rest -> Column_spec.plain_sign c :: Column_spec.plain_signs rest)} = Column_spec.plain_signs_def l
let (c_one_space_is @ total) (l : t list) : {r_ : unit | Column_spec.one_space l === (match l with [] -> [] | c :: rest -> (match Column_spec.one_space rest with d :: more -> if c = 32Z && d = 32Z then d :: more else c :: d :: more | [] -> [ c ]))} = Column_spec.one_space_def l
let (c_front_off_is @ total) (l : t list) : {r_ : unit | Column_spec.front_off l === (match l with [] -> [] | c :: rest -> if c = 32Z then rest else l)} = Column_spec.front_off_def l
let (c_end_off_is @ total) (l : t list) : {r_ : unit | Column_spec.end_off l === (match l with [] -> [] | c :: rest -> (match rest with [] -> if c = 32Z then [] else l | _ -> c :: Column_spec.end_off rest))} = Column_spec.end_off_def l
let (c_tidy_is @ total) (l : t list) : {r_ : unit | Column_spec.tidy l === (Column_spec.end_off (Column_spec.front_off (Column_spec.one_space (Column_spec.plain_signs l))))} = Column_spec.tidy_def l
let (c_same_text_is @ total) (a : t list) (b : t list) : {r_ : unit | Column_spec.same_text a b === (match a, b with [], [] -> true | v :: a, w :: b -> v = w && Column_spec.same_text a b | _ -> false)} = Column_spec.same_text_def a b
let (c_no_data_is @ total) (u : unit) : {r_ : unit | Column_spec.no_data () === ([ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ])} = Column_spec.no_data_def ()
let (c_called_is @ total) (x : Cell_spec.line) : {r_ : unit | Column_spec.called x === (if x.key = 0Z then [] else let t = Column_spec.tidy x.fields in if Column_spec.same_text t (Column_spec.no_data ()) then [] else t)} = Column_spec.called_def x
let (c_all_called_is @ total) (l : Cell_spec.line list) : {r_ : unit | Column_spec.all_called l === (match l with [] -> [] | x :: rest -> Column_spec.called x :: Column_spec.all_called rest)} = Column_spec.all_called_def l
let (c_is_among_is @ total) (t : t list) (names : t list list) : {r_ : unit | Column_spec.is_among t names === (match names with [] -> false | n :: rest -> Column_spec.same_text n t || Column_spec.is_among t rest)} = Column_spec.is_among_def t names
let (c_named_is @ total) (t : t list) (l : t list list) : {r_ : unit | Column_spec.named t l === (match l with [] -> 0Z | u :: rest -> Cell_spec.one_if (Column_spec.same_text u t) + Column_spec.named t rest)} = Column_spec.named_def t l
let (c_each_named_is @ total) (names : t list list) (l : t list list) (rest : t list) : {r_ : unit | Column_spec.each_named names l rest === (match names with [] -> rest | n :: names -> Column_spec.named n l :: Column_spec.each_named names l rest)} = Column_spec.each_named_def names l rest
let (c_is_other_is @ total) (names : t list list) (t : t list) : {r_ : unit | Column_spec.is_other names t === ((match t with [] -> false | _ -> true) && not (Column_spec.is_among t names))} = Column_spec.is_other_def names t
let (c_others_is @ total) (names : t list list) (l : t list list) : {r_ : unit | Column_spec.others names l === (match l with [] -> 0Z | t :: rest -> Cell_spec.one_if (Column_spec.is_other names t) + Column_spec.others names rest)} = Column_spec.others_def names l
let (c_first_other_is @ total) (names : t list list) (i : t) (l : t list list) : {r_ : unit | Column_spec.first_other names i l === (match l with [] -> 0Z | t :: rest -> if Column_spec.is_other names t then i else Column_spec.first_other names (i + 1Z) rest)} = Column_spec.first_other_def names i l
let (c_checked_names_is @ total) (names : Cell_spec.line list) (column : Cell_spec.layer) : {r_ : unit | Column_spec.checked_names names column === (match column with
  | Cell_spec.Absent -> Cell_spec.put (Cell_spec.missing 1Z) []
  | Cell_spec.Lines l ->
    let names = Column_spec.all_called names in let l = Column_spec.all_called l in let first = Column_spec.first_other names 1Z l in
    Cell_spec.put (Cell_spec.known (Cell_spec.one_if (first = 0Z))) (Column_spec.each_named names l [ Column_spec.named [] l; Column_spec.others names l; first ]))} = Column_spec.checked_names_def names column
let (c_names_right_is @ total) (l : t list list) : {r_ : unit | Column_spec.names_right l === (match l with [] -> true | t :: rest -> (match t with [] -> false | _ -> true) && not (Column_spec.is_among t rest) && Column_spec.names_right rest)} = Column_spec.names_right_def l
(* Question_spec: the lines, the refusals and the answer. *)
let (q_number_is @ total) (w : Question_spec.word) : {r_ : unit | Question_spec.number w === (match w with Some v -> v | None -> Cell_spec.m ())} = Question_spec.number_def w
let (q_is_odd_is @ total) (w : Question_spec.word) : {r_ : unit | Question_spec.is_odd w === (match w with Some _ -> false | None -> true)} = Question_spec.is_odd_def w
let (q_numbers_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.numbers l === (match l with [] -> [] | w :: rest -> Question_spec.number w :: Question_spec.numbers rest)} = Question_spec.numbers_def l
let (q_some_odd_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.some_odd l === (match l with [] -> false | w :: rest -> Question_spec.is_odd w || Question_spec.some_odd rest)} = Question_spec.some_odd_def l
let (q_is_kind_is @ total) (kind : t) : {r_ : unit | Question_spec.is_kind kind === (kind = 3Z || kind = 4Z || kind = 51Z || kind = 52Z || kind = 6Z || kind = 7Z || kind = 8Z)} = Question_spec.is_kind_def kind
let (q_arguments_is @ total) (kind : t) : {r_ : unit | Question_spec.arguments kind === (if kind = 51Z then 4Z else if kind = 6Z || kind = 7Z then 3Z else if kind = 52Z then 0Z else 1Z)} = Question_spec.arguments_def kind
let (q_fields_of_first_is @ total) (kind : t) : {r_ : unit | Question_spec.fields_of_first kind === (if kind = 52Z then -1Z else if kind = 7Z then 2Z else if kind = 51Z || kind = 6Z then 1Z else 0Z)} = Question_spec.fields_of_first_def kind
let (q_fields_of_second_is @ total) (kind : t) : {r_ : unit | Question_spec.fields_of_second kind === (if kind = 3Z || kind = 52Z then -1Z else if kind = 4Z then 10Z else if kind = 6Z then 4Z else if kind = 7Z then 1Z else 0Z)} = Question_spec.fields_of_second_def kind
let (q_split_is @ total) (n : t) (l : Question_spec.word list) : {r_ : unit | Question_spec.split n l === (if n <= 0Z then Question_spec.Split ([], l) else match l with [] -> Question_spec.Short | w :: rest -> (match Question_spec.split (n - 1Z) rest with Question_spec.Split (a, b) -> Question_spec.Split (w :: a, b) | Question_spec.Short -> Question_spec.Short))} = Question_spec.split_def n l
let (q_line_with_is @ total) (key : Question_spec.word) (n : t) (l : Question_spec.word list) : {r_ : unit | Question_spec.line_with key n l === (match Question_spec.split n l with Question_spec.Split (a, b) -> Question_spec.Line ({ Cell_spec.key = Question_spec.number key; fields = Question_spec.numbers a; odd = Question_spec.is_odd key || Question_spec.some_odd a }, b) | Question_spec.Short -> Question_spec.No_line)} = Question_spec.line_with_def key n l
let (q_line_of_is @ total) (f : t) (l : Question_spec.word list) : {r_ : unit | Question_spec.line_of f l === (match l with
  | [] -> Question_spec.No_line
  | key :: l -> if 0Z <= f then Question_spec.line_with key f l else (match l with Some n :: l -> if n < 0Z then Question_spec.No_line else Question_spec.line_with key n l | _ -> Question_spec.No_line))} = Question_spec.line_of_def f l
let (q_lines_of_is @ total) (f : t) (n : t) (l : Question_spec.word list) : {r_ : unit | Question_spec.lines_of f n l === (if n <= 0Z then Question_spec.Lines_of ([], l)
  else match Question_spec.line_of f l with Question_spec.No_line -> Question_spec.No_lines | Question_spec.Line (x, l) -> (match Question_spec.lines_of f (n - 1Z) l with Question_spec.Lines_of (xs, l) -> Question_spec.Lines_of (x :: xs, l) | Question_spec.No_lines -> Question_spec.No_lines))} = Question_spec.lines_of_def f n l
let (q_layer_of_is @ total) (f : t) (l : Question_spec.word list) : {r_ : unit | Question_spec.layer_of f l === (match l with
  | Some there :: l ->
    if there = 0Z then Question_spec.Layer (Cell_spec.Absent, l)
    else if there = 1Z then
      (match l with Some n :: l -> if n < 0Z then Question_spec.No_layer else (match Question_spec.lines_of f n l with Question_spec.Lines_of (xs, l) -> Question_spec.Layer (Cell_spec.Lines xs, l) | Question_spec.No_lines -> Question_spec.No_layer) | _ -> Question_spec.No_layer)
    else Question_spec.No_layer
  | _ -> Question_spec.No_layer)} = Question_spec.layer_of_def f l
let (q_all_zero_is @ total) (l : t list) : {r_ : unit | Question_spec.all_zero l === (match l with [] -> true | v :: rest -> v = 0Z && Question_spec.all_zero rest)} = Question_spec.all_zero_def l
let (q_is_entry_is @ total) (kind : t) (x : Cell_spec.line) : {r_ : unit | Question_spec.is_entry kind x === (x.key = 1Z || (kind = 52Z && x.key = 0Z && Cell_spec.length x.fields = 0Z) || (kind = 51Z && (x.key = 0Z || x.key = 2Z) && Question_spec.all_zero x.fields))} = Question_spec.is_entry_def kind x
let (q_all_entries_is @ total) (kind : t) (l : Cell_spec.line list) : {r_ : unit | Question_spec.all_entries kind l === (match l with [] -> true | x :: rest -> Question_spec.is_entry kind x && Question_spec.all_entries kind rest)} = Question_spec.all_entries_def kind l
let (q_is_column_is @ total) (kind : t) (l : Cell_spec.layer) : {r_ : unit | Question_spec.is_column kind l === (match l with Cell_spec.Absent -> true | Cell_spec.Lines l -> Question_spec.all_entries kind l)} = Question_spec.is_column_def kind l
let (q_is_there_is @ total) (l : Cell_spec.layer) : {r_ : unit | Question_spec.is_there l === (match l with Cell_spec.Absent -> false | Cell_spec.Lines _ -> true)} = Question_spec.is_there_def l
let (q_is_formed_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.is_formed q === (let k = q.kind in
  let n = Question_spec.arguments k in
  (1Z <= n || q.a = 0Z) && (2Z <= n || q.b = 0Z) && (3Z <= n || q.c = 0Z) && (4Z <= n || q.d = 0Z)
  && (Question_spec.is_there q.one || k = 51Z || k = 7Z || k = 8Z) && (not (Question_spec.is_there q.two) || not (k = 51Z || k = 8Z))
  && ((k <> 51Z && k <> 52Z) || (Question_spec.is_column k q.one && Question_spec.is_column k q.two)))} = Question_spec.is_formed_def q
let (q_is_empty_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.is_empty l === (match l with [] -> true | _ -> false)} = Question_spec.is_empty_def l
let (q_read_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.read l === (match l with
  | Some kind :: a :: b :: c :: d :: l ->
    if not (Question_spec.is_kind kind) then None
    else
      (match Question_spec.layer_of (Question_spec.fields_of_first kind) l with
       | Question_spec.No_layer -> None
       | Question_spec.Layer (one, l) ->
         (match Question_spec.layer_of (Question_spec.fields_of_second kind) l with
          | Question_spec.No_layer -> None
          | Question_spec.Layer (two, l) ->
            let q = { Question_spec.kind; a = Question_spec.number a; b = Question_spec.number b; c = Question_spec.number c; d = Question_spec.number d; odd_ = Question_spec.is_odd a || Question_spec.is_odd b || Question_spec.is_odd c || Question_spec.is_odd d; one; two } in
            if Question_spec.is_empty l && Question_spec.is_formed q then Some q else None))
  | _ -> None)} = Question_spec.read_def l
let (q_from_to_is @ total) (low : t) (v : t) (high : t) : {r_ : unit | Question_spec.from_to low v high === (low <= v && v <= high)} = Question_spec.from_to_def low v high
let (q_choice_is @ total) (v : t) : {r_ : unit | Question_spec.choice v === (v = 0Z || v = 1Z)} = Question_spec.choice_def v
let (q_keys_of_is @ total) (l : Cell_spec.line list) : {r_ : unit | Question_spec.keys_of l === (match l with [] -> [] | x :: rest -> x.key :: Question_spec.keys_of rest)} = Question_spec.keys_of_def l
let (q_lines_in_is @ total) (l : Cell_spec.layer) : {r_ : unit | Question_spec.lines_in l === (match l with Cell_spec.Absent -> [] | Cell_spec.Lines l -> l)} = Question_spec.lines_in_def l
let (q_all_from_to_is @ total) (low : t) (high : t) (l : t list) : {r_ : unit | Question_spec.all_from_to low high l === (match l with [] -> true | v :: rest -> Question_spec.from_to low v high && Question_spec.all_from_to low high rest)} = Question_spec.all_from_to_def low high l
let (q_none_odd_is @ total) (l : Cell_spec.line list) : {r_ : unit | Question_spec.none_odd l === (match l with [] -> true | x :: rest -> not x.odd && Question_spec.none_odd rest)} = Question_spec.none_odd_def l
let (q_how_many_is @ total) (l : Cell_spec.line list) : {r_ : unit | Question_spec.how_many l === (match l with [] -> 0Z | _ :: rest -> 1Z + Question_spec.how_many rest)} = Question_spec.how_many_def l
let (q_limit_right_is @ total) (has : t) (v : t) : {r_ : unit | Question_spec.limit_right has v === ((has = 0Z && v = 0Z) || (has = 1Z && Question_spec.from_to (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z))} = Question_spec.limit_right_def has v
let (q_names_fine_is @ total) (l : Cell_spec.line list) : {r_ : unit | Question_spec.names_fine l === (Question_spec.from_to 1Z (Question_spec.how_many l) 100Z && Question_spec.none_odd l && Column_spec.names_right (Column_spec.all_called l))} = Question_spec.names_fine_def l
let (q_arguments_right_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.arguments_right q === (let k = q.kind in
  not q.odd_
  && (if k = 3Z then Question_spec.from_to 0Z q.a 1_000Z
      else if k = 4Z then Question_spec.choice q.a && Question_spec.all_from_to 1Z 1_000_000_000Z (Question_spec.keys_of (Question_spec.lines_in q.one))
      else if k = 51Z then Question_spec.limit_right q.a q.b && Question_spec.limit_right q.c q.d && (q.a = 0Z || q.c = 0Z || q.b <= q.d)
      else if k = 52Z then Question_spec.names_fine (Question_spec.lines_in q.one)
      else if k = 6Z then Question_spec.choice q.a && Question_spec.choice q.b && Question_spec.choice q.c
      else if k = 7Z then Question_spec.from_to 1Z q.a 100_000Z && Question_spec.from_to 0Z q.b 3Z && Question_spec.from_to 0Z q.c 100_000_000_000_000Z
      else Question_spec.choice q.a))} = Question_spec.arguments_right_def q
let (q_most_of_first_is @ total) (kind : t) : {r_ : unit | Question_spec.most_of_first kind === (if kind = 4Z || kind = 52Z then -1Z else if kind = 8Z then 1_000_000_000Z else 10_000_000Z)} = Question_spec.most_of_first_def kind
let (q_few_is @ total) (most : t) (l : Cell_spec.layer) : {r_ : unit | Question_spec.few most l === (most < 0Z || Question_spec.how_many (Question_spec.lines_in l) <= most)} = Question_spec.few_def most l
let (q_all_with_is @ total) (n : t) (l : Cell_spec.line list) : {r_ : unit | Question_spec.all_with n l === (match l with [] -> true | x :: rest -> Cell_spec.length x.fields = n && Question_spec.all_with n rest)} = Question_spec.all_with_def n l
let (q_all_short_is @ total) (l : Cell_spec.line list) : {r_ : unit | Question_spec.all_short l === (match l with [] -> true | x :: rest -> Cell_spec.length x.fields <= 1_000Z && Question_spec.all_short rest)} = Question_spec.all_short_def l
let (q_sizes_right_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.sizes_right q === (Question_spec.few (Question_spec.most_of_first q.kind) q.one && Question_spec.few 10_000_000Z q.two
  && (if q.kind = 3Z then Question_spec.all_with q.a (Question_spec.lines_in q.two) else if q.kind = 52Z then Question_spec.all_short (Question_spec.lines_in q.one) && Question_spec.all_short (Question_spec.lines_in q.two) else true))} = Question_spec.sizes_right_def q
let (q_fits_is @ total) (s : Question_spec.span) (v : t) : {r_ : unit | Question_spec.fits s v === (match s with Question_spec.Any -> true | Question_spec.With_gaps (low, high) -> v = Cell_spec.m () || Question_spec.from_to low v high | Question_spec.Always (low, high) -> Question_spec.from_to low v high)} = Question_spec.fits_def s v
let (q_key_span_is @ total) (kind : t) (which : t) : {r_ : unit | Question_spec.key_span kind which === (if kind = 52Z || (which = 1Z && (kind = 4Z || kind = 51Z)) then Question_spec.Any
  else if which = 1Z && (kind = 3Z || kind = 6Z) then Question_spec.With_gaps (-1_000_000_000Z, 1_000_000_000Z)
  else if which = 1Z && kind = 8Z then Question_spec.With_gaps (-100_000Z, 1_000_000Z)
  else Question_spec.Always (1Z, 1_000_000_000Z))} = Question_spec.key_span_def kind which
let (q_field_span_is @ total) (kind : t) (which : t) (j : t) : {r_ : unit | Question_spec.field_span kind which j === (if kind = 3Z || kind = 51Z then Question_spec.With_gaps (-1_000_000_000_000_000_000Z, 1_000_000_000_000_000_000Z)
  else if kind = 4Z then Question_spec.With_gaps (0Z, 10_000_000Z)
  else if kind = 6Z then
    (if which = 1Z then Question_spec.With_gaps (1Z, 1_000_000_000Z)                                                                         
     else if j = 0Z || j = 2Z then Question_spec.With_gaps (0Z, 100_000_000Z) else if j = 1Z then Question_spec.With_gaps (0Z, 1_000_000Z) else Question_spec.With_gaps (1Z, 3Z))  
  else if kind = 7Z then (if which = 1Z then Question_spec.With_gaps (0Z, 100_000_000_000_000Z) else Question_spec.With_gaps (0Z, 3Z))
  else Question_spec.Any)} = Question_spec.field_span_def kind which j
let (q_fields_right_is @ total) (kind : t) (which : t) (j : t) (l : t list) : {r_ : unit | Question_spec.fields_right kind which j l === (match l with [] -> true | v :: rest -> Question_spec.fits (Question_spec.field_span kind which j) v && Question_spec.fields_right kind which (j + 1Z) rest)} = Question_spec.fields_right_def kind which j l
let (q_lines_right_is @ total) (kind : t) (which : t) (l : Cell_spec.line list) : {r_ : unit | Question_spec.lines_right kind which l === (match l with [] -> true | x :: rest -> not x.odd && Question_spec.fits (Question_spec.key_span kind which) x.key && Question_spec.fields_right kind which 0Z x.fields && Question_spec.lines_right kind which rest)} = Question_spec.lines_right_def kind which l
let (q_refusal_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.refusal q === (if not (Question_spec.arguments_right q) then 11Z else if not (Question_spec.sizes_right q) then 12Z else if not (Question_spec.lines_right q.kind 1Z (Question_spec.lines_in q.one) && Question_spec.lines_right q.kind 2Z (Question_spec.lines_in q.two)) then 13Z else 0Z)} = Question_spec.refusal_def q
let (q_answer_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.answer q === (let k = q.kind in let one = Question_spec.lines_in q.one in
  if k = 3Z then Rule_spec.matching q.two (Cell_spec.looks q.two q.a (Question_spec.keys_of one))
  else if k = 4Z then Rule_spec.herds q.a (Cell_spec.looks q.two 10Z (Question_spec.keys_of one))
  else if k = 51Z then Column_spec.checked_numbers q.a q.b q.c q.d q.one
  else if k = 52Z then Column_spec.checked_names one q.two
  else if k = 6Z then Rule_spec.groups q.a q.b q.c one q.two (Rule_spec.sorted (Rule_spec.groups_in one))
  else if k = 7Z then (let l = Rule_spec.sheds q.one q.two 1Z q.a in Rule_spec.labelled q.b q.c (Rule_spec.some_own l) l)
  else Rule_spec.relief q.a q.one)} = Question_spec.answer_def q
let (q_reply_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.reply l === (match Question_spec.read l with None -> [ 2Z ] | Some q -> let why = Question_spec.refusal q in if why <> 0Z then [ why ] else 0Z :: Question_spec.answer q)} = Question_spec.reply_def l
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
END
cat > build/village_records/letters.ml <<'END'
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
# A law for inputs that do not exist says nothing. Here is one input for each condition that a law above has.
cat > build/village_records/premises.ml <<'END'
(* An accepted question of each kind: that of kind 52 has the allowed name a, those of kinds 4 and 6 have one village and one row, and the others no line. *)
let (met_question @ total) (kind : {k : Bigint.t | Question_spec.is_kind k}) : {r : Bigint.t option list * Question_spec.question | let (l, q) = r in q.Question_spec.kind === kind && Question_spec.read l === Some q && Question_spec.refusal q === 0Z} =
  let open Bigint in let open Cell_spec in let open Question_spec in
  let z = Some 0Z in let i = Some 1Z in
  let after = [ z ] in
  let fields = if kind = 6Z then [ i ] else if kind = 52Z then [ i; Some 97Z ] else [] in
  let last = (match fields with [] -> after | [ x ] -> x :: after | x :: y :: _ -> x :: y :: after) in
  let has_line = kind = 4Z || kind = 6Z || kind = 52Z in
  let lines = if has_line then i :: last else after in
  let m = if has_line then i else z in
  let first = if has_line || kind = 3Z then i :: m :: lines else z :: after in
  let a = if kind = 7Z then 1Z else 0Z in
  let l = Some kind :: Some a :: z :: z :: z :: first in
  let x = { key = 1Z; fields = (if kind = 6Z then [ 1Z ] else if kind = 52Z then [ 97Z ] else []); odd = false } in
  let xs = if has_line then [ x ] else [] in
  let one = if has_line || kind = 3Z then Lines xs else Absent in
  let q = { kind; a; b = 0Z; c = 0Z; d = 0Z; odd_ = false; one; two = Absent } in
  ghost_ (
    is_kind_def kind; let f = fields_of_first kind in fields_of_first_def kind; fields_of_second_def kind;
    read_def l; layer_of_def f first; layer_of_def (fields_of_second kind) after; lines_of_def f 1Z lines; lines_of_def f 0Z lines; lines_of_def f 0Z after; line_of_def f lines; line_with_def i f last; line_with_def i 1Z [ Some 97Z; z ];
    split_def f last; split_def 0Z last; split_def 0Z after; split_def 1Z [ Some 97Z; z ];
    number_def z; number_def i; number_def (Some a); number_def (Some 97Z); is_odd_def z; is_odd_def i; is_odd_def (Some a); is_odd_def (Some 97Z);
    numbers_def []; numbers_def [ i ]; numbers_def [ Some 97Z ]; some_odd_def []; some_odd_def [ i ]; some_odd_def [ Some 97Z ]; is_empty_def [];
    is_formed_def q; arguments_def kind; is_there_def one; is_there_def Absent; is_column_def kind one; is_column_def kind Absent; all_entries_def kind xs; all_entries_def kind []; is_entry_def kind x;
    refusal_def q; arguments_right_def q; lines_in_def one; lines_in_def Absent; how_many_def xs; how_many_def []; keys_of_def xs; keys_of_def [];
    from_to_def 0Z 0Z 1_000Z; choice_def 0Z; all_from_to_def 1Z 1_000_000_000Z [ 1Z ]; all_from_to_def 1Z 1_000_000_000Z []; from_to_def 1Z 1Z 1_000_000_000Z; limit_right_def 0Z 0Z; from_to_def 1Z 1Z 100_000Z; from_to_def 0Z 0Z 3Z; from_to_def 0Z 0Z 100_000_000_000_000Z;
    names_fine_def xs; from_to_def 1Z 1Z 100Z; none_odd_def xs; none_odd_def []; let open Column_spec in all_called_def xs; all_called_def []; called_def x; tidy_def [ 97Z ]; plain_signs_def [ 97Z ]; plain_signs_def []; plain_sign_def 97Z; one_space_def [ 97Z ]; one_space_def []; front_off_def [ 97Z ]; end_off_def [ 97Z ];
    no_data_def (); same_text_def [ 97Z ] (no_data ()); names_right_def [ [ 97Z ] ]; names_right_def []; is_among_def [ 97Z ] [];
    sizes_right_def q; most_of_first_def kind; few_def (most_of_first kind) one; few_def 10_000_000Z Absent; all_with_def 0Z []; all_short_def xs; all_short_def []; length_def x.fields; length_def [];
    lines_right_def kind 1Z xs; lines_right_def kind 1Z []; lines_right_def kind 2Z []; key_span_def kind 1Z; let s = key_span kind 1Z in fits_def s 1Z; from_to_def (-1_000_000_000Z) 1Z 1_000_000_000Z;
    fields_right_def kind 1Z 0Z x.fields; fields_right_def kind 1Z 1Z []; fields_right_def kind 1Z 0Z []; field_span_def kind 1Z 0Z; let s = field_span kind 1Z 0Z in fits_def s 1Z; fits_def s 97Z);
  (l, q)
(* A figure that is honest and not below 0, known and missing, for the laws about one. *)
let (met_figures @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) : {u : unit | let a = Cell_spec.known v in let b = Cell_spec.missing 4Z in Heart_laws.honest a && Heart_laws.is_up a && Heart_laws.honest b && Heart_laws.is_up b} =
  Heart_laws.known_honest v; Heart_laws.missing_honest 4Z; Heart_laws.is_up_def (Cell_spec.known v); Heart_laws.is_up_def (Cell_spec.missing 4Z); Cell_spec.known_def v; Cell_spec.missing_def 4Z
(* A layer with a line whose [n] numbers are 1, in the ranges of the sections 4 and 6, and a height of 1 m. *)
let[@def] rec ones (n : Bigint.t) : Bigint.t list = if Bigint.( <= ) n 0Z then [] else 1Z :: ones (Bigint.( - ) n 1Z)
[@@decreases if Bigint.( <= ) n 0Z then 0Z else n]
let rec (ones_fit @ total) (kind : {k : Bigint.t | k === 4Z || k === 6Z}) (j : Bigint.t) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) : {u : unit | Question_spec.fields_right kind 2Z j (ones n) && Cell_spec.length (ones n) === n} =
  let open Bigint in let open Question_spec in
  ones_def n; Cell_spec.length_def (ones n); fields_right_def kind 2Z j (ones n); field_span_def kind 2Z j; fits_def (field_span kind 2Z j) 1Z; from_to_def 0Z 1Z 10_000_000Z; from_to_def 0Z 1Z 100_000_000Z; from_to_def 0Z 1Z 1_000_000Z; from_to_def 1Z 1Z 3Z;
  if n <= 0Z then () else ones_fit kind (j + 1Z) (n - 1Z)
[@@decreases n]
let (met_layers @ total) (kind : {k : Bigint.t | k === 4Z || k === 6Z}) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) :
    {u : unit | Heart_laws.is_fine kind 2Z n (Cell_spec.Lines [ { Cell_spec.key = 1Z; fields = ones n; odd = false } ]) && Question_spec.lines_right 8Z 1Z [ { Cell_spec.key = 1Z; fields = []; odd = false } ]} =
  let open Bigint in let open Question_spec in let open Cell_spec in
  let xs = [ { key = 1Z; fields = ones n; odd = false } ] in let h = [ { key = 1Z; fields = []; odd = false } ] in
  ones_fit kind 0Z n; Heart_laws.is_fine_def kind 2Z n (Lines xs); lines_in_def (Lines xs); lines_right_def kind 2Z xs; lines_right_def kind 2Z []; all_with_def n xs; all_with_def n []; key_span_def kind 2Z; fits_def (key_span kind 2Z) 1Z; from_to_def 1Z 1Z 1_000_000_000Z;
  lines_right_def 8Z 1Z h; lines_right_def 8Z 1Z []; key_span_def 8Z 1Z; fits_def (key_span 8Z 1Z) 1Z; from_to_def (-100_000Z) 1Z 1_000_000Z; fields_right_def 8Z 1Z 0Z []
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat village_records/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp village_records/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp village_records/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, and no module has the name of a file.
"$python" -I -B $native/village_records/marks.py "${own[@]}" $written -- "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only the definition and the code are linked, and not the laws.
cmx=($(for m in $files; do [ "$m" = text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o village_records
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/village_records/$t.py $out/village_records; done
finish
