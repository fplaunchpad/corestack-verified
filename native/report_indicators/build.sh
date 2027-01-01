#!/bin/bash -p
# Checks everything, links the runner to native/build/report_indicators/report_indicators, and tests it. order.txt has the files in their order:
# vox/ is the array library of Vox, zones/ is native/zones, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no words. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. Its PATH has the folders of the system and, as the last, that of z3. [-p] keeps bash from reading BASH_ENV and from taking functions out of the
# settings. Called as "bash build.sh" it has read both when it comes here. In posix mode [unset] is that of bash all the same, and it takes away the
# functions that stand for what is used up to [exec].
POSIXLY_CORRECT=1; \unset -f unset set exec exit unalias; unset POSIXLY_CORRECT; set +o posix; unalias -a
unset -f echo command [ builtin /usr/bin/env /usr/bin/sed /usr/bin/grep /usr/bin/dirname
[ $# = 0 ] || { echo "build.sh takes no words"; exit 1; }
case "$HOME$TMPDIR$PATH$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
z3=$(command -v z3 || echo /usr/bin/z3); path="/usr/bin:/bin:/usr/sbin:/sbin:$(/usr/bin/dirname "$z3")"
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ "$PATH" != "$path" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH="$path" VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0"
fi
set -e; cd "$(dirname "$0")/.."; mkdir -p build/report_indicators; native=$PWD; out=$native/build/report_indicators; vox=$native/../.tools/vox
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
# The interpreter of trusted.py, marks.py and the tests is the one at this place. It has no checksum, as it is made of many files.
python=/opt/homebrew/bin/python3; [ -z "$PYTHON" ] || [ "$PYTHON" = $python ] || { python=$PYTHON; other="$other python $PYTHON"; }
echo "$python $("$python" -I --version)"
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler, solver or interpreter:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0; }
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec cell_spec rule_spec names_spec question_spec text_spec tree index scan writing program text_laws plain names_plain place_laws refusal_laws cell_laws row_laws figure_laws names_laws answer_laws heart_laws whole_laws unique_laws same_laws"
[ "$(tr '\n' ' ' < report_indicators/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/report_indicators/'; grep '^zones/' report_indicators/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# marks.py and said.py could end without an error and look at nothing, and run.ml is not proved. These are the checksums of the texts that were read.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "${file##*/} is another one: $sum"; exit 1; }; done <<END
4ba568a110f490d85d1773602d9a93d52a5da8d30b30aa0da705951c83216ac1 report_indicators/marks.py
63381d2231e9ce164bbe4b1d5253c366e2fecd8f6e60c018905ccdbced79a369 said.py
89e5020fedc9af8853edff4685ec0b8ea6bad4dcc6b533c6ef3bee9955a2ac16 report_indicators/run.ml
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' report_indicators/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# A file from another build, a source or a compiled one, could stand for one that is gone.
rm -f build/report_indicators/*.cm* build/report_indicators/*.o build/report_indicators/*.ml build/report_indicators/*.mli build/report_indicators/report_indicators
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then section 2: what each
# figure says of a missing cell. Then the limits, the tables and the lists of the rule. Nothing is opened and each name is in full, so that nothing in the other files can stand for something else here.
cat > build/report_indicators/contract.ml <<'END'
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
(* The words of section 2 that the next statements use, written out. A figure is honest when its value is M exactly when its reason is not 0. It rests on some
   cells when it is honest and has the reason of the first missing one, and 0 or 5 when none is missing. *)
let (honest_is @ total) (f : Cell_spec.figure) : {u : unit | Heart_laws.honest f === ((f.Cell_spec.v === (-1_000_000_000_000Z)) === not (f.Cell_spec.reason === 0Z))} = Heart_laws.honest_def f
let (rests_on_is @ total) (l : Cell_spec.cell list) (f : Cell_spec.figure) :
    {u : unit | Heart_laws.rests_on l f === (Heart_laws.honest f && (if Bigint.( = ) (Cell_spec.first_missing l) 0Z then Bigint.( = ) f.Cell_spec.reason 0Z || Bigint.( = ) f.Cell_spec.reason 5Z else f.Cell_spec.reason === Cell_spec.first_missing l))} =
  Heart_laws.rests_on_def l f; Heart_laws.honest_def f
let (first_missing_is @ total) (c : Cell_spec.cell) (l : Cell_spec.cell list) :
    {u : unit | Cell_spec.first_missing [] = 0Z && Cell_spec.first_missing (c :: l) === (if Bigint.( = ) c.Cell_spec.why 0Z then Cell_spec.first_missing l else c.Cell_spec.why)} = Cell_spec.first_missing_def []; Cell_spec.first_missing_def (c :: l)
(* Of the numbers of an answer: a value and its reason, and so on. Behind the first two stand k and n in sections 6 and 9, and a year in section 11. *)
let (all_honest_is @ total) (v : Bigint.t) (r : Bigint.t) (l : Bigint.t list) :
    {u : unit | Heart_laws.all_honest (v :: r :: l) === (((v === (-1_000_000_000_000Z)) === not (r === 0Z)) && Heart_laws.all_honest l) && not (Heart_laws.all_honest [ v ])} = Heart_laws.all_honest_def (v :: r :: l); Heart_laws.all_honest_def [ v ]
let (says_missing_is @ total) (kind : Bigint.t) (v : Bigint.t) (r : Bigint.t) (k : Bigint.t) (n : Bigint.t) (l : Bigint.t list) :
    {u : unit | Heart_laws.says_missing kind (v :: r :: k :: n :: l) === (if Bigint.( = ) kind 6Z || Bigint.( = ) kind 9Z then Heart_laws.all_honest [ v; r ] && Heart_laws.all_honest l else if Bigint.( = ) kind 11Z then Heart_laws.all_honest [ v; r ] else Heart_laws.all_honest (v :: r :: k :: n :: l))
      && Heart_laws.says_missing kind [ v; r; k ] === (Bigint.( = ) kind 11Z && Heart_laws.all_honest [ v; r ]) && (Heart_laws.says_missing 2Z [ v; r ] === Heart_laws.all_honest [ v; r ]) && (Heart_laws.says_missing 10Z [ v; r ] === Heart_laws.all_honest [ v; r ])} =
  Heart_laws.says_missing_def kind (v :: r :: k :: n :: l); Heart_laws.says_missing_def kind [ v; r; k ]; Heart_laws.says_missing_def 2Z [ v; r ]; Heart_laws.says_missing_def 10Z [ v; r ]; Heart_laws.all_honest_def [ v; r; k ]; Heart_laws.all_honest_def [ k ]
(* Every figure of an accepted question about a watershed is M and has a reason, or is another number and has none. *)
let (no_silent_gap @ total) (l : Bigint.t option list) (s : {s : Question_spec.section | Question_spec.read l === Some (Question_spec.Section s) && Bigint.( = ) (Question_spec.refusal (Question_spec.Section s)) 0Z}) (w : Bigint.t) :
    {u : unit | Heart_laws.says_missing s.Question_spec.kind (Question_spec.figures_of s w)} = Place_laws.read_stands l; Heart_laws.figures_honest l s w
(* The figures that keep to section 2, each with the cells that it names, in their order. *)
let (section_3 @ total) (second : Bigint.t) (limit : Bigint.t) (one : {l : Cell_spec.cell list | Row_laws.all_up l}) (two : {l : Cell_spec.cell list | Row_laws.all_up l}) :
    {u : unit | Heart_laws.rests_on [ Cell_spec.at one 0Z; Cell_spec.at one 1Z; Cell_spec.at two 0Z; Cell_spec.at two 1Z; Cell_spec.at two 2Z ] (Rule_spec.worse_area one two)
      && Heart_laws.rests_on (Cell_spec.at one 0Z :: Cell_spec.at one 1Z :: (if Bigint.( = ) second 1Z then [ Cell_spec.at two 0Z; Cell_spec.at two 1Z; Cell_spec.at two 2Z ] else [ Cell_spec.at two 3Z ])) (Rule_spec.low_yield second limit one two)} =
  Heart_laws.worse_keeps second limit one two
let (section_4 @ total) (c : {c : Cell_spec.cell | Bigint.( <= ) 0Z (Cell_spec.num c)}) : {u : unit | Heart_laws.rests_on [ c ] (Rule_spec.alone c)} = Heart_laws.alone_keeps c
let (section_4_part @ total) (part : {p : Bigint.t | Bigint.( <= ) 0Z p}) (two : {l : Cell_spec.cell list | Row_laws.all_up l}) :
    {u : unit | let down = Cell_spec.at two 0Z in Heart_laws.rests_on [ down ] (Cell_spec.figure [ down ] (Cell_spec.nearest (Bigint.( * ) part (Cell_spec.num down)) 100Z))} = Heart_laws.trees_keep part two
let (section_6_cropped @ total) (area : {c : Cell_spec.cell | Bigint.( <= ) 0Z (Cell_spec.num c)}) (c : {c : Cell_spec.cell | Bigint.( <= ) 0Z (Cell_spec.num c)}) :
    {u : unit | Heart_laws.rests_on [ area; c ] (Rule_spec.cropped_share area c)} = Heart_laws.cropped_keeps area c
let (section_8 @ total) (edge : Bigint.t) (t : Bigint.t) (one : {l : Cell_spec.cell list | Row_laws.all_up l && Bigint.( = ) (Cell_spec.places l) 11Z}) (c : {c : Cell_spec.cell | Bigint.( <= ) 0Z (Cell_spec.num c)}) :
    {u : unit | let x = Rule_spec.share_low edge t one in let j = Rule_spec.lows edge t one in let rises = not (Rule_spec.falls one) in let more = Rule_spec.with_last one c in
      Heart_laws.rests_on one (Cell_spec.figure_if one rises (Cell_spec.nearest (Bigint.( * ) 100Z x.Rule_spec.up) x.Rule_spec.down)) && Heart_laws.rests_on one (Cell_spec.figure_if one rises (Rule_spec.percent_of j))
      && Heart_laws.rests_on one (Cell_spec.figure_if one rises (Rule_spec.percent_of (Bigint.( + ) j 1Z)))
      && Heart_laws.rests_on more (Cell_spec.figure_if more rises (Cell_spec.nearest (Bigint.( * ) x.Rule_spec.up (Cell_spec.num c)) (Bigint.( * ) 100Z x.Rule_spec.down)))} = Heart_laws.nutrient_keeps edge t one c
(* And those that depart from it: what their reason is. *)
let (gaps @ total) (gaps : Bigint.t) (l : Cell_spec.cell list) :
    {u : unit | let why = Cell_spec.gap_reason gaps l in
      if Bigint.( = ) (Cell_spec.places l) 0Z then Bigint.( = ) why 5Z else if Bigint.( = ) gaps 1Z && Bigint.( <= ) 1Z (Cell_spec.knowns l) then Bigint.( = ) why 0Z
      else Bigint.( = ) why (Cell_spec.first_missing l) && (Bigint.( <> ) gaps 1Z || Bigint.( <> ) why 0Z)} = Heart_laws.gaps_told gaps l
let (section_6_mean @ total) (gaps : Bigint.t) (area : {c : Cell_spec.cell | Bigint.( <= ) 0Z (Cell_spec.num c)}) (years : {l : Cell_spec.cell list | Row_laws.all_up l}) :
    {u : unit | let f = Rule_spec.mean_share gaps area years in Heart_laws.honest f
      && f.Cell_spec.reason === (if Bigint.( <> ) area.Cell_spec.why 0Z then area.Cell_spec.why else if Bigint.( = ) (Cell_spec.num area) 0Z then 5Z else Cell_spec.gap_reason gaps years)} = Heart_laws.mean_share_departs gaps area years
let (section_9_mean @ total) (gaps : Bigint.t) (years : {l : Cell_spec.cell list | Row_laws.all_up l}) :
    {u : unit | let f = Rule_spec.mean_trees gaps years in Heart_laws.honest f && f.Cell_spec.reason === Cell_spec.gap_reason gaps years} = Heart_laws.mean_trees_departs gaps years
let (section_9_share @ total) (gaps : Bigint.t) (years : {l : Cell_spec.cell list | Row_laws.all_up l}) (c : {c : Cell_spec.cell | Bigint.( <= ) 0Z (Cell_spec.num c)}) :
    {u : unit | let f = Rule_spec.against_mean gaps years c in let gap = Cell_spec.gap_reason gaps years in Heart_laws.honest f
      && f.Cell_spec.reason === (if Bigint.( <> ) gap 0Z then gap else if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else if Bigint.( = ) (Cell_spec.known_sum years) 0Z then 5Z else 0Z)} = Heart_laws.against_mean_departs gaps years c
let (section_7_upstream @ total) (w : Bigint.t) (c : Cell_spec.cell) :
    {u : unit | let f = Rule_spec.upstream w c in Heart_laws.honest f
      && f.Cell_spec.reason === (if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else if Cell_spec.is_in (-1_000_000_000_000Z) (Cell_spec.entries c) then 4Z else 0Z)} = Heart_laws.upstream_departs w c
let (section_7_fires @ total) (quiet : Bigint.t) (c : {c : Cell_spec.cell | Bigint.( <= ) 0Z (Cell_spec.num c)}) :
    {u : unit | let f = Rule_spec.fires quiet c in Heart_laws.honest f && f.Cell_spec.reason === (if Bigint.( = ) quiet 1Z && Bigint.( = ) c.Cell_spec.why 4Z then 0Z else c.Cell_spec.why)} = Heart_laws.fires_depart quiet c
let (section_10 @ total) (h : {h : Bigint.t | Bigint.( <= ) 0Z h}) (c : {c : Cell_spec.cell | Question_spec.value_right h c.Cell_spec.value}) :
    {u : unit | match Rule_spec.streams [ c ] with
      | [ v; reason ] -> (v === (-1_000_000_000_000Z)) === not (reason === 0Z)
        && reason === (if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else if Cell_spec.is_in (-1_000_000_000_000Z) (Cell_spec.entries c) then 4Z else 0Z)
      | _ -> false} =
  Heart_laws.streams_depart h c; Rule_spec.streams_def [ c ]; Heart_laws.stream_figure_def c; Heart_laws.honest_def (Heart_laws.stream_figure c); Cell_spec.at_def [ c ] 0Z; Rule_spec.put_def (Heart_laws.stream_figure c) []
let (section_11 @ total) (latest : Bigint.t) (e : Bigint.t) (ys : Bigint.t list) (one : {l : Cell_spec.cell list | Row_laws.all_up l}) :
    {u : unit | match Rule_spec.ever_cropped latest e ys one with
      | [ v; reason; year ] -> (v === (-1_000_000_000_000Z)) === not (reason === 0Z)
        && reason === (match Rule_spec.taken latest e ys (Rule_spec.years_of one) with Rule_spec.Year (_, _) -> 0Z | Rule_spec.No_year -> (Cell_spec.at one 0Z).Cell_spec.why) && (reason === 0Z || year === (-1_000_000_000_000Z))
      | _ -> false} = Heart_laws.ever_departs latest e ys one
(* The reason of every figure in the answer to a question, for the cells that the layers have: that of the first missing cell in the order of the rule, or what
   the rule says where it departs. [figures_of s w] are the numbers that an accepted question gets for watershed [w], a value and its reason in turn. *)
let (reasons_2 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 2Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in
      match Question_spec.figures_of s w with
      | [ _; r ] -> r === (Cell_spec.at one 0Z).Cell_spec.why
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one (Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind));
  let c = Cell_spec.at one 0Z in Figure_laws.alone_is c; Rule_spec.put_def (Rule_spec.alone c) []
let (reasons_3 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 3Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in
      match Question_spec.figures_of s w with
      | [ _; area; _; flag ] -> area === Cell_spec.first_missing [ Cell_spec.at one 0Z; Cell_spec.at one 1Z; Cell_spec.at two 0Z; Cell_spec.at two 1Z; Cell_spec.at two 2Z ]
        && flag === Cell_spec.first_missing (Cell_spec.at one 0Z :: Cell_spec.at one 1Z :: (if Bigint.( = ) s.Question_spec.a 1Z then [ Cell_spec.at two 0Z; Cell_spec.at two 1Z; Cell_spec.at two 2Z ] else [ Cell_spec.at two 3Z ]))
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one two;
  Rule_spec.worse_def s.Question_spec.a s.Question_spec.b one two; Heart_laws.worse_reasons s.Question_spec.a s.Question_spec.b one two; let g = Rule_spec.low_yield s.Question_spec.a s.Question_spec.b one two in Rule_spec.put_def g []; Rule_spec.put_def (Rule_spec.worse_area one two) (Rule_spec.put g [])
let (reasons_4 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 4Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in
      match Question_spec.figures_of s w with
      | [ _; up; _; down; _; farm; _; part ] -> up === (Cell_spec.at one 0Z).Cell_spec.why && down === (Cell_spec.at two 0Z).Cell_spec.why && farm === (Cell_spec.at two 1Z).Cell_spec.why && part === (Cell_spec.at two 0Z).Cell_spec.why
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one two;
  Heart_laws.trees_reasons s.Question_spec.a one two
let (reasons_6 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 6Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in
      match Question_spec.figures_of s w with
      | [ _; share; _; _; _; cropped ] -> let area = Cell_spec.at one 0Z in let c = Cell_spec.at two 0Z in
        share === (if Bigint.( <> ) area.Cell_spec.why 0Z then area.Cell_spec.why else if Bigint.( = ) (Cell_spec.num area) 0Z then 5Z else Cell_spec.gap_reason s.Question_spec.a (Rule_spec.years_of one))
        && cropped === (if Bigint.( <> ) area.Cell_spec.why 0Z then area.Cell_spec.why else if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else if Bigint.( = ) (Cell_spec.num area) 0Z then 5Z else 0Z)
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one two;
  Heart_laws.shares_reasons s.Question_spec.a one two
let (reasons_7 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 7Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in
      match Question_spec.figures_of s w with
      | [ _; upstream_; _; fires_ ] -> let c = Cell_spec.at one 0Z in let d = Cell_spec.at two 0Z in
        upstream_ === (if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else if Cell_spec.is_in (-1_000_000_000_000Z) (Cell_spec.entries c) then 4Z else 0Z) && fires_ === (if Bigint.( = ) s.Question_spec.a 1Z && Bigint.( = ) d.Cell_spec.why 4Z then 0Z else d.Cell_spec.why)
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one two;
  Heart_laws.water_reasons s.Question_spec.a w one two
let (reasons_8 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 8Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in
      match Question_spec.figures_of s w with
      | [ _; percent; _; low; _; high; _; area ] -> let missing = Cell_spec.first_missing one in let c = Cell_spec.at two 0Z in let fall = if Rule_spec.falls one then 5Z else 0Z in let why = if Bigint.( <> ) missing 0Z then missing else fall in
        percent === why && low === why && high === why && area === (if Bigint.( <> ) missing 0Z then missing else if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else fall)
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one two;
  Heart_laws.nutrient_reasons s.Question_spec.a s.Question_spec.b one two
let (reasons_9 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 9Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in
      match Question_spec.figures_of s w with
      | [ _; mean; _; _; _; loss; _; gain ] -> let gap = Cell_spec.gap_reason s.Question_spec.a one in let d = Cell_spec.at two 0Z in let g = Cell_spec.at two 1Z in let nothing = if Bigint.( = ) (Cell_spec.known_sum one) 0Z then 5Z else 0Z in
        mean === gap && loss === (if Bigint.( <> ) gap 0Z then gap else if Bigint.( <> ) d.Cell_spec.why 0Z then d.Cell_spec.why else nothing) && gain === (if Bigint.( <> ) gap 0Z then gap else if Bigint.( <> ) g.Cell_spec.why 0Z then g.Cell_spec.why else nothing)
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in let two = Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one two;
  Heart_laws.loss_reasons s.Question_spec.a one two
let (reasons_10 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 10Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in
      match Question_spec.figures_of s w with
      | [ _; r ] -> let c = Cell_spec.at one 0Z in r === (if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else if Cell_spec.is_in (-1_000_000_000_000Z) (Cell_spec.entries c) then 4Z else 0Z)
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one (Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind));
  Heart_laws.streams_reasons one
let (reasons_11 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 11Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in
      match Question_spec.figures_of s w with
      | [ _; r; _ ] -> r === (match Rule_spec.taken s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) (Rule_spec.years_of one) with Rule_spec.Year (_, _) -> 0Z | Rule_spec.No_year -> (Cell_spec.at one 0Z).Cell_spec.why)
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one (Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind));
  Heart_laws.ever_reasons s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) one
let (reasons_12 @ total) (s : {s : Question_spec.section | Bigint.( = ) s.Question_spec.kind 12Z}) (w : Bigint.t) :
    {u : unit | let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in
      match Question_spec.figures_of s w with
      | [ _; r0; _; r1; _; r2; _; r3; _; r4 ] -> let c = Cell_spec.at one 0Z in let why = if Bigint.( <> ) c.Cell_spec.why 0Z then c.Cell_spec.why else (match Cell_spec.entries c with [] -> 5Z | _ -> 0Z) in
        r0 === why && r1 === why && r2 === why && r3 === why && r4 === why
      | _ -> false} =
  let one = Cell_spec.row s.Question_spec.one w 0Z (Question_spec.cells_of_first s.Question_spec.kind s.Question_spec.n) in Question_spec.figures_of_def s w; Rule_spec.figures_def s.Question_spec.kind s.Question_spec.a s.Question_spec.b (Question_spec.numbers s.Question_spec.ys) w one (Cell_spec.row s.Question_spec.two w 0Z (Question_spec.cells_of_second s.Question_spec.kind));
  Heart_laws.weeks_reasons one
(* {1 Limits, tables and lists of the rule, written out}  A mistake that stands in the definition and in the second statement alike fails here. *)
(* Section 13. No other number of a question is looked at for its size: not the length of a name or of the marks, nor how many watersheds are asked for. *)
let (refused_section @ total) (s : Question_spec.section) :
    {u : unit | let why = Question_spec.refusal (Question_spec.Section s) in let k = s.Question_spec.kind in
      let argument = not (Question_spec.first_right k s.Question_spec.a && Question_spec.second_right k s.Question_spec.b && Question_spec.all_from_to 1Z s.Question_spec.w s.Question_spec.asked) in
      let size = Bigint.( < ) 100_000Z s.Question_spec.w || Bigint.( < ) 100Z s.Question_spec.n || not (Question_spec.layer_small k s.Question_spec.one) || not (Question_spec.layer_small k s.Question_spec.two) || Question_spec.twice s.Question_spec.ys in
      let range = not (Question_spec.all_from_to 2000Z 2100Z (Question_spec.numbers s.Question_spec.ys)) || not (Question_spec.layer_right k 1Z s.Question_spec.one) || not (Question_spec.layer_right k 2Z s.Question_spec.two) in
      why === (if argument then 11Z else if size then 12Z else if range then 13Z else 0Z)} = Question_spec.refusal_def (Question_spec.Section s)
let (refused_name @ total) (table : Bigint.t) (text : Bigint.t list) (odd : bool) :
    {u : unit | Question_spec.refusal (Question_spec.Name (table, text, odd)) === (if Bigint.( < ) table 1Z || Bigint.( < ) 4Z table then 11Z else if odd then 13Z else 0Z)
      && Question_spec.refusal (Question_spec.Landform (table, odd)) === (if odd then 13Z else 0Z)} =
  Question_spec.refusal_def (Question_spec.Name (table, text, odd)); Question_spec.refusal_def (Question_spec.Landform (table, odd)); Question_spec.from_to_def 1Z table 4Z
let (refused_column @ total) (marks : Bigint.t list) (l : Bigint.t list) (odd : bool) (marked : bool) (mark : Bigint.t) :
    {u : unit | Question_spec.refusal (Question_spec.Reads (marks, l, odd)) === (if Cell_spec.is_in (-1_000_000_000_000Z) marks then 11Z else if odd then 13Z else 0Z)
      && Question_spec.refusal (Question_spec.Writes (marked, mark, l, odd)) === (if marked && Bigint.( = ) mark (-1_000_000_000_000Z) then 11Z else if odd then 13Z else if marked && Cell_spec.is_in mark l then 14Z else 0Z)} =
  Question_spec.refusal_def (Question_spec.Reads (marks, l, odd)); Question_spec.refusal_def (Question_spec.Writes (marked, mark, l, odd))
let (arguments_are @ total) (v : Bigint.t) :
    {u : unit | let choice = Bigint.( = ) v 0Z || Bigint.( = ) v 1Z in
      Question_spec.first_right 3Z v === choice && Question_spec.first_right 6Z v === choice && Question_spec.first_right 7Z v === choice && Question_spec.first_right 8Z v === choice && Question_spec.first_right 9Z v === choice && Question_spec.first_right 11Z v === choice
      && Question_spec.first_right 4Z v === (Bigint.( <= ) 0Z v && Bigint.( <= ) v 100Z) && Question_spec.second_right 3Z v === (Bigint.( <= ) 0Z v && Bigint.( <= ) v 100_000_000_000_000Z)
      && Question_spec.second_right 8Z v === (Bigint.( <= ) 0Z v && Bigint.( <= ) v 1_000_000_000Z) && Question_spec.second_right 11Z v === (Bigint.( <= ) 2000Z v && Bigint.( <= ) v 2100Z)} =
  Question_spec.first_right_def 3Z v; Question_spec.first_right_def 6Z v; Question_spec.first_right_def 7Z v; Question_spec.first_right_def 8Z v; Question_spec.first_right_def 9Z v; Question_spec.first_right_def 11Z v; Question_spec.first_right_def 4Z v;
  Question_spec.arguments_def 3Z; Question_spec.arguments_def 6Z; Question_spec.arguments_def 7Z; Question_spec.arguments_def 8Z; Question_spec.arguments_def 9Z; Question_spec.arguments_def 11Z;
  Question_spec.second_right_def 3Z v; Question_spec.second_right_def 8Z v; Question_spec.second_right_def 11Z v;
  Question_spec.from_to_def 0Z v 100Z; Question_spec.from_to_def 0Z v 100_000_000_000_000Z; Question_spec.from_to_def 0Z v 1_000_000_000Z; Question_spec.from_to_def 2000Z v 2100Z
(* Section 13, sizes: 10,000,000 lines in either layer of every section, 60 labels, and 1,000 entries in every other list, in each line. *)
let (sizes_are @ total) (k : Bigint.t) (x : Cell_spec.line) (l : Cell_spec.line list) (v : Cell_spec.value) (e : Bigint.t list) (f : Cell_spec.value list) :
    {u : unit | Question_spec.layer_small k (Cell_spec.Lines l) === (Bigint.( <= ) (Question_spec.how_many l) 10_000_000Z && Question_spec.lines_short k l) && Question_spec.how_many (x :: l) === Bigint.( + ) 1Z (Question_spec.how_many l)
      && Question_spec.lines_short k (x :: l) === (Question_spec.values_short k x.Cell_spec.fields && Question_spec.lines_short k l) && Question_spec.values_short k (v :: f) === (Question_spec.value_short k v && Question_spec.values_short k f)
      && Question_spec.value_short k (Cell_spec.Entries e) === Bigint.( <= ) (Cell_spec.length e) (if Bigint.( = ) k 12Z then 60Z else 1_000Z)} =
  Question_spec.layer_small_def k (Cell_spec.Lines l); Question_spec.how_many_def (x :: l); Question_spec.lines_short_def k (x :: l); Question_spec.values_short_def k (v :: f); Question_spec.value_short_def k (Cell_spec.Entries e); Question_spec.longest_def k
(* Section 1, ranges: the largest value of field [j], the first is 0, of the first (1) and the second (2) layer. -1 is no range. It is the same for each year. *)
let (ranges_are @ total) (j : {j : Bigint.t | Bigint.( <= ) 0Z j}) :
    {u : unit | let area = 100_000_000_000_000Z in Question_spec.largest 2Z 1Z j === (-1Z) && Question_spec.largest 3Z 1Z j === area && Question_spec.largest 3Z 2Z j === area && Question_spec.largest 4Z 1Z j === area && Question_spec.largest 4Z 2Z j === area
      && Question_spec.largest 6Z 1Z j === area && Question_spec.largest 6Z 2Z j === area && Question_spec.largest 7Z 1Z j === (-1Z) && Question_spec.largest 7Z 2Z j === 1_000_000_000Z && Question_spec.largest 8Z 1Z j === 1_000_000_000Z && Question_spec.largest 8Z 2Z j === area
      && Question_spec.largest 9Z 1Z j === area && Question_spec.largest 9Z 2Z j === area && Question_spec.largest 10Z 1Z j === 10_000_000_000Z && Question_spec.largest 11Z 1Z j === (if Bigint.( = ) j 0Z then 10_000_000_000Z else area) && Question_spec.largest 12Z 1Z j === (-1Z)} =
  Question_spec.largest_def 2Z 1Z j; Question_spec.largest_def 3Z 1Z j; Question_spec.largest_def 3Z 2Z j; Question_spec.largest_def 4Z 1Z j; Question_spec.largest_def 4Z 2Z j; Question_spec.largest_def 6Z 1Z j; Question_spec.largest_def 6Z 2Z j;
  Question_spec.largest_def 7Z 1Z j; Question_spec.largest_def 7Z 2Z j; Question_spec.largest_def 8Z 1Z j; Question_spec.largest_def 8Z 2Z j; Question_spec.largest_def 9Z 1Z j; Question_spec.largest_def 9Z 2Z j; Question_spec.largest_def 10Z 1Z j; Question_spec.largest_def 11Z 1Z j; Question_spec.largest_def 12Z 1Z j
(* Each line, each field and each entry is held to its range, wherever it stands, and M is in each. *)
let (ranges_hold @ total) (k : Bigint.t) (which : Bigint.t) (j : Bigint.t) (h : Bigint.t) (v : Bigint.t) (x : Cell_spec.line) (l : Cell_spec.line list) (c : Cell_spec.value) (f : Cell_spec.value list) (e : Bigint.t list) :
    {u : unit | let fits = Bigint.( < ) h 0Z || (Bigint.( <= ) 0Z v && Bigint.( <= ) v h) in
      Question_spec.lines_right k which (x :: l) === (not x.Cell_spec.odd && Bigint.( <= ) 1Z x.Cell_spec.key && Question_spec.values_right k which 0Z x.Cell_spec.fields && Question_spec.lines_right k which l)
      && Question_spec.values_right k which j (c :: f) === (Question_spec.value_right (Question_spec.largest k which j) c && Question_spec.values_right k which (Bigint.( + ) j 1Z) f)
      && Question_spec.value_right h Cell_spec.Blank && Question_spec.value_right h (Cell_spec.Num v) === fits && Question_spec.value_right h (Cell_spec.Entries e) === Question_spec.entries_right h e
      && Question_spec.entries_right h (v :: e) === ((Bigint.( = ) v (-1_000_000_000_000Z) || fits) && Question_spec.entries_right h e)} =
  Question_spec.lines_right_def k which (x :: l); Question_spec.values_right_def k which j (c :: f); Question_spec.value_right_def h Cell_spec.Blank; Question_spec.value_right_def h (Cell_spec.Num v); Question_spec.value_right_def h (Cell_spec.Entries e);
  Question_spec.entries_right_def h (v :: e); Question_spec.number_right_def h v; Question_spec.from_to_def 0Z v h
(* Section 5: the signs that change, with every other sign as it is; which codes the names of a table have, so none too many; and no data in each table. *)
let (signs_are @ total) (c : Bigint.t) :
    {u : unit | Names_spec.plain_sign c === (if Bigint.( <= ) 65Z c && Bigint.( <= ) c 90Z then Bigint.( + ) c 32Z else if Bigint.( = ) c 9Z || Bigint.( = ) c 10Z || Bigint.( = ) c 13Z || Bigint.( = ) c 45Z || Bigint.( = ) c 95Z then 32Z else c)} = Names_spec.plain_sign_def c
let[@def] rec codes (l : Names_spec.entry list) : Bigint.t list = match l with [] -> [] | e :: later -> e.Names_spec.code :: codes later
let[@def transparent] rest (l : Names_spec.entry list) : Names_spec.entry list = match l with [] -> [] | _ :: later -> later
let (tables_are @ total) (u : unit) :
    {u : unit | codes (Names_spec.table 1Z) === [ 0Z; 1Z; 1Z ] && codes (Names_spec.table 2Z) === [ 0Z; 1Z; 2Z; 3Z; 4Z; 4Z ] && codes (Names_spec.table 3Z) === [ 0Z; 0Z; 1Z; 1Z; 2Z; 2Z; 3Z ]
      && codes (Names_spec.table 4Z) === [ 0Z; 0Z; 0Z; 1Z; 1Z; 1Z; 2Z; 2Z; 2Z; 3Z; 3Z; 3Z; 3Z ]} =
  Names_spec.table_def 1Z; Names_spec.table_def 2Z; Names_spec.table_def 3Z; Names_spec.table_def 4Z; Names_spec.aquifer_def (); Names_spec.groundwater_def (); Names_spec.drainage_def (); Names_spec.texture_def ();
  let l = Names_spec.table 1Z in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l;
  let l = Names_spec.table 2Z in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l;
  let l = Names_spec.table 3Z in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l;
  let l = Names_spec.table 4Z in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l; let l = rest l in codes_def l
let (names_are @ total) (n : Bigint.t) (text : Bigint.t list) :
    {u : unit | let t = Names_spec.tidy text in Names_spec.code_of_name n text === (if t === [] || Cell_spec.same_list t (Names_spec.no_data ()) then Cell_spec.none 4Z else Names_spec.code_in (Names_spec.table n) t)} = Names_spec.code_of_name_def n text
(* Section 8: 0, the percents P1 to P11, and 100. *)
let (percents_are @ total) (u : unit) :
    {u : unit | Rule_spec.percent_of 0Z === 0Z && Rule_spec.percent_of 1Z === 5Z && Rule_spec.percent_of 2Z === 10Z && Rule_spec.percent_of 3Z === 20Z && Rule_spec.percent_of 4Z === 30Z && Rule_spec.percent_of 5Z === 40Z && Rule_spec.percent_of 6Z === 50Z
      && Rule_spec.percent_of 7Z === 60Z && Rule_spec.percent_of 8Z === 70Z && Rule_spec.percent_of 9Z === 80Z && Rule_spec.percent_of 10Z === 90Z && Rule_spec.percent_of 11Z === 95Z && Rule_spec.percent_of 12Z === 100Z} =
  Rule_spec.percent_of_def 0Z; Rule_spec.percent_of_def 1Z; Rule_spec.percent_of_def 2Z; Rule_spec.percent_of_def 3Z; Rule_spec.percent_of_def 4Z; Rule_spec.percent_of_def 5Z; Rule_spec.percent_of_def 6Z; Rule_spec.percent_of_def 7Z; Rule_spec.percent_of_def 8Z; Rule_spec.percent_of_def 9Z;
  Rule_spec.percent_of_def 10Z; Rule_spec.percent_of_def 11Z; Rule_spec.percent_of_def 12Z
END
# What each word of the second statement means, and each word of section 2, as an equation: plain.ml, names_plain.ml, the words of text_laws.ml and
# whole_laws.ml, text_spec.ml, cell_spec.ml, and [all_up], which the laws above ask for. So a word that says less, or that says something else in the definition and in the
# second statement alike, ends the build. Only Bigint of the library of OCaml is opened, for its signs.
cat > build/report_indicators/words.ml <<'END'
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
let (first_shape_is @ total) (kind : t) (n : t) : {u : unit | Plain.first_shape kind n === (if kind = 7Z || kind = 10Z || kind = 12Z then -1Z else if kind = 2Z || kind = 4Z then 1Z else if kind = 3Z then 2Z else if kind = 9Z then 3Z else if kind = 8Z then 11Z else 1Z + n)} = Plain.first_shape_def kind n
let (second_shape_is @ total) (kind : t) : {u : unit | Plain.second_shape kind === (if kind = 4Z || kind = 9Z then 2Z else if kind = 3Z then 4Z else 1Z)} = Plain.second_shape_def kind
let (has_second_is @ total) (kind : t) : {u : unit | Plain.has_second kind === (not (kind = 2Z || kind = 10Z || kind = 11Z || kind = 12Z))} = Plain.has_second_def kind
let (first_layer_is @ total) (l : t option list) : {u : unit | Plain.first_layer l === (6Z + Plain.number_at l 4Z + (if Plain.number_at l 0Z = 11Z then Plain.number_at l 5Z else 0Z))} = Plain.first_layer_def l
let (second_layer_is @ total) (l : t option list) : {u : unit | Plain.second_layer l === (Plain.behind_layer l (Plain.first_layer l) (Plain.first_shape (Plain.number_at l 0Z) (Plain.number_at l 5Z)))} = Plain.second_layer_def l
let (is_watershed_line_is @ total) (l : t option list) : {u : unit | Plain.is_watershed_line l === (let kind = Plain.number_at l 0Z in let v (i : t) = Plain.number_at l i in
      6Z <= Plain.amount l && not (Plain.odd_at l 0Z || Plain.odd_at l 4Z || Plain.odd_at l 5Z)
      && (kind = 2Z || kind = 3Z || kind = 4Z || (6Z <= kind && kind <= 12Z))
      && (v 1Z = 0Z || not (kind = 2Z || kind = 10Z || kind = 12Z)) && (v 2Z = 0Z || kind = 3Z || kind = 8Z || kind = 11Z)
      && 1Z <= v 4Z && 0Z <= v 5Z && (v 5Z = 0Z || kind = 6Z || kind = 11Z)
      && (if Plain.has_second kind then Plain.behind_layer l (Plain.second_layer l) (Plain.second_shape kind) else Plain.second_layer l) = Plain.amount l)} = Plain.is_watershed_line_def l
let (pairs_fine_is @ total) (l : t option list) (i : t) : {u : unit | Plain.pairs_fine l i === (Plain.amount l <= i || ((Plain.number_at l i = 0Z || Plain.number_at l i = 1Z) && Plain.pairs_fine l (i + 2Z)))} = Plain.pairs_fine_def l i
let (is_question_is @ total) (l : t option list) : {u : unit | Plain.is_question l === (let kind = Plain.number_at l 0Z in let v (i : t) = Plain.number_at l i in let n = Plain.amount l in
      if kind = 5Z then 3Z <= n && not (Plain.odd_at l 2Z) && n = 3Z + v 2Z
      else if kind = 51Z then n = 2Z
      else if kind = 21Z then
      2Z <= n && not (Plain.odd_at l 1Z) && 0Z <= v 1Z && 3Z + v 1Z <= n && not (Plain.odd_at l (2Z + v 1Z)) && n = 3Z + v 1Z + 2Z * v (2Z + v 1Z) && Plain.pairs_fine l (3Z + v 1Z)
      else if kind = 22Z then 4Z <= n && not (Plain.odd_at l 3Z) && n = 4Z + v 3Z && (v 1Z = 1Z || (v 1Z = 0Z && v 2Z = 0Z))
      else Plain.is_watershed_line l)} = Plain.is_question_def l
let (bad_first_is @ total) (kind : t) (a : t) : {u : unit | Plain.bad_first kind a === (if kind = 2Z || kind = 10Z || kind = 12Z then false else if kind = 4Z then a <= -1Z || 101Z <= a else Plain.outside 0Z a 1Z)} = Plain.bad_first_def kind a
let (bad_second_is @ total) (kind : t) (b : t) : {u : unit | Plain.bad_second kind b === ((kind = 3Z && Plain.outside 0Z b 100_000_000_000_000Z) || (kind = 8Z && Plain.outside 0Z b 1_000_000_000Z) || (kind = 11Z && (b <= 1999Z || 2101Z <= b)))} = Plain.bad_second_def kind b
let (some_outside_is @ total) (l : t option list) (i : t) (stop : t) (low : t) (high : t) : {u : unit | Plain.some_outside l i stop low high === (i < stop && (Plain.outside low (Plain.number_at l i) high || Plain.some_outside l (i + 1Z) stop low high))} = Plain.some_outside_def l i stop low high
let (some_gone_is @ total) (l : t option list) (i : t) (stop : t) : {u : unit | Plain.some_gone l i stop === (i < stop && (Plain.number_at l i = Plain.gone () || Plain.some_gone l (i + 1Z) stop))} = Plain.some_gone_def l i stop
let (some_long_is @ total) (l : t option list) (p : t) (f : t) (m : t) (most : t) : {u : unit | Plain.some_long l p f m most === (0Z < m && (most < Plain.number_at l (p + 1Z) || Plain.some_long l (Plain.behind_line l p f) f (m - 1Z) most))} = Plain.some_long_def l p f m most
let (too_large_is @ total) (l : t option list) (p : t) (f : t) (most : t) : {u : unit | Plain.too_large l p f most === (Plain.number_at l p <> 0Z && (10_000_001Z <= Plain.number_at l (p + 1Z) || (f < 0Z && Plain.some_long l (p + 2Z) f (Plain.number_at l (p + 1Z)) most)))} = Plain.too_large_def l p f most
let (stands_in_is @ total) (l : t option list) (y : t) (i : t) (stop : t) : {u : unit | Plain.stands_in l y i stop === (i < stop && ((not (Plain.odd_at l i) && Plain.number_at l i = y) || Plain.stands_in l y (i + 1Z) stop))} = Plain.stands_in_def l y i stop
let (some_twice_is @ total) (l : t option list) (i : t) (stop : t) : {u : unit | Plain.some_twice l i stop === (i < stop && ((not (Plain.odd_at l i) && Plain.stands_in l (Plain.number_at l i) (i + 1Z) stop) || Plain.some_twice l (i + 1Z) stop))} = Plain.some_twice_def l i stop
let (highest_is @ total) (kind : t) (is_second : bool) (j : t) : {u : unit | Plain.highest kind is_second j === (if kind = 3Z || kind = 4Z || kind = 6Z || kind = 9Z then 100_000_000_000_000Z
      else if kind = 8Z then (if is_second then 100_000_000_000_000Z else 1_000_000_000Z)
      else if kind = 10Z then 10_000_000_000Z
      else if kind = 11Z then (if j < 1Z then 10_000_000_000Z else 100_000_000_000_000Z)
      else if kind = 7Z && is_second then 1_000_000_000Z
      else -1Z)} = Plain.highest_def kind is_second j
let (bad_value_is @ total) (l : t option list) (i : t) (high : t) : {u : unit | Plain.bad_value l i high === (Plain.odd_at l i || (Plain.number_at l i <> Plain.gone () && 0Z <= high && Plain.outside 0Z (Plain.number_at l i) high))} = Plain.bad_value_def l i high
let (some_bad_is @ total) (l : t option list) (i : t) (stop : t) (kind : t) (is_second : bool) (j : t) : {u : unit | Plain.some_bad l i stop kind is_second j === (i < stop && (Plain.bad_value l i (Plain.highest kind is_second j) || Plain.some_bad l (i + 1Z) stop kind is_second (j + 1Z)))} = Plain.some_bad_def l i stop kind is_second j
let (some_bad_entry_is @ total) (l : t option list) (i : t) (stop : t) (high : t) : {u : unit | Plain.some_bad_entry l i stop high === (i < stop && (Plain.bad_value l i high || Plain.some_bad_entry l (i + 1Z) stop high))} = Plain.some_bad_entry_def l i stop high
let (some_bad_line_is @ total) (l : t option list) (p : t) (f : t) (m : t) (kind : t) (is_second : bool) : {u : unit | Plain.some_bad_line l p f m kind is_second === (0Z < m
      && (Plain.number_at l p <= 0Z
      || (if f < 0Z then Plain.some_bad_entry l (p + 2Z) (Plain.behind_line l p f) (Plain.highest kind is_second 0Z) else Plain.some_bad l (p + 1Z) (Plain.behind_line l p f) kind is_second 0Z)
      || Plain.some_bad_line l (Plain.behind_line l p f) f (m - 1Z) kind is_second))} = Plain.some_bad_line_def l p f m kind is_second
let (bad_layer_is @ total) (l : t option list) (p : t) (f : t) (kind : t) (is_second : bool) : {u : unit | Plain.bad_layer l p f kind is_second === (Plain.number_at l p <> 0Z && Plain.some_bad_line l (p + 2Z) f (Plain.number_at l (p + 1Z)) kind is_second)} = Plain.bad_layer_def l p f kind is_second
let (some_odd_word_is @ total) (l : t option list) (i : t) (stop : t) : {u : unit | Plain.some_odd_word l i stop === (i < stop && (Plain.odd_at l i || Plain.some_odd_word l (i + 1Z) stop))} = Plain.some_odd_word_def l i stop
let (wrong_is @ total) (l : t option list) (why : t) : {u : unit | Plain.wrong l why === (let kind = Plain.number_at l 0Z in let v (i : t) = Plain.number_at l i in let n = Plain.amount l in
      if kind = 5Z then (if why = 11Z then Plain.outside 1Z (v 1Z) 4Z else why = 13Z && Plain.some_odd_word l 3Z n)
      else if kind = 51Z then why = 13Z && Plain.odd_at l 1Z
      else if kind = 21Z then (if why = 11Z then Plain.some_gone l 2Z (2Z + v 1Z) else why = 13Z && Plain.some_odd_word l (3Z + v 1Z) n)
      else if kind = 22Z then
      (if why = 11Z then v 1Z = 1Z && v 2Z = Plain.gone () else if why = 13Z then Plain.some_odd_word l 4Z n else why = 14Z && v 1Z = 1Z && not (Plain.some_odd_word l 4Z n) && Plain.stands_in l (v 2Z) 4Z n)
      else
      let one = Plain.first_layer l in let two = Plain.second_layer l in let f = Plain.first_shape kind (v 5Z) in let g = Plain.second_shape kind in
      let most = if kind = 12Z then 60Z else 1_000Z in
      if why = 11Z then Plain.bad_first kind (v 1Z) || Plain.bad_second kind (v 2Z) || Plain.some_outside l 6Z (6Z + v 4Z) 1Z (v 3Z)
      else if why = 12Z then
      100_001Z <= v 3Z || 101Z <= v 5Z || Plain.too_large l one f most || (Plain.has_second kind && Plain.too_large l two g most) || (kind = 11Z && Plain.some_twice l (6Z + v 4Z) one)
      else why = 13Z && ((kind = 11Z && Plain.some_outside l (6Z + v 4Z) one 2000Z 2100Z) || Plain.bad_layer l one f kind false || (Plain.has_second kind && Plain.bad_layer l two g kind true)))} = Plain.wrong_def l why
let (none_holds_is @ total) (l : t option list) (from : t) (last : t) : {u : unit | Plain.none_holds l from last === (last < from || (not (Plain.wrong l from) && Plain.none_holds l (from + 1Z) last))} = Plain.none_holds_def l from last
let (is_refused_is @ total) (l : t option list) (why : t) : {u : unit | Plain.is_refused l why === (11Z <= why && why <= 14Z && Plain.wrong l why && Plain.none_holds l 11Z (why - 1Z))} = Plain.is_refused_def l why
let (is_accepted_is @ total) (l : t option list) : {u : unit | Plain.is_accepted l === (Plain.none_holds l 11Z 14Z)} = Plain.is_accepted_def l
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
let (first_why_is @ total) (v : Plain.view) (j : t) (stop : t) : {u : unit | Plain.first_why v j stop === (if stop <= j then 0Z else if Plain.why v j <> 0Z then Plain.why v j else Plain.first_why v (j + 1Z) stop)} = Plain.first_why_def v j stop
let (or_else_is @ total) (r : t) (s : t) : {u : unit | Plain.or_else r s === (if r = 0Z then s else r)} = ()
let (known_count_is @ total) (v : Plain.view) (j : t) (stop : t) : {u : unit | Plain.known_count v j stop === (if stop <= j then 0Z else Plain.known_count v (j + 1Z) stop + (if Plain.why v j = 0Z then 1Z else 0Z))} = Plain.known_count_def v j stop
let (known_total_is @ total) (v : Plain.view) (j : t) (stop : t) : {u : unit | Plain.known_total v j stop === (if stop <= j then 0Z else Plain.known_total v (j + 1Z) stop + (if Plain.why v j = 0Z then Plain.seen v j else 0Z))} = Plain.known_total_def v j stop
let (why_years_is @ total) (v : Plain.view) (gaps : t) (j : t) (stop : t) : {u : unit | Plain.why_years v gaps j stop === (if stop <= j then 5Z else if gaps = 1Z && 1Z <= Plain.known_count v j stop then 0Z else Plain.first_why v j stop)} = Plain.why_years_def v gaps j stop
let (is_figure_is @ total) (a : t list) (o : t) (reason : t) (v : t) : {u : unit | Plain.is_figure a o reason v === (Plain.out a (o + 1Z) = reason && Plain.out a o = (if reason = 0Z then v else Plain.gone ()))} = Plain.is_figure_def a o reason v
let (is_nearest_is @ total) (p : t) (q : t) (r : t) : {u : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (is_quotient_is @ total) (a : t list) (o : t) (reason : t) (p : t) (q : t) : {u : unit | Plain.is_quotient a o reason p q === (Plain.out a (o + 1Z) = reason && (if reason = 0Z then Plain.is_nearest p q (Plain.out a o) else Plain.out a o = Plain.gone ()))} = Plain.is_quotient_def a o reason p q
let (worse_says_is @ total) (l : t option list) (x : Plain.view) (y : Plain.view) (a : t list) (o : t) : {u : unit | Plain.worse_says l x y a o === (let lost = Plain.seen x 0Z + Plain.seen x 1Z in let fewer = Plain.seen y 0Z + Plain.seen y 1Z + Plain.seen y 2Z in let is_less = Plain.number_at l 1Z = 1Z in let limit = Plain.number_at l 2Z in
      Plain.is_figure a o (Plain.or_else (Plain.first_why x 0Z 2Z) (Plain.first_why y 0Z 3Z)) (fewer + lost)
      && Plain.is_figure a (o + 2Z) (Plain.or_else (Plain.first_why x 0Z 2Z) (if is_less then Plain.first_why y 0Z 3Z else Plain.why y 3Z))
      (if lost <= limit || (if is_less then fewer else Plain.seen y 3Z) <= limit then 0Z else 1Z))} = Plain.worse_says_def l x y a o
let (trees_say_is @ total) (l : t option list) (x : Plain.view) (y : Plain.view) (a : t list) (o : t) : {u : unit | Plain.trees_say l x y a o === (Plain.is_figure a o (Plain.why x 0Z) (Plain.seen x 0Z) && Plain.is_figure a (o + 2Z) (Plain.why y 0Z) (Plain.seen y 0Z) && Plain.is_figure a (o + 4Z) (Plain.why y 1Z) (Plain.seen y 1Z)
      && Plain.is_quotient a (o + 6Z) (Plain.why y 0Z) (Plain.number_at l 1Z * Plain.seen y 0Z) 100Z)} = Plain.trees_say_def l x y a o
let (shares_say_is @ total) (l : t option list) (x : Plain.view) (y : Plain.view) (a : t list) (o : t) : {u : unit | Plain.shares_say l x y a o === (let n = Plain.number_at l 5Z in let area = Plain.seen x 0Z in let k = Plain.known_count x 1Z (n + 1Z) in
      Plain.is_quotient a o (if Plain.why x 0Z <> 0Z then Plain.why x 0Z else if area = 0Z then 5Z else Plain.why_years x (Plain.number_at l 1Z) 1Z (n + 1Z)) (10_000Z * Plain.known_total x 1Z (n + 1Z)) (k * area)
      && Plain.out a (o + 2Z) = k && Plain.out a (o + 3Z) = n
      && Plain.is_quotient a (o + 4Z) (Plain.or_else (Plain.why x 0Z) (Plain.or_else (Plain.why y 0Z) (if area = 0Z then 5Z else 0Z))) (10_000Z * Plain.seen y 0Z) area)} = Plain.shares_say_def l x y a o
let (comes_again_is @ total) (l : t option list) (y : t) (i : t) (stop : t) : {u : unit | Plain.comes_again l y i stop === (i < stop && (Plain.number_at l i = y || Plain.comes_again l y (i + 1Z) stop))} = Plain.comes_again_def l y i stop
let (last_ones_is @ total) (l : t option list) (w : t) (i : t) (stop : t) : {u : unit | Plain.last_ones l w i stop === (if stop <= i then 0Z else Plain.last_ones l w (i + 1Z) stop + (if Plain.number_at l i = w || Plain.comes_again l (Plain.number_at l i) (i + 1Z) stop then 0Z else 1Z))} = Plain.last_ones_def l w i stop
let (first_entry_is @ total) (x : Plain.view) : {u : unit | Plain.first_entry x === (Plain.home x + 2Z)} = Plain.first_entry_def x
let (end_entry_is @ total) (x : Plain.view) : {u : unit | Plain.end_entry x === (Plain.home x + 2Z + Plain.seen x 0Z)} = Plain.end_entry_def x
let (why_list_is @ total) (x : Plain.view) : {u : unit | Plain.why_list x === (Plain.or_else (Plain.why x 0Z) (if Plain.some_gone x.l (Plain.first_entry x) (Plain.end_entry x) then 4Z else 0Z))} = Plain.why_list_def x
let (upstream_says_is @ total) (l : t option list) (x : Plain.view) (y : Plain.view) (a : t list) (o : t) : {u : unit | Plain.upstream_says l x y a o === (Plain.is_figure a o (Plain.why_list x) (Plain.last_ones l x.key (Plain.first_entry x) (Plain.end_entry x))
      && (if Plain.number_at l 1Z = 1Z && Plain.why y 0Z = 4Z then Plain.is_figure a (o + 2Z) 0Z 0Z else Plain.is_figure a (o + 2Z) (Plain.why y 0Z) (Plain.seen y 0Z)))} = Plain.upstream_says_def l x y a o
let (some_fall_is @ total) (x : Plain.view) (i : t) : {u : unit | Plain.some_fall x i === (i <= 10Z && (Plain.seen x i < Plain.seen x (i - 1Z) || Plain.some_fall x (i + 1Z)))} = Plain.some_fall_def x i
let (last_low_is @ total) (x : Plain.view) (edge : t) (t : t) (i : t) : {u : unit | Plain.last_low x edge t i === (if i <= 0Z then 0Z else let v = Plain.seen x (i - 1Z) in if v < t || (v = t && edge = 0Z) then i else Plain.last_low x edge t (i - 1Z))} = Plain.last_low_def x edge t i
let (stair_is @ total) (i : t) : {u : unit | Plain.stair i === (if i = 0Z then 0Z else if i = 1Z then 5Z else if i = 11Z then 95Z else if i = 12Z then 100Z else 10Z * (i - 1Z))} = Plain.stair_def i
let (nutrient_says_is @ total) (l : t option list) (x : Plain.view) (y : Plain.view) (a : t list) (o : t) : {u : unit | Plain.nutrient_says l x y a o === (let t = Plain.number_at l 2Z in let i = Plain.last_low x (Plain.number_at l 1Z) t 11Z in
      let below = Plain.seen x (i - 1Z) in let above = Plain.seen x i in
      let missing = Plain.first_why x 0Z 11Z in let falls = if Plain.some_fall x 1Z then 5Z else 0Z in
      let reason = Plain.or_else missing falls in
      let whole = if i = 0Z || i = 11Z then 1Z else above - below in
      let parts = if i = 0Z then 0Z else if i = 11Z then 100Z else Plain.stair i * (above - t) + Plain.stair (i + 1Z) * (t - below) in
      Plain.is_quotient a o reason (100Z * parts) whole && Plain.is_figure a (o + 2Z) reason (Plain.stair i) && Plain.is_figure a (o + 4Z) reason (Plain.stair (i + 1Z))
      && Plain.is_quotient a (o + 6Z) (Plain.or_else missing (Plain.or_else (Plain.why y 0Z) falls)) (parts * Plain.seen y 0Z) (100Z * whole))} = Plain.nutrient_says_def l x y a o
let (loss_says_is @ total) (l : t option list) (x : Plain.view) (y : Plain.view) (a : t list) (o : t) : {u : unit | Plain.loss_says l x y a o === (let k = Plain.known_count x 0Z 3Z in let all = Plain.known_total x 0Z 3Z in let reason = Plain.why_years x (Plain.number_at l 1Z) 0Z 3Z in
      let nothing = if all = 0Z then 5Z else 0Z in
      Plain.is_quotient a o reason all k && Plain.out a (o + 2Z) = k && Plain.out a (o + 3Z) = 3Z
      && Plain.is_quotient a (o + 4Z) (Plain.or_else reason (Plain.or_else (Plain.why y 0Z) nothing)) (10_000Z * (k * Plain.seen y 0Z)) all
      && Plain.is_quotient a (o + 6Z) (Plain.or_else reason (Plain.or_else (Plain.why y 1Z) nothing)) (10_000Z * (k * Plain.seen y 1Z)) all)} = Plain.loss_says_def l x y a o
let (added_is @ total) (l : t option list) (i : t) (stop : t) : {u : unit | Plain.added l i stop === (if stop <= i then 0Z else Plain.added l (i + 1Z) stop + Plain.number_at l i)} = Plain.added_def l i stop
let (streams_say_is @ total) (l : t option list) (x : Plain.view) (a : t list) (o : t) : {u : unit | Plain.streams_say l x a o === (Plain.is_figure a o (Plain.why_list x) (Plain.added l (Plain.first_entry x) (Plain.end_entry x)))} = Plain.streams_say_def l x a o
let (turn_of_is @ total) (l : t option list) (y : t) (i : t) (n : t) : {u : unit | Plain.turn_of l y i n === (if n <= i then -1Z else if Plain.number_at l (6Z + Plain.number_at l 4Z + i) = y then i else Plain.turn_of l y (i + 1Z) n)} = Plain.turn_of_def l y i n
let (has_area_is @ total) (l : t option list) (x : Plain.view) (y : t) : {u : unit | Plain.has_area l x y === (let i = Plain.turn_of l y 0Z (Plain.number_at l 5Z) in 0Z <= i && Plain.why x (i + 1Z) = 0Z)} = Plain.has_area_def l x y
let (year_back_is @ total) (l : t option list) (x : Plain.view) (y : t) (low : t) : {u : unit | Plain.year_back l x y low === (if y < low then 0Z else if Plain.has_area l x y then y else Plain.year_back l x (y - 1Z) low)} = Plain.year_back_def l x y low
let (ever_says_is @ total) (l : t option list) (x : Plain.view) (a : t list) (o : t) : {u : unit | Plain.ever_says l x a o === (let e = Plain.number_at l 2Z in let y = Plain.year_back l x e (if Plain.number_at l 1Z = 1Z then 2000Z else e) in
      if y = 0Z then Plain.is_figure a o (Plain.why x 0Z) (10_000Z * Plain.seen x 0Z) && Plain.out a (o + 2Z) = (if Plain.why x 0Z = 0Z then 0Z else Plain.gone ())
      else Plain.is_figure a o 0Z (Plain.seen x (Plain.turn_of l y 0Z (Plain.number_at l 5Z) + 1Z)) && Plain.out a (o + 2Z) = y)} = Plain.ever_says_def l x a o
let (within_is @ total) (l : t option list) (i : t) (stop : t) (low : t) (high : t) : {u : unit | Plain.within l i stop low high === (if stop <= i then 0Z else Plain.within l (i + 1Z) stop low high + (if Plain.outside low (Plain.number_at l i) high then 0Z else 1Z))} = Plain.within_def l i stop low high
let (weeks_say_is @ total) (l : t option list) (x : Plain.view) (a : t list) (o : t) : {u : unit | Plain.weeks_say l x a o === (let i = Plain.first_entry x in let stop = Plain.end_entry x in let reason = Plain.or_else (Plain.why x 0Z) (if stop <= i then 5Z else 0Z) in
      Plain.is_figure a o reason (Plain.within l i stop 0Z 0Z) && Plain.is_figure a (o + 2Z) reason (Plain.within l i stop 1Z 1Z) && Plain.is_figure a (o + 4Z) reason (Plain.within l i stop 2Z 2Z)
      && Plain.is_figure a (o + 6Z) reason (Plain.within l i stop 3Z 3Z) && Plain.is_figure a (o + 8Z) reason (stop - i - Plain.within l i stop 0Z 3Z))} = Plain.weeks_say_def l x a o
let (block_is @ total) (kind : t) : {u : unit | Plain.block kind === (if kind = 2Z || kind = 10Z then 2Z else if kind = 11Z then 3Z else if kind = 3Z || kind = 7Z then 4Z else if kind = 6Z then 6Z else if kind = 12Z then 10Z else 8Z)} = Plain.block_def kind
let (block_says_is @ total) (l : t option list) (w : t) (a : t list) (o : t) : {u : unit | Plain.block_says l w a o === (let kind = Plain.number_at l 0Z in
      let x = { Plain.l; p = Plain.first_layer l; f = Plain.first_shape kind (Plain.number_at l 5Z); key = w } in let y = { Plain.l; p = Plain.second_layer l; f = Plain.second_shape kind; key = w } in
      if kind = 2Z then Plain.is_figure a o (Plain.why x 0Z) (Plain.seen x 0Z)
      else if kind = 3Z then Plain.worse_says l x y a o
      else if kind = 4Z then Plain.trees_say l x y a o
      else if kind = 6Z then Plain.shares_say l x y a o
      else if kind = 7Z then Plain.upstream_says l x y a o
      else if kind = 8Z then Plain.nutrient_says l x y a o
      else if kind = 9Z then Plain.loss_says l x y a o
      else if kind = 10Z then Plain.streams_say l x a o
      else if kind = 11Z then Plain.ever_says l x a o
      else Plain.weeks_say l x a o)} = Plain.block_says_def l w a o
let (blocks_say_is @ total) (l : t option list) (i : t) (a : t list) (o : t) : {u : unit | Plain.blocks_say l i a o === (if Plain.number_at l 4Z <= i then Plain.size a = o else Plain.block_says l (Plain.number_at l (6Z + i)) a o && Plain.blocks_say l (i + 1Z) a (o + Plain.block (Plain.number_at l 0Z)))} = Plain.blocks_say_def l i a o
let (reads_say_is @ total) (l : t option list) (i : t) (a : t list) (o : t) : {u : unit | Plain.reads_say l i a o === (if Plain.amount l <= i then Plain.size a = o
      else
      let x = Plain.number_at l (i + 1Z) in
      Plain.out a o = (if Plain.number_at l i = 0Z || Plain.stands_in l x 2Z (2Z + Plain.number_at l 1Z) then Plain.gone () else x) && Plain.reads_say l (i + 2Z) a (o + 1Z))} = Plain.reads_say_def l i a o
let (writes_say_is @ total) (l : t option list) (i : t) (a : t list) (o : t) : {u : unit | Plain.writes_say l i a o === (if Plain.amount l <= i then Plain.size a = o
      else
      let x = Plain.number_at l i in
      (if x <> Plain.gone () then Plain.out a o = 1Z && Plain.out a (o + 1Z) = x else Plain.out a o = Plain.number_at l 1Z && Plain.out a (o + 1Z) = Plain.number_at l 2Z) && Plain.writes_say l (i + 1Z) a (o + 2Z))} = Plain.writes_say_def l i a o
(* Names_plain: section 5. *)
let (small_is @ total) (n : t) : {u : unit | Names_plain.small n === (96Z + n)} = ()
let (capital_is @ total) (l : t list) : {u : unit | Names_plain.capital l === (match l with [] -> [] | c :: rest -> c - 32Z :: rest)} = Names_plain.capital_def l
let (accessed_is @ total) (rest : t list) : {u : unit | Names_plain.accessed_ rest === (Names_plain.small 1Z :: Names_plain.small 3Z :: Names_plain.small 3Z :: Names_plain.small 5Z :: Names_plain.small 19Z :: Names_plain.small 19Z :: Names_plain.small 5Z :: Names_plain.small 4Z :: rest)} = Names_plain.accessed__def rest
let (alluvial_is @ total) (rest : t list) : {u : unit | Names_plain.alluvial_ rest === (Names_plain.small 1Z :: Names_plain.small 12Z :: Names_plain.small 12Z :: Names_plain.small 21Z :: Names_plain.small 22Z :: Names_plain.small 9Z :: Names_plain.small 1Z :: Names_plain.small 12Z :: rest)} = Names_plain.alluvial__def rest
let (alluvium_is @ total) (rest : t list) : {u : unit | Names_plain.alluvium_ rest === (Names_plain.small 1Z :: Names_plain.small 12Z :: Names_plain.small 12Z :: Names_plain.small 21Z :: Names_plain.small 22Z :: Names_plain.small 9Z :: Names_plain.small 21Z :: Names_plain.small 13Z :: rest)} = Names_plain.alluvium__def rest
let (and_is @ total) (rest : t list) : {u : unit | Names_plain.and_ rest === (Names_plain.small 1Z :: Names_plain.small 14Z :: Names_plain.small 4Z :: rest)} = Names_plain.and__def rest
let (assessed_is @ total) (rest : t list) : {u : unit | Names_plain.assessed_ rest === (Names_plain.small 1Z :: Names_plain.small 19Z :: Names_plain.small 19Z :: Names_plain.small 5Z :: Names_plain.small 19Z :: Names_plain.small 19Z :: Names_plain.small 5Z :: Names_plain.small 4Z :: rest)} = Names_plain.assessed__def rest
let (broad_is @ total) (rest : t list) : {u : unit | Names_plain.broad_ rest === (Names_plain.small 2Z :: Names_plain.small 18Z :: Names_plain.small 15Z :: Names_plain.small 1Z :: Names_plain.small 4Z :: rest)} = Names_plain.broad__def rest
let (clay_is @ total) (rest : t list) : {u : unit | Names_plain.clay_ rest === (Names_plain.small 3Z :: Names_plain.small 12Z :: Names_plain.small 1Z :: Names_plain.small 25Z :: rest)} = Names_plain.clay__def rest
let (critical_is @ total) (rest : t list) : {u : unit | Names_plain.critical_ rest === (Names_plain.small 3Z :: Names_plain.small 18Z :: Names_plain.small 9Z :: Names_plain.small 20Z :: Names_plain.small 9Z :: Names_plain.small 3Z :: Names_plain.small 1Z :: Names_plain.small 12Z :: rest)} = Names_plain.critical__def rest
let (data_is @ total) (rest : t list) : {u : unit | Names_plain.data_ rest === (Names_plain.small 4Z :: Names_plain.small 1Z :: Names_plain.small 20Z :: Names_plain.small 1Z :: rest)} = Names_plain.data__def rest
let (drained_is @ total) (rest : t list) : {u : unit | Names_plain.drained_ rest === (Names_plain.small 4Z :: Names_plain.small 18Z :: Names_plain.small 1Z :: Names_plain.small 9Z :: Names_plain.small 14Z :: Names_plain.small 5Z :: Names_plain.small 4Z :: rest)} = Names_plain.drained__def rest
let (excessively_is @ total) (rest : t list) : {u : unit | Names_plain.excessively_ rest === (Names_plain.small 5Z :: Names_plain.small 24Z :: Names_plain.small 3Z :: Names_plain.small 5Z :: Names_plain.small 19Z :: Names_plain.small 19Z :: Names_plain.small 9Z :: Names_plain.small 22Z :: Names_plain.small 5Z :: Names_plain.small 12Z :: Names_plain.small 25Z :: rest)} = Names_plain.excessively__def rest
let (exploited_is @ total) (rest : t list) : {u : unit | Names_plain.exploited_ rest === (Names_plain.small 5Z :: Names_plain.small 24Z :: Names_plain.small 16Z :: Names_plain.small 12Z :: Names_plain.small 15Z :: Names_plain.small 9Z :: Names_plain.small 20Z :: Names_plain.small 5Z :: Names_plain.small 4Z :: rest)} = Names_plain.exploited__def rest
let (hard_is @ total) (rest : t list) : {u : unit | Names_plain.hard_ rest === (Names_plain.small 8Z :: Names_plain.small 1Z :: Names_plain.small 18Z :: Names_plain.small 4Z :: rest)} = Names_plain.hard__def rest
let (heavy_is @ total) (rest : t list) : {u : unit | Names_plain.heavy_ rest === (Names_plain.small 8Z :: Names_plain.small 5Z :: Names_plain.small 1Z :: Names_plain.small 22Z :: Names_plain.small 25Z :: rest)} = Names_plain.heavy__def rest
let (hills_is @ total) (rest : t list) : {u : unit | Names_plain.hills_ rest === (Names_plain.small 8Z :: Names_plain.small 9Z :: Names_plain.small 12Z :: Names_plain.small 12Z :: Names_plain.small 19Z :: rest)} = Names_plain.hills__def rest
let (hilly_is @ total) (rest : t list) : {u : unit | Names_plain.hilly_ rest === (Names_plain.small 8Z :: Names_plain.small 9Z :: Names_plain.small 12Z :: Names_plain.small 12Z :: Names_plain.small 25Z :: rest)} = Names_plain.hilly__def rest
let (imperfectly_is @ total) (rest : t list) : {u : unit | Names_plain.imperfectly_ rest === (Names_plain.small 9Z :: Names_plain.small 13Z :: Names_plain.small 16Z :: Names_plain.small 5Z :: Names_plain.small 18Z :: Names_plain.small 6Z :: Names_plain.small 5Z :: Names_plain.small 3Z :: Names_plain.small 20Z :: Names_plain.small 12Z :: Names_plain.small 25Z :: rest)} = Names_plain.imperfectly__def rest
let (loam_is @ total) (rest : t list) : {u : unit | Names_plain.loam_ rest === (Names_plain.small 12Z :: Names_plain.small 15Z :: Names_plain.small 1Z :: Names_plain.small 13Z :: rest)} = Names_plain.loam__def rest
let (loamy_is @ total) (rest : t list) : {u : unit | Names_plain.loamy_ rest === (Names_plain.small 12Z :: Names_plain.small 15Z :: Names_plain.small 1Z :: Names_plain.small 13Z :: Names_plain.small 25Z :: rest)} = Names_plain.loamy__def rest
let (moderately_is @ total) (rest : t list) : {u : unit | Names_plain.moderately_ rest === (Names_plain.small 13Z :: Names_plain.small 15Z :: Names_plain.small 4Z :: Names_plain.small 5Z :: Names_plain.small 18Z :: Names_plain.small 1Z :: Names_plain.small 20Z :: Names_plain.small 5Z :: Names_plain.small 12Z :: Names_plain.small 25Z :: rest)} = Names_plain.moderately__def rest
let (mostly_is @ total) (rest : t list) : {u : unit | Names_plain.mostly_ rest === (Names_plain.small 13Z :: Names_plain.small 15Z :: Names_plain.small 19Z :: Names_plain.small 20Z :: Names_plain.small 12Z :: Names_plain.small 25Z :: rest)} = Names_plain.mostly__def rest
let (no_is @ total) (rest : t list) : {u : unit | Names_plain.no_ rest === (Names_plain.small 14Z :: Names_plain.small 15Z :: rest)} = Names_plain.no__def rest
let (not_is @ total) (rest : t list) : {u : unit | Names_plain.not_ rest === (Names_plain.small 14Z :: Names_plain.small 15Z :: Names_plain.small 20Z :: rest)} = Names_plain.not__def rest
let (over_is @ total) (rest : t list) : {u : unit | Names_plain.over_ rest === (Names_plain.small 15Z :: Names_plain.small 22Z :: Names_plain.small 5Z :: Names_plain.small 18Z :: rest)} = Names_plain.over__def rest
let (plains_is @ total) (rest : t list) : {u : unit | Names_plain.plains_ rest === (Names_plain.small 16Z :: Names_plain.small 12Z :: Names_plain.small 1Z :: Names_plain.small 9Z :: Names_plain.small 14Z :: Names_plain.small 19Z :: rest)} = Names_plain.plains__def rest
let (poorly_is @ total) (rest : t list) : {u : unit | Names_plain.poorly_ rest === (Names_plain.small 16Z :: Names_plain.small 15Z :: Names_plain.small 15Z :: Names_plain.small 18Z :: Names_plain.small 12Z :: Names_plain.small 25Z :: rest)} = Names_plain.poorly__def rest
let (rock_is @ total) (rest : t list) : {u : unit | Names_plain.rock_ rest === (Names_plain.small 18Z :: Names_plain.small 15Z :: Names_plain.small 3Z :: Names_plain.small 11Z :: rest)} = Names_plain.rock__def rest
let (safe_is @ total) (rest : t list) : {u : unit | Names_plain.safe_ rest === (Names_plain.small 19Z :: Names_plain.small 1Z :: Names_plain.small 6Z :: Names_plain.small 5Z :: rest)} = Names_plain.safe__def rest
let (sand_is @ total) (rest : t list) : {u : unit | Names_plain.sand_ rest === (Names_plain.small 19Z :: Names_plain.small 1Z :: Names_plain.small 14Z :: Names_plain.small 4Z :: rest)} = Names_plain.sand__def rest
let (sandy_is @ total) (rest : t list) : {u : unit | Names_plain.sandy_ rest === (Names_plain.small 19Z :: Names_plain.small 1Z :: Names_plain.small 14Z :: Names_plain.small 4Z :: Names_plain.small 25Z :: rest)} = Names_plain.sandy__def rest
let (semi_is @ total) (rest : t list) : {u : unit | Names_plain.semi_ rest === (Names_plain.small 19Z :: Names_plain.small 5Z :: Names_plain.small 13Z :: Names_plain.small 9Z :: rest)} = Names_plain.semi__def rest
let (silt_is @ total) (rest : t list) : {u : unit | Names_plain.silt_ rest === (Names_plain.small 19Z :: Names_plain.small 9Z :: Names_plain.small 12Z :: Names_plain.small 20Z :: rest)} = Names_plain.silt__def rest
let (silty_is @ total) (rest : t list) : {u : unit | Names_plain.silty_ rest === (Names_plain.small 19Z :: Names_plain.small 9Z :: Names_plain.small 12Z :: Names_plain.small 20Z :: Names_plain.small 25Z :: rest)} = Names_plain.silty__def rest
let (slopes_is @ total) (rest : t list) : {u : unit | Names_plain.slopes_ rest === (Names_plain.small 19Z :: Names_plain.small 12Z :: Names_plain.small 15Z :: Names_plain.small 16Z :: Names_plain.small 5Z :: Names_plain.small 19Z :: rest)} = Names_plain.slopes__def rest
let (sloppy_is @ total) (rest : t list) : {u : unit | Names_plain.sloppy_ rest === (Names_plain.small 19Z :: Names_plain.small 12Z :: Names_plain.small 15Z :: Names_plain.small 16Z :: Names_plain.small 16Z :: Names_plain.small 25Z :: rest)} = Names_plain.sloppy__def rest
let (somewhat_is @ total) (rest : t list) : {u : unit | Names_plain.somewhat_ rest === (Names_plain.small 19Z :: Names_plain.small 15Z :: Names_plain.small 13Z :: Names_plain.small 5Z :: Names_plain.small 23Z :: Names_plain.small 8Z :: Names_plain.small 1Z :: Names_plain.small 20Z :: rest)} = Names_plain.somewhat__def rest
let (valleys_is @ total) (rest : t list) : {u : unit | Names_plain.valleys_ rest === (Names_plain.small 22Z :: Names_plain.small 1Z :: Names_plain.small 12Z :: Names_plain.small 12Z :: Names_plain.small 5Z :: Names_plain.small 25Z :: Names_plain.small 19Z :: rest)} = Names_plain.valleys__def rest
let (very_is @ total) (rest : t list) : {u : unit | Names_plain.very_ rest === (Names_plain.small 22Z :: Names_plain.small 5Z :: Names_plain.small 18Z :: Names_plain.small 25Z :: rest)} = Names_plain.very__def rest
let (well_is @ total) (rest : t list) : {u : unit | Names_plain.well_ rest === (Names_plain.small 23Z :: Names_plain.small 5Z :: Names_plain.small 12Z :: Names_plain.small 12Z :: rest)} = Names_plain.well__def rest
let (is_gap_is @ total) (c : t) : {u : unit | Names_plain.is_gap c === (c = 32Z || c = 45Z || c = 95Z || c = 13Z || (9Z <= c && c <= 10Z))} = Names_plain.is_gap_def c
let (is_sign_is @ total) (c : t) (d : t) : {u : unit | Names_plain.is_sign c d === (if 65Z <= c && c <= 90Z then c - 65Z = d - 97Z else c = d)} = Names_plain.is_sign_def c d
let (fits_is @ total) (l : t option list) (i : t) (stop : t) (name : t list) (state : t) : {u : unit | Names_plain.fits l i stop name state === (if stop <= i then (match name with [] -> true | _ -> false)
      else
      let c = Plain.number_at l i in
      if Names_plain.is_gap c then Names_plain.fits l (i + 1Z) stop name (if state = 0Z then 0Z else 2Z)
      else
      match name with
      | [] -> false
      | d :: rest -> if state = 2Z then (d = 32Z && (match rest with [] -> false | e :: rest -> Names_plain.is_sign c e && Names_plain.fits l (i + 1Z) stop rest 1Z)) else Names_plain.is_sign c d && Names_plain.fits l (i + 1Z) stop rest 1Z)} = Names_plain.fits_def l i stop name state
let (reads_as_is @ total) (l : t option list) (name : t list) : {u : unit | Names_plain.reads_as l name === (Names_plain.fits l 3Z (Plain.amount l) name 0Z)} = Names_plain.reads_as_def l name
let (aquifer_code_is @ total) (l : t option list) : {u : unit | Names_plain.aquifer_code l === (if Names_plain.reads_as l (Names_plain.hard_ (32Z :: Names_plain.rock_ [])) then 0Z
      else if Names_plain.reads_as l (Names_plain.alluvium_ []) || Names_plain.reads_as l (Names_plain.alluvial_ []) then 1Z
      else -1Z)} = Names_plain.aquifer_code_def l
let (groundwater_code_is @ total) (l : t option list) : {u : unit | Names_plain.groundwater_code l === (if Names_plain.reads_as l (Names_plain.safe_ []) then 0Z
      else if Names_plain.reads_as l (Names_plain.semi_ (32Z :: Names_plain.critical_ [])) then 1Z
      else if Names_plain.reads_as l (Names_plain.critical_ []) then 2Z
      else if Names_plain.reads_as l (Names_plain.over_ (32Z :: Names_plain.exploited_ [])) then 3Z
      else if Names_plain.reads_as l (Names_plain.not_ (32Z :: Names_plain.assessed_ [])) || Names_plain.reads_as l (Names_plain.not_ (32Z :: Names_plain.accessed_ [])) then 4Z
      else -1Z)} = Names_plain.groundwater_code_def l
let (drainage_code_is @ total) (l : t option list) : {u : unit | Names_plain.drainage_code l === (if Names_plain.reads_as l (Names_plain.excessively_ (32Z :: Names_plain.drained_ [])) || Names_plain.reads_as l (Names_plain.somewhat_ (32Z :: Names_plain.excessively_ (32Z :: Names_plain.drained_ []))) then 0Z
      else if Names_plain.reads_as l (Names_plain.well_ (32Z :: Names_plain.drained_ [])) || Names_plain.reads_as l (Names_plain.moderately_ (32Z :: Names_plain.well_ (32Z :: Names_plain.drained_ []))) then 1Z
      else if Names_plain.reads_as l (Names_plain.poorly_ (32Z :: Names_plain.drained_ [])) || Names_plain.reads_as l (Names_plain.very_ (32Z :: Names_plain.poorly_ (32Z :: Names_plain.drained_ []))) then 2Z
      else if Names_plain.reads_as l (Names_plain.imperfectly_ (32Z :: Names_plain.drained_ [])) then 3Z
      else -1Z)} = Names_plain.drainage_code_def l
let (texture_code_is @ total) (l : t option list) : {u : unit | Names_plain.texture_code l === (if Names_plain.reads_as l (Names_plain.sand_ []) || Names_plain.reads_as l (Names_plain.loamy_ (32Z :: Names_plain.sand_ [])) || Names_plain.reads_as l (Names_plain.sandy_ (32Z :: Names_plain.loam_ [])) then 0Z
      else if Names_plain.reads_as l (Names_plain.silt_ []) || Names_plain.reads_as l (Names_plain.silt_ (32Z :: Names_plain.loam_ [])) || Names_plain.reads_as l (Names_plain.loam_ []) then 1Z
      else if Names_plain.reads_as l (Names_plain.sandy_ (32Z :: Names_plain.clay_ (32Z :: Names_plain.loam_ []))) || Names_plain.reads_as l (Names_plain.silty_ (32Z :: Names_plain.clay_ (32Z :: Names_plain.loam_ []))) || Names_plain.reads_as l (Names_plain.clay_ (32Z :: Names_plain.loam_ [])) then 2Z
      else if Names_plain.reads_as l (Names_plain.clay_ (32Z :: 40Z :: Names_plain.heavy_ (41Z :: []))) || Names_plain.reads_as l (Names_plain.silty_ (32Z :: Names_plain.clay_ [])) || Names_plain.reads_as l (Names_plain.clay_ []) || Names_plain.reads_as l (Names_plain.sandy_ (32Z :: Names_plain.clay_ [])) then 3Z
      else -1Z)} = Names_plain.texture_code_def l
let (name_says_is @ total) (l : t option list) (a : t list) : {u : unit | Names_plain.name_says l a === (let table = Plain.number_at l 1Z in
      let code = if table = 1Z then Names_plain.aquifer_code l else if table = 2Z then Names_plain.groundwater_code l else if table = 3Z then Names_plain.drainage_code l else Names_plain.texture_code l in
      let reason = if Names_plain.reads_as l [] || Names_plain.reads_as l (Names_plain.no_ (32Z :: Names_plain.data_ [])) then 4Z else if code < 0Z then 6Z else 0Z in
      Plain.size a = 3Z && Plain.is_figure a 1Z reason code)} = Names_plain.name_says_def l a
let (landform_says_is @ total) (l : t option list) (a : t list) : {u : unit | Names_plain.landform_says l a === ((
      let code = Plain.number_at l 1Z in
      if code = 0Z then a === 0Z :: 0Z :: 22Z :: Names_plain.capital (Names_plain.broad_ (32Z :: Names_plain.capital (Names_plain.sloppy_ (32Z :: Names_plain.and_ (32Z :: Names_plain.capital (Names_plain.hilly_ []))))))
      else if code = 1Z then a === 0Z :: 0Z :: 13Z :: Names_plain.capital (Names_plain.mostly_ (32Z :: Names_plain.capital (Names_plain.plains_ [])))
      else if code = 2Z then a === 0Z :: 0Z :: 24Z :: Names_plain.capital (Names_plain.mostly_ (32Z :: Names_plain.capital (Names_plain.hills_ (32Z :: Names_plain.and_ (32Z :: Names_plain.capital (Names_plain.valleys_ []))))))
      else if code = 3Z then a === 0Z :: 0Z :: 23Z :: Names_plain.capital (Names_plain.broad_ (32Z :: Names_plain.capital (Names_plain.plains_ (32Z :: Names_plain.and_ (32Z :: Names_plain.capital (Names_plain.slopes_ []))))))
      else if code = Plain.gone () then a === [ 0Z; 4Z; Plain.gone () ]
      else a === [ 0Z; 6Z; Plain.gone () ]))} = Names_plain.landform_says_def l a
let (answer_says_is @ total) (l : t option list) (a : t list) : {u : unit | Names_plain.answer_says l a === ((
      let kind = Plain.number_at l 0Z in
      Plain.out a 0Z = 0Z
      && (if kind = 5Z then Names_plain.name_says l a else if kind = 51Z then Names_plain.landform_says l a else if kind = 21Z then Plain.reads_say l (3Z + Plain.number_at l 1Z) a 1Z
      else if kind = 22Z then Plain.writes_say l 4Z a 1Z else Plain.blocks_say l 0Z a 1Z)))} = Names_plain.answer_says_def l a
(* Whole_laws: a line and its answer, and all lines. *)
let (kept_is @ total) (l : t option list) : {u : unit | Whole_laws.kept l === (match l with [] -> [] | w :: later -> (match w with Some v -> v :: Whole_laws.kept later | None -> Whole_laws.kept later))} = Whole_laws.kept_def l
let (all_there_is @ total) (l : t option list) : {u : unit | Whole_laws.all_there l === (match l with [] -> true | w :: later -> (match w with Some _ -> Whole_laws.all_there later | None -> false))} = Whole_laws.all_there_def l
let (line_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) : {u : unit | Whole_laws.line_right t out === ((
      let l = Text_laws.said (Text_spec.cut t) in let a = Whole_laws.kept (Text_laws.said (Text_spec.cut (Text_laws.bare out))) in
      Text_laws.one_line out && Text_laws.neat 0 out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Whole_laws.all_there (Text_laws.said (Text_spec.cut (Text_laws.bare out)))
      && (if not (Plain.is_question l) then a === [ 2Z ] else if Plain.is_accepted l then Names_plain.answer_says l a else Plain.size a = 1Z && Plain.is_refused l (Plain.out a 0Z))))} = Whole_laws.line_right_def t out
let (all_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {u : unit | Whole_laws.all_right l out === ((
      match l, out with [], [] -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false))} = Whole_laws.all_right_def l out
let (all_says_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) (out : Text_spec.text list) : {u : unit | Whole_laws.all_says b l out === ((out === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l out))} = Whole_laws.all_says_def b l out
(* Cell_spec: sections 1 and 2 of the definition, which the laws on missing values speak of. *)
let (m_is @ total) (u : unit) : {u : unit | Cell_spec.m () === (-1_000_000_000_000Z)} = ()
let (nearest_is @ total) (a : t) (b : t) : {u : unit | Cell_spec.nearest a b === ((2Z * a + b) / (2Z * b))} = Cell_spec.nearest_def a b
let (one_if_is @ total) (b : bool) : {u : unit | Cell_spec.one_if b === (if b then 1Z else 0Z)} = Cell_spec.one_if_def b
let (length_is @ total) (l : t list) : {u : unit | Cell_spec.length l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.length rest)} = Cell_spec.length_def l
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
let (row_is @ total) (layer : Cell_spec.layer) (key : t) (j : t) (n : t) : {u : unit | Cell_spec.row layer key j n === (if j < n then Cell_spec.cell layer key j :: Cell_spec.row layer key (j + 1Z) n else [])} = Cell_spec.row_def layer key j n
let (at_is @ total) (l : Cell_spec.cell list) (j : t) : {u : unit | Cell_spec.at l j === (match l with [] -> Cell_spec.missing 4Z | c :: rest -> if j <= 0Z then c else Cell_spec.at rest (j - 1Z))} = Cell_spec.at_def l j
let (num_is @ total) (c : Cell_spec.cell) : {u : unit | Cell_spec.num c === (match c.value with Cell_spec.Num v -> v | Cell_spec.Blank | Cell_spec.Entries _ -> 0Z)} = Cell_spec.num_def c
let (entries_is @ total) (c : Cell_spec.cell) : {u : unit | Cell_spec.entries c === (match c.value with Cell_spec.Entries l -> l | Cell_spec.Blank | Cell_spec.Num _ -> [])} = Cell_spec.entries_def c
let (known_is @ total) (v : t) : {u : unit | Cell_spec.known v === ({ Cell_spec.v; reason = 0Z })} = Cell_spec.known_def v
let (none_is @ total) (reason : t) : {u : unit | Cell_spec.none reason === ({ Cell_spec.v = Cell_spec.m (); reason })} = Cell_spec.none_def reason
let (first_missing_is @ total) (l : Cell_spec.cell list) : {u : unit | Cell_spec.first_missing l === (match l with [] -> 0Z | c :: rest -> if c.why <> 0Z then c.why else Cell_spec.first_missing rest)} = Cell_spec.first_missing_def l
let (figure_is @ total) (cells : Cell_spec.cell list) (v : t) : {u : unit | Cell_spec.figure cells v === (let why = Cell_spec.first_missing cells in if why <> 0Z then Cell_spec.none why else Cell_spec.known v)} = Cell_spec.figure_def cells v
let (figure_if_is @ total) (cells : Cell_spec.cell list) (answer : bool) (v : t) : {u : unit | Cell_spec.figure_if cells answer v === (let why = Cell_spec.first_missing cells in if why <> 0Z then Cell_spec.none why else if answer then Cell_spec.known v else Cell_spec.none 5Z)} = Cell_spec.figure_if_def cells answer v
let (sum_is @ total) (l : Cell_spec.cell list) : {u : unit | Cell_spec.sum l === (match l with [] -> 0Z | c :: rest -> Cell_spec.num c + Cell_spec.sum rest)} = Cell_spec.sum_def l
let (places_is @ total) (l : Cell_spec.cell list) : {u : unit | Cell_spec.places l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.places rest)} = Cell_spec.places_def l
let (knowns_is @ total) (l : Cell_spec.cell list) : {u : unit | Cell_spec.knowns l === (match l with [] -> 0Z | c :: rest -> Cell_spec.one_if (c.why = 0Z) + Cell_spec.knowns rest)} = Cell_spec.knowns_def l
let (known_sum_is @ total) (l : Cell_spec.cell list) : {u : unit | Cell_spec.known_sum l === (match l with [] -> 0Z | c :: rest -> (if c.why = 0Z then Cell_spec.num c else 0Z) + Cell_spec.known_sum rest)} = Cell_spec.known_sum_def l
let (gap_reason_is @ total) (gaps : t) (l : Cell_spec.cell list) : {u : unit | Cell_spec.gap_reason gaps l === (if Cell_spec.places l = 0Z then 5Z else if gaps = 1Z then (if Cell_spec.knowns l = 0Z then Cell_spec.first_missing l else 0Z) else Cell_spec.first_missing l)} = Cell_spec.gap_reason_def gaps l
let (is_in_is @ total) (v : t) (l : t list) : {u : unit | Cell_spec.is_in v l === (match l with [] -> false | w :: rest -> v = w || Cell_spec.is_in v rest)} = Cell_spec.is_in_def v l
let (read_marks_is @ total) (marks : t list) (l : t list) : {u : unit | Cell_spec.read_marks marks l === (match l with [] -> [] | x :: rest -> (if Cell_spec.is_in x marks then Cell_spec.m () else x) :: Cell_spec.read_marks marks rest)} = Cell_spec.read_marks_def marks l
let (write_marks_is @ total) (marked : bool) (mark : t) (l : t list) : {u : unit | Cell_spec.write_marks marked mark l === (match l with
      | [] -> []
      | x :: rest -> if x <> Cell_spec.m () then 1Z :: x :: Cell_spec.write_marks marked mark rest else if marked then 1Z :: mark :: Cell_spec.write_marks marked mark rest else 0Z :: 0Z :: Cell_spec.write_marks marked mark rest)} = Cell_spec.write_marks_def marked mark l
let (all_up_of_row_is @ total) (l : Cell_spec.cell list) : {ok : unit | Row_laws.all_up l === (match l with [] -> true | c :: r -> 0Z <= Cell_spec.num c && Row_laws.all_up r)} = Row_laws.all_up_def l
(* Rule_spec: the figures of each section as the definition has them. *)
let (against_mean_is @ total) (gaps : t) (years : Cell_spec.cell list) (c : Cell_spec.cell) : {ok : unit | Rule_spec.against_mean gaps years c === (let gap = Cell_spec.gap_reason gaps years in let x = Cell_spec.known_sum years in if gap <> 0Z then Cell_spec.none gap else Cell_spec.figure_if [ c ] (x <> 0Z) (Cell_spec.nearest (10_000Z * Cell_spec.knowns years * Cell_spec.num c) x))} = Rule_spec.against_mean_def gaps years c
let (alone_is @ total) (c : Cell_spec.cell) : {ok : unit | Rule_spec.alone c === (Cell_spec.figure [ c ] (Cell_spec.num c))} = Rule_spec.alone_def c
let (cropped_share_is @ total) (area : Cell_spec.cell) (c : Cell_spec.cell) : {ok : unit | Rule_spec.cropped_share area c === (Cell_spec.figure_if [ area; c ] (Cell_spec.num area <> 0Z) (Cell_spec.nearest (10_000Z * Cell_spec.num c) (Cell_spec.num area)))} = Rule_spec.cropped_share_def area c
let (different_is @ total) (w : t) (l : t list) : {ok : unit | Rule_spec.different w l === (match l with [] -> 0Z | v :: rest -> Cell_spec.one_if (v <> w && not (Cell_spec.is_in v rest)) + Rule_spec.different w rest)} = Rule_spec.different_def w l
let (ever_cropped_is @ total) (latest : t) (e : t) (ys : t list) (one : Cell_spec.cell list) : {ok : unit | Rule_spec.ever_cropped latest e ys one === (let s = Cell_spec.at one 0Z in match Rule_spec.taken latest e ys (Rule_spec.years_of one) with | Rule_spec.Year (y, area) -> Rule_spec.put (Cell_spec.known area) [ y ] | Rule_spec.No_year -> Rule_spec.put (Cell_spec.figure [ s ] (10_000Z * Cell_spec.num s)) [ (if s.why = 0Z then 0Z else Cell_spec.m ()) ])} = Rule_spec.ever_cropped_def latest e ys one
let (falls_is @ total) (l : Cell_spec.cell list) : {ok : unit | Rule_spec.falls l === (match l with [] -> false | v :: rest -> (match rest with [] -> false | w :: _ -> Cell_spec.num w < Cell_spec.num v || Rule_spec.falls rest))} = Rule_spec.falls_def l
let (figures_is @ total) (kind : t) (a : t) (b : t) (ys : t list) (w : t) (one : Cell_spec.cell list) (two : Cell_spec.cell list) : {ok : unit | Rule_spec.figures kind a b ys w one two === (if kind = 2Z then (let c = Cell_spec.at one 0Z in Rule_spec.put (Rule_spec.alone c) []) else if kind = 3Z then Rule_spec.worse a b one two else if kind = 4Z then Rule_spec.trees a one two else if kind = 6Z then Rule_spec.shares a one two else if kind = 7Z then Rule_spec.water_and_fire a w one two else if kind = 8Z then Rule_spec.nutrient a b one two else if kind = 9Z then Rule_spec.tree_shares a one two else if kind = 10Z then Rule_spec.streams one else if kind = 11Z then Rule_spec.ever_cropped a b ys one else Rule_spec.weeks one)} = Rule_spec.figures_def kind a b ys w one two
let (fires_is @ total) (quiet : t) (c : Cell_spec.cell) : {ok : unit | Rule_spec.fires quiet c === (if quiet = 1Z && c.why = 4Z then Cell_spec.known 0Z else Rule_spec.alone c)} = Rule_spec.fires_def quiet c
let (is_low_is @ total) (edge : t) (t : t) (c : Cell_spec.cell) : {ok : unit | Rule_spec.is_low edge t c === (if edge = 1Z then Cell_spec.num c < t else Cell_spec.num c <= t)} = Rule_spec.is_low_def edge t c
let (labels_is @ total) (k : t) (l : t list) : {ok : unit | Rule_spec.labels k l === (match l with [] -> 0Z | v :: rest -> Cell_spec.one_if (v = k) + Rule_spec.labels k rest)} = Rule_spec.labels_def k l
let (low_yield_is @ total) (second : t) (limit : t) (one : Cell_spec.cell list) (two : Cell_spec.cell list) : {ok : unit | Rule_spec.low_yield second limit one two === (let fb = Cell_spec.at one 0Z in let fs = Cell_spec.at one 1Z in let other = if second = 1Z then [ Cell_spec.at two 0Z; Cell_spec.at two 1Z; Cell_spec.at two 2Z ] else [ Cell_spec.at two 3Z ] in Cell_spec.figure (fb :: fs :: other) (Cell_spec.one_if (Cell_spec.num fb + Cell_spec.num fs > limit && Cell_spec.sum other > limit)))} = Rule_spec.low_yield_def second limit one two
let (lows_is @ total) (edge : t) (t : t) (l : Cell_spec.cell list) : {ok : unit | Rule_spec.lows edge t l === (match l with [] -> 0Z | c :: rest -> Cell_spec.one_if (Rule_spec.is_low edge t c) + Rule_spec.lows edge t rest)} = Rule_spec.lows_def edge t l
let (mean_share_is @ total) (gaps : t) (area : Cell_spec.cell) (years : Cell_spec.cell list) : {ok : unit | Rule_spec.mean_share gaps area years === (let gap = Cell_spec.gap_reason gaps years in if area.why <> 0Z then Cell_spec.none area.why else if Cell_spec.num area = 0Z then Cell_spec.none 5Z else if gap <> 0Z then Cell_spec.none gap else Cell_spec.known (Cell_spec.nearest (10_000Z * Cell_spec.known_sum years) (Cell_spec.knowns years * Cell_spec.num area)))} = Rule_spec.mean_share_def gaps area years
let (mean_trees_is @ total) (gaps : t) (years : Cell_spec.cell list) : {ok : unit | Rule_spec.mean_trees gaps years === (let gap = Cell_spec.gap_reason gaps years in if gap <> 0Z then Cell_spec.none gap else Cell_spec.known (Cell_spec.nearest (Cell_spec.known_sum years) (Cell_spec.knowns years)))} = Rule_spec.mean_trees_def gaps years
let (nutrient_is @ total) (edge : t) (t : t) (one : Cell_spec.cell list) (two : Cell_spec.cell list) : {ok : unit | Rule_spec.nutrient edge t one two === (let x = Rule_spec.share_low edge t one in let j = Rule_spec.lows edge t one in let c = Cell_spec.at two 0Z in let rises = not (Rule_spec.falls one) in Rule_spec.put (Cell_spec.figure_if one rises (Cell_spec.nearest (100Z * x.up) x.down)) (Rule_spec.put (Cell_spec.figure_if one rises (Rule_spec.percent_of j)) (Rule_spec.put (Cell_spec.figure_if one rises (Rule_spec.percent_of (j + 1Z))) (Rule_spec.put (Cell_spec.figure_if (Rule_spec.with_last one c) rises (Cell_spec.nearest (x.up * Cell_spec.num c) (100Z * x.down))) []))))} = Rule_spec.nutrient_def edge t one two
let (other_labels_is @ total) (l : t list) : {ok : unit | Rule_spec.other_labels l === (match l with [] -> 0Z | v :: rest -> Cell_spec.one_if (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z) + Rule_spec.other_labels rest)} = Rule_spec.other_labels_def l
let (put_is @ total) (f : Cell_spec.figure) (rest : t list) : {ok : unit | Rule_spec.put f rest === (f.v :: f.reason :: rest)} = Rule_spec.put_def f rest
let (share_low_is @ total) (edge : t) (t : t) (l : Cell_spec.cell list) : {ok : unit | Rule_spec.share_low edge t l === (let j = Rule_spec.lows edge t l in if j = 0Z then { up = 0Z; down = 1Z } else if j = 11Z then { up = 100Z; down = 1Z } else let v = Cell_spec.num (Cell_spec.at l (j - 1Z)) in let next = Cell_spec.num (Cell_spec.at l j) in let p = Rule_spec.percent_of j in { up = p * (next - v) + (Rule_spec.percent_of (j + 1Z) - p) * (t - v); down = next - v })} = Rule_spec.share_low_def edge t l
let (shares_is @ total) (gaps : t) (one : Cell_spec.cell list) (two : Cell_spec.cell list) : {ok : unit | Rule_spec.shares gaps one two === (let area = Cell_spec.at one 0Z in let years = Rule_spec.years_of one in Rule_spec.put (Rule_spec.mean_share gaps area years) (Cell_spec.knowns years :: Cell_spec.places years :: Rule_spec.put (Rule_spec.cropped_share area (Cell_spec.at two 0Z)) []))} = Rule_spec.shares_def gaps one two
let (streams_is @ total) (one : Cell_spec.cell list) : {ok : unit | Rule_spec.streams one === (let c = Cell_spec.at one 0Z in Rule_spec.put (if c.why <> 0Z then Cell_spec.none c.why else if Cell_spec.is_in (Cell_spec.m ()) (Cell_spec.entries c) then Cell_spec.none 4Z else Cell_spec.known (Rule_spec.total (Cell_spec.entries c))) [])} = Rule_spec.streams_def one
let (taken_is @ total) (latest : t) (e : t) (ys : t list) (areas : Cell_spec.cell list) : {ok : unit | Rule_spec.taken latest e ys areas === (match ys, areas with | y :: ys, c :: areas -> let later = Rule_spec.taken latest e ys areas in if c.why = 0Z && (if latest = 1Z then y <= e else y = e) then (match later with Rule_spec.No_year -> Rule_spec.Year (y, Cell_spec.num c) | Rule_spec.Year (z, _) -> if z < y then Rule_spec.Year (y, Cell_spec.num c) else later) else later | _ -> Rule_spec.No_year)} = Rule_spec.taken_def latest e ys areas
let (total_is @ total) (l : t list) : {ok : unit | Rule_spec.total l === (match l with [] -> 0Z | v :: rest -> v + Rule_spec.total rest)} = Rule_spec.total_def l
let (tree_shares_is @ total) (gaps : t) (one : Cell_spec.cell list) (two : Cell_spec.cell list) : {ok : unit | Rule_spec.tree_shares gaps one two === (Rule_spec.put (Rule_spec.mean_trees gaps one) (Cell_spec.knowns one :: Cell_spec.places one :: Rule_spec.put (Rule_spec.against_mean gaps one (Cell_spec.at two 0Z)) (Rule_spec.put (Rule_spec.against_mean gaps one (Cell_spec.at two 1Z)) [])))} = Rule_spec.tree_shares_def gaps one two
let (trees_is @ total) (part : t) (one : Cell_spec.cell list) (two : Cell_spec.cell list) : {ok : unit | Rule_spec.trees part one two === (let down = Cell_spec.at two 0Z in Rule_spec.put (Rule_spec.alone (Cell_spec.at one 0Z)) (Rule_spec.put (Rule_spec.alone down) (Rule_spec.put (Rule_spec.alone (Cell_spec.at two 1Z)) (Rule_spec.put (Cell_spec.figure [ down ] (Cell_spec.nearest (part * Cell_spec.num down) 100Z)) []))))} = Rule_spec.trees_def part one two
let (upstream_is @ total) (w : t) (c : Cell_spec.cell) : {ok : unit | Rule_spec.upstream w c === (if c.why <> 0Z then Cell_spec.none c.why else if Cell_spec.is_in (Cell_spec.m ()) (Cell_spec.entries c) then Cell_spec.none 4Z else Cell_spec.known (Rule_spec.different w (Cell_spec.entries c)))} = Rule_spec.upstream_def w c
let (water_and_fire_is @ total) (quiet : t) (w : t) (one : Cell_spec.cell list) (two : Cell_spec.cell list) : {ok : unit | Rule_spec.water_and_fire quiet w one two === (Rule_spec.put (Rule_spec.upstream w (Cell_spec.at one 0Z)) (Rule_spec.put (Rule_spec.fires quiet (Cell_spec.at two 0Z)) []))} = Rule_spec.water_and_fire_def quiet w one two
let (weeks_is @ total) (one : Cell_spec.cell list) : {ok : unit | Rule_spec.weeks one === (let c = Cell_spec.at one 0Z in let l = Cell_spec.entries c in let is_season = match l with [] -> false | _ -> true in Rule_spec.put (Cell_spec.figure_if [ c ] is_season (Rule_spec.labels 0Z l)) (Rule_spec.put (Cell_spec.figure_if [ c ] is_season (Rule_spec.labels 1Z l)) (Rule_spec.put (Cell_spec.figure_if [ c ] is_season (Rule_spec.labels 2Z l)) (Rule_spec.put (Cell_spec.figure_if [ c ] is_season (Rule_spec.labels 3Z l)) (Rule_spec.put (Cell_spec.figure_if [ c ] is_season (Rule_spec.other_labels l)) [])))))} = Rule_spec.weeks_def one
let (with_last_is @ total) (l : Cell_spec.cell list) (c : Cell_spec.cell) : {ok : unit | Rule_spec.with_last l c === (match l with [] -> [ c ] | d :: rest -> d :: Rule_spec.with_last rest c)} = Rule_spec.with_last_def l c
let (worse_is @ total) (second : t) (limit : t) (one : Cell_spec.cell list) (two : Cell_spec.cell list) : {ok : unit | Rule_spec.worse second limit one two === (Rule_spec.put (Rule_spec.worse_area one two) (Rule_spec.put (Rule_spec.low_yield second limit one two) []))} = Rule_spec.worse_def second limit one two
let (worse_area_is @ total) (one : Cell_spec.cell list) (two : Cell_spec.cell list) : {ok : unit | Rule_spec.worse_area one two === (let l = [ Cell_spec.at one 0Z; Cell_spec.at one 1Z; Cell_spec.at two 0Z; Cell_spec.at two 1Z; Cell_spec.at two 2Z ] in Cell_spec.figure l (Cell_spec.sum l))} = Rule_spec.worse_area_def one two
let (years_of_is @ total) (one : Cell_spec.cell list) : {ok : unit | Rule_spec.years_of one === (match one with [] -> [] | _ :: years -> years)} = Rule_spec.years_of_def one
let (percent_of_is @ total) (j : t) : {ok : unit | Rule_spec.percent_of j === (if j <= 0Z then 0Z else if j = 1Z then 5Z else if j = 2Z then 10Z else if j = 3Z then 20Z else if j = 4Z then 30Z else if j = 5Z then 40Z else if j = 6Z then 50Z else if j = 7Z then 60Z else if j = 8Z then 70Z else if j = 9Z then 80Z else if j = 10Z then 90Z else if j = 11Z then 95Z else 100Z)} = Rule_spec.percent_of_def j
(* Names_spec: section 5 of the definition, with its names in numbers of characters. *)
let (aquifer_is @ total) (u : unit) : {ok : unit | Names_spec.aquifer () === ([ { name = [ 104Z; 97Z; 114Z; 100Z; 32Z; 114Z; 111Z; 99Z; 107Z ] ; code = 0Z }; { name = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 117Z; 109Z ] ; code = 1Z }; { name = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 97Z; 108Z ] ; code = 1Z } ])} = Names_spec.aquifer_def ()
let (code_in_is @ total) (l : Names_spec.entry list) (text : t list) : {ok : unit | Names_spec.code_in l text === (match l with [] -> Cell_spec.none 6Z | e :: rest -> if Cell_spec.same_list e.name text then Cell_spec.known e.code else Names_spec.code_in rest text)} = Names_spec.code_in_def l text
let (code_of_name_is @ total) (n : t) (text : t list) : {ok : unit | Names_spec.code_of_name n text === (let text = Names_spec.tidy text in match text with [] -> Cell_spec.none 4Z | _ -> if Cell_spec.same_list text (Names_spec.no_data ()) then Cell_spec.none 4Z else Names_spec.code_in (Names_spec.table n) text)} = Names_spec.code_of_name_def n text
let (drainage_is @ total) (u : unit) : {ok : unit | Names_spec.drainage () === ([ { name = [ 101Z; 120Z; 99Z; 101Z; 115Z; 115Z; 105Z; 118Z; 101Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] ; code = 0Z }; { name = [ 115Z; 111Z; 109Z; 101Z; 119Z; 104Z; 97Z; 116Z; 32Z; 101Z; 120Z; 99Z; 101Z; 115Z; 115Z; 105Z; 118Z; 101Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] ; code = 0Z }; { name = [ 119Z; 101Z; 108Z; 108Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] ; code = 1Z }; { name = [ 109Z; 111Z; 100Z; 101Z; 114Z; 97Z; 116Z; 101Z; 108Z; 121Z; 32Z; 119Z; 101Z; 108Z; 108Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] ; code = 1Z }; { name = [ 112Z; 111Z; 111Z; 114Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] ; code = 2Z }; { name = [ 118Z; 101Z; 114Z; 121Z; 32Z; 112Z; 111Z; 111Z; 114Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] ; code = 2Z }; { name = [ 105Z; 109Z; 112Z; 101Z; 114Z; 102Z; 101Z; 99Z; 116Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] ; code = 3Z } ])} = Names_spec.drainage_def ()
let (end_off_is @ total) (l : t list) : {ok : unit | Names_spec.end_off l === (match l with [] -> [] | c :: rest -> (match rest with [] -> if c = 32Z then [] else l | _ -> c :: Names_spec.end_off rest))} = Names_spec.end_off_def l
let (front_off_is @ total) (l : t list) : {ok : unit | Names_spec.front_off l === (match l with [] -> [] | c :: rest -> if c = 32Z then rest else l)} = Names_spec.front_off_def l
let (groundwater_is @ total) (u : unit) : {ok : unit | Names_spec.groundwater () === ([ { name = [ 115Z; 97Z; 102Z; 101Z ] ; code = 0Z }; { name = [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] ; code = 1Z }; { name = [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] ; code = 2Z }; { name = [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ] ; code = 3Z }; { name = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ] ; code = 4Z }; { name = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] ; code = 4Z } ])} = Names_spec.groundwater_def ()
let (landform_name_is @ total) (code : t) : {ok : unit | Names_spec.landform_name code === (if code = 0Z then 0Z :: 22Z :: [ 66Z; 114Z; 111Z; 97Z; 100Z; 32Z; 83Z; 108Z; 111Z; 112Z; 112Z; 121Z; 32Z; 97Z; 110Z; 100Z; 32Z; 72Z; 105Z; 108Z; 108Z; 121Z ] else if code = 1Z then 0Z :: 13Z :: [ 77Z; 111Z; 115Z; 116Z; 108Z; 121Z; 32Z; 80Z; 108Z; 97Z; 105Z; 110Z; 115Z ] else if code = 2Z then 0Z :: 24Z :: [ 77Z; 111Z; 115Z; 116Z; 108Z; 121Z; 32Z; 72Z; 105Z; 108Z; 108Z; 115Z; 32Z; 97Z; 110Z; 100Z; 32Z; 86Z; 97Z; 108Z; 108Z; 101Z; 121Z; 115Z ] else if code = 3Z then 0Z :: 23Z :: [ 66Z; 114Z; 111Z; 97Z; 100Z; 32Z; 80Z; 108Z; 97Z; 105Z; 110Z; 115Z; 32Z; 97Z; 110Z; 100Z; 32Z; 83Z; 108Z; 111Z; 112Z; 101Z; 115Z ] else [ (if code = Cell_spec.m () then 4Z else 6Z); Cell_spec.m () ])} = Names_spec.landform_name_def code
let (no_data_is @ total) (u : unit) : {ok : unit | Names_spec.no_data () === ([ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ])} = Names_spec.no_data_def ()
let (one_space_is @ total) (l : t list) : {ok : unit | Names_spec.one_space l === (match l with [] -> [] | c :: rest -> (match Names_spec.one_space rest with d :: more -> if c = 32Z && d = 32Z then d :: more else c :: d :: more | [] -> [ c ]))} = Names_spec.one_space_def l
let (plain_signs_is @ total) (l : t list) : {ok : unit | Names_spec.plain_signs l === (match l with [] -> [] | c :: rest -> Names_spec.plain_sign c :: Names_spec.plain_signs rest)} = Names_spec.plain_signs_def l
let (table_is @ total) (n : t) : {ok : unit | Names_spec.table n === (if n = 1Z then Names_spec.aquifer () else if n = 2Z then Names_spec.groundwater () else if n = 3Z then Names_spec.drainage () else Names_spec.texture ())} = Names_spec.table_def n
let (texture_is @ total) (u : unit) : {ok : unit | Names_spec.texture () === ([ { name = [ 115Z; 97Z; 110Z; 100Z ] ; code = 0Z }; { name = [ 108Z; 111Z; 97Z; 109Z; 121Z; 32Z; 115Z; 97Z; 110Z; 100Z ] ; code = 0Z }; { name = [ 115Z; 97Z; 110Z; 100Z; 121Z; 32Z; 108Z; 111Z; 97Z; 109Z ] ; code = 0Z }; { name = [ 115Z; 105Z; 108Z; 116Z ] ; code = 1Z }; { name = [ 115Z; 105Z; 108Z; 116Z; 32Z; 108Z; 111Z; 97Z; 109Z ] ; code = 1Z }; { name = [ 108Z; 111Z; 97Z; 109Z ] ; code = 1Z }; { name = [ 115Z; 97Z; 110Z; 100Z; 121Z; 32Z; 99Z; 108Z; 97Z; 121Z; 32Z; 108Z; 111Z; 97Z; 109Z ] ; code = 2Z }; { name = [ 115Z; 105Z; 108Z; 116Z; 121Z; 32Z; 99Z; 108Z; 97Z; 121Z; 32Z; 108Z; 111Z; 97Z; 109Z ] ; code = 2Z }; { name = [ 99Z; 108Z; 97Z; 121Z; 32Z; 108Z; 111Z; 97Z; 109Z ] ; code = 2Z }; { name = [ 99Z; 108Z; 97Z; 121Z; 32Z; 40Z; 104Z; 101Z; 97Z; 118Z; 121Z; 41Z ] ; code = 3Z }; { name = [ 115Z; 105Z; 108Z; 116Z; 121Z; 32Z; 99Z; 108Z; 97Z; 121Z ] ; code = 3Z }; { name = [ 99Z; 108Z; 97Z; 121Z ] ; code = 3Z }; { name = [ 115Z; 97Z; 110Z; 100Z; 121Z; 32Z; 99Z; 108Z; 97Z; 121Z ] ; code = 3Z } ])} = Names_spec.texture_def ()
let (tidy_is @ total) (l : t list) : {ok : unit | Names_spec.tidy l === (Names_spec.end_off (Names_spec.front_off (Names_spec.one_space (Names_spec.plain_signs l))))} = Names_spec.tidy_def l
let (plain_sign_is @ total) (c : t) : {ok : unit | Names_spec.plain_sign c === (if 65Z <= c && c <= 90Z then c + 32Z else if c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z then 32Z else c)} = Names_spec.plain_sign_def c
(* Question_spec: how the definition reads a question, what it refuses, and its answer. *)
let (all_figures_is @ total) (s : Question_spec.section) (asked : t list) : {ok : unit | Question_spec.all_figures s asked === (match asked with [] -> [] | w :: rest -> Question_spec.join (Question_spec.figures_of s w) (Question_spec.all_figures s rest))} = Question_spec.all_figures_def s asked
let (all_from_to_is @ total) (low : t) (high : t) (l : t list) : {ok : unit | Question_spec.all_from_to low high l === (match l with [] -> true | v :: rest -> Question_spec.from_to low v high && Question_spec.all_from_to low high rest)} = Question_spec.all_from_to_def low high l
let (answer_is @ total) (q : Question_spec.question) : {ok : unit | Question_spec.answer q === (match q with | Question_spec.Section s -> Question_spec.all_figures s s.asked | Question_spec.Name (table, text, _) -> Rule_spec.put (Names_spec.code_of_name table text) [] | Question_spec.Landform (code, _) -> Names_spec.landform_name code | Question_spec.Reads (marks, xs, _) -> Cell_spec.read_marks marks xs | Question_spec.Writes (marked, mark, xs, _) -> Cell_spec.write_marks marked mark xs)} = Question_spec.answer_def q
let (arguments_is @ total) (kind : t) : {ok : unit | Question_spec.arguments kind === (if kind = 3Z || kind = 8Z || kind = 11Z then 2Z else if kind = 4Z || kind = 6Z || kind = 7Z || kind = 9Z then 1Z else 0Z)} = Question_spec.arguments_def kind
let (cells_of_first_is @ total) (kind : t) (n : t) : {ok : unit | Question_spec.cells_of_first kind n === (let f = Question_spec.fields_of_first kind n in if f < 0Z then 1Z else f)} = Question_spec.cells_of_first_def kind n
let (cells_of_second_is @ total) (kind : t) : {ok : unit | Question_spec.cells_of_second kind === (if Question_spec.two_layers kind then Question_spec.fields_of_second kind else 0Z)} = Question_spec.cells_of_second_def kind
let (column_is @ total) (l : Question_spec.word list) : {ok : unit | Question_spec.column l === (match l with | [] -> Question_spec.Column [] | Some there :: x :: rest -> if there = 0Z || there = 1Z then (match Question_spec.column rest with Question_spec.Column xs -> Question_spec.Column ((if there = 1Z then Question_spec.number x else Cell_spec.m ()) :: xs) | Question_spec.No_column -> Question_spec.No_column) else Question_spec.No_column | _ -> Question_spec.No_column)} = Question_spec.column_def l
let (entries_right_is @ total) (high : t) (l : t list) : {ok : unit | Question_spec.entries_right high l === (match l with [] -> true | v :: rest -> (v = Cell_spec.m () || Question_spec.number_right high v) && Question_spec.entries_right high rest)} = Question_spec.entries_right_def high l
let (fields_of_first_is @ total) (kind : t) (n : t) : {ok : unit | Question_spec.fields_of_first kind n === (if kind = 3Z then 2Z else if kind = 6Z || kind = 11Z then n + 1Z else if kind = 7Z || kind = 10Z || kind = 12Z then -1Z else if kind = 8Z then 11Z else if kind = 9Z then 3Z else 1Z)} = Question_spec.fields_of_first_def kind n
let (fields_of_second_is @ total) (kind : t) : {ok : unit | Question_spec.fields_of_second kind === (if kind = 3Z then 4Z else if kind = 4Z || kind = 9Z then 2Z else 1Z)} = Question_spec.fields_of_second_def kind
let (figures_of_is @ total) (s : Question_spec.section) (w : t) : {ok : unit | Question_spec.figures_of s w === (Rule_spec.figures s.kind s.a s.b (Question_spec.numbers s.ys) w (Cell_spec.row s.one w 0Z (Question_spec.cells_of_first s.kind s.n)) (Cell_spec.row s.two w 0Z (Question_spec.cells_of_second s.kind)))} = Question_spec.figures_of_def s w
let (first_right_is @ total) (kind : t) (a : t) : {ok : unit | Question_spec.first_right kind a === (if kind = 4Z then Question_spec.from_to 0Z a 100Z else if Question_spec.arguments kind = 0Z then true else a = 0Z || a = 1Z)} = Question_spec.first_right_def kind a
let (from_to_is @ total) (low : t) (v : t) (high : t) : {ok : unit | Question_spec.from_to low v high === (low <= v && v <= high)} = Question_spec.from_to_def low v high
let (has_is @ total) (y : t) (l : Question_spec.word list) : {ok : unit | Question_spec.has y l === (match l with [] -> false | w :: rest -> (match w with Some v -> v = y | None -> false) || Question_spec.has y rest)} = Question_spec.has_def y l
let (how_many_is @ total) (l : Cell_spec.line list) : {ok : unit | Question_spec.how_many l === (match l with [] -> 0Z | _ :: rest -> 1Z + Question_spec.how_many rest)} = Question_spec.how_many_def l
let (is_empty_is @ total) (l : Question_spec.word list) : {ok : unit | Question_spec.is_empty l === (match l with [] -> true | _ -> false)} = Question_spec.is_empty_def l
let (is_odd_is @ total) (w : Question_spec.word) : {ok : unit | Question_spec.is_odd w === (match w with Some _ -> false | None -> true)} = Question_spec.is_odd_def w
let (is_section_is @ total) (kind : t) : {ok : unit | Question_spec.is_section kind === (2Z <= kind && kind <= 12Z && kind <> 5Z)} = Question_spec.is_section_def kind
let (is_zero_is @ total) (w : Question_spec.word) : {ok : unit | Question_spec.is_zero w === (match w with Some v -> v = 0Z | None -> false)} = Question_spec.is_zero_def w
let (join_is @ total) (a : t list) (b : t list) : {ok : unit | Question_spec.join a b === (match a with [] -> b | v :: rest -> v :: Question_spec.join rest b)} = Question_spec.join_def a b
let (largest_is @ total) (kind : t) (which : t) (j : t) : {ok : unit | Question_spec.largest kind which j === (if kind = 2Z || kind = 12Z || (kind = 7Z && which = 1Z) then -1Z else if kind = 7Z then 1_000_000_000Z else if kind = 8Z && which = 1Z then 1_000_000_000Z else if kind = 10Z || (kind = 11Z && j = 0Z) then 10_000_000_000Z else 100_000_000_000_000Z)} = Question_spec.largest_def kind which j
let (layer_of_is @ total) (f : t) (l : Question_spec.word list) : {ok : unit | Question_spec.layer_of f l === (match l with | Some there :: l -> if there = 0Z then Question_spec.Layer (Cell_spec.Absent, l) else if there = 1Z then (match l with Some n :: l -> if n < 0Z then Question_spec.No_layer else (match Question_spec.lines_of f n l with Question_spec.Lines_of (xs, l) -> Question_spec.Layer (Cell_spec.Lines xs, l) | Question_spec.No_lines -> Question_spec.No_layer) | _ -> Question_spec.No_layer) else Question_spec.No_layer | _ -> Question_spec.No_layer)} = Question_spec.layer_of_def f l
let (layer_right_is @ total) (kind : t) (which : t) (l : Cell_spec.layer) : {ok : unit | Question_spec.layer_right kind which l === (match l with Cell_spec.Absent -> true | Cell_spec.Lines l -> Question_spec.lines_right kind which l)} = Question_spec.layer_right_def kind which l
let (line_of_is @ total) (f : t) (l : Question_spec.word list) : {ok : unit | Question_spec.line_of f l === (match l with | [] -> Question_spec.No_line | key :: l -> if 0Z <= f then (match Question_spec.split f l with Question_spec.Split (a, b) -> Question_spec.Line ({ key = Question_spec.number key; fields = Question_spec.values_of a; odd = Question_spec.is_odd key || Question_spec.some_odd a }, b) | Question_spec.Short -> Question_spec.No_line) else match l with | Some n :: l -> if n = Cell_spec.m () then Question_spec.Line ({ key = Question_spec.number key; fields = [ Cell_spec.Blank ]; odd = Question_spec.is_odd key }, l) else if n < 0Z then Question_spec.No_line else (match Question_spec.split n l with Question_spec.Split (a, b) -> Question_spec.Line ({ key = Question_spec.number key; fields = [ Cell_spec.Entries (Question_spec.numbers a) ]; odd = Question_spec.is_odd key || Question_spec.some_odd a }, b) | Question_spec.Short -> Question_spec.No_line) | _ -> Question_spec.No_line)} = Question_spec.line_of_def f l
let (lines_of_is @ total) (f : t) (n : t) (l : Question_spec.word list) : {ok : unit | Question_spec.lines_of f n l === (if n <= 0Z then Question_spec.Lines_of ([], l) else match Question_spec.line_of f l with Question_spec.No_line -> Question_spec.No_lines | Question_spec.Line (x, l) -> (match Question_spec.lines_of f (n - 1Z) l with Question_spec.Lines_of (xs, l) -> Question_spec.Lines_of (x :: xs, l) | Question_spec.No_lines -> Question_spec.No_lines))} = Question_spec.lines_of_def f n l
let (lines_right_is @ total) (kind : t) (which : t) (l : Cell_spec.line list) : {ok : unit | Question_spec.lines_right kind which l === (match l with [] -> true | x :: rest -> not x.odd && 1Z <= x.key && Question_spec.values_right kind which 0Z x.fields && Question_spec.lines_right kind which rest)} = Question_spec.lines_right_def kind which l
let (lines_short_is @ total) (kind : t) (l : Cell_spec.line list) : {ok : unit | Question_spec.lines_short kind l === (match l with [] -> true | x :: rest -> Question_spec.values_short kind x.fields && Question_spec.lines_short kind rest)} = Question_spec.lines_short_def kind l
let (longest_is @ total) (kind : t) : {ok : unit | Question_spec.longest kind === (if kind = 12Z then 60Z else 1_000Z)} = Question_spec.longest_def kind
let (number_is @ total) (w : Question_spec.word) : {ok : unit | Question_spec.number w === (match w with Some v -> v | None -> Cell_spec.m ())} = Question_spec.number_def w
let (number_right_is @ total) (high : t) (v : t) : {ok : unit | Question_spec.number_right high v === (high < 0Z || Question_spec.from_to 0Z v high)} = Question_spec.number_right_def high v
let (numbers_is @ total) (l : Question_spec.word list) : {ok : unit | Question_spec.numbers l === (match l with [] -> [] | w :: rest -> Question_spec.number w :: Question_spec.numbers rest)} = Question_spec.numbers_def l
let (read_is @ total) (l : Question_spec.word list) : {ok : unit | Question_spec.read l === (match l with | Some kind :: l -> if Question_spec.is_section kind then Question_spec.section_of kind l else if kind = 5Z then (match l with table :: Some n :: text -> if n = Question_spec.words text then Some (Question_spec.Name (Question_spec.number table, Question_spec.numbers text, Question_spec.some_odd text)) else None | _ -> None) else if kind = 51Z then (match l with [ code ] -> Some (Question_spec.Landform (Question_spec.number code, Question_spec.is_odd code)) | _ -> None) else if kind = 21Z then (match l with | Some n :: l -> if n < 0Z then None else (match Question_spec.split n l with | Question_spec.Split (marks, Some n :: l) -> if Question_spec.words l = 2Z * n then (match Question_spec.column l with Question_spec.Column xs -> Some (Question_spec.Reads (Question_spec.numbers marks, xs, Question_spec.some_odd l)) | Question_spec.No_column -> None) else None | _ -> None) | _ -> None) else if kind = 22Z then (match l with | Some marked :: mark :: Some n :: xs -> if n = Question_spec.words xs && (marked = 1Z || (marked = 0Z && Question_spec.is_zero mark)) then Some (Question_spec.Writes (marked = 1Z, Question_spec.number mark, Question_spec.numbers xs, Question_spec.some_odd xs)) else None | _ -> None) else None | _ -> None)} = Question_spec.read_def l
let (reply_is @ total) (l : Question_spec.word list) : {ok : unit | Question_spec.reply l === (match Question_spec.read l with None -> [ 2Z ] | Some q -> let why = Question_spec.refusal q in if why <> 0Z then [ why ] else 0Z :: Question_spec.answer q)} = Question_spec.reply_def l
let (second_right_is @ total) (kind : t) (b : t) : {ok : unit | Question_spec.second_right kind b === (if kind = 3Z then Question_spec.from_to 0Z b 100_000_000_000_000Z else if kind = 8Z then Question_spec.from_to 0Z b 1_000_000_000Z else if kind = 11Z then Question_spec.from_to 2000Z b 2100Z else true)} = Question_spec.second_right_def kind b
let (section_of_is @ total) (kind : t) (l : Question_spec.word list) : {ok : unit | Question_spec.section_of kind l === (match l with | a :: b :: w :: Some q :: Some n :: l -> let has_years = kind = 6Z || kind = 11Z in if (Question_spec.arguments kind < 1Z && not (Question_spec.is_zero a)) || (Question_spec.arguments kind < 2Z && not (Question_spec.is_zero b)) || q < 1Z || n < 0Z || (not has_years && n <> 0Z) then None else (match Question_spec.split q l with | Question_spec.Short -> None | Question_spec.Split (asked, l) -> (match Question_spec.split (if kind = 11Z then n else 0Z) l with | Question_spec.Short -> None | Question_spec.Split (ys, l) -> (match Question_spec.layer_of (Question_spec.fields_of_first kind n) l with | Question_spec.No_layer -> None | Question_spec.Layer (one, l) -> let section (two : Cell_spec.layer) = Question_spec.Section { kind; a = Question_spec.number a; b = Question_spec.number b; w = Question_spec.number w; asked = Question_spec.numbers asked; n; ys; one; two } in if Question_spec.two_layers kind then (match Question_spec.layer_of (Question_spec.fields_of_second kind) l with Question_spec.Layer (two, l) -> if Question_spec.is_empty l then Some (section two) else None | Question_spec.No_layer -> None) else if Question_spec.is_empty l then Some (section Cell_spec.Absent) else None))) | _ -> None)} = Question_spec.section_of_def kind l
let (some_odd_is @ total) (l : Question_spec.word list) : {ok : unit | Question_spec.some_odd l === (match l with [] -> false | w :: rest -> Question_spec.is_odd w || Question_spec.some_odd rest)} = Question_spec.some_odd_def l
let (split_is @ total) (n : t) (l : Question_spec.word list) : {ok : unit | Question_spec.split n l === (if n <= 0Z then Question_spec.Split ([], l) else match l with [] -> Question_spec.Short | w :: rest -> (match Question_spec.split (n - 1Z) rest with Question_spec.Split (a, b) -> Question_spec.Split (w :: a, b) | Question_spec.Short -> Question_spec.Short))} = Question_spec.split_def n l
let (twice_is @ total) (l : Question_spec.word list) : {ok : unit | Question_spec.twice l === (match l with [] -> false | w :: rest -> (match w with Some v -> Question_spec.has v rest | None -> false) || Question_spec.twice rest)} = Question_spec.twice_def l
let (two_layers_is @ total) (kind : t) : {ok : unit | Question_spec.two_layers kind === (kind = 3Z || kind = 4Z || kind = 6Z || kind = 7Z || kind = 8Z || kind = 9Z)} = Question_spec.two_layers_def kind
let (value_of_is @ total) (w : Question_spec.word) : {ok : unit | Question_spec.value_of w === (let v = Question_spec.number w in if v = Cell_spec.m () then Cell_spec.Blank else Cell_spec.Num v)} = Question_spec.value_of_def w
let (value_right_is @ total) (high : t) (v : Cell_spec.value) : {ok : unit | Question_spec.value_right high v === (match v with Cell_spec.Blank -> true | Cell_spec.Num v -> Question_spec.number_right high v | Cell_spec.Entries l -> Question_spec.entries_right high l)} = Question_spec.value_right_def high v
let (value_short_is @ total) (kind : t) (v : Cell_spec.value) : {ok : unit | Question_spec.value_short kind v === (match v with Cell_spec.Entries l -> Cell_spec.length l <= Question_spec.longest kind | Cell_spec.Blank | Cell_spec.Num _ -> true)} = Question_spec.value_short_def kind v
let (values_of_is @ total) (l : Question_spec.word list) : {ok : unit | Question_spec.values_of l === (match l with [] -> [] | w :: rest -> Question_spec.value_of w :: Question_spec.values_of rest)} = Question_spec.values_of_def l
let (values_right_is @ total) (kind : t) (which : t) (j : t) (l : Cell_spec.value list) : {ok : unit | Question_spec.values_right kind which j l === (match l with [] -> true | v :: rest -> Question_spec.value_right (Question_spec.largest kind which j) v && Question_spec.values_right kind which (j + 1Z) rest)} = Question_spec.values_right_def kind which j l
let (values_short_is @ total) (kind : t) (l : Cell_spec.value list) : {ok : unit | Question_spec.values_short kind l === (match l with [] -> true | v :: rest -> Question_spec.value_short kind v && Question_spec.values_short kind rest)} = Question_spec.values_short_def kind l
let (words_is @ total) (l : Question_spec.word list) : {ok : unit | Question_spec.words l === (match l with [] -> 0Z | _ :: rest -> 1Z + Question_spec.words rest)} = Question_spec.words_def l
let (layer_small_is @ total) (kind : t) (l : Cell_spec.layer) : {ok : unit | Question_spec.layer_small kind l === (match l with Cell_spec.Absent -> true | Cell_spec.Lines l -> Question_spec.how_many l <= 10_000_000Z && Question_spec.lines_short kind l)} = Question_spec.layer_small_def kind l
let (refusal_is @ total) (q : Question_spec.question) : {ok : unit | Question_spec.refusal q === (match q with | Question_spec.Section s -> if not (Question_spec.first_right s.kind s.a && Question_spec.second_right s.kind s.b && Question_spec.all_from_to 1Z s.w s.asked) then 11Z else if 100_000Z < s.w || 100Z < s.n || not (Question_spec.layer_small s.kind s.one && Question_spec.layer_small s.kind s.two) || Question_spec.twice s.ys then 12Z else if not (Question_spec.all_from_to 2000Z 2100Z (Question_spec.numbers s.ys) && Question_spec.layer_right s.kind 1Z s.one && Question_spec.layer_right s.kind 2Z s.two) then 13Z else 0Z | Question_spec.Name (table, _, odd) -> if not (Question_spec.from_to 1Z table 4Z) then 11Z else if odd then 13Z else 0Z | Question_spec.Landform (_, odd) -> if odd then 13Z else 0Z | Question_spec.Reads (marks, _, odd) -> if Cell_spec.is_in (Cell_spec.m ()) marks then 11Z else if odd then 13Z else 0Z | Question_spec.Writes (marked, mark, xs, odd) -> if marked && mark = Cell_spec.m () then 11Z else if odd then 13Z else if marked && Cell_spec.is_in mark xs then 14Z else 0Z)} = Question_spec.refusal_def q
(* Heart_laws: what the laws on missing values say of a figure. *)
let (honest_is @ total) (f : Cell_spec.figure) : {ok : unit | Heart_laws.honest f === (ghost_ ((f.v = Cell_spec.m ()) === (f.reason <> 0Z)))} = Heart_laws.honest_def f
let (rests_on_is @ total) (cells : Cell_spec.cell list) (f : Cell_spec.figure) : {ok : unit | Heart_laws.rests_on cells f === (ghost_ ( let why = Cell_spec.first_missing cells in Heart_laws.honest f && (if why <> 0Z then f.reason = why && f.v = Cell_spec.m () else f.reason = 0Z || f.reason = 5Z)))} = Heart_laws.rests_on_def cells f
let (all_honest_is @ total) (l : t list) : {ok : unit | Heart_laws.all_honest l === (match l with v :: reason :: rest -> (if v = Cell_spec.m () then reason <> 0Z else reason = 0Z) && Heart_laws.all_honest rest | [] -> true | _ -> false)} = Heart_laws.all_honest_def l
let (says_missing_is @ total) (kind : t) (l : t list) : {ok : unit | Heart_laws.says_missing kind l === (match l with | v :: reason :: more when kind = 6Z || kind = 9Z || kind = 11Z -> Heart_laws.all_honest [ v; reason ] && (if kind = 11Z then true else match more with _ :: _ :: more -> Heart_laws.all_honest more | _ -> false) | _ -> Heart_laws.all_honest l)} = Heart_laws.says_missing_def kind l
let (known_before_is @ total) (l : Cell_spec.cell list) (i : t) : {ok : unit | Heart_laws.known_before l i === (i <= 0Z || (match l with [] -> true | c :: r -> c.why = 0Z && Heart_laws.known_before r (i - 1Z)))} = Heart_laws.known_before_def l i
let (stream_figure_is @ total) (c : Cell_spec.cell) : {ok : unit | Heart_laws.stream_figure c === (if c.why <> 0Z then Cell_spec.none c.why else if Cell_spec.is_in (Cell_spec.m ()) (Cell_spec.entries c) then Cell_spec.none 4Z else Cell_spec.known (Rule_spec.total (Cell_spec.entries c)))} = Heart_laws.stream_figure_def c
END
# The same for characters, which are numbers of the machine.
cat > build/report_indicators/letters.ml <<'END'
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
(* Program: where a line can begin. *)
let (is_place_is @ total) (b : Text_spec.characters) (i : int) : {ok : unit | Program.is_place b i === (0 <= i && i <= Iarray.length b)} = Program.is_place_def b i
END
# A law for inputs that do not exist says nothing. Here is one input for each condition that a law above has.
cat > build/report_indicators/premises.ml <<'END'
let (met_question @ total) (kind : {k : Bigint.t | Bigint.( = ) k 2Z || Bigint.( = ) k 3Z || Bigint.( = ) k 4Z || (Bigint.( <= ) 6Z k && Bigint.( <= ) k 12Z)}) :
    {r : Bigint.t option list * Question_spec.section | let (l, s) = r in s.Question_spec.kind === kind && Question_spec.read l === Some (Question_spec.Section s) && Bigint.( = ) (Question_spec.refusal (Question_spec.Section s)) 0Z} =
  let open Bigint in let open Question_spec in
  let b = if kind = 11Z then 2000Z else 0Z in let last = if two_layers kind then [ Some 0Z ] else [] in let l3 = Some 0Z :: last in let l2 = Some 1Z :: l3 in let l1 = Some 0Z :: Some b :: Some 1Z :: Some 1Z :: Some 0Z :: l2 in let l = Some kind :: l1 in
  let s = { kind; a = 0Z; b; w = 1Z; asked = [ 1Z ]; n = 0Z; ys = []; one = Cell_spec.Absent; two = Cell_spec.Absent } in
  ghost_ (read_def l; is_section_def kind; section_of_def kind l1; arguments_def kind; two_layers_def kind; is_zero_def (Some 0Z); is_zero_def (Some b); split_def 1Z l2; split_def 0Z l3; layer_of_def (fields_of_first kind 0Z) l3; layer_of_def (fields_of_second kind) last;
    is_empty_def last; is_empty_def []; number_def (Some 0Z); number_def (Some b); number_def (Some 1Z); numbers_def [ Some 1Z ]; numbers_def [];
    refusal_def (Section s); first_right_def kind 0Z; second_right_def kind b; from_to_def 0Z 0Z 100Z; from_to_def 0Z 0Z 100_000_000_000_000Z; from_to_def 0Z 0Z 1_000_000_000Z; from_to_def 2000Z 2000Z 2100Z; from_to_def 1Z 1Z 1Z; all_from_to_def 1Z 1Z [ 1Z ]; all_from_to_def 1Z 1Z []; all_from_to_def 2000Z 2100Z [];
    layer_small_def kind Cell_spec.Absent; layer_right_def kind 1Z Cell_spec.Absent; layer_right_def kind 2Z Cell_spec.Absent; twice_def []);
  (l, s)
(* Cells that are 0, 1, 2 and so on, as many as are asked for, and a cell with a value for the laws about one. *)
let[@def] rec cells (i : Bigint.t) : Cell_spec.cell list = if Bigint.( <= ) i 0Z then [] else { Cell_spec.value = Cell_spec.Num i; why = 0Z } :: cells (Bigint.( - ) i 1Z)
[@@decreases if Bigint.( <= ) i 0Z then 0Z else i]
let rec (met_cells @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) : {u : unit | Row_laws.all_up (cells n) && Bigint.( = ) (Cell_spec.places (cells n)) n} =
  cells_def n; Row_laws.all_up_def (cells n); Cell_spec.places_def (cells n); if Bigint.( <= ) n 0Z then () else begin Cell_spec.num_def { Cell_spec.value = Cell_spec.Num n; why = 0Z }; met_cells (Bigint.( - ) n 1Z) end
[@@decreases n]
let (met_cell @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) : {u : unit | let c = { Cell_spec.value = Cell_spec.Num v; why = 0Z } in Bigint.( <= ) 0Z (Cell_spec.num c) && Question_spec.value_right v c.Cell_spec.value} =
  Cell_spec.num_def { Cell_spec.value = Cell_spec.Num v; why = 0Z }; Question_spec.value_right_def v (Cell_spec.Num v); Question_spec.number_right_def v v; Question_spec.from_to_def 0Z v v
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat report_indicators/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp report_indicators/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp report_indicators/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no type a condition. Each word of the definition and of the
# second statement has its equation above, and so has each word of the laws on missing values.
"$python" -I -B $native/report_indicators/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- plain.ml names_plain.ml cell_spec.ml rule_spec.ml names_spec.ml question_spec.ml -- text_spec.ml text_laws.ml whole_laws.ml heart_laws.ml -- -- row_laws.ml program.ml
# said.txt is what the compiler reads in the statements of contract.ml, with the types and words that they reach. It was read, and has to stay as it is.
# program.ml is among the files with statements, as run.ml asks `Program.next` for each line: its type says what that gives.
"$python" -I -B $native/said.py $native/report_indicators/said.txt "${own[@]}" "${shared[@]}" -- contract.ml premises.ml program.ml -- words.ml letters.ml -- -- Bigint Iarray Iarray.Refined Int.Refined Vox_iarray Vox_string_view -- contract.ml program.ml
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Only the definition and the code are linked, and not the laws.
cmx=($(for m in $files; do [ "$m" = text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o report_indicators
for t in examples effects runner_test; do "$python" -I $native/report_indicators/$t.py $out/report_indicators; done
finish
