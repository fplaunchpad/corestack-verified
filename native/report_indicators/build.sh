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
while read -r known file; do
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
cp report_indicators/run.ml $out/; cd $out; $voxc $strict -c contract.ml
# Every function is total, also one that nothing uses, and no module has the name of a file.
"$python" -I $native/report_indicators/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Only the definition and the code are linked, and not the laws.
cmx=($(for m in $files; do [ "$m" = text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o report_indicators
for t in examples effects runner_test; do "$python" -I $native/report_indicators/$t.py $out/report_indicators; done
finish
