#!/bin/bash
# Checks everything, links the runner to native/build/report_indicators/report_indicators, and tests it. order.txt has the files in their order:
# vox/ is the array library of Vox, zones/ is native/zones, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
set -e; cd "$(dirname "$0")/.."; mkdir -p build/report_indicators; native=$PWD; out=$native/build/report_indicators; vox=$native/../.tools/vox
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Settings that change what the compiler or Python does, or let the compiler take an answer from an earlier run.
unset OCAMLPARAM VOX_VERIFY_CACHE OCAMLLIB CAMLLIB PYTHONPATH PYTHONHOME PYTHONOPTIMIZE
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
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler or solver:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler or solver than the known one:$other"; exit 0; }
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec cell_spec rule_spec names_spec question_spec text_spec tree index scan writing program text_laws plain names_plain place_laws refusal_laws cell_laws row_laws figure_laws names_laws answer_laws heart_laws whole_laws unique_laws same_laws"
[ "$(tr '\n' ' ' < report_indicators/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$(python3 -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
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
# figure says of a missing cell. Nothing is opened and each name is in full, so that nothing in the other files can stand for something else here.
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
python3 -I $native/report_indicators/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Only the definition and the code are linked, and not the laws.
cmx=($(for m in $files; do [ "$m" = text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o report_indicators
for t in examples effects runner_test; do python3 -I $native/report_indicators/$t.py $out/report_indicators; done
finish
