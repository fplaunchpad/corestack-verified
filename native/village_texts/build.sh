#!/bin/bash -p
# Checks everything, links the runner to native/build/village_texts/village_texts, and tests it. order.txt has the files in their order:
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
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/village_texts; vox=$native/../.tools/vox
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec cell_spec words_spec rule_spec question_spec text_spec tree sort rank_laws index scan writing program text_laws plain plain_texts plain_answers place_laws calendar_laws name_laws stamp_laws refusal_laws cell_laws line_laws season_laws village_laws mark_laws group_laws share_laws count_laws answer_laws whole_laws unique_laws same_laws heart_laws"
[ "$(tr '\n' ' ' < village_texts/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/village_texts/'; grep '^zones/' village_texts/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / village_texts/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo __pycache__)
strange=$(ls -A village_texts | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in village_texts zones areas trusted.py $(sed '/^vox/d; s/$/.ml/; /^zones/!s#^#village_texts/#' village_texts/order.txt) village_texts/run.ml village_texts/{marks,model,examples,effects,runner_test}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden.
twice=$(sed 's#.*/##' village_texts/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat village_texts/order.txt) run contract words letters premises; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / village_texts/order.txt) run; do f=village_texts/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|class|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from native/zones have a checksum too.
shared_sum=$(for m in $(grep '^zones/' village_texts/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 village_texts/run.ml)
[ "${run_sum%% *}" = 17a3bf521c103526773b609b5a80ed9d10d98a347debd5844a0d8c787e61eef0 ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# The tests and marks.py end without an error when they are empty, so each has the checksum of the text that was read.
while IFS= read -r line; do
  known=${line%% *}; file=${line#* }; sum=$(shasum -a 256 "village_texts/$file"); [ "${sum%% *}" = "$known" ] || { echo "$file has changed: $sum"; exit 1; }
done <<END
4ef8981c54fbca029809e4b74279511a82b57d09b6814341d85ee68f9f30c38e marks.py
9d4799e9deae6622c756a90aaadbe673132bd8445d16ca5e7614c861ee63962d model.py
e444d99b2ce710e418f8d70f0e6181dfe11101e9eabe9e41cb31a00e1a49725e examples.py
21eca4e3ec78863ba61ef71b82cc2a41d1cf8759afef5d310ee640730303ba52 effects.py
46e64e7062c99a7cc1501140b24a3ce5f7fa74bc3d8667bb06e487cf79db45d4 runner_test.py
END
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' village_texts/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every input the lines that the program
# gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the input
# in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. Then section 2: when each figure is
# missing, and why. Then the limits and the tables of the rule. Nothing is opened at the top and each name is in full, so that nothing in the
# other files can stand for something else here.
cat > build/village_texts/contract.ml <<'END'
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
(* Section 2. A figure is honest when its value is M exactly when its reason is not 0. *)
let (honest_is @ total) (f : Cell_spec.figure) : {u : unit | Heart_laws.honest f === ((f.Cell_spec.v === (-1_000_000_000_000Z)) === not (f.Cell_spec.why === 0Z))} = Heart_laws.honest_def f
let (first_missing_is @ total) (c : Cell_spec.figure) (l : Cell_spec.figure list) :
    {u : unit | Cell_spec.first_missing [] = 0Z && Cell_spec.first_missing (c :: l) === (if Bigint.( = ) c.Cell_spec.why 0Z then Cell_spec.first_missing l else c.Cell_spec.why)} = Cell_spec.first_missing_def []; Cell_spec.first_missing_def (c :: l)
(* A cell: 1 no layer, 2 no line, 3 lines that differ, 4 a blank, in this order. *)
let (cells @ total) (layer : Cell_spec.layer) (key : Bigint.t) (j : Bigint.t) :
    {u : unit | let c = Cell_spec.cell layer key j in Heart_laws.honest c
      && c.Cell_spec.why === (match layer with Cell_spec.Absent -> 1Z | Cell_spec.Lines l -> (match Cell_spec.found key j l with [] -> 2Z | v :: rest -> if not (Cell_spec.all_same v rest) then 3Z else if Bigint.( = ) v (-1_000_000_000_000Z) then 4Z else 0Z))} =
  Heart_laws.cell_honest layer key j; Cell_spec.cell_def layer key j; Cell_spec.missing_def 1Z; Cell_spec.missing_def 2Z; Cell_spec.missing_def 3Z; Cell_spec.missing_def 4Z;
  match layer with Cell_spec.Absent -> () | Cell_spec.Lines l -> (match Cell_spec.found key j l with [] -> () | v :: _ -> Cell_spec.known_def v)
(* A plain value has the reason 4 when it is M. *)
let (plain_values @ total) (v : Bigint.t) : {u : unit | let f = Cell_spec.plain v in Heart_laws.honest f && f.Cell_spec.v = v && f.Cell_spec.why === (if Bigint.( = ) v (-1_000_000_000_000Z) then 4Z else 0Z)} = Heart_laws.plain_honest v; Cell_laws.plain_is v
let (gaps @ total) (gaps : Bigint.t) (l : Cell_spec.figure list) :
    {u : unit | let why = Cell_spec.gap_reason gaps l in
      if Bigint.( = ) (Cell_spec.count l) 0Z then why === 5Z else if Bigint.( = ) gaps 1Z && Bigint.( <= ) 1Z (Cell_spec.knowns l) then why === 0Z else why === Cell_spec.first_missing l && (Bigint.( <> ) gaps 1Z || Bigint.( <> ) why 0Z)} = Heart_laws.gaps_depart gaps l
(* The figures of the answer to an accepted question, section by section: each is honest, and has this reason. [accepted l q kind]: the words l are the question q,
   of this section, and it is not refused. *)
let[@def] accepted (l : Bigint.t option list) (q : Question_spec.question) (kind : Bigint.t) : bool @ ghost = ghost_ (Question_spec.read l === Some q && Question_spec.refusal q === 0Z && q.Question_spec.kind === kind)
let (stands_so @ total) (l : Bigint.t option list) (q : {q : Question_spec.question | Question_spec.read l === Some q}) : {u : unit | Place_laws.stands l q} = Place_laws.read_stands l
let (section_3_year @ total) (stamp : Cell_spec.bag) : {u : unit | Heart_laws.honest (Words_spec.year_of stamp)} = Heart_laws.year_honest stamp
let (section_4_seasons @ total) (l : Bigint.t option list) (q : {q : Question_spec.question | accepted l q 4Z}) (y : Bigint.t) (s : {s : Bigint.t | s === 0Z || s === 1Z || s === 2Z}) (rest : Bigint.t list) :
    {f : Cell_spec.figure | let z = Rule_spec.season y s in let ps = Rule_spec.periods (Cell_spec.lines_in q.Question_spec.table1) in let c = Rule_spec.values (Rule_spec.places (Bigint.( = ) q.Question_spec.c 1Z && Bigint.( = ) q.Question_spec.d 0Z) z ps) in
      Rule_spec.season_figure q.Question_spec.c q.Question_spec.d q.Question_spec.e z ps rest === f.Cell_spec.v :: f.Cell_spec.why :: Cell_spec.knowns c :: Cell_spec.count c :: Rule_spec.known_days z ps :: Bigint.( - ) z.Rule_spec.behind z.Rule_spec.first :: rest
      && Heart_laws.honest f && f.Cell_spec.why === Cell_spec.gap_reason q.Question_spec.e c} =
  let z = Rule_spec.season y s in let ps = Rule_spec.periods (Cell_spec.lines_in q.Question_spec.table1) in let f = Heart_laws.season_value q.Question_spec.c q.Question_spec.d q.Question_spec.e z ps in
  ghost_ (accepted_def l q 4Z; stands_so l q; Heart_laws.season_honest l q y s; Heart_laws.season_given q.Question_spec.c q.Question_spec.d q.Question_spec.e z ps rest;
    let c = Rule_spec.values (Rule_spec.places (Bigint.( = ) q.Question_spec.c 1Z && Bigint.( = ) q.Question_spec.d 0Z) z ps) in Cell_spec.put_def f (Cell_spec.knowns c :: Cell_spec.count c :: Rule_spec.known_days z ps :: Bigint.( - ) z.Rule_spec.behind z.Rule_spec.first :: rest)); f
let (section_4_days @ total) (y : Bigint.t) (s : {s : Bigint.t | s === 0Z || s === 1Z || s === 2Z}) :
    {u : unit | let z = Rule_spec.season y s in Bigint.( - ) z.Rule_spec.behind z.Rule_spec.first === (if s === 0Z then 123Z else if s === 2Z then 122Z else if Words_spec.is_leap (Bigint.( + ) y 1Z) then 121Z else 120Z)} =
  Calendar_laws.season_long y s; Plain_answers.season_days_def y s; Calendar_laws.leap_is (Bigint.( + ) y 1Z)
let (section_5_levels @ total) (l : Bigint.t option list) (q : {q : Question_spec.question | accepted l q 5Z}) (village : Bigint.t) :
    {u : unit | let x = Rule_spec.village q.Question_spec.a q.Question_spec.b q.Question_spec.table2 village in let p = x.Rule_spec.p in let a = x.Rule_spec.a in let b = x.Rule_spec.b in Heart_laws.honest x.Rule_spec.level
      && x.Rule_spec.level.Cell_spec.why === (let why = Cell_spec.first_missing [ p; a; b ] in if Bigint.( <> ) why 0Z then why else if Bigint.( = ) p.Cell_spec.v 0Z || Bigint.( > ) (Bigint.( + ) a.Cell_spec.v b.Cell_spec.v) p.Cell_spec.v then 5Z else 0Z)} =
  accepted_def l q 5Z; stands_so l q; Heart_laws.levels_honest l q village
let (section_5_figures @ total) (l : Bigint.t option list) (q : {q : Question_spec.question | accepted l q 5Z}) (what : Bigint.t) (keys : Bigint.t list) :
    {u : unit | let c = Rule_spec.villages q.Question_spec.a q.Question_spec.b q.Question_spec.table2 keys in let why = Cell_spec.gap_reason q.Question_spec.d (Rule_spec.levels c) in let f = Cell_spec.over why (Rule_spec.marked q.Question_spec.c what c) in Heart_laws.honest f && f.Cell_spec.why === why} =
  accepted_def l q 5Z; stands_so l q; Heart_laws.groups_honest l q what keys
let (section_6_marks @ total) (l : Bigint.t option list) (q : {q : Question_spec.question | accepted l q 6Z}) (village : Bigint.t) :
    {u : unit | let c = Rule_spec.marks_of q.Question_spec.table2 q.Question_spec.table3 village 1Z q.Question_spec.a in let f = (Rule_spec.mark q.Question_spec.b c).Rule_spec.of_ in Heart_laws.honest f && f.Cell_spec.why === Cell_spec.gap_reason q.Question_spec.b c} =
  accepted_def l q 6Z; stands_so l q; Heart_laws.mark_honest l q village
(* A watershed without a known list is no place. *)
let (section_6_no_list @ total) (lists : Cell_spec.layer) (marks : Cell_spec.layer) (village : Bigint.t) (w : Bigint.t) (last : {n : Bigint.t | Bigint.( <= ) w n}) :
    {u : unit | Rule_spec.marks_of lists marks village w last === (let more = Rule_spec.marks_of lists marks village (Bigint.( + ) w 1Z) last in match Cell_spec.bag_cell lists w with Cell_spec.Blank -> more | Cell_spec.Full a -> if Cell_spec.is_in village a then Cell_spec.cell marks w 1Z :: more else more)} =
  Rule_spec.marks_of_def lists marks village w last
(* The score is 100 exactly when the flag is 1. *)
let (section_7_figures @ total) (limit : Bigint.t) (r : Cell_spec.figure) (z : Cell_spec.figure) (trend : Cell_spec.figure) (rest : Bigint.t list) :
    {f : Cell_spec.figure * Cell_spec.figure | let (a, b) = f in let why = Cell_spec.first_missing [ r; z; trend ] in Rule_spec.fish limit r z trend rest === a.Cell_spec.v :: a.Cell_spec.why :: b.Cell_spec.v :: b.Cell_spec.why :: rest
      && Heart_laws.honest a && Heart_laws.honest b && a.Cell_spec.why === why && b.Cell_spec.why === why && (a.Cell_spec.v = 100Z) === (b.Cell_spec.v = 1Z)} =
  let f = Heart_laws.fish_honest limit r z trend rest in ghost_ (let (a, b) = f in Cell_spec.put_def b rest; Cell_spec.put_def a (Cell_spec.put b rest)); f
(* With [use] = 2, either, a blank name leads to the number, and a wrong name does not. *)
let (section_8_class @ total) (use : Bigint.t) (low : Bigint.t) (high : Bigint.t) (top : Bigint.t) (name : Cell_spec.bag) (v : Bigint.t) :
    {u : unit | let f = Rule_spec.class_of use low high top name v in let a = Words_spec.class_by_name name in let b = Rule_spec.class_by_number low high top v in Heart_laws.honest f && Heart_laws.honest a && b.Cell_spec.why === (if Bigint.( = ) v (-1_000_000_000_000Z) then 4Z else 0Z)
      && f === (if Bigint.( = ) use 1Z || (Bigint.( <> ) use 0Z && Bigint.( = ) a.Cell_spec.why 4Z) then b else a) && (Rule_spec.score f === (-1_000_000_000_000Z)) === not (f.Cell_spec.why === 0Z)} =
  Heart_laws.class_honest use low high top name v; Heart_laws.named_honest name; Heart_laws.score_honest (Rule_spec.class_of use low high top name v)
let (section_9_class @ total) (le : Bigint.t) (lh : Bigint.t) (e : Cell_spec.figure) (h : Cell_spec.figure) : {u : unit | let f = Rule_spec.schools le lh e h in Heart_laws.honest f && f.Cell_spec.why === Cell_spec.first_missing [ e; h ]} = Heart_laws.schools_honest le lh e h
let (section_11_rest @ total) (l : Bigint.t option list) (q : {q : Question_spec.question | accepted l q 11Z}) :
    {u : unit | let c = Rule_spec.keys_of (Cell_spec.lines_in q.Question_spec.table1) in let why = (match c with [] -> 5Z | _ -> if Cell_spec.is_in (-1_000_000_000_000Z) c then 4Z else 0Z) in let left = Bigint.( - ) 1_000_000Z (Rule_spec.total c) in
      Heart_laws.honest (Cell_spec.over why (Rule_spec.percent left)) && Heart_laws.honest (Cell_spec.over why (Cell_spec.one_if (Bigint.( > ) left q.Question_spec.a))) && Heart_laws.honest (Cell_spec.over why (Cell_spec.one_if (Bigint.( < ) left (Bigint.( ~- ) q.Question_spec.a))))} =
  accepted_def l q 11Z; stands_so l q; Heart_laws.shares_honest l q
let (section_12_figures @ total) (patterns : Cell_spec.layer) (w : Bigint.t) :
    {u : unit | let f = (match patterns with Cell_spec.Absent -> Cell_spec.missing 1Z | Cell_spec.Lines l -> Cell_spec.known (Rule_spec.different (Rule_spec.stresses_in w l))) in let g = (match patterns with Cell_spec.Absent -> Cell_spec.missing 1Z | Cell_spec.Lines l -> Cell_spec.known (Rule_spec.different (Rule_spec.stresses l))) in
      Heart_laws.honest f && Heart_laws.honest g && f.Cell_spec.why === (match patterns with Cell_spec.Absent -> 1Z | Cell_spec.Lines _ -> 0Z) && g.Cell_spec.why === f.Cell_spec.why} = Heart_laws.patterns_honest patterns w
(* Two groups that are there are enough, whatever is missing. *)
let (section_13_class @ total) (l : Cell_spec.figure list) :
    {u : unit | let f = Rule_spec.mixture l in let g = Rule_spec.present l in Heart_laws.honest f
      && (if Bigint.( >= ) g 2Z then f.Cell_spec.why === 0Z && f.Cell_spec.v === 2Z else if Bigint.( < ) (Cell_spec.knowns l) (Cell_spec.count l) then f.Cell_spec.why === 4Z else if Bigint.( = ) g 1Z then f.Cell_spec.why === 0Z && f.Cell_spec.v === 1Z else f.Cell_spec.why === 5Z)} = Heart_laws.mixture_honest l
(* An acre is 4,840 square yards of 0.9144 m, and the factor of the rule is exactly that: 10^4 m2 are 390,625,000 / 158,080,329 of 4,840 * 0.9144^2 m2. *)
let (section_14_areas @ total) (v : {v : Bigint.t | v === (-1_000_000_000_000Z) || Bigint.( <= ) 0Z v}) :
    {u : unit | let a = Cell_spec.plain v in let f = Cell_spec.over a.Cell_spec.why (Rule_spec.acres a.Cell_spec.v) in let g = Cell_spec.over a.Cell_spec.why (Rule_spec.square_km a.Cell_spec.v) in Heart_laws.honest f && Heart_laws.honest g && f.Cell_spec.why === a.Cell_spec.why && g.Cell_spec.why === a.Cell_spec.why
      && Bigint.( * ) 390_625_000Z (Bigint.( * ) (Bigint.( * ) 4_840Z 9_144Z) 9_144Z) === Bigint.( * ) 158_080_329Z 1_000_000_000_000Z} = Heart_laws.areas_honest v; Heart_laws.plain_honest v; Cell_laws.plain_is v
(* {1 Limits}  Section 1, the inputs of the sections and section 16. First the order of the refusals: 11 Argument, 12 Size, 13 Range. *)
let (refused @ total) (q : Question_spec.question) :
    {u : unit | Question_spec.refusal q === (if not (Question_spec.arguments_right q) then 11Z else if not (Question_spec.sizes_right q) then 12Z else if not (Question_spec.ranges_right q) then 13Z else 0Z)} = Question_spec.refusal_def q
let (arguments_are @ total) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) (d : Bigint.t) (e : Bigint.t) (one : Cell_spec.layer) (two : Cell_spec.layer) (three : Cell_spec.layer) :
    {u : unit | let right (kind : Bigint.t) = Question_spec.arguments_right { Question_spec.kind; a; b; c; d; e; odd_ = false; table1 = one; table2 = two; table3 = three } in let within (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) = Bigint.( <= ) low v && Bigint.( <= ) v high in let two_of (v : Bigint.t) = v === 0Z || v === 1Z in
      right 3Z && right 10Z && right 13Z && right 14Z
      && right 4Z === (Bigint.( <= ) 1_900Z a && Bigint.( <= ) a b && Bigint.( <= ) b 2_200Z && Bigint.( < ) (Bigint.( - ) b a) 100Z && two_of c && two_of d && two_of e)
      && right 5Z === (within 0Z a 10_000Z && within 0Z b 10_000Z && two_of c && two_of d) && right 6Z === (within 1Z a 100_000Z && two_of b) && right 7Z === within 0Z a 1_000_000Z
      && right 8Z === (within 0Z a 2Z && Bigint.( <= ) 0Z b && Bigint.( <= ) b c && Bigint.( <= ) c 1_000_000_000Z && two_of d) && right 9Z === (within 0Z a 20_015_114Z && within 0Z b 20_015_114Z)
      && right 11Z === within 0Z a 1_000_000Z && right 12Z === within 1Z a 100_000Z && right 15Z === within 0Z a 2Z} =
  let q (kind : Bigint.t) : {q : Question_spec.question | q === { Question_spec.kind; a; b; c; d; e; odd_ = false; table1 = one; table2 = two; table3 = three }} = { Question_spec.kind; a; b; c; d; e; odd_ = false; table1 = one; table2 = two; table3 = three } in
  Question_spec.arguments_right_def (q 3Z); Question_spec.arguments_right_def (q 4Z); Question_spec.arguments_right_def (q 5Z); Question_spec.arguments_right_def (q 6Z); Question_spec.arguments_right_def (q 7Z); Question_spec.arguments_right_def (q 8Z); Question_spec.arguments_right_def (q 9Z);
  Question_spec.arguments_right_def (q 10Z); Question_spec.arguments_right_def (q 11Z); Question_spec.arguments_right_def (q 12Z); Question_spec.arguments_right_def (q 13Z); Question_spec.arguments_right_def (q 14Z); Question_spec.arguments_right_def (q 15Z);
  Question_spec.from_to_def 1_900Z a 2_200Z; Question_spec.from_to_def 1_900Z b 2_200Z; Question_spec.from_to_def 0Z b 1Z; Question_spec.from_to_def 0Z c 1Z; Question_spec.from_to_def 0Z d 1Z; Question_spec.from_to_def 0Z e 1Z; Question_spec.from_to_def 0Z a 10_000Z; Question_spec.from_to_def 0Z b 10_000Z; Question_spec.from_to_def 1Z a 100_000Z;
  Question_spec.from_to_def 0Z a 1_000_000Z; Question_spec.from_to_def 0Z a 2Z; Question_spec.from_to_def 0Z b 1_000_000_000Z; Question_spec.from_to_def 0Z c 1_000_000_000Z; Question_spec.from_to_def 0Z a 20_015_114Z; Question_spec.from_to_def 0Z b 20_015_114Z
(* An argument that is no whole number is refused in each section. *)
let (odd_arguments @ total) (q : {q : Question_spec.question | q.Question_spec.odd_ === true}) : {u : unit | Question_spec.refusal q = 11Z} = Question_spec.refusal_def q; Question_spec.arguments_right_def q
(* Lists, texts, which are at most 1,000 characters long, lists of villages and of watersheds, and villages that are asked for twice. *)
let (sizes_are @ total) (q : Question_spec.question) :
    {u : unit | let k = q.Question_spec.kind in let one = Cell_spec.lines_in q.Question_spec.table1 in let two = Cell_spec.lines_in q.Question_spec.table2 in let long = if k === 6Z || k === 12Z then 100_000Z else 1_000Z in
      Question_spec.sizes_right q === (Bigint.( <= ) (Cell_spec.how_many one) (if k === 4Z then 10_000Z else if k === 11Z then 1_000Z else 10_000_000Z) && Bigint.( <= ) (Cell_spec.how_many two) 10_000_000Z && Bigint.( <= ) (Cell_spec.how_many (Cell_spec.lines_in q.Question_spec.table3)) 10_000_000Z
        && Question_spec.all_short long one && Question_spec.all_short long two && (not (k === 6Z) || Question_spec.all_different (Question_spec.asked one)))} =
  Question_spec.sizes_right_def q; Question_spec.most_lines_def q.Question_spec.kind; Question_spec.most_in_bag_def q.Question_spec.kind
let (short_is @ total) (most : Bigint.t) (x : Cell_spec.line) (l : Cell_spec.line list) (a : Bigint.t list) :
    {u : unit | Question_spec.all_short most (x :: l) === (Question_spec.is_short most x.Cell_spec.one && Question_spec.is_short most x.Cell_spec.two && Question_spec.all_short most l) && Question_spec.is_short most (Cell_spec.Full a) === Bigint.( <= ) (Cell_spec.length a) most && Question_spec.is_short most Cell_spec.Blank} =
  Question_spec.all_short_def most (x :: l); Question_spec.is_short_def most (Cell_spec.Full a); Question_spec.is_short_def most Cell_spec.Blank
(* What may stand in number [j] of a line of a table. [fits_is] says what a range means: M is in With_gaps. *)
let (ranges_are @ total) (j : Bigint.t) :
    {u : unit | let r (kind : Bigint.t) (table : Bigint.t) (j : Bigint.t) = Question_spec.range_of kind table j in let people = Question_spec.With_gaps (0Z, 100_000_000Z) in let key = Question_spec.Always (1Z, 1_000_000_000Z) in
      r 4Z 1Z 0Z === Question_spec.Always (1_900Z, 2_201Z) && r 4Z 1Z 1Z === Question_spec.Always (1Z, 12Z) && r 4Z 1Z 2Z === Question_spec.Always (1Z, 31Z) && r 4Z 1Z 3Z === Question_spec.Always (1Z, 31Z) && r 4Z 1Z 4Z === Question_spec.With_gaps (-1_000_000_000Z, 1_000_000_000Z)
      && r 5Z 1Z j === Question_spec.With_gaps (-1_000_000_000Z, 1_000_000_000Z) && r 5Z 2Z 0Z === key && r 5Z 2Z 1Z === people && r 5Z 2Z 2Z === people && r 5Z 2Z 3Z === people
      && r 6Z 1Z j === key && r 6Z 2Z 0Z === Question_spec.From 1Z && r 6Z 3Z 0Z === Question_spec.From 1Z && r 6Z 3Z 1Z === Question_spec.With_gaps (0Z, 1Z)
      && r 7Z 1Z 0Z === Question_spec.With_gaps (0Z, 1_000_000Z) && r 7Z 1Z 1Z === Question_spec.With_gaps (0Z, 1_000_000Z) && r 7Z 1Z 2Z === Question_spec.With_gaps (-1Z, 1Z)
      && r 8Z 1Z j === Question_spec.With_gaps (0Z, 1_000_000_000Z) && r 9Z 1Z j === Question_spec.With_gaps (0Z, 20_015_114Z) && r 11Z 1Z j === Question_spec.With_gaps (0Z, 1_000_000Z)
      && r 12Z 1Z 0Z === key && r 12Z 1Z 1Z === Question_spec.Always (0Z, 1Z) && r 13Z 1Z j === Question_spec.With_gaps (0Z, 10_000_000Z) && r 14Z 1Z j === Question_spec.With_gaps (0Z, 100_000_000_000Z)
      && r 15Z 1Z 0Z === Question_spec.Always (1Z, 2Z) && r 15Z 1Z 1Z === Question_spec.With_gaps (1Z, 5Z) && r 15Z 1Z 2Z === Question_spec.Always (0Z, 1Z)} =
  Question_spec.range_of_def 4Z 1Z 0Z; Question_spec.range_of_def 4Z 1Z 1Z; Question_spec.range_of_def 4Z 1Z 2Z; Question_spec.range_of_def 4Z 1Z 3Z; Question_spec.range_of_def 4Z 1Z 4Z; Question_spec.range_of_def 5Z 1Z j; Question_spec.range_of_def 5Z 2Z 0Z; Question_spec.range_of_def 5Z 2Z 1Z; Question_spec.range_of_def 5Z 2Z 2Z; Question_spec.range_of_def 5Z 2Z 3Z;
  Question_spec.range_of_def 6Z 1Z j; Question_spec.range_of_def 6Z 2Z 0Z; Question_spec.range_of_def 6Z 3Z 0Z; Question_spec.range_of_def 6Z 3Z 1Z; Question_spec.range_of_def 7Z 1Z 0Z; Question_spec.range_of_def 7Z 1Z 1Z; Question_spec.range_of_def 7Z 1Z 2Z; Question_spec.range_of_def 8Z 1Z j; Question_spec.range_of_def 9Z 1Z j; Question_spec.range_of_def 11Z 1Z j;
  Question_spec.range_of_def 12Z 1Z 0Z; Question_spec.range_of_def 12Z 1Z 1Z; Question_spec.range_of_def 13Z 1Z j; Question_spec.range_of_def 14Z 1Z j; Question_spec.range_of_def 15Z 1Z 0Z; Question_spec.range_of_def 15Z 1Z 1Z; Question_spec.range_of_def 15Z 1Z 2Z
let (fits_is @ total) (low : Bigint.t) (high : Bigint.t) (v : Bigint.t) :
    {u : unit | let within = Bigint.( <= ) low v && Bigint.( <= ) v high in Question_spec.fits (Question_spec.Always (low, high)) v === within && Question_spec.fits (Question_spec.With_gaps (low, high)) v === (v === (-1_000_000_000_000Z) || within) && Question_spec.fits (Question_spec.From low) v === Bigint.( <= ) low v} =
  Question_spec.fits_def (Question_spec.Always (low, high)) v; Question_spec.fits_def (Question_spec.With_gaps (low, high)) v; Question_spec.fits_def (Question_spec.From low) v; Question_spec.from_to_def low v high
(* The watersheds of a pattern are from 1 to W, and its list is not M. The bags of the other sections have no range. *)
let (bags_are @ total) (kind : {k : Bigint.t | not (k === 12Z)}) (last : Bigint.t) (b : Cell_spec.bag) (v : Bigint.t) (l : Bigint.t list) :
    {u : unit | Question_spec.bag_right kind last b && not (Question_spec.bag_right 12Z last Cell_spec.Blank) && Question_spec.bag_right 12Z last (Cell_spec.Full []) && Question_spec.bag_right 12Z last (Cell_spec.Full (v :: l)) === (Bigint.( <= ) 1Z v && Bigint.( <= ) v last && Question_spec.bag_right 12Z last (Cell_spec.Full l))} =
  Question_spec.bag_right_def kind last b; Question_spec.bag_right_def 12Z last Cell_spec.Blank; Question_spec.bag_right_def 12Z last (Cell_spec.Full []); Question_spec.bag_right_def 12Z last (Cell_spec.Full (v :: l)); Question_spec.bag_right_def 12Z last (Cell_spec.Full l);
  Question_spec.all_from_to_def 1Z last []; Question_spec.all_from_to_def 1Z last (v :: l); Question_spec.from_to_def 1Z v last
(* {1 Tables of names}  The names of the months and of the kinds of works are written out in words.ml, w_month_name_is and w_kind_name_is. *)
(* The kind of a work is the number of the first name of the seven that its cleaned text is, and 0 for none. *)
let (kinds_are @ total) (l : Bigint.t list) :
    {u : unit | let is (k : Bigint.t) = Words_spec.tidy l === Words_spec.kind_name k in Words_spec.kind_of Cell_spec.Blank = 0Z && Words_spec.kind_of (Cell_spec.Full l) === (if is 1Z then 1Z else if is 2Z then 2Z else if is 3Z then 3Z else if is 4Z then 4Z else if is 5Z then 5Z else if is 6Z then 6Z else if is 7Z then 7Z else 0Z)} =
  let t = Words_spec.tidy l in Words_spec.kind_of_def Cell_spec.Blank; Words_spec.kind_of_def (Cell_spec.Full l);
  let one (k : Bigint.t) : {u : unit | Words_spec.kind_from k t === (if Bigint.( > ) k 7Z then 0Z else if Words_spec.kind_name k === t then k else Words_spec.kind_from (Bigint.( + ) k 1Z) t)} = Words_spec.kind_from_def k t; Name_laws.same_is (Words_spec.kind_name k) t in
  one 1Z; one 2Z; one 3Z; one 4Z; one 5Z; one 6Z; one 7Z; one 8Z
(* The names of section 8, and the texts without a name of section 10. *)
let (classes_are @ total) (l : Bigint.t list) :
    {u : unit | let t = Words_spec.tidy l in let f = Words_spec.class_by_name (Cell_spec.Full l) in (Words_spec.class_by_name Cell_spec.Blank).Cell_spec.why = 4Z
      && (if t === [] || t === [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] (* no data *) then f.Cell_spec.why = 4Z else if t === [ 104Z; 105Z; 103Z; 104Z ] (* high *) then f.Cell_spec.why = 0Z && f.Cell_spec.v = 1Z else if t === [ 109Z; 101Z; 100Z; 105Z; 117Z; 109Z ] (* medium *) then f.Cell_spec.why = 0Z && f.Cell_spec.v = 2Z else if t === [ 108Z; 111Z; 119Z ] (* low *) then f.Cell_spec.why = 0Z && f.Cell_spec.v = 3Z else f.Cell_spec.why = 6Z)} =
  let t = Words_spec.tidy l in Words_spec.class_by_name_def Cell_spec.Blank; Words_spec.class_by_name_def (Cell_spec.Full l); Words_spec.no_data_def (); Cell_spec.missing_def 4Z; Cell_spec.missing_def 6Z; Cell_spec.known_def 1Z; Cell_spec.known_def 2Z; Cell_spec.known_def 3Z;
  Name_laws.same_is [] t; Name_laws.same_is (Words_spec.no_data ()) t; Name_laws.same_is [ 104Z; 105Z; 103Z; 104Z ] t; Name_laws.same_is [ 109Z; 101Z; 100Z; 105Z; 117Z; 109Z ] t; Name_laws.same_is [ 108Z; 111Z; 119Z ] t
let (nameless_are @ total) (t : Bigint.t list) : {u : unit | Words_spec.is_nameless t === (t === [] || t === [ 110Z; 97Z ] (* na *) || t === [ 110Z; 47Z; 97Z ] (* n/a *) || t === [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] (* no data *))} =
  Words_spec.is_nameless_def t; Words_spec.no_data_def (); Name_laws.same_is [] t; Name_laws.same_is [ 110Z; 97Z ] t; Name_laws.same_is [ 110Z; 47Z; 97Z ] t; Name_laws.same_is (Words_spec.no_data ()) t
(* Section 1: the signs that cleaning changes, with every other sign as it is. *)
let (signs_are @ total) (c : Bigint.t) :
    {u : unit | Words_spec.plain_sign c === (if Bigint.( <= ) 65Z c && Bigint.( <= ) c 90Z then Bigint.( + ) c 32Z else if c === 9Z || c === 10Z || c === 13Z || c === 45Z || c === 95Z then 32Z else c)} = Words_spec.plain_sign_def c
(* {1 The types}  A type could carry a condition, and then a law about all its things would be about the few that it leaves. A thing of each type that a law
   ranges over can be made from any parts, and those with several forms have no others than these. *)
let (any_characters @ total) (l : char iarray) : {r : Text_spec.characters | r === l} = l
let (any_text @ total) (l : int list) : {r : Text_spec.text | r === l} = l
let (any_word @ total) (v : Bigint.t option) : {r : Question_spec.word | r === v} = v
let (any_sort @ total) (d : Bigint.t) : Text_laws.sort list = [ Text_laws.Between; Text_laws.Feed; Text_laws.Minus; Text_laws.Digit d; Text_laws.Other ]
let (forms_of_sorts @ total) (s : Text_laws.sort) : int = match s with Text_laws.Between -> 0 | Text_laws.Feed -> 1 | Text_laws.Minus -> 2 | Text_laws.Digit _ -> 3 | Text_laws.Other -> 4
let (any_place @ total) (from : int) : {r : Program.place | r.Program.from = from} = { Program.from }
let (any_step @ total) (t : Text_spec.text) (p : Program.place) : Program.step list = [ Program.Done; Program.Line (t, p) ]
let (any_bag @ total) (l : Bigint.t list) : Cell_spec.bag list = [ Cell_spec.Blank; Cell_spec.Full l ]
let (forms_of_bags @ total) (b : Cell_spec.bag) : int = match b with Cell_spec.Blank -> 0 | Cell_spec.Full _ -> 1
let (any_line @ total) (nums : Bigint.t list) (one : Cell_spec.bag) (two : Cell_spec.bag) (odd : bool) : {r : Cell_spec.line | r.Cell_spec.nums === nums && r.Cell_spec.one === one && r.Cell_spec.two === two && r.Cell_spec.odd = odd} = { Cell_spec.nums; one; two; odd }
let (any_layer @ total) (l : Cell_spec.line list) : Cell_spec.layer list = [ Cell_spec.Absent; Cell_spec.Lines l ]
let (forms_of_layers @ total) (l : Cell_spec.layer) : int = match l with Cell_spec.Absent -> 0 | Cell_spec.Lines _ -> 1
let (any_figure @ total) (v : Bigint.t) (why : Bigint.t) : {r : Cell_spec.figure | r.Cell_spec.v = v && r.Cell_spec.why = why} = { Cell_spec.v; why }
let (any_front @ total) (v : Bigint.t) (l : Bigint.t list) : Words_spec.front list = [ Words_spec.Front (v, l); Words_spec.Not ]
let (any_date @ total) (y : Bigint.t) (m : Bigint.t) (d : Bigint.t) : Words_spec.date list = [ Words_spec.Date (y, m, d); Words_spec.No_date ]
let (any_period @ total) (first : Bigint.t) (behind : Bigint.t) (value : Cell_spec.figure) : {r : Rule_spec.period | r.Rule_spec.days === { Rule_spec.first; behind } && r.Rule_spec.value === value} = { Rule_spec.days = { Rule_spec.first; behind }; value }
let (any_fraction @ total) (a : Bigint.t) (b : Bigint.t) : {r : Rule_spec.fraction | r.Rule_spec.over_ = a && r.Rule_spec.under = b} = { Rule_spec.over_ = a; under = b }
let (any_village @ total) (number : Bigint.t) (p : Cell_spec.figure) (a : Cell_spec.figure) (b : Cell_spec.figure) (level : Cell_spec.figure) : {r : Rule_spec.village | r.Rule_spec.number = number && r.Rule_spec.p === p && r.Rule_spec.a === a && r.Rule_spec.b === b && r.Rule_spec.level === level} = { Rule_spec.number; p; a; b; level }
let (any_mark @ total) (of_ : Cell_spec.figure) (k : Bigint.t) (n : Bigint.t) : {r : Rule_spec.mark | r.Rule_spec.of_ === of_ && r.Rule_spec.k = k && r.Rule_spec.n = n} = { Rule_spec.of_; k; n }
let (any_question @ total) (kind : Bigint.t) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) (d : Bigint.t) (e : Bigint.t) (odd_ : bool) (one : Cell_spec.layer) (two : Cell_spec.layer) (three : Cell_spec.layer) :
    {r : Question_spec.question | r.Question_spec.kind = kind && r.Question_spec.a = a && r.Question_spec.b = b && r.Question_spec.c = c && r.Question_spec.d = d && r.Question_spec.e = e && r.Question_spec.odd_ = odd_ && r.Question_spec.table1 === one && r.Question_spec.table2 === two && r.Question_spec.table3 === three} =
  { Question_spec.kind; a; b; c; d; e; odd_; table1 = one; table2 = two; table3 = three }
let (any_split @ total) (a : Question_spec.word list) (b : Question_spec.word list) : Question_spec.split list = [ Question_spec.Split (a, b); Question_spec.Short ]
let (any_read @ total) (b : Cell_spec.bag) (odd : bool) (x : Cell_spec.line) (xs : Cell_spec.line list) (t : Cell_spec.layer) (l : Question_spec.word list) : Question_spec.bag_read * Question_spec.line_read * Question_spec.lines_read * Question_spec.layer_read = (Question_spec.Bag (b, odd, l), Question_spec.Line (x, l), Question_spec.Lines_of (xs, l), Question_spec.Layer (t, l))
let (any_range @ total) (low : Bigint.t) (high : Bigint.t) : Question_spec.range list = [ Question_spec.Always (low, high); Question_spec.With_gaps (low, high); Question_spec.From low ]
let (forms_of_ranges @ total) (r : Question_spec.range) : int = match r with Question_spec.Always (_, _) -> 0 | Question_spec.With_gaps (_, _) -> 1 | Question_spec.From _ -> 2
let (any_day @ total) (year : Bigint.t) (month : Bigint.t) (date : Bigint.t) : {r : Plain.day | r.Plain.year = year && r.Plain.month = month && r.Plain.date = date} = { Plain.year; month; date }
let (any_view @ total) (l : Bigint.t option list) (p : Bigint.t) (g : Bigint.t) (h : Bigint.t) (key : Bigint.t) : {r : Plain.view | r.Plain.l === l && r.Plain.p = p && r.Plain.g = g && r.Plain.h = h && r.Plain.key = key} = { Plain.l; p; g; h; key }
END
# What each word of the second statement and of the definition means, as an equation for all values: the three files plain*.ml, the four files of the
# definition, whole_laws.ml, and in letters.ml the words about characters, which are numbers of the machine. So a word that says less, or that says
# something else in the definition and in the second statement alike, ends the build. Only Bigint of the library of OCaml is opened, for its signs.
cat > build/village_texts/words.ml <<'END'
open Bigint
(* plain.ml *)
let (p_gone_is @ total) (u : unit) : {r_ : unit | Plain.gone u === (-1_000_000_000_000Z)} = ()
let (p_amount_is @ total) (l : t option list) : {r_ : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)} = Plain.amount_def l
let (p_number_at_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain.number_at l i === (match l with [] -> 0Z | w :: rest -> if i <= 0Z then (match w with None -> Plain.gone () | Some v -> v) else Plain.number_at rest (i - 1Z))} = Plain.number_at_def l i
let (p_odd_at_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain.odd_at l i === (match l with [] -> false | w :: rest -> if i <= 0Z then (match w with None -> true | Some _ -> false) else Plain.odd_at rest (i - 1Z))} = Plain.odd_at_def l i
let (p_size_is @ total) (a : t list) : {r_ : unit | Plain.size a === (match a with [] -> 0Z | _ :: rest -> Plain.size rest + 1Z)} = Plain.size_def a
let (p_out_is @ total) (a : t list) (i : t) : {r_ : unit | Plain.out a i === (match a with [] -> 0Z | v :: rest -> if i <= 0Z then v else Plain.out rest (i - 1Z))} = Plain.out_def a i
let (p_outside_is @ total) (low : t) (v : t) (high : t) : {r_ : unit | Plain.outside low v high === (v < low || high < v)} = ()
let (p_behind_bag_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain.behind_bag l p === (if Plain.amount l <= p || Plain.odd_at l p then -1Z
  else if Plain.number_at l p = Plain.gone () then p + 1Z
  else if Plain.number_at l p < 0Z || Plain.amount l < p + 1Z + Plain.number_at l p then -1Z
  else p + 1Z + Plain.number_at l p)} = Plain.behind_bag_def l p
let (p_behind_line_is @ total) (l : t option list) (p : t) (g : t) (h : t) : {r_ : unit | Plain.behind_line l p g h === (if Plain.amount l < p + g then -1Z
  else if h = 0Z then p + g
  else if h = 1Z || Plain.behind_bag l (p + g) < 0Z then Plain.behind_bag l (p + g)
  else Plain.behind_bag l (Plain.behind_bag l (p + g)))} = Plain.behind_line_def l p g h
let (p_behind_lines_is @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) : {r_ : unit | Plain.behind_lines l p g h m === (if m <= 0Z then p else let next = Plain.behind_line l p g h in if next < 0Z then -1Z else Plain.behind_lines l next g h (m - 1Z))} = Plain.behind_lines_def l p g h m
let (p_behind_table_is @ total) (l : t option list) (p : t) (g : t) (h : t) : {r_ : unit | Plain.behind_table l p g h === (if p < 0Z || Plain.amount l <= p || Plain.odd_at l p then -1Z
  else if Plain.number_at l p = 0Z then p + 1Z
  else if Plain.number_at l p <> 1Z || Plain.amount l <= p + 1Z || Plain.odd_at l (p + 1Z) || Plain.number_at l (p + 1Z) < 0Z then -1Z
  else Plain.behind_lines l (p + 2Z) g h (Plain.number_at l (p + 1Z)))} = Plain.behind_table_def l p g h
let (p_numbers_in_is @ total) (kind : t) (table : t) : {r_ : unit | Plain.numbers_in kind table === (if table = 3Z then (if kind = 6Z then 2Z else 1Z)
  else if table = 2Z then (if kind = 5Z then 4Z else 1Z)
  else if kind = 3Z || kind = 10Z then 0Z
  else if kind = 5Z || kind = 6Z || kind = 8Z || kind = 11Z || kind = 14Z then 1Z
  else if kind = 9Z || kind = 12Z then 2Z
  else if kind = 7Z || kind = 15Z then 3Z
  else if kind = 13Z then 4Z
  else 5Z)} = Plain.numbers_in_def kind table
let (p_bags_in_is @ total) (kind : t) (table : t) : {r_ : unit | Plain.bags_in kind table === (if table = 3Z then 0Z else if table = 2Z then (if kind = 6Z then 1Z else 0Z) else if kind = 3Z || kind = 10Z then 2Z else if kind = 8Z || kind = 12Z then 1Z else 0Z)} = Plain.bags_in_def kind table
let (p_second_is @ total) (l : t option list) : {r_ : unit | Plain.second l === (let kind = Plain.number_at l 0Z in Plain.behind_table l 6Z (Plain.numbers_in kind 1Z) (Plain.bags_in kind 1Z))} = Plain.second_def l
let (p_third_is @ total) (l : t option list) : {r_ : unit | Plain.third l === (let kind = Plain.number_at l 0Z in Plain.behind_table l (Plain.second l) (Plain.numbers_in kind 2Z) (Plain.bags_in kind 2Z))} = Plain.third_def l
let (p_line_count_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain.line_count l p === (if Plain.number_at l p = 0Z then 0Z else Plain.number_at l (p + 1Z))} = Plain.line_count_def l p
let (p_some_no_character_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.some_no_character l i stop === (i < stop && (Plain.outside 0Z (Plain.number_at l i) 1_114_111Z || (55_295Z < Plain.number_at l i && Plain.number_at l i < 57_344Z) || Plain.some_no_character l (i + 1Z) stop))} = Plain.some_no_character_def l i stop
let (p_some_no_text_is @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) : {r_ : unit | Plain.some_no_text l p g h m === (0Z < m
  && (let q = Plain.behind_bag l (p + g) in
  Plain.some_no_character l (p + g + 1Z) q || (h = 2Z && Plain.some_no_character l (q + 1Z) (Plain.behind_bag l q)) || Plain.some_no_text l (Plain.behind_line l p g h) g h (m - 1Z)))} = Plain.some_no_text_def l p g h m
let (p_is_question_is @ total) (l : t option list) : {r_ : unit | Plain.is_question l === (let kind = Plain.number_at l 0Z in let v (i : t) = Plain.number_at l i in let z = Plain.third l in
  not (Plain.odd_at l 0Z) && not (Plain.outside 3Z kind 15Z)
  && (v 1Z = 0Z || not (kind = 3Z || kind = 10Z || kind = 13Z || kind = 14Z))
  && (v 2Z = 0Z || kind = 4Z || kind = 5Z || kind = 6Z || kind = 8Z || kind = 9Z)
  && ((v 3Z = 0Z && v 4Z = 0Z) || kind = 4Z || kind = 5Z || kind = 8Z) && (v 5Z = 0Z || kind = 4Z)
  && Plain.behind_table l z (Plain.numbers_in kind 3Z) (Plain.bags_in kind 3Z) = Plain.amount l
  && (v 6Z = 1Z || kind = 12Z) && (v (Plain.second l) = 0Z || kind = 5Z || kind = 6Z) && (v z = 0Z || kind = 6Z)
  && not ((kind = 3Z || kind = 8Z || kind = 10Z) && Plain.some_no_text l 8Z (Plain.numbers_in kind 1Z) (Plain.bags_in kind 1Z) (Plain.line_count l 6Z)))} = Plain.is_question_def l
let (p_is_long_year_is @ total) (y : t) : {r_ : unit | Plain.is_long_year y === (if y mod 100Z = 0Z then y mod 400Z = 0Z else y mod 4Z = 0Z)} = Plain.is_long_year_def y
let (p_is_last_is @ total) (x : Plain.day) : {r_ : unit | Plain.is_last x === (if x.month = 2Z then x.date = (if Plain.is_long_year x.year then 29Z else 28Z) else x.date = (if x.month = 4Z || x.month = 6Z || x.month = 9Z || x.month = 11Z then 30Z else 31Z))} = Plain.is_last_def x
let (p_next_day_is @ total) (x : Plain.day) : {r_ : unit | Plain.next_day x === (if not (Plain.is_last x) then { Plain.year = x.year; month = x.month; date = x.date + 1Z } else if x.month = 12Z then { Plain.year = x.year + 1Z; month = 1Z; date = 1Z } else { Plain.year = x.year; month = x.month + 1Z; date = 1Z })} = Plain.next_day_def x
let (p_is_day_is @ total) (x : Plain.day) : {r_ : unit | Plain.is_day x === (not (Plain.outside 1Z x.month 12Z) && 1Z <= x.date
  && (x.date <= 28Z || (x.date = 29Z && (x.month <> 2Z || Plain.is_long_year x.year)) || (x.date = 30Z && x.month <> 2Z)
  || (x.date = 31Z && (x.month = 1Z || x.month = 3Z || x.month = 5Z || x.month = 7Z || x.month = 8Z || x.month = 10Z || x.month = 12Z))))} = Plain.is_day_def x
let (p_days_later_is @ total) (x : Plain.day) (n : t) : {r_ : unit | Plain.days_later x n === (if n <= 0Z then x else Plain.days_later (Plain.next_day x) (n - 1Z))} = Plain.days_later_def x n
let (p_is_earlier_is @ total) (x : Plain.day) (y : Plain.day) : {r_ : unit | Plain.is_earlier x y === (x.year < y.year || (x.year = y.year && (x.month < y.month || (x.month = y.month && x.date < y.date))))} = Plain.is_earlier_def x y
let (p_day_at_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain.day_at l p === ({ Plain.year = Plain.number_at l p; month = Plain.number_at l (p + 1Z); date = Plain.number_at l (p + 2Z) })} = Plain.day_at_def l p
let (p_bad_argument_is @ total) (l : t option list) : {r_ : unit | Plain.bad_argument l === (let kind = Plain.number_at l 0Z in let v (i : t) = Plain.number_at l i in
  Plain.odd_at l 1Z || Plain.odd_at l 2Z || Plain.odd_at l 3Z || Plain.odd_at l 4Z || Plain.odd_at l 5Z
  || (if kind = 4Z then v 1Z <= 1_899Z || 2_201Z <= v 2Z || v 2Z < v 1Z || v 1Z + 100Z <= v 2Z || Plain.outside 0Z (v 3Z) 1Z || Plain.outside 0Z (v 4Z) 1Z || Plain.outside 0Z (v 5Z) 1Z
  else if kind = 5Z then Plain.outside 0Z (v 1Z) 10_000Z || Plain.outside 0Z (v 2Z) 10_000Z || Plain.outside 0Z (v 3Z) 1Z || Plain.outside 0Z (v 4Z) 1Z
  else if kind = 6Z then v 1Z <= 0Z || 100_001Z <= v 1Z || Plain.outside 0Z (v 2Z) 1Z
  else if kind = 7Z || kind = 11Z then v 1Z <= -1Z || 1_000_001Z <= v 1Z
  else if kind = 8Z then Plain.outside 0Z (v 1Z) 2Z || v 2Z <= -1Z || 1_000_000_001Z <= v 3Z || v 3Z < v 2Z || Plain.outside 0Z (v 4Z) 1Z
  else if kind = 9Z then v 1Z <= -1Z || 20_015_115Z <= v 1Z || v 2Z <= -1Z || 20_015_115Z <= v 2Z
  else if kind = 12Z then v 1Z <= 0Z || 100_001Z <= v 1Z
  else kind = 15Z && Plain.outside 0Z (v 1Z) 2Z))} = Plain.bad_argument_def l
let (p_some_long_is @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) (most : t) : {r_ : unit | Plain.some_long l p g h m most === (0Z < m && ((1Z <= h && most < Plain.number_at l (p + g)) || (h = 2Z && most < Plain.number_at l (Plain.behind_bag l (p + g))) || Plain.some_long l (Plain.behind_line l p g h) g h (m - 1Z) most))} = Plain.some_long_def l p g h m most
let (p_stands_in_is @ total) (l : t option list) (v : t) (i : t) (stop : t) : {r_ : unit | Plain.stands_in l v i stop === (i < stop && ((not (Plain.odd_at l i) && Plain.number_at l i = v) || Plain.stands_in l v (i + 1Z) stop))} = Plain.stands_in_def l v i stop
let (p_some_twice_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.some_twice l i stop === (i < stop && ((not (Plain.odd_at l i) && Plain.stands_in l (Plain.number_at l i) (i + 1Z) stop) || Plain.some_twice l (i + 1Z) stop))} = Plain.some_twice_def l i stop
let (p_bad_size_is @ total) (l : t option list) : {r_ : unit | Plain.bad_size l === (let kind = Plain.number_at l 0Z in let n = Plain.line_count l 6Z in let e = Plain.second l in let longest = if kind = 6Z || kind = 12Z then 100_000Z else 1_000Z in
  10_000_001Z <= n || (kind = 4Z && 10_001Z <= n) || (kind = 11Z && 1_001Z <= n) || 10_000_001Z <= Plain.line_count l e || 10_000_001Z <= Plain.line_count l (Plain.third l)
  || Plain.some_long l 8Z (Plain.numbers_in kind 1Z) (Plain.bags_in kind 1Z) n longest || Plain.some_long l (e + 2Z) (Plain.numbers_in kind 2Z) (Plain.bags_in kind 2Z) (Plain.line_count l e) longest
  || (kind = 6Z && Plain.some_twice l 8Z (8Z + n)))} = Plain.bad_size_def l
let (p_is_wrong_is @ total) (kind : t) (table : t) (j : t) (v : t) : {r_ : unit | Plain.is_wrong kind table j v === (let gap = v = Plain.gone () in
  if kind = 4Z then (if j = 0Z then Plain.outside 1_900Z v 2_201Z else if j = 1Z then Plain.outside 1Z v 12Z else if j <= 3Z then Plain.outside 1Z v 31Z else not gap && Plain.outside (-1_000_000_000Z) v 1_000_000_000Z)
  else if kind = 5Z then (if table = 1Z then not gap && Plain.outside (-1_000_000_000Z) v 1_000_000_000Z else if j = 0Z then Plain.outside 1Z v 1_000_000_000Z else not gap && Plain.outside 0Z v 100_000_000Z)
  else if kind = 6Z then (if table = 1Z then Plain.outside 1Z v 1_000_000_000Z else if j = 0Z then v <= 0Z else not (gap || v = 0Z || v = 1Z))
  else if kind = 7Z then (if j = 2Z then not (gap || v = -1Z || v = 0Z || v = 1Z) else not gap && Plain.outside 0Z v 1_000_000Z)
  else if kind = 8Z then not gap && Plain.outside 0Z v 1_000_000_000Z
  else if kind = 9Z then not gap && Plain.outside 0Z v 20_015_114Z
  else if kind = 11Z then not gap && Plain.outside 0Z v 1_000_000Z
  else if kind = 12Z then (if j = 0Z then Plain.outside 1Z v 1_000_000_000Z else not (v = 0Z || v = 1Z))
  else if kind = 13Z then not gap && Plain.outside 0Z v 10_000_000Z
  else if kind = 14Z then not gap && Plain.outside 0Z v 100_000_000_000Z
  else if j = 0Z then not (v = 1Z || v = 2Z)
  else if j = 1Z then not (gap || v = 1Z || v = 2Z || v = 3Z || v = 4Z || v = 5Z)
  else not (v = 0Z || v = 1Z))} = Plain.is_wrong_def kind table j v
let (p_some_wrong_is @ total) (l : t option list) (i : t) (stop : t) (kind : t) (table : t) (j : t) : {r_ : unit | Plain.some_wrong l i stop kind table j === (i < stop && (Plain.is_wrong kind table j (Plain.number_at l i) || Plain.some_wrong l (i + 1Z) stop kind table (j + 1Z)))} = Plain.some_wrong_def l i stop kind table j
let (p_some_odd_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain.some_odd l i stop === (i < stop && (Plain.odd_at l i || Plain.some_odd l (i + 1Z) stop))} = Plain.some_odd_def l i stop
let (p_some_outside_is @ total) (l : t option list) (i : t) (stop : t) (low : t) (high : t) : {r_ : unit | Plain.some_outside l i stop low high === (i < stop && (Plain.outside low (Plain.number_at l i) high || Plain.some_outside l (i + 1Z) stop low high))} = Plain.some_outside_def l i stop low high
let (p_bad_lines_is @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) (kind : t) (table : t) : {r_ : unit | Plain.bad_lines l p g h m kind table === (0Z < m
  && (let next = Plain.behind_line l p g h in
  Plain.some_odd l p next || Plain.some_wrong l p (p + g) kind table 0Z
  || (kind = 12Z && (Plain.number_at l (p + g) = Plain.gone () || Plain.some_outside l (p + g + 1Z) next 1Z (Plain.number_at l 1Z)))
  || Plain.bad_lines l next g h (m - 1Z) kind table))} = Plain.bad_lines_def l p g h m kind table
let (p_some_no_day_is @ total) (l : t option list) (p : t) (m : t) : {r_ : unit | Plain.some_no_day l p m === (0Z < m && (not (Plain.is_day (Plain.day_at l p)) || Plain.some_no_day l (p + 5Z) (m - 1Z)))} = Plain.some_no_day_def l p m
let (p_some_too_early_is @ total) (l : t option list) (p : t) (m : t) : {r_ : unit | Plain.some_too_early l p m === (1Z < m && (Plain.is_earlier (Plain.day_at l (p + 5Z)) (Plain.days_later (Plain.day_at l p) (Plain.number_at l (p + 3Z))) || Plain.some_too_early l (p + 5Z) (m - 1Z)))} = Plain.some_too_early_def l p m
let (p_bad_range_is @ total) (l : t option list) : {r_ : unit | Plain.bad_range l === (let kind = Plain.number_at l 0Z in let n = Plain.line_count l 6Z in let e = Plain.second l in let z = Plain.third l in
  Plain.bad_lines l 8Z (Plain.numbers_in kind 1Z) (Plain.bags_in kind 1Z) n kind 1Z || Plain.bad_lines l (e + 2Z) (Plain.numbers_in kind 2Z) (Plain.bags_in kind 2Z) (Plain.line_count l e) kind 2Z
  || Plain.bad_lines l (z + 2Z) (Plain.numbers_in kind 3Z) (Plain.bags_in kind 3Z) (Plain.line_count l z) kind 3Z || (kind = 4Z && (Plain.some_no_day l 8Z n || Plain.some_too_early l 8Z n)))} = Plain.bad_range_def l
let (p_is_refused_is @ total) (l : t option list) (why : t) : {r_ : unit | Plain.is_refused l why === ((why = 11Z && Plain.bad_argument l) || (why = 12Z && Plain.bad_size l && not (Plain.bad_argument l)) || (why = 13Z && Plain.bad_range l && not (Plain.bad_size l) && not (Plain.bad_argument l)))} = Plain.is_refused_def l why
let (p_is_accepted_is @ total) (l : t option list) : {r_ : unit | Plain.is_accepted l === (not (Plain.bad_argument l || Plain.bad_size l || Plain.bad_range l))} = Plain.is_accepted_def l
let (p_last_line_is @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) (key : t) : {r_ : unit | Plain.last_line l p g h m key === (if m <= 0Z then -1Z else let later = Plain.last_line l (Plain.behind_line l p g h) g h (m - 1Z) key in if 0Z <= later then later else if Plain.number_at l p = key then p else -1Z)} = Plain.last_line_def l p g h m key
let (p_home_is @ total) (v : Plain.view) : {r_ : unit | Plain.home v === (if Plain.number_at v.l v.p = 0Z then -1Z else Plain.last_line v.l (v.p + 2Z) v.g v.h (Plain.number_at v.l (v.p + 1Z)) v.key)} = Plain.home_def v
let (p_some_other_is @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) (key : t) (j : t) (x : t) : {r_ : unit | Plain.some_other l p g h m key j x === (0Z < m && ((Plain.number_at l p = key && Plain.number_at l (p + j) <> x) || Plain.some_other l (Plain.behind_line l p g h) g h (m - 1Z) key j x))} = Plain.some_other_def l p g h m key j x
let (p_seen_is @ total) (v : Plain.view) (j : t) : {r_ : unit | Plain.seen v j === (Plain.number_at v.l (Plain.home v + j))} = Plain.seen_def v j
let (p_why_is @ total) (v : Plain.view) (j : t) : {r_ : unit | Plain.why v j === (if Plain.number_at v.l v.p = 0Z then 1Z
  else if Plain.home v < 0Z then 2Z
  else if Plain.some_other v.l (v.p + 2Z) v.g v.h (Plain.number_at v.l (v.p + 1Z)) v.key j (Plain.seen v j) then 3Z
  else if Plain.seen v j = Plain.gone () then 4Z
  else 0Z)} = Plain.why_def v j
let (p_same_run_is @ total) (l : t option list) (p : t) (q : t) (n : t) : {r_ : unit | Plain.same_run l p q n === (n <= 0Z || (Plain.number_at l p = Plain.number_at l q && Plain.same_run l (p + 1Z) (q + 1Z) (n - 1Z)))} = Plain.same_run_def l p q n
let (p_some_other_bag_is @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) (key : t) (q : t) : {r_ : unit | Plain.some_other_bag l p g h m key q === (0Z < m && ((Plain.number_at l p = key && not (Plain.same_run l (p + g) q (Plain.behind_bag l q - q))) || Plain.some_other_bag l (Plain.behind_line l p g h) g h (m - 1Z) key q))} = Plain.some_other_bag_def l p g h m key q
let (p_is_listed_is @ total) (v : Plain.view) : {r_ : unit | Plain.is_listed v === (0Z <= Plain.home v && Plain.number_at v.l (Plain.home v + v.g) <> Plain.gone () && not (Plain.some_other_bag v.l (v.p + 2Z) v.g v.h (Plain.number_at v.l (v.p + 1Z)) v.key (Plain.home v + v.g)))} = Plain.is_listed_def v
let (p_is_among_is @ total) (l : t option list) (x : t) (i : t) (stop : t) : {r_ : unit | Plain.is_among l x i stop === (i < stop && (Plain.number_at l i = x || Plain.is_among l x (i + 1Z) stop))} = Plain.is_among_def l x i stop
let (p_lists_is @ total) (v : Plain.view) (x : t) : {r_ : unit | Plain.lists v x === (Plain.is_listed v && (let q = Plain.home v + v.g in Plain.is_among v.l x (q + 1Z) (Plain.behind_bag v.l q)))} = Plain.lists_def v x
let (p_is_figure_is @ total) (a : t list) (o : t) (reason : t) (v : t) : {r_ : unit | Plain.is_figure a o reason v === (Plain.out a (o + 1Z) = reason && Plain.out a o = (if reason = 0Z then v else Plain.gone ()))} = Plain.is_figure_def a o reason v
let (p_is_nearest_is @ total) (p : t) (q : t) (r : t) : {r_ : unit | Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)} = Plain.is_nearest_def p q r
let (p_is_quotient_is @ total) (a : t list) (o : t) (reason : t) (p : t) (q : t) : {r_ : unit | Plain.is_quotient a o reason p q === (Plain.out a (o + 1Z) = reason && (if reason = 0Z then Plain.is_nearest p q (Plain.out a o) else Plain.out a o = Plain.gone ()))} = Plain.is_quotient_def a o reason p q
let (p_or_else_is @ total) (r : t) (s : t) : {r_ : unit | Plain.or_else r s === (if r = 0Z then s else r)} = ()
let (p_why_gaps_is @ total) (gaps : t) (n : t) (k : t) (first : t) : {r_ : unit | Plain.why_gaps gaps n k first === (if n = 0Z then 5Z else if k = n || (gaps = 1Z && 1Z <= k) then 0Z else first)} = ()
(* plain_texts.ml *)
let (t_is_gap_is @ total) (c : t) : {r_ : unit | Plain_texts.is_gap c === (c = 32Z || c = 45Z || c = 95Z || c = 13Z || (9Z <= c && c <= 10Z))} = Plain_texts.is_gap_def c
let (t_small_of_is @ total) (c : t) : {r_ : unit | Plain_texts.small_of c === (if Plain.outside 65Z c 90Z then c else 97Z + (c - 65Z))} = Plain_texts.small_of_def c
let (t_past_gaps_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain_texts.past_gaps l i stop === (if i < stop && Plain_texts.is_gap (Plain.number_at l i) then Plain_texts.past_gaps l (i + 1Z) stop else i)} = Plain_texts.past_gaps_def l i stop
let (t_reads_is @ total) (l : t option list) (i : t) (stop : t) (name : t list) (state : t) : {r_ : unit | Plain_texts.reads l i stop name state === (if stop <= i then (match name with [] -> true | _ -> false)
  else
  let c = Plain.number_at l i in
  if Plain_texts.is_gap c then Plain_texts.reads l (i + 1Z) stop name (if state = 0Z then 0Z else 2Z)
  else
  match name with
  | [] -> false
  | d :: rest -> if state = 2Z then (d = 32Z && (match rest with [] -> false | e :: rest -> Plain_texts.small_of c = e && Plain_texts.reads l (i + 1Z) stop rest 1Z)) else Plain_texts.small_of c = d && Plain_texts.reads l (i + 1Z) stop rest 1Z)} = Plain_texts.reads_def l i stop name state
let (t_no_data__is @ total) (u : unit) : {r_ : unit | Plain_texts.no_data_ u === ([ 96Z + 14Z; 96Z + 15Z; 32Z; 96Z + 4Z; 96Z + 1Z; 96Z + 20Z; 96Z + 1Z ] (* no data *))} = Plain_texts.no_data__def u
let (t_past_spaces_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain_texts.past_spaces l i stop === (if i < stop && Plain.number_at l i = 32Z then Plain_texts.past_spaces l (i + 1Z) stop else i)} = Plain_texts.past_spaces_def l i stop
let (t_without_spaces_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain_texts.without_spaces l i stop === (if i < stop && Plain.number_at l (stop - 1Z) = 32Z then Plain_texts.without_spaces l i (stop - 1Z) else stop)} = Plain_texts.without_spaces_def l i stop
let (t_run_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain_texts.run l i stop === (if i < stop && not (Plain.outside 48Z (Plain.number_at l i) 57Z) then 1Z + Plain_texts.run l (i + 1Z) stop else 0Z)} = Plain_texts.run_def l i stop
let (t_worth_of_is @ total) (l : t option list) (i : t) (n : t) : {r_ : unit | Plain_texts.worth_of l i n === (if n <= 0Z then 0Z else 10Z * Plain_texts.worth_of l i (n - 1Z) + Plain.number_at l (i + n - 1Z) - 48Z)} = Plain_texts.worth_of_def l i n
let (t_sign_at_is @ total) (l : t option list) (i : t) (stop : t) (c : t) : {r_ : unit | Plain_texts.sign_at l i stop c === (i < stop && Plain.number_at l i = c)} = Plain_texts.sign_at_def l i stop c
let (t_is_letter_is @ total) (c : t) (n : t) : {r_ : unit | Plain_texts.is_letter c n === (c = 64Z + n || c = 96Z + n)} = Plain_texts.is_letter_def c n
let (t_three_letters_is @ total) (l : t option list) (i : t) (a : t) (b : t) (c : t) : {r_ : unit | Plain_texts.three_letters l i a b c === (Plain_texts.is_letter (Plain.number_at l i) a && Plain_texts.is_letter (Plain.number_at l (i + 1Z)) b && Plain_texts.is_letter (Plain.number_at l (i + 2Z)) c)} = Plain_texts.three_letters_def l i a b c
let (t_month_named_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain_texts.month_named l i === (if Plain_texts.three_letters l i 10Z 1Z 14Z then 1Z
  else if Plain_texts.three_letters l i 6Z 5Z 2Z then 2Z
  else if Plain_texts.three_letters l i 13Z 1Z 18Z then 3Z
  else if Plain_texts.three_letters l i 1Z 16Z 18Z then 4Z
  else if Plain_texts.three_letters l i 13Z 1Z 25Z then 5Z
  else if Plain_texts.three_letters l i 10Z 21Z 14Z then 6Z
  else if Plain_texts.three_letters l i 10Z 21Z 12Z then 7Z
  else if Plain_texts.three_letters l i 1Z 21Z 7Z then 8Z
  else if Plain_texts.three_letters l i 19Z 5Z 16Z then 9Z
  else if Plain_texts.three_letters l i 15Z 3Z 20Z then 10Z
  else if Plain_texts.three_letters l i 14Z 15Z 22Z then 11Z
  else if Plain_texts.three_letters l i 4Z 5Z 3Z then 12Z
  else 0Z)} = Plain_texts.month_named_def l i
let (t_nothing_is @ total) (u : unit) : {r_ : unit | Plain_texts.nothing u === ({ Plain.year = 0Z; month = 0Z; date = 0Z })} = Plain_texts.nothing_def u
let (t_year_first_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain_texts.year_first l i stop === (let sign = Plain.number_at l (i + 4Z) in let m = Plain_texts.run l (i + 5Z) stop in let j = i + 6Z + m in let d = Plain_texts.run l j stop in let e = j + d in
  if Plain_texts.run l i stop = 4Z && (sign = 45Z || sign = 47Z) && Plain_texts.sign_at l (i + 4Z) stop sign && not (Plain.outside 1Z m 2Z) && Plain_texts.sign_at l (j - 1Z) stop sign && not (Plain.outside 1Z d 2Z)
  && (stop <= e || Plain.number_at l e = 32Z || Plain.number_at l e = 84Z)
  then { Plain.year = Plain_texts.worth_of l i 4Z; month = Plain_texts.worth_of l (i + 5Z) m; date = Plain_texts.worth_of l j d } else Plain_texts.nothing ())} = Plain_texts.year_first_def l i stop
let (t_day_first_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain_texts.day_first l i stop === (let d = Plain_texts.run l i stop in let j = i + d + 1Z in let r = Plain_texts.run l j stop in let named = r = 0Z in let m = if named then 3Z else r in
  let k = j + m + 1Z in let y = Plain_texts.run l k stop in let e = k + y in
  if not (Plain.outside 1Z d 2Z) && Plain_texts.sign_at l (j - 1Z) stop 45Z && (if named then Plain_texts.month_named l j <> 0Z else r <= 2Z) && Plain_texts.sign_at l (k - 1Z) stop 45Z && (y = 2Z || y = 4Z) && (stop <= e || Plain.number_at l e = 32Z)
  then { Plain.year = (if y = 2Z then 2_000Z else 0Z) + Plain_texts.worth_of l k y; month = (if named then Plain_texts.month_named l j else Plain_texts.worth_of l j m); date = Plain_texts.worth_of l i d } else Plain_texts.nothing ())} = Plain_texts.day_first_def l i stop
let (t_stamp_day_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain_texts.stamp_day l p === (let stop = Plain.behind_bag l p in let i = Plain_texts.past_spaces l (p + 1Z) stop in let e = Plain_texts.without_spaces l i stop in if Plain_texts.run l i e = 4Z then Plain_texts.year_first l i e else Plain_texts.day_first l i e)} = Plain_texts.stamp_day_def l p
let (t_why_year_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain_texts.why_year l p === (let stop = Plain.behind_bag l p in
  if stop <= Plain_texts.past_spaces l (p + 1Z) stop then 4Z else let x = Plain_texts.stamp_day l p in if Plain.outside 1_900Z x.year 2_200Z || not (Plain.is_day x) then 6Z else 0Z)} = Plain_texts.why_year_def l p
let (t_work_name_is @ total) (k : t) : {r_ : unit | Plain_texts.work_name k === (if k = 1Z then [ 96Z + 19Z; 96Z + 23Z; 96Z + 3Z; 32Z; 96Z + 12Z; 96Z + 1Z; 96Z + 14Z; 96Z + 4Z; 96Z + 19Z; 96Z + 3Z; 96Z + 1Z; 96Z + 16Z; 96Z + 5Z; 32Z; 96Z + 12Z; 96Z + 5Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 32Z; 96Z + 9Z; 96Z + 13Z; 96Z + 16Z; 96Z + 1Z; 96Z + 3Z; 96Z + 20Z ] (* swc landscape level impact *)
  else if k = 2Z then [ 96Z + 1Z; 96Z + 7Z; 96Z + 18Z; 96Z + 9Z; 32Z; 96Z + 9Z; 96Z + 13Z; 96Z + 16Z; 96Z + 1Z; 96Z + 3Z; 96Z + 20Z; 32Z; 96Z + 8Z; 96Z + 8Z; 44Z; 32Z; 96Z + 3Z; 96Z + 15Z; 96Z + 13Z; 96Z + 13Z; 96Z + 21Z; 96Z + 14Z; 96Z + 9Z; 96Z + 20Z; 96Z + 25Z ] (* agri impact hh, community *)
  else if k = 3Z then [ 96Z + 16Z; 96Z + 12Z; 96Z + 1Z; 96Z + 14Z; 96Z + 20Z; 96Z + 1Z; 96Z + 20Z; 96Z + 9Z; 96Z + 15Z; 96Z + 14Z ] (* plantation *)
  else if k = 4Z then [ 96Z + 9Z; 96Z + 18Z; 96Z + 18Z; 96Z + 9Z; 96Z + 7Z; 96Z + 1Z; 96Z + 20Z; 96Z + 9Z; 96Z + 15Z; 96Z + 14Z; 32Z; 96Z + 19Z; 96Z + 9Z; 96Z + 20Z; 96Z + 5Z; 32Z; 96Z + 12Z; 96Z + 5Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 32Z; 96Z + 9Z; 96Z + 13Z; 96Z + 16Z; 96Z + 1Z; 96Z + 3Z; 96Z + 20Z ] (* irrigation site level impact *)
  else if k = 5Z then [ 96Z + 9Z; 96Z + 18Z; 96Z + 18Z; 96Z + 9Z; 96Z + 7Z; 96Z + 1Z; 96Z + 20Z; 96Z + 9Z; 96Z + 15Z; 96Z + 14Z; 32Z; 96Z + 19Z; 96Z + 9Z; 96Z + 20Z; 96Z + 5Z; 32Z; 96Z + 12Z; 96Z + 5Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 32Z; 96Z + 14Z; 96Z + 15Z; 96Z + 14Z; 32Z; 96Z + 18Z; 96Z + 23Z; 96Z + 8Z ] (* irrigation site level non rwh *)
  else if k = 6Z then [ 96Z + 8Z; 96Z + 15Z; 96Z + 21Z; 96Z + 19Z; 96Z + 5Z; 96Z + 8Z; 96Z + 15Z; 96Z + 12Z; 96Z + 4Z; 32Z; 96Z + 12Z; 96Z + 9Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 96Z + 9Z; 96Z + 8Z; 96Z + 15Z; 96Z + 15Z; 96Z + 4Z ] (* household livelihood *)
  else [ 96Z + 15Z; 96Z + 20Z; 96Z + 8Z; 96Z + 5Z; 96Z + 18Z; 96Z + 19Z; 32Z; 96Z + 8Z; 96Z + 8Z; 44Z; 32Z; 96Z + 3Z; 96Z + 15Z; 96Z + 13Z; 96Z + 13Z; 96Z + 21Z; 96Z + 14Z; 96Z + 9Z; 96Z + 20Z; 96Z + 25Z ] (* others hh, community *))} = Plain_texts.work_name_def k
let (t_work_kind_is @ total) (l : t option list) (p : t) (k : t) : {r_ : unit | Plain_texts.work_kind l p k === (if 7Z < k then 0Z else if Plain_texts.reads l (p + 1Z) (Plain.behind_bag l p) (Plain_texts.work_name k) 0Z then k else Plain_texts.work_kind l p (k + 1Z))} = Plain_texts.work_kind_def l p k
let (t_says_is @ total) (l : t option list) (p : t) (name : t list) : {r_ : unit | Plain_texts.says l p name === (Plain_texts.reads l (p + 1Z) (Plain.behind_bag l p) name 0Z)} = Plain_texts.says_def l p name
let (t_named_class_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain_texts.named_class l p === (if Plain_texts.says l p [ 96Z + 8Z; 96Z + 9Z; 96Z + 7Z; 96Z + 8Z ] then 1Z else if Plain_texts.says l p [ 96Z + 13Z; 96Z + 5Z; 96Z + 4Z; 96Z + 9Z; 96Z + 21Z; 96Z + 13Z ] then 2Z else if Plain_texts.says l p [ 96Z + 12Z; 96Z + 15Z; 96Z + 23Z ] then 3Z
  else if Plain_texts.says l p [] || Plain_texts.says l p (Plain_texts.no_data_ ()) then 0Z else -1Z)} = Plain_texts.named_class_def l p
let (t_compared_is @ total) (l : t option list) (i : t) (stop : t) (k : t) (last : t) (inside : bool) : {r_ : unit | Plain_texts.compared l i stop k last inside === (let x = Plain_texts.past_gaps l i stop in let y = Plain_texts.past_gaps l k last in
  if stop <= x then (if last <= y then 0Z else -1Z)
  else if last <= y then 1Z
  else
  let wide = inside && i < x in let broad = inside && k < y in
  let c = if wide && not broad then 32Z else Plain_texts.small_of (Plain.number_at l x) in let d = if broad && not wide then 32Z else Plain_texts.small_of (Plain.number_at l y) in
  if c < d then -1Z else if d < c then 1Z else Plain_texts.compared l (x + 1Z) stop (y + 1Z) last true)} = Plain_texts.compared_def l i stop k last inside
let (t_is_unnamed_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain_texts.is_unnamed l p === (Plain_texts.says l p [] || Plain_texts.says l p [ 96Z + 14Z; 96Z + 1Z ] || Plain_texts.says l p [ 96Z + 14Z; 47Z; 96Z + 1Z ] || Plain_texts.says l p (Plain_texts.no_data_ ()))} = Plain_texts.is_unnamed_def l p
let (t_names_compared_is @ total) (l : t option list) (p : t) (q : t) : {r_ : unit | Plain_texts.names_compared l p q === (if Plain_texts.is_unnamed l p then (if Plain_texts.is_unnamed l q then 0Z else 1Z) else if Plain_texts.is_unnamed l q then -1Z else Plain_texts.compared l (p + 1Z) (Plain.behind_bag l p) (q + 1Z) (Plain.behind_bag l q) false)} = Plain_texts.names_compared_def l p q
let (t_records_compared_is @ total) (l : t option list) (p : t) (q : t) : {r_ : unit | Plain_texts.records_compared l p q === (let c = Plain_texts.names_compared l p q in if c <> 0Z then c else Plain_texts.names_compared l (Plain.behind_bag l p) (Plain.behind_bag l q))} = Plain_texts.records_compared_def l p q
(* plain_answers.ml *)
let (a_yes_is @ total) (b : bool) : {r_ : unit | Plain_answers.yes b === (if b then 1Z else 0Z)} = ()
let (a_blank_at_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain_answers.blank_at l i === (if Plain.number_at l i = Plain.gone () then 4Z else 0Z)} = Plain_answers.blank_at_def l i
let (a_fish_says_is @ total) (l : t option list) (p : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.fish_says l p a o === (let limit = Plain.number_at l 1Z in let reason = Plain.or_else (Plain_answers.blank_at l p) (Plain.or_else (Plain_answers.blank_at l (p + 1Z)) (Plain_answers.blank_at l (p + 2Z))) in
  let rabi = limit < Plain.number_at l p in let zaid = limit < Plain.number_at l (p + 1Z) in let falls = Plain.number_at l (p + 2Z) = -1Z in
  Plain.is_figure a o reason (if falls then (if rabi && zaid then 67Z else if rabi then 34Z else if zaid then 33Z else 0Z) else if rabi && zaid then 100Z else if rabi then 67Z else if zaid then 66Z else 33Z)
  && Plain.is_figure a (o + 2Z) reason (Plain_answers.yes (rabi && zaid && not falls)))} = Plain_answers.fish_says_def l p a o
let (a_class_says_is @ total) (reason : t) (class_ : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.class_says reason class_ a o === (Plain.is_figure a o reason class_ && Plain.out a (o + 2Z) = (if reason <> 0Z then Plain.gone () else if class_ = 1Z then 100Z else if class_ = 2Z then 66Z else 33Z))} = Plain_answers.class_says_def reason class_ a o
let (a_number_class_is @ total) (l : t option list) (v : t) : {r_ : unit | Plain_answers.number_class l v === (let low = Plain.number_at l 2Z in let high = Plain.number_at l 3Z in if low <= v && (v < high || (v = high && Plain.number_at l 4Z = 1Z)) then 2Z else if v < low then 3Z else 1Z)} = Plain_answers.number_class_def l v
let (a_topic_says_is @ total) (l : t option list) (p : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.topic_says l p a o === (let use = Plain.number_at l 1Z in let v = Plain.number_at l p in let name = Plain_texts.named_class l (p + 1Z) in
  if use = 1Z || (use = 2Z && name = 0Z) then Plain_answers.class_says (Plain_answers.blank_at l p) (Plain_answers.number_class l v) a o else Plain_answers.class_says (if name = 0Z then 4Z else if name = -1Z then 6Z else 0Z) name a o)} = Plain_answers.topic_says_def l p a o
let (a_school_says_is @ total) (l : t option list) (p : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.school_says l p a o === (let e = Plain.number_at l p - Plain.number_at l 1Z in let h = Plain.number_at l (p + 1Z) - Plain.number_at l 2Z in
  Plain_answers.class_says (Plain.or_else (Plain_answers.blank_at l p) (Plain_answers.blank_at l (p + 1Z))) (if e < 0Z && h < 0Z then 1Z else if 0Z < e && 0Z < h then 3Z else 2Z) a o)} = Plain_answers.school_says_def l p a o
let (a_is_group_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain_answers.is_group l i === (1Z <= Plain.number_at l i)} = Plain_answers.is_group_def l i
let (a_group_flag_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain_answers.group_flag l i === (if Plain.number_at l i = Plain.gone () then Plain.gone () else Plain_answers.yes (Plain_answers.is_group l i))} = Plain_answers.group_flag_def l i
let (a_mixed_says_is @ total) (l : t option list) (p : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.mixed_says l p a o === (let one = Plain_answers.is_group l p in let two = Plain_answers.is_group l (p + 1Z) in let three = Plain_answers.is_group l (p + 2Z) in let four = Plain_answers.is_group l (p + 3Z) in
  let several = (one && (two || three || four)) || (two && (three || four)) || (three && four) in
  let blank = Plain.number_at l p = Plain.gone () || Plain.number_at l (p + 1Z) = Plain.gone () || Plain.number_at l (p + 2Z) = Plain.gone () || Plain.number_at l (p + 3Z) = Plain.gone () in
  Plain.is_figure a o (if several then 0Z else if blank then 4Z else if one || two || three || four then 0Z else 5Z) (if several then 2Z else 1Z)
  && Plain.out a (o + 2Z) = Plain_answers.group_flag l p && Plain.out a (o + 3Z) = Plain_answers.group_flag l (p + 1Z) && Plain.out a (o + 4Z) = Plain_answers.group_flag l (p + 2Z) && Plain.out a (o + 5Z) = Plain_answers.group_flag l (p + 3Z))} = Plain_answers.mixed_says_def l p a o
let (a_area_says_is @ total) (l : t option list) (p : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.area_says l p a o === (Plain.is_quotient a o (Plain_answers.blank_at l p) (Plain.number_at l p * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z) && Plain.is_quotient a (o + 2Z) (Plain_answers.blank_at l p) (Plain.number_at l p) 10_000Z)} = Plain_answers.area_says_def l p a o
let (a_work_says_is @ total) (l : t option list) (p : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.work_says l p a o === (Plain.is_figure a o (Plain_texts.why_year l p) (Plain_texts.stamp_day l p).year && Plain.out a (o + 2Z) = Plain_texts.work_kind l (Plain.behind_bag l p) 1Z)} = Plain_answers.work_says_def l p a o
let (a_wide_is @ total) (kind : t) : {r_ : unit | Plain_answers.wide kind === (if kind = 13Z then 6Z else if kind = 7Z || kind = 14Z then 4Z else 3Z)} = Plain_answers.wide_def kind
let (a_line_says_is @ total) (l : t option list) (p : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.line_says l p a o === (let kind = Plain.number_at l 0Z in
  if kind = 3Z then Plain_answers.work_says l p a o else if kind = 7Z then Plain_answers.fish_says l p a o else if kind = 8Z then Plain_answers.topic_says l p a o else if kind = 9Z then Plain_answers.school_says l p a o else if kind = 13Z then Plain_answers.mixed_says l p a o else Plain_answers.area_says l p a o)} = Plain_answers.line_says_def l p a o
let (a_lines_say_is @ total) (l : t option list) (p : t) (m : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.lines_say l p m a o === (let kind = Plain.number_at l 0Z in if m <= 0Z then Plain.size a = o else Plain_answers.line_says l p a o && Plain_answers.lines_say l (Plain.behind_line l p (Plain.numbers_in kind 1Z) (Plain.bags_in kind 1Z)) (m - 1Z) a (o + Plain_answers.wide kind))} = Plain_answers.lines_say_def l p m a o
let (a_in_season_is @ total) (y : t) (s : t) (x : Plain.day) : {r_ : unit | Plain_answers.in_season y s x === (if s = 0Z then x.year = y && 7Z <= x.month && x.month <= 10Z
  else if s = 1Z then (x.year = y && 11Z <= x.month) || (x.year = y + 1Z && x.month <= 2Z)
  else x.year = y + 1Z && 3Z <= x.month && x.month <= 6Z)} = Plain_answers.in_season_def y s x
let (a_season_days_is @ total) (y : t) (s : t) : {r_ : unit | Plain_answers.season_days y s === (if s = 0Z then 31Z + 31Z + 30Z + 31Z else if s = 1Z then 30Z + 31Z + 31Z + (if Plain.is_long_year (y + 1Z) then 29Z else 28Z) else 31Z + 30Z + 31Z + 30Z)} = Plain_answers.season_days_def y s
let (a_days_in_is @ total) (y : t) (s : t) (x : Plain.day) (n : t) : {r_ : unit | Plain_answers.days_in y s x n === (if n <= 0Z then 0Z else Plain_answers.yes (Plain_answers.in_season y s x) + Plain_answers.days_in y s (Plain.next_day x) (n - 1Z))} = Plain_answers.days_in_def y s x n
let (a_days_of_is @ total) (l : t option list) (y : t) (s : t) (p : t) : {r_ : unit | Plain_answers.days_of l y s p === (Plain_answers.days_in y s (Plain.day_at l p) (Plain.number_at l (p + 3Z)))} = Plain_answers.days_of_def l y s p
let (a_shares_out_is @ total) (l : t option list) : {r_ : unit | Plain_answers.shares_out l === (Plain.number_at l 3Z = 1Z && Plain.number_at l 4Z = 0Z)} = Plain_answers.shares_out_def l
let (a_is_place_is @ total) (l : t option list) (y : t) (s : t) (p : t) : {r_ : unit | Plain_answers.is_place l y s p === (if Plain_answers.shares_out l then 1Z <= Plain_answers.days_of l y s p else Plain_answers.in_season y s (Plain.day_at l p))} = Plain_answers.is_place_def l y s p
let (a_common_length_is @ total) (u : unit) : {r_ : unit | Plain_answers.common_length u === (72_201_776_446_800Z)} = Plain_answers.common_length_def u
let (a_adds_is @ total) (l : t option list) (y : t) (s : t) (what : t) (p : t) : {r_ : unit | Plain_answers.adds l y s what p === (let v = Plain.number_at l (p + 4Z) in let there = v <> Plain.gone () in
  if what = 4Z then (if there then Plain_answers.days_of l y s p else 0Z)
  else if not (Plain_answers.is_place l y s p) then 0Z
  else if what = 1Z then 1Z
  else if what = 2Z then Plain_answers.yes there
  else if not there then 0Z
  else if Plain_answers.shares_out l then v * (Plain_answers.days_of l y s p * (Plain_answers.common_length () / Plain.number_at l (p + 3Z)))
  else v)} = Plain_answers.adds_def l y s what p
let (a_added_is @ total) (l : t option list) (y : t) (s : t) (what : t) (p : t) (m : t) : {r_ : unit | Plain_answers.added l y s what p m === (if m <= 0Z then 0Z else Plain_answers.added l y s what (p + 5Z) (m - 1Z) + Plain_answers.adds l y s what p)} = Plain_answers.added_def l y s what p m
let (a_last_value_is @ total) (l : t option list) (y : t) (s : t) (p : t) (m : t) (v : t) : {r_ : unit | Plain_answers.last_value l y s p m v === (if m <= 0Z then v else Plain_answers.last_value l y s (p + 5Z) (m - 1Z) (if Plain_answers.is_place l y s p && Plain.number_at l (p + 4Z) <> Plain.gone () then Plain.number_at l (p + 4Z) else v))} = Plain_answers.last_value_def l y s p m v
let (a_season_says_is @ total) (l : t option list) (y : t) (s : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.season_says l y s a o === (let m = Plain.number_at l 7Z in let sum (what : t) = Plain_answers.added l y s what 8Z m in let reason = Plain.why_gaps (Plain.number_at l 5Z) (sum 1Z) (sum 2Z) 4Z in
  (if Plain.number_at l 4Z = 1Z then Plain.is_figure a o reason (Plain_answers.last_value l y s 8Z m 0Z) else Plain.is_quotient a o reason (sum 3Z) (if Plain_answers.shares_out l then Plain_answers.common_length () else 1Z))
  && Plain.out a (o + 2Z) = sum 2Z && Plain.out a (o + 3Z) = sum 1Z && Plain.out a (o + 4Z) = sum 4Z && Plain.out a (o + 5Z) = Plain_answers.season_days y s)} = Plain_answers.season_says_def l y s a o
let (a_seasons_say_is @ total) (l : t option list) (y : t) (s : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.seasons_say l y s a o === (if Plain.number_at l 2Z < y then Plain.size a = o else Plain_answers.season_says l y s a o && (if s = 2Z then Plain_answers.seasons_say l (y + 1Z) 0Z a (o + 6Z) else 0Z <= s && s < 2Z && Plain_answers.seasons_say l y (s + 1Z) a (o + 6Z)))} = Plain_answers.seasons_say_def l y s a o
let (a_none_before_is @ total) (l : t option list) (v : t) (i : t) : {r_ : unit | Plain_answers.none_before l v i === (i <= 8Z || (Plain.number_at l (i - 1Z) <> v && Plain_answers.none_before l v (i - 1Z)))} = Plain_answers.none_before_def l v i
let (a_is_new_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain_answers.is_new l i === (1Z <= Plain.number_at l i && Plain_answers.none_before l (Plain.number_at l i) i)} = Plain_answers.is_new_def l i
let (a_census_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain_answers.census l i === ({ Plain.l; p = Plain.second l; g = 4Z; h = 0Z; key = Plain.number_at l i })} = Plain_answers.census_def l i
let (a_why_level_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain_answers.why_level l i === (let v = Plain_answers.census l i in Plain.or_else (Plain.why v 1Z) (Plain.or_else (Plain.why v 2Z) (Plain.or_else (Plain.why v 3Z) (if Plain.seen v 1Z = 0Z || Plain.seen v 1Z < Plain.seen v 2Z + Plain.seen v 3Z then 5Z else 0Z))))} = Plain_answers.why_level_def l i
let (a_is_above_is @ total) (limit : t) (part : t) (whole : t) : {r_ : unit | Plain_answers.is_above limit part whole === (limit * whole < part * 10_000Z)} = Plain_answers.is_above_def limit part whole
let (a_level_at_is @ total) (l : t option list) (i : t) : {r_ : unit | Plain_answers.level_at l i === (let v = Plain_answers.census l i in Plain_answers.yes (Plain_answers.is_above (Plain.number_at l 1Z) (Plain.seen v 2Z) (Plain.seen v 1Z)) + Plain_answers.yes (Plain_answers.is_above (Plain.number_at l 2Z) (Plain.seen v 3Z) (Plain.seen v 1Z)))} = Plain_answers.level_at_def l i
let (a_brings_is @ total) (l : t option list) (what : t) (i : t) : {r_ : unit | Plain_answers.brings l what i === (let v = Plain_answers.census l i in let known = Plain_answers.why_level l i = 0Z in
  if not (Plain_answers.is_new l i) then 0Z
  else if what = 6Z then 1Z
  else if what = 5Z then Plain_answers.yes known
  else if not known || Plain_answers.level_at l i + Plain.number_at l 3Z < 2Z then 0Z
  else if what = 0Z then 1Z
  else if what = 4Z then Plain.seen v 1Z - (Plain.seen v 2Z + Plain.seen v 3Z)
  else Plain.seen v what)} = Plain_answers.brings_def l what i
let (a_brought_is @ total) (l : t option list) (what : t) (i : t) (stop : t) : {r_ : unit | Plain_answers.brought l what i stop === (if stop <= i then 0Z else Plain_answers.brought l what (i + 1Z) stop + Plain_answers.brings l what i)} = Plain_answers.brought_def l what i stop
let (a_first_gap_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain_answers.first_gap l i stop === (if stop <= i then 0Z else if Plain_answers.is_new l i && Plain_answers.why_level l i <> 0Z then Plain_answers.why_level l i else Plain_answers.first_gap l (i + 1Z) stop)} = Plain_answers.first_gap_def l i stop
let (a_no_number_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain_answers.no_number l i stop === (if stop <= i then 0Z else Plain_answers.no_number l (i + 1Z) stop + Plain_answers.yes (Plain.number_at l i <= 0Z))} = Plain_answers.no_number_def l i stop
let (a_levels_say_is @ total) (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.levels_say l i stop a o === (if stop <= i then Plain.size a = o
  else if Plain_answers.is_new l i then Plain.out a o = Plain.number_at l i && Plain.is_figure a (o + 1Z) (Plain_answers.why_level l i) (Plain_answers.level_at l i) && Plain_answers.levels_say l (i + 1Z) stop a (o + 3Z)
  else Plain_answers.levels_say l (i + 1Z) stop a o)} = Plain_answers.levels_say_def l i stop a o
let (a_villages_say_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain_answers.villages_say l a === (let stop = 8Z + Plain.number_at l 7Z in let sum (what : t) = Plain_answers.brought l what 8Z stop in let reason = Plain.why_gaps (Plain.number_at l 4Z) (sum 6Z) (sum 5Z) (Plain_answers.first_gap l 8Z stop) in
  Plain.out a 1Z = Plain_answers.no_number l 8Z stop && Plain.is_figure a 2Z reason (sum 0Z) && Plain.is_figure a 4Z reason (sum 1Z) && Plain.is_figure a 6Z reason (sum 2Z) && Plain.is_figure a 8Z reason (sum 3Z) && Plain.is_figure a 10Z reason (sum 4Z)
  && Plain.out a 12Z = sum 5Z && Plain.out a 13Z = sum 6Z && Plain_answers.levels_say l 8Z stop a 14Z)} = Plain_answers.villages_say_def l a
let (a_list_of_is @ total) (l : t option list) (w : t) : {r_ : unit | Plain_answers.list_of l w === ({ Plain.l; p = Plain.second l; g = 1Z; h = 1Z; key = w })} = Plain_answers.list_of_def l w
let (a_mark_of_is @ total) (l : t option list) (w : t) : {r_ : unit | Plain_answers.mark_of l w === ({ Plain.l; p = Plain.third l; g = 2Z; h = 0Z; key = w })} = Plain_answers.mark_of_def l w
let (a_tells_is @ total) (l : t option list) (x : t) (what : t) (w : t) : {r_ : unit | Plain_answers.tells l x what w === (let known = Plain.why (Plain_answers.mark_of l w) 1Z = 0Z in Plain_answers.yes (Plain.lists (Plain_answers.list_of l w) x && (what = 1Z || (known && (what = 2Z || Plain.seen (Plain_answers.mark_of l w) 1Z = 1Z)))))} = Plain_answers.tells_def l x what w
let (a_told_is @ total) (l : t option list) (x : t) (what : t) (w : t) (last : t) : {r_ : unit | Plain_answers.told l x what w last === (if last < w then 0Z else Plain_answers.told l x what (w + 1Z) last + Plain_answers.tells l x what w)} = Plain_answers.told_def l x what w last
let (a_first_unmarked_is @ total) (l : t option list) (x : t) (w : t) (last : t) : {r_ : unit | Plain_answers.first_unmarked l x w last === (if last < w then 0Z else if Plain.lists (Plain_answers.list_of l w) x && Plain.why (Plain_answers.mark_of l w) 1Z <> 0Z then Plain.why (Plain_answers.mark_of l w) 1Z else Plain_answers.first_unmarked l x (w + 1Z) last)} = Plain_answers.first_unmarked_def l x w last
let (a_why_mark_is @ total) (l : t option list) (x : t) : {r_ : unit | Plain_answers.why_mark l x === (let last = Plain.number_at l 1Z in Plain.why_gaps (Plain.number_at l 2Z) (Plain_answers.told l x 1Z 1Z last) (Plain_answers.told l x 2Z 1Z last) (Plain_answers.first_unmarked l x 1Z last))} = Plain_answers.why_mark_def l x
let (a_mark_said_is @ total) (l : t option list) (x : t) : {r_ : unit | Plain_answers.mark_said l x === (if Plain_answers.why_mark l x <> 0Z then Plain.gone () else Plain_answers.yes (1Z <= Plain_answers.told l x 3Z 1Z (Plain.number_at l 1Z)))} = Plain_answers.mark_said_def l x
let (a_how_many_say_is @ total) (l : t option list) (v : t) (i : t) (stop : t) : {r_ : unit | Plain_answers.how_many_say l v i stop === (if stop <= i then 0Z else Plain_answers.how_many_say l v (i + 1Z) stop + Plain_answers.yes (Plain_answers.mark_said l (Plain.number_at l i) = v))} = Plain_answers.how_many_say_def l v i stop
let (a_not_listed_is @ total) (l : t option list) (w : t) (last : t) : {r_ : unit | Plain_answers.not_listed l w last === (if last < w then 0Z else Plain_answers.not_listed l (w + 1Z) last + Plain_answers.yes (not (Plain.is_listed (Plain_answers.list_of l w))))} = Plain_answers.not_listed_def l w last
let (a_each_says_is @ total) (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.each_says l i stop a o === (if stop <= i then Plain.size a = o
  else
  let x = Plain.number_at l i in let last = Plain.number_at l 1Z in
  Plain.out a o = Plain_answers.mark_said l x && Plain.out a (o + 1Z) = Plain_answers.why_mark l x && Plain.out a (o + 2Z) = Plain_answers.told l x 2Z 1Z last && Plain.out a (o + 3Z) = Plain_answers.told l x 1Z 1Z last && Plain_answers.each_says l (i + 1Z) stop a (o + 4Z))} = Plain_answers.each_says_def l i stop a o
let (a_marks_say_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain_answers.marks_say l a === (let stop = 8Z + Plain.number_at l 7Z in
  Plain.out a 1Z = Plain_answers.how_many_say l 1Z 8Z stop && Plain.out a 2Z = Plain_answers.how_many_say l 0Z 8Z stop && Plain.out a 3Z = Plain_answers.how_many_say l (Plain.gone ()) 8Z stop && Plain.out a 4Z = Plain_answers.not_listed l 1Z (Plain.number_at l 1Z) && Plain_answers.each_says l 8Z stop a 5Z)} = Plain_answers.marks_say_def l a
let (a_comes_later_is @ total) (l : t option list) (p : t) (q : t) (m : t) : {r_ : unit | Plain_answers.comes_later l p q m === (0Z < m && (Plain_texts.records_compared l p q = 0Z || Plain_answers.comes_later l p (Plain.behind_line l q 0Z 2Z) (m - 1Z)))} = Plain_answers.comes_later_def l p q m
let (a_all_groups_is @ total) (l : t option list) (q : t) (m : t) : {r_ : unit | Plain_answers.all_groups l q m === (if m <= 0Z then 0Z else let next = Plain.behind_line l q 0Z 2Z in Plain_answers.all_groups l next (m - 1Z) + Plain_answers.yes (not (Plain_answers.comes_later l q next (m - 1Z))))} = Plain_answers.all_groups_def l q m
let (a_groups_before_is @ total) (l : t option list) (p : t) (q : t) (m : t) : {r_ : unit | Plain_answers.groups_before l p q m === (if m <= 0Z then 0Z else let next = Plain.behind_line l q 0Z 2Z in Plain_answers.groups_before l p next (m - 1Z) + Plain_answers.yes (Plain_texts.records_compared l q p = -1Z && not (Plain_answers.comes_later l q next (m - 1Z))))} = Plain_answers.groups_before_def l p q m
let (a_group_of_is @ total) (l : t option list) (p : t) : {r_ : unit | Plain_answers.group_of l p === (1Z + Plain_answers.groups_before l p 8Z (Plain.number_at l 7Z))} = Plain_answers.group_of_def l p
let (a_first_of_group_is @ total) (l : t option list) (n : t) (q : t) (m : t) (k : t) : {r_ : unit | Plain_answers.first_of_group l n q m k === (if m <= 0Z then 0Z else if Plain_answers.group_of l q = n then k else Plain_answers.first_of_group l n (Plain.behind_line l q 0Z 2Z) (m - 1Z) (k + 1Z))} = Plain_answers.first_of_group_def l n q m k
let (a_numbers_say_is @ total) (l : t option list) (q : t) (m : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.numbers_say l q m a o === (m <= 0Z || (Plain.out a o = Plain_answers.group_of l q && Plain_answers.numbers_say l (Plain.behind_line l q 0Z 2Z) (m - 1Z) a (o + 1Z)))} = Plain_answers.numbers_say_def l q m a o
let (a_firsts_say_is @ total) (l : t option list) (n : t) (last : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.firsts_say l n last a o === (if last < n then Plain.size a = o else Plain.out a o = Plain_answers.first_of_group l n 8Z (Plain.number_at l 7Z) 1Z && Plain_answers.firsts_say l (n + 1Z) last a (o + 1Z))} = Plain_answers.firsts_say_def l n last a o
let (a_settlements_say_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain_answers.settlements_say l a === (let m = Plain.number_at l 7Z in Plain.out a 1Z = Plain_answers.all_groups l 8Z m && Plain_answers.numbers_say l 8Z m a 2Z && Plain_answers.firsts_say l 1Z (Plain.out a 1Z) a (2Z + m))} = Plain_answers.settlements_say_def l a
let (a_is_in_front_is @ total) (l : t option list) (i : t) (j : t) : {r_ : unit | Plain_answers.is_in_front l i j === (Plain.number_at l j < Plain.number_at l i || (Plain.number_at l i = Plain.number_at l j && i < j))} = Plain_answers.is_in_front_def l i j
let (a_in_front_is @ total) (l : t option list) (j : t) (i : t) (stop : t) : {r_ : unit | Plain_answers.in_front l j i stop === (if stop <= i then 0Z else Plain_answers.in_front l j (i + 1Z) stop + Plain_answers.yes (Plain_answers.is_in_front l i j))} = Plain_answers.in_front_def l j i stop
let (a_share_behind_is @ total) (l : t option list) (r : t) (i : t) (stop : t) : {r_ : unit | Plain_answers.share_behind l r i stop === (if stop <= i then 0Z else if Plain_answers.in_front l i 8Z (8Z + Plain.number_at l 7Z) = r then i else Plain_answers.share_behind l r (i + 1Z) stop)} = Plain_answers.share_behind_def l r i stop
let (a_shares_say_is @ total) (l : t option list) (r : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.shares_say l r a o === (if Plain.number_at l 7Z <= r then Plain.size a = o
  else
  let i = Plain_answers.share_behind l r 8Z (8Z + Plain.number_at l 7Z) in let v = Plain.number_at l i in
  Plain.out a o = i - 7Z && (if v = Plain.gone () then Plain.out a (o + 1Z) = Plain.gone () else Plain.is_nearest v 100Z (Plain.out a (o + 1Z))) && Plain_answers.shares_say l (r + 1Z) a (o + 2Z))} = Plain_answers.shares_say_def l r a o
let (a_all_shares_is @ total) (l : t option list) (i : t) (stop : t) : {r_ : unit | Plain_answers.all_shares l i stop === (if stop <= i then 0Z else Plain_answers.all_shares l (i + 1Z) stop + Plain.number_at l i)} = Plain_answers.all_shares_def l i stop
let (a_rest_says_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain_answers.rest_says l a === (let n = Plain.number_at l 7Z in let least = Plain.number_at l 1Z in let sum = Plain_answers.all_shares l 8Z (8Z + n) in let reason = if n = 0Z then 5Z else if Plain.is_among l (Plain.gone ()) 8Z (8Z + n) then 4Z else 0Z in
  Plain.is_quotient a 1Z reason (1_000_000Z - sum) 100Z && Plain.is_figure a 3Z reason (Plain_answers.yes (sum + least < 1_000_000Z)) && Plain.is_figure a 5Z reason (Plain_answers.yes (1_000_000Z + least < sum)) && Plain_answers.shares_say l 0Z a 7Z)} = Plain_answers.rest_says_def l a
let (a_is_stress_in_is @ total) (l : t option list) (w : t) (p : t) : {r_ : unit | Plain_answers.is_stress_in l w p === (Plain.number_at l (p + 1Z) = 1Z && (w = 0Z || Plain.is_among l w (p + 3Z) (Plain.behind_bag l (p + 2Z))))} = Plain_answers.is_stress_in_def l w p
let (a_once_more_is @ total) (l : t option list) (w : t) (x : t) (p : t) (m : t) : {r_ : unit | Plain_answers.once_more l w x p m === (0Z < m && ((Plain.number_at l p = x && Plain_answers.is_stress_in l w p) || Plain_answers.once_more l w x (Plain.behind_line l p 2Z 1Z) (m - 1Z)))} = Plain_answers.once_more_def l w x p m
let (a_stresses_at_is @ total) (l : t option list) (w : t) (p : t) (m : t) : {r_ : unit | Plain_answers.stresses_at l w p m === (if m <= 0Z then 0Z else let next = Plain.behind_line l p 2Z 1Z in Plain_answers.stresses_at l w next (m - 1Z) + Plain_answers.yes (Plain_answers.is_stress_in l w p && not (Plain_answers.once_more l w (Plain.number_at l p) next (m - 1Z))))} = Plain_answers.stresses_at_def l w p m
let (a_patterns_say_is @ total) (l : t option list) (w : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.patterns_say l w a o === (if Plain.number_at l 1Z < w then Plain.size a = o else Plain.is_figure a o (Plain_answers.yes (Plain.number_at l 6Z = 0Z)) (Plain_answers.stresses_at l w 8Z (Plain.line_count l 6Z)) && Plain_answers.patterns_say l (w + 1Z) a (o + 2Z))} = Plain_answers.patterns_say_def l w a o
let (a_with_status_is @ total) (l : t option list) (side : t) (low : t) (high : t) (p : t) (m : t) : {r_ : unit | Plain_answers.with_status l side low high p m === (if m <= 0Z then 0Z else Plain_answers.with_status l side low high (p + 3Z) (m - 1Z) + Plain_answers.yes (Plain.number_at l p = side && not (Plain.outside low (Plain.number_at l (p + 1Z)) high) && Plain.number_at l (p + 2Z) <> 1Z))} = Plain_answers.with_status_def l side low high p m
let (a_outs_is @ total) (l : t option list) (p : t) (m : t) : {r_ : unit | Plain_answers.outs l p m === (if m <= 0Z then 0Z else Plain_answers.outs l (p + 3Z) (m - 1Z) + Plain_answers.yes (Plain.number_at l (p + 2Z) = 1Z))} = Plain_answers.outs_def l p m
let (a_side_says_is @ total) (l : t option list) (side : t) (a : t list) (o : t) : {r_ : unit | Plain_answers.side_says l side a o === (let as_ = Plain.number_at l 1Z in let n (low : t) (high : t) = Plain_answers.with_status l side low high 8Z (Plain.number_at l 7Z) in
  Plain.out a o = n 1Z 1Z && Plain.out a (o + 1Z) = n 2Z (if as_ = 0Z then 2Z else if as_ = 1Z then 3Z else 5Z) && Plain.out a (o + 2Z) = n 3Z 3Z && Plain.out a (o + 3Z) = n 4Z 4Z && Plain.out a (o + 4Z) = n 5Z 5Z && Plain.out a (o + 5Z) = n (Plain.gone ()) (Plain.gone ()))} = Plain_answers.side_says_def l side a o
let (a_records_say_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain_answers.records_say l a === (Plain_answers.side_says l 1Z a 1Z && Plain_answers.side_says l 2Z a 7Z && Plain.out a 13Z = Plain_answers.outs l 8Z (Plain.number_at l 7Z) && Plain.size a = 14Z)} = Plain_answers.records_say_def l a
let (a_answer_says_is @ total) (l : t option list) (a : t list) : {r_ : unit | Plain_answers.answer_says l a === (let kind = Plain.number_at l 0Z in
  Plain.out a 0Z = 0Z
  && (if kind = 4Z then Plain_answers.seasons_say l (Plain.number_at l 1Z) 0Z a 1Z else if kind = 5Z then Plain_answers.villages_say l a else if kind = 6Z then Plain_answers.marks_say l a else if kind = 10Z then Plain_answers.settlements_say l a
  else if kind = 11Z then Plain_answers.rest_says l a else if kind = 12Z then Plain_answers.patterns_say l 0Z a 1Z else if kind = 15Z then Plain_answers.records_say l a else Plain_answers.lines_say l 8Z (Plain.number_at l 7Z) a 1Z))} = Plain_answers.answer_says_def l a
(* cell_spec.ml *)
let (c_m_is @ total) (u : unit) : {r_ : unit | Cell_spec.m u === (-1_000_000_000_000Z)} = ()
let (c_nearest_is @ total) (a : t) (b : t) : {r_ : unit | Cell_spec.nearest a b === ((2Z * a + b) / (2Z * b))} = Cell_spec.nearest_def a b
let (c_one_if_is @ total) (b : bool) : {r_ : unit | Cell_spec.one_if b === (if b then 1Z else 0Z)} = Cell_spec.one_if_def b
let (c_length_is @ total) (l : t list) : {r_ : unit | Cell_spec.length l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.length rest)} = Cell_spec.length_def l
let (c_is_in_is @ total) (v : t) (l : t list) : {r_ : unit | Cell_spec.is_in v l === (match l with [] -> false | w :: rest -> v = w || Cell_spec.is_in v rest)} = Cell_spec.is_in_def v l
let (c_field_is @ total) (l : t list) (j : t) : {r_ : unit | Cell_spec.field l j === (match l with [] -> Cell_spec.m () | v :: rest -> if j <= 0Z then v else Cell_spec.field rest (j - 1Z))} = Cell_spec.field_def l j
let (c_key_is @ total) (x : Cell_spec.line) : {r_ : unit | Cell_spec.key x === (Cell_spec.field x.nums 0Z)} = Cell_spec.key_def x
let (c_how_many_is @ total) (l : Cell_spec.line list) : {r_ : unit | Cell_spec.how_many l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.how_many rest)} = Cell_spec.how_many_def l
let (c_lines_in_is @ total) (l : Cell_spec.layer) : {r_ : unit | Cell_spec.lines_in l === (match l with Cell_spec.Absent -> [] | Cell_spec.Lines l -> l)} = Cell_spec.lines_in_def l
let (c_known_is @ total) (v : t) : {r_ : unit | Cell_spec.known v === ({ Cell_spec.v; why = 0Z })} = Cell_spec.known_def v
let (c_missing_is @ total) (why : t) : {r_ : unit | Cell_spec.missing why === ({ Cell_spec.v = Cell_spec.m (); why })} = Cell_spec.missing_def why
let (c_plain_is @ total) (v : t) : {r_ : unit | Cell_spec.plain v === (if v = Cell_spec.m () then Cell_spec.missing 4Z else Cell_spec.known v)} = Cell_spec.plain_def v
let (c_found_is @ total) (k : t) (j : t) (l : Cell_spec.line list) : {r_ : unit | Cell_spec.found k j l === (match l with [] -> [] | x :: rest -> if Cell_spec.key x = k then Cell_spec.field x.nums j :: Cell_spec.found k j rest else Cell_spec.found k j rest)} = Cell_spec.found_def k j l
let (c_all_same_is @ total) (v : t) (l : t list) : {r_ : unit | Cell_spec.all_same v l === (match l with [] -> true | w :: rest -> v = w && Cell_spec.all_same v rest)} = Cell_spec.all_same_def v l
let (c_cell_is @ total) (layer : Cell_spec.layer) (k : t) (j : t) : {r_ : unit | Cell_spec.cell layer k j === (match layer with
  | Cell_spec.Absent -> Cell_spec.missing 1Z
  | Cell_spec.Lines l -> (match Cell_spec.found k j l with [] -> Cell_spec.missing 2Z | v :: rest -> if not (Cell_spec.all_same v rest) then Cell_spec.missing 3Z else if v = Cell_spec.m () then Cell_spec.missing 4Z else Cell_spec.known v))} = Cell_spec.cell_def layer k j
let (c_same_list_is @ total) (a : t list) (b : t list) : {r_ : unit | Cell_spec.same_list a b === (match a, b with [], [] -> true | v :: a, w :: b -> v = w && Cell_spec.same_list a b | _ -> false)} = Cell_spec.same_list_def a b
let (c_same_bag_is @ total) (a : Cell_spec.bag) (b : Cell_spec.bag) : {r_ : unit | Cell_spec.same_bag a b === (match a, b with Cell_spec.Blank, Cell_spec.Blank -> true | Cell_spec.Full a, Cell_spec.Full b -> Cell_spec.same_list a b | _ -> false)} = Cell_spec.same_bag_def a b
let (c_bags_found_is @ total) (k : t) (l : Cell_spec.line list) : {r_ : unit | Cell_spec.bags_found k l === (match l with [] -> [] | x :: rest -> if Cell_spec.key x = k then x.one :: Cell_spec.bags_found k rest else Cell_spec.bags_found k rest)} = Cell_spec.bags_found_def k l
let (c_all_same_bags_is @ total) (b : Cell_spec.bag) (l : Cell_spec.bag list) : {r_ : unit | Cell_spec.all_same_bags b l === (match l with [] -> true | c :: rest -> Cell_spec.same_bag b c && Cell_spec.all_same_bags b rest)} = Cell_spec.all_same_bags_def b l
let (c_bag_cell_is @ total) (layer : Cell_spec.layer) (k : t) : {r_ : unit | Cell_spec.bag_cell layer k === (match layer with Cell_spec.Absent -> Cell_spec.Blank | Cell_spec.Lines l -> (match Cell_spec.bags_found k l with [] -> Cell_spec.Blank | b :: rest -> if Cell_spec.all_same_bags b rest then b else Cell_spec.Blank))} = Cell_spec.bag_cell_def layer k
let (c_count_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.count l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.count rest)} = Cell_spec.count_def l
let (c_knowns_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.knowns l === (match l with [] -> 0Z | c :: rest -> Cell_spec.one_if (c.why = 0Z) + Cell_spec.knowns rest)} = Cell_spec.knowns_def l
let (c_first_missing_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.first_missing l === (match l with [] -> 0Z | c :: rest -> if c.why <> 0Z then c.why else Cell_spec.first_missing rest)} = Cell_spec.first_missing_def l
let (c_gap_reason_is @ total) (gaps : t) (l : Cell_spec.figure list) : {r_ : unit | Cell_spec.gap_reason gaps l === (if Cell_spec.count l = 0Z then 5Z else if gaps = 1Z && Cell_spec.knowns l <> 0Z then 0Z else Cell_spec.first_missing l)} = Cell_spec.gap_reason_def gaps l
let (c_over_is @ total) (why : t) (v : t) : {r_ : unit | Cell_spec.over why v === (if why <> 0Z then Cell_spec.missing why else Cell_spec.known v)} = Cell_spec.over_def why v
let (c_put_is @ total) (f : Cell_spec.figure) (rest : t list) : {r_ : unit | Cell_spec.put f rest === (f.v :: f.why :: rest)} = Cell_spec.put_def f rest
(* words_spec.ml *)
let (w_is_character_is @ total) (c : t) : {r_ : unit | Words_spec.is_character c === (0Z <= c && c <= 1_114_111Z && not (55_296Z <= c && c <= 57_343Z))} = Words_spec.is_character_def c
let (w_all_characters_is @ total) (l : t list) : {r_ : unit | Words_spec.all_characters l === (match l with [] -> true | c :: rest -> Words_spec.is_character c && Words_spec.all_characters rest)} = Words_spec.all_characters_def l
let (w_plain_sign_is @ total) (c : t) : {r_ : unit | Words_spec.plain_sign c === (if 65Z <= c && c <= 90Z then c + 32Z else if c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z then 32Z else c)} = Words_spec.plain_sign_def c
let (w_plain_signs_is @ total) (l : t list) : {r_ : unit | Words_spec.plain_signs l === (match l with [] -> [] | c :: rest -> Words_spec.plain_sign c :: Words_spec.plain_signs rest)} = Words_spec.plain_signs_def l
let (w_one_space_is @ total) (l : t list) : {r_ : unit | Words_spec.one_space l === (match l with [] -> [] | c :: rest -> (match Words_spec.one_space rest with d :: more -> if c = 32Z && d = 32Z then d :: more else c :: d :: more | [] -> [ c ]))} = Words_spec.one_space_def l
let (w_front_off_is @ total) (l : t list) : {r_ : unit | Words_spec.front_off l === (match l with [] -> [] | c :: rest -> if c = 32Z then rest else l)} = Words_spec.front_off_def l
let (w_end_off_is @ total) (l : t list) : {r_ : unit | Words_spec.end_off l === (match l with [] -> [] | c :: rest -> (match rest with [] -> if c = 32Z then [] else l | _ -> c :: Words_spec.end_off rest))} = Words_spec.end_off_def l
let (w_tidy_is @ total) (l : t list) : {r_ : unit | Words_spec.tidy l === (Words_spec.end_off (Words_spec.front_off (Words_spec.one_space (Words_spec.plain_signs l))))} = Words_spec.tidy_def l
let (w_is_leap_is @ total) (y : t) : {r_ : unit | Words_spec.is_leap y === (y mod 4Z = 0Z && (y mod 100Z <> 0Z || y mod 400Z = 0Z))} = Words_spec.is_leap_def y
let (w_month_days_is @ total) (y : t) (m : t) : {r_ : unit | Words_spec.month_days y m === (if m = 2Z then (if Words_spec.is_leap y then 29Z else 28Z) else if m = 4Z || m = 6Z || m = 9Z || m = 11Z then 30Z else 31Z)} = Words_spec.month_days_def y m
let (w_is_date_is @ total) (y : t) (m : t) (d : t) : {r_ : unit | Words_spec.is_date y m d === (1Z <= m && m <= 12Z && 1Z <= d && d <= Words_spec.month_days y m)} = Words_spec.is_date_def y m d
let (w_front_spaces_off_is @ total) (l : t list) : {r_ : unit | Words_spec.front_spaces_off l === (match l with [] -> [] | c :: rest -> if c = 32Z then Words_spec.front_spaces_off rest else l)} = Words_spec.front_spaces_off_def l
let (w_end_spaces_off_is @ total) (l : t list) : {r_ : unit | Words_spec.end_spaces_off l === (match l with [] -> [] | c :: rest -> (match Words_spec.end_spaces_off rest with [] -> if c = 32Z then [] else [ c ] | d :: more -> c :: d :: more))} = Words_spec.end_spaces_off_def l
let (w_is_figure_sign_is @ total) (c : t) : {r_ : unit | Words_spec.is_figure_sign c === (48Z <= c && c <= 57Z)} = Words_spec.is_figure_sign_def c
let (w_short_number_is @ total) (l : t list) : {r_ : unit | Words_spec.short_number l === (match l with
  | [] -> Words_spec.Not
  | c :: rest ->
  if not (Words_spec.is_figure_sign c) then Words_spec.Not
  else (match rest with [] -> Words_spec.Front (c - 48Z, rest) | d :: more -> if Words_spec.is_figure_sign d then Words_spec.Front (10Z * (c - 48Z) + (d - 48Z), more) else Words_spec.Front (c - 48Z, rest)))} = Words_spec.short_number_def l
let (w_two_digits_is @ total) (l : t list) : {r_ : unit | Words_spec.two_digits l === (match l with c :: d :: more -> if Words_spec.is_figure_sign c && Words_spec.is_figure_sign d then Words_spec.Front (10Z * (c - 48Z) + (d - 48Z), more) else Words_spec.Not | _ -> Words_spec.Not)} = Words_spec.two_digits_def l
let (w_four_digits_is @ total) (l : t list) : {r_ : unit | Words_spec.four_digits l === (match Words_spec.two_digits l with Words_spec.Not -> Words_spec.Not | Words_spec.Front (a, rest) -> (match Words_spec.two_digits rest with Words_spec.Not -> Words_spec.Not | Words_spec.Front (b, more) -> Words_spec.Front (100Z * a + b, more)))} = Words_spec.four_digits_def l
let (w_year_number_is @ total) (l : t list) : {r_ : unit | Words_spec.year_number l === (match Words_spec.four_digits l with Words_spec.Front (y, rest) -> Words_spec.Front (y, rest) | Words_spec.Not -> (match Words_spec.two_digits l with Words_spec.Front (y, rest) -> Words_spec.Front (2000Z + y, rest) | Words_spec.Not -> Words_spec.Not))} = Words_spec.year_number_def l
let (w_month_name_is @ total) (m : t) : {r_ : unit | Words_spec.month_name m === (if m = 1Z then [ 106Z; 97Z; 110Z ] (* jan *) else if m = 2Z then [ 102Z; 101Z; 98Z ] (* feb *) else if m = 3Z then [ 109Z; 97Z; 114Z ] (* mar *)
  else if m = 4Z then [ 97Z; 112Z; 114Z ] (* apr *) else if m = 5Z then [ 109Z; 97Z; 121Z ] (* may *) else if m = 6Z then [ 106Z; 117Z; 110Z ] (* jun *)
  else if m = 7Z then [ 106Z; 117Z; 108Z ] (* jul *) else if m = 8Z then [ 97Z; 117Z; 103Z ] (* aug *) else if m = 9Z then [ 115Z; 101Z; 112Z ] (* sep *)
  else if m = 10Z then [ 111Z; 99Z; 116Z ] (* oct *) else if m = 11Z then [ 110Z; 111Z; 118Z ] (* nov *) else [ 100Z; 101Z; 99Z ] (* dec *))} = Words_spec.month_name_def m
let (w_small_letter_is @ total) (c : t) : {r_ : unit | Words_spec.small_letter c === (if 65Z <= c && c <= 90Z then c + 32Z else c)} = Words_spec.small_letter_def c
let (w_month_from_is @ total) (m : t) (name : t list) : {r_ : unit | Words_spec.month_from m name === (if m > 12Z then 0Z else if Cell_spec.same_list (Words_spec.month_name m) name then m else Words_spec.month_from (m + 1Z) name)} = Words_spec.month_from_def m name
let (w_month_word_is @ total) (l : t list) : {r_ : unit | Words_spec.month_word l === (match l with a :: b :: c :: rest -> let m = Words_spec.month_from 1Z [ Words_spec.small_letter a; Words_spec.small_letter b; Words_spec.small_letter c ] in if m = 0Z then Words_spec.Not else Words_spec.Front (m, rest) | _ -> Words_spec.Not)} = Words_spec.month_word_def l
let (w_behind_sign_is @ total) (c : t) (l : t list) : {r_ : unit | Words_spec.behind_sign c l === (match l with [] -> Words_spec.Not | d :: rest -> if d = c then Words_spec.Front (c, rest) else Words_spec.Not)} = Words_spec.behind_sign_def c l
let (w_may_follow_is @ total) (clock : bool) (l : t list) : {r_ : unit | Words_spec.may_follow clock l === (match l with [] -> true | c :: _ -> c = 32Z || (clock && c = 84Z))} = Words_spec.may_follow_def clock l
let (w_form_a_is @ total) (sign : t) (l : t list) : {r_ : unit | Words_spec.form_a sign l === (match Words_spec.four_digits l with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (y, l) ->
  (match Words_spec.behind_sign sign l with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (_, l) ->
  (match Words_spec.short_number l with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (m, l) ->
  (match Words_spec.behind_sign sign l with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (_, l) ->
  (match Words_spec.short_number l with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (d, l) -> if Words_spec.may_follow true l then Words_spec.Date (y, m, d) else Words_spec.No_date)))))} = Words_spec.form_a_def sign l
let (w_form_b_is @ total) (word : bool) (l : t list) : {r_ : unit | Words_spec.form_b word l === (match Words_spec.short_number l with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (d, l) ->
  (match Words_spec.behind_sign 45Z l with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (_, l) ->
  (match (if word then Words_spec.month_word l else Words_spec.short_number l) with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (m, l) ->
  (match Words_spec.behind_sign 45Z l with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (_, l) ->
  (match Words_spec.year_number l with Words_spec.Not -> Words_spec.No_date | Words_spec.Front (y, l) -> if Words_spec.may_follow false l then Words_spec.Date (y, m, d) else Words_spec.No_date)))))} = Words_spec.form_b_def word l
let (w_or_date_is @ total) (a : Words_spec.date) (b : Words_spec.date) : {r_ : unit | Words_spec.or_date a b === (match a with Words_spec.Date (y, m, d) -> Words_spec.Date (y, m, d) | Words_spec.No_date -> b)} = Words_spec.or_date_def a b
let (w_date_of_is @ total) (l : t list) : {r_ : unit | Words_spec.date_of l === (Words_spec.or_date (Words_spec.form_a 45Z l) (Words_spec.or_date (Words_spec.form_a 47Z l) (Words_spec.or_date (Words_spec.form_b false l) (Words_spec.form_b true l))))} = Words_spec.date_of_def l
let (w_year_of_is @ total) (stamp : Cell_spec.bag) : {r_ : unit | Words_spec.year_of stamp === (match stamp with
  | Cell_spec.Blank -> Cell_spec.missing 4Z
  | Cell_spec.Full l ->
  (match Words_spec.end_spaces_off (Words_spec.front_spaces_off l) with
  | [] -> Cell_spec.missing 4Z
  | c :: rest -> (match Words_spec.date_of (c :: rest) with Words_spec.Date (y, m, d) -> if 1900Z <= y && y <= 2200Z && Words_spec.is_date y m d then Cell_spec.known y else Cell_spec.missing 6Z | Words_spec.No_date -> Cell_spec.missing 6Z)))} = Words_spec.year_of_def stamp
let (w_kind_name_is @ total) (k : t) : {r_ : unit | Words_spec.kind_name k === (if k = 1Z then [ 115Z; 119Z; 99Z; 32Z; 108Z; 97Z; 110Z; 100Z; 115Z; 99Z; 97Z; 112Z; 101Z; 32Z; 108Z; 101Z; 118Z; 101Z; 108Z; 32Z; 105Z; 109Z; 112Z; 97Z; 99Z; 116Z ] (* swc landscape level impact *)
  else if k = 2Z then [ 97Z; 103Z; 114Z; 105Z; 32Z; 105Z; 109Z; 112Z; 97Z; 99Z; 116Z; 32Z; 104Z; 104Z; 44Z; 32Z; 99Z; 111Z; 109Z; 109Z; 117Z; 110Z; 105Z; 116Z; 121Z ] (* agri impact hh, community *)
  else if k = 3Z then [ 112Z; 108Z; 97Z; 110Z; 116Z; 97Z; 116Z; 105Z; 111Z; 110Z ] (* plantation *)
  else if k = 4Z then [ 105Z; 114Z; 114Z; 105Z; 103Z; 97Z; 116Z; 105Z; 111Z; 110Z; 32Z; 115Z; 105Z; 116Z; 101Z; 32Z; 108Z; 101Z; 118Z; 101Z; 108Z; 32Z; 105Z; 109Z; 112Z; 97Z; 99Z; 116Z ] (* irrigation site level impact *)
  else if k = 5Z then [ 105Z; 114Z; 114Z; 105Z; 103Z; 97Z; 116Z; 105Z; 111Z; 110Z; 32Z; 115Z; 105Z; 116Z; 101Z; 32Z; 108Z; 101Z; 118Z; 101Z; 108Z; 32Z; 110Z; 111Z; 110Z; 32Z; 114Z; 119Z; 104Z ] (* irrigation site level non rwh *)
  else if k = 6Z then [ 104Z; 111Z; 117Z; 115Z; 101Z; 104Z; 111Z; 108Z; 100Z; 32Z; 108Z; 105Z; 118Z; 101Z; 108Z; 105Z; 104Z; 111Z; 111Z; 100Z ] (* household livelihood *)
  else [ 111Z; 116Z; 104Z; 101Z; 114Z; 115Z; 32Z; 104Z; 104Z; 44Z; 32Z; 99Z; 111Z; 109Z; 109Z; 117Z; 110Z; 105Z; 116Z; 121Z ] (* others hh, community *))} = Words_spec.kind_name_def k
let (w_kind_from_is @ total) (k : t) (name : t list) : {r_ : unit | Words_spec.kind_from k name === (if k > 7Z then 0Z else if Cell_spec.same_list (Words_spec.kind_name k) name then k else Words_spec.kind_from (k + 1Z) name)} = Words_spec.kind_from_def k name
let (w_kind_of_is @ total) (b : Cell_spec.bag) : {r_ : unit | Words_spec.kind_of b === (match b with Cell_spec.Blank -> 0Z | Cell_spec.Full l -> Words_spec.kind_from 1Z (Words_spec.tidy l))} = Words_spec.kind_of_def b
let (w_no_data_is @ total) (u : unit) : {r_ : unit | Words_spec.no_data u === ([ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] (* no data *))} = Words_spec.no_data_def u
let (w_class_by_name_is @ total) (b : Cell_spec.bag) : {r_ : unit | Words_spec.class_by_name b === (match b with
  | Cell_spec.Blank -> Cell_spec.missing 4Z
  | Cell_spec.Full l ->
  let t = Words_spec.tidy l in
  if Cell_spec.same_list [] t || Cell_spec.same_list (Words_spec.no_data ()) t then Cell_spec.missing 4Z
  else if Cell_spec.same_list [ 104Z; 105Z; 103Z; 104Z ] t  then Cell_spec.known 1Z
  else if Cell_spec.same_list [ 109Z; 101Z; 100Z; 105Z; 117Z; 109Z ] t  then Cell_spec.known 2Z
  else if Cell_spec.same_list [ 108Z; 111Z; 119Z ] t  then Cell_spec.known 3Z
  else Cell_spec.missing 6Z)} = Words_spec.class_by_name_def b
let (w_order_is @ total) (a : t list) (b : t list) : {r_ : unit | Words_spec.order a b === (match a, b with
  | [], [] -> 0Z
  | [], _ :: _ -> -1Z
  | _ :: _, [] -> 1Z
  | v :: a, w :: b -> if v < w then -1Z else if w < v then 1Z else Words_spec.order a b)} = Words_spec.order_def a b
let (w_joined_is @ total) (a : t list) (b : t list) : {r_ : unit | Words_spec.joined a b === (match a with [] -> b | v :: rest -> v :: Words_spec.joined rest b)} = Words_spec.joined_def a b
let (w_is_nameless_is @ total) (t : t list) : {r_ : unit | Words_spec.is_nameless t === (Cell_spec.same_list [] t || Cell_spec.same_list [ 110Z; 97Z ] t  || Cell_spec.same_list [ 110Z; 47Z; 97Z ] t  || Cell_spec.same_list (Words_spec.no_data ()) t)} = Words_spec.is_nameless_def t
let (w_name_key_is @ total) (b : Cell_spec.bag) : {r_ : unit | Words_spec.name_key b === (match b with Cell_spec.Blank -> [ 1_114_112Z ] | Cell_spec.Full l -> let t = Words_spec.tidy l in if Words_spec.is_nameless t then [ 1_114_112Z ] else t)} = Words_spec.name_key_def b
let (w_record_key_is @ total) (x : Cell_spec.line) : {r_ : unit | Words_spec.record_key x === (Words_spec.joined (Words_spec.name_key x.one) (-1Z :: Words_spec.name_key x.two))} = Words_spec.record_key_def x
(* rule_spec.ml *)
let (r_days_before_is @ total) (y : t) (m : t) : {r_ : unit | Rule_spec.days_before y m === (if m <= 1Z then 0Z else Rule_spec.days_before y (m - 1Z) + Words_spec.month_days y (m - 1Z))} = Rule_spec.days_before_def y m
let (r_year_end_is @ total) (y : t) : {r_ : unit | Rule_spec.year_end y === (365Z * y + y / 4Z - y / 100Z + y / 400Z)} = Rule_spec.year_end_def y
let (r_day_number_is @ total) (y : t) (m : t) (d : t) : {r_ : unit | Rule_spec.day_number y m d === (Rule_spec.year_end (y - 1Z) + Rule_spec.days_before y m + d)} = Rule_spec.day_number_def y m d
let (r_season_is @ total) (y : t) (s : t) : {r_ : unit | Rule_spec.season y s === (if s = 0Z then { Rule_spec.first = Rule_spec.day_number y 7Z 1Z; behind = Rule_spec.day_number y 11Z 1Z }
  else if s = 1Z then { Rule_spec.first = Rule_spec.day_number y 11Z 1Z; behind = Rule_spec.day_number (y + 1Z) 3Z 1Z }
  else { Rule_spec.first = Rule_spec.day_number (y + 1Z) 3Z 1Z; behind = Rule_spec.day_number (y + 1Z) 7Z 1Z })} = Rule_spec.season_def y s
let (r_period_is @ total) (x : Cell_spec.line) : {r_ : unit | Rule_spec.period x === (let b = Rule_spec.day_number (Cell_spec.field x.nums 0Z) (Cell_spec.field x.nums 1Z) (Cell_spec.field x.nums 2Z) in { Rule_spec.days = { Rule_spec.first = b; behind = b + Cell_spec.field x.nums 3Z }; value = Cell_spec.plain (Cell_spec.field x.nums 4Z) })} = Rule_spec.period_def x
let (r_periods_is @ total) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.periods l === (match l with [] -> [] | x :: rest -> Rule_spec.period x :: Rule_spec.periods rest)} = Rule_spec.periods_def l
let (r_larger_is @ total) (a : t) (b : t) : {r_ : unit | Rule_spec.larger a b === (if a < b then b else a)} = Rule_spec.larger_def a b
let (r_smaller_is @ total) (a : t) (b : t) : {r_ : unit | Rule_spec.smaller a b === (if a < b then a else b)} = Rule_spec.smaller_def a b
let (r_common_is @ total) (a : Rule_spec.span) (b : Rule_spec.span) : {r_ : unit | Rule_spec.common a b === (Rule_spec.larger 0Z (Rule_spec.smaller a.behind b.behind - Rule_spec.larger a.first b.first))} = Rule_spec.common_def a b
let (r_begins_in_is @ total) (a : Rule_spec.span) (b : Rule_spec.span) : {r_ : unit | Rule_spec.begins_in a b === (b.first <= a.first && a.first < b.behind)} = Rule_spec.begins_in_def a b
let (r_places_is @ total) (by_days : bool) (z : Rule_spec.span) (l : Rule_spec.period list) : {r_ : unit | Rule_spec.places by_days z l === (match l with [] -> [] | p :: rest -> if (if by_days then Rule_spec.common p.days z > 0Z else Rule_spec.begins_in p.days z) then p :: Rule_spec.places by_days z rest else Rule_spec.places by_days z rest)} = Rule_spec.places_def by_days z l
let (r_values_is @ total) (l : Rule_spec.period list) : {r_ : unit | Rule_spec.values l === (match l with [] -> [] | p :: rest -> p.value :: Rule_spec.values rest)} = Rule_spec.values_def l
let (r_known_sum_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.known_sum l === (match l with [] -> 0Z | c :: rest -> (if c.why = 0Z then c.v else 0Z) + Rule_spec.known_sum rest)} = Rule_spec.known_sum_def l
let (r_last_known_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.last_known l === (match l with [] -> Cell_spec.m () | c :: rest -> if Cell_spec.knowns rest <> 0Z || c.why <> 0Z then Rule_spec.last_known rest else c.v)} = Rule_spec.last_known_def l
let (r_by_days_sum_is @ total) (z : Rule_spec.span) (l : Rule_spec.period list) : {r_ : unit | Rule_spec.by_days_sum z l === (match l with
  | [] -> { Rule_spec.over_ = 0Z; under = 1Z }
  | p :: rest ->
  let f = Rule_spec.by_days_sum z rest in
  if p.value.why <> 0Z then f else begin let n = p.days.behind - p.days.first in { Rule_spec.over_ = f.over_ * n + p.value.v * Rule_spec.common p.days z * f.under; under = f.under * n } end)} = Rule_spec.by_days_sum_def z l
let (r_known_days_is @ total) (z : Rule_spec.span) (l : Rule_spec.period list) : {r_ : unit | Rule_spec.known_days z l === (match l with [] -> 0Z | p :: rest -> (if p.value.why = 0Z then Rule_spec.common p.days z else 0Z) + Rule_spec.known_days z rest)} = Rule_spec.known_days_def z l
let (r_season_figure_is @ total) (set : t) (take : t) (gaps : t) (z : Rule_spec.span) (l : Rule_spec.period list) (rest : t list) : {r_ : unit | Rule_spec.season_figure set take gaps z l rest === (let by_days = set = 1Z && take = 0Z in
  let p = Rule_spec.places by_days z l in let c = Rule_spec.values p in
  let f = Rule_spec.by_days_sum z p in
  Cell_spec.put (Cell_spec.over (Cell_spec.gap_reason gaps c) (if take = 1Z then Rule_spec.last_known c else if by_days then Cell_spec.nearest f.over_ f.under else Rule_spec.known_sum c)) (Cell_spec.knowns c :: Cell_spec.count c :: Rule_spec.known_days z l :: z.behind - z.first :: rest))} = Rule_spec.season_figure_def set take gaps z l rest
let (r_seasons_is @ total) (set : t) (take : t) (gaps : t) (l : Rule_spec.period list) (y : t) (last : t) : {r_ : unit | Rule_spec.seasons set take gaps l y last === (if y <= last then Rule_spec.season_figure set take gaps (Rule_spec.season y 0Z) l (Rule_spec.season_figure set take gaps (Rule_spec.season y 1Z) l (Rule_spec.season_figure set take gaps (Rule_spec.season y 2Z) l (Rule_spec.seasons set take gaps l (y + 1Z) last))) else [])} = Rule_spec.seasons_def set take gaps l y last
let (r_keys_of_is @ total) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.keys_of l === (match l with [] -> [] | x :: rest -> Cell_spec.key x :: Rule_spec.keys_of rest)} = Rule_spec.keys_of_def l
let (r_without_number_is @ total) (l : t list) : {r_ : unit | Rule_spec.without_number l === (match l with [] -> 0Z | v :: rest -> Cell_spec.one_if (v < 1Z) + Rule_spec.without_number rest)} = Rule_spec.without_number_def l
let (r_once_is @ total) (seen : t list) (l : t list) : {r_ : unit | Rule_spec.once seen l === (match l with [] -> [] | v :: rest -> if v < 1Z || Cell_spec.is_in v seen then Rule_spec.once seen rest else v :: Rule_spec.once (v :: seen) rest)} = Rule_spec.once_def seen l
let (r_level_of_is @ total) (la : t) (lb : t) (p : Cell_spec.figure) (a : Cell_spec.figure) (b : Cell_spec.figure) : {r_ : unit | Rule_spec.level_of la lb p a b === (let why = Cell_spec.first_missing [ p; a; b ] in
  if why <> 0Z then Cell_spec.missing why else if p.v = 0Z || a.v + b.v > p.v then Cell_spec.missing 5Z else Cell_spec.known (Cell_spec.one_if (10_000Z * a.v > la * p.v) + Cell_spec.one_if (10_000Z * b.v > lb * p.v)))} = Rule_spec.level_of_def la lb p a b
let (r_village_is @ total) (la : t) (lb : t) (census : Cell_spec.layer) (k : t) : {r_ : unit | Rule_spec.village la lb census k === (let p = Cell_spec.cell census k 1Z in let a = Cell_spec.cell census k 2Z in let b = Cell_spec.cell census k 3Z in { Rule_spec.number = k; p; a; b; level = Rule_spec.level_of la lb p a b })} = Rule_spec.village_def la lb census k
let (r_villages_is @ total) (la : t) (lb : t) (census : Cell_spec.layer) (l : t list) : {r_ : unit | Rule_spec.villages la lb census l === (match l with [] -> [] | k :: rest -> Rule_spec.village la lb census k :: Rule_spec.villages la lb census rest)} = Rule_spec.villages_def la lb census l
let (r_levels_is @ total) (l : Rule_spec.village list) : {r_ : unit | Rule_spec.levels l === (match l with [] -> [] | x :: rest -> x.level :: Rule_spec.levels rest)} = Rule_spec.levels_def l
let (r_is_marked_is @ total) (need : t) (x : Rule_spec.village) : {r_ : unit | Rule_spec.is_marked need x === (x.level.why = 0Z && (x.level.v = 2Z || (need = 1Z && x.level.v = 1Z)))} = Rule_spec.is_marked_def need x
let (r_people_is @ total) (what : t) (x : Rule_spec.village) : {r_ : unit | Rule_spec.people what x === (if what = 0Z then 1Z else if what = 1Z then x.p.v else if what = 2Z then x.a.v else if what = 3Z then x.b.v else x.p.v - x.a.v - x.b.v)} = Rule_spec.people_def what x
let (r_marked_is @ total) (need : t) (what : t) (l : Rule_spec.village list) : {r_ : unit | Rule_spec.marked need what l === (match l with [] -> 0Z | x :: rest -> (if Rule_spec.is_marked need x then Rule_spec.people what x else 0Z) + Rule_spec.marked need what rest)} = Rule_spec.marked_def need what l
let (r_each_level_is @ total) (l : Rule_spec.village list) : {r_ : unit | Rule_spec.each_level l === (match l with [] -> [] | x :: rest -> x.number :: Cell_spec.put x.level (Rule_spec.each_level rest))} = Rule_spec.each_level_def l
let (r_groups_answer_is @ total) (need : t) (gaps : t) (rows : t list) (l : Rule_spec.village list) : {r_ : unit | Rule_spec.groups_answer need gaps rows l === (let c = Rule_spec.levels l in let why = Cell_spec.gap_reason gaps c in let sum (what : t) : Cell_spec.figure = Cell_spec.over why (Rule_spec.marked need what l) in
  Rule_spec.without_number rows :: Cell_spec.put (sum 0Z) (Cell_spec.put (sum 1Z) (Cell_spec.put (sum 2Z) (Cell_spec.put (sum 3Z) (Cell_spec.put (sum 4Z) (Cell_spec.knowns c :: Cell_spec.count c :: Rule_spec.each_level l))))))} = Rule_spec.groups_answer_def need gaps rows l
let (r_marks_of_is @ total) (lists : Cell_spec.layer) (marks : Cell_spec.layer) (village : t) (w : t) (last : t) : {r_ : unit | Rule_spec.marks_of lists marks village w last === (if w <= last then (match Cell_spec.bag_cell lists w with Cell_spec.Full l when Cell_spec.is_in village l -> Cell_spec.cell marks w 1Z :: Rule_spec.marks_of lists marks village (w + 1Z) last | _ -> Rule_spec.marks_of lists marks village (w + 1Z) last) else [])} = Rule_spec.marks_of_def lists marks village w last
let (r_largest_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.largest l === (match l with [] -> Cell_spec.m () | c :: rest -> let r = Rule_spec.largest rest in if c.why <> 0Z || c.v < r then r else c.v)} = Rule_spec.largest_def l
let (r_mark_is @ total) (gaps : t) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.mark gaps l === ({ Rule_spec.of_ = Cell_spec.over (Cell_spec.gap_reason gaps l) (Rule_spec.largest l); k = Cell_spec.knowns l; n = Cell_spec.count l })} = Rule_spec.mark_def gaps l
let (r_all_marks_is @ total) (gaps : t) (lists : Cell_spec.layer) (marks : Cell_spec.layer) (last : t) (l : t list) : {r_ : unit | Rule_spec.all_marks gaps lists marks last l === (match l with [] -> [] | v :: rest -> Rule_spec.mark gaps (Rule_spec.marks_of lists marks v 1Z last) :: Rule_spec.all_marks gaps lists marks last rest)} = Rule_spec.all_marks_def gaps lists marks last l
let (r_how_often_is @ total) (v : t) (l : Rule_spec.mark list) : {r_ : unit | Rule_spec.how_often v l === (match l with [] -> 0Z | x :: rest -> Cell_spec.one_if (x.of_.v = v) + Rule_spec.how_often v rest)} = Rule_spec.how_often_def v l
let (r_without_list_is @ total) (lists : Cell_spec.layer) (w : t) (last : t) : {r_ : unit | Rule_spec.without_list lists w last === (if w <= last then Cell_spec.one_if (match Cell_spec.bag_cell lists w with Cell_spec.Blank -> true | Cell_spec.Full _ -> false) + Rule_spec.without_list lists (w + 1Z) last else 0Z)} = Rule_spec.without_list_def lists w last
let (r_each_mark_is @ total) (l : Rule_spec.mark list) : {r_ : unit | Rule_spec.each_mark l === (match l with [] -> [] | x :: rest -> Cell_spec.put x.of_ (x.k :: x.n :: Rule_spec.each_mark rest))} = Rule_spec.each_mark_def l
let (r_marks_answer_is @ total) (unlisted : t) (l : Rule_spec.mark list) : {r_ : unit | Rule_spec.marks_answer unlisted l === (Rule_spec.how_often 1Z l :: Rule_spec.how_often 0Z l :: Rule_spec.how_often (Cell_spec.m ()) l :: unlisted :: Rule_spec.each_mark l)} = Rule_spec.marks_answer_def unlisted l
let (r_fish_is @ total) (limit : t) (r : Cell_spec.figure) (z : Cell_spec.figure) (trend : Cell_spec.figure) (rest : t list) : {r_ : unit | Rule_spec.fish limit r z trend rest === (let why = Cell_spec.first_missing [ r; z; trend ] in
  let a = r.v > limit in let b = z.v > limit in let c = trend.v <> -1Z in
  Cell_spec.put (Cell_spec.over why (34Z * Cell_spec.one_if a + 33Z * Cell_spec.one_if b + 33Z * Cell_spec.one_if c)) (Cell_spec.put (Cell_spec.over why (Cell_spec.one_if (a && b && c))) rest))} = Rule_spec.fish_def limit r z trend rest
let (r_class_by_number_is @ total) (low : t) (high : t) (top : t) (v : t) : {r_ : unit | Rule_spec.class_by_number low high top v === (if v = Cell_spec.m () then Cell_spec.missing 4Z else if v < low then Cell_spec.known 3Z else if v > high || (top = 0Z && v = high) then Cell_spec.known 1Z else Cell_spec.known 2Z)} = Rule_spec.class_by_number_def low high top v
let (r_class_of_is @ total) (use : t) (low : t) (high : t) (top : t) (name : Cell_spec.bag) (v : t) : {r_ : unit | Rule_spec.class_of use low high top name v === (let a = Words_spec.class_by_name name in let b = Rule_spec.class_by_number low high top v in if use = 0Z then a else if use = 1Z then b else if a.why = 4Z then b else a)} = Rule_spec.class_of_def use low high top name v
let (r_score_is @ total) (c : Cell_spec.figure) : {r_ : unit | Rule_spec.score c === (if c.why <> 0Z then Cell_spec.m () else if c.v = 1Z then 100Z else if c.v = 2Z then 66Z else 33Z)} = Rule_spec.score_def c
let (r_put_class_is @ total) (c : Cell_spec.figure) (rest : t list) : {r_ : unit | Rule_spec.put_class c rest === (Cell_spec.put c (Rule_spec.score c :: rest))} = Rule_spec.put_class_def c rest
let (r_schools_is @ total) (le : t) (lh : t) (e : Cell_spec.figure) (h : Cell_spec.figure) : {r_ : unit | Rule_spec.schools le lh e h === (let why = Cell_spec.first_missing [ e; h ] in Cell_spec.over why (if e.v > le && h.v > lh then 3Z else if e.v < le && h.v < lh then 1Z else 2Z))} = Rule_spec.schools_def le lh e h
let (r_record_keys_is @ total) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.record_keys l === (match l with [] -> [] | x :: rest -> Words_spec.record_key x :: Rule_spec.record_keys rest)} = Rule_spec.record_keys_def l
let (r_insert_is @ total) (k : t list) (l : t list list) : {r_ : unit | Rule_spec.insert k l === (match l with [] -> [ k ] | x :: rest -> let o = Words_spec.order k x in if o = 0Z then l else if o < 0Z then k :: l else x :: Rule_spec.insert k rest)} = Rule_spec.insert_def k l
let (r_sorted_is @ total) (l : t list list) : {r_ : unit | Rule_spec.sorted l === (match l with [] -> [] | k :: rest -> Rule_spec.insert k (Rule_spec.sorted rest))} = Rule_spec.sorted_def l
let (r_tally_is @ total) (l : t list list) : {r_ : unit | Rule_spec.tally l === (match l with [] -> 0Z | _ :: rest -> 1Z + Rule_spec.tally rest)} = Rule_spec.tally_def l
let (r_place_in_is @ total) (k : t list) (i : t) (l : t list list) : {r_ : unit | Rule_spec.place_in k i l === (match l with [] -> 0Z | x :: rest -> if Words_spec.order k x = 0Z then i else Rule_spec.place_in k (i + 1Z) rest)} = Rule_spec.place_in_def k i l
let (r_ranks_in_is @ total) (groups : t list list) (l : t list list) (rest : t list) : {r_ : unit | Rule_spec.ranks_in groups l rest === (match l with [] -> rest | k :: l -> Rule_spec.place_in k 1Z groups :: Rule_spec.ranks_in groups l rest)} = Rule_spec.ranks_in_def groups l rest
let (r_settlements_is @ total) (keys : t list list) (groups : t list list) : {r_ : unit | Rule_spec.settlements keys groups === (Rule_spec.tally groups :: Rule_spec.ranks_in groups keys (Rule_spec.ranks_in keys groups []))} = Rule_spec.settlements_def keys groups
let (r_share_key_is @ total) (v : t) (i : t) : {r_ : unit | Rule_spec.share_key v i === ([ - v; i ])} = Rule_spec.share_key_def v i
let (r_share_keys_is @ total) (i : t) (l : t list) : {r_ : unit | Rule_spec.share_keys i l === (match l with [] -> [] | v :: rest -> Rule_spec.share_key v i :: Rule_spec.share_keys (i + 1Z) rest)} = Rule_spec.share_keys_def i l
let (r_percent_is @ total) (v : t) : {r_ : unit | Rule_spec.percent v === (Cell_spec.nearest v 100Z)} = Rule_spec.percent_def v
let (r_each_share_is @ total) (l : t list list) : {r_ : unit | Rule_spec.each_share l === (match l with [] -> [] | k :: rest -> let v = - Cell_spec.field k 0Z in Cell_spec.field k 1Z :: (if v = Cell_spec.m () then Cell_spec.m () else Rule_spec.percent v) :: Rule_spec.each_share rest)} = Rule_spec.each_share_def l
let (r_total_is @ total) (l : t list) : {r_ : unit | Rule_spec.total l === (match l with [] -> 0Z | v :: rest -> v + Rule_spec.total rest)} = Rule_spec.total_def l
let (r_shares_answer_is @ total) (least : t) (l : t list) : {r_ : unit | Rule_spec.shares_answer least l === (let why = (match l with [] -> 5Z | _ -> if Cell_spec.is_in (Cell_spec.m ()) l then 4Z else 0Z) in let left = 1_000_000Z - Rule_spec.total l in
  Cell_spec.put (Cell_spec.over why (Rule_spec.percent left)) (Cell_spec.put (Cell_spec.over why (Cell_spec.one_if (left > least))) (Cell_spec.put (Cell_spec.over why (Cell_spec.one_if (left < - least))) (Rule_spec.each_share (Rule_spec.sorted (Rule_spec.share_keys 1Z l))))))} = Rule_spec.shares_answer_def least l
let (r_is_stress_is @ total) (x : Cell_spec.line) : {r_ : unit | Rule_spec.is_stress x === (Cell_spec.field x.nums 1Z = 1Z)} = Rule_spec.is_stress_def x
let (r_entries_is @ total) (x : Cell_spec.line) : {r_ : unit | Rule_spec.entries x === (match x.one with Cell_spec.Blank -> [] | Cell_spec.Full l -> l)} = Rule_spec.entries_def x
let (r_stresses_is @ total) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.stresses l === (match l with [] -> [] | x :: rest -> if Rule_spec.is_stress x then Cell_spec.key x :: Rule_spec.stresses rest else Rule_spec.stresses rest)} = Rule_spec.stresses_def l
let (r_stresses_in_is @ total) (w : t) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.stresses_in w l === (match l with [] -> [] | x :: rest -> if Rule_spec.is_stress x && Cell_spec.is_in w (Rule_spec.entries x) then Cell_spec.key x :: Rule_spec.stresses_in w rest else Rule_spec.stresses_in w rest)} = Rule_spec.stresses_in_def w l
let (r_different_is @ total) (l : t list) : {r_ : unit | Rule_spec.different l === (match l with [] -> 0Z | v :: rest -> Cell_spec.one_if (not (Cell_spec.is_in v rest)) + Rule_spec.different rest)} = Rule_spec.different_def l
let (r_each_watershed_is @ total) (patterns : Cell_spec.layer) (w : t) (last : t) : {r_ : unit | Rule_spec.each_watershed patterns w last === (if w <= last then Cell_spec.put (match patterns with Cell_spec.Absent -> Cell_spec.missing 1Z | Cell_spec.Lines l -> Cell_spec.known (Rule_spec.different (Rule_spec.stresses_in w l))) (Rule_spec.each_watershed patterns (w + 1Z) last) else [])} = Rule_spec.each_watershed_def patterns w last
let (r_patterns_answer_is @ total) (patterns : Cell_spec.layer) (last : t) : {r_ : unit | Rule_spec.patterns_answer patterns last === (Cell_spec.put (match patterns with Cell_spec.Absent -> Cell_spec.missing 1Z | Cell_spec.Lines l -> Cell_spec.known (Rule_spec.different (Rule_spec.stresses l))) (Rule_spec.each_watershed patterns 1Z last))} = Rule_spec.patterns_answer_def patterns last
let (r_is_present_is @ total) (c : Cell_spec.figure) : {r_ : unit | Rule_spec.is_present c === (c.why = 0Z && c.v > 0Z)} = Rule_spec.is_present_def c
let (r_presence_is @ total) (c : Cell_spec.figure) : {r_ : unit | Rule_spec.presence c === (if c.why <> 0Z then Cell_spec.m () else Cell_spec.one_if (Rule_spec.is_present c))} = Rule_spec.presence_def c
let (r_present_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.present l === (match l with [] -> 0Z | c :: rest -> Cell_spec.one_if (Rule_spec.is_present c) + Rule_spec.present rest)} = Rule_spec.present_def l
let (r_mixture_is @ total) (l : Cell_spec.figure list) : {r_ : unit | Rule_spec.mixture l === (let g = Rule_spec.present l in if g >= 2Z then Cell_spec.known 2Z else if Cell_spec.knowns l <> Cell_spec.count l then Cell_spec.missing 4Z else if g = 1Z then Cell_spec.known 1Z else Cell_spec.missing 5Z)} = Rule_spec.mixture_def l
let (r_acres_is @ total) (v : t) : {r_ : unit | Rule_spec.acres v === (Cell_spec.nearest (390_625_000Z * v) 158_080_329Z)} = Rule_spec.acres_def v
let (r_square_km_is @ total) (v : t) : {r_ : unit | Rule_spec.square_km v === (Cell_spec.nearest v 10_000Z)} = Rule_spec.square_km_def v
let (r_is_counted_is @ total) (side : t) (status : t) (x : Cell_spec.line) : {r_ : unit | Rule_spec.is_counted side status x === (Cell_spec.key x = side && Cell_spec.field x.nums 1Z = status && Cell_spec.field x.nums 2Z = 0Z)} = Rule_spec.is_counted_def side status x
let (r_counted_is @ total) (side : t) (status : t) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.counted side status l === (match l with [] -> 0Z | x :: rest -> Cell_spec.one_if (Rule_spec.is_counted side status x) + Rule_spec.counted side status rest)} = Rule_spec.counted_def side status l
let (r_left_out_is @ total) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.left_out l === (match l with [] -> 0Z | x :: rest -> Cell_spec.one_if (Cell_spec.field x.nums 2Z = 1Z) + Rule_spec.left_out rest)} = Rule_spec.left_out_def l
let (r_submitted_is @ total) (as_ : t) (n2 : t) (n3 : t) (n4 : t) (n5 : t) : {r_ : unit | Rule_spec.submitted as_ n2 n3 n4 n5 === (if as_ = 0Z then n2 else if as_ = 1Z then n2 + n3 else n2 + n3 + n4 + n5)} = Rule_spec.submitted_def as_ n2 n3 n4 n5
let (r_side_numbers_is @ total) (as_ : t) (side : t) (l : Cell_spec.line list) (rest : t list) : {r_ : unit | Rule_spec.side_numbers as_ side l rest === (let n (status : t) : t = Rule_spec.counted side status l in
  n 1Z :: Rule_spec.submitted as_ (n 2Z) (n 3Z) (n 4Z) (n 5Z) :: n 3Z :: n 4Z :: n 5Z :: n (Cell_spec.m ()) :: rest)} = Rule_spec.side_numbers_def as_ side l rest
let (r_status_answer_is @ total) (as_ : t) (l : Cell_spec.line list) : {r_ : unit | Rule_spec.status_answer as_ l === (Rule_spec.side_numbers as_ 1Z l (Rule_spec.side_numbers as_ 2Z l [ Rule_spec.left_out l ]))} = Rule_spec.status_answer_def as_ l
(* question_spec.ml *)
let (q_number_is @ total) (w : Question_spec.word) : {r_ : unit | Question_spec.number w === (match w with Some v -> v | None -> Cell_spec.m ())} = Question_spec.number_def w
let (q_is_odd_is @ total) (w : Question_spec.word) : {r_ : unit | Question_spec.is_odd w === (match w with Some _ -> false | None -> true)} = Question_spec.is_odd_def w
let (q_numbers_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.numbers l === (match l with [] -> [] | w :: rest -> Question_spec.number w :: Question_spec.numbers rest)} = Question_spec.numbers_def l
let (q_odd_among_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.odd_among l === (match l with [] -> false | w :: rest -> Question_spec.is_odd w || Question_spec.odd_among rest)} = Question_spec.odd_among_def l
let (q_is_kind_is @ total) (k : t) : {r_ : unit | Question_spec.is_kind k === (3Z <= k && k <= 15Z)} = Question_spec.is_kind_def k
let (q_arguments_is @ total) (k : t) : {r_ : unit | Question_spec.arguments k === (if k = 4Z then 5Z else if k = 5Z || k = 8Z then 4Z else if k = 6Z || k = 9Z then 2Z else if k = 7Z || k = 11Z || k = 12Z || k = 15Z then 1Z else 0Z)} = Question_spec.arguments_def k
let (q_numbers_of_is @ total) (k : t) (table : t) : {r_ : unit | Question_spec.numbers_of k table === (if table = 1Z then (if k = 3Z || k = 10Z then 0Z else if k = 9Z || k = 12Z then 2Z else if k = 7Z || k = 15Z then 3Z else if k = 13Z then 4Z else if k = 4Z then 5Z else 1Z)
  else if table = 2Z && k = 5Z then 4Z else if table = 3Z && k = 6Z then 2Z else 1Z)} = Question_spec.numbers_of_def k table
let (q_bags_of_is @ total) (k : t) (table : t) : {r_ : unit | Question_spec.bags_of k table === (if table = 1Z then (if k = 3Z || k = 10Z then 2Z else if k = 8Z || k = 12Z then 1Z else 0Z) else if table = 2Z && k = 6Z then 1Z else 0Z)} = Question_spec.bags_of_def k table
let (q_split_is @ total) (n : t) (l : Question_spec.word list) : {r_ : unit | Question_spec.split n l === (if n <= 0Z then Question_spec.Split ([], l) else match l with [] -> Question_spec.Short | w :: rest -> (match Question_spec.split (n - 1Z) rest with Question_spec.Split (a, b) -> Question_spec.Split (w :: a, b) | Question_spec.Short -> Question_spec.Short))} = Question_spec.split_def n l
let (q_bag_of_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.bag_of l === (match l with
  | Some n :: l -> if n = Cell_spec.m () then Question_spec.Bag (Cell_spec.Blank, false, l) else if n < 0Z then Question_spec.No_bag else (match Question_spec.split n l with Question_spec.Split (a, b) -> Question_spec.Bag (Cell_spec.Full (Question_spec.numbers a), Question_spec.odd_among a, b) | Question_spec.Short -> Question_spec.No_bag)
  | _ -> Question_spec.No_bag)} = Question_spec.bag_of_def l
let (q_line_of_is @ total) (g : t) (h : t) (l : Question_spec.word list) : {r_ : unit | Question_spec.line_of g h l === (match Question_spec.split g l with
  | Question_spec.Short -> Question_spec.No_line
  | Question_spec.Split (a, l) ->
  let nums = Question_spec.numbers a in let odd = Question_spec.odd_among a in
  if h = 0Z then Question_spec.Line ({ Cell_spec.nums; one = Cell_spec.Blank; two = Cell_spec.Blank; odd }, l)
  else
  (match Question_spec.bag_of l with
  | Question_spec.No_bag -> Question_spec.No_line
  | Question_spec.Bag (one, o, l) ->
  if h = 1Z then Question_spec.Line ({ Cell_spec.nums; one; two = Cell_spec.Blank; odd = odd || o }, l)
  else (match Question_spec.bag_of l with Question_spec.No_bag -> Question_spec.No_line | Question_spec.Bag (two, p, l) -> Question_spec.Line ({ Cell_spec.nums; one; two; odd = odd || o || p }, l))))} = Question_spec.line_of_def g h l
let (q_lines_of_is @ total) (g : t) (h : t) (n : t) (l : Question_spec.word list) : {r_ : unit | Question_spec.lines_of g h n l === (if n <= 0Z then Question_spec.Lines_of ([], l)
  else match Question_spec.line_of g h l with Question_spec.No_line -> Question_spec.No_lines | Question_spec.Line (x, l) -> (match Question_spec.lines_of g h (n - 1Z) l with Question_spec.Lines_of (xs, l) -> Question_spec.Lines_of (x :: xs, l) | Question_spec.No_lines -> Question_spec.No_lines))} = Question_spec.lines_of_def g h n l
let (q_layer_of_is @ total) (g : t) (h : t) (l : Question_spec.word list) : {r_ : unit | Question_spec.layer_of g h l === (match l with
  | Some there :: l ->
  if there = 0Z then Question_spec.Layer (Cell_spec.Absent, l)
  else if there = 1Z then
  (match l with Some n :: l -> if n < 0Z then Question_spec.No_layer else (match Question_spec.lines_of g h n l with Question_spec.Lines_of (xs, l) -> Question_spec.Layer (Cell_spec.Lines xs, l) | Question_spec.No_lines -> Question_spec.No_layer) | _ -> Question_spec.No_layer)
  else Question_spec.No_layer
  | _ -> Question_spec.No_layer)} = Question_spec.layer_of_def g h l
let (q_is_text_is @ total) (b : Cell_spec.bag) : {r_ : unit | Question_spec.is_text b === (match b with Cell_spec.Blank -> true | Cell_spec.Full l -> Words_spec.all_characters l)} = Question_spec.is_text_def b
let (q_are_texts_is @ total) (l : Cell_spec.line list) : {r_ : unit | Question_spec.are_texts l === (match l with [] -> true | x :: rest -> Question_spec.is_text x.one && Question_spec.is_text x.two && Question_spec.are_texts rest)} = Question_spec.are_texts_def l
let (q_has_texts_is @ total) (k : t) : {r_ : unit | Question_spec.has_texts k === (k = 3Z || k = 8Z || k = 10Z)} = Question_spec.has_texts_def k
let (q_is_there_is @ total) (l : Cell_spec.layer) : {r_ : unit | Question_spec.is_there l === (match l with Cell_spec.Absent -> false | Cell_spec.Lines _ -> true)} = Question_spec.is_there_def l
let (q_is_formed_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.is_formed q === (let k = q.kind in let n = Question_spec.arguments k in
  (1Z <= n || q.a = 0Z) && (2Z <= n || q.b = 0Z) && (3Z <= n || q.c = 0Z) && (4Z <= n || q.d = 0Z) && (5Z <= n || q.e = 0Z)
  && (Question_spec.is_there q.table1 || k = 12Z) && (not (Question_spec.is_there q.table2) || k = 5Z || k = 6Z) && (not (Question_spec.is_there q.table3) || k = 6Z)
  && (not (Question_spec.has_texts k) || Question_spec.are_texts (Cell_spec.lines_in q.table1)))} = Question_spec.is_formed_def q
let (q_is_empty_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.is_empty l === (match l with [] -> true | _ -> false)} = Question_spec.is_empty_def l
let (q_read_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.read l === (match l with
  | Some kind :: a :: b :: c :: d :: e :: l ->
  if not (Question_spec.is_kind kind) then None
  else
  (match Question_spec.layer_of (Question_spec.numbers_of kind 1Z) (Question_spec.bags_of kind 1Z) l with
  | Question_spec.No_layer -> None
  | Question_spec.Layer (table1, l) ->
  (match Question_spec.layer_of (Question_spec.numbers_of kind 2Z) (Question_spec.bags_of kind 2Z) l with
  | Question_spec.No_layer -> None
  | Question_spec.Layer (table2, l) ->
  (match Question_spec.layer_of (Question_spec.numbers_of kind 3Z) (Question_spec.bags_of kind 3Z) l with
  | Question_spec.No_layer -> None
  | Question_spec.Layer (table3, l) ->
  let q = { Question_spec.kind; a = Question_spec.number a; b = Question_spec.number b; c = Question_spec.number c; d = Question_spec.number d; e = Question_spec.number e; odd_ = Question_spec.is_odd a || Question_spec.is_odd b || Question_spec.is_odd c || Question_spec.is_odd d || Question_spec.is_odd e; table1; table2; table3 } in
  if Question_spec.is_empty l && Question_spec.is_formed q then Some q else None)))
  | _ -> None)} = Question_spec.read_def l
let (q_from_to_is @ total) (low : t) (v : t) (high : t) : {r_ : unit | Question_spec.from_to low v high === (low <= v && v <= high)} = Question_spec.from_to_def low v high
let (q_arguments_right_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.arguments_right q === (let k = q.kind in
  not q.odd_
  && (if k = 4Z then Question_spec.from_to 1_900Z q.a 2_200Z && Question_spec.from_to 1_900Z q.b 2_200Z && q.a <= q.b && q.b - q.a + 1Z <= 100Z && Question_spec.from_to 0Z q.c 1Z && Question_spec.from_to 0Z q.d 1Z && Question_spec.from_to 0Z q.e 1Z
  else if k = 5Z then Question_spec.from_to 0Z q.a 10_000Z && Question_spec.from_to 0Z q.b 10_000Z && Question_spec.from_to 0Z q.c 1Z && Question_spec.from_to 0Z q.d 1Z
  else if k = 6Z then Question_spec.from_to 1Z q.a 100_000Z && Question_spec.from_to 0Z q.b 1Z
  else if k = 7Z || k = 11Z then Question_spec.from_to 0Z q.a 1_000_000Z
  else if k = 8Z then Question_spec.from_to 0Z q.a 2Z && Question_spec.from_to 0Z q.b 1_000_000_000Z && Question_spec.from_to 0Z q.c 1_000_000_000Z && q.b <= q.c && Question_spec.from_to 0Z q.d 1Z
  else if k = 9Z then Question_spec.from_to 0Z q.a 20_015_114Z && Question_spec.from_to 0Z q.b 20_015_114Z
  else if k = 12Z then Question_spec.from_to 1Z q.a 100_000Z
  else if k = 15Z then Question_spec.from_to 0Z q.a 2Z
  else true))} = Question_spec.arguments_right_def q
let (q_most_lines_is @ total) (k : t) : {r_ : unit | Question_spec.most_lines k === (if k = 4Z then 10_000Z else if k = 11Z then 1_000Z else 10_000_000Z)} = Question_spec.most_lines_def k
let (q_most_in_bag_is @ total) (k : t) : {r_ : unit | Question_spec.most_in_bag k === (if k = 6Z || k = 12Z then 100_000Z else 1_000Z)} = Question_spec.most_in_bag_def k
let (q_is_short_is @ total) (most : t) (b : Cell_spec.bag) : {r_ : unit | Question_spec.is_short most b === (match b with Cell_spec.Blank -> true | Cell_spec.Full l -> Cell_spec.length l <= most)} = Question_spec.is_short_def most b
let (q_all_short_is @ total) (most : t) (l : Cell_spec.line list) : {r_ : unit | Question_spec.all_short most l === (match l with [] -> true | x :: rest -> Question_spec.is_short most x.one && Question_spec.is_short most x.two && Question_spec.all_short most rest)} = Question_spec.all_short_def most l
let (q_asked_is @ total) (l : Cell_spec.line list) : {r_ : unit | Question_spec.asked l === (match l with [] -> [] | x :: rest -> if x.odd then Question_spec.asked rest else Cell_spec.key x :: Question_spec.asked rest)} = Question_spec.asked_def l
let (q_all_different_is @ total) (l : t list) : {r_ : unit | Question_spec.all_different l === (match l with [] -> true | v :: rest -> not (Cell_spec.is_in v rest) && Question_spec.all_different rest)} = Question_spec.all_different_def l
let (q_sizes_right_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.sizes_right q === (let k = q.kind in let l1 = Cell_spec.lines_in q.table1 in let l2 = Cell_spec.lines_in q.table2 in
  Cell_spec.how_many l1 <= Question_spec.most_lines k && Cell_spec.how_many l2 <= 10_000_000Z && Cell_spec.how_many (Cell_spec.lines_in q.table3) <= 10_000_000Z
  && Question_spec.all_short (Question_spec.most_in_bag k) l1 && Question_spec.all_short (Question_spec.most_in_bag k) l2 && (k <> 6Z || Question_spec.all_different (Question_spec.asked l1)))} = Question_spec.sizes_right_def q
let (q_fits_is @ total) (r : Question_spec.range) (v : t) : {r_ : unit | Question_spec.fits r v === (match r with Question_spec.Always (low, high) -> Question_spec.from_to low v high | Question_spec.With_gaps (low, high) -> v = Cell_spec.m () || Question_spec.from_to low v high | Question_spec.From low -> low <= v)} = Question_spec.fits_def r v
let (q_range_of_is @ total) (k : t) (table : t) (j : t) : {r_ : unit | Question_spec.range_of k table j === (if k = 4Z then (if j = 0Z then Question_spec.Always (1_900Z, 2_201Z) else if j = 1Z then Question_spec.Always (1Z, 12Z) else if j = 2Z || j = 3Z then Question_spec.Always (1Z, 31Z) else Question_spec.With_gaps (-1_000_000_000Z, 1_000_000_000Z))
  else if k = 5Z then (if table = 1Z then Question_spec.With_gaps (-1_000_000_000Z, 1_000_000_000Z) else if j = 0Z then Question_spec.Always (1Z, 1_000_000_000Z) else Question_spec.With_gaps (0Z, 100_000_000Z))
  else if k = 6Z then (if table = 1Z then Question_spec.Always (1Z, 1_000_000_000Z) else if j = 0Z then Question_spec.From 1Z else Question_spec.With_gaps (0Z, 1Z))
  else if k = 7Z then (if j = 2Z then Question_spec.With_gaps (-1Z, 1Z) else Question_spec.With_gaps (0Z, 1_000_000Z))
  else if k = 8Z then Question_spec.With_gaps (0Z, 1_000_000_000Z)
  else if k = 9Z then Question_spec.With_gaps (0Z, 20_015_114Z)
  else if k = 11Z then Question_spec.With_gaps (0Z, 1_000_000Z)
  else if k = 12Z then (if j = 0Z then Question_spec.Always (1Z, 1_000_000_000Z) else Question_spec.Always (0Z, 1Z))
  else if k = 13Z then Question_spec.With_gaps (0Z, 10_000_000Z)
  else if k = 14Z then Question_spec.With_gaps (0Z, 100_000_000_000Z)
  else if j = 0Z then Question_spec.Always (1Z, 2Z) else if j = 1Z then Question_spec.With_gaps (1Z, 5Z) else Question_spec.Always (0Z, 1Z))} = Question_spec.range_of_def k table j
let (q_numbers_right_is @ total) (k : t) (table : t) (j : t) (l : t list) : {r_ : unit | Question_spec.numbers_right k table j l === (match l with [] -> true | v :: rest -> Question_spec.fits (Question_spec.range_of k table j) v && Question_spec.numbers_right k table (j + 1Z) rest)} = Question_spec.numbers_right_def k table j l
let (q_all_from_to_is @ total) (low : t) (high : t) (l : t list) : {r_ : unit | Question_spec.all_from_to low high l === (match l with [] -> true | v :: rest -> Question_spec.from_to low v high && Question_spec.all_from_to low high rest)} = Question_spec.all_from_to_def low high l
let (q_bag_right_is @ total) (k : t) (last : t) (b : Cell_spec.bag) : {r_ : unit | Question_spec.bag_right k last b === (k <> 12Z || (match b with Cell_spec.Blank -> false | Cell_spec.Full l -> Question_spec.all_from_to 1Z last l))} = Question_spec.bag_right_def k last b
let (q_lines_right_is @ total) (k : t) (table : t) (last : t) (l : Cell_spec.line list) : {r_ : unit | Question_spec.lines_right k table last l === (match l with [] -> true | x :: rest -> not x.odd && Question_spec.numbers_right k table 0Z x.nums && Question_spec.bag_right k last x.one && Question_spec.lines_right k table last rest)} = Question_spec.lines_right_def k table last l
let (q_dates_right_is @ total) (l : Cell_spec.line list) : {r_ : unit | Question_spec.dates_right l === (match l with [] -> true | x :: rest -> Words_spec.is_date (Cell_spec.field x.nums 0Z) (Cell_spec.field x.nums 1Z) (Cell_spec.field x.nums 2Z) && Question_spec.dates_right rest)} = Question_spec.dates_right_def l
let (q_in_order_is @ total) (l : Cell_spec.line list) : {r_ : unit | Question_spec.in_order l === (match l with [] -> true | x :: rest -> (match rest with [] -> true | y :: _ -> (Rule_spec.period x).Rule_spec.days.Rule_spec.behind <= (Rule_spec.period y).Rule_spec.days.Rule_spec.first) && Question_spec.in_order rest)} = Question_spec.in_order_def l
let (q_ranges_right_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.ranges_right q === (let k = q.kind in let l = Cell_spec.lines_in q.table1 in
  Question_spec.lines_right k 1Z q.a l && Question_spec.lines_right k 2Z q.a (Cell_spec.lines_in q.table2) && Question_spec.lines_right k 3Z q.a (Cell_spec.lines_in q.table3) && (k <> 4Z || (Question_spec.dates_right l && Question_spec.in_order l)))} = Question_spec.ranges_right_def q
let (q_refusal_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.refusal q === (if not (Question_spec.arguments_right q) then 11Z else if not (Question_spec.sizes_right q) then 12Z else if not (Question_spec.ranges_right q) then 13Z else 0Z)} = Question_spec.refusal_def q
let (q_block_is @ total) (q : Question_spec.question) (x : Cell_spec.line) (rest : t list) : {r_ : unit | Question_spec.block q x rest === (let k = q.kind in let v (j : t) : t = Cell_spec.field x.nums j in let f (j : t) : Cell_spec.figure = Cell_spec.plain (Cell_spec.field x.nums j) in
  if k = 3Z then Cell_spec.put (Words_spec.year_of x.one) (Words_spec.kind_of x.two :: rest)
  else if k = 7Z then Rule_spec.fish q.a (f 0Z) (f 1Z) (f 2Z) rest
  else if k = 8Z then Rule_spec.put_class (Rule_spec.class_of q.a q.b q.c q.d x.one (v 0Z)) rest
  else if k = 9Z then Rule_spec.put_class (Rule_spec.schools q.a q.b (f 0Z) (f 1Z)) rest
  else if k = 13Z then Cell_spec.put (Rule_spec.mixture [ f 0Z; f 1Z; f 2Z; f 3Z ]) (Rule_spec.presence (f 0Z) :: Rule_spec.presence (f 1Z) :: Rule_spec.presence (f 2Z) :: Rule_spec.presence (f 3Z) :: rest)
  else let a = f 0Z in Cell_spec.put (Cell_spec.over a.why (Rule_spec.acres a.v)) (Cell_spec.put (Cell_spec.over a.why (Rule_spec.square_km a.v)) rest))} = Question_spec.block_def q x rest
let (q_blocks_is @ total) (q : Question_spec.question) (l : Cell_spec.line list) : {r_ : unit | Question_spec.blocks q l === (match l with [] -> [] | x :: rest -> Question_spec.block q x (Question_spec.blocks q rest))} = Question_spec.blocks_def q l
let (q_answer_is @ total) (q : Question_spec.question) : {r_ : unit | Question_spec.answer q === (let k = q.kind in let l = Cell_spec.lines_in q.table1 in
  if k = 4Z then Rule_spec.seasons q.c q.d q.e (Rule_spec.periods l) q.a q.b
  else if k = 5Z then (let rows = Rule_spec.keys_of l in Rule_spec.groups_answer q.c q.d rows (Rule_spec.villages q.a q.b q.table2 (Rule_spec.once [] rows)))
  else if k = 6Z then Rule_spec.marks_answer (Rule_spec.without_list q.table2 1Z q.a) (Rule_spec.all_marks q.b q.table2 q.table3 q.a (Rule_spec.keys_of l))
  else if k = 10Z then (let keys = Rule_spec.record_keys l in Rule_spec.settlements keys (Rule_spec.sorted keys))
  else if k = 11Z then Rule_spec.shares_answer q.a (Rule_spec.keys_of l)
  else if k = 12Z then Rule_spec.patterns_answer q.table1 q.a
  else if k = 15Z then Rule_spec.status_answer q.a l
  else Question_spec.blocks q l)} = Question_spec.answer_def q
let (q_reply_is @ total) (l : Question_spec.word list) : {r_ : unit | Question_spec.reply l === (match Question_spec.read l with None -> [ 2Z ] | Some q -> let why = Question_spec.refusal q in if why <> 0Z then [ why ] else 0Z :: Question_spec.answer q)} = Question_spec.reply_def l
(* Whole_laws: a line and its answer, and all lines. *)
let (kept_is @ total) (l : t option list) : {u : unit | Whole_laws.kept l === (match l with [] -> [] | w :: later -> (match w with Some v -> v :: Whole_laws.kept later | None -> Whole_laws.kept later))} = Whole_laws.kept_def l
let (all_there_is @ total) (l : t option list) : {u : unit | Whole_laws.all_there l === (match l with [] -> true | w :: later -> (match w with Some _ -> Whole_laws.all_there later | None -> false))} = Whole_laws.all_there_def l
let (line_right_is @ total) (t : Text_spec.text) (out : Text_spec.text) : {u : unit | Whole_laws.line_right t out === ((
      let l = Text_laws.said (Text_spec.cut t) in let a = Whole_laws.kept (Text_laws.said (Text_spec.cut (Text_laws.bare out))) in
      Text_laws.one_line out && Text_laws.neat 0 out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Whole_laws.all_there (Text_laws.said (Text_spec.cut (Text_laws.bare out)))
      && (if not (Plain.is_question l) then a === [ 2Z ] else if Plain.is_accepted l then Plain_answers.answer_says l a else Plain.size a = 1Z && Plain.is_refused l (Plain.out a 0Z))))} = Whole_laws.line_right_def t out
let (all_right_is @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {u : unit | Whole_laws.all_right l out === ((
      match l, out with [], [] -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false))} = Whole_laws.all_right_def l out
let (all_says_is @ total) (b : Text_spec.characters) (l : Text_spec.text list) (out : Text_spec.text list) : {u : unit | Whole_laws.all_says b l out === ((out === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l out))} = Whole_laws.all_says_def b l out
END
cat > build/village_texts/letters.ml <<'END'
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
# A law for inputs that do not exist says nothing. Here are accepted questions of each section with each number of lines in table 1 that the rule allows, from none on.
cat > build/village_texts/premises.ml <<'END'
open Bigint
open Cell_spec
open Question_spec
(* {1 Accepted questions of each section, of any size}  A line of table 1 for each section, as its words in front of others and as it is read. A bag is M there, or empty
   where M is refused. The sections 4 and 6 have lines that differ: a period has to be later than the one in front of it, and a village may be asked for once. *)
let[@def transparent] gap (u : unit) : word = Some (-1_000_000_000_000Z)
let[@def] is_alike (kind : t) : bool = is_kind kind && kind <> 4Z && kind <> 6Z
let[@def] words_of (kind : t) (rest : word list) : word list =
  let o = Some 0Z in let i = Some 1Z in
  if kind = 3Z || kind = 10Z then gap () :: gap () :: rest else if kind = 5Z then i :: rest else if kind = 7Z then o :: o :: o :: rest else if kind = 8Z then o :: gap () :: rest else if kind = 9Z then o :: o :: rest
  else if kind = 12Z then i :: i :: o :: rest else if kind = 13Z then o :: o :: o :: o :: rest else if kind = 15Z then i :: i :: o :: rest else o :: rest
let[@def] line_in (kind : t) : line =
  let nums = if kind = 3Z || kind = 10Z then [] else if kind = 5Z then [ 1Z ] else if kind = 7Z then [ 0Z; 0Z; 0Z ] else if kind = 9Z then [ 0Z; 0Z ] else if kind = 12Z then [ 1Z; 1Z ] else if kind = 13Z then [ 0Z; 0Z; 0Z; 0Z ] else if kind = 15Z then [ 1Z; 1Z; 0Z ] else [ 0Z ] in
  { nums; one = (if kind = 12Z then Full [] else Blank); two = Blank; odd = false }
let[@def] rec alike_words (kind : t) (n : t) (rest : word list) : word list = if n <= 0Z then rest else words_of kind (alike_words kind (n - 1Z) rest)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec alike_lines (kind : t) (n : t) : line list = if n <= 0Z then [] else line_in kind :: alike_lines kind (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]

(* The first [n] words, one after the other. *)
let (cut_0 @ total) (l : word list) : {u : unit | split 0Z l === Split ([], l)} = split_def 0Z l
let (cut_more @ total) (n : {n : t | 1Z <= n}) (w : word) (l : word list) : {u : unit | split n (w :: l) === (match split (n - 1Z) l with Split (a, b) -> Split (w :: a, b) | Short -> Short)} = split_def n (w :: l)
let (read_numbers @ total) (a : word) (b : word) (c : word) (d : word) (l : word list) :
    {u : unit | split 1Z (a :: l) === Split ([ a ], l) && split 2Z (a :: b :: l) === Split ([ a; b ], l) && split 3Z (a :: b :: c :: l) === Split ([ a; b; c ], l) && split 4Z (a :: b :: c :: d :: l) === Split ([ a; b; c; d ], l)} =
  cut_0 l; cut_more 1Z a l; cut_more 1Z b l; cut_more 1Z c l; cut_more 1Z d l; cut_more 2Z a (b :: l); cut_more 2Z b (c :: l); cut_more 2Z c (d :: l); cut_more 3Z a (b :: c :: l); cut_more 3Z b (c :: d :: l); cut_more 4Z a (b :: c :: d :: l)
let (four_known @ total) (a : t) (b : t) (c : t) (d : t) : {u : unit | let l = [ Some a; Some b; Some c; Some d ] in numbers l === [ a; b; c; d ] && not (odd_among l)} =
  numbers_def [ Some a; Some b; Some c; Some d ]; numbers_def [ Some b; Some c; Some d ]; numbers_def [ Some c; Some d ]; numbers_def [ Some d ]; numbers_def []; number_def (Some a); number_def (Some b); number_def (Some c); number_def (Some d);
  odd_among_def [ Some a; Some b; Some c; Some d ]; odd_among_def [ Some b; Some c; Some d ]; odd_among_def [ Some c; Some d ]; odd_among_def [ Some d ]; odd_among_def []; is_odd_def (Some a); is_odd_def (Some b); is_odd_def (Some c); is_odd_def (Some d)
let (fewer_known @ total) (a : t) (b : t) (c : t) :
    {u : unit | numbers [] === [] && not (odd_among []) && numbers [ Some a ] === [ a ] && not (odd_among [ Some a ]) && numbers [ Some a; Some b ] === [ a; b ] && not (odd_among [ Some a; Some b ]) && numbers [ Some a; Some b; Some c ] === [ a; b; c ] && not (odd_among [ Some a; Some b; Some c ])} =
  numbers_def [ Some a; Some b; Some c ]; numbers_def [ Some a; Some b ]; numbers_def [ Some a ]; numbers_def [ Some b; Some c ]; numbers_def [ Some b ]; numbers_def [ Some c ]; numbers_def []; number_def (Some a); number_def (Some b); number_def (Some c);
  odd_among_def [ Some a; Some b; Some c ]; odd_among_def [ Some a; Some b ]; odd_among_def [ Some a ]; odd_among_def [ Some b; Some c ]; odd_among_def [ Some b ]; odd_among_def [ Some c ]; odd_among_def []; is_odd_def (Some a); is_odd_def (Some b); is_odd_def (Some c)
let (line_read @ total) (kind : {k : t | is_alike k}) (rest : word list) : {u : unit | line_of (numbers_of kind 1Z) (bags_of kind 1Z) (words_of kind rest) === Line (line_in kind, rest)} =
  let l = words_of kind rest in let o = Some 0Z in let i = Some 1Z in
  is_alike_def kind; is_kind_def kind; words_of_def kind rest; line_in_def kind; numbers_of_def kind 1Z; bags_of_def kind 1Z; line_of_def (numbers_of kind 1Z) (bags_of kind 1Z) l;
  bag_of_def (gap () :: gap () :: rest); bag_of_def (gap () :: rest); bag_of_def (o :: rest); cut_0 rest; cut_0 l; fewer_known 0Z 0Z 0Z; fewer_known 1Z 1Z 0Z; four_known 0Z 0Z 0Z 0Z;
  read_numbers o o o o rest; read_numbers i i o o rest; read_numbers o o o o (gap () :: rest); read_numbers i i o o (o :: rest)
let rec (lines_read @ total) (kind : {k : t | is_alike k}) (n : {n : t | 0Z <= n}) (rest : word list) : {u : unit | lines_of (numbers_of kind 1Z) (bags_of kind 1Z) n (alike_words kind n rest) === Lines_of (alike_lines kind n, rest)} =
  alike_words_def kind n rest; alike_lines_def kind n; lines_of_def (numbers_of kind 1Z) (bags_of kind 1Z) n (alike_words kind n rest);
  if n = 0Z then () else begin line_read kind (alike_words kind (n - 1Z) rest); lines_read kind (n - 1Z) rest end
[@@decreases n]
let (line_fine @ total) (kind : {k : t | is_alike k}) (last : {n : t | 1Z <= n}) : {u : unit | let x = line_in kind in not x.odd && numbers_right kind 1Z 0Z x.nums && bag_right kind last x.one && is_short (most_in_bag kind) x.one && is_short (most_in_bag kind) x.two && is_text x.one && is_text x.two} =
  let x = line_in kind in is_alike_def kind; is_kind_def kind; line_in_def kind; bag_right_def kind last x.one; all_from_to_def 1Z last []; most_in_bag_def kind; is_short_def (most_in_bag kind) x.one; is_short_def (most_in_bag kind) x.two; length_def []; is_text_def x.one; is_text_def x.two; Words_spec.all_characters_def [];
  let right (j : t) (a : t list) : {u : unit | numbers_right kind 1Z j a === (match a with [] -> true | v :: rest -> fits (range_of kind 1Z j) v && numbers_right kind 1Z (j + 1Z) rest)} = numbers_right_def kind 1Z j a in
  let fit (j : t) (v : t) : {u : unit | fits (range_of kind 1Z j) v === (match range_of kind 1Z j with Always (low, high) -> low <= v && v <= high | With_gaps (low, high) -> v = m () || (low <= v && v <= high) | From low -> low <= v)} =
    fits_def (range_of kind 1Z j) v; (match range_of kind 1Z j with Always (low, high) -> from_to_def low v high | With_gaps (low, high) -> from_to_def low v high | From _ -> ()) in
  range_of_def kind 1Z 0Z; range_of_def kind 1Z 1Z; range_of_def kind 1Z 2Z; range_of_def kind 1Z 3Z; right 0Z x.nums; right 0Z []; right 1Z []; right 2Z []; right 3Z []; right 4Z [];
  right 1Z [ 0Z; 0Z ]; right 2Z [ 0Z ]; right 1Z [ 0Z ]; right 1Z [ 1Z ]; right 1Z [ 1Z; 0Z ]; right 1Z [ 0Z; 0Z; 0Z ]; right 2Z [ 0Z; 0Z ]; right 3Z [ 0Z ]; fit 0Z 0Z; fit 0Z 1Z; fit 1Z 0Z; fit 1Z 1Z; fit 2Z 0Z; fit 3Z 0Z
let rec (lines_fine @ total) (kind : {k : t | is_alike k}) (last : {n : t | 1Z <= n}) (n : {n : t | 0Z <= n}) : {u : unit | let l = alike_lines kind n in lines_right kind 1Z last l && all_short (most_in_bag kind) l && are_texts l && how_many l = n} =
  let l = alike_lines kind n in alike_lines_def kind n; lines_right_def kind 1Z last l; all_short_def (most_in_bag kind) l; are_texts_def l; how_many_def l; if n = 0Z then () else begin line_fine kind last; lines_fine kind last (n - 1Z) end
[@@decreases n]

(* Outside section 12 the last watershed has no part in the ranges. *)
let rec (same_end @ total) (kind : {k : t | k <> 12Z}) (n : t) (last : {last : t | lines_right kind 1Z 1Z (alike_lines kind n)}) : {u : unit | lines_right kind 1Z last (alike_lines kind n)} =
  let l = alike_lines kind n in alike_lines_def kind n; lines_right_def kind 1Z 1Z l; lines_right_def kind 1Z last l; if n <= 0Z then () else begin let b = (line_in kind).one in bag_right_def kind 1Z b; bag_right_def kind last b; same_end kind (n - 1Z) last end
[@@decreases if n < 0Z then 0Z else n]

(* A question with the lines [xs], which stand as [body] in front of the two last tables, is accepted when they are such as the rule asks for. *)
let[@def transparent] first_of (kind : t) : t = if kind = 4Z then 1_900Z else if kind = 6Z || kind = 12Z then 1Z else 0Z
let[@def transparent] next_of (kind : t) : t = if kind = 4Z then 1_999Z else 0Z
let (accepted @ total) (kind : {k : t | is_kind k}) (n : {n : t | 0Z <= n && n <= most_lines kind}) (body : word list)
    (xs : {xs : line list | lines_of (numbers_of kind 1Z) (bags_of kind 1Z) n body === Lines_of (xs, [ Some 0Z; Some 0Z ]) && how_many xs = n && lines_right kind 1Z (first_of kind) xs && all_short (most_in_bag kind) xs && are_texts xs
        && (kind <> 4Z || (dates_right xs && in_order xs)) && (kind <> 6Z || all_different (asked xs))}) :
    {r : word list * question | let (l, q) = r in q.kind = kind && read l === Some q && refusal q = 0Z && lines_in q.table1 === xs && how_many (lines_in q.table1) = n} =
  let o = Some 0Z in let a = first_of kind in let b = next_of kind in let table = Some 1Z :: Some n :: body in let l = Some kind :: Some a :: Some b :: o :: o :: o :: table in
  let q = { kind; a; b; c = 0Z; d = 0Z; e = 0Z; odd_ = false; table1 = Lines xs; table2 = Absent; table3 = Absent } in
  ghost_ (
    is_kind_def kind; read_def l; layer_of_def (numbers_of kind 1Z) (bags_of kind 1Z) table; layer_of_def (numbers_of kind 2Z) (bags_of kind 2Z) [ o; o ]; layer_of_def (numbers_of kind 3Z) (bags_of kind 3Z) [ o ]; is_empty_def [];
    number_def o; number_def (Some a); number_def (Some b); is_odd_def o; is_odd_def (Some a); is_odd_def (Some b);
    is_formed_def q; arguments_def kind; is_there_def q.table1; is_there_def Absent; has_texts_def kind; lines_in_def q.table1; lines_in_def Absent;
    refusal_def q; arguments_right_def q; from_to_def 1_900Z a 2_200Z; from_to_def 1_900Z b 2_200Z; from_to_def 0Z 0Z 1Z; from_to_def 0Z a 10_000Z; from_to_def 0Z b 10_000Z; from_to_def 1Z a 100_000Z; from_to_def 0Z b 1Z; from_to_def 0Z a 1_000_000Z; from_to_def 0Z a 2Z;
    from_to_def 0Z b 1_000_000_000Z; from_to_def 0Z 0Z 1_000_000_000Z; from_to_def 0Z a 20_015_114Z; from_to_def 0Z b 20_015_114Z;
    sizes_right_def q; most_lines_def kind; how_many_def []; all_short_def (most_in_bag kind) []; ranges_right_def q; lines_right_def kind 2Z a []; lines_right_def kind 3Z a []);
  (l, q)
(* Every section but 4 and 6, with any number of lines that the rule allows, from none on. *)
let (met_alike @ total) (kind : {k : t | is_alike k}) (n : {n : t | 0Z <= n && n <= most_lines kind}) :
    {r : word list * question | let (l, q) = r in q.kind = kind && read l === Some q && refusal q = 0Z && how_many (lines_in q.table1) = n} =
  let xs = alike_lines kind n in let body = alike_words kind n [ Some 0Z; Some 0Z ] in
  ghost_ (is_alike_def kind; lines_read kind n [ Some 0Z; Some 0Z ]; if kind = 12Z then lines_fine kind 1Z n else begin lines_fine kind 1Z n; same_end kind n (first_of kind) end); accepted kind n body xs

(* Section 4: one period of a day after the other, from 1 January 1900 on, the first 28 days of each month. *)
let[@def] rec period_words (y : t) (m : t) (d : t) (n : t) (rest : word list) : word list =
  if n <= 0Z then rest else Some y :: Some m :: Some d :: Some 1Z :: Some 0Z :: (if d < 28Z then period_words y m (d + 1Z) (n - 1Z) rest else if m < 12Z then period_words y (m + 1Z) 1Z (n - 1Z) rest else period_words (y + 1Z) 1Z 1Z (n - 1Z) rest)
[@@decreases if n < 0Z then 0Z else n]
let[@def] a_day (y : t) (m : t) (d : t) : line = { nums = [ y; m; d; 1Z; 0Z ]; one = Blank; two = Blank; odd = false }
let[@def] rec period_lines (y : t) (m : t) (d : t) (n : t) : line list =
  if n <= 0Z then [] else a_day y m d :: (if d < 28Z then period_lines y m (d + 1Z) (n - 1Z) else if m < 12Z then period_lines y (m + 1Z) 1Z (n - 1Z) else period_lines (y + 1Z) 1Z 1Z (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let (day_read @ total) (y : t) (m : t) (d : t) (rest : word list) : {u : unit | line_of 5Z 0Z (Some y :: Some m :: Some d :: Some 1Z :: Some 0Z :: rest) === Line (a_day y m d, rest)} =
  let i = Some 1Z in let o = Some 0Z in let l = Some y :: Some m :: Some d :: i :: o :: rest in a_day_def y m d; line_of_def 5Z 0Z l; cut_more 5Z (Some y) (Some m :: Some d :: i :: o :: rest); read_numbers (Some m) (Some d) i o rest;
  four_known m d 1Z 0Z; numbers_def (Some y :: [ Some m; Some d; i; o ]); odd_among_def (Some y :: [ Some m; Some d; i; o ]); number_def (Some y); is_odd_def (Some y)
let (day_fine @ total) (y : {y : t | 1_900Z <= y && y <= 2_201Z}) (m : {m : t | 1Z <= m && m <= 12Z}) (d : {d : t | 1Z <= d && d <= 28Z}) :
    {u : unit | let x = a_day y m d in not x.odd && x.one === Blank && x.two === Blank && field x.nums 0Z = y && field x.nums 1Z = m && field x.nums 2Z = d && Words_spec.is_date y m d && numbers_right 4Z 1Z 0Z x.nums && (let s = (Rule_spec.period x).Rule_spec.days in let b = Rule_spec.day_number y m d in s.Rule_spec.first = b && s.Rule_spec.behind = b + 1Z)} =
  let x = a_day y m d in a_day_def y m d; let a = [ y; m; d; 1Z; 0Z ] in let a1 = [ m; d; 1Z; 0Z ] in let a2 = [ d; 1Z; 0Z ] in let a3 = [ 1Z; 0Z ] in let a4 = [ 0Z ] in
  field_def a 0Z; field_def a 1Z; field_def a 2Z; field_def a 3Z; field_def a1 0Z; field_def a1 1Z; field_def a1 2Z; field_def a2 0Z; field_def a2 1Z; field_def a3 0Z; Words_spec.is_date_def y m d; Words_spec.month_days_def y m; Rule_spec.period_def x;
  numbers_right_def 4Z 1Z 0Z a; numbers_right_def 4Z 1Z 1Z a1; numbers_right_def 4Z 1Z 2Z a2; numbers_right_def 4Z 1Z 3Z a3; numbers_right_def 4Z 1Z 4Z a4; numbers_right_def 4Z 1Z 5Z [];
  range_of_def 4Z 1Z 0Z; range_of_def 4Z 1Z 1Z; range_of_def 4Z 1Z 2Z; range_of_def 4Z 1Z 3Z; range_of_def 4Z 1Z 4Z; fits_def (range_of 4Z 1Z 0Z) y; fits_def (range_of 4Z 1Z 1Z) m; fits_def (range_of 4Z 1Z 2Z) d; fits_def (range_of 4Z 1Z 3Z) 1Z; fits_def (range_of 4Z 1Z 4Z) 0Z;
  from_to_def 1_900Z y 2_201Z; from_to_def 1Z m 12Z; from_to_def 1Z d 31Z; from_to_def 1Z 1Z 31Z; from_to_def (-1_000_000_000Z) 0Z 1_000_000_000Z
let (day_sooner @ total) (y : t) (m : {m : t | 1Z <= m && m <= 12Z}) (d : {d : t | 1Z <= d && d <= 28Z}) (y2 : t) (m2 : {k : t | 1Z <= k && k <= 12Z}) (d2 : {e : t | 1Z <= e && e <= 28Z && (y < y2 || (y = y2 && (m < m2 || (m = m2 && d < e))))}) : {u : unit | Rule_spec.day_number y m d + 1Z <= Rule_spec.day_number y2 m2 d2} =
  let a = { Plain.year = y; month = m; date = d } in let b = { Plain.year = y2; month = m2; date = d2 } in Plain.is_day_def a; Plain.is_day_def b; Plain.is_earlier_def a b; Calendar_laws.sooner a b; Calendar_laws.num_def a; Calendar_laws.num_def b
let rec (periods_fine @ total) (y : {y : t | 1_900Z <= y}) (m : {m : t | 1Z <= m && m <= 12Z}) (d : {d : t | 1Z <= d && d <= 28Z}) (n : {n : t | 0Z <= n && n <= 336Z * (2_201Z - y) + 28Z * (12Z - m) + 29Z - d}) (rest : word list) :
    {u : unit | let l = period_lines y m d n in lines_of 5Z 0Z n (period_words y m d n rest) === Lines_of (l, rest) && how_many l = n && lines_right 4Z 1Z 1_900Z l && all_short 1_000Z l && are_texts l && dates_right l && in_order l
      && (match l with [] -> n = 0Z | x :: _ -> 1Z <= n && x === a_day y m d)} =
  let l = period_lines y m d n in period_lines_def y m d n; period_words_def y m d n rest; lines_of_def 5Z 0Z n (period_words y m d n rest); how_many_def l; lines_right_def 4Z 1Z 1_900Z l; all_short_def 1_000Z l; are_texts_def l; dates_right_def l; in_order_def l;
  if n = 0Z then ()
  else begin
    day_fine y m d; is_short_def 1_000Z Blank; is_text_def Blank; bag_right_def 4Z 1_900Z Blank;
    if d < 28Z then begin day_read y m d (period_words y m (d + 1Z) (n - 1Z) rest); periods_fine y m (d + 1Z) (n - 1Z) rest; (if 1Z < n then begin day_fine y m (d + 1Z); day_sooner y m d y m (d + 1Z) end else ()) end
    else if m < 12Z then begin day_read y m d (period_words y (m + 1Z) 1Z (n - 1Z) rest); periods_fine y (m + 1Z) 1Z (n - 1Z) rest; (if 1Z < n then begin day_fine y (m + 1Z) 1Z; day_sooner y m d y (m + 1Z) 1Z end else ()) end
    else begin day_read y m d (period_words (y + 1Z) 1Z 1Z (n - 1Z) rest); (if 1Z < n then begin periods_fine (y + 1Z) 1Z 1Z (n - 1Z) rest; day_fine (y + 1Z) 1Z 1Z; day_sooner y m d (y + 1Z) 1Z 1Z end else begin
      period_lines_def (y + 1Z) 1Z 1Z 0Z; period_words_def (y + 1Z) 1Z 1Z 0Z rest; lines_of_def 5Z 0Z 0Z rest; how_many_def []; lines_right_def 4Z 1Z 1_900Z []; all_short_def 1_000Z []; are_texts_def []; dates_right_def []; in_order_def [] end) end
  end
[@@decreases n]
let (met_periods @ total) (n : {n : t | 0Z <= n && n <= 10_000Z}) : {r : word list * question | let (l, q) = r in q.kind = 4Z && read l === Some q && refusal q = 0Z && how_many (lines_in q.table1) = n} =
  let o = Some 0Z in ghost_ (is_kind_def 4Z; most_lines_def 4Z; numbers_of_def 4Z 1Z; bags_of_def 4Z 1Z; most_in_bag_def 4Z; periods_fine 1_900Z 1Z 1Z n [ o; o ]); accepted 4Z n (period_words 1_900Z 1Z 1Z n [ o; o ]) (period_lines 1_900Z 1Z 1Z n)
(* Section 6: the villages n, n - 1, ... 1. *)
let[@def] rec down_words (n : t) (rest : word list) : word list = if n <= 0Z then rest else Some n :: down_words (n - 1Z) rest
[@@decreases if n < 0Z then 0Z else n]
let[@def] a_village (n : t) : line = { nums = [ n ]; one = Blank; two = Blank; odd = false }
let[@def] rec down_lines (n : t) : line list = if n <= 0Z then [] else a_village n :: down_lines (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (down_fine @ total) (n : {n : t | 0Z <= n && n <= 10_000_000Z}) (rest : word list) (v : t) :
    {u : unit | let l = down_lines n in lines_of 1Z 0Z n (down_words n rest) === Lines_of (l, rest) && how_many l = n && lines_right 6Z 1Z 1Z l && all_short 100_000Z l && are_texts l && all_different (asked l) && (v <= n || not (is_in v (asked l)))} =
  let l = down_lines n in down_lines_def n; down_words_def n rest; lines_of_def 1Z 0Z n (down_words n rest); how_many_def l; lines_right_def 6Z 1Z 1Z l; all_short_def 100_000Z l; are_texts_def l; asked_def l; all_different_def (asked l); is_in_def v (asked l);
  if n = 0Z then ()
  else begin
    let more = down_words (n - 1Z) rest in down_fine (n - 1Z) rest n; down_fine (n - 1Z) rest v; let x = a_village n in a_village_def n; line_of_def 1Z 0Z (Some n :: more); cut_0 more; cut_more 1Z (Some n) more; fewer_known n 0Z 0Z;
    is_short_def 100_000Z Blank; is_text_def Blank; bag_right_def 6Z 1Z Blank; key_def x; field_def [ n ] 0Z; numbers_right_def 6Z 1Z 0Z [ n ]; numbers_right_def 6Z 1Z 1Z []; range_of_def 6Z 1Z 0Z; fits_def (range_of 6Z 1Z 0Z) n; from_to_def 1Z n 1_000_000_000Z end
[@@decreases n]
let (met_villages @ total) (n : {n : t | 0Z <= n && n <= 10_000_000Z}) : {r : word list * question | let (l, q) = r in q.kind = 6Z && read l === Some q && refusal q = 0Z && how_many (lines_in q.table1) = n} =
  let o = Some 0Z in ghost_ (is_kind_def 6Z; most_lines_def 6Z; numbers_of_def 6Z 1Z; bags_of_def 6Z 1Z; most_in_bag_def 6Z; down_fine n [ o; o ] 0Z); accepted 6Z n (down_words n [ o; o ]) (down_lines n)
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat village_texts/order.txt); do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp village_texts/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp village_texts/run.ml $out/; cd $out; written="contract.ml words.ml letters.ml premises.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, and no module has the name of a file. Each word that the eight files of the definition and of the
# second statement define has its equation in words.ml or letters.ml: the names come from the syntax tree of the compiler.
"$python" -I -B $native/village_texts/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml letters.ml -- {cell_spec,words_spec,rule_spec,question_spec,text_spec,plain,plain_texts,plain_answers}.ml -- text_laws.ml whole_laws.ml
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
# Only the definition and the code are linked, and not the laws.
cmx=($(for m in $files; do [ "$m" = text_laws ] && break; echo "${m##*/}.cmx"; done))
$voxc $strict "${cmx[@]}" run.ml -o village_texts
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/village_texts/$t.py $out/village_texts; done
finish
