#!/bin/bash -p
# Checks everything, links the runner to native/build/places/places, and tests it. order.txt has the files in their order: vox/ is the array library of
# Vox, the names with another folder in front are files of native, and the others are in this folder.
#   build.sh lean   checks the distances on the sphere in Lean too, with lean/check.py, which unpacks about 3 GB and removes them
#   ONLY=proof      no program and no tests
#   VOX             another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON          another interpreter, which needs OTHER_VOX=1 too
# It runs itself again with nothing of the caller's settings but these, HOME and TMPDIR, whenever there is another setting. PATH is always the one below,
# where z3 is in the last folder. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings.
PATH=/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin; export PATH
[ $# = 0 ] || [ "$*" = lean ] || { echo "build.sh, or build.sh lean"; exit 1; }
case "$HOME$TMPDIR$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of two lines"; exit 1 ;; esac
more=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -vxE 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|SHLVL|_' || true)
if [ -n "$more" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH="$PATH" VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0" "$@"
fi
lean=$1; set -e; cd "$(dirname "$0")/.."; mkdir -p build/places; native=$PWD; out=$native/build/places; vox=$native/../.tools/vox
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
while IFS= read -r line; do
  known=${line%% *}; file=${line#* }  # a blank or a backslash in the name belongs to it
  sum=$(shasum -a 256 < "$file" | cut -d ' ' -f 1); echo "$file $sum"; [ "$sum" = "$known" ] || other="$other $file $sum"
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
finish() {
  if [ -n "$lean" ]; then "$python" -I $native/places/lean/check.py || exit 1; else
    echo "NOT CHECKED: the distances on the sphere, for section 8. They are proved in Lean, by build.sh lean only. Without it the tests alone say that the"
    echo "metres and state 4 are right, and that one answer is right rests on a theorem from there: that the bounds grow with the metres."; fi
  [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0
}
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray library/fill zones/real_spec zones/walk_spec zones/maps_spec ground/ground_spec near/number_spec outline/outline_spec overlaps/area_spec bytes_spec form_spec read_spec read_laws read_code name_spec refusal_spec shape_spec region_spec tehsil_spec site_spec within_spec middle_spec group_spec sphere_spec guess_spec nearest_spec answer_spec shape_laws shape_code region_laws region_code seen_code refusal_code tehsil_code site_code within_code sphere_code nearest_code answer_code program names_plain shapes_plain tehsil_plain site_plain within_plain middle_plain nearest_plain group_plain refusal_plain whole_plain names_laws plain_shapes plain_regions tehsil_laws site_laws within_laws level_laws sort_laws piece_laws middle_laws nearest_laws group_laws refusal_laws whole_laws"
[ "$(tr '\n' ' ' < places/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/places/'; grep -E '^(library|zones|ground|near|outline|overlaps)/' places/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' places/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The files of other folders, each as it was read here. What Lean says of two of them is proved in their folders, for these texts, and is not run
# here: ../overlaps/lean of area_spec.ml and ../near/lean of number_spec.ml. library/fill.ml has the step that makes an array. run.ml is not proved,
# and Asked.lean says what has to be proved in Lean: their sums only show that they are the texts that were read. So do those of the files that translate
# for Lean and look at what it has proved.
sums=$(cat <<'END'
c73b2b132f5fcd2016d574cb25d6226420f9040c6186db63bfee6fb35b42d638 library/fill.ml
a966c49817f82aeae23810fb1ecff436cff5ca1aa893ca6560c3f2e811d6e4b9 zones/real_spec.ml
29bfe082709f293a0bf68a594a0436fc806f3699bd708444103c2be6e08efbc8 zones/walk_spec.ml
779628b06e36ce5b7384d639de84020a57902c7dea745957d22fd17e4456aa93 zones/maps_spec.ml
b3276140516589ef1587a20af427d4a0cc839f7d244d8ecb93dfaacf74be454f ground/ground_spec.ml
d3fd0527eab516c9e6ede17a3197bc76941e85190dff86f2e306c5cd082a16e4 near/number_spec.ml
c010f6122954f1b7e3a01c58e20d1c197f858a194825090512029aef150c7149 outline/outline_spec.ml
6837c3b1c5507e2c3fbae6b2447b1abb6a22f64e4e251432877c7a31483ba0b6 overlaps/area_spec.ml
0af33a261a50293f5b9b4e4ecd46471c99a737b237e798ca76489bb4366a9bfe places/run.ml
2eb8a0bf6054a1c106cb9f5a34ec37a86af72c02af22c754c2bac1c50c8e2589 places/lean/Asked.lean
0831677e00bbad1f47e7259dc25df81d6c54cd4645735a9f94ffa8c8a5522262 places/lean/words.py
c90f4a8b80af3e1af87888fc4582ad359c0f9ebd5cd9439fea4f2ca770f3b6cc places/lean/Said.txt
ef903a3ebb9f844d0bf5149e0cc7318eaec96c2b3b3a7987bc18dd679249d018 places/lean/check.py
02496a503e59ee4aa3d68a7d88e5fae477ab9c1d5061afa3b37fa8b3f04564cc ground/lean/translate.py
8adbbd0bff2ac4a326018ca3ad4146a509857289f86e1fb902658040d57f2894 lean/vox2lean.py
be57340803a9638287572715381f6d4398b5c4096b4080c5a859390083b57411 lean/look.py
a4f1fd9a12ea1cb9c8664832158c128e326da6613407a404b391c5b953c877fc lean/Look.lean
END
)
for m in $(grep '/' places/order.txt | grep -v '^vox/'); do grep -qF " $m.ml" <<< "$sums" || { echo "no checksum for $m.ml"; exit 1; }; done
while read -r known file; do sum=$(shasum -a 256 < $file); [ "${sum%% *}" = "$known" ] || { echo "$file has changed: $sum"; exit 1; }; done <<< "$sums"
# A compiled file from another build could stand for one that is gone.
rm -f build/places/*.ml build/places/*.mli build/places/*.cm* build/places/*.o build/places/places
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. [text_as_defined]: what the program gives is what the
# definition says. [everything]: for all bytes of IN, the characters that run.ml writes are the lines of an answer that is right by the second statement
# for the question in IN, and "1" when there is none; [written] is the loop of run.ml, a second time. [no_other]: two answers that are right for one IN
# are the same, and so are their characters. Both take the theorem [step_grows] of lean/Asked.lean as an argument. [right] is the top of the second
# statement, and the laws in front say what each of its words means, so that a change that is made alike in the definition, the code and the second
# statement does not fit here. Nothing is opened and each name is in full, so that nothing in the other files can stand for something else here.
cat > build/places/contract.ml <<'END'
(* {1 The file} *)
(* The bytes of a number, the lowest first and the sign in the last, for a number that an [int] holds. *)
let (eight_bytes @ total) (b : char iarray) (i : int) : {u : unit | let d (j : int) : int = Bytes_spec.at b (i + j) in
    (64 <= d 7 && d 7 < 192) || Bytes_spec.eight b i = d 0 + 256 * d 1 + 65_536 * d 2 + 16_777_216 * d 3 + 4_294_967_296 * d 4 + 1_099_511_627_776 * d 5 + 281_474_976_710_656 * d 6
      + 72_057_594_037_927_936 * (if d 7 < 128 then d 7 else d 7 - 256)} = Bytes_spec.eight_def b i
let (bytes_in_order @ total) (b : char iarray) (k : {k : int | 0 <= k && k < Bytes_spec.count b}) : {u : unit | Bytes_spec.numbers b k === Bytes_spec.eight b (8 * k) :: Bytes_spec.numbers b (k + 1)} = Bytes_spec.numbers_def b k; Bytes_spec.number_def b k
let (no_byte_more @ total) (b : char iarray) (q : Form_spec.question) : {u : unit | Form_spec.holds b q = (Form_spec.question_out q === Bytes_spec.numbers b 0 && Iarray.length b = 8 * Bytes_spec.count b)} = Form_spec.holds_def b q
let (size_1 @ total) : ('a : immutable_data). (h : 'a) @ immutable total -> {u : unit | Form_spec.size [ h ] = 1} = fun h -> let l = [ h ] in Form_spec.size_def l; match l with [] -> () | _ :: later -> Form_spec.size_def later
(* A question with each kind of thing, as the numbers of its file. *)
let (the_format @ total) (s : int) (a : int) (b : int) (c : int) (t : int) (v : int) (x : int) (y : int) (z : int) (w : int) (g : int) : {u : unit |
    let p : Form_spec.corner = { Form_spec.x = x; y } in let q : Form_spec.corner = { Form_spec.x = z; y = w } in
    Form_spec.question_out { Form_spec.section = s; a; b; c; asked = [ Some [ t; g ]; None ];
      one = [ { Form_spec.number = None; rows = [ Some [ t ] ]; place = Form_spec.Shape [ [ [ p; q ]; [] ] ] }; { Form_spec.number = None; rows = []; place = Form_spec.Nowhere } ];
      two = [ { Form_spec.number = Some v; rows = []; place = Form_spec.At p } ] }
    === [ s; a; b; c; 2; 2; t; g; -1; 2; 0; 1; 1; t; 2; 1; 2; 2; x; y; z; w; 0; 0; 0; 0; 1; 1; v; 0; 1; x; y ]} =
  let p : Form_spec.corner = { Form_spec.x = x; y } in let q : Form_spec.corner = { Form_spec.x = z; y = w } in
  let k0 : Form_spec.line = { Form_spec.number = None; rows = [ Some [ t ] ]; place = Form_spec.Shape [ [ [ p; q ]; [] ] ] } in let k1 : Form_spec.line = { Form_spec.number = None; rows = []; place = Form_spec.Nowhere } in
  let k2 : Form_spec.line = { Form_spec.number = Some v; rows = []; place = Form_spec.At p } in
  let one = [ k0; k1 ] in let two = [ k2 ] in let asked = [ Some [ t; g ]; None ] in let e : int list = [] in
  Form_spec.question_out_def { Form_spec.section = s; a; b; c; asked; one; two };
  Form_spec.size_def asked; size_1 (None : Form_spec.row); Form_spec.size_def one; size_1 k1; size_1 k2; Form_spec.size_def [ t; g ]; size_1 g; size_1 t; size_1 (Some [ t ] : Form_spec.row); Form_spec.size_def (e : int list); Form_spec.size_def ([] : Form_spec.row list);
  Form_spec.size_def [ p; q ]; size_1 q; Form_spec.size_def ([] : Form_spec.corner list); Form_spec.size_def ([ [ p; q ]; [] ] : Form_spec.corner list list); size_1 ([] : Form_spec.corner list); size_1 ([ [ p; q ]; [] ] : Form_spec.corner list list);
  let t2 = Form_spec.lines_out two e in let t2' = Form_spec.size two :: t2 in let t1 = Form_spec.lines_out [ k1 ] t2' in
  Form_spec.lines_out_def two e; Form_spec.lines_out_def [] e; Form_spec.line_out_def k2 e; Form_spec.place_out_def (Form_spec.At p) e; Form_spec.rows_out_def [] (Form_spec.place_out (Form_spec.At p) e);
  Form_spec.number_out_def (Some v) (0 :: Form_spec.place_out (Form_spec.At p) e);
  Form_spec.lines_out_def one t2'; Form_spec.lines_out_def [ k1 ] t2'; Form_spec.lines_out_def [] t2'; Form_spec.line_out_def k1 t2'; Form_spec.place_out_def Form_spec.Nowhere t2'; Form_spec.rows_out_def [] (Form_spec.place_out Form_spec.Nowhere t2');
  Form_spec.number_out_def None (0 :: Form_spec.place_out Form_spec.Nowhere t2');
  Form_spec.line_out_def k0 t1; let o = Form_spec.place_out k0.Form_spec.place t1 in Form_spec.place_out_def k0.Form_spec.place t1; Form_spec.parts_out_def [ [ [ p; q ]; [] ] ] t1; Form_spec.parts_out_def [] t1;
  Form_spec.rings_out_def [ [ p; q ]; [] ] t1; Form_spec.rings_out_def [ [] ] t1; Form_spec.rings_out_def [] t1; Form_spec.corners_out_def [] t1; let r = 0 :: t1 in Form_spec.corners_out_def [ p; q ] r; Form_spec.corners_out_def [ q ] r; Form_spec.corners_out_def [] r;
  Form_spec.rows_out_def [ Some [ t ] ] o; Form_spec.rows_out_def [] o; Form_spec.row_out_def (Some [ t ]) o; Form_spec.before_def [ t ] o; Form_spec.before_def [] o; Form_spec.number_out_def None (1 :: Form_spec.rows_out [ Some [ t ] ] o);
  let u = Form_spec.size one :: Form_spec.lines_out one t2' in let n = -1 :: u in Form_spec.rows_out_def asked u; Form_spec.rows_out_def [ None ] u; Form_spec.rows_out_def [] u; Form_spec.row_out_def None u; Form_spec.row_out_def (Some [ t; g ]) n;
  Form_spec.before_def [ t; g ] n; Form_spec.before_def [ g ] n; Form_spec.before_def [] n

(* {1 What a line of each list has} *)
let (lines_of_each_section @ total) (h : Form_spec.line) : {u : unit |
    let numbered = (match h.Form_spec.number with Some _ -> true | None -> false) in let rows (n : Bigint.t) : bool = Bigint.equal (Refusal_plain.count_of h.Form_spec.rows) n in
    let outline = (match h.Form_spec.place with Form_spec.Shape _ -> true | _ -> false) in let nowhere = (match h.Form_spec.place with Form_spec.Nowhere -> true | _ -> false) in
    let says (s : int) (second : bool) : bool = Refusal_plain.line_is s second h in
    says 3 false = (not numbered && rows 3Z && outline) && says 3 true = (numbered && rows 0Z && outline)
    && says 4 false = (numbered && rows 0Z && outline) && says 4 true = (not numbered && rows 0Z)
    && says 5 false = (not numbered && rows 0Z && outline) && says 5 true = (not numbered && rows 0Z && not outline)
    && says 6 false = (rows 0Z && outline) && says 6 true = (numbered && rows 1Z && not outline)
    && says 7 false = (not numbered && rows 0Z && outline)
    && says 8 false = (not numbered && rows 0Z && not outline) && says 8 true = (numbered && rows 0Z && not outline)
    && says 9 false = (rows 0Z && nowhere) && says 9 true = (not numbered && rows 1Z && nowhere && (match h.Form_spec.rows with r :: _ -> (match r with Some _ -> true | None -> false) | [] -> false))} =
  let f = Refusal_plain.line_is_def in f 3 false h; f 3 true h; f 4 false h; f 4 true h; f 5 false h; f 5 true h; f 6 false h; f 6 true h; f 7 false h; f 8 false h; f 8 true h; f 9 false h; f 9 true h;
  Refusal_plain.has_number_def h; Refusal_plain.is_outline_def h; Refusal_plain.is_nowhere_def h; Refusal_plain.one_row_def h; Refusal_plain.no_row_def h; let c : ((l : Form_spec.row list) -> {u : unit | Bigint.( <= ) 0Z (Refusal_plain.count_of l)}) @ total = fun l -> Refusal_laws.count_told l in
  Refusal_plain.count_of_def h.Form_spec.rows; match h.Form_spec.rows with [] -> () | _ :: m -> c m; Refusal_plain.count_of_def m; (match m with [] -> () | _ :: m -> c m)
let (each_line @ total) (s : int) (second : bool) (h : Form_spec.line) (later : Form_spec.line list) : {u : unit | Refusal_plain.lines_are s second [] && Refusal_plain.lines_are s second (h :: later) = (Refusal_plain.line_is s second h && Refusal_plain.lines_are s second later)} =
  Refusal_plain.lines_are_def s second []; Refusal_plain.lines_are_def s second (h :: later)
let (what_a_question_is @ total) (q : Form_spec.question) : {u : unit | let s = q.Form_spec.section in let a = q.Form_spec.a in let b = q.Form_spec.b in let c = q.Form_spec.c in let count (l : Form_spec.line list) : Bigint.t = Refusal_plain.count_of l in
    Refusal_plain.is_question q = (Refusal_plain.lines_are s false q.Form_spec.one && Refusal_plain.lines_are s true q.Form_spec.two && Bigint.equal (Refusal_plain.count_of q.Form_spec.asked) (if s = 3 then 3Z else 0Z)
      && ((s = 3 && c = 0) || (s = 4 && b = 0 && c = 0) || (s = 5 && a = 0 && b = 0 && c = 0) || (s = 6 && a = 0 && b = 0 && c = 0)
          || (s = 7 && a = 0 && b = 0 && c = 0 && count q.Form_spec.one = 1Z && count q.Form_spec.two = 0Z) || (s = 8 && b = 0 && c = 0) || s = 9))} = Refusal_plain.is_question_def q

(* {1 The refusals}  The three reasons in their order, and each limit. *)
let (order_of_the_reasons @ total) (q : Form_spec.question) : {u : unit | Refusal_plain.reason q =
    (if Refusal_plain.bad_argument q then 10Z else if Refusal_plain.bad_size q then 11Z else if Refusal_plain.bad_line q false q.Form_spec.one || Refusal_plain.bad_line q true q.Form_spec.two then 12Z else 0Z)} = Refusal_plain.reason_def q
let (arguments_allowed @ total) (q : Form_spec.question) : {u : unit | let s = q.Form_spec.section in let a = q.Form_spec.a in let b = q.Form_spec.b in let c = q.Form_spec.c in Refusal_plain.bad_argument q =
    (if s = 3 then not ((a = 0 || a = 1) && 0 <= b && b <= 1_000_000) || Refusal_plain.some_blank q.Form_spec.asked else if s = 4 then not (a = 0 || a = 1) else if s = 8 then not (1 <= a && a <= 1_000)
     else s = 9 && not ((a = 0 || a = 1) && (b = 0 || b = 1) && 1 <= c && c <= 1_000))} =
  Refusal_plain.bad_argument_def q; Refusal_plain.beyond_def 0 q.Form_spec.a 1; Refusal_plain.beyond_def 0 q.Form_spec.b 1; Refusal_plain.beyond_def 0 q.Form_spec.b 1_000_000; Refusal_plain.beyond_def 1 q.Form_spec.a 1_000; Refusal_plain.beyond_def 1 q.Form_spec.c 1_000
let (a_blank_text @ total) (r : int list option) (later : int list option list) : {u : unit | not (Refusal_plain.some_blank []) && Refusal_plain.some_blank (r :: later) = (Names_plain.is_blank r || Refusal_plain.some_blank later)} = Refusal_plain.some_blank_def []; Refusal_plain.some_blank_def (r :: later)
let (sizes_allowed @ total) (q : Form_spec.question) : {u : unit | let one = q.Form_spec.one in let two = q.Form_spec.two in let more (l : Form_spec.line list) (n : Bigint.t) : bool = Bigint.( < ) n (Refusal_plain.count_of l) in Refusal_plain.bad_size q =
    (more one 10_000_000Z || more two 10_000_000Z || Bigint.( < ) 100_000_000Z (Bigint.add (Refusal_plain.things_of one) (Refusal_plain.things_of two))
     || (q.Form_spec.section = 9 && (more two 1_000Z || Refusal_plain.count_of one <> Bigint.of_int q.Form_spec.c || Refusal_plain.twice_in_line two))
     || (q.Form_spec.section <> 9 && (Refusal_plain.long_row q.Form_spec.asked || Refusal_plain.long_line one || Refusal_plain.long_line two)))} = Refusal_plain.bad_size_def q; Shapes_plain.big_def q.Form_spec.c
let (parts_rings_corners @ total) (p : Form_spec.corner) (r : Form_spec.corner list) (l : Form_spec.corner list list) (o : Form_spec.corner list list list) (h : Form_spec.line) (later : Form_spec.line list) : {u : unit |
    let plus = Bigint.add in Refusal_plain.count_of ([] : Form_spec.corner list) = 0Z && Refusal_plain.count_of (p :: r) = plus (Refusal_plain.count_of r) 1Z
    && Refusal_plain.rings_and_corners [] = 0Z && Refusal_plain.rings_and_corners (r :: l) = plus (Refusal_plain.rings_and_corners l) (plus 1Z (Refusal_plain.count_of r))
    && Refusal_plain.all_things [] = 0Z && Refusal_plain.all_things (l :: o) = plus (Refusal_plain.all_things o) (plus 1Z (Refusal_plain.rings_and_corners l))
    && Refusal_plain.things_of [] = 0Z && Refusal_plain.things_of (h :: later) = plus (Refusal_plain.things_of later) (match h.Form_spec.place with Form_spec.Shape o -> Refusal_plain.all_things o | _ -> 0Z)} =
  Refusal_plain.count_of_def ([] : Form_spec.corner list); Refusal_plain.count_of_def (p :: r); Refusal_plain.rings_and_corners_def []; Refusal_plain.rings_and_corners_def (r :: l); Refusal_plain.all_things_def []; Refusal_plain.all_things_def (l :: o);
  Refusal_plain.things_of_def []; Refusal_plain.things_of_def (h :: later); Shapes_plain.parts_of_def h
let (counted_lines @ total) (h : Form_spec.line) (l : Form_spec.line list) (r : int list option) (m : int list option list) (v : int) (t : int list) : {u : unit | let plus = Bigint.add in
    Refusal_plain.count_of ([] : Form_spec.line list) = 0Z && Refusal_plain.count_of (h :: l) = plus (Refusal_plain.count_of l) 1Z && Refusal_plain.count_of ([] : int list option list) = 0Z && Refusal_plain.count_of (r :: m) = plus (Refusal_plain.count_of m) 1Z
    && Refusal_plain.count_of ([] : int list) = 0Z && Refusal_plain.count_of (v :: t) = plus (Refusal_plain.count_of t) 1Z} =
  Refusal_plain.count_of_def ([] : Form_spec.line list); Refusal_plain.count_of_def (h :: l); Refusal_plain.count_of_def ([] : int list option list); Refusal_plain.count_of_def (r :: m); Refusal_plain.count_of_def ([] : int list); Refusal_plain.count_of_def (v :: t)
(* A text of more than 1,000 characters, before cleaning. *)
let (long_texts @ total) (h : Form_spec.line) (later : Form_spec.line list) (t : int list) (rows : int list option list) : {u : unit | not (Refusal_plain.long_line []) && Refusal_plain.long_line (h :: later) = (Refusal_plain.long_row h.Form_spec.rows || Refusal_plain.long_line later)
    && not (Refusal_plain.long_row []) && Refusal_plain.long_row (None :: rows) = Refusal_plain.long_row rows && Refusal_plain.long_row (Some t :: rows) = (Bigint.( < ) 1_000Z (Refusal_plain.count_of t) || Refusal_plain.long_row rows)} =
  Refusal_plain.long_line_def []; Refusal_plain.long_line_def (h :: later); Refusal_plain.long_row_def []; Refusal_plain.long_row_def (None :: rows); Refusal_plain.long_row_def (Some t :: rows)
let (a_class_twice @ total) (h : Form_spec.line) (later : Form_spec.line list) (g : int list) (rows : int list option list) (v : int) (w : int) (l : int list) : {u : unit |
    not (Refusal_plain.twice_in_line []) && Refusal_plain.twice_in_line (h :: later) = (Refusal_plain.twice_in_row h.Form_spec.rows || Refusal_plain.twice_in_line later)
    && not (Refusal_plain.twice_in_row []) && Refusal_plain.twice_in_row (Some g :: rows) = (Refusal_plain.twice_there g || Refusal_plain.twice_in_row rows)
    && not (Refusal_plain.twice_there []) && Refusal_plain.twice_there (v :: l) = (Refusal_plain.is_there v l || Refusal_plain.twice_there l) && not (Refusal_plain.is_there v []) && Refusal_plain.is_there v (w :: l) = (v = w || Refusal_plain.is_there v l)} =
  Refusal_plain.twice_in_line_def []; Refusal_plain.twice_in_line_def (h :: later); Refusal_plain.twice_in_row_def []; Refusal_plain.twice_in_row_def (Some g :: rows); Refusal_plain.twice_there_def []; Refusal_plain.twice_there_def (v :: l); Refusal_plain.is_there_def v []; Refusal_plain.is_there_def v (w :: l)
let (ranges_allowed @ total) (q : Form_spec.question) (second : bool) (p : Form_spec.corner) (v : int) : {u : unit | let s = q.Form_spec.section in
    let to_ (low : int) (high : int) : bool = low <= v && v <= high in
    Refusal_plain.far_corner p = not (-180_000_000_000_000_000 <= p.Form_spec.x && p.Form_spec.x <= 180_000_000_000_000_000 && -60_000_000_000_000_000 <= p.Form_spec.y && p.Form_spec.y <= 60_000_000_000_000_000)
    && Refusal_plain.bad_number q second v = not (if s = 3 || s = 4 then to_ 1 1_000_000_000 else if s = 6 then (if second then to_ 1 1_000_000_000_000 else to_ (-1_000_000_000) 1_000_000_000) else if s = 8 then to_ 1 q.Form_spec.a else to_ 0 20_015_114)} =
  Refusal_plain.far_corner_def p; Refusal_plain.bad_number_def q second v; let f = Refusal_plain.beyond_def in f (-180_000_000_000_000_000) p.Form_spec.x 180_000_000_000_000_000; f (-60_000_000_000_000_000) p.Form_spec.y 60_000_000_000_000_000;
  f 1 v 1_000_000_000; f 1 v 1_000_000_000_000; f (-1_000_000_000) v 1_000_000_000; f 1 v q.Form_spec.a; f 0 v 20_015_114
let (lines_out_of_range @ total) (q : Form_spec.question) (second : bool) (h : Form_spec.line) (later : Form_spec.line list) : {u : unit | not (Refusal_plain.bad_line q second [])
    && Refusal_plain.bad_line q second (h :: later) = ((match h.Form_spec.place with Form_spec.At p -> Refusal_plain.far_corner p | Form_spec.Shape o -> Refusal_plain.far_in_outline o | Form_spec.Nowhere -> false)
      || (match h.Form_spec.number with Some v -> Refusal_plain.bad_number q second v | None -> false) || (q.Form_spec.section = 9 && Refusal_plain.bad_row h.Form_spec.rows q.Form_spec.c) || Refusal_plain.bad_line q second later)} =
  Refusal_plain.bad_line_def q second []; Refusal_plain.bad_line_def q second (h :: later); Refusal_plain.far_place_def h; Shapes_plain.parts_of_def h; Refusal_plain.far_in_outline_def []
let (corners_out_of_range @ total) (p : Form_spec.corner) (r : Form_spec.corner list) (l : Form_spec.corner list list) (o : Form_spec.corner list list list) : {u : unit |
    not (Refusal_plain.far_in_outline []) && Refusal_plain.far_in_outline (l :: o) = (Refusal_plain.far_in_part l || Refusal_plain.far_in_outline o) && not (Refusal_plain.far_in_part []) && Refusal_plain.far_in_part (r :: l) = (Refusal_plain.far_in_ring r || Refusal_plain.far_in_part l)
    && not (Refusal_plain.far_in_ring []) && Refusal_plain.far_in_ring (p :: r) = (Refusal_plain.far_corner p || Refusal_plain.far_in_ring r)} =
  Refusal_plain.far_in_outline_def []; Refusal_plain.far_in_outline_def (l :: o); Refusal_plain.far_in_part_def []; Refusal_plain.far_in_part_def (r :: l); Refusal_plain.far_in_ring_def []; Refusal_plain.far_in_ring_def (p :: r)
let (classes_out_of_range @ total) (g : int list) (rows : int list option list) (k : int) (l : int list) (high : int) : {u : unit | not (Refusal_plain.bad_row [] high) && Refusal_plain.bad_row (Some g :: rows) high = (Refusal_plain.bad_class g high || Refusal_plain.bad_row rows high)
    && not (Refusal_plain.bad_class [] high) && Refusal_plain.bad_class (k :: l) high = (k < 1 || high < k || Refusal_plain.bad_class l high)} =
  Refusal_plain.bad_row_def [] high; Refusal_plain.bad_row_def (Some g :: rows) high; Refusal_plain.bad_class_def [] high; Refusal_plain.bad_class_def (k :: l) high; Refusal_plain.beyond_def 1 k high

(* {1 Names} *)
let (signs_between_words @ total) (c : int) : {u : unit | Names_plain.in_word c = not (c = 32 || c = 45 || c = 95 || c = 9 || c = 10 || c = 13) && Names_plain.low c = (if 65 <= c && c <= 90 then c + 32 else c)} = Names_plain.in_word_def c; Names_plain.low_def c
let (words_of_a_text @ total) (c : int) (d : int) (l : int list) : {u : unit | Names_plain.words [] === []
    && (Names_plain.in_word c || Names_plain.words (c :: l) === Names_plain.words l) && (not (Names_plain.in_word c) || Names_plain.words [ c ] === [ [ Names_plain.low c ] ])
    && (not (Names_plain.in_word c) || Names_plain.in_word d || Names_plain.words (c :: d :: l) === [ Names_plain.low c ] :: Names_plain.words (d :: l))
    && (not (Names_plain.in_word c && Names_plain.in_word d) || (match Names_plain.words (d :: l) with [] -> true | w :: more -> Names_plain.words (c :: d :: l) === (Names_plain.low c :: w) :: more))} =
  Names_plain.words_def []; Names_plain.words_def (c :: l); Names_plain.words_def [ c ]; Names_plain.words_def (c :: d :: l); Names_plain.begins_word_def (d :: l); Names_plain.begins_word_def []
let (equal_names @ total) (r : int list option) (s : int list option) : {u : unit | Names_plain.is_blank r = (match r with None -> true | Some l -> Names_plain.words l === []) && Names_plain.is_same r s = (match r, s with Some a, Some b -> Names_plain.words a === Names_plain.words b | _ -> false)} =
  Names_plain.is_blank_def r; Names_plain.is_same_def r s; match r with None -> () | Some a -> (match s with None -> () | Some b -> Names_laws.words_equal (Names_plain.words a) (Names_plain.words b))

(* {1 Points and outlines} *)
(* An edge counts when exactly one end is strictly north of the point, and it passes strictly east of the point: ahead of the point by [run] / [rise]. *)
let (edges_that_count @ total) (p : Form_spec.corner) (a : Form_spec.corner) (b : Form_spec.corner) : {u : unit | let i (v : int) : Bigint.t = Bigint.of_int v in let minus = Bigint.sub in let times = Bigint.mul in
    let rise = minus (i b.Form_spec.y) (i a.Form_spec.y) in let up = minus (i p.Form_spec.y) (i a.Form_spec.y) in let run = Bigint.add (times (minus (i a.Form_spec.x) (i p.Form_spec.x)) rise) (times up (minus (i b.Form_spec.x) (i a.Form_spec.x))) in
    Shapes_plain.counts p a b = ((p.Form_spec.y < a.Form_spec.y) <> (p.Form_spec.y < b.Form_spec.y) && (if Bigint.( < ) 0Z rise then Bigint.( < ) 0Z run else Bigint.( < ) run 0Z))} =
  Shapes_plain.counts_def p a b; Shapes_plain.big_def p.Form_spec.x; Shapes_plain.big_def p.Form_spec.y; Shapes_plain.big_def a.Form_spec.x; Shapes_plain.big_def a.Form_spec.y; Shapes_plain.big_def b.Form_spec.x; Shapes_plain.big_def b.Form_spec.y
let (odd_rings @ total) (p : Form_spec.corner) (r : Form_spec.corner list) (l : Form_spec.corner list list) (o : Form_spec.corner list list list) (n : Bigint.t) : {u : unit |
    not (Shapes_plain.is_in p []) && Shapes_plain.is_in p (l :: o) = (Shapes_plain.odd (Shapes_plain.rings_with p l) || Shapes_plain.is_in p o) && Shapes_plain.rings_with p [] = 0Z
    && Shapes_plain.rings_with p (r :: l) = Bigint.add (Shapes_plain.rings_with p l) (if Shapes_plain.odd (Shapes_plain.how_many p r (Shapes_plain.ends r)) then 1Z else 0Z) && Shapes_plain.odd n = (Bigint.modulo n 2Z = 1Z)} =
  Shapes_plain.is_in_def p []; Shapes_plain.is_in_def p (l :: o); Shapes_plain.rings_with_def p []; Shapes_plain.rings_with_def p (r :: l); Shapes_plain.odd_def n
let (edges_of_a_ring @ total) (p : Form_spec.corner) (a : Form_spec.corner) (b : Form_spec.corner) (l : Form_spec.corner list) (m : Form_spec.corner list) : {u : unit |
    Shapes_plain.how_many p [] [] = 0Z && Shapes_plain.how_many p (a :: l) (b :: m) = Bigint.add (Shapes_plain.how_many p l m) (if Shapes_plain.counts p a b then 1Z else 0Z)
    && Shapes_plain.ends [] === [] && Shapes_plain.ends (a :: l) === Shapes_plain.turned l a && Shapes_plain.turned [] a === [ a ] && Shapes_plain.turned (b :: l) a === b :: Shapes_plain.turned l a} =
  Shapes_plain.how_many_def p [] []; Shapes_plain.how_many_def p (a :: l) (b :: m); Shapes_plain.ends_def []; Shapes_plain.ends_def (a :: l); Shapes_plain.turned_def [] a; Shapes_plain.turned_def (b :: l) a
let (upright @ total) (p : Form_spec.corner) (a : Form_spec.corner) (b : {b : Form_spec.corner | a.Form_spec.x = b.Form_spec.x && a.Form_spec.y <> b.Form_spec.y}) : {u : unit | Shapes_plain.counts p a b = ((p.Form_spec.y < a.Form_spec.y) <> (p.Form_spec.y < b.Form_spec.y) && p.Form_spec.x < a.Form_spec.x)} =
  edges_that_count p a b
let (level @ total) (p : Form_spec.corner) (a : Form_spec.corner) (b : {b : Form_spec.corner | a.Form_spec.y = b.Form_spec.y}) : {u : unit | not (Shapes_plain.counts p a b)} = edges_that_count p a b
(* So of a rectangle the west and the south side are in, and the east and the north side are out. *)
let (sides_of_a_rectangle @ total) (p : Form_spec.corner) (w : int) (s : int) (e : {e : int | w < e}) (n : {n : int | s < n}) : {u : unit |
    let c (x : int) (y : int) : Form_spec.corner = { Form_spec.x = x; y } in Shapes_plain.is_in p [ [ [ c w s; c e s; c e n; c w n ] ] ] = (w <= p.Form_spec.x && p.Form_spec.x < e && s <= p.Form_spec.y && p.Form_spec.y < n)} =
  let a : Form_spec.corner = { Form_spec.x = w; y = s } in let b : Form_spec.corner = { Form_spec.x = e; y = s } in let c : Form_spec.corner = { Form_spec.x = e; y = n } in let d : Form_spec.corner = { Form_spec.x = w; y = n } in
  let r = [ a; b; c; d ] in odd_rings p r [] [] (Shapes_plain.rings_with p [ r ]); odd_rings p r [] [] (Shapes_plain.how_many p r (Shapes_plain.ends r)); Shapes_plain.is_in_def p [ [ r ] ];
  Shapes_plain.ends_def r; Shapes_plain.turned_def [ b; c; d ] a; Shapes_plain.turned_def [ c; d ] a; Shapes_plain.turned_def [ d ] a; Shapes_plain.turned_def [] a;
  Shapes_plain.how_many_def p r [ b; c; d; a ]; Shapes_plain.how_many_def p [ b; c; d ] [ c; d; a ]; Shapes_plain.how_many_def p [ c; d ] [ d; a ]; Shapes_plain.how_many_def p [ d ] [ a ]; Shapes_plain.how_many_def p [] [];
  upright p b c; upright p d a; level p a b; level p c d
let (edges_in_order @ total) (a : Form_spec.corner) (b : Form_spec.corner) (c : Form_spec.corner) (d : Form_spec.corner) (e : Form_spec.corner) : {u : unit | let s (p : Form_spec.corner) (q : Form_spec.corner) : Shapes_plain.side = { Shapes_plain.a = p; b = q } in
    Shapes_plain.sides [ [ [ a; b; c ]; [ d ] ]; [ [ e ] ] ] === [ s a b; s b c; s c a; s d d; s e e ]} =
  let f : ((p : Form_spec.corner) -> (r : Shapes_plain.side list) -> {u : unit | Shapes_plain.between [ p ] (Shapes_plain.ends [ p ]) r === { Shapes_plain.a = p; b = p } :: r}) @ total = fun p r -> Shapes_plain.ends_def [ p ]; Shapes_plain.turned_def [] p; Shapes_plain.between_def [ p ] [ p ] r; Shapes_plain.between_def [] [] r in
  let l0 = [ [ a; b; c ]; [ d ] ] in let l1 = [ [ e ] ] in Shapes_plain.sides_def [ l0; l1 ]; Shapes_plain.sides_def [ l1 ]; Shapes_plain.sides_def []; Shapes_plain.ring_sides_def l1 []; Shapes_plain.ring_sides_def [] []; f e [];
  let t = [ { Shapes_plain.a = e; b = e } ] in Shapes_plain.ring_sides_def l0 t; Shapes_plain.ring_sides_def [ [ d ] ] t; Shapes_plain.ring_sides_def [] t; f d t; let u = { Shapes_plain.a = d; b = d } :: t in
  Shapes_plain.ends_def [ a; b; c ]; Shapes_plain.turned_def [ b; c ] a; Shapes_plain.turned_def [ c ] a; Shapes_plain.turned_def [] a; Shapes_plain.between_def [ a; b; c ] [ b; c; a ] u; Shapes_plain.between_def [ b; c ] [ c; a ] u; Shapes_plain.between_def [ c ] [ a ] u; Shapes_plain.between_def [] [] u
let (outlines_that_touch @ total) (o : Form_spec.corner list list list) (r : Form_spec.corner list list list) (p : Form_spec.corner) (s : Shapes_plain.side) (t : Shapes_plain.side) (l : Shapes_plain.side list) (m : Shapes_plain.side list) : {u : unit |
    let i (v : int) : Bigint.t = Bigint.of_int v in
    Shapes_plain.touching o r = (Shapes_plain.some_pair (Shapes_plain.sides o) (Shapes_plain.sides r) || Shapes_plain.some_corner_in (Shapes_plain.sides o) r || Shapes_plain.some_corner_in (Shapes_plain.sides r) o)
    && Shapes_plain.point_touching p o = (Shapes_plain.is_in p o || Shapes_plain.some_side_with p (Shapes_plain.sides o))
    && not (Shapes_plain.some_pair [] m) && Shapes_plain.some_pair (s :: l) m = (Shapes_plain.some_common s m || Shapes_plain.some_pair l m) && not (Shapes_plain.some_common s []) && Shapes_plain.some_common s (t :: m) = (Shapes_plain.common s t || Shapes_plain.some_common s m)
    && not (Shapes_plain.some_corner_in [] o) && Shapes_plain.some_corner_in (s :: l) o = (Shapes_plain.is_in s.Shapes_plain.a o || Shapes_plain.some_corner_in l o)
    && not (Shapes_plain.some_side_with p []) && Shapes_plain.some_side_with p (s :: l) = (Shapes_plain.lies_on p s || Shapes_plain.some_side_with p l)
    && Shapes_plain.lies_on p s = Number_spec.on_side (i p.Form_spec.x) (i p.Form_spec.y) (i s.Shapes_plain.a.Form_spec.x) (i s.Shapes_plain.a.Form_spec.y) (i s.Shapes_plain.b.Form_spec.x) (i s.Shapes_plain.b.Form_spec.y)
    && Shapes_plain.common s t = (Number_spec.crossing (i s.Shapes_plain.a.Form_spec.x) (i s.Shapes_plain.a.Form_spec.y) (i s.Shapes_plain.b.Form_spec.x) (i s.Shapes_plain.b.Form_spec.y) (i t.Shapes_plain.a.Form_spec.x) (i t.Shapes_plain.a.Form_spec.y) (i t.Shapes_plain.b.Form_spec.x) (i t.Shapes_plain.b.Form_spec.y)
        || Shapes_plain.lies_on s.Shapes_plain.a t || Shapes_plain.lies_on s.Shapes_plain.b t || Shapes_plain.lies_on t.Shapes_plain.a s || Shapes_plain.lies_on t.Shapes_plain.b s)} =
  Shapes_plain.touching_def o r; Shapes_plain.point_touching_def p o; Shapes_plain.some_pair_def [] m; Shapes_plain.some_pair_def (s :: l) m; Shapes_plain.some_common_def s []; Shapes_plain.some_common_def s (t :: m); Shapes_plain.some_corner_in_def [] o; Shapes_plain.some_corner_in_def (s :: l) o;
  Shapes_plain.some_side_with_def p []; Shapes_plain.some_side_with_def p (s :: l); Shapes_plain.lies_on_def p s; Shapes_plain.common_def s t; let f = Shapes_plain.big_def in f p.Form_spec.x; f p.Form_spec.y; f s.Shapes_plain.a.Form_spec.x; f s.Shapes_plain.a.Form_spec.y; f s.Shapes_plain.b.Form_spec.x; f s.Shapes_plain.b.Form_spec.y;
  f t.Shapes_plain.a.Form_spec.x; f t.Shapes_plain.a.Form_spec.y; f t.Shapes_plain.b.Form_spec.x; f t.Shapes_plain.b.Form_spec.y
(* The point is on the segment when it turns neither to the left nor to the right and is between the ends, and two segments cross when each has its ends on both sides of the other. ../near/lean proves what the two say of points. *)
let (on_and_crossing @ total) (px : Bigint.t) (py : Bigint.t) (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by_ : Bigint.t) (cx : Bigint.t) (cy : Bigint.t) : {u : unit | let o (x : Bigint.t) (y : Bigint.t) (x1 : Bigint.t) (y1 : Bigint.t) (x2 : Bigint.t) (y2 : Bigint.t) : Bigint.t =
      Bigint.sub (Bigint.mul (Bigint.sub x2 x1) (Bigint.sub y y1)) (Bigint.mul (Bigint.sub y2 y1) (Bigint.sub x x1)) in let mid (a : Bigint.t) (v : Bigint.t) (b : Bigint.t) : bool = (Bigint.( <= ) a v && Bigint.( <= ) v b) || (Bigint.( <= ) b v && Bigint.( <= ) v a) in
    let sides (r : Bigint.t) (s : Bigint.t) : bool = (Bigint.( < ) r 0Z && Bigint.( < ) 0Z s) || (Bigint.( < ) s 0Z && Bigint.( < ) 0Z r) in
    Number_spec.on_side px py ax ay bx by_ = (o px py ax ay bx by_ = 0Z && mid ax px bx && mid ay py by_)
    && Number_spec.crossing px py cx cy ax ay bx by_ = (sides (o px py ax ay bx by_) (o cx cy ax ay bx by_) && sides (o ax ay px py cx cy) (o bx by_ px py cx cy))} =
  Number_spec.on_side_def px py ax ay bx by_; Number_spec.between_def ax px bx; Number_spec.between_def ay py by_; Number_spec.crossing_def px py cx cy ax ay bx by_; let t = Number_spec.turn_def in t px py ax ay bx by_; t cx cy ax ay bx by_; t ax ay px py cx cy; t bx by_ px py cx cy;
  Number_spec.opposite_def (Number_spec.turn px py ax ay bx by_) (Number_spec.turn cx cy ax ay bx by_); Number_spec.opposite_def (Number_spec.turn ax ay px py cx cy) (Number_spec.turn bx by_ px py cx cy)
(* The areas are those of ../overlaps with 10^13 units in a hundredth of a degree, for the corners of the outlines as they are. A fraction that is none, which ../overlaps/lean excludes, would count as 0. *)
let (areas @ total) (o : Form_spec.corner list list list) (r : Form_spec.corner list list list) : {u : unit | let f = Area_spec.area Area_spec.Degrees 10_000_000_000_000Z (Shapes_plain.parts_at o) in let g = Area_spec.shared Area_spec.Degrees 10_000_000_000_000Z (Shapes_plain.parts_at o) (Shapes_plain.parts_at r) in
    let sound (f : Area_spec.fraction) : bool = Bigint.( < ) 0Z f.Area_spec.d && Bigint.( <= ) 0Z f.Area_spec.n in (not (sound f) || Shapes_plain.size_of o === f) && (not (sound g) || Shapes_plain.both o r === g)} =
  Shapes_plain.hundredth_def (); Shapes_plain.size_of_def o; Shapes_plain.both_def o r; Shapes_plain.sound_def (Area_spec.area Area_spec.Degrees 10_000_000_000_000Z (Shapes_plain.parts_at o)); Shapes_plain.sound_def (Area_spec.shared Area_spec.Degrees 10_000_000_000_000Z (Shapes_plain.parts_at o) (Shapes_plain.parts_at r))
let (corners_as_they_are @ total) (p : Form_spec.corner) (r : Form_spec.corner list) (l : Form_spec.corner list list) (o : Form_spec.corner list list list) : {u : unit | Shapes_plain.parts_at [] === [] && Shapes_plain.parts_at (l :: o) === Shapes_plain.rings_at l :: Shapes_plain.parts_at o && Shapes_plain.rings_at [] === []
    && Shapes_plain.rings_at (r :: l) === Shapes_plain.ring_at r :: Shapes_plain.rings_at l && Shapes_plain.ring_at [] === [] && Shapes_plain.ring_at (p :: r) === { Area_spec.x = Bigint.of_int p.Form_spec.x; y = Bigint.of_int p.Form_spec.y } :: Shapes_plain.ring_at r} =
  Shapes_plain.parts_at_def []; Shapes_plain.parts_at_def (l :: o); Shapes_plain.rings_at_def []; Shapes_plain.rings_at_def (r :: l); Shapes_plain.ring_at_def []; Shapes_plain.ring_at_def (p :: r); Shapes_plain.at_def p; Shapes_plain.big_def p.Form_spec.x; Shapes_plain.big_def p.Form_spec.y
(* The nearest whole number, of which there is one, and a half goes up. A share is in millionths, and missing when the whole has no area. *)
(* Of every fraction with a number above 0 below its line: v is at most a / b + 1/2, and more than a / b - 1/2. *)
let (nearest_of_a_fraction @ total) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) (v : Bigint.t) : {u : unit | let plus = Bigint.add in let times = Bigint.mul in
    Shapes_plain.is_nearest a b v = (Bigint.( <= ) (times 2Z (times b v)) (plus (times 2Z a) b) && Bigint.( < ) (plus (times 2Z a) b) (plus (times 2Z (times b v)) (times 2Z b)))} = Shapes_plain.is_nearest_def a b v
let (halves_go_up @ total) (m : Bigint.t) (v : Bigint.t) : {u : unit | Shapes_plain.is_nearest (Bigint.sub (Bigint.mul 2Z m) 1Z) 2Z v = (v = m)} = Shapes_plain.is_nearest_def (Bigint.sub (Bigint.mul 2Z m) 1Z) 2Z v
let (shares @ total) (f : Area_spec.fraction) (g : Area_spec.fraction) (v : Bigint.t) : {u : unit | Shapes_plain.is_share Shape_spec.M f g = (g.Area_spec.n = 0Z)
    && Shapes_plain.is_share (Shape_spec.N v) f g = (g.Area_spec.n <> 0Z && Shapes_plain.is_nearest (Bigint.mul 1_000_000Z (Bigint.mul f.Area_spec.n g.Area_spec.d)) (Bigint.mul f.Area_spec.d g.Area_spec.n) v)
    && Shapes_plain.is_some f = Bigint.( < ) 0Z f.Area_spec.n && Shapes_plain.is_more f g = Bigint.( < ) (Bigint.mul g.Area_spec.n f.Area_spec.d) (Bigint.mul f.Area_spec.n g.Area_spec.d)
    && Shapes_plain.says (Shape_spec.N v) g.Area_spec.n = (v = g.Area_spec.n) && not (Shapes_plain.says Shape_spec.M v) && Shapes_plain.is_missing Shape_spec.M && not (Shapes_plain.is_missing (Shape_spec.N v))} =
  Shapes_plain.is_share_def Shape_spec.M f g; Shapes_plain.is_share_def (Shape_spec.N v) f g; Shapes_plain.is_some_def f; Shapes_plain.is_more_def f g; Shapes_plain.says_def (Shape_spec.N v) g.Area_spec.n; Shapes_plain.says_def Shape_spec.M v; Shapes_plain.is_missing_def Shape_spec.M; Shapes_plain.is_missing_def (Shape_spec.N v)
(* A region has the parts of all lines with its number, and the regions follow each other by growing number. *)
let (land_of_a_number @ total) (v : int) (h : Form_spec.line) (later : Form_spec.line list) (p : Form_spec.corner list list) (a : Form_spec.corner list list list) (b : Form_spec.corner list list list) : {u : unit | Shapes_plain.land_of v [] === []
    && Shapes_plain.land_of v (h :: later) === (match h.Form_spec.number, h.Form_spec.place with Some w, Form_spec.Shape o when v = w -> Shapes_plain.onto o (Shapes_plain.land_of v later) | _ -> Shapes_plain.land_of v later)
    && Shapes_plain.onto [] b === b && Shapes_plain.onto (p :: a) b === p :: Shapes_plain.onto a b} =
  Shapes_plain.land_of_def v []; Shapes_plain.land_of_def v (h :: later); Shapes_plain.has_def v h; Shapes_plain.parts_of_def h; Shapes_plain.onto_def [] b; Shapes_plain.onto_def (p :: a) b; Shapes_plain.onto_def [] (Shapes_plain.land_of v later)
let rec (next_there @ total) (low : int) (l : Form_spec.line list) : {u : unit | match Shapes_plain.after low l with None -> true | Some v -> low < v && Site_plain.some_line v l} =
  Shapes_plain.after_def low l; match l with [] -> () | h :: later -> next_there low later; (match Shapes_plain.after low l with None -> () | Some v -> Site_plain.some_line_def v l; Shapes_plain.has_def v h)
let rec (the_next_number @ total) (low : int) (l : Form_spec.line list) (w : {w : int | low < w && Site_plain.some_line w l}) : {u : unit | match Shapes_plain.after low l with None -> false | Some v -> low < v && v <= w && Site_plain.some_line v l} =
  Shapes_plain.after_def low l; Site_plain.some_line_def w l; match l with [] -> () | h :: later -> Shapes_plain.has_def w h; if Site_plain.some_line w later then the_next_number low later w else ();
    (match Shapes_plain.after low l with None -> () | Some v -> Site_plain.some_line_def v l; Shapes_plain.has_def v h; next_there low later)
let (a_line_with_the_number @ total) (v : int) (h : Form_spec.line) (later : Form_spec.line list) : {u : unit | not (Site_plain.some_line v []) && Site_plain.some_line v (h :: later) = (Site_plain.some_line v later || (match h.Form_spec.number with Some w -> v = w | None -> false))} =
  Site_plain.some_line_def v []; Site_plain.some_line_def v (h :: later); Shapes_plain.has_def v h

(* {1 Section 3} *)
let (lines_found @ total) (asked : int list option list) (h : Form_spec.line) (later : Form_spec.line list) (r : int list option) (s : int list option) (l : int list option list) (m : int list option list) : {u : unit |
    Tehsil_plain.is_asked asked h = (not (Tehsil_plain.nameless h.Form_spec.rows) && Tehsil_plain.all_same h.Form_spec.rows asked)
    && not (Tehsil_plain.nameless []) && Tehsil_plain.nameless (r :: l) = (Names_plain.is_blank r || Tehsil_plain.nameless l) && Tehsil_plain.all_same [] [] && Tehsil_plain.all_same (r :: l) (s :: m) = (Names_plain.is_same r s && Tehsil_plain.all_same l m)
    && Tehsil_plain.lines_that (Tehsil_plain.Asked asked) [] = 0Z && Tehsil_plain.lines_that (Tehsil_plain.Asked asked) (h :: later) = Bigint.add (Tehsil_plain.lines_that (Tehsil_plain.Asked asked) later) (if Tehsil_plain.is_asked asked h then 1Z else 0Z)
    && Tehsil_plain.lines_that Tehsil_plain.Nameless [] = 0Z && Tehsil_plain.lines_that Tehsil_plain.Nameless (h :: later) = Bigint.add (Tehsil_plain.lines_that Tehsil_plain.Nameless later) (if Tehsil_plain.nameless h.Form_spec.rows then 1Z else 0Z)
    && Tehsil_plain.asked_land asked [] === [] && Tehsil_plain.asked_land asked (h :: later) === (if Tehsil_plain.is_asked asked h then Shapes_plain.onto (match h.Form_spec.place with Form_spec.Shape o -> o | _ -> []) (Tehsil_plain.asked_land asked later) else Tehsil_plain.asked_land asked later)} =
  Tehsil_plain.is_asked_def asked h; Tehsil_plain.nameless_def []; Tehsil_plain.nameless_def (r :: l); Tehsil_plain.all_same_def [] []; Tehsil_plain.all_same_def (r :: l) (s :: m); Tehsil_plain.lines_that_def (Tehsil_plain.Asked asked) []; Tehsil_plain.lines_that_def (Tehsil_plain.Asked asked) (h :: later);
  Tehsil_plain.lines_that_def Tehsil_plain.Nameless []; Tehsil_plain.lines_that_def Tehsil_plain.Nameless (h :: later); Tehsil_plain.asked_land_def asked []; Tehsil_plain.asked_land_def asked (h :: later); Shapes_plain.parts_of_def h; Shapes_plain.onto_def [] (Tehsil_plain.asked_land asked later)
(* 0 is [share] and 1 is [touch]. *)
let (watersheds_that_are_chosen @ total) (q : Form_spec.question) (v : int) : {u : unit | let w = Shapes_plain.land_of v q.Form_spec.two in let t = Tehsil_plain.asked_land q.Form_spec.asked q.Form_spec.one in let s = Shapes_plain.both w t in let a = Shapes_plain.size_of w in
    Tehsil_plain.belongs q v = (if q.Form_spec.a = 1 then Shapes_plain.touching w t else Bigint.( < ) 0Z s.Area_spec.n
      && Bigint.( <= ) (Bigint.mul (Bigint.of_int q.Form_spec.b) (Bigint.mul a.Area_spec.n s.Area_spec.d)) (Bigint.mul 1_000_000Z (Bigint.mul s.Area_spec.n a.Area_spec.d)))} =
  Tehsil_plain.belongs_def q v; Shapes_plain.big_def q.Form_spec.b; Shapes_plain.is_some_def (Shapes_plain.both (Shapes_plain.land_of v q.Form_spec.two) (Tehsil_plain.asked_land q.Form_spec.asked q.Form_spec.one))
let (lines_of_section_3 @ total) (q : Form_spec.question) (low : int) (r : Shape_spec.cell list) (rest : Shape_spec.cell list list) (n : Shape_spec.cell) (c : Shape_spec.cell) (f : Shape_spec.cell) (b : Shape_spec.cell) (e : Shape_spec.cell) : {u : unit |
    let next = Shapes_plain.after low q.Form_spec.two in
    Tehsil_plain.rows_say q low [] = (match next with None -> true | Some v -> not (Tehsil_plain.belongs q v) && Tehsil_plain.rows_say q v [])
    && Tehsil_plain.rows_say q low (r :: rest) = (match next with None -> false | Some v -> if Tehsil_plain.belongs q v then Tehsil_plain.row_says q v r && Tehsil_plain.rows_say q v rest else Tehsil_plain.rows_say q v (r :: rest))
    && (match next with None -> true | Some v -> Tehsil_plain.row_says q v [ n; c ] = (Shapes_plain.says n (Bigint.of_int v) && Shapes_plain.is_share c (Shapes_plain.both (Shapes_plain.land_of v q.Form_spec.two) (Tehsil_plain.asked_land q.Form_spec.asked q.Form_spec.one)) (Shapes_plain.size_of (Shapes_plain.land_of v q.Form_spec.two))))
    && Tehsil_plain.without_area q low = (match next with None -> 0Z | Some v -> Bigint.add (Tehsil_plain.without_area q v) (if Bigint.( < ) 0Z (Shapes_plain.size_of (Shapes_plain.land_of v q.Form_spec.two)).Area_spec.n then 0Z else 1Z))
    && not (Tehsil_plain.answers q []) && Tehsil_plain.answers q ([ f; b; e ] :: rest) = (Shapes_plain.says f (Tehsil_plain.lines_that (Tehsil_plain.Asked q.Form_spec.asked) q.Form_spec.one) && Shapes_plain.says b (Tehsil_plain.lines_that Tehsil_plain.Nameless q.Form_spec.one)
         && Shapes_plain.says e (Tehsil_plain.without_area q 0) && Tehsil_plain.rows_say q 0 rest)} =
  Tehsil_plain.rows_say_def q low []; Tehsil_plain.rows_say_def q low (r :: rest); Tehsil_plain.without_area_def q low; Tehsil_plain.answers_def q []; Tehsil_plain.answers_def q ([ f; b; e ] :: rest);
  match Shapes_plain.after low q.Form_spec.two with None -> () | Some v -> Tehsil_plain.row_says_def q v [ n; c ]; Shapes_plain.big_def v; Shapes_plain.is_some_def (Shapes_plain.size_of (Shapes_plain.land_of v q.Form_spec.two))

(* {1 Section 4}  0 is [largest] and 1 is [first]. *)
let (what_lies_in_a_watershed @ total) (l : Form_spec.line list) (v : int) (p : Form_spec.corner) (o : Form_spec.corner list list list) : {u : unit | let w = Shapes_plain.land_of v l in let one : Area_spec.fraction = { Area_spec.n = 1Z; d = 1Z } in let none : Area_spec.fraction = { Area_spec.n = 0Z; d = 1Z } in
    Site_plain.lies (Form_spec.Shape o) l v === Shapes_plain.both o w && Site_plain.lies (Form_spec.At p) l v === (if Shapes_plain.is_in p w then one else none) && Site_plain.all_of (Form_spec.Shape o) === Shapes_plain.size_of o && Site_plain.all_of (Form_spec.At p) === one
    && Site_plain.can 0 (Form_spec.Shape o) l v = Bigint.( < ) 0Z (Shapes_plain.both o w).Area_spec.n && Site_plain.can 0 (Form_spec.At p) l v = Shapes_plain.is_in p w && Site_plain.can 1 (Form_spec.Shape o) l v = Shapes_plain.touching o w && Site_plain.can 1 (Form_spec.At p) l v = Shapes_plain.point_touching p w} =
  Site_plain.one_def (); Site_plain.none_def (); let f = Form_spec.Shape o in let g = Form_spec.At p in Site_plain.lies_def f l v; Site_plain.lies_def g l v; Site_plain.all_of_def f; Site_plain.all_of_def g; Site_plain.can_def 0 f l v; Site_plain.can_def 0 g l v; Site_plain.can_def 1 f l v; Site_plain.can_def 1 g l v;
  Site_plain.meets_def f l v; Site_plain.meets_def g l v; Shapes_plain.is_some_def (Site_plain.lies f l v); Shapes_plain.is_some_def (Site_plain.lies g l v)
let (features_with_a_place @ total) (p : Form_spec.corner) (r : Form_spec.corner list) (l : Form_spec.corner list list) (o : Form_spec.corner list list list) : {u : unit | not (Site_plain.has_place Form_spec.Nowhere) && Site_plain.has_place (Form_spec.At p) && Site_plain.has_place (Form_spec.Shape o) = Site_plain.somewhere o
    && not (Site_plain.somewhere []) && Site_plain.somewhere (l :: o) = (Site_plain.some_corner l || Site_plain.somewhere o) && not (Site_plain.some_corner []) && Site_plain.some_corner ([] :: l) = Site_plain.some_corner l && Site_plain.some_corner ((p :: r) :: l)} =
  Site_plain.has_place_def Form_spec.Nowhere; Site_plain.has_place_def (Form_spec.At p); Site_plain.has_place_def (Form_spec.Shape o); Site_plain.somewhere_def []; Site_plain.somewhere_def (l :: o); Site_plain.some_corner_def []; Site_plain.some_corner_def ([] :: l); Site_plain.some_corner_def ((p :: r) :: l)
(* The larger share comes first, and of equal ones the lower number; with [first] the one that stands first in the list. *)
let (which_comes_first @ total) (f : Form_spec.place) (l : Form_spec.line list) (v : int) (w : int) (h : Form_spec.line) (later : Form_spec.line list) : {u : unit | let a = Site_plain.lies f l v in let b = Site_plain.lies f l w in
    Site_plain.first_of 0 f l v w = (Shapes_plain.is_more a b || (v < w && not (Shapes_plain.is_more b a))) && Site_plain.first_of 1 f l v w = Site_plain.earlier v w l && not (Site_plain.earlier v w [])
    && Site_plain.earlier v w (h :: later) = (match h.Form_spec.number with Some n -> n = v || (n <> w && Site_plain.earlier v w later) | None -> Site_plain.earlier v w later)} =
  Site_plain.first_of_def 0 f l v w; Site_plain.first_of_def 1 f l v w; Site_plain.earlier_def v w []; Site_plain.earlier_def v w (h :: later); Shapes_plain.has_def v h; Shapes_plain.has_def w h
let (against_all_others @ total) (pick : int) (f : Form_spec.place) (l : Form_spec.line list) (v : int) (low : int) : {u : unit | match Shapes_plain.after low l with
    | None -> Site_plain.no_one pick f l low && Site_plain.no_better pick f l v low && Site_plain.besides f l v low = 0Z
    | Some w -> Site_plain.no_one pick f l low = (not (Site_plain.can pick f l w) && Site_plain.no_one pick f l w)
        && Site_plain.no_better pick f l v low = ((w = v || not (Site_plain.can pick f l w && Site_plain.first_of pick f l w v)) && Site_plain.no_better pick f l v w)
        && Site_plain.besides f l v low = Bigint.add (Site_plain.besides f l v w) (if w <> v && Bigint.( < ) 0Z (Site_plain.lies f l w).Area_spec.n then 1Z else 0Z)} =
  Site_plain.no_one_def pick f l low; Site_plain.no_better_def pick f l v low; Site_plain.besides_def f l v low; match Shapes_plain.after low l with None -> () | Some w -> Shapes_plain.is_some_def (Site_plain.lies f l w)
let (lines_of_section_4 @ total) (pick : int) (l : Form_spec.line list) (h : Form_spec.line) (later : Form_spec.line list) (state : Bigint.t) (v : int) (share : Shape_spec.cell) (others : Bigint.t) (r : Shape_spec.cell list) (rest : Shape_spec.cell list list) : {u : unit | let f = h.Form_spec.place in
    let row = [ Shape_spec.N state; Shape_spec.N (Bigint.of_int v); share; Shape_spec.N others ] in let nothing = v = 0 && share === Shape_spec.M && others = 0Z in
    (Bigint.( < ) (Bigint.of_int v) (-4_611_686_018_427_387_904Z) || Bigint.( < ) 4_611_686_018_427_387_903Z (Bigint.of_int v)
     || Site_plain.row_says pick l f row = (if not (Site_plain.has_place f) then state = 3Z && nothing else if Site_plain.no_one pick f l 0 then state = 2Z && nothing
          else state = 1Z && Site_plain.some_line v l && Site_plain.can pick f l v && Site_plain.no_better pick f l v 0 && Shapes_plain.is_share share (Site_plain.lies f l v) (Site_plain.all_of f) && others = Site_plain.besides f l v 0))
    && Site_plain.answers pick l [] [] && not (Site_plain.answers pick l [] (r :: rest)) && not (Site_plain.answers pick l (h :: later) []) && Site_plain.answers pick l (h :: later) (r :: rest) = (Site_plain.row_says pick l f r && Site_plain.answers pick l later rest)} =
  let n = Bigint.of_int v in Site_plain.row_says_def pick l h.Form_spec.place [ Shape_spec.N state; Shape_spec.N n; share; Shape_spec.N others ]; Site_plain.number_in_def (Shape_spec.N n); Shapes_plain.big_def v; let s = Shapes_plain.says_def in
  s (Shape_spec.N state) 1Z; s (Shape_spec.N state) 2Z; s (Shape_spec.N state) 3Z; s (Shape_spec.N n) 0Z; s (Shape_spec.N n) n; s (Shape_spec.N others) 0Z; s (Shape_spec.N others) (Site_plain.besides h.Form_spec.place l v 0); Shapes_plain.is_missing_def share;
  Site_plain.answers_def pick l [] []; Site_plain.answers_def pick l [] (r :: rest); Site_plain.answers_def pick l (h :: later) []; Site_plain.answers_def pick l (h :: later) (r :: rest)

(* {1 Section 5} *)
let (works_and_counts @ total) (area : Form_spec.line list) (g : Form_spec.line) (h : Form_spec.line) (later : Form_spec.line list) (c : Shape_spec.cell) (r : Shape_spec.cell list) (rest : Shape_spec.cell list list) (i : Shape_spec.cell) (o : Shape_spec.cell) (m : Shape_spec.cell) (p : Form_spec.corner) : {u : unit |
    let one (b : bool) : Bigint.t = if b then 1Z else 0Z in let count (w : Within_plain.work) (l : Form_spec.line list) : Bigint.t = Within_plain.works_that w area l in let at = (match h.Form_spec.place with Form_spec.At _ -> true | _ -> false) in let there = (match h.Form_spec.place with Form_spec.At p -> Within_plain.in_area p area | _ -> false) in
    not (Within_plain.in_area p []) && Within_plain.in_area p (g :: area) = (Shapes_plain.is_in p (match g.Form_spec.place with Form_spec.Shape o -> o | _ -> []) || Within_plain.in_area p area)
    && count Within_plain.In [] = 0Z && count Within_plain.Out [] = 0Z && count Within_plain.Unknown [] = 0Z && count Within_plain.In (h :: later) = Bigint.add (count Within_plain.In later) (one there)
    && count Within_plain.Out (h :: later) = Bigint.add (count Within_plain.Out later) (one (at && not there)) && count Within_plain.Unknown (h :: later) = Bigint.add (count Within_plain.Unknown later) (one (not at))
    && Within_plain.works_say area [] [] && not (Within_plain.works_say area [] (r :: rest)) && not (Within_plain.works_say area (h :: later) [])
    && Within_plain.works_say area (h :: later) ([ c ] :: rest) = (c === (if not at then Shape_spec.M else if there then Shape_spec.N 1Z else Shape_spec.N 0Z) && Within_plain.works_say area later rest)
    && not (Within_plain.works_answers area later []) && Within_plain.works_answers area later ([ i; o; m ] :: rest) = (Shapes_plain.says i (count Within_plain.In later) && Shapes_plain.says o (count Within_plain.Out later) && Shapes_plain.says m (count Within_plain.Unknown later) && Within_plain.works_say area later rest)} =
  Within_plain.in_area_def p []; Within_plain.in_area_def p (g :: area); Shapes_plain.parts_of_def g; let k (w : Within_plain.work) : {u : unit | Within_plain.works_that w area [] = 0Z && Within_plain.works_that w area (h :: later) = Bigint.add (Within_plain.works_that w area later) (if Within_plain.is_work w area h.Form_spec.place then 1Z else 0Z)} =
    Within_plain.works_that_def w area []; Within_plain.works_that_def w area (h :: later) in k Within_plain.In; k Within_plain.Out; k Within_plain.Unknown;
  Within_plain.is_work_def Within_plain.In area h.Form_spec.place; Within_plain.is_work_def Within_plain.Out area h.Form_spec.place; Within_plain.is_work_def Within_plain.Unknown area h.Form_spec.place; Within_plain.works_say_def area [] []; Within_plain.works_say_def area [] (r :: rest);
  Within_plain.works_say_def area (h :: later) []; Within_plain.works_say_def area (h :: later) ([ c ] :: rest); Shapes_plain.says_def c 1Z; Shapes_plain.says_def c 0Z; Shapes_plain.is_missing_def c; Within_plain.works_answers_def area later []; Within_plain.works_answers_def area later ([ i; o; m ] :: rest)

(* {1 Section 6}  A village without a number has none or one below 1. *)
let (villages_of_a_facility @ total) (p : Form_spec.corner) (l : Form_spec.line list) (g : Form_spec.line) (low : int) (n : int) (title : bool) (c : Bigint.t) (d : Bigint.t) (e : Bigint.t) (r : Shape_spec.cell list) (rest : Shape_spec.cell list list) (v : int) : {u : unit |
    not (Within_plain.in_rest p []) && Within_plain.in_rest p (g :: l) = ((match g.Form_spec.number with Some v -> v < 1 | None -> true) && Shapes_plain.is_in p (match g.Form_spec.place with Form_spec.Shape o -> o | _ -> []) || Within_plain.in_rest p l)
    && Within_plain.villages_with p l low = (match Shapes_plain.after low l with None -> 0Z | Some v -> Bigint.add (Within_plain.villages_with p l v) (if Shapes_plain.is_in p (Shapes_plain.land_of v l) then 1Z else 0Z))
    && Within_plain.pair_says n v title [ Shape_spec.N c; Shape_spec.N d; Shape_spec.N e ] = (c = Bigint.of_int n && d = Bigint.of_int v && e = (if title then 1Z else 0Z))
    && Within_plain.villages_say p n title l low (r :: rest) === (match Shapes_plain.after low l with None -> Some (r :: rest) | Some v -> if Shapes_plain.is_in p (Shapes_plain.land_of v l) then (if Within_plain.pair_says n v title r then Within_plain.villages_say p n title l v rest else None) else Within_plain.villages_say p n title l v (r :: rest))
    && Within_plain.villages_say p n title l low [] === (match Shapes_plain.after low l with None -> Some [] | Some v -> if Shapes_plain.is_in p (Shapes_plain.land_of v l) then None else Within_plain.villages_say p n title l v [])} =
  Within_plain.in_rest_def p []; Within_plain.in_rest_def p (g :: l); Shapes_plain.parts_of_def g; Within_plain.villages_with_def p l low; Within_plain.pair_says_def n v title [ Shape_spec.N c; Shape_spec.N d; Shape_spec.N e ]; Shapes_plain.big_def n; Shapes_plain.big_def v; let s = Shapes_plain.says_def in
  s (Shape_spec.N c) (Bigint.of_int n); s (Shape_spec.N d) (Bigint.of_int v); s (Shape_spec.N e) 1Z; s (Shape_spec.N e) 0Z; Within_plain.villages_say_def p n title l low (r :: rest); Within_plain.villages_say_def p n title l low []
let rec (villages_not_below_0 @ total) (p : Form_spec.corner) (l : Form_spec.line list) (low : int) : {u : unit | Bigint.( <= ) 0Z (Within_plain.villages_with p l low)} =
  Within_plain.villages_with_def p l low; Shapes_plain.fewer low l; match Shapes_plain.after low l with None -> () | Some v -> Shapes_plain.fewer v l; villages_not_below_0 p l v
[@@decreases Shapes_plain.lines_after low l]
let (pairs_of_a_facility @ total) (l : Form_spec.line list) (before : Form_spec.line list) (h : Form_spec.line) (g : Form_spec.line) (n : {n : int | h.Form_spec.number === Some n}) (r : Shape_spec.cell list) (rest : Shape_spec.cell list list) : {u : unit | let again = Within_plain.was_there n before in
    let title = (match h.Form_spec.rows with r :: _ -> not (Names_plain.is_blank r) | [] -> false) in
    not (Within_plain.was_there n []) && Within_plain.was_there n (g :: before) = ((match g.Form_spec.number with Some m -> n = m | None -> n = 0) || again)
    && Within_plain.facility_says l before h (r :: rest) === (match h.Form_spec.place with
        | Form_spec.At p when not again -> if Within_plain.villages_with p l 0 <> 0Z then Within_plain.villages_say p n title l 0 (r :: rest) else if Within_plain.in_rest p l then (if Within_plain.pair_says n 0 title r then Some rest else None) else Some (r :: rest)
        | _ -> Some (r :: rest))
    && Within_plain.facility_says l before h [] === (match h.Form_spec.place with Form_spec.At p when not again -> if Within_plain.villages_with p l 0 <> 0Z then Within_plain.villages_say p n title l 0 [] else if Within_plain.in_rest p l then None else Some [] | _ -> Some [])} =
  Within_plain.was_there_def n []; Within_plain.was_there_def n (g :: before); Within_plain.number_of_def g; Within_plain.number_of_def h; Within_plain.named_def h; Within_plain.facility_says_def l before h (r :: rest); Within_plain.facility_says_def l before h [];
  match h.Form_spec.place with Form_spec.At p -> villages_not_below_0 p l 0 | _ -> ()
let (counts_of_facilities @ total) (l : Form_spec.line list) (before : Form_spec.line list) (h : Form_spec.line) (n : {n : int | h.Form_spec.number === Some n}) (later : Form_spec.line list) : {u : unit | let again = Within_plain.was_there n before in
    let one (b : bool) : Bigint.t = if b then 1Z else 0Z in let count (k : Within_plain.kind) (before : Form_spec.line list) (m : Form_spec.line list) : Bigint.t = Within_plain.facilities_that k l before m in
    let more (k : Within_plain.kind) (b : bool) : bool = count k before [] = 0Z && count k before (h :: later) = Bigint.add (count k (h :: before) later) (one b) in
    more Within_plain.Repeated again && more Within_plain.Without_place (not again && (match h.Form_spec.place with Form_spec.At _ -> false | _ -> true))
    && more Within_plain.Held (not again && (match h.Form_spec.place with Form_spec.At p -> Bigint.( <= ) 1Z (Within_plain.villages_with p l 0) || Within_plain.in_rest p l | _ -> false))
    && more Within_plain.Held_twice (not again && (match h.Form_spec.place with Form_spec.At p -> Bigint.( <= ) 2Z (Within_plain.villages_with p l 0) | _ -> false))} =
  Within_plain.number_of_def h; let k (k : Within_plain.kind) : {u : unit | Within_plain.facilities_that k l before [] = 0Z && Within_plain.facilities_that k l before (h :: later) = Bigint.add (Within_plain.facilities_that k l (h :: before) later) (if Within_plain.is_kind k l before h then 1Z else 0Z)} =
    Within_plain.facilities_that_def k l before []; Within_plain.facilities_that_def k l before (h :: later) in k Within_plain.Repeated; k Within_plain.Without_place; k Within_plain.Held; k Within_plain.Held_twice;
  Within_plain.is_kind_def Within_plain.Repeated l before h; Within_plain.is_kind_def Within_plain.Without_place l before h; Within_plain.is_kind_def Within_plain.Held l before h; Within_plain.is_kind_def Within_plain.Held_twice l before h
let (lines_of_section_6 @ total) (l : Form_spec.line list) (before : Form_spec.line list) (h : Form_spec.line) (later : Form_spec.line list) (a : Shape_spec.cell list list) (r : Shape_spec.cell list) (c : Shape_spec.cell) (d : Shape_spec.cell) (e : Shape_spec.cell) (f : Shape_spec.cell) : {u : unit |
    let count (k : Within_plain.kind) : Bigint.t = Within_plain.facilities_that k l [] later in Within_plain.all_say l before [] [] && not (Within_plain.all_say l before [] (r :: a))
    && Within_plain.all_say l before (h :: later) a = (match Within_plain.facility_says l before h a with None -> false | Some rest -> Within_plain.all_say l (h :: before) later rest) && not (Within_plain.facilities_answers l later [])
    && Within_plain.facilities_answers l later ([ c; d; e; f ] :: a) = (Shapes_plain.says c (count Within_plain.Held) && Shapes_plain.says d (count Within_plain.Held_twice) && Shapes_plain.says e (count Within_plain.Repeated) && Shapes_plain.says f (count Within_plain.Without_place) && Within_plain.all_say l [] later a)} =
  Within_plain.all_say_def l before [] []; Within_plain.all_say_def l before [] (r :: a); Within_plain.all_say_def l before (h :: later) a; Within_plain.facilities_answers_def l later []; Within_plain.facilities_answers_def l later ([ c; d; e; f ] :: a)

(* {1 Section 7} *)
(* The level is the mean of the highest corner in the lower half and the lowest above it. [level] is two times that. *)
let (the_level @ total) (l : Shapes_plain.side list) (lo : Bigint.t) (hi : Bigint.t) : {u : unit | let seek = Middle_plain.seek in
    Middle_plain.level l === (match seek Middle_plain.Lowest l, seek Middle_plain.Highest l with
      | Some lo, Some hi -> (match seek (Middle_plain.Below (Bigint.add lo hi)) l, seek (Middle_plain.Above (Bigint.add lo hi)) l with Some y, Some z -> Some (Bigint.add y z) | _ -> None) | _ -> None)} = Middle_plain.level_def l
let rec (what_is_sought @ total) (s : Middle_plain.sought) (all : Shapes_plain.side list) (l : Shapes_plain.side list) (y : {y : Bigint.t | Middle_plain.found s all l === Some y}) : {u : unit | Middle_plain.can_be s y && Middle_plain.as_all s y all} =
  Middle_plain.found_def s all l; match l with [] -> () | t :: later -> if Middle_plain.can_be s (Shapes_plain.big t.Shapes_plain.a.Form_spec.y) && Middle_plain.as_all s (Shapes_plain.big t.Shapes_plain.a.Form_spec.y) all then () else what_is_sought s all later y
let (each_that_is_sought @ total) (m : Bigint.t) (s : Middle_plain.sought) (y : Bigint.t) (z : Bigint.t) (t : Shapes_plain.side) (l : Shapes_plain.side list) (all : Shapes_plain.side list) : {u : unit | let up (v : Bigint.t) : bool = Bigint.( < ) m (Bigint.mul 2Z v) in
    Middle_plain.can_be Middle_plain.Lowest y && Middle_plain.can_be Middle_plain.Highest y && Middle_plain.can_be (Middle_plain.Below m) y = not (up y) && Middle_plain.can_be (Middle_plain.Above m) y = up y
    && Middle_plain.at_least_as Middle_plain.Lowest y z = Bigint.( <= ) y z && Middle_plain.at_least_as Middle_plain.Highest y z = Bigint.( <= ) z y
    && Middle_plain.at_least_as (Middle_plain.Below m) y z = (up z || Bigint.( <= ) z y) && Middle_plain.at_least_as (Middle_plain.Above m) y z = (not (up z) || Bigint.( <= ) y z)
    && Middle_plain.as_all s y [] && Middle_plain.as_all s y (t :: l) = (Middle_plain.at_least_as s y (Bigint.of_int t.Shapes_plain.a.Form_spec.y) && Middle_plain.as_all s y l) && Middle_plain.seek s l === Middle_plain.found s l l
    && Middle_plain.found s all [] === None && Middle_plain.found s all (t :: l) === (let v = Bigint.of_int t.Shapes_plain.a.Form_spec.y in if Middle_plain.can_be s v && Middle_plain.as_all s v all then Some v else Middle_plain.found s all l)} =
  let c = Middle_plain.can_be_def in c Middle_plain.Lowest y; c Middle_plain.Highest y; c (Middle_plain.Below m) y; c (Middle_plain.Above m) y; c (Middle_plain.Below m) z; c (Middle_plain.Above m) z; let a = Middle_plain.at_least_as_def in a Middle_plain.Lowest y z; a Middle_plain.Highest y z; a (Middle_plain.Below m) y z; a (Middle_plain.Above m) y z;
  Middle_plain.as_all_def s y []; Middle_plain.as_all_def s y (t :: l); Shapes_plain.big_def t.Shapes_plain.a.Form_spec.y; Middle_plain.seek_def s l; Middle_plain.found_def s all []; Middle_plain.found_def s all (t :: l)
(* A side crosses the level when its ends are on both sides of it. [n] / [d] is the longitude there: it is on the line through both ends. *)
let (where_a_side_crosses @ total) (twice : Bigint.t) (s : Shapes_plain.side) (later : Shapes_plain.side list) : {u : unit | let i (v : int) : Bigint.t = Bigint.of_int v in let a = s.Shapes_plain.a in let b = s.Shapes_plain.b in let ya = Bigint.mul 2Z (i a.Form_spec.y) in let yb = Bigint.mul 2Z (i b.Form_spec.y) in
    let less = Bigint.( < ) in let minus = Bigint.sub in let times = Bigint.mul in
    (match Middle_plain.crossing twice s with
     | None -> not ((less ya twice && less twice yb) || (less yb twice && less twice ya))
     | Some x -> ((less ya twice && less twice yb) || (less yb twice && less twice ya)) && less 0Z x.Area_spec.d && times (minus x.Area_spec.n (times (i a.Form_spec.x) x.Area_spec.d)) (minus yb ya) = times (times (minus twice ya) (minus (i b.Form_spec.x) (i a.Form_spec.x))) x.Area_spec.d)
    && Middle_plain.crossed twice [] === [] && Middle_plain.crossed twice (s :: later) === (match Middle_plain.crossing twice s with None -> Middle_plain.crossed twice later | Some x -> x :: Middle_plain.crossed twice later)} =
  Middle_plain.crossing_def twice s; Middle_plain.crossed_def twice []; Middle_plain.crossed_def twice (s :: later); let f = Shapes_plain.big_def in f s.Shapes_plain.a.Form_spec.x; f s.Shapes_plain.a.Form_spec.y; f s.Shapes_plain.b.Form_spec.x; f s.Shapes_plain.b.Form_spec.y
(* A piece goes from a crossing to the next one in the east, and the number of crossings up to its west end is odd. *)
let (what_a_piece_is @ total) (l : Area_spec.fraction list) (w : Area_spec.fraction) (e : Area_spec.fraction) (x : Area_spec.fraction) : {u : unit | Middle_plain.is_piece l w e = (Shapes_plain.is_more e w && not (Middle_plain.some_between w e l) && Shapes_plain.odd (Middle_plain.up_to w l))
    && Middle_plain.up_to w [] = 0Z && Middle_plain.up_to w (x :: l) = Bigint.add (Middle_plain.up_to w l) (if Shapes_plain.is_more x w then 0Z else 1Z)
    && not (Middle_plain.some_between w e []) && Middle_plain.some_between w e (x :: l) = ((Shapes_plain.is_more x w && Shapes_plain.is_more e x) || Middle_plain.some_between w e l)} =
  Middle_plain.is_piece_def l w e; Middle_plain.up_to_def w []; Middle_plain.up_to_def w (x :: l); Middle_plain.some_between_def w e []; Middle_plain.some_between_def w e (x :: l)
(* The widest, in a part the most western of equal ones, and of equal parts the first. *)
let (the_widest_piece @ total) (p : Middle_plain.piece) (q : Middle_plain.piece) (twice : Bigint.t) (all : Area_spec.fraction list) (w : Area_spec.fraction) (e : Area_spec.fraction) (l : Area_spec.fraction list) (r : Form_spec.corner list list) (o : Form_spec.corner list list list) (m : Middle_plain.piece option) : {u : unit |
    let wider = Shapes_plain.is_more in let a = Middle_plain.width p in let b = Middle_plain.width q in let times = Bigint.mul in
    a.Area_spec.n = Bigint.sub (times p.Middle_plain.east.Area_spec.n p.Middle_plain.west.Area_spec.d) (times p.Middle_plain.west.Area_spec.n p.Middle_plain.east.Area_spec.d) && a.Area_spec.d = times p.Middle_plain.east.Area_spec.d p.Middle_plain.west.Area_spec.d
    && Middle_plain.in_part (Some p) (Some q) === (if wider b a || (not (wider a b) && wider p.Middle_plain.west q.Middle_plain.west) then Some q else Some p) && Middle_plain.of_parts (Some p) (Some q) === (if wider b a then Some q else Some p)
    && Middle_plain.in_part None m === m && Middle_plain.in_part m None === m && Middle_plain.of_parts None m === m && Middle_plain.of_parts m None === m
    && Middle_plain.best_piece twice all [] === None && Middle_plain.best_piece twice all (w :: l) === Middle_plain.in_part (Middle_plain.from_west twice all w all) (Middle_plain.best_piece twice all l)
    && Middle_plain.from_west twice all w [] === None && Middle_plain.from_west twice all w (e :: l) === Middle_plain.in_part (if Middle_plain.is_piece all w e then Some { Middle_plain.west = w; east = e; twice } else None) (Middle_plain.from_west twice all w l)
    && Middle_plain.widest [] === None && Middle_plain.widest (r :: o) === Middle_plain.of_parts (let s = Shapes_plain.ring_sides r [] in match Middle_plain.level s with None -> None | Some y -> Middle_plain.best_piece y (Middle_plain.crossed y s) (Middle_plain.crossed y s)) (Middle_plain.widest o)} =
  Middle_plain.width_def p; Middle_plain.in_part_def (Some p) (Some q); Middle_plain.goes_before_def q p; Middle_plain.of_parts_def (Some p) (Some q); Middle_plain.in_part_def None m; Middle_plain.in_part_def m None; Middle_plain.of_parts_def None m; Middle_plain.of_parts_def m None;
  Middle_plain.best_piece_def twice all []; Middle_plain.best_piece_def twice all (w :: l); Middle_plain.from_west_def twice all w []; Middle_plain.from_west_def twice all w (e :: l); Middle_plain.widest_def []; Middle_plain.widest_def (r :: o)
let (the_point @ total) (o : Form_spec.corner list list list) (x : Shape_spec.cell) (y : Shape_spec.cell) (h : Form_spec.line) (r : Shape_spec.cell list) (v : Bigint.t) (a : Bigint.t) (b : Bigint.t) : {u : unit | let times = Bigint.mul in
    Middle_plain.row_says o [ x; y ] = (match Middle_plain.widest o with None -> x === Shape_spec.M && y === Shape_spec.M | Some p -> let w = p.Middle_plain.west in let e = p.Middle_plain.east in
        Middle_plain.near_to y p.Middle_plain.twice 2Z && Middle_plain.near_to x (Bigint.add (times w.Area_spec.n e.Area_spec.d) (times e.Area_spec.n w.Area_spec.d)) (times 2Z (times w.Area_spec.d e.Area_spec.d)))
    && Middle_plain.near_to (Shape_spec.N v) a b = Shapes_plain.is_nearest a b v && not (Middle_plain.near_to Shape_spec.M a b)
    && Middle_plain.answers [ h ] [ r ] = Middle_plain.row_says (match h.Form_spec.place with Form_spec.Shape o -> o | _ -> []) r} =
  Middle_plain.row_says_def o [ x; y ]; Shapes_plain.is_missing_def x; Shapes_plain.is_missing_def y; Middle_plain.near_to_def (Shape_spec.N v) a b; Middle_plain.near_to_def Shape_spec.M a b; Middle_plain.answers_def [ h ] [ r ]; Shapes_plain.parts_of_def h

(* {1 Section 8}  lean/Asked.lean says what [beyond] and [short] mean for distances on the sphere. *)
let (the_straight_line @ total) (p : Form_spec.corner) (q : Form_spec.corner) : {u : unit | let i (v : int) : Bigint.t = Bigint.of_int v in let x (c : Form_spec.corner) : Bigint.t = Sphere_spec.across (i c.Form_spec.x) (i c.Form_spec.y) in let y (c : Form_spec.corner) : Bigint.t = Sphere_spec.along (i c.Form_spec.x) (i c.Form_spec.y) in
    let z (c : Form_spec.corner) : Bigint.t = Sphere_spec.up (i c.Form_spec.y) in Nearest_plain.straight p q = Sphere_spec.gap (x p) (y p) (z p) (x q) (y q) (z q)} =
  Nearest_plain.straight_def p q; let f = Shapes_plain.big_def in f p.Form_spec.x; f p.Form_spec.y; f q.Form_spec.x; f q.Form_spec.y; let i = Bigint.of_int in let a = Sphere_spec.across in let b = Sphere_spec.along in let px = i p.Form_spec.x in let py = i p.Form_spec.y in let qx = i q.Form_spec.x in let qy = i q.Form_spec.y in
  Sphere_spec.gap_def (a px py) (b px py) (Sphere_spec.up py) (a qx qy) (b qx qy) (Sphere_spec.up qy)
(* The number of metres is what lean/Asked.lean calls [found], and it is in doubt when it is not [sure] there. *)
let rec (metres_from @ total) (g : Bigint.t) (m : {m : Bigint.t | Bigint.( <= ) 0Z m && Bigint.( <= ) m 20_015_114Z && (m = 0Z || Sphere_spec.beyond g (Bigint.sub m 1Z))}) : {u : unit | let r = Nearest_plain.metres_from g m in
    Bigint.( <= ) 0Z r && Bigint.( <= ) r 20_015_114Z && (r = 0Z || Sphere_spec.beyond g (Bigint.sub r 1Z)) && (r = 20_015_114Z || not (Sphere_spec.beyond g r))} =
  Nearest_plain.metres_from_def g m; Nearest_plain.farthest_def (); if Bigint.( < ) m 20_015_114Z && Sphere_spec.beyond g m then metres_from g (Bigint.add m 1Z) else ()
[@@decreases Bigint.sub 20_015_114Z m]
let (whole_metres @ total) (g : Bigint.t) : {u : unit | let m = Nearest_plain.metres g in Bigint.( <= ) 0Z m && Bigint.( <= ) m 20_015_114Z && (m = 0Z || Sphere_spec.beyond g (Bigint.sub m 1Z)) && (m = 20_015_114Z || not (Sphere_spec.beyond g m))
    && Nearest_plain.in_doubt g m = not (m = 20_015_114Z || Sphere_spec.short g m)} = Nearest_plain.metres_def g; metres_from g 0Z; Nearest_plain.farthest_def (); Nearest_plain.in_doubt_def g (Nearest_plain.metres g)
let (the_smallest @ total) (p : Form_spec.corner) (k : int) (h : Form_spec.line) (later : Form_spec.line list) (m : Bigint.t) (i : int) : {u : unit | let mine = (match h.Form_spec.number, h.Form_spec.place with Some c, Form_spec.At q when c = k -> Some q | _ -> None) in let far (q : Form_spec.corner) : Bigint.t = Nearest_plain.metres (Nearest_plain.straight p q) in
    let here = (match mine with None -> false | Some q -> far q = m) in Nearest_plain.smallest p k [] === None && Nearest_plain.smallest p k (h :: later) === (match mine with None -> Nearest_plain.smallest p k later | Some q -> (match Nearest_plain.smallest p k later with Some n when Bigint.( < ) n (far q) -> Some n | _ -> Some (far q)))
    && not (Nearest_plain.some_doubt p k [] m) && Nearest_plain.some_doubt p k (h :: later) m = ((here && (match mine with None -> false | Some q -> Nearest_plain.in_doubt (Nearest_plain.straight p q) m)) || Nearest_plain.some_doubt p k later m)
    && Nearest_plain.first_at p k (h :: later) m i = (if here then i else Nearest_plain.first_at p k later m (i + 1)) && Nearest_plain.how_many_at p k [] m = 0Z && Nearest_plain.how_many_at p k (h :: later) m = Bigint.add (Nearest_plain.how_many_at p k later m) (if here then 1Z else 0Z)} =
  Nearest_plain.in_class_def k h; Shapes_plain.has_def k h; Nearest_plain.smallest_def p k []; Nearest_plain.smallest_def p k (h :: later); Nearest_plain.some_doubt_def p k [] m; Nearest_plain.some_doubt_def p k (h :: later) m; Nearest_plain.first_at_def p k (h :: later) m i; Nearest_plain.how_many_at_def p k [] m; Nearest_plain.how_many_at_def p k (h :: later) m
let (lines_of_section_8 @ total) (f : Form_spec.place) (k : {k : int | 1 <= k}) (l : Form_spec.line list) (state : Bigint.t) (line : Bigint.t) (metres : Shape_spec.cell) (tie : Bigint.t) (last : int) (r : Shape_spec.cell list) (rest : Shape_spec.cell list list) (h : Form_spec.line) (later : Form_spec.line list) (a : Shape_spec.cell list list) : {u : unit |
    let is (s : Bigint.t) (n : Bigint.t) (m : Shape_spec.cell) (t : Bigint.t) : bool = state = s && line = n && metres === m && tie = t in
    Nearest_plain.row_says f k l [ Shape_spec.N state; Shape_spec.N line; metres; Shape_spec.N tie ] = (match f with
      | Form_spec.At p -> (match Nearest_plain.smallest p k l with None -> is 2Z 0Z Shape_spec.M 0Z
          | Some m -> if Nearest_plain.some_doubt p k l m then is 4Z 0Z Shape_spec.M 0Z else is 1Z (Bigint.of_int (Nearest_plain.first_at p k l m 1)) (Shape_spec.N m) (if Bigint.( <= ) 2Z (Nearest_plain.how_many_at p k l m) then 1Z else 0Z))
      | _ -> is 3Z 0Z Shape_spec.M 0Z)
    && Nearest_plain.classes_say f k last l (r :: rest) === (if last < k then Some (r :: rest) else if Nearest_plain.row_says f k l r then Nearest_plain.classes_say f (k + 1) last l rest else None) && Nearest_plain.classes_say f k last l [] === (if last < k then Some [] else None)
    && Nearest_plain.answers last l [] [] && not (Nearest_plain.answers last l [] (r :: rest)) && Nearest_plain.answers last l (h :: later) a = (match Nearest_plain.classes_say h.Form_spec.place 1 last l a with None -> false | Some rest -> Nearest_plain.answers last l later rest)} =
  let row = [ Shape_spec.N state; Shape_spec.N line; metres; Shape_spec.N tie ] in Nearest_plain.row_says_def f k l row; let s = Shapes_plain.says_def in s (Shape_spec.N state) 1Z; s (Shape_spec.N state) 2Z; s (Shape_spec.N state) 3Z; s (Shape_spec.N state) 4Z; s (Shape_spec.N line) 0Z; s (Shape_spec.N tie) 0Z; s (Shape_spec.N tie) 1Z; Shapes_plain.is_missing_def metres;
  let four = Nearest_plain.four_def in four 2Z 0Z None 0Z row; four 3Z 0Z None 0Z row; four 4Z 0Z None 0Z row; Nearest_plain.classes_say_def f k last l (r :: rest); Nearest_plain.classes_say_def f k last l []; Nearest_plain.answers_def last l [] []; Nearest_plain.answers_def last l [] (r :: rest); Nearest_plain.answers_def last l (h :: later) a;
  match f with Form_spec.At p -> (match Nearest_plain.smallest p k l with None -> () | Some m -> let i = Nearest_plain.first_at p k l m 1 in let n = Shapes_plain.big i in Shapes_plain.big_def i; s (Shape_spec.N line) n; s metres m; four 1Z n (Some m) 0Z row; four 1Z n (Some m) 1Z row) | _ -> ()

END
words=$("$python" -I places/lean/words.py vox) || { echo "lean/words.py has failed"; exit 1; }; echo "$words" >> build/places/contract.ml
cat >> build/places/contract.ml <<'END'
(* {1 Section 8 and the sphere}  Lean proves in lean/Results.lean what the words [asked_...] mean for real distances. They stand here with the text that
   Lean has too: lean/words.py writes both. These laws say that the program keeps to them, so that the theorems of Lean speak of its answers. *)
let (metres_as_asked @ total) (p : Form_spec.corner) (q : Form_spec.corner) : {u : unit | let i (v : int) : Bigint.t = Bigint.of_int v in let g = Nearest_plain.straight p q in let m = Nearest_plain.metres g in
    g = asked_straight (i p.Form_spec.x) (i p.Form_spec.y) (i q.Form_spec.x) (i q.Form_spec.y) && asked_found g m && Nearest_plain.in_doubt g m = not (asked_sure g m)} =
  let i = Bigint.of_int in let g = Nearest_plain.straight p q in let m = Nearest_plain.metres g in the_straight_line p q; whole_metres g; asked_straight_def (i p.Form_spec.x) (i p.Form_spec.y) (i q.Form_spec.x) (i q.Form_spec.y); asked_found_def g m; asked_sure_def g m
(* A distance is in doubt when [g] is less than this from the bound of its metres. With 1,000 times as much the place (0, 0) and the facility
   (74832, 4496601818) have state 4, though their distance is sure. That it is enough is proved in Lean. *)
let (how_much_is_doubt @ total) (g : Bigint.t) (m : Bigint.t) : {u : unit | let doubt = 100_000_000_000_000_000_000_000_000_000_000_000_000_000Z in let bound = Bigint.mul (Sphere_spec.step m) (Sphere_spec.one ()) in
    Sphere_spec.doubt () = doubt && Sphere_spec.beyond g m = Bigint.( <= ) (Bigint.add bound doubt) g && Sphere_spec.short g m = Bigint.( <= ) (Bigint.add g doubt) bound} =
  Sphere_spec.doubt_def (); Sphere_spec.beyond_def g m; Sphere_spec.short_def g m
(* The line [h] is in the list. *)
let[@def] rec listed (h : Form_spec.line) (l : Form_spec.line list) : bool @ ghost = ghost_ (match l with [] -> false | g :: later -> h === g || listed h later)
let rec (positions_as_asked @ total) (q : Form_spec.question) (second : bool) (p : Form_spec.corner) (h : {h : Form_spec.line | h.Form_spec.place === Form_spec.At p}) (l : {l : Form_spec.line list | listed h l && not (Refusal_plain.bad_line q second l)}) : {u : unit | asked_right (Bigint.of_int p.Form_spec.x) (Bigint.of_int p.Form_spec.y)} =
  ghost_ (listed_def h l; match l with [] -> () | g :: later -> lines_out_of_range q second g later; if h === g then begin ranges_allowed q second p 0; asked_right_def (Bigint.of_int p.Form_spec.x) (Bigint.of_int p.Form_spec.y) end else positions_as_asked q second p h later)
let rec (none_is_nearer @ total) (p : Form_spec.corner) (k : int) (c : Form_spec.corner) (h : {h : Form_spec.line | h.Form_spec.number === Some k && h.Form_spec.place === Form_spec.At c}) (l : {l : Form_spec.line list | listed h l}) (n : Bigint.t) : {u : unit | let g = Nearest_plain.straight p c in let m = Nearest_plain.metres g in
    (match Nearest_plain.smallest p k l with None -> false | Some n -> Bigint.( <= ) n m) && (Nearest_plain.some_doubt p k l n || m <> n || not (Nearest_plain.in_doubt g n))} =
  ghost_ (listed_def h l; match l with [] -> () | g :: later -> the_smallest p k g later n 1; if h === g then () else none_is_nearer p k c h later n)
(* In a question that is not refused, each facility of a class is one of which Lean speaks, unless the smallest number of the class is in doubt. *)
let (facilities_as_asked @ total) (q : {q : Form_spec.question | Refusal_plain.reason q = 0Z}) (p : Form_spec.corner) (f : {f : Form_spec.line | f.Form_spec.place === Form_spec.At p && listed f q.Form_spec.one}) (k : int) (c : Form_spec.corner)
    (h : {h : Form_spec.line | h.Form_spec.number === Some k && h.Form_spec.place === Form_spec.At c && listed h q.Form_spec.two}) : {u : unit | let i (v : int) : Bigint.t = Bigint.of_int v in
    match Nearest_plain.smallest p k q.Form_spec.two with None -> false | Some n -> Nearest_plain.some_doubt p k q.Form_spec.two n || asked_counted (i p.Form_spec.x) (i p.Form_spec.y) (i c.Form_spec.x) (i c.Form_spec.y) (Nearest_plain.metres (Nearest_plain.straight p c)) n} =
  ghost_ (order_of_the_reasons q; positions_as_asked q false p f q.Form_spec.one; positions_as_asked q true c h q.Form_spec.two; metres_as_asked p c; let i = Bigint.of_int in none_is_nearer p k c h q.Form_spec.two 0Z;
  match Nearest_plain.smallest p k q.Form_spec.two with None -> () | Some n -> none_is_nearer p k c h q.Form_spec.two n; asked_counted_def (i p.Form_spec.x) (i p.Form_spec.y) (i c.Form_spec.x) (i c.Form_spec.y) (Nearest_plain.metres (Nearest_plain.straight p c)) n)

(* {1 Section 9}  For [take] 0 is [far] and 1 [near], for [gaps] 0 is [strict] and 1 [skip]. *)
let (distances_of_a_group @ total) (near : bool) (h : Form_spec.line) (l : Form_spec.line list) (k : int) (g : int list) (c : int) (d : int) : {u : unit | let e = Group_plain.distance k l in
    let worse_or_none = (match e with None -> true | Some e -> if near then d < e else e < d) in let not_better = (match e with None -> true | Some e -> if near then d <= e else e <= d) in
    Group_plain.distance k [] === None && Group_plain.distance 1 (h :: l) === h.Form_spec.number && (k < 2 || Group_plain.distance k (h :: l) === Group_plain.distance (k - 1) l) && (0 < k || Group_plain.distance k (h :: l) === None)
    && Group_plain.classes_in [] = 0Z && Group_plain.classes_in (k :: g) = Bigint.add (Group_plain.classes_in g) 1Z && Group_plain.distances_in l [] = 0Z && Group_plain.distances_in l (k :: g) = Bigint.add (Group_plain.distances_in l g) (match e with None -> 0Z | Some _ -> 1Z)
    && Group_plain.none_better near l [] d && Group_plain.none_better near l (k :: g) d = (not_better && Group_plain.none_better near l g d)
    && not (Group_plain.is_answer near l [] c d) && Group_plain.is_answer near l (k :: g) c d = ((c = k && e === Some d && Group_plain.none_better near l g d) || (worse_or_none && Group_plain.is_answer near l g c d))} =
  Group_plain.distance_def k []; Group_plain.distance_def 1 (h :: l); Group_plain.distance_def k (h :: l); Group_plain.classes_in_def []; Group_plain.classes_in_def (k :: g); Group_plain.distances_in_def l []; Group_plain.distances_in_def l (k :: g); Group_plain.none_better_def near l [] d; Group_plain.none_better_def near l (k :: g) d;
  Group_plain.is_answer_def near l [] c d; Group_plain.is_answer_def near l (k :: g) c d; match Group_plain.distance k l with None -> () | Some e -> Group_plain.better_def near e d; Group_plain.better_def near d e
let (lines_of_section_9 @ total) (near : bool) (skip : bool) (l : Form_spec.line list) (g : int list) (d : int) (c : int) (k : Bigint.t) (n : Bigint.t) (h : Form_spec.line) (later : Form_spec.line list) (r : Shape_spec.cell list) (rest : Shape_spec.cell list list) (v : Bigint.t) : {u : unit |
    let i (v : int) : Bigint.t = Bigint.of_int v in let fits (v : int) : bool = Bigint.( <= ) (-4_611_686_018_427_387_904Z) (i v) && Bigint.( <= ) (i v) 4_611_686_018_427_387_903Z in let there = Group_plain.distances_in l g in let all = Group_plain.classes_in g in let none = there = 0Z || (not skip && Bigint.( < ) there all) in
    (not (fits d && fits c) || Group_plain.row_says near skip l g [ Shape_spec.N (i d); Shape_spec.N (i c); Shape_spec.N k; Shape_spec.N n ] = (k = there && n = all && not none && Group_plain.is_answer near l g c d))
    && Group_plain.row_says near skip l g [ Shape_spec.M; Shape_spec.N v; Shape_spec.N k; Shape_spec.N n ] = (k = there && n = all && none && v = 0Z)
    && Group_plain.answers near skip l [] [] && not (Group_plain.answers near skip l [] (r :: rest)) && not (Group_plain.answers near skip l (h :: later) [])
    && Group_plain.answers near skip l (h :: later) (r :: rest) = (Group_plain.row_says near skip l (match h.Form_spec.rows with r :: _ -> (match r with Some g -> g | None -> []) | [] -> []) r && Group_plain.answers near skip l later rest)} =
  let i = Bigint.of_int in Group_plain.row_says_def near skip l g [ Shape_spec.N (i d); Shape_spec.N (i c); Shape_spec.N k; Shape_spec.N n ]; Group_plain.row_says_def near skip l g [ Shape_spec.M; Shape_spec.N v; Shape_spec.N k; Shape_spec.N n ];
  Group_plain.number_in_def (Shape_spec.N (i d)); Group_plain.number_in_def (Shape_spec.N (i c)); Shapes_plain.big_def d; Shapes_plain.big_def c; let s = Shapes_plain.says_def in s (Shape_spec.N (i d)) (i d); s (Shape_spec.N (i c)) (i c); s (Shape_spec.N (i c)) 0Z; s (Shape_spec.N v) 0Z; s (Shape_spec.N k) (Group_plain.distances_in l g); s (Shape_spec.N n) (Group_plain.classes_in g);
  Shapes_plain.is_missing_def Shape_spec.M; Shapes_plain.is_missing_def (Shape_spec.N (i d)); s Shape_spec.M (Shapes_plain.big (Group_plain.number_in Shape_spec.M));
  Group_plain.answers_def near skip l [] []; Group_plain.answers_def near skip l [] (r :: rest); Group_plain.answers_def near skip l (h :: later) []; Group_plain.answers_def near skip l (h :: later) (r :: rest); Group_plain.group_in_def h

(* {1 The characters} *)
let (cells_and_lines @ total) (c : Shape_spec.cell) (d : Shape_spec.cell) (l : Shape_spec.cell list) (rest : int list) (more : Shape_spec.cell list list) : {u : unit | Whole_plain.one_text Shape_spec.M rest === 77 :: rest (* M *)
    && Whole_plain.line_text [ c ] rest === Whole_plain.one_text c (10 :: rest) && Whole_plain.line_text (c :: d :: l) rest === Whole_plain.one_text c (32 :: Whole_plain.line_text (d :: l) rest)
    && Whole_plain.text [] === [] && Whole_plain.text ((c :: l) :: more) === Whole_plain.line_text (c :: l) (Whole_plain.text more)} =
  Whole_plain.one_text_def Shape_spec.M rest; Whole_plain.line_text_def [ c ] rest; Whole_plain.line_text_def (c :: d :: l) rest; Whole_plain.text_def []; Whole_plain.text_def ((c :: l) :: more)
(* The digits of a number, by the numbers of their signs: that of 0 is 48. A number of more digits is one that ends with [d], and a sign stands in front below 0. *)
let (digits_of_a_number @ total) (v : {v : int | 0 <= v && v < 10}) (w : {w : Bigint.t | Bigint.( < ) 0Z w}) (d : {d : int | 0 <= d && d < 10}) (rest : int list) : {u : unit | let text (v : Bigint.t) (rest : int list) : int list = Whole_plain.one_text (Shape_spec.N v) rest in
    text (Bigint.of_int v) rest === (48 + v) :: rest && text (Bigint.add (Bigint.mul 10Z w) (Bigint.of_int d)) rest === text w ((48 + d) :: rest) && text (Bigint.neg w) rest === 45 :: text w rest} =
  let i = Bigint.of_int v in let n = Bigint.add (Bigint.mul 10Z w) (Bigint.of_int d) in let c = Whole_laws.cell_told in c (Shape_spec.N i) rest; c (Shape_spec.N n) rest; c (Shape_spec.N w) ((48 + d) :: rest); c (Shape_spec.N (Bigint.neg w)) rest; c (Shape_spec.N w) rest;
  let t = Answer_spec.cell_text_def in t (Shape_spec.N i) rest; t (Shape_spec.N n) rest; t (Shape_spec.N w) ((48 + d) :: rest); t (Shape_spec.N (Bigint.neg w)) rest; t (Shape_spec.N w) rest; let f = Answer_spec.written_def in f i rest; f n rest; f w ((48 + d) :: rest); f (Bigint.neg w) rest; f w rest;
  Answer_spec.digits_def i rest; Answer_spec.digits_def n rest; Answer_spec.last_digit_def i; Answer_spec.last_digit_def n

(* {1 The other words}  The bytes and the format of a file, thing by thing, and the words above that have no equation yet. *)
let (each_byte @ total) (b : char iarray) (i : {i : int | 0 <= i && i < Iarray.length b}) : {u : unit | Bytes_spec.at b i = (let v = Maps_spec.code_of (Iarray.Refined.get b i) in if 0 <= v && v < 256 then v else 0)} = Bytes_spec.at_def b i; Vox_iarray.at_get b i
let (no_byte @ total) (b : char iarray) (i : {i : int | i < 0 || Iarray.length b <= i}) : {u : unit | Bytes_spec.at b i = -1} = Bytes_spec.at_def b i; Vox_iarray.at_outside b i
let (how_many_numbers @ total) (b : char iarray) : {u : unit | let n = Bytes_spec.count b in 8 * n <= Iarray.length b && Iarray.length b <= 8 * n + 7} = Bytes_spec.count_def b
(* A number that is no [int] is read as the largest or the smallest one, which no question allows. *)
let (numbers_too_large @ total) (b : char iarray) (i : int) (k : int) : {u : unit | let d = Bytes_spec.at b (i + 7) in (not (64 <= d && d < 128) || Bytes_spec.eight b i = 4_611_686_018_427_387_903) && (not (128 <= d && d < 192) || Bytes_spec.eight b i = -4_611_686_018_427_387_904)
    && Bytes_spec.number b k = (if 0 <= k && k < Bytes_spec.count b then Bytes_spec.eight b (8 * k) else 0) && (if 0 <= k && k < Bytes_spec.count b then true else match Bytes_spec.numbers b k with [] -> true | _ :: _ -> false)} = let _high : {v : int | v = 4_611_686_018_427_387_903} = Bytes_spec.largest in let _low : {v : int | v = -4_611_686_018_427_387_904} = Bytes_spec.lowest in Bytes_spec.eight_def b i; Bytes_spec.number_def b k; Bytes_spec.numbers_def b k
let (how_things_are_written @ total) (t : int list) (v : int) (l : int list) (r : int list option) (m : int list option list) (p : Form_spec.corner) (c : Form_spec.corner list) (d : Form_spec.corner list list) (o : Form_spec.corner list list list) (h : Form_spec.line) (n : Form_spec.line list) : {u : unit |
    Form_spec.before [] t === t && Form_spec.before (v :: l) t === v :: Form_spec.before l t && Form_spec.row_out None t === -1 :: t && Form_spec.row_out (Some l) t === Form_spec.size l :: Form_spec.before l t
    && Form_spec.rows_out [] t === t && Form_spec.rows_out (r :: m) t === Form_spec.row_out r (Form_spec.rows_out m t) && Form_spec.corners_out [] t === t && Form_spec.corners_out (p :: c) t === p.Form_spec.x :: p.Form_spec.y :: Form_spec.corners_out c t
    && Form_spec.rings_out [] t === t && Form_spec.rings_out (c :: d) t === Form_spec.size c :: Form_spec.corners_out c (Form_spec.rings_out d t) && Form_spec.parts_out [] t === t && Form_spec.parts_out (d :: o) t === Form_spec.size d :: Form_spec.rings_out d (Form_spec.parts_out o t)
    && Form_spec.number_out None t === 0 :: t && Form_spec.number_out (Some v) t === 1 :: v :: t && Form_spec.lines_out [] t === t && Form_spec.lines_out (h :: n) t === Form_spec.line_out h (Form_spec.lines_out n t)} =
  let module F = Form_spec in F.before_def [] t; F.before_def (v :: l) t; F.row_out_def None t; F.row_out_def (Some l) t; F.rows_out_def [] t; F.rows_out_def (r :: m) t; F.corners_out_def [] t; F.corners_out_def (p :: c) t; F.rings_out_def [] t; F.rings_out_def (c :: d) t;
  F.parts_out_def [] t; F.parts_out_def (d :: o) t; F.number_out_def None t; F.number_out_def (Some v) t; F.lines_out_def [] t; F.lines_out_def (h :: n) t
let (how_a_line_is_written @ total) (h : Form_spec.line) (p : Form_spec.corner) (o : Form_spec.corner list list list) (t : int list) : {u : unit |
    Form_spec.line_out h t === Form_spec.number_out h.Form_spec.number (Form_spec.size h.Form_spec.rows :: Form_spec.rows_out h.Form_spec.rows (Form_spec.place_out h.Form_spec.place t))
    && Form_spec.place_out Form_spec.Nowhere t === 0 :: t && Form_spec.place_out (Form_spec.At p) t === 1 :: p.Form_spec.x :: p.Form_spec.y :: t && Form_spec.place_out (Form_spec.Shape o) t === 2 :: Form_spec.size o :: Form_spec.parts_out o t} =
  Form_spec.line_out_def h t; Form_spec.place_out_def Form_spec.Nowhere t; Form_spec.place_out_def (Form_spec.At p) t; Form_spec.place_out_def (Form_spec.Shape o) t
let (how_a_question_is_written @ total) (q : Form_spec.question) : {u : unit | let one = q.Form_spec.one in let two = q.Form_spec.two in let asked = q.Form_spec.asked in let size (l : Form_spec.line list) : int = Form_spec.size l in
    Form_spec.question_out q === q.Form_spec.section :: q.Form_spec.a :: q.Form_spec.b :: q.Form_spec.c :: Form_spec.size asked :: Form_spec.rows_out asked (size one :: Form_spec.lines_out one (size two :: Form_spec.lines_out two []))} = Form_spec.question_out_def q
let (sizes @ total) : ('a : immutable_data). (h : 'a) @ immutable total -> (l : 'a list) @ immutable total -> (n : 'a list) @ immutable total -> {u : unit | Form_spec.size (h :: l) = 1 + Form_spec.size l && (match n with [] -> Form_spec.size n = 0 | _ -> true)} = fun h l n -> let m = h :: l in Form_spec.size_def m; Form_spec.size_def n
let rec (words_are_the_same @ total) (v : int list) (w : int list) : {u : unit | Names_plain.same_word v w = (v === w)} = Names_plain.same_word_def v w; match v with [] -> () | _ :: v -> (match w with [] -> () | _ :: w -> words_are_the_same v w)
let rec (texts_are_the_same @ total) (v : int list list) (w : int list list) : {u : unit | Names_plain.same_words v w = (v === w)} = Names_plain.same_words_def v w; match v with [] -> () | c :: v -> (match w with [] -> () | d :: w -> words_are_the_same c d; texts_are_the_same v w)
(* The places of the digits, from the highest on: [first_place v 1] is a power of ten, and the digit at the place [p] is that of v / p. *)
let (digits_by_their_places @ total) (p : Bigint.t) (v : Bigint.t) (rest : int list) : {u : unit | let less = Bigint.( < ) in let times = Bigint.mul in
    Whole_plain.number_text v rest === (if less v 0Z then 45 :: Whole_plain.from_place (Whole_plain.first_place (Bigint.neg v) 1Z) (Bigint.neg v) rest else Whole_plain.from_place (Whole_plain.first_place v 1Z) v rest)
    && Whole_plain.first_place v p = (if less 0Z p && Bigint.( <= ) (times 10Z p) v then Whole_plain.first_place v (times 10Z p) else p)
    && (match Whole_plain.from_place p v rest with [] -> not (less 0Z p) && rest === [] | d :: more -> not (less 0Z p) || (Bigint.of_int (d - 48) = Bigint.modulo (Bigint.div v p) 10Z && more === Whole_plain.from_place (Bigint.div p 10Z) v rest))
    && (less 0Z p || Whole_plain.from_place p v rest === rest)} =
  Whole_plain.number_text_def v rest; Whole_plain.first_place_def v p; Whole_plain.from_place_def p v rest
let (one_line_alone @ total) (c : Shape_spec.cell) (l : Shape_spec.cell list) (v : Bigint.t) (a : Shape_spec.cell list list) : {u : unit | not (Whole_plain.alone [] v) && Whole_plain.alone (c :: l) v = (c === Shape_spec.N v && l === []) && Whole_plain.nothing_more a = (a === [])} =
  Whole_plain.alone_def [] v; Whole_plain.alone_def (c :: l) v; Whole_plain.nothing_more_def a; Shapes_plain.says_def c v
(* This one only shows that a search from number to number ends. *)
let (lines_above @ total) (low : int) (h : Form_spec.line) (l : Form_spec.line list) : {u : unit | Shapes_plain.lines_after low [] = 0Z && Shapes_plain.lines_after low (h :: l) = Bigint.add (Shapes_plain.lines_after low l) (match h.Form_spec.number with Some v -> if low < v then 1Z else 0Z | None -> 0Z)} =
  Shapes_plain.lines_after_def low []; Shapes_plain.lines_after_def low (h :: l)
(* The words that lists are made of, for lists of any length, also where one of two lists is shorter or a row is missing. *)
let (each_side @ total) (p : Form_spec.corner) (a : Form_spec.corner) (b : Form_spec.corner) (l : Form_spec.corner list) (m : Form_spec.corner list) (r : Shapes_plain.side list) (ring : Form_spec.corner list) (rings : Form_spec.corner list list) (o : Form_spec.corner list list list) : {u : unit |
    Shapes_plain.between [] m r === r && Shapes_plain.between l [] r === r && Shapes_plain.between (a :: l) (b :: m) r === { Shapes_plain.a = a; b } :: Shapes_plain.between l m r
    && Shapes_plain.ring_sides [] r === r && Shapes_plain.ring_sides (ring :: rings) r === Shapes_plain.between ring (Shapes_plain.ends ring) (Shapes_plain.ring_sides rings r)
    && Shapes_plain.sides [] === [] && Shapes_plain.sides (rings :: o) === Shapes_plain.ring_sides rings (Shapes_plain.sides o)
    && Shapes_plain.how_many p [] m = 0Z && Shapes_plain.how_many p l [] = 0Z} =
  Shapes_plain.between_def [] m r; Shapes_plain.between_def l [] r; Shapes_plain.between_def (a :: l) (b :: m) r; Shapes_plain.ring_sides_def [] r; Shapes_plain.ring_sides_def (ring :: rings) r; Shapes_plain.sides_def []; Shapes_plain.sides_def (rings :: o); Shapes_plain.how_many_def p [] m; Shapes_plain.how_many_def p l []
let (rows_that_are_missing @ total) (rows : int list option list) (high : int) (p : Form_spec.corner) (k : int) (m : Bigint.t) (i : int) (rest : int list) (more : Shape_spec.cell list list) : {u : unit |
    Refusal_plain.twice_in_row (None :: rows) = Refusal_plain.twice_in_row rows && Refusal_plain.bad_row (None :: rows) high = Refusal_plain.bad_row rows high && Nearest_plain.first_at p k [] m i = 0
    && Whole_plain.line_text [] rest === 10 :: rest && Whole_plain.text ([] :: more) === 10 :: Whole_plain.text more} =
  Refusal_plain.twice_in_row_def (None :: rows); Refusal_plain.bad_row_def (None :: rows) high; Nearest_plain.first_at_def p k [] m i; Whole_plain.line_text_def [] rest; Whole_plain.text_def ([] :: more); Whole_plain.line_text_def [] (Whole_plain.text more)
(* {1 The types}  A type could carry a condition too, and then a statement would be about the few values that it leaves. Each type of the second statement can
   be made from any parts, and has no other forms than these. *)
let (any_corner @ total) (x : int) (y : int) : Form_spec.corner = { Form_spec.x = x; y }
let (any_places @ total) (p : Form_spec.corner) (o : Form_spec.corner list list list) : Form_spec.place list = [ Form_spec.Nowhere; Form_spec.At p; Form_spec.Shape o ]
let (forms_of_places @ total) (p : Form_spec.place) : int = match p with Form_spec.Nowhere -> 0 | Form_spec.At _ -> 1 | Form_spec.Shape _ -> 2
let (any_line @ total) (number : int option) (rows : int list option list) (place : Form_spec.place) : Form_spec.line = { Form_spec.number; rows; place }
let (any_question @ total) (section : int) (a : int) (b : int) (c : int) (asked : int list option list) (one : Form_spec.line list) (two : Form_spec.line list) : Form_spec.question = { Form_spec.section; a; b; c; asked; one; two }
let (any_cells @ total) (v : Bigint.t) : Shape_spec.cell list = [ Shape_spec.N v; Shape_spec.M ]
let (forms_of_cells @ total) (c : Shape_spec.cell) : int = match c with Shape_spec.N _ -> 0 | Shape_spec.M -> 1
let (any_side @ total) (a : Form_spec.corner) (b : Form_spec.corner) : Shapes_plain.side = { Shapes_plain.a; b }
let (any_fraction @ total) (n : Bigint.t) (d : Bigint.t) : Area_spec.fraction = { Area_spec.n; d }
let (any_piece @ total) (west : Area_spec.fraction) (east : Area_spec.fraction) (twice : Bigint.t) : Middle_plain.piece = { Middle_plain.west; east; twice }
let (any_sought @ total) (m : Bigint.t) : Middle_plain.sought list = [ Middle_plain.Lowest; Middle_plain.Highest; Middle_plain.Below m; Middle_plain.Above m ]
let (forms_of_sought @ total) (s : Middle_plain.sought) : int = match s with Middle_plain.Lowest -> 0 | Middle_plain.Highest -> 1 | Middle_plain.Below _ -> 2 | Middle_plain.Above _ -> 3
let (any_which @ total) (l : int list option list) : Tehsil_plain.which list = [ Tehsil_plain.Asked l; Tehsil_plain.Nameless ]
let (forms_of_which @ total) (w : Tehsil_plain.which) : int = match w with Tehsil_plain.Asked _ -> 0 | Tehsil_plain.Nameless -> 1
let (forms_of_work @ total) (w : Within_plain.work) : int = match w with Within_plain.In -> 0 | Within_plain.Out -> 1 | Within_plain.Unknown -> 2
let (forms_of_kinds @ total) (k : Within_plain.kind) : int = match k with Within_plain.Held -> 0 | Within_plain.Held_twice -> 1 | Within_plain.Repeated -> 2 | Within_plain.Without_place -> 3
(* {1 The whole} *)
(* The lines [a] are the answer to the question [q]. The names of the choices are the numbers of the file. *)
let[@def] right (q : Form_spec.question) (a : Shape_spec.cell list list) : bool @ ghost = ghost_ (
  if not (Refusal_plain.is_question q) then a === [ [ Shape_spec.N 1Z ] ]
  else if Refusal_plain.reason q <> 0Z then a === [ [ Shape_spec.N (Refusal_plain.reason q) ] ]
  else match a with
    | first :: rest ->
      first === [ Shape_spec.N 0Z ]
      && (match q.Form_spec.section with
          | 3 -> Tehsil_plain.answers q rest
          | 4 -> Site_plain.answers q.Form_spec.a q.Form_spec.one q.Form_spec.two rest
          | 5 -> Within_plain.works_answers q.Form_spec.one q.Form_spec.two rest
          | 6 -> Within_plain.facilities_answers q.Form_spec.one q.Form_spec.two rest
          | 7 -> Middle_plain.answers q.Form_spec.one rest
          | 8 -> Nearest_plain.answers q.Form_spec.a q.Form_spec.two q.Form_spec.one rest
          | 9 -> Group_plain.answers (q.Form_spec.a = 1) (q.Form_spec.b = 1) q.Form_spec.one q.Form_spec.two rest
          | _ -> false)
    | [] -> false)
let (same_right @ total) (q : Form_spec.question) (a : Shape_spec.cell list list) : {u : unit | Whole_plain.right q a = right q a} =
  right_def q a; Whole_plain.right_def q a; Refusal_plain.is_question_def q;
  match a with [] -> () | first :: rest -> Whole_laws.alone_told first 1Z; Whole_laws.alone_told first 0Z; Whole_laws.alone_told first (Refusal_plain.reason q); Whole_plain.nothing_more_def rest; Whole_plain.section_answers_def q rest
let (text_as_defined @ total) (s : string) : {u : unit | Program.lines s === Answer_spec.answer (Vox_string_view.contents s)} = ()
(* The loop of run.ml, a second time. *)
let rec (written @ total) (a : Shape_spec.cell list list) : {o : int list | o === Whole_plain.text a} =
  match a with [] -> ghost_ (Whole_plain.text_def a); [] | l :: more -> let o = Program.line l in let t = written more in ghost_ (Whole_laws.line_joined l o more t); Whole_laws.append o t
(* The theorem [step_grows] of lean/Asked.lean, which some proofs take as an argument. *)
type grow = (d : Bigint.t) -> (e : Bigint.t) -> {u : unit | asked_grows d e}
let (as_there @ total) (grow : grow @ total) (d : {d : Bigint.t | Bigint.( <= ) 0Z d}) (e : {e : Bigint.t | Bigint.( < ) d e && Bigint.( < ) e (Sphere_spec.last_metre ())}) : {u : unit | Bigint.( < ) (Sphere_spec.step d) (Sphere_spec.step e)} = Sphere_spec.last_metre_def (); asked_grows_def d e; grow d e
(* A file is one question, or none. When it is one, the characters that run.ml writes are those of an answer that is right for it, and else a 1. *)
let (one_question_or_none @ total) (b : char iarray) (q : Form_spec.question) : {u : unit | Form_spec.holds b q = (Read_spec.read b === Some q)} = ghost_ (Read_laws.read_back b; if Form_spec.holds b q then Read_laws.read_there b q else ())
let (everything @ total) (grow : grow @ total) (s : string) : {o : int list | match Read_spec.read (Vox_string_view.contents s) with
    | Some q -> right q (Program.lines s) && o === Whole_plain.text (Program.lines s) | None -> o === [ 49; 10 ]} =
  let b = Vox_string_view.contents s in let a = Program.lines s in
  ghost_ (Read_laws.read_back b; Answer_spec.answer_def b; match Read_spec.read b with
    | Some q -> Whole_laws.answer_right (fun d e -> as_there grow d e) b q a; same_right q a
    | None -> Whole_plain.text_def a; Whole_plain.text_def []; Whole_plain.line_text_def [ Shape_spec.N 1Z ] (Whole_plain.text []); digits_of_a_number 1 1Z 0 (10 :: Whole_plain.text []));
  written a
let (no_other @ total) (grow : grow @ total) (b : char iarray) (q : {q : Form_spec.question | Form_spec.holds b q}) (a : {a : Shape_spec.cell list list | right q a}) (r : {q : Form_spec.question | Form_spec.holds b q}) (z : {a : Shape_spec.cell list list | right r a}) : {u : unit | a === z && Whole_plain.text a === Whole_plain.text z} =
  same_right q a; same_right r z; Whole_laws.only_one (fun d e -> as_there grow d e) b q a r z
END
voxc=$native/areas/voxc; cmx=(); own=(); shared=(); strict="-O3 -w +228-222-226 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) and names that only a proof uses (226) are no mistake.
for m in $(cat places/order.txt); do
  b=${m##*/}; cmx+=($b.cmx)
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    */*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp places/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
# The second statement has to compile where the definition is not: here form_spec.ml and shape_spec.ml have only the types of a question and of a cell, and
# of the other files there are those of the areas, of two sides and of the sphere.
plain=$(grep '_plain$' places/order.txt); alone=$out/alone; rm -rf "$alone"; mkdir "$alone"
for m in vox_sequence vox_int_sequence vox_iarray vox_string_view borrow_iarray real_spec walk_spec maps_spec ground_spec number_spec area_spec sphere_spec; do cp $out/$m.cmi $out/$m.cmx $out/$m.o "$alone/"; done
grep -E '^type (corner|outline|place|row|line|question) ' places/form_spec.ml > "$alone/form_spec.ml"; grep '^type cell ' places/shape_spec.ml > "$alone/shape_spec.ml"
cat "$alone/form_spec.ml" "$alone/shape_spec.ml"
(cd "$alone"; $voxc $strict -c form_spec.ml; $voxc $strict -c shape_spec.ml
 for m in $plain; do cp $out/$m.ml .; $voxc $strict -c $m.ml || { echo "the second statement uses more than it may: $m.ml"; exit 1; }; done)
rm -rf "$alone"
cp places/run.ml $out/; cd $out; $voxc $strict -c contract.ml
# Each word of the second statement has its equation in the contract, in front of the theorems about the program: a word without one could change unseen.
for m in $plain; do for w in $(sed -nE 's/^let\[@def\] (rec )?([a-z_0-9]+) .*/\2/p' $m.ml); do
  sed '/^let (text_as_defined /,$d' contract.ml | grep -qE "[^A-Za-z_]$(tr a-z A-Z <<< ${m:0:1})${m:1}\.${w}_def " || { echo "no equation in the contract for $m.$w"; exit 1; }; done; done
# Every function is total, also one that nothing uses, no module has the name of a file, and no name of the second statement has two meanings.
"$python" -I $native/places/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and the tests did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o places
for t in examples effects runner_test; do "$python" -I $native/places/$t.py $out/places; done
finish
