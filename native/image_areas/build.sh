#!/bin/bash -p
# Checks everything, links the runner to native/build/image_areas/image_areas, and tests it. order.txt has the files in their order:
# vox/ is the array library of Vox, library/, zones/ and sites/ are the folders of these names beside this one, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no words. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings. Called as "bash build.sh" it has read both when it comes
# here. In posix mode [unset] is that of bash all the same, and it takes away the functions that stand for what is used up to [exec].
POSIXLY_CORRECT=1; \unset -f unset set exec exit unalias; unset POSIXLY_CORRECT; set +o posix; unalias -a
unset -f echo command export [ builtin /usr/bin/env /usr/bin/sed /usr/bin/grep; unset CDPATH VOX_VERIFY_CACHE OCAMLPARAM
path=/opt/homebrew/bin:/usr/bin:/bin; [ "$PATH" = $path ] && same=1 || same=; export PATH=$path
[ $# = 0 ] || { echo "build.sh takes no words"; exit 1; }
case "$HOME$TMPDIR$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ -z "$same" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH=$path VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0"
fi
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=$native/build/image_areas; vox=$native/../.tools/vox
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
# The compiler reads settings from a file of this name in its library, also some that switch checks off.
[ ! -e "$where/ocaml_compiler_internal_params" ] && [ ! -L "$where/ocaml_compiler_internal_params" ] || { echo "$where has a file ocaml_compiler_internal_params"; exit 1; }
# The interpreter of trusted.py, marks.py and the tests is the one at this place. It has no checksum, as it is made of many files.
python=/opt/homebrew/bin/python3; [ -z "$PYTHON" ] || [ "$PYTHON" = $python ] || { python=$PYTHON; other="$other python $PYTHON"; }
echo "$python $("$python" -I --version)"
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler, solver or interpreter:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler, solver or interpreter than the known one:$other"; exit 0; }
# The files and their order. A file more, with the name of a module of OCaml, or one less could change what the others say.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray library/fill zones/real_spec zones/walk_spec zones/maps_spec sites/number_spec sites/pixel_spec sites/pixel_code file_spec group_spec ring_spec asked_spec made_spec answer_spec tally_laws tally_code layout_laws group_code circle_laws ring_code plain plain_groups plain_rings plain_made sites/text_plain plain_answer file_laws sites/text_laws figure_laws place_laws list_laws account_laws group_laws ring_laws refusal_laws row_laws series_laws both_laws made_code program whole_laws heart_laws met_laws together_laws"
[ "$(tr '\n' ' ' < image_areas/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# trusted.py, marks.py and the tests end without an error when they are empty, so each has the checksum of the text that was read. against_reference.py and
# breaks.py do not run here, and are held in the same way.
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
while read -r known file; do sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); [ "$sum" = "$known" ] || { echo "$file is another one: $sum"; exit 1; }; done <<END
80347ab6a94c2fbf8038e12765381c8186ffd1c7830e7e1dbb25c2af9bc75d5e trusted.py
125271ae8de17c23204f524320f147919a727f2ab9872abc1dd15fe38f51d199 image_areas/marks.py
a88e805554b85248c5508a86457d4eb8b8011f75153c3ca5f19f32050af5f758 image_areas/model.py
63820ad6d7bc9b905d360fcc336b184e2a17ff789811540fe4de461f49a97eca image_areas/examples.py
36510f7d2b0ea0b05fc5bee387803c4bb54f651bb1c50ed3ae33708494ab9e18 image_areas/effects.py
ce7a0ffa97262f0df38cbc79f049d6e69450ca2308c43a4f383115664d342b31 image_areas/runner_test.py
f01cddf5de4a320ef36da5e2b15445c9e43466516ae09d191c9caaf2c942366a image_areas/against_reference.py
e95589f9992a86c8122fbad74fc0a278d37d9af22078f486e05d80ad7440b379 image_areas/breaks.py
END
steps=$("$python" -I -B trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/image_areas/'; grep -E '^(library|zones|sites)/' image_areas/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# The names of the files, letter by letter: trusted.py looks for the ending .ml in folders that are no links. A file that is not in this list could stand for
# another one, as a compiled file does for the source of a test.
known=$(for m in $(grep -v / image_areas/order.txt) run; do echo $m.ml; done; for m in against_reference breaks effects examples marks model runner_test; do echo $m.py; done; echo build.sh; echo order.txt; echo README.md; echo __pycache__)
strange=$(ls -A image_areas | grep -v -x -F -e "$known" || true); [ -z "$strange" ] || { echo "a file that build.sh does not know: $strange"; exit 1; }
for f in image_areas library zones sites areas trusted.py $(sed '/^vox/d; s/$/.ml/; /\//!s#^#image_areas/#' image_areas/order.txt) image_areas/run.ml image_areas/{marks,model,examples,effects,runner_test,against_reference,breaks}.py; do
  [ ! -L $f ] || { echo "a link: $f"; exit 1; }; ls -A "$(dirname $f)" | grep -q -x -F "$(basename $f)" || { echo "no file of this name: $f"; exit 1; }; done
# In a file of this folder each name is that of one thing. No file has the name of a module of the compiler or of another file, and none has a module but the
# short name View, opens anything but a file, or has an attribute that is not one of these. marks.py looks for names that are given twice or hidden. The
# word class is one of the comments here, and a class of OCaml needs the word object too.
twice=$(sed 's#.*/##' image_areas/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat image_areas/order.txt) run contract words; do
  b=${m##*/}; [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ] || { echo "$b has the name of a module of the compiler"; exit 1; }; done
for m in $(grep -v / image_areas/order.txt) run; do f=image_areas/$m.ml
  if grep -HnE '\<(module|include|functor|struct|sig|object|val)\>' $f | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi
  if sed 's/^open [A-Z][a-z_]*$//' $f | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive)\]|\[@@decreases //g' $f | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi; done
# What an allowed step says rests on the types in front of it, so the files that come from other folders have a checksum too.
shared_sum=$(for m in $(grep -E '^(library|zones|sites)/' image_areas/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 83c46cdffaa95afd64b2f40f3e427e4c59ab1253ab045c76a72ee22946e3e18a ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. This is the checksum of the text that was read.
run_sum=$(shasum -a 256 image_areas/run.ml)
[ "${run_sum%% *}" = 02b00c4bb290011876edefd908d4667affead3eeab3747c48f61d2c93490628c ] || { echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' image_areas/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The folder of the build is made new: a file from another build could stand for one that is gone.
[ ! -L build ] && [ ! -L "$out" ] || { echo "the folder of the build is a link"; exit 1; }
rm -rf "$out"; mkdir -p "$out"
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen: the text that the program gives for a file is the one of the
# definition, it is right by the second statement, and no other text is. Then the laws. Nothing is opened and each name is in full, so that nothing in the
# other files can stand for something else here.
cat > build/image_areas/contract.ml <<'END'
let (contract @ total) (s : string) (blank : {a : Tally_code.table | Iarray.length a = 257}) :
    {o : int list | let b = Vox_string_view.contents s in o === Answer_spec.output b && Plain_answer.right b (Made_spec.fields (File_spec.Stored b)) o} = ghost_ (Whole_laws.everything (Vox_string_view.contents s)); Program.answer s blank
(* Two right texts for one file are equal, sign by sign, and so are the figures that they show. *)
let (no_other @ total) (b : Number_spec.bytes) (a : Pixel_spec.field list) (o : {o : int list | Plain_answer.right b a o}) (c : Pixel_spec.field list) (z : {z : int list | Plain_answer.right b c z}) : {u : unit | o === z && a === c} =
  Whole_laws.only_one b a o c z
(* How many whole numbers of eight bytes a file has. *)
let (count_told @ total) (b : Number_spec.bytes) : {u : unit | let n = Number_spec.count b in 0 <= n && 8 * n <= Iarray.length b && Iarray.length b - 8 * n < 8} = Number_spec.count_def b
(* A half goes up, also below 0. *)
let (rounded @ total) (a : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) :
    {u : unit | let v = Pixel_spec.nearest a d in Bigint.( <= ) (Bigint.mul 2Z (Bigint.mul d v)) (Bigint.add (Bigint.mul 2Z a) d) && Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) d) (Bigint.add (Bigint.mul 2Z (Bigint.mul d v)) (Bigint.mul 2Z d))} =
  Figure_laws.nearest_told a d; Plain.is_nearest_def a d (Pixel_spec.nearest a d)
(* {1 The figures of groups}  A mean lies between the least and the largest value that is used, each in the unit of the answer. *)
let (mean_within @ total) (g : Group_spec.group) (u : Bigint.t) (w : Bigint.t) (l : {l : Group_spec.pixel list | List_laws.fair l && Heart_laws.used_within g u w l}) (least : Bigint.t) (a : {a : Bigint.t | Bigint.( <= ) 1Z a}) (b : {b : Bigint.t | Bigint.( <= ) 1Z b}) :
    {x : unit | match Group_spec.average least a b (Group_spec.size l) (Group_spec.tally_of g l) with Pixel_spec.Number v -> Bigint.( <= ) (Pixel_spec.nearest (Bigint.mul u a) b) v && Bigint.( <= ) v (Pixel_spec.nearest (Bigint.mul w a) b) | _ -> true} =
  Heart_laws.mean_within g u w l least a b
(* A pixel that is no member changes no figure of the group. With no pixel but this one the reason would go from 1 to 2, so there has to be another. *)
let (outsider_figures @ total) (g : Group_spec.group) (x : Group_spec.pixel list) (p : {p : Group_spec.pixel | not (Group_spec.is_member g p)}) (y : {y : Group_spec.pixel list | not (Bigint.equal (Group_spec.size (Heart_laws.join x y)) 0Z)}) (least : Bigint.t) (a : Bigint.t) (b : Bigint.t) :
    {u : unit | let l = Heart_laws.join x (p :: y) in let m = Heart_laws.join x y in Group_spec.image_fields least a b (Group_spec.size l) (Group_spec.tally_of g l) [] === Group_spec.image_fields least a b (Group_spec.size m) (Group_spec.tally_of g m) []} =
  Heart_laws.outsider_figures g x p y least a b
(* Lists with the same pixels, each as often, have the same sums, and all figures are made from these. *)
let (any_order @ total) (g : Group_spec.group) (a : Group_spec.pixel list) (b : {b : Group_spec.pixel list | Heart_laws.same_pixels a b}) :
    {u : unit | Group_spec.tally_of g a === Group_spec.tally_of g b && Bigint.equal (Group_spec.size a) (Group_spec.size b) && Bigint.equal (Group_spec.weights a) (Group_spec.weights b) && Bigint.equal (Group_spec.weights (Group_spec.without_class a)) (Group_spec.weights (Group_spec.without_class b))} =
  Heart_laws.any_order g a b
let (parts_of_the_whole @ total) (g : Group_spec.group) (l : {l : Group_spec.pixel list | List_laws.fair l}) :
    {u : unit | let t = Group_spec.tally_of g l in Bigint.( <= ) 0Z t.Group_spec.k && Bigint.( <= ) t.Group_spec.k t.Group_spec.m && Bigint.( <= ) t.Group_spec.m (Group_spec.size l) && Bigint.( <= ) 0Z t.Group_spec.ks && Bigint.( <= ) t.Group_spec.ks t.Group_spec.s && Bigint.( <= ) t.Group_spec.s (Group_spec.weights l)
    && (Bigint.equal t.Group_spec.m 0Z || (Bigint.( <= ) (Group_spec.millionths t.Group_spec.ks t.Group_spec.s) 1_000_000Z && Bigint.( <= ) 0Z (Group_spec.millionths t.Group_spec.ks t.Group_spec.s))) && (Bigint.equal (Group_spec.size l) 0Z || (Bigint.( <= ) (Group_spec.millionths t.Group_spec.s (Group_spec.weights l)) 1_000_000Z && Bigint.( <= ) 0Z (Group_spec.millionths t.Group_spec.s (Group_spec.weights l))))} =
  Heart_laws.parts_of_the_whole g l
(* Weights in another unit. *)
let (heavier_figures @ total) (c : {c : Bigint.t | Bigint.( <= ) 1Z c}) (g : Group_spec.group) (l : {l : Group_spec.pixel list | List_laws.fair l}) (least : Bigint.t) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( <= ) 1Z b}) :
    {u : unit | let t = Group_spec.tally_of g l in let r = Group_spec.tally_of g (Heart_laws.heavier c l) in let n = Group_spec.size l in Group_spec.average least a b n r === Group_spec.average least a b n t && Group_spec.reason least n r = Group_spec.reason least n t && Bigint.equal (Group_spec.size (Heart_laws.heavier c l)) n
    && (Bigint.equal t.Group_spec.m 0Z || Bigint.equal (Group_spec.millionths r.Group_spec.ks r.Group_spec.s) (Group_spec.millionths t.Group_spec.ks t.Group_spec.s)) && (Bigint.equal n 0Z || Bigint.equal (Group_spec.millionths r.Group_spec.s (Group_spec.weights (Heart_laws.heavier c l))) (Group_spec.millionths t.Group_spec.s (Group_spec.weights l)))} =
  Heart_laws.heavier_figures c g l least a b
(* Two groups without a common class add up, a class that is twice in a list counts once, and when each class is in one group the groups and the pixels without
   a class are the area. *)
let (added_up @ total) (a : int list) (b : {b : int list | Heart_laws.no_common a b}) (l : Group_spec.pixel list) : {u : unit | Group_spec.tally_of (Group_spec.Listed (Heart_laws.both a b)) l === Tally_laws.plus (Group_spec.tally_of (Group_spec.Listed a) l) (Group_spec.tally_of (Group_spec.Listed b) l)} =
  Heart_laws.added_up a b l
let (twice_is_once @ total) (a : int list) (l : Group_spec.pixel list) : {u : unit | Group_spec.tally_of (Group_spec.Listed (Tally_laws.once a)) l === Group_spec.tally_of (Group_spec.Listed a) l} =
  Heart_laws.twice_is_once a l
let (groups_fill_the_area @ total) (lists : {lists : int list list | Heart_laws.all_separate lists}) (l : {l : Group_spec.pixel list | Heart_laws.all_named (Heart_laws.all_classes lists) l}) : {u : unit | Bigint.equal (Bigint.add (Heart_laws.sum_of_groups lists l) (Group_spec.weights (Group_spec.without_class l))) (Group_spec.weights l)} =
  Heart_laws.groups_fill_the_area lists l
(* {1 Rings} *)
let (one_ring @ total) (c : {c : Ring_spec.point | Circle_laws.is_point c}) (d : Bigint.t) (j : {j : int | 1 <= j && Ring_spec.in_ring c d j}) (k : {k : int | 1 <= k && Ring_spec.in_ring c d k}) : {u : unit | j = k} =
  Circle_laws.one_ring c d j k
(* The rings together are what is beyond the inner circle and not beyond the outer one, and the point itself when [inner] is 0. *)
let (the_disc @ total) (c : {c : Ring_spec.point | Circle_laws.is_point c && 1 <= c.Ring_spec.rings}) (d : {d : Bigint.t | Bigint.( <= ) 0Z d}) :
    {u : unit | let k = Ring_spec.ring_from c d 1 in 0 <= k && k <= c.Ring_spec.rings && (k = 0 || Ring_spec.in_ring c d k)
    && (k <> 0) = ((Bigint.( < ) (Ring_spec.circle c 0) d && Bigint.( <= ) d (Ring_spec.circle c c.Ring_spec.rings)) || (Bigint.equal c.Ring_spec.inner 0Z && Bigint.equal d 0Z))} =
  Heart_laws.the_disc c d
let (must_be_sure @ total) (c : {c : Ring_spec.point | not (c.Ring_spec.h === None)}) (p : {p : Ring_spec.spot | not (p.Ring_spec.class_ === None) && not (p.Ring_spec.height === None)}) : {u : unit | not (Ring_spec.code c p === Pixel_spec.Nothing)} =
  Heart_laws.must_be_sure c p
(* {1 Rings with their groups}  Question 4 has the answer of question 1 to a row in which the classes are the answer of question 2, and each other number is one
   of the file. *)
let (rings_then_groups @ total) (b : {b : File_spec.file | Both_laws.accepted_both b && File_spec.number b 0 = 4}) :
    {u : unit | let r = Made_spec.ring_row b in let q = Made_spec.behind_rings b in let g = Made_spec.with_codes b in let n = Asked_spec.pixels r in
      Made_spec.fields b === Made_spec.fields g && Made_spec.fields r === Pixel_spec.Number 0Z :: Asked_spec.codes_from r 0 && Asked_spec.pixels g = n && Asked_spec.pixels q = n && Asked_spec.weights_start g = Asked_spec.weights_start q && Asked_spec.classes_start g = Asked_spec.weights_start q + n && File_spec.count g = File_spec.count q + n} =
  Together_laws.rings_then_groups b
let (its_numbers @ total) (b : {b : File_spec.file | Both_laws.accepted_both b && File_spec.number b 0 = 4}) (k : int) :
    {u : unit | let r = Made_spec.ring_row b in let q = Made_spec.behind_rings b in let g = Made_spec.with_codes b in let s = Asked_spec.classes_start g in let n = Asked_spec.pixels r in
      File_spec.number g k = (if s <= k && k < s + n then Made_spec.as_class (Ring_spec.code (Asked_spec.point_of r) (Asked_spec.spot_at r (k - s))) else File_spec.number q (if k < s then k else k - n))} =
  Together_laws.its_numbers b k
(* {1 A series}  The five figures of a group in an image are those of question 1 with the class map that the image names. Each class map makes a question 1 that is
   not refused, so all that is said of question 1 holds for it, and all are about the same area. *)
let (series_is_question_1 @ total) (b : {b : File_spec.file | Series_laws.accepted_series b}) (t : {t : int | 0 <= t && t < Asked_spec.images (Made_spec.inner b)}) (j : {j : int | 0 <= j && j < Asked_spec.groups (Made_spec.inner b)}) (e : {e : int | 0 <= e && e < 5}) (rest : Pixel_spec.field list) :
    {u : unit | let p = Made_spec.with_map b (Made_spec.map_of b t) in Layout_laws.accepted p && Asked_spec.images p = Asked_spec.images (Made_spec.inner b)
      && Together_laws.figure (Made_spec.image_groups p t 0 rest) (5 * j + e) === Together_laws.figure (Asked_spec.all_images p 0) (5 * (Asked_spec.times j (Asked_spec.images p) + t) + e)} =
  Together_laws.series_is_question_1 b t j e rest
(* The figures of class map [c] in the answer, counted from its front, and also when there is no image: the 0, n and W come first, and then for each map `open` and
   the m, S, share and S' of each of the g groups. All but S' are those that question 1 answers about this map, where the 0, n, W and `open` come first and then
   the m, S and share of each group. S' is nearest(S a' / b') for the exact S. *)
let (maps_are_question_1 @ total) (b : {b : File_spec.file | Series_laws.accepted_series b && File_spec.number b 0 = 3}) (c : {c : int | 0 <= c && c < Made_spec.maps b}) (j : {j : int | 0 <= j && j < Asked_spec.groups (Made_spec.inner b)}) (e : {e : int | 0 <= e && e < 3}) :
    {u : unit | let p = Made_spec.with_map b c in let g = Asked_spec.groups (Made_spec.inner b) in let at = Together_laws.map_place g c in let s = Together_laws.sum_of p j in
      let mine = Made_spec.fields b in let one = Made_spec.fields p in Layout_laws.accepted p && Together_laws.figure one 0 === Some (Pixel_spec.Number 0Z) && Together_laws.figure mine 0 === Some (Pixel_spec.Number 0Z)
      && Together_laws.figure mine 1 === Together_laws.figure one 1 && Together_laws.figure mine 2 === Together_laws.figure one 2 && Together_laws.figure mine at === Together_laws.figure one 3
      && Together_laws.figure mine (at + 1 + 4 * j + e) === Together_laws.figure one (4 + 3 * j + e)
      && Together_laws.figure one (4 + 3 * j + 1) === Some (Pixel_spec.Number s) && Together_laws.figure mine (at + 1 + 4 * j + 3) === Some (Pixel_spec.Number (Made_spec.in_unit b s))} =
  Together_laws.maps_are_question_1 b c j e
let (map_accepted @ total) (b : {b : File_spec.file | Series_laws.accepted_series b}) (c : {c : int | 0 <= c && c < Made_spec.maps b}) : {u : unit | Layout_laws.accepted (Made_spec.with_map b c)} =
  Series_laws.map_accepted b c
let (same_area @ total) (b : {b : File_spec.file | Series_laws.accepted_series b}) (c : {c : int | 0 <= c && c < Made_spec.maps b}) (d : {d : int | 0 <= d && d < Made_spec.maps b}) :
    {u : unit | Bigint.equal (Group_spec.weights (Asked_spec.pixels_from (Made_spec.with_map b c) (-1) 0)) (Group_spec.weights (Asked_spec.pixels_from (Made_spec.with_map b d) (-1) 0))} =
  Together_laws.same_area b c d 0
(* {1 The conditions are met}  By the pixels and the point of each question that is accepted, and there are accepted questions of any size within the limits. *)
let (accepted_rings_is @ total) (b : File_spec.file) : {u : unit | Ring_code.accepted b === (File_spec.number b 0 = 2 && 11 <= File_spec.count b && Asked_spec.rings_refusal b = 0)} = Ring_code.accepted_def b
let (within_limits_is @ total) (n : int) (g : int) (t : int) (c : int) (r : int) :
    {u : unit | Met_laws.within_limits { Met_laws.n = n; g; t; c; r } === (0 <= n && n <= 10_000_000 && 1 <= g && g <= 300 && 0 <= t && t <= 1_000 && Bigint.( <= ) (Bigint.mul (Bigint.of_int t) (Bigint.of_int n)) 1_000_000_000Z
      && 1 <= c && c <= 1_000 && Bigint.( <= ) (Bigint.mul (Bigint.of_int c) (Bigint.of_int n)) 1_000_000_000Z && 1 <= r && r <= 255)} =
  Met_laws.within_limits_def { Met_laws.n = n; g; t; c; r }; Asked_spec.big_def t; Asked_spec.big_def n; Asked_spec.big_def c
let (long_file_is @ total) (kind : int) (s : Met_laws.sizes) :
    {u : unit | Met_laws.long_file kind s === (let group = 9 + 2 * s.Met_laws.g + 2 * s.Met_laws.n + Asked_spec.times s.Met_laws.t s.Met_laws.n in if kind = 1 then group else if kind = 2 then 12 + 4 * s.Met_laws.n
      else if kind = 3 then 4 + group + (Asked_spec.times s.Met_laws.c s.Met_laws.n - s.Met_laws.n) + s.Met_laws.t else 13 + 4 * s.Met_laws.n + (group - s.Met_laws.n))} =
  Met_laws.long_file_def kind s
let (singles_is @ total) (n : int) : {u : unit | Met_laws.singles n === (if 0 <= n && n <= 255 then [ n ] :: Met_laws.singles (n - 1) else [])} = Met_laws.singles_def n
let (pixels_are_fair @ total) (b : {b : File_spec.file | Layout_laws.accepted b}) (t : int) (i : int) : {u : unit | List_laws.fair (Asked_spec.pixels_from b t i)} =
  Account_laws.fair_told b t i
let (point_told @ total) (b : {b : File_spec.file | Ring_code.accepted b}) : {u : unit | Circle_laws.is_point (Asked_spec.point_of b)} =
  Ring_code.point_told b
let (means_in_the_limits @ total) (b : {b : File_spec.file | Layout_laws.accepted b}) (j : int) (t : int) :
    {u : unit | let l = Asked_spec.pixels_from b t 0 in let a = Asked_spec.big (File_spec.number b 7) in let c = Asked_spec.big (File_spec.number b 8) in match Group_spec.average (Asked_spec.big (File_spec.number b 6)) a c (Group_spec.size l) (Group_spec.tally_of (Asked_spec.group_of b j) l) with
    | Pixel_spec.Number v -> Bigint.( <= ) (Pixel_spec.nearest (Bigint.mul (Asked_spec.big (File_spec.number b 4)) a) c) v && Bigint.( <= ) v (Pixel_spec.nearest (Bigint.mul (Asked_spec.big (File_spec.number b 5)) a) c) | _ -> true} =
  Met_laws.means_in_the_limits b j t
let (classes_fill_the_area @ total) (b : {b : File_spec.file | Layout_laws.accepted b}) (t : int) : {u : unit | let l = Asked_spec.pixels_from b t 0 in Bigint.equal (Bigint.add (Heart_laws.sum_of_groups (Met_laws.singles 255) l) (Group_spec.weights (Group_spec.without_class l))) (Group_spec.weights l)} =
  Met_laws.classes_fill_the_area b t
let (swapped @ total) (x : Group_spec.pixel list) (p : Group_spec.pixel) (r : Group_spec.pixel) (y : Group_spec.pixel list) : {u : unit | Heart_laws.same_pixels (Heart_laws.join x (p :: r :: y)) (Heart_laws.join x (r :: p :: y))} =
  Met_laws.swapped x p r y
let (any_question_about_groups @ total) (s : {s : Met_laws.sizes | Met_laws.within_limits s}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : Number_spec.bytes | Iarray.length t = 8 * Met_laws.long_file 1 s}) :
    {b : Number_spec.bytes | let f = File_spec.Stored b in Layout_laws.accepted f && Asked_spec.pixels f = s.Met_laws.n && Asked_spec.groups f = s.Met_laws.g && Asked_spec.images f = s.Met_laws.t} =
  Met_laws.any_question_about_groups s letter t
let (any_question_about_rings @ total) (s : {s : Met_laws.sizes | Met_laws.within_limits s}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : Number_spec.bytes | Iarray.length t = 8 * Met_laws.long_file 2 s}) :
    {b : Number_spec.bytes | let f = File_spec.Stored b in Ring_code.accepted f && Asked_spec.pixels f = s.Met_laws.n && File_spec.number f 2 = s.Met_laws.r} =
  Met_laws.any_question_about_rings s letter t
let (any_series @ total) (s : {s : Met_laws.sizes | Met_laws.within_limits s}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : Number_spec.bytes | Iarray.length t = 8 * Met_laws.long_file 3 s}) :
    {b : Number_spec.bytes | let f = File_spec.Stored b in let q = Made_spec.inner f in Series_laws.accepted_series f && Asked_spec.pixels q = s.Met_laws.n && Asked_spec.groups q = s.Met_laws.g && Asked_spec.images q = s.Met_laws.t && Made_spec.maps f = s.Met_laws.c} =
  Met_laws.any_series s letter t
let (any_question_about_both @ total) (s : {s : Met_laws.sizes | Met_laws.within_limits s}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : Number_spec.bytes | Iarray.length t = 8 * Met_laws.long_file 4 s}) :
    {b : Number_spec.bytes | let f = File_spec.Stored b in let q = Made_spec.behind_rings f in Both_laws.accepted_both f && Asked_spec.pixels q = s.Met_laws.n && Asked_spec.groups q = s.Met_laws.g && Asked_spec.images q = s.Met_laws.t && File_spec.number f 3 = s.Met_laws.r} =
  Met_laws.any_question_about_both s letter t
(* {1 The types}  None carries a condition, and none has other forms than these. *)
let (any_file @ total) (b : char iarray) : Number_spec.bytes = b
let (any_row @ total) (b : Number_spec.bytes) (f : File_spec.file) (from : int) (n : int) (l : int list) : File_spec.file list = [ File_spec.Stored b; File_spec.Cut (f, from, n); File_spec.Joined (f, f); File_spec.Given l ]
let (forms_of_rows @ total) (f : File_spec.file) : int = match f with File_spec.Stored _ -> 0 | File_spec.Cut (_, _, _) -> 1 | File_spec.Joined (_, _) -> 2 | File_spec.Given _ -> 3
let (any_fields @ total) (v : Bigint.t) (x : Bigint.t) (w : int list) : Pixel_spec.field list = [ Pixel_spec.Nothing; Pixel_spec.Number v; Pixel_spec.Word w; Pixel_spec.Pair (v, x) ]
let (forms_of_fields @ total) (f : Pixel_spec.field) : int = match f with Pixel_spec.Nothing -> 0 | Pixel_spec.Number _ -> 1 | Pixel_spec.Word _ -> 2 | Pixel_spec.Pair (_, _) -> 3
let (forms_of_accounts @ total) (w : Plain_groups.account) : int = match w with Plain_groups.Heads -> 0 | Plain_groups.Load -> 1 | Plain_groups.Heard -> 2 | Plain_groups.Heard_load -> 3 | Plain_groups.Worth -> 4
let (any_pixel @ total) (weight : Bigint.t) (kind : int option) (value : Bigint.t option) : Group_spec.pixel = { Group_spec.weight; kind; value }
let (any_group @ total) (l : int list) : Group_spec.group list = [ Group_spec.All; Group_spec.Listed l ]
let (forms_of_groups @ total) (g : Group_spec.group) : int = match g with Group_spec.All -> 0 | Group_spec.Listed _ -> 1
let (any_point @ total) (v : Bigint.t) (h : Bigint.t option) (rings : int) (wanted : int list) : Ring_spec.point = { Ring_spec.px = v; py = v; h; kx = v; ky = v; inner = v; step = v; rings; wanted }
let (any_spot @ total) (x : Bigint.t) (y : Bigint.t) (class_ : int option) (height : Bigint.t option) : Ring_spec.spot = { Ring_spec.x; y; class_; height }
END
# What each word of the definition, of the second statement and of the laws means, sign by sign. marks.py holds these texts against those of the files.
cat > build/image_areas/words.ml <<'END'
(* number_spec.ml *)
let (ns_at_is @ total) (b : Number_spec.bytes) (i : int) : {r_ : unit | Number_spec.at b i === (match Vox_iarray.at b i with Some c -> let v : int = Maps_spec.code_of c in if 0 <= v && v < 256 then v else 0 | None -> -1)} = Number_spec.at_def b i
let (ns_eight_is @ total) (b : Number_spec.bytes) (i : int) : {r_ : unit | Number_spec.eight b i === (let top = Number_spec.at b (i + 7) in
  if 64 <= top && top < 128 then Number_spec.largest
  else if 128 <= top && top < 192 then Number_spec.lowest
  else Number_spec.at b i + 256 * Number_spec.at b (i + 1) + 65_536 * Number_spec.at b (i + 2) + 16_777_216 * Number_spec.at b (i + 3)
    + 4_294_967_296 * Number_spec.at b (i + 4) + 1_099_511_627_776 * Number_spec.at b (i + 5) + 281_474_976_710_656 * Number_spec.at b (i + 6)
    + 72_057_594_037_927_936 * (if top < 128 then top else top - 256))} = Number_spec.eight_def b i
let (ns_number_is @ total) (b : Number_spec.bytes) (k : int) : {r_ : unit | Number_spec.number b k === (if 0 <= k && k < Number_spec.count b then Number_spec.eight b (8 * k) else 0)} = Number_spec.number_def b k
(* pixel_spec.ml *)
let (ps_seen_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (i : int) : {r_ : unit | Pixel_spec.seen b m i === (let v = Number_spec.number b (m.Pixel_spec.values + i) in
  if v = Pixel_spec.missing || (m.Pixel_spec.void && v = 0) || v < m.Pixel_spec.low || m.Pixel_spec.high < v then Pixel_spec.missing else v)} = Pixel_spec.seen_def b m i
let (ps_weight_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (i : int) : {r_ : unit | Pixel_spec.weight b m i === (if m.Pixel_spec.weights < 0 then 1 else Number_spec.number b (m.Pixel_spec.weights + i))} = Pixel_spec.weight_def b m i
let (ps_term_of_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (t : Pixel_spec.term) (i : int) : {r_ : unit | Pixel_spec.term_of b m t i === (let v = Pixel_spec.seen b m i in let w = Bigint.of_int (Pixel_spec.weight b m i) in
  match t with
  | Pixel_spec.Pixels -> if v = Pixel_spec.missing then 0Z else 1Z
  | All -> w
  | Pixel_spec.Known -> if v = Pixel_spec.missing then 0Z else w
  | Products -> if v = Pixel_spec.missing then 0Z else Bigint.mul w (Bigint.of_int v)
  | Pixel_spec.Of_code c -> if v = Pixel_spec.missing || v <> c then 0Z else w)} = Pixel_spec.term_of_def b m t i
let (ps_sum_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (t : Pixel_spec.term) (i : int) : {r_ : unit | Pixel_spec.sum b m t i === (if 0 <= i && i < m.Pixel_spec.n then Bigint.add (Pixel_spec.term_of b m t i) (Pixel_spec.sum b m t (i + 1)) else 0Z)} = Pixel_spec.sum_def b m t i
let (ps_nearest_is @ total) (a : Bigint.t) (b : Bigint.t) : {r_ : unit | Pixel_spec.nearest a b === (Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b))} = Pixel_spec.nearest_def a b
let (ps_known_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) : {r_ : unit | Pixel_spec.known b m === (Pixel_spec.sum b m Pixel_spec.Pixels 0)} = Pixel_spec.known_def b m
let (ps_share_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) : {r_ : unit | Pixel_spec.share b m === (if m.Pixel_spec.n = 0 then Pixel_spec.Nothing else Pixel_spec.Number (Pixel_spec.nearest (Bigint.mul 1_000_000Z (Pixel_spec.sum b m Pixel_spec.Known 0)) (Pixel_spec.sum b m All 0)))} = Pixel_spec.share_def b m
let (ps_mean_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) : {r_ : unit | Pixel_spec.mean b m === (if Bigint.equal (Pixel_spec.known b m) 0Z then Pixel_spec.Nothing else Pixel_spec.Number (Pixel_spec.nearest (Pixel_spec.sum b m Products 0) (Bigint.mul 100Z (Pixel_spec.sum b m Pixel_spec.Known 0))))} = Pixel_spec.mean_def b m
let (ps_lesser_is @ total) (v : int) (w : int) : {r_ : unit | Pixel_spec.lesser v w === (if v = Pixel_spec.missing then w else if w = Pixel_spec.missing || v < w then v else w)} = Pixel_spec.lesser_def v w
let (ps_least_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (i : int) : {r_ : unit | Pixel_spec.least b m i === (if 0 <= i && i < m.Pixel_spec.n then Pixel_spec.lesser (Pixel_spec.seen b m i) (Pixel_spec.least b m (i + 1)) else Pixel_spec.missing)} = Pixel_spec.least_def b m i
let (ps_smallest_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (unit_ : Bigint.t) : {r_ : unit | Pixel_spec.smallest b m unit_ === (let v = Pixel_spec.least b m 0 in if v = Pixel_spec.missing then Pixel_spec.Nothing else Pixel_spec.Number (Pixel_spec.nearest (Bigint.of_int v) unit_))} = Pixel_spec.smallest_def b m unit_
let (ps_listed_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (i : int) : {r_ : unit | Pixel_spec.listed b m i === (if 0 <= i && i < m.Pixel_spec.n then (let v = Pixel_spec.seen b m i in let later = Pixel_spec.listed b m (i + 1) in if v = Pixel_spec.missing then later else v :: later) else [])} = Pixel_spec.listed_def b m i
let (ps_put_in_is @ total) (v : int) (l : int list) : {r_ : unit | Pixel_spec.put_in v l === (match l with [] -> [ v ] | w :: later -> if v <= w then v :: l else w :: Pixel_spec.put_in v later)} = Pixel_spec.put_in_def v l
let (ps_in_order_is @ total) (l : int list) : {r_ : unit | Pixel_spec.in_order l === (match l with [] -> [] | v :: later -> Pixel_spec.put_in v (Pixel_spec.in_order later))} = Pixel_spec.in_order_def l
let (ps_item_is @ total) (l : int list) (k : Bigint.t) : {r_ : unit | Pixel_spec.item l k === (match l with [] -> 0 | v :: later -> if Bigint.( <= ) k 0Z then v else Pixel_spec.item later (Bigint.sub k 1Z))} = Pixel_spec.item_def l k
let (ps_percentile_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (p : Bigint.t) : {r_ : unit | Pixel_spec.percentile b m p === (if Bigint.equal (Pixel_spec.known b m) 0Z then Pixel_spec.Nothing
  else begin
    let v = Pixel_spec.in_order (Pixel_spec.listed b m 0) in let steps = Bigint.mul (Bigint.sub (Pixel_spec.known b m) 1Z) p in
    let q = Bigint.div steps 100Z in let r = Bigint.modulo steps 100Z in
    let here = Bigint.of_int (Pixel_spec.item v q) in
    if Bigint.equal r 0Z then Pixel_spec.Number (Pixel_spec.nearest here 100Z)
    else (let next = Bigint.of_int (Pixel_spec.item v (Bigint.add q 1Z)) in Pixel_spec.Number (Pixel_spec.nearest (Bigint.add (Bigint.mul 100Z here) (Bigint.mul (Bigint.sub next here) r)) 10_000Z))
  end)} = Pixel_spec.percentile_def b m p
let (ps_percentiles_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (l : Bigint.t list) (rest : Pixel_spec.field list) : {r_ : unit | Pixel_spec.percentiles b m l rest === (match l with [] -> rest | p :: later -> Pixel_spec.percentile b m p :: Pixel_spec.percentiles b m later rest)} = Pixel_spec.percentiles_def b m l rest
let (ps_heaviest_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) (k : int) : {r_ : unit | Pixel_spec.heaviest b m k === (if -1_000_000 < k && k <= 1_000_000 then (let c = Pixel_spec.heaviest b m (k - 1) in if Bigint.( < ) (Pixel_spec.sum b m (Pixel_spec.Of_code c) 0) (Pixel_spec.sum b m (Pixel_spec.Of_code k) 0) then k else c)
  else -1_000_000)} = Pixel_spec.heaviest_def b m k
let (ps_winner_is @ total) (b : Number_spec.bytes) (m : Pixel_spec.map) : {r_ : unit | Pixel_spec.winner b m === (if Bigint.equal (Pixel_spec.known b m) 0Z then Pixel_spec.missing else Pixel_spec.heaviest b m 1_000_000)} = Pixel_spec.winner_def b m
(* text_plain.ml *)
let (tp_is_digit_is @ total) (c : int) : {r_ : unit | Text_plain.is_digit c === (48 <= c && c <= 57)} = Text_plain.is_digit_def c
let (tp_eats_is @ total) (v : Bigint.t) (sofar : Bigint.t) (o : int list) : {r_ : unit | Text_plain.eats v sofar o === (match o with
  | [] -> if Bigint.equal sofar v then Some o else None
  | c :: later -> if Text_plain.is_digit c then Text_plain.eats v (Bigint.add (Bigint.mul 10Z sofar) (Bigint.of_int (c - 48))) later else if Bigint.equal sofar v then Some o else None)} = Text_plain.eats_def v sofar o
let (tp_unsigned_is @ total) (v : Bigint.t) (o : int list) : {r_ : unit | Text_plain.unsigned v o === (match o with
  | [] -> None
  | c :: later -> if not (Text_plain.is_digit c) then None else if c = 48 then (if Bigint.equal v 0Z then Some later else None) else Text_plain.eats v (Bigint.of_int (c - 48)) later)} = Text_plain.unsigned_def v o
let (tp_signed_is @ total) (v : Bigint.t) (o : int list) : {r_ : unit | Text_plain.signed v o === (match o with [] -> None | c :: later -> if c = 45 then (if Bigint.( < ) v 0Z then Text_plain.unsigned (Bigint.neg v) later else None) else if Bigint.( < ) v 0Z then None else Text_plain.unsigned v o)} = Text_plain.signed_def v o
let (tp_behind_is @ total) (c : int) (o : int list option) : {r_ : unit | Text_plain.behind c o === (match o with None -> None | Some o -> (match o with [] -> None | x :: later -> if x = c then Some later else None))} = Text_plain.behind_def c o
let (tp_spelled_is @ total) (w : int list) (o : int list) : {r_ : unit | Text_plain.spelled w o === (match w with [] -> Some o | c :: w -> (match o with [] -> None | x :: later -> if x = c then Text_plain.spelled w later else None))} = Text_plain.spelled_def w o
let (tp_line_of_is @ total) (f : Pixel_spec.field) (o : int list) : {r_ : unit | Text_plain.line_of f o === (Text_plain.behind 10 (match f with
    | Pixel_spec.Nothing -> Text_plain.behind 45 (Some o)
    | Pixel_spec.Number v -> Text_plain.signed v o
    | Word w -> Text_plain.spelled w o
    | Pixel_spec.Pair (v, w) -> (match Text_plain.behind 32 (Text_plain.signed v o) with None -> None | Some o -> Text_plain.signed w o)))} = Text_plain.line_of_def f o
let (tp_shows_is @ total) (a : Pixel_spec.field list) (o : int list) : {r_ : unit | Text_plain.shows a o === (match a with [] -> (match o with [] -> true | _ -> false) | f :: a -> (match Text_plain.line_of f o with None -> false | Some later -> Text_plain.shows a later))} = Text_plain.shows_def a o
(* file_spec.ml *)
let (fs_long_is @ total) (l : int list) : {r_ : unit | File_spec.long l === (match l with [] -> 0 | _ :: later -> let n = File_spec.long later in if n < 576_460_752_303_423_487 then 1 + n else n)} = File_spec.long_def l
let (fs_nth_is @ total) (l : int list) (k : int) : {r_ : unit | File_spec.nth l k === (match l with [] -> 0 | v :: later -> if k = 0 then v else File_spec.nth later (k - 1))} = File_spec.nth_def l k
let (fs_bounded_is @ total) (n : int) : {r_ : unit | File_spec.bounded n === (if 0 <= n && n <= 576_460_752_303_423_487 then n else 0)} = File_spec.bounded_def n
let (fs_count_is @ total) (f : File_spec.file) : {r_ : unit | File_spec.count f === (match f with
  | File_spec.Stored b -> Number_spec.count b
  | File_spec.Cut (_, _, n) -> File_spec.bounded n
  | File_spec.Joined (g, h) -> File_spec.bounded (File_spec.count g + File_spec.count h)
  | File_spec.Given l -> File_spec.long l)} = File_spec.count_def f
let (fs_extent_is @ total) (f : File_spec.file) : {r_ : unit | File_spec.extent f === (match f with File_spec.Stored b -> Iarray.length b | _ -> 8 * File_spec.count f)} = File_spec.extent_def f
let (fs_number_is @ total) (f : File_spec.file) (k : int) : {r_ : unit | File_spec.number f k === (if not (0 <= k && k < File_spec.count f) then 0
  else match f with
    | File_spec.Stored b -> Number_spec.number b k
    | File_spec.Cut (g, from, _) -> File_spec.number g (from + k)
    | File_spec.Joined (g, h) -> if k < File_spec.count g then File_spec.number g k else File_spec.number h (k - File_spec.count g)
    | File_spec.Given l -> File_spec.nth l k)} = File_spec.number_def f k
(* group_spec.ml *)
let (gs_kept_is @ total) (lo : int) (v : int) (hi : int) : {r_ : unit | Group_spec.kept lo v hi === (if v = Pixel_spec.missing || v < lo || hi < v then None else Some (Bigint.of_int v))} = Group_spec.kept_def lo v hi
let (gs_among_is @ total) (c : int) (l : int list) : {r_ : unit | Group_spec.among c l === (match l with [] -> false | d :: later -> c = d || Group_spec.among c later)} = Group_spec.among_def c l
let (gs_is_member_is @ total) (g : Group_spec.group) (p : Group_spec.pixel) : {r_ : unit | Group_spec.is_member g p === (match g with Group_spec.All -> true | Listed l -> (match p.Group_spec.kind with None -> false | Some c -> Group_spec.among c l))} = Group_spec.is_member_def g p
let (gs_members_is @ total) (g : Group_spec.group) (l : Group_spec.pixel list) : {r_ : unit | Group_spec.members g l === (match l with [] -> [] | p :: later -> if Group_spec.is_member g p then p :: Group_spec.members g later else Group_spec.members g later)} = Group_spec.members_def g l
let (gs_knowns_is @ total) (l : Group_spec.pixel list) : {r_ : unit | Group_spec.knowns l === (match l with [] -> [] | p :: later -> (match p.Group_spec.value with None -> Group_spec.knowns later | Some _ -> p :: Group_spec.knowns later))} = Group_spec.knowns_def l
let (gs_without_class_is @ total) (l : Group_spec.pixel list) : {r_ : unit | Group_spec.without_class l === (match l with [] -> [] | p :: later -> (match p.Group_spec.kind with None -> p :: Group_spec.without_class later | Some _ -> Group_spec.without_class later))} = Group_spec.without_class_def l
let (gs_size_is @ total) (l : Group_spec.pixel list) : {r_ : unit | Group_spec.size l === (match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (Group_spec.size later))} = Group_spec.size_def l
let (gs_weights_is @ total) (l : Group_spec.pixel list) : {r_ : unit | Group_spec.weights l === (match l with [] -> 0Z | p :: later -> Bigint.add p.Group_spec.weight (Group_spec.weights later))} = Group_spec.weights_def l
let (gs_product_is @ total) (p : Group_spec.pixel) : {r_ : unit | Group_spec.product p === (match p.Group_spec.value with None -> 0Z | Some v -> Bigint.mul p.Group_spec.weight v)} = Group_spec.product_def p
let (gs_products_is @ total) (l : Group_spec.pixel list) : {r_ : unit | Group_spec.products l === (match l with [] -> 0Z | p :: later -> Bigint.add (Group_spec.product p) (Group_spec.products later))} = Group_spec.products_def l
let (gs_tally_of_is @ total) (g : Group_spec.group) (l : Group_spec.pixel list) : {r_ : unit | Group_spec.tally_of g l === (let own = Group_spec.members g l in let seen = Group_spec.knowns own in { Group_spec.m = Group_spec.size own; Group_spec.s = Group_spec.weights own; Group_spec.k = Group_spec.size seen; Group_spec.ks = Group_spec.weights seen; Group_spec.q = Group_spec.products seen })} = Group_spec.tally_of_def g l
let (gs_millionths_is @ total) (a : Bigint.t) (b : Bigint.t) : {r_ : unit | Group_spec.millionths a b === (Pixel_spec.nearest (Bigint.mul 1_000_000Z a) b)} = Group_spec.millionths_def a b
let (gs_reason_is @ total) (least : Bigint.t) (n : Bigint.t) (t : Group_spec.tally) : {r_ : unit | Group_spec.reason least n t === (if Bigint.equal n 0Z then 1
  else if Bigint.equal t.Group_spec.m 0Z then 2
  else if Bigint.equal t.Group_spec.k 0Z then 3
  else if Bigint.( < ) (Bigint.mul t.Group_spec.ks 1_000_000Z) (Bigint.mul least t.Group_spec.s) then 4
  else 0)} = Group_spec.reason_def least n t
let (gs_average_is @ total) (least : Bigint.t) (a : Bigint.t) (b : Bigint.t) (n : Bigint.t) (t : Group_spec.tally) : {r_ : unit | Group_spec.average least a b n t === (if Group_spec.reason least n t = 0 then Pixel_spec.Number (Pixel_spec.nearest (Bigint.mul t.Group_spec.q a) (Bigint.mul t.Group_spec.ks b)) else Pixel_spec.Nothing)} = Group_spec.average_def least a b n t
let (gs_area_fields_is @ total) (l : Group_spec.pixel list) (rest : Pixel_spec.field list) : {r_ : unit | Group_spec.area_fields l rest === (Pixel_spec.Number (Group_spec.size l) :: Pixel_spec.Number (Group_spec.weights l) :: Pixel_spec.Number (Group_spec.weights (Group_spec.without_class l)) :: rest)} = Group_spec.area_fields_def l rest
let (gs_group_fields_is @ total) (n : Bigint.t) (whole : Bigint.t) (t : Group_spec.tally) (rest : Pixel_spec.field list) : {r_ : unit | Group_spec.group_fields n whole t rest === (Pixel_spec.Number t.Group_spec.m :: Pixel_spec.Number t.Group_spec.s :: (if Bigint.equal n 0Z then Pixel_spec.Nothing else Pixel_spec.Number (Group_spec.millionths t.Group_spec.s whole)) :: rest)} = Group_spec.group_fields_def n whole t rest
let (gs_image_fields_is @ total) (least : Bigint.t) (a : Bigint.t) (b : Bigint.t) (n : Bigint.t) (t : Group_spec.tally) (rest : Pixel_spec.field list) : {r_ : unit | Group_spec.image_fields least a b n t rest === (Group_spec.average least a b n t :: Pixel_spec.Number (Bigint.of_int (Group_spec.reason least n t)) :: Pixel_spec.Number t.Group_spec.k :: Pixel_spec.Number t.Group_spec.ks :: (if Bigint.equal t.Group_spec.m 0Z then Pixel_spec.Nothing else Pixel_spec.Number (Group_spec.millionths t.Group_spec.ks t.Group_spec.s)) :: rest)} = Group_spec.image_fields_def least a b n t rest
(* ring_spec.ml *)
let (rs_square_is @ total) (v : Bigint.t) : {r_ : unit | Ring_spec.square v === (Bigint.mul v v)} = Ring_spec.square_def v
let (rs_distance_is @ total) (c : Ring_spec.point) (p : Ring_spec.spot) : {r_ : unit | Ring_spec.distance c p === (Bigint.add (Ring_spec.square (Bigint.mul (Bigint.sub p.Ring_spec.x c.Ring_spec.px) c.Ring_spec.kx)) (Ring_spec.square (Bigint.mul (Bigint.sub p.Ring_spec.y c.Ring_spec.py) c.Ring_spec.ky)))} = Ring_spec.distance_def c p
let (rs_circle_is @ total) (c : Ring_spec.point) (k : int) : {r_ : unit | Ring_spec.circle c k === (Ring_spec.square (Bigint.mul (Bigint.add c.Ring_spec.inner (Bigint.mul (Bigint.of_int k) c.Ring_spec.step)) 1_000_000_000Z))} = Ring_spec.circle_def c k
let (rs_in_ring_is @ total) (c : Ring_spec.point) (d : Bigint.t) (k : int) : {r_ : unit | Ring_spec.in_ring c d k === ((Bigint.( <= ) d (Ring_spec.circle c k) && Bigint.( < ) (Ring_spec.circle c (k - 1)) d) || (k = 1 && Bigint.equal c.Ring_spec.inner 0Z && Bigint.equal d 0Z))} = Ring_spec.in_ring_def c d k
let (rs_ring_from_is @ total) (c : Ring_spec.point) (d : Bigint.t) (k : int) : {r_ : unit | Ring_spec.ring_from c d k === (if 1 <= k && k <= c.Ring_spec.rings then (if Ring_spec.in_ring c d k then k else Ring_spec.ring_from c d (k + 1)) else 0)} = Ring_spec.ring_from_def c d k
let (rs_code_is @ total) (c : Ring_spec.point) (p : Ring_spec.spot) : {r_ : unit | Ring_spec.code c p === (let k = Ring_spec.ring_from c (Ring_spec.distance c p) 1 in
  if k = 0 then Pixel_spec.Number 0Z
  else if (match p.Ring_spec.class_ with None -> false | Some v -> not (Group_spec.among v c.Ring_spec.wanted)) then Pixel_spec.Number 0Z
  else if (match p.Ring_spec.height with None -> false | Some v -> (match c.Ring_spec.h with None -> false | Some h -> not (Bigint.( < ) v h))) then Pixel_spec.Number 0Z
  else if (match p.Ring_spec.class_ with None -> true | Some _ -> false) || (match p.Ring_spec.height with None -> true | Some _ -> false) || (match c.Ring_spec.h with None -> true | Some _ -> false) then Pixel_spec.Nothing
  else Pixel_spec.Number (Bigint.of_int k))} = Ring_spec.code_def c p
(* asked_spec.ml *)
let (as_there_is @ total) (v : int) : {r_ : unit | Asked_spec.there v === (if v = Pixel_spec.missing then None else Some v)} = Asked_spec.there_def v
let (as_big_is @ total) (v : int) : {r_ : unit | Asked_spec.big v === (Bigint.of_int v)} = Asked_spec.big_def v
let (as_big_there_is @ total) (v : int) : {r_ : unit | Asked_spec.big_there v === (if v = Pixel_spec.missing then None else Some (Bigint.of_int v))} = Asked_spec.big_there_def v
let (as_times_is @ total) (v : int) (w : int) : {r_ : unit | Asked_spec.times v w === (match Bigint.to_int_opt (Bigint.mul (Bigint.of_int v) (Bigint.of_int w)) with Some u -> u | None -> 0)} = Asked_spec.times_def v w
let (as_run_is @ total) (b : File_spec.file) (at : int) (n : int) : {r_ : unit | Asked_spec.run b at n === (if 0 < n then File_spec.number b at :: Asked_spec.run b (at + 1) (n - 1) else [])} = Asked_spec.run_def b at n
let (as_fits_is @ total) (v : int) (low : int) (high : int) (gaps : bool) : {r_ : unit | Asked_spec.fits v low high gaps === ((low <= v && v <= high) || (gaps && v = Pixel_spec.missing))} = Asked_spec.fits_def v low high gaps
let (as_all_fit_is @ total) (b : File_spec.file) (at : int) (n : int) (low : int) (high : int) (gaps : bool) : {r_ : unit | Asked_spec.all_fit b at n low high gaps === (if 0 < n then Asked_spec.fits (File_spec.number b (at + n - 1)) low high gaps && Asked_spec.all_fit b at (n - 1) low high gaps else true)} = Asked_spec.all_fit_def b at n low high gaps
let (as_pixels_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.pixels b === (File_spec.number b 1)} = Asked_spec.pixels_def b
let (as_groups_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.groups b === (File_spec.number b 2)} = Asked_spec.groups_def b
let (as_images_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.images b === (File_spec.number b 3)} = Asked_spec.images_def b
let (as_list_length_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Asked_spec.list_length b j === (File_spec.number b (9 + j))} = Asked_spec.list_length_def b j
let (as_list_start_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Asked_spec.list_start b j === (if 0 < j then Asked_spec.list_start b (j - 1) + (if Asked_spec.list_length b (j - 1) < 0 then 0 else Asked_spec.list_length b (j - 1)) else 9 + Asked_spec.groups b)} = Asked_spec.list_start_def b j
let (as_weights_start_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.weights_start b === (Asked_spec.list_start b (Asked_spec.groups b))} = Asked_spec.weights_start_def b
let (as_classes_start_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.classes_start b === (Asked_spec.weights_start b + Asked_spec.pixels b)} = Asked_spec.classes_start_def b
let (as_image_start_is @ total) (b : File_spec.file) (t : int) : {r_ : unit | Asked_spec.image_start b t === (Asked_spec.weights_start b + 2 * Asked_spec.pixels b + Asked_spec.times t (Asked_spec.pixels b))} = Asked_spec.image_start_def b t
let (as_group_of_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Asked_spec.group_of b j === (if Asked_spec.list_length b j = -1 then Group_spec.All else Listed (Asked_spec.run b (Asked_spec.list_start b j) (Asked_spec.list_length b j)))} = Asked_spec.group_of_def b j
let (as_pixel_at_is @ total) (b : File_spec.file) (t : int) (i : int) : {r_ : unit | Asked_spec.pixel_at b t i === ({ Group_spec.weight = Asked_spec.big (File_spec.number b (Asked_spec.weights_start b + i)); Group_spec.kind = Asked_spec.there (File_spec.number b (Asked_spec.classes_start b + i));
    Group_spec.value = (if t < 0 then None else Group_spec.kept (File_spec.number b 4) (File_spec.number b (Asked_spec.image_start b t + i)) (File_spec.number b 5)) })} = Asked_spec.pixel_at_def b t i
let (as_pixels_from_is @ total) (b : File_spec.file) (t : int) (i : int) : {r_ : unit | Asked_spec.pixels_from b t i === (if 0 <= i && i < Asked_spec.pixels b then Asked_spec.pixel_at b t i :: Asked_spec.pixels_from b t (i + 1) else [])} = Asked_spec.pixels_from_def b t i
let (as_lengths_right_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Asked_spec.lengths_right b j === (if 0 < j then (Asked_spec.list_length b (j - 1) = -1 || (1 <= Asked_spec.list_length b (j - 1) && Asked_spec.list_length b (j - 1) <= 256)) && Asked_spec.lengths_right b (j - 1) else true)} = Asked_spec.lengths_right_def b j
let (as_counts_right_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.counts_right b === (0 <= Asked_spec.pixels b && Asked_spec.pixels b <= 10_000_000 && 1 <= Asked_spec.groups b && Asked_spec.groups b <= 300 && 0 <= Asked_spec.images b && Asked_spec.images b <= 1_000 && Bigint.( <= ) (Bigint.mul (Asked_spec.big (Asked_spec.images b)) (Asked_spec.big (Asked_spec.pixels b))) 1_000_000_000Z)} = Asked_spec.counts_right_def b
let (as_limits_right_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.limits_right b === (Asked_spec.fits (File_spec.number b 4) (-10_000_000_000_000) 10_000_000_000_000 false && Asked_spec.fits (File_spec.number b 5) (-10_000_000_000_000) 10_000_000_000_000 false && File_spec.number b 4 <= File_spec.number b 5)} = Asked_spec.limits_right_def b
let (as_groups_refusal_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.groups_refusal b === (if not (Asked_spec.counts_right b) then 11
  else if File_spec.count b < 9 + Asked_spec.groups b then 2
  else if not (Asked_spec.lengths_right b (Asked_spec.groups b)) then 11
  else if File_spec.extent b <> 8 * Asked_spec.image_start b (Asked_spec.images b) then 2
  else if not (Asked_spec.all_fit b (Asked_spec.weights_start b) (Asked_spec.pixels b) 1 1_000_000_000_000 false) then 12
  else if not (Asked_spec.all_fit b (Asked_spec.classes_start b) (Asked_spec.pixels b) 0 255 true && Asked_spec.all_fit b (9 + Asked_spec.groups b) (Asked_spec.weights_start b - (9 + Asked_spec.groups b)) 0 255 false) then 13
  else if not (Asked_spec.limits_right b) then 14
  else if not (Asked_spec.all_fit b (Asked_spec.image_start b 0) (Asked_spec.times (Asked_spec.images b) (Asked_spec.pixels b)) (-10_000_000_000_000) 10_000_000_000_000 true) then 15
  else if not (Asked_spec.fits (File_spec.number b 6) 0 1_000_000 false) then 16
  else if not (Asked_spec.fits (File_spec.number b 7) 1 1_000_000_000 false && Asked_spec.fits (File_spec.number b 8) 1 1_000_000_000_000 false) then 17
  else 0)} = Asked_spec.groups_refusal_def b
let (as_images_answer_is @ total) (b : File_spec.file) (j : int) (t : int) (rest : Pixel_spec.field list) : {r_ : unit | Asked_spec.images_answer b j t rest === (if 0 <= t && t < Asked_spec.images b then
    Group_spec.image_fields (Asked_spec.big (File_spec.number b 6)) (Asked_spec.big (File_spec.number b 7)) (Asked_spec.big (File_spec.number b 8)) (Asked_spec.big (Asked_spec.pixels b)) (Group_spec.tally_of (Asked_spec.group_of b j) (Asked_spec.pixels_from b t 0)) (Asked_spec.images_answer b j (t + 1) rest)
  else rest)} = Asked_spec.images_answer_def b j t rest
let (as_groups_answer_is @ total) (b : File_spec.file) (whole : Bigint.t) (j : int) (rest : Pixel_spec.field list) : {r_ : unit | Asked_spec.groups_answer b whole j rest === (if 0 <= j && j < Asked_spec.groups b then Group_spec.group_fields (Asked_spec.big (Asked_spec.pixels b)) whole (Group_spec.tally_of (Asked_spec.group_of b j) (Asked_spec.pixels_from b (-1) 0)) (Asked_spec.groups_answer b whole (j + 1) rest) else rest)} = Asked_spec.groups_answer_def b whole j rest
let (as_all_images_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Asked_spec.all_images b j === (if 0 <= j && j < Asked_spec.groups b then Asked_spec.images_answer b j 0 (Asked_spec.all_images b (j + 1)) else [])} = Asked_spec.all_images_def b j
let (as_groups_fields_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.groups_fields b === (let l = Asked_spec.pixels_from b (-1) 0 in Group_spec.area_fields l (Asked_spec.groups_answer b (Group_spec.weights l) 0 (Asked_spec.all_images b 0)))} = Asked_spec.groups_fields_def b
let (as_asked_for_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.asked_for b === (File_spec.number b 3)} = Asked_spec.asked_for_def b
let (as_spots_start_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.spots_start b === (11 + Asked_spec.asked_for b)} = Asked_spec.spots_start_def b
let (as_point_of_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.point_of b === ({ Ring_spec.px = Asked_spec.big (File_spec.number b 4); Ring_spec.py = Asked_spec.big (File_spec.number b 5); Ring_spec.h = Asked_spec.big_there (File_spec.number b 6); Ring_spec.kx = Asked_spec.big (File_spec.number b 7); Ring_spec.ky = Asked_spec.big (File_spec.number b 8); Ring_spec.inner = Asked_spec.big (File_spec.number b 9); Ring_spec.step = Asked_spec.big (File_spec.number b 10);
    Ring_spec.rings = File_spec.number b 2; Ring_spec.wanted = Asked_spec.run b 11 (Asked_spec.asked_for b) })} = Asked_spec.point_of_def b
let (as_spot_at_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Asked_spec.spot_at b i === (let s = Asked_spec.spots_start b in let n = Asked_spec.pixels b in
  { Ring_spec.x = Asked_spec.big (File_spec.number b (s + i)); Ring_spec.y = Asked_spec.big (File_spec.number b (s + n + i)); Ring_spec.class_ = Asked_spec.there (File_spec.number b (s + 2 * n + i)); Ring_spec.height = Asked_spec.big_there (File_spec.number b (s + 3 * n + i)) })} = Asked_spec.spot_at_def b i
let (as_codes_from_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Asked_spec.codes_from b i === (if 0 <= i && i < Asked_spec.pixels b then Ring_spec.code (Asked_spec.point_of b) (Asked_spec.spot_at b i) :: Asked_spec.codes_from b (i + 1) else [])} = Asked_spec.codes_from_def b i
let (as_is_east_is @ total) (v : int) : {r_ : unit | Asked_spec.is_east v === (Asked_spec.fits v (-180_000_000_000) 180_000_000_000 false)} = Asked_spec.is_east_def v
let (as_rings_refusal_is @ total) (b : File_spec.file) : {r_ : unit | Asked_spec.rings_refusal b === (let s = Asked_spec.spots_start b in let n = Asked_spec.pixels b in
  if not (0 <= n && n <= 10_000_000 && 1 <= File_spec.number b 2 && File_spec.number b 2 <= 255 && 1 <= Asked_spec.asked_for b && Asked_spec.asked_for b <= 256) then 21
  else if File_spec.extent b <> 8 * (s + 4 * n) then 2
  else if not (Asked_spec.is_east (File_spec.number b 4) && Asked_spec.fits (File_spec.number b 5) (-60_000_000_000) 60_000_000_000 false) then 22
  else if not (Asked_spec.fits (File_spec.number b 7) 1 112_000_000 false && Asked_spec.fits (File_spec.number b 8) 1 112_000_000 false) then 23
  else if not (Asked_spec.fits (File_spec.number b 9) 0 10_000_000 false && Asked_spec.fits (File_spec.number b 10) 1 10_000_000 false) then 24
  else if not (Asked_spec.all_fit b s n (-180_000_000_000) 180_000_000_000 false && Asked_spec.all_fit b (s + n) n (-60_000_000_000) 60_000_000_000 false) then 25
  else if not (Asked_spec.all_fit b (s + 2 * n) n 0 255 true && Asked_spec.all_fit b 11 (Asked_spec.asked_for b) 0 255 false) then 26
  else if not (Asked_spec.fits (File_spec.number b 6) (-100_000) 1_000_000 true && Asked_spec.all_fit b (s + 3 * n) n (-100_000) 1_000_000 true) then 27
  else 0)} = Asked_spec.rings_refusal_def b
(* made_spec.ml *)
let (mas_maps_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.maps b === (File_spec.number b 1)} = Made_spec.maps_def b
let (mas_inner_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.inner b === (File_spec.Cut (b, 4, File_spec.count b - 4))} = Made_spec.inner_def b
let (mas_maps_start_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.maps_start b === (let q = Made_spec.inner b in Asked_spec.weights_start q + Asked_spec.pixels q)} = Made_spec.maps_start_def b
let (mas_names_start_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.names_start b === (let q = Made_spec.inner b in Made_spec.maps_start b + Asked_spec.times (Made_spec.maps b) (Asked_spec.pixels q) + Asked_spec.times (Asked_spec.images q) (Asked_spec.pixels q))} = Made_spec.names_start_def b
let (mas_with_map_is @ total) (b : File_spec.file) (c : int) : {r_ : unit | Made_spec.with_map b c === (let q = Made_spec.inner b in let n = Asked_spec.pixels q in let s = Made_spec.maps_start b in
  File_spec.Joined (File_spec.Cut (q, 0, s), File_spec.Joined (File_spec.Cut (q, s + Asked_spec.times c n, n), File_spec.Cut (q, s + Asked_spec.times (Made_spec.maps b) n, Asked_spec.times (Asked_spec.images q) n))))} = Made_spec.with_map_def b c
let (mas_map_of_is @ total) (b : File_spec.file) (t : int) : {r_ : unit | Made_spec.map_of b t === (File_spec.number (Made_spec.inner b) (Made_spec.names_start b + t) - 1)} = Made_spec.map_of_def b t
let (mas_series_refusal_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.series_refusal b === (let q = Made_spec.inner b in let n = Asked_spec.pixels q in let c = Made_spec.maps b in
  if not (Asked_spec.counts_right q && 1 <= c && c <= 1_000 && Bigint.( <= ) (Bigint.mul (Asked_spec.big c) (Asked_spec.big n)) 1_000_000_000Z) then 11
  else if File_spec.count q < 9 + Asked_spec.groups q then 2
  else if not (Asked_spec.lengths_right q (Asked_spec.groups q)) then 11
  else if File_spec.extent b <> 8 * (4 + Made_spec.names_start b + Asked_spec.images q) then 2
  else begin
    let why = Asked_spec.groups_refusal (Made_spec.with_map b 0) in
    if why = 12 then 12
    else if not (Asked_spec.all_fit q (Made_spec.maps_start b) (Asked_spec.times c n) 0 255 true) then 13
    else if why <> 0 then why
    else if not (Asked_spec.all_fit q (Made_spec.names_start b) (Asked_spec.images q) 1 c false) then 18
    else if not (Asked_spec.fits (File_spec.number b 2) 1 1_000_000_000 false && Asked_spec.fits (File_spec.number b 3) 1 1_000_000_000_000 false) then 19
    else 0 end)} = Made_spec.series_refusal_def b
let (mas_in_unit_is @ total) (b : File_spec.file) (s : Bigint.t) : {r_ : unit | Made_spec.in_unit b s === (Pixel_spec.nearest (Bigint.mul s (Asked_spec.big (File_spec.number b 2))) (Asked_spec.big (File_spec.number b 3)))} = Made_spec.in_unit_def b s
let (mas_map_groups_is @ total) (b : File_spec.file) (p : File_spec.file) (j : int) (rest : Pixel_spec.field list) : {r_ : unit | Made_spec.map_groups b p j rest === (if 0 <= j && j < Asked_spec.groups p then begin
    let l = Asked_spec.pixels_from p (-1) 0 in let t = Group_spec.tally_of (Asked_spec.group_of p j) l in
    Group_spec.group_fields (Asked_spec.big (Asked_spec.pixels p)) (Group_spec.weights l) t (Pixel_spec.Number (Made_spec.in_unit b t.Group_spec.s) :: Made_spec.map_groups b p (j + 1) rest) end
  else rest)} = Made_spec.map_groups_def b p j rest
let (mas_all_maps_is @ total) (b : File_spec.file) (c : int) (rest : Pixel_spec.field list) : {r_ : unit | Made_spec.all_maps b c rest === (if 0 <= c && c < Made_spec.maps b then begin
    let p = Made_spec.with_map b c in Pixel_spec.Number (Group_spec.weights (Group_spec.without_class (Asked_spec.pixels_from p (-1) 0))) :: Made_spec.map_groups b p 0 (Made_spec.all_maps b (c + 1) rest) end
  else rest)} = Made_spec.all_maps_def b c rest
let (mas_image_groups_is @ total) (p : File_spec.file) (t : int) (j : int) (rest : Pixel_spec.field list) : {r_ : unit | Made_spec.image_groups p t j rest === (if 0 <= j && j < Asked_spec.groups p then
    Group_spec.image_fields (Asked_spec.big (File_spec.number p 6)) (Asked_spec.big (File_spec.number p 7)) (Asked_spec.big (File_spec.number p 8)) (Asked_spec.big (Asked_spec.pixels p)) (Group_spec.tally_of (Asked_spec.group_of p j) (Asked_spec.pixels_from p t 0)) (Made_spec.image_groups p t (j + 1) rest)
  else rest)} = Made_spec.image_groups_def p t j rest
let (mas_series_is @ total) (b : File_spec.file) (t : int) : {r_ : unit | Made_spec.series b t === (if 0 <= t && t < Asked_spec.images (Made_spec.inner b) then Made_spec.image_groups (Made_spec.with_map b (Made_spec.map_of b t)) t 0 (Made_spec.series b (t + 1)) else [])} = Made_spec.series_def b t
let (mas_series_fields_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.series_fields b === (let l = Asked_spec.pixels_from (Made_spec.with_map b 0) (-1) 0 in Pixel_spec.Number (Group_spec.size l) :: Pixel_spec.Number (Group_spec.weights l) :: Made_spec.all_maps b 0 (Made_spec.series b 0))} = Made_spec.series_fields_def b
let (mas_ring_long_is @ total) (a : File_spec.file) : {r_ : unit | Made_spec.ring_long a === (if 0 <= Asked_spec.pixels a && Asked_spec.pixels a <= 10_000_000 && 1 <= Asked_spec.asked_for a && Asked_spec.asked_for a <= 256 then Asked_spec.spots_start a + 4 * Asked_spec.pixels a else 11)} = Made_spec.ring_long_def a
let (mas_ring_row_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.ring_row b === (File_spec.Cut (b, 1, Made_spec.ring_long (File_spec.Cut (b, 1, File_spec.count b - 1))))} = Made_spec.ring_row_def b
let (mas_behind_rings_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.behind_rings b === (let m = 1 + File_spec.count (Made_spec.ring_row b) in File_spec.Cut (b, m, File_spec.count b - m))} = Made_spec.behind_rings_def b
let (mas_as_class_is @ total) (f : Pixel_spec.field) : {r_ : unit | Made_spec.as_class f === (match f with Pixel_spec.Number v -> (match Bigint.to_int_opt v with Some c -> c | None -> Pixel_spec.missing) | _ -> Pixel_spec.missing)} = Made_spec.as_class_def f
let (mas_as_classes_is @ total) (l : Pixel_spec.field list) : {r_ : unit | Made_spec.as_classes l === (match l with [] -> [] | f :: later -> Made_spec.as_class f :: Made_spec.as_classes later)} = Made_spec.as_classes_def l
let (mas_with_codes_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.with_codes b === (let q = Made_spec.behind_rings b in let s = Asked_spec.weights_start q + Asked_spec.pixels q in
  File_spec.Joined (File_spec.Cut (q, 0, s), File_spec.Joined (File_spec.Given (Made_spec.as_classes (Asked_spec.codes_from (Made_spec.ring_row b) 0)), File_spec.Cut (q, s, Asked_spec.times (Asked_spec.images q) (Asked_spec.pixels q)))))} = Made_spec.with_codes_def b
let (mas_both_refusal_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.both_refusal b === (let r = Made_spec.ring_row b in let q = Made_spec.behind_rings b in let why = Asked_spec.rings_refusal r in
  if why = 21 then 21
  else if File_spec.count b < 1 + File_spec.count r + 9 || File_spec.number q 0 <> 1 then 2
  else if why <> 0 then why
  else if not (Asked_spec.counts_right q) then 11
  else if File_spec.count q < 9 + Asked_spec.groups q then 2
  else if not (Asked_spec.lengths_right q (Asked_spec.groups q)) then 11
  else if Asked_spec.pixels q <> Asked_spec.pixels r || File_spec.extent b <> 8 * (1 + File_spec.count r + Asked_spec.weights_start q + Asked_spec.pixels q + Asked_spec.times (Asked_spec.images q) (Asked_spec.pixels q)) then 2
  else Asked_spec.groups_refusal (Made_spec.with_codes b))} = Made_spec.both_refusal_def b
let (mas_asks_is @ total) (b : File_spec.file) (kind : int) (least : int) : {r_ : unit | Made_spec.asks b kind least === (File_spec.number b 0 = kind && least <= File_spec.count b)} = Made_spec.asks_def b kind least
let (mas_refusal_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.refusal b === (if Made_spec.asks b 1 9 then Asked_spec.groups_refusal b
  else if Made_spec.asks b 2 11 then Asked_spec.rings_refusal b
  else if Made_spec.asks b 3 13 && File_spec.number b 4 = 1 then Made_spec.series_refusal b
  else if Made_spec.asks b 4 12 && File_spec.number b 1 = 2 then Made_spec.both_refusal b
  else 1)} = Made_spec.refusal_def b
let (mas_fields_is @ total) (b : File_spec.file) : {r_ : unit | Made_spec.fields b === (let why = Made_spec.refusal b in
  if why <> 0 then [ Pixel_spec.Number (Bigint.of_int why) ]
  else Pixel_spec.Number 0Z :: (if File_spec.number b 0 = 1 then Asked_spec.groups_fields b else if File_spec.number b 0 = 2 then Asked_spec.codes_from b 0 else if File_spec.number b 0 = 3 then Made_spec.series_fields b else Asked_spec.groups_fields (Made_spec.with_codes b)))} = Made_spec.fields_def b
(* answer_spec.ml *)
let (as_last_digit_is @ total) (v : Bigint.t) : {r_ : unit | Answer_spec.last_digit v === (48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0))} = Answer_spec.last_digit_def v
let (as_digits_is @ total) (v : Bigint.t) (rest : int list) : {r_ : unit | Answer_spec.digits v rest === (if Bigint.( < ) v 10Z then Answer_spec.last_digit v :: rest else Answer_spec.digits (Bigint.div v 10Z) (Answer_spec.last_digit v :: rest))} = Answer_spec.digits_def v rest
let (as_written_is @ total) (v : Bigint.t) (rest : int list) : {r_ : unit | Answer_spec.written v rest === (if Bigint.( < ) v 0Z then 45 :: Answer_spec.digits (Bigint.neg v) rest else Answer_spec.digits v rest)} = Answer_spec.written_def v rest
let (as_append_is @ total) (a : int list) (rest : int list) : {r_ : unit | Answer_spec.append a rest === (match a with [] -> rest | c :: later -> c :: Answer_spec.append later rest)} = Answer_spec.append_def a rest
let (as_field_text_is @ total) (f : Pixel_spec.field) (rest : int list) : {r_ : unit | Answer_spec.field_text f rest === (match f with
  | Pixel_spec.Number v -> Answer_spec.written v (10 :: rest)
  | Pixel_spec.Nothing -> 45 :: 10 :: rest
  | Word w -> Answer_spec.append w (10 :: rest)
  | Pixel_spec.Pair (v, w) -> Answer_spec.written v (32 :: Answer_spec.written w (10 :: rest)))} = Answer_spec.field_text_def f rest
let (as_lines_is @ total) (l : Pixel_spec.field list) : {r_ : unit | Answer_spec.lines l === (match l with [] -> [] | f :: later -> Answer_spec.field_text f (Answer_spec.lines later))} = Answer_spec.lines_def l
let (as_output_is @ total) (b : Number_spec.bytes) : {r_ : unit | Answer_spec.output b === (Answer_spec.lines (Made_spec.fields (File_spec.Stored b)))} = Answer_spec.output_def b
(* plain.ml *)
let (p_longer_is @ total) (v : Bigint.t) (low : int) : {r_ : unit | Plain.longer v low === (Bigint.add (Bigint.mul 256Z v) (Bigint.of_int low))} = Plain.longer_def v low
let (p_stored_is @ total) (b : Number_spec.bytes) (k : int) : {r_ : unit | Plain.stored b k === (let i = 8 * k in let at = Number_spec.at b in let top = at (i + 7) in
  Plain.longer (Plain.longer (Plain.longer (Plain.longer (Plain.longer (Plain.longer (Plain.longer (Bigint.of_int (if top <= 127 then top else top - 256)) (at (i + 6))) (at (i + 5))) (at (i + 4))) (at (i + 3))) (at (i + 2))) (at (i + 1))) (at i))} = Plain.stored_def b k
let (p_whole_is @ total) (f : File_spec.file) (k : int) : {r_ : unit | Plain.whole f k === (if k < 0 || File_spec.count f <= k then 0Z
  else match f with
    | File_spec.Given l -> Bigint.of_int (File_spec.nth l k)
    | File_spec.Joined (g, h) -> if File_spec.count g <= k then Plain.whole h (k - File_spec.count g) else Plain.whole g k
    | File_spec.Cut (g, from, _) -> Plain.whole g (from + k)
    | File_spec.Stored b -> Plain.stored b k)} = Plain.whole_def f k
let (p_as_int_is @ total) (v : Bigint.t) : {r_ : unit | Plain.as_int v === (match Bigint.to_int_opt v with Some n -> n | None -> 0)} = Plain.as_int_def v
let (p_stretch_is @ total) (v : int) (w : int) : {r_ : unit | Plain.stretch v w === (Plain.as_int (Bigint.mul (Bigint.of_int v) (Bigint.of_int w)))} = Plain.stretch_def v w
let (p_no_value_is @ total) (u : unit) : {r_ : unit | Plain.no_value u === (-1_000_000_000_000_000_000Z)} = Plain.no_value_def u
let (p_is_gone_is @ total) (v : Bigint.t) : {r_ : unit | Plain.is_gone v === (Bigint.equal v (Plain.no_value ()))} = Plain.is_gone_def v
let (p_outside_is @ total) (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) : {r_ : unit | Plain.outside low v high === (Bigint.( < ) v low || Bigint.( < ) high v)} = Plain.outside_def low v high
let (p_some_outside_is @ total) (b : File_spec.file) (at : int) (n : int) (low : Bigint.t) (high : Bigint.t) : {r_ : unit | Plain.some_outside b at n low high === (0 < n && (Plain.outside low (Plain.whole b (at + n - 1)) high || Plain.some_outside b at (n - 1) low high))} = Plain.some_outside_def b at n low high
let (p_some_strange_is @ total) (b : File_spec.file) (at : int) (n : int) (low : Bigint.t) (high : Bigint.t) : {r_ : unit | Plain.some_strange b at n low high === (0 < n && ((Plain.outside low (Plain.whole b (at + n - 1)) high && not (Plain.is_gone (Plain.whole b (at + n - 1)))) || Plain.some_strange b at (n - 1) low high))} = Plain.some_strange_def b at n low high
let (p_is_nearest_is @ total) (a : Bigint.t) (d : Bigint.t) (v : Bigint.t) : {r_ : unit | Plain.is_nearest a d v === (let twice = Bigint.mul 2Z (Bigint.mul d v) in Bigint.( <= ) twice (Bigint.add (Bigint.mul 2Z a) d) && Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) d) (Bigint.add twice (Bigint.mul 2Z d)))} = Plain.is_nearest_def a d v
let (p_rounded_is @ total) (f : Pixel_spec.field) (a : Bigint.t) (d : Bigint.t) : {r_ : unit | Plain.rounded f a d === (match f with Pixel_spec.Number v -> Plain.is_nearest a d v | _ -> false)} = Plain.rounded_def f a d
let (p_is_nothing_is @ total) (f : Pixel_spec.field) : {r_ : unit | Plain.is_nothing f === (match f with Pixel_spec.Nothing -> true | _ -> false)} = Plain.is_nothing_def f
let (p_is_number_is @ total) (f : Pixel_spec.field) (v : Bigint.t) : {r_ : unit | Plain.is_number f v === (match f with Pixel_spec.Number w -> Bigint.equal w v | _ -> false)} = Plain.is_number_def f v
(* plain_groups.ml *)
let (pg_many_is @ total) (b : File_spec.file) : {r_ : unit | Plain_groups.many b === (Plain.as_int (Plain.whole b 1))} = Plain_groups.many_def b
let (pg_sorts_is @ total) (b : File_spec.file) : {r_ : unit | Plain_groups.sorts b === (Plain.as_int (Plain.whole b 2))} = Plain_groups.sorts_def b
let (pg_dates_is @ total) (b : File_spec.file) : {r_ : unit | Plain_groups.dates b === (Plain.as_int (Plain.whole b 3))} = Plain_groups.dates_def b
let (pg_value_at_is @ total) (b : File_spec.file) (t : int) (i : int) : {r_ : unit | Plain_groups.value_at b t i === (Plain.whole b (File_spec.count b - Plain.stretch (Plain_groups.dates b - t) (Plain_groups.many b) + i))} = Plain_groups.value_at_def b t i
let (pg_class_at_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_groups.class_at b i === (Plain.whole b (File_spec.count b - Plain.stretch (Plain_groups.dates b + 1) (Plain_groups.many b) + i))} = Plain_groups.class_at_def b i
let (pg_weight_at_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_groups.weight_at b i === (Plain.whole b (File_spec.count b - Plain.stretch (Plain_groups.dates b + 2) (Plain_groups.many b) + i))} = Plain_groups.weight_at_def b i
let (pg_is_all_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Plain_groups.is_all b j === (Bigint.equal (Plain.whole b (9 + j)) (-1Z))} = Plain_groups.is_all_def b j
let (pg_entries_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Plain_groups.entries b j === (if Plain_groups.is_all b j then 0Z else Plain.whole b (9 + j))} = Plain_groups.entries_def b j
let (pg_entries_behind_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Plain_groups.entries_behind b j === (if 0 <= j && j < Plain_groups.sorts b then Bigint.add (Plain_groups.entries b j) (Plain_groups.entries_behind b (j + 1)) else 0Z)} = Plain_groups.entries_behind_def b j
let (pg_entry_at_is @ total) (b : File_spec.file) (j : int) (e : int) : {r_ : unit | Plain_groups.entry_at b j e === (Plain.whole b (File_spec.count b - Plain.stretch (Plain_groups.dates b + 2) (Plain_groups.many b) - Plain.as_int (Plain_groups.entries_behind b j) + e))} = Plain_groups.entry_at_def b j e
let (pg_has_entry_is @ total) (b : File_spec.file) (j : int) (c : Bigint.t) (e : int) : {r_ : unit | Plain_groups.has_entry b j c e === (0 < e && (Bigint.equal (Plain_groups.entry_at b j (e - 1)) c || Plain_groups.has_entry b j c (e - 1)))} = Plain_groups.has_entry_def b j c e
let (pg_belongs_is @ total) (b : File_spec.file) (j : int) (i : int) : {r_ : unit | Plain_groups.belongs b j i === (Plain_groups.is_all b j || (not (Plain.is_gone (Plain_groups.class_at b i)) && Plain_groups.has_entry b j (Plain_groups.class_at b i) (Plain.as_int (Plain_groups.entries b j))))} = Plain_groups.belongs_def b j i
let (pg_is_heard_is @ total) (b : File_spec.file) (t : int) (i : int) : {r_ : unit | Plain_groups.is_heard b t i === (not (Plain.is_gone (Plain_groups.value_at b t i)) && not (Plain.outside (Plain.whole b 4) (Plain_groups.value_at b t i) (Plain.whole b 5)))} = Plain_groups.is_heard_def b t i
let (pg_adds_is @ total) (b : File_spec.file) (j : int) (t : int) (w : Plain_groups.account) (i : int) : {r_ : unit | Plain_groups.adds b j t w i === (if not (Plain_groups.belongs b j i) then 0Z
  else match w with
    | Plain_groups.Heads -> 1Z
    | Load -> Plain_groups.weight_at b i
    | Plain_groups.Heard -> if Plain_groups.is_heard b t i then 1Z else 0Z
    | Heard_load -> if Plain_groups.is_heard b t i then Plain_groups.weight_at b i else 0Z
    | Plain_groups.Worth -> if Plain_groups.is_heard b t i then Bigint.mul (Plain_groups.value_at b t i) (Plain_groups.weight_at b i) else 0Z)} = Plain_groups.adds_def b j t w i
let (pg_account_is @ total) (b : File_spec.file) (j : int) (t : int) (w : Plain_groups.account) (i : int) : {r_ : unit | Plain_groups.account b j t w i === (if 0 < i then Bigint.add (Plain_groups.account b j t w (i - 1)) (Plain_groups.adds b j t w (i - 1)) else 0Z)} = Plain_groups.account_def b j t w i
let (pg_closed_is @ total) (b : File_spec.file) (j : int) (t : int) (w : Plain_groups.account) : {r_ : unit | Plain_groups.closed b j t w === (Plain_groups.account b j t w (Plain_groups.many b))} = Plain_groups.closed_def b j t w
let (pg_area_of_is @ total) (b : File_spec.file) (only_open : bool) (i : int) : {r_ : unit | Plain_groups.area_of b only_open i === (if 0 < i then Bigint.add (Plain_groups.area_of b only_open (i - 1)) (if only_open && not (Plain.is_gone (Plain_groups.class_at b (i - 1))) then 0Z else Plain_groups.weight_at b (i - 1)) else 0Z)} = Plain_groups.area_of_def b only_open i
let (pg_reason_says_is @ total) (n : Bigint.t) (m : Bigint.t) (s : Bigint.t) (k : Bigint.t) (ks : Bigint.t) (least : Bigint.t) (r : Bigint.t) : {r_ : unit | Plain_groups.reason_says n m s k ks least r === (let little = Bigint.( < ) (Bigint.mul 1_000_000Z ks) (Bigint.mul s least) in let some = Bigint.( < ) 0Z k in
  if Bigint.equal r 0Z then some && not little
  else if Bigint.equal r 4Z then some && little
  else if Bigint.equal r 3Z then Bigint.( < ) 0Z m && not some
  else if Bigint.equal r 2Z then Bigint.( < ) 0Z n && Bigint.equal m 0Z
  else Bigint.equal r 1Z && Bigint.equal n 0Z)} = Plain_groups.reason_says_def n m s k ks least r
let (pg_share_says_is @ total) (none : bool) (part : Bigint.t) (all : Bigint.t) (f : Pixel_spec.field) : {r_ : unit | Plain_groups.share_says none part all f === (if none then Plain.is_nothing f else Plain.rounded f (Bigint.mul part 1_000_000Z) all)} = Plain_groups.share_says_def none part all f
let (pg_group_says_is @ total) (b : File_spec.file) (j : int) (m : Pixel_spec.field) (s : Pixel_spec.field) (share : Pixel_spec.field) : {r_ : unit | Plain_groups.group_says b j m s share === (Plain.is_number m (Plain_groups.closed b j 0 Plain_groups.Heads) && Plain.is_number s (Plain_groups.closed b j 0 Load) && Plain_groups.share_says (Plain_groups.many b = 0) (Plain_groups.closed b j 0 Load) (Plain_groups.area_of b false (Plain_groups.many b)) share)} = Plain_groups.group_says_def b j m s share
let (pg_image_says_is @ total) (b : File_spec.file) (j : int) (t : int) (mean : Pixel_spec.field) (why : Pixel_spec.field) (k : Pixel_spec.field) (ks : Pixel_spec.field) (share : Pixel_spec.field) : {r_ : unit | Plain_groups.image_says b j t mean why k ks share === (let c = Plain_groups.closed b j t in
  (match why with
   | Pixel_spec.Number r ->
     Plain_groups.reason_says (Plain.whole b 1) (c Plain_groups.Heads) (c Load) (c Plain_groups.Heard) (c Heard_load) (Plain.whole b 6) r
     && (if Bigint.equal r 0Z then Plain.rounded mean (Bigint.mul (Plain.whole b 7) (c Plain_groups.Worth)) (Bigint.mul (Plain.whole b 8) (c Heard_load)) else Plain.is_nothing mean)
   | _ -> false)
  && Plain.is_number k (c Plain_groups.Heard) && Plain.is_number ks (c Heard_load) && Plain_groups.share_says (Bigint.equal (c Plain_groups.Heads) 0Z) (c Heard_load) (c Load) share)} = Plain_groups.image_says_def b j t mean why k ks share
let (pg_images_say_is @ total) (b : File_spec.file) (j : int) (t : int) (a : Pixel_spec.field list) : {r_ : unit | Plain_groups.images_say b j t a === (if 0 <= t && t < Plain_groups.dates b then
    (match a with mean :: why :: k :: ks :: share :: rest -> if Plain_groups.image_says b j t mean why k ks share then Plain_groups.images_say b j (t + 1) rest else None | _ -> None)
  else Some a)} = Plain_groups.images_say_def b j t a
let (pg_all_images_say_is @ total) (b : File_spec.file) (j : int) (a : Pixel_spec.field list) : {r_ : unit | Plain_groups.all_images_say b j a === (if 0 <= j && j < Plain_groups.sorts b then (match Plain_groups.images_say b j 0 a with None -> false | Some rest -> Plain_groups.all_images_say b (j + 1) rest) else (match a with [] -> true | _ -> false))} = Plain_groups.all_images_say_def b j a
let (pg_groups_say_is @ total) (b : File_spec.file) (j : int) (a : Pixel_spec.field list) : {r_ : unit | Plain_groups.groups_say b j a === (if 0 <= j && j < Plain_groups.sorts b then (match a with m :: s :: share :: rest -> Plain_groups.group_says b j m s share && Plain_groups.groups_say b (j + 1) rest | _ -> false) else Plain_groups.all_images_say b 0 a)} = Plain_groups.groups_say_def b j a
let (pg_figures_say_is @ total) (b : File_spec.file) (a : Pixel_spec.field list) : {r_ : unit | Plain_groups.figures_say b a === (match a with
  | n :: all :: open_ :: rest -> Plain.is_number n (Plain.whole b 1) && Plain.is_number all (Plain_groups.area_of b false (Plain_groups.many b)) && Plain.is_number open_ (Plain_groups.area_of b true (Plain_groups.many b)) && Plain_groups.groups_say b 0 rest
  | _ -> false)} = Plain_groups.figures_say_def b a
let (pg_wrong_count_is @ total) (b : File_spec.file) : {r_ : unit | Plain_groups.wrong_count b === (Plain.outside 0Z (Plain.whole b 1) 10_000_000Z || Plain.outside 1Z (Plain.whole b 2) 300Z || Plain.outside 0Z (Plain.whole b 3) 1_000Z || Bigint.( < ) 1_000_000_000Z (Bigint.mul (Plain.whole b 3) (Plain.whole b 1)))} = Plain_groups.wrong_count_def b
let (pg_wrong_list_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Plain_groups.wrong_list b j === (0 < j && ((not (Plain_groups.is_all b (j - 1)) && Plain.outside 1Z (Plain.whole b (9 + j - 1)) 256Z) || Plain_groups.wrong_list b (j - 1)))} = Plain_groups.wrong_list_def b j
let (pg_needed_is @ total) (b : File_spec.file) : {r_ : unit | Plain_groups.needed b === (Bigint.add (Bigint.add 9Z (Plain.whole b 2)) (Bigint.add (Plain_groups.entries_behind b 0) (Bigint.mul (Bigint.add 2Z (Plain.whole b 3)) (Plain.whole b 1))))} = Plain_groups.needed_def b
let (pg_groups_reason_is @ total) (b : File_spec.file) : {r_ : unit | Plain_groups.groups_reason b === (let n = Plain_groups.many b in let images = Plain.stretch (Plain_groups.dates b) n in let limit = 10_000_000_000_000Z in let least_ = -10_000_000_000_000Z in
  if Plain_groups.wrong_count b then 11Z
  else if File_spec.count b < 9 + Plain_groups.sorts b then 2Z
  else if Plain_groups.wrong_list b (Plain_groups.sorts b) then 11Z
  else if not (Bigint.equal (Bigint.of_int (File_spec.extent b)) (Bigint.mul 8Z (Plain_groups.needed b))) then 2Z
  else if Plain.some_outside b (File_spec.count b - images - 2 * n) n 1Z 1_000_000_000_000Z then 12Z
  else if Plain.some_strange b (File_spec.count b - images - n) n 0Z 255Z || Plain.some_outside b (9 + Plain_groups.sorts b) (Plain.as_int (Plain_groups.entries_behind b 0)) 0Z 255Z then 13Z
  else if Plain.outside least_ (Plain.whole b 4) limit || Plain.outside least_ (Plain.whole b 5) limit || Bigint.( < ) (Plain.whole b 5) (Plain.whole b 4) then 14Z
  else if Plain.some_strange b (File_spec.count b - images) images least_ limit then 15Z
  else if Plain.outside 0Z (Plain.whole b 6) 1_000_000Z then 16Z
  else if Plain.outside 1Z (Plain.whole b 7) 1_000_000_000Z || Plain.outside 1Z (Plain.whole b 8) 1_000_000_000_000Z then 17Z
  else 0Z)} = Plain_groups.groups_reason_def b
(* plain_rings.ml *)
let (pr_many_is @ total) (b : File_spec.file) : {r_ : unit | Plain_rings.many b === (Plain.as_int (Plain.whole b 1))} = Plain_rings.many_def b
let (pr_last_ring_is @ total) (b : File_spec.file) : {r_ : unit | Plain_rings.last_ring b === (Plain.as_int (Plain.whole b 2))} = Plain_rings.last_ring_def b
let (pr_wishes_is @ total) (b : File_spec.file) : {r_ : unit | Plain_rings.wishes b === (Plain.as_int (Plain.whole b 3))} = Plain_rings.wishes_def b
let (pr_height_at_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.height_at b i === (Plain.whole b (File_spec.count b - Plain_rings.many b + i))} = Plain_rings.height_at_def b i
let (pr_class_at_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.class_at b i === (Plain.whole b (File_spec.count b - 2 * Plain_rings.many b + i))} = Plain_rings.class_at_def b i
let (pr_y_at_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.y_at b i === (Plain.whole b (File_spec.count b - 3 * Plain_rings.many b + i))} = Plain_rings.y_at_def b i
let (pr_x_at_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.x_at b i === (Plain.whole b (File_spec.count b - 4 * Plain_rings.many b + i))} = Plain_rings.x_at_def b i
let (pr_east_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.east b i === (Bigint.mul (Plain.whole b 7) (Bigint.sub (Plain_rings.x_at b i) (Plain.whole b 4)))} = Plain_rings.east_def b i
let (pr_north_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.north b i === (Bigint.mul (Plain.whole b 8) (Bigint.sub (Plain_rings.y_at b i) (Plain.whole b 5)))} = Plain_rings.north_def b i
let (pr_radius_is @ total) (b : File_spec.file) (j : int) : {r_ : unit | Plain_rings.radius b j === (Bigint.mul 1_000_000_000Z (Bigint.add (Plain.whole b 9) (Bigint.mul (Plain.whole b 10) (Bigint.of_int j))))} = Plain_rings.radius_def b j
let (pr_is_beyond_is @ total) (b : File_spec.file) (i : int) (j : int) : {r_ : unit | Plain_rings.is_beyond b i j === (Bigint.( < ) (Bigint.mul (Bigint.sub (Plain_rings.radius b j) (Plain_rings.east b i)) (Bigint.add (Plain_rings.radius b j) (Plain_rings.east b i))) (Bigint.mul (Plain_rings.north b i) (Plain_rings.north b i)))} = Plain_rings.is_beyond_def b i j
let (pr_passed_is @ total) (b : File_spec.file) (i : int) (n : int) : {r_ : unit | Plain_rings.passed b i n === (if 0 < n then Plain_rings.passed b i (n - 1) + (if Plain_rings.is_beyond b i (n - 1) then 1 else 0) else 0)} = Plain_rings.passed_def b i n
let (pr_is_the_point_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.is_the_point b i === (Bigint.equal (Plain_rings.x_at b i) (Plain.whole b 4) && Bigint.equal (Plain_rings.y_at b i) (Plain.whole b 5))} = Plain_rings.is_the_point_def b i
let (pr_ring_number_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.ring_number b i === (let k = Plain_rings.passed b i (Plain_rings.last_ring b + 1) in if Plain_rings.last_ring b < k then 0 else if k = 0 && Bigint.equal (Plain.whole b 9) 0Z && Plain_rings.is_the_point b i then 1 else k)} = Plain_rings.ring_number_def b i
let (pr_is_wish_is @ total) (b : File_spec.file) (c : Bigint.t) (e : int) : {r_ : unit | Plain_rings.is_wish b c e === (0 < e && (Bigint.equal (Plain.whole b (11 + e - 1)) c || Plain_rings.is_wish b c (e - 1)))} = Plain_rings.is_wish_def b c e
let (pr_class_mark_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.class_mark b i === (if Plain.is_gone (Plain_rings.class_at b i) then 1 else if Plain_rings.is_wish b (Plain_rings.class_at b i) (Plain_rings.wishes b) then 2 else 0)} = Plain_rings.class_mark_def b i
let (pr_height_mark_is @ total) (b : File_spec.file) (i : int) : {r_ : unit | Plain_rings.height_mark b i === (if Plain.is_gone (Plain_rings.height_at b i) || Plain.is_gone (Plain.whole b 6) then 1 else if Bigint.( < ) (Plain_rings.height_at b i) (Plain.whole b 6) then 2 else 0)} = Plain_rings.height_mark_def b i
let (pr_lesser_is @ total) (v : int) (w : int) : {r_ : unit | Plain_rings.lesser v w === (if w < v then w else v)} = Plain_rings.lesser_def v w
let (pr_code_says_is @ total) (b : File_spec.file) (i : int) (f : Pixel_spec.field) : {r_ : unit | Plain_rings.code_says b i f === (let k = Plain_rings.ring_number b i in
  match Plain_rings.lesser (if k = 0 then 0 else 2) (Plain_rings.lesser (Plain_rings.class_mark b i) (Plain_rings.height_mark b i)) with 0 -> Plain.is_number f 0Z | 1 -> Plain.is_nothing f | _ -> Plain.is_number f (Bigint.of_int k))} = Plain_rings.code_says_def b i f
let (pr_codes_say_is @ total) (b : File_spec.file) (i : int) (a : Pixel_spec.field list) : {r_ : unit | Plain_rings.codes_say b i a === (if 0 <= i && i < Plain_rings.many b then (match a with [] -> false | f :: rest -> Plain_rings.code_says b i f && Plain_rings.codes_say b (i + 1) rest) else (match a with [] -> true | _ -> false))} = Plain_rings.codes_say_def b i a
let (pr_rings_reason_is @ total) (b : File_spec.file) : {r_ : unit | Plain_rings.rings_reason b === (let n = Plain_rings.many b in let east_ = 180_000_000_000Z in let west_ = -180_000_000_000Z in let north_ = 60_000_000_000Z in let south_ = -60_000_000_000Z in
  if Plain.outside 0Z (Plain.whole b 1) 10_000_000Z || Plain.outside 1Z (Plain.whole b 2) 255Z || Plain.outside 1Z (Plain.whole b 3) 256Z then 21Z
  else if not (Bigint.equal (Bigint.of_int (File_spec.extent b)) (Bigint.mul 8Z (Bigint.add (Bigint.add 11Z (Plain.whole b 3)) (Bigint.mul 4Z (Plain.whole b 1))))) then 2Z
  else if Plain.outside west_ (Plain.whole b 4) east_ || Plain.outside south_ (Plain.whole b 5) north_ then 22Z
  else if Plain.outside 1Z (Plain.whole b 7) 112_000_000Z || Plain.outside 1Z (Plain.whole b 8) 112_000_000Z then 23Z
  else if Plain.outside 0Z (Plain.whole b 9) 10_000_000Z || Plain.outside 1Z (Plain.whole b 10) 10_000_000Z then 24Z
  else if Plain.some_outside b (File_spec.count b - 4 * n) n west_ east_ || Plain.some_outside b (File_spec.count b - 3 * n) n south_ north_ then 25Z
  else if Plain.some_strange b (File_spec.count b - 2 * n) n 0Z 255Z || Plain.some_outside b 11 (Plain_rings.wishes b) 0Z 255Z then 26Z
  else if (Plain.outside (-100_000Z) (Plain.whole b 6) 1_000_000Z && not (Plain.is_gone (Plain.whole b 6))) || Plain.some_strange b (File_spec.count b - n) n (-100_000Z) 1_000_000Z then 27Z
  else 0Z)} = Plain_rings.rings_reason_def b
(* plain_made.ml *)
let (pm_kinds_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.kinds b === (Plain.as_int (Plain.whole b 1))} = Plain_made.kinds_def b
let (pm_core_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.core b === (File_spec.Cut (b, 4, File_spec.count b - 4))} = Plain_made.core_def b
let (pm_first_name_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.first_name b === (File_spec.count b - 4 - Plain_groups.dates (Plain_made.core b))} = Plain_made.first_name_def b
let (pm_first_image_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.first_image b === (Plain_made.first_name b - Plain.stretch (Plain_groups.dates (Plain_made.core b)) (Plain_groups.many (Plain_made.core b)))} = Plain_made.first_image_def b
let (pm_first_map_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.first_map b === (Plain_made.first_image b - Plain.stretch (Plain_made.kinds b) (Plain_groups.many (Plain_made.core b)))} = Plain_made.first_map_def b
let (pm_year_is @ total) (b : File_spec.file) (c : int) : {r_ : unit | Plain_made.year b c === (let q = Plain_made.core b in let n = Plain_groups.many q in
  File_spec.Joined (File_spec.Cut (q, 0, Plain_made.first_map b), File_spec.Joined (File_spec.Cut (q, Plain_made.first_map b + Plain.stretch c n, n), File_spec.Cut (q, Plain_made.first_image b, Plain_made.first_name b - Plain_made.first_image b))))} = Plain_made.year_def b c
let (pm_named_is @ total) (b : File_spec.file) (t : int) : {r_ : unit | Plain_made.named b t === (Plain.as_int (Plain.whole (Plain_made.core b) (Plain_made.first_name b + t)) - 1)} = Plain_made.named_def b t
let (pm_year_says_is @ total) (b : File_spec.file) (p : File_spec.file) (j : int) (a : Pixel_spec.field list) : {r_ : unit | Plain_made.year_says b p j a === (if 0 <= j && j < Plain_groups.sorts p then
    (match a with
     | m :: s :: share :: other :: rest -> if Plain_groups.group_says p j m s share && Plain.rounded other (Bigint.mul (Plain.whole b 2) (Plain_groups.closed p j 0 Load)) (Plain.whole b 3) then Plain_made.year_says b p (j + 1) rest else None
     | _ -> None)
  else Some a)} = Plain_made.year_says_def b p j a
let (pm_years_say_is @ total) (b : File_spec.file) (c : int) (a : Pixel_spec.field list) : {r_ : unit | Plain_made.years_say b c a === (if 0 <= c && c < Plain_made.kinds b then
    (match a with
     | open_ :: rest -> let p = Plain_made.year b c in if Plain.is_number open_ (Plain_groups.area_of p true (Plain_groups.many p)) then (match Plain_made.year_says b p 0 rest with None -> None | Some more -> Plain_made.years_say b (c + 1) more) else None
     | _ -> None)
  else Some a)} = Plain_made.years_say_def b c a
let (pm_date_says_is @ total) (p : File_spec.file) (t : int) (j : int) (a : Pixel_spec.field list) : {r_ : unit | Plain_made.date_says p t j a === (if 0 <= j && j < Plain_groups.sorts p then
    (match a with mean :: why :: k :: ks :: share :: rest -> if Plain_groups.image_says p j t mean why k ks share then Plain_made.date_says p t (j + 1) rest else None | _ -> None)
  else Some a)} = Plain_made.date_says_def p t j a
let (pm_dates_say_is @ total) (b : File_spec.file) (t : int) (a : Pixel_spec.field list) : {r_ : unit | Plain_made.dates_say b t a === (if 0 <= t && t < Plain_groups.dates (Plain_made.core b) then (match Plain_made.date_says (Plain_made.year b (Plain_made.named b t)) t 0 a with None -> false | Some rest -> Plain_made.dates_say b (t + 1) rest) else (match a with [] -> true | _ -> false))} = Plain_made.dates_say_def b t a
let (pm_series_says_is @ total) (b : File_spec.file) (a : Pixel_spec.field list) : {r_ : unit | Plain_made.series_says b a === (match a with
  | n :: all :: rest ->
    let p = Plain_made.year b 0 in Plain.is_number n (Plain.whole p 1) && Plain.is_number all (Plain_groups.area_of p false (Plain_groups.many p)) && (match Plain_made.years_say b 0 rest with None -> false | Some more -> Plain_made.dates_say b 0 more)
  | _ -> false)} = Plain_made.series_says_def b a
let (pm_series_needs_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.series_needs b === (let q = Plain_made.core b in Bigint.add (Bigint.add 4Z (Plain_groups.needed q)) (Bigint.add (Plain.whole q 3) (Bigint.mul (Bigint.sub (Plain.whole b 1) 1Z) (Plain.whole q 1))))} = Plain_made.series_needs_def b
let (pm_series_reason_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.series_reason b === (let q = Plain_made.core b in let why = Plain_groups.groups_reason (Plain_made.year b 0) in
  if Plain_groups.wrong_count q || Plain.outside 1Z (Plain.whole b 1) 1_000Z || Bigint.( < ) 1_000_000_000Z (Bigint.mul (Plain.whole b 1) (Plain.whole q 1)) then 11Z
  else if File_spec.count q < 9 + Plain_groups.sorts q then 2Z
  else if Plain_groups.wrong_list q (Plain_groups.sorts q) then 11Z
  else if not (Bigint.equal (Bigint.of_int (File_spec.extent b)) (Bigint.mul 8Z (Plain_made.series_needs b))) then 2Z
  else if Bigint.equal why 12Z then why
  else if Plain.some_strange q (Plain_made.first_map b) (Plain_made.first_image b - Plain_made.first_map b) 0Z 255Z then 13Z
  else if not (Bigint.equal why 0Z) then why
  else if Plain.some_outside q (Plain_made.first_name b) (Plain_groups.dates q) 1Z (Plain.whole b 1) then 18Z
  else if Plain.outside 1Z (Plain.whole b 2) 1_000_000_000Z || Plain.outside 1Z (Plain.whole b 3) 1_000_000_000_000Z then 19Z
  else 0Z)} = Plain_made.series_reason_def b
let (pm_ring_needs_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.ring_needs b === (if Plain.outside 0Z (Plain.whole b 2) 10_000_000Z || Plain.outside 1Z (Plain.whole b 4) 256Z then 11 else Plain.as_int (Bigint.add (Bigint.add 11Z (Plain.whole b 4)) (Bigint.mul 4Z (Plain.whole b 2))))} = Plain_made.ring_needs_def b
let (pm_rings_part_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.rings_part b === (File_spec.Cut (b, 1, Plain_made.ring_needs b))} = Plain_made.rings_part_def b
let (pm_groups_part_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.groups_part b === (File_spec.Cut (b, 1 + Plain_made.ring_needs b, File_spec.count b - (1 + Plain_made.ring_needs b)))} = Plain_made.groups_part_def b
let (pm_mark_is @ total) (r : File_spec.file) (i : int) : {r_ : unit | Plain_made.mark r i === (let k = Plain_rings.ring_number r i in
  match Plain_rings.lesser (if k = 0 then 0 else 2) (Plain_rings.lesser (Plain_rings.class_mark r i) (Plain_rings.height_mark r i)) with 0 -> 0 | 1 -> Plain.as_int (Plain.no_value ()) | _ -> k)} = Plain_made.mark_def r i
let (pm_marks_is @ total) (r : File_spec.file) (i : int) : {r_ : unit | Plain_made.marks r i === (if 0 <= i && i < Plain_rings.many r then Plain_made.mark r i :: Plain_made.marks r (i + 1) else [])} = Plain_made.marks_def r i
let (pm_marked_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.marked b === (let q = Plain_made.groups_part b in let images = Plain.stretch (Plain_groups.dates q) (Plain_groups.many q) in let s = File_spec.count q - images in File_spec.Joined (File_spec.Cut (q, 0, s), File_spec.Joined (File_spec.Given (Plain_made.marks (Plain_made.rings_part b) 0), File_spec.Cut (q, s, images))))} = Plain_made.marked_def b
let (pm_both_reason_is @ total) (b : File_spec.file) : {r_ : unit | Plain_made.both_reason b === (let q = Plain_made.groups_part b in let why = Plain_rings.rings_reason (Plain_made.rings_part b) in
  if Bigint.equal why 21Z then why
  else if File_spec.count b < 10 + Plain_made.ring_needs b || not (Bigint.equal (Plain.whole q 0) 1Z) then 2Z
  else if not (Bigint.equal why 0Z) then why
  else if Plain_groups.wrong_count q then 11Z
  else if File_spec.count q < 9 + Plain_groups.sorts q then 2Z
  else if Plain_groups.wrong_list q (Plain_groups.sorts q) then 11Z
  else if not (Bigint.equal (Plain.whole q 1) (Plain.whole b 2)) || not (Bigint.equal (Bigint.of_int (File_spec.extent b)) (Bigint.mul 8Z (Bigint.sub (Bigint.add (Bigint.of_int (1 + Plain_made.ring_needs b)) (Plain_groups.needed q)) (Plain.whole q 1)))) then 2Z
  else Plain_groups.groups_reason (Plain_made.marked b))} = Plain_made.both_reason_def b
(* plain_answer.ml *)
let (pa_kind_is_is @ total) (b : File_spec.file) (kind : Bigint.t) (long_ : int) : {r_ : unit | Plain_answer.kind_is b kind long_ === (long_ <= File_spec.count b && Bigint.equal (Plain.whole b 0) kind)} = Plain_answer.kind_is_def b kind long_
let (pa_of_series_is @ total) (b : File_spec.file) : {r_ : unit | Plain_answer.of_series b === (Plain_answer.kind_is b 3Z 13 && Bigint.equal (Plain.whole b 4) 1Z)} = Plain_answer.of_series_def b
let (pa_of_both_is @ total) (b : File_spec.file) : {r_ : unit | Plain_answer.of_both b === (Plain_answer.kind_is b 4Z 12 && Bigint.equal (Plain.whole b 1) 2Z)} = Plain_answer.of_both_def b
let (pa_why_is @ total) (b : File_spec.file) : {r_ : unit | Plain_answer.why b === (if Plain_answer.kind_is b 1Z 9 then Plain_groups.groups_reason b else if Plain_answer.kind_is b 2Z 11 then Plain_rings.rings_reason b else if Plain_answer.of_series b then Plain_made.series_reason b else if Plain_answer.of_both b then Plain_made.both_reason b else 1Z)} = Plain_answer.why_def b
let (pa_figures_right_is @ total) (b : File_spec.file) (a : Pixel_spec.field list) : {r_ : unit | Plain_answer.figures_right b a === (if Plain_answer.kind_is b 1Z 9 then Plain_groups.figures_say b a else if Plain_answer.kind_is b 2Z 11 then Plain_rings.codes_say b 0 a else if Plain_answer.of_series b then Plain_made.series_says b a else Plain_groups.figures_say (Plain_made.marked b) a)} = Plain_answer.figures_right_def b a
let (pa_answer_says_is @ total) (b : File_spec.file) (a : Pixel_spec.field list) : {r_ : unit | Plain_answer.answer_says b a === (match a with [] -> false | f :: rest -> Plain.is_number f (Plain_answer.why b) && (if Bigint.equal (Plain_answer.why b) 0Z then Plain_answer.figures_right b rest else (match rest with [] -> true | _ -> false)))} = Plain_answer.answer_says_def b a
let (pa_right_is @ total) (b : Number_spec.bytes) (a : Pixel_spec.field list) (o : int list) : {r_ : unit | Plain_answer.right b a o === (Text_plain.shows a o && Plain_answer.answer_says (File_spec.Stored b) a)} = Plain_answer.right_def b a o
(* list_laws.ml *)
let (ll_fair_is @ total) (l : Group_spec.pixel list) : {r_ : unit | List_laws.fair l === (match l with [] -> true | p :: later -> Bigint.( <= ) 1Z p.Group_spec.weight && List_laws.fair later)} = List_laws.fair_def l
(* tally_laws.ml *)
let (tl_nothing_is @ total) (u : unit) : {r_ : unit | Tally_laws.nothing u === ({ Group_spec.m = 0Z; Group_spec.s = 0Z; Group_spec.k = 0Z; Group_spec.ks = 0Z; Group_spec.q = 0Z })} = Tally_laws.nothing_def u
let (tl_plus_is @ total) (t : Group_spec.tally) (u : Group_spec.tally) : {r_ : unit | Tally_laws.plus t u === ({ Group_spec.m = Bigint.add t.Group_spec.m u.Group_spec.m; Group_spec.s = Bigint.add t.Group_spec.s u.Group_spec.s; Group_spec.k = Bigint.add t.Group_spec.k u.Group_spec.k; Group_spec.ks = Bigint.add t.Group_spec.ks u.Group_spec.ks; Group_spec.q = Bigint.add t.Group_spec.q u.Group_spec.q })} = Tally_laws.plus_def t u
let (tl_added_is @ total) (p : Group_spec.pixel) (t : Group_spec.tally) : {r_ : unit | Tally_laws.added p t === (match p.Group_spec.value with
  | None -> { t with Group_spec.m = Bigint.add 1Z t.Group_spec.m; Group_spec.s = Bigint.add p.Group_spec.weight t.Group_spec.s }
  | Some v -> { Group_spec.m = Bigint.add 1Z t.Group_spec.m; Group_spec.s = Bigint.add p.Group_spec.weight t.Group_spec.s; Group_spec.k = Bigint.add 1Z t.Group_spec.k; Group_spec.ks = Bigint.add p.Group_spec.weight t.Group_spec.ks; Group_spec.q = Bigint.add (Bigint.mul p.Group_spec.weight v) t.Group_spec.q })} = Tally_laws.added_def p t
let (tl_place_of_is @ total) (p : Group_spec.pixel) : {r_ : unit | Tally_laws.place_of p === (match p.Group_spec.kind with None -> 256 | Some c -> if 0 <= c && c <= 255 then c else 256)} = Tally_laws.place_of_def p
let (tl_gather_is @ total) (cs : int list) (l : Group_spec.pixel list) : {r_ : unit | Tally_laws.gather cs l === (match l with [] -> Tally_laws.nothing () | p :: later -> if Group_spec.among (Tally_laws.place_of p) cs then Tally_laws.added p (Tally_laws.gather cs later) else Tally_laws.gather cs later)} = Tally_laws.gather_def cs l
let (tl_all_in_is @ total) (cs : int list) (top : int) : {r_ : unit | Tally_laws.all_in cs top === (match cs with [] -> true | c :: later -> 0 <= c && c <= top && Tally_laws.all_in later top)} = Tally_laws.all_in_def cs top
let (tl_down_is @ total) (n : int) : {r_ : unit | Tally_laws.down n === (if 0 <= n && n <= 256 then n :: Tally_laws.down (n - 1) else [])} = Tally_laws.down_def n
let (tl_once_is @ total) (l : int list) : {r_ : unit | Tally_laws.once l === (match l with [] -> [] | c :: later -> let r = Tally_laws.once later in if Group_spec.among c r then r else c :: r)} = Tally_laws.once_def l
let (tl_apart_is @ total) (l : int list) : {r_ : unit | Tally_laws.apart l === (match l with [] -> true | c :: later -> not (Group_spec.among c later) && Tally_laws.apart later)} = Tally_laws.apart_def l
let (tl_places_is @ total) (g : Group_spec.group) : {r_ : unit | Tally_laws.places g === (match g with Group_spec.All -> Tally_laws.down 256 | Listed l -> Tally_laws.once l)} = Tally_laws.places_def g
let (tl_is_group_is @ total) (g : Group_spec.group) : {r_ : unit | Tally_laws.is_group g === (match g with Group_spec.All -> true | Listed l -> Tally_laws.all_in l 255)} = Tally_laws.is_group_def g
(* layout_laws.ml *)
let (ll_accepted_is @ total) (b : File_spec.file) : {r_ : unit | Layout_laws.accepted b === (File_spec.number b 0 = 1 && 9 <= File_spec.count b && Asked_spec.groups_refusal b = 0)} = Layout_laws.accepted_def b
(* circle_laws.ml *)
let (cl_is_point_is @ total) (c : Ring_spec.point) : {r_ : unit | Circle_laws.is_point c === (Bigint.( <= ) 0Z c.Ring_spec.inner && Bigint.( < ) 0Z c.Ring_spec.step && Bigint.( < ) 0Z c.Ring_spec.kx && Bigint.( < ) 0Z c.Ring_spec.ky && 0 <= c.Ring_spec.rings && c.Ring_spec.rings <= 255)} = Circle_laws.is_point_def c
(* heart_laws.ml *)
let (hl_join_is @ total) (a : Group_spec.pixel list) (b : Group_spec.pixel list) : {r_ : unit | Heart_laws.join a b === (match a with [] -> b | p :: later -> p :: Heart_laws.join later b)} = Heart_laws.join_def a b
let (hl_within_is @ total) (u : Bigint.t) (v : Bigint.t) (w : Bigint.t) : {r_ : unit | Heart_laws.within u v w === (Bigint.( <= ) u v && Bigint.( <= ) v w)} = Heart_laws.within_def u v w
let (hl_used_within_is @ total) (g : Group_spec.group) (u : Bigint.t) (w : Bigint.t) (l : Group_spec.pixel list) : {r_ : unit | Heart_laws.used_within g u w l === (match l with [] -> true | p :: later -> (not (Group_spec.is_member g p) || (match p.Group_spec.value with None -> true | Some v -> Heart_laws.within u v w)) && Heart_laws.used_within g u w later)} = Heart_laws.used_within_def g u w l
let (hl_same_number_is @ total) (a : Bigint.t option) (b : Bigint.t option) : {r_ : unit | Heart_laws.same_number a b === (match a, b with None, None -> true | Some v, Some w -> Bigint.equal v w | _ -> false)} = Heart_laws.same_number_def a b
let (hl_same_kind_is @ total) (a : int option) (b : int option) : {r_ : unit | Heart_laws.same_kind a b === (match a, b with None, None -> true | Some v, Some w -> v = w | _ -> false)} = Heart_laws.same_kind_def a b
let (hl_same_pixel_is @ total) (p : Group_spec.pixel) (r : Group_spec.pixel) : {r_ : unit | Heart_laws.same_pixel p r === (Bigint.equal p.Group_spec.weight r.Group_spec.weight && Heart_laws.same_kind p.Group_spec.kind r.Group_spec.kind && Heart_laws.same_number p.Group_spec.value r.Group_spec.value)} = Heart_laws.same_pixel_def p r
let (hl_taken_out_is @ total) (p : Group_spec.pixel) (l : Group_spec.pixel list) : {r_ : unit | Heart_laws.taken_out p l === (match l with [] -> None | r :: later -> if Heart_laws.same_pixel p r then Some later else (match Heart_laws.taken_out p later with None -> None | Some rest -> Some (r :: rest)))} = Heart_laws.taken_out_def p l
let (hl_same_pixels_is @ total) (a : Group_spec.pixel list) (b : Group_spec.pixel list) : {r_ : unit | Heart_laws.same_pixels a b === (match a with [] -> (match b with [] -> true | _ -> false) | p :: later -> (match Heart_laws.taken_out p b with None -> false | Some rest -> Heart_laws.same_pixels later rest))} = Heart_laws.same_pixels_def a b
let (hl_heavier_is @ total) (c : Bigint.t) (l : Group_spec.pixel list) : {r_ : unit | Heart_laws.heavier c l === (match l with [] -> [] | p :: later -> { p with Group_spec.weight = Bigint.mul c p.Group_spec.weight } :: Heart_laws.heavier c later)} = Heart_laws.heavier_def c l
let (hl_both_is @ total) (a : int list) (b : int list) : {r_ : unit | Heart_laws.both a b === (match a with [] -> b | c :: later -> c :: Heart_laws.both later b)} = Heart_laws.both_def a b
let (hl_no_common_is @ total) (a : int list) (b : int list) : {r_ : unit | Heart_laws.no_common a b === (match a with [] -> true | c :: later -> not (Group_spec.among c b) && Heart_laws.no_common later b)} = Heart_laws.no_common_def a b
let (hl_all_classes_is @ total) (lists : int list list) : {r_ : unit | Heart_laws.all_classes lists === (match lists with [] -> [] | a :: later -> Heart_laws.both a (Heart_laws.all_classes later))} = Heart_laws.all_classes_def lists
let (hl_all_separate_is @ total) (lists : int list list) : {r_ : unit | Heart_laws.all_separate lists === (match lists with [] -> true | a :: later -> Heart_laws.no_common a (Heart_laws.all_classes later) && Heart_laws.all_separate later)} = Heart_laws.all_separate_def lists
let (hl_sum_of_groups_is @ total) (lists : int list list) (l : Group_spec.pixel list) : {r_ : unit | Heart_laws.sum_of_groups lists l === (match lists with [] -> 0Z | a :: later -> Bigint.add (Group_spec.tally_of (Listed a) l).Group_spec.s (Heart_laws.sum_of_groups later l))} = Heart_laws.sum_of_groups_def lists l
let (hl_all_named_is @ total) (a : int list) (l : Group_spec.pixel list) : {r_ : unit | Heart_laws.all_named a l === (match l with [] -> true | p :: later -> (match p.Group_spec.kind with None -> true | Some c -> Group_spec.among c a) && Heart_laws.all_named a later)} = Heart_laws.all_named_def a l
(* series_laws.ml *)
let (sl_sized_is @ total) (b : File_spec.file) : {r_ : unit | Series_laws.sized b === (let q = Made_spec.inner b in let c = Made_spec.maps b in 13 <= File_spec.count b && Asked_spec.counts_right q && 1 <= c && c <= 1_000 && Bigint.( <= ) (Bigint.mul (Asked_spec.big c) (Asked_spec.big (Asked_spec.pixels q))) 1_000_000_000Z && 9 + Asked_spec.groups q <= File_spec.count q && Asked_spec.lengths_right q (Asked_spec.groups q))} = Series_laws.sized_def b
let (sl_in_shape_is @ total) (b : File_spec.file) : {r_ : unit | Series_laws.in_shape b === (Series_laws.sized b && File_spec.extent b = 8 * (4 + Made_spec.names_start b + Asked_spec.images (Made_spec.inner b)))} = Series_laws.in_shape_def b
let (sl_accepted_series_is @ total) (b : File_spec.file) : {r_ : unit | Series_laws.accepted_series b === (13 <= File_spec.count b && File_spec.number b 4 = 1 && Made_spec.series_refusal b = 0)} = Series_laws.accepted_series_def b
(* both_laws.ml *)
let (bl_fitting_is @ total) (b : File_spec.file) : {r_ : unit | Both_laws.fitting b === (let r = Made_spec.ring_row b in let q = Made_spec.behind_rings b in 12 <= File_spec.count b && File_spec.number b 1 = 2 && Plain_rings.many r = Asked_spec.pixels r && Asked_spec.rings_refusal r = 0 && 10 + File_spec.count r <= File_spec.count b && Asked_spec.counts_right q && 9 + Asked_spec.groups q <= File_spec.count q && Asked_spec.lengths_right q (Asked_spec.groups q)
    && Asked_spec.pixels q = Asked_spec.pixels r && File_spec.extent b = 8 * (1 + File_spec.count r + Asked_spec.weights_start q + Asked_spec.pixels q + Asked_spec.times (Asked_spec.images q) (Asked_spec.pixels q)))} = Both_laws.fitting_def b
let (bl_accepted_both_is @ total) (b : File_spec.file) : {r_ : unit | Both_laws.accepted_both b === (12 <= File_spec.count b && File_spec.number b 1 = 2 && Made_spec.both_refusal b = 0)} = Both_laws.accepted_both_def b
(* met_laws.ml *)
(* together_laws.ml *)
let (tol_figure_is @ total) (l : Pixel_spec.field list) (k : int) : {r_ : unit | Together_laws.figure l k === (match l with [] -> None | f :: later -> if k = 0 then Some f else Together_laws.figure later (k - 1))} = Together_laws.figure_def l k
let (tol_five_is @ total) (p : File_spec.file) (j : int) (t : int) : {r_ : unit | Together_laws.five p j t === (Group_spec.image_fields (Asked_spec.big (File_spec.number p 6)) (Asked_spec.big (File_spec.number p 7)) (Asked_spec.big (File_spec.number p 8)) (Asked_spec.big (Asked_spec.pixels p)) (Group_spec.tally_of (Asked_spec.group_of p j) (Asked_spec.pixels_from p t 0)) [])} = Together_laws.five_def p j t
let (tol_map_long_is @ total) (g : int) : {r_ : unit | Together_laws.map_long g === (1 + 4 * g)} = Together_laws.map_long_def g
let (tol_map_place_is @ total) (g : int) (c : int) : {r_ : unit | Together_laws.map_place g c === (3 + Asked_spec.times c (Together_laws.map_long g))} = Together_laws.map_place_def g c
let (tol_three_is @ total) (p : File_spec.file) (j : int) : {r_ : unit | Together_laws.three p j === (let l = Asked_spec.pixels_from p (-1) 0 in Group_spec.group_fields (Asked_spec.big (Asked_spec.pixels p)) (Group_spec.weights l) (Group_spec.tally_of (Asked_spec.group_of p j) l) [])} = Together_laws.three_def p j
let (tol_sum_of_is @ total) (p : File_spec.file) (j : int) : {r_ : unit | Together_laws.sum_of p j === ((Group_spec.tally_of (Asked_spec.group_of p j) (Asked_spec.pixels_from p (-1) 0)).Group_spec.s)} = Together_laws.sum_of_def p j
let (tol_fourth_is @ total) (b : File_spec.file) (p : File_spec.file) (j : int) (e : int) : {r_ : unit | Together_laws.fourth b p j e === (if e < 3 then Together_laws.figure (Together_laws.three p j) e else Some (Pixel_spec.Number (Made_spec.in_unit b (Together_laws.sum_of p j))))} = Together_laws.fourth_def b p j e
let (tol_open_of_is @ total) (p : File_spec.file) : {r_ : unit | Together_laws.open_of p === (Group_spec.weights (Group_spec.without_class (Asked_spec.pixels_from p (-1) 0)))} = Together_laws.open_of_def p
END
voxc=$native/areas/voxc; own=(); shared=(); strict="-O3 -w +228-222-226 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) and names that only a proof uses (226) are no mistake.
for m in $files; do
  b=${m##*/}
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    sites/*) cp $m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
    */*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp image_areas/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
# The second statement has to compile where the definition is not: here number_spec.ml has the byte at a place and the count alone, file_spec.ml has rows
# and how many numbers they have but not which, pixel_spec.ml the type of a figure alone, and of the other files there are the array library and code_of.
alone=$out/alone; mkdir "$alone"
for m in vox_sequence vox_int_sequence vox_iarray vox_string_view borrow_iarray real_spec walk_spec maps_spec; do cp $out/$m.cmi $out/$m.cmx $out/$m.o "$alone/"; done
grep -E '^(type bytes|let\[@def\] (at|count)) ' sites/number_spec.ml > "$alone/number_spec.ml"; grep '^type field ' sites/pixel_spec.ml > "$alone/pixel_spec.ml"
sed '/^let\[@def\] rec number /,$d' image_areas/file_spec.ml > "$alone/file_spec.ml"
(cd "$alone"; $voxc $strict -c number_spec.ml; $voxc $strict -c pixel_spec.ml; $voxc $strict -c file_spec.ml
 for m in plain plain_groups plain_rings plain_made text_plain plain_answer; do cp $out/$m.ml .; $voxc $strict -c $m.ml || { echo "the second statement uses more than it may: $m.ml"; exit 1; }; done)
rm -rf "$alone"
cp image_areas/run.ml $out/; cd $out; written="contract.ml words.ml"; for m in $written; do $voxc $strict -c $m; done
# Every function is total, also one that nothing uses, and no module has the name of a file. Each word of the definition, of the second statement and of the
# files of laws that the contract speaks of has its equation in words.ml: the names come from the syntax tree of the compiler.
"$python" -I -B $native/image_areas/marks.py "${own[@]}" $written -- "${shared[@]}" -- words.ml -- {number_spec,pixel_spec,text_plain,file_spec,group_spec,ring_spec,asked_spec,made_spec,answer_spec,plain,plain_groups,plain_rings,plain_made,plain_answer}.ml -- {list_laws,tally_laws,layout_laws,circle_laws,heart_laws,series_laws,both_laws,together_laws}.ml
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
# The files up to program are linked: the definition, the second statement, the code, and the laws that the code stands on.
cmx=($(for m in $files; do echo "${m##*/}.cmx"; [ "$m" != program ] || break; done))
$voxc $strict "${cmx[@]}" run.ml -o image_areas
# Python looks for compiled files in a folder that does not exist, so one that lies about stands for no source.
for t in examples effects runner_test; do "$python" -I -B -X pycache_prefix=$out/none $native/image_areas/$t.py $out/image_areas; done
finish
