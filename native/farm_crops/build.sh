#!/bin/bash -p
# Checks everything, links the runner to native/build/farm_crops/farm_crops, and tests it. order.txt has the files in their order: vox/ is the array
# library of Vox, zones/ is native/zones, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
# It is started again with these settings alone, unless there are no others and bash was told to read none (-p), so that no function of a shell, no file named
# in BASH_ENV, no CDPATH and no setting of the compiler or of Python has a part in it. No setting of its own says that this was done.
# The tools are looked for in these three folders only, whatever PATH was. They are trusted, Python among them; trusted.py needs 3.11 or later.
PATH=/opt/homebrew/bin:/usr/bin:/bin; export PATH
others=$(/usr/bin/env -0 | /usr/bin/tr '\n\0' ' \n' | /usr/bin/sed 's/=.*//' | /usr/bin/grep -vxE 'HOME|PATH|TMPDIR|VOX|OTHER_VOX|ONLY|PWD|OLDPWD|SHLVL|_') || :
case "$-:$others" in *p*:) ;; *) exec /usr/bin/env -i HOME="$HOME" PATH="$PATH" TMPDIR="${TMPDIR:-/tmp}" VOX="$VOX" OTHER_VOX="$OTHER_VOX" ONLY="$ONLY" /bin/bash -p "$0";; esac
python=/opt/homebrew/bin/python3; [ -x $python ] || { echo "no $python"; exit 1; }
set -e; unset CDPATH; cd "$(dirname "$0")/.."; mkdir -p build/farm_crops; native=$PWD; out=$native/build/farm_crops; vox=$native/../.tools/vox; here=farm_crops
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Settings that change what the compiler or Python does, or let the compiler take an answer from an earlier run.
unset OCAMLPARAM VOX_VERIFY_CACHE OCAMLLIB CAMLLIB PYTHONOPTIMIZE PYTHONPATH PYTHONHOME OCAMLRUNPARAM
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
while IFS= read -r line; do known=${line%% *}; file=${line#* }  # a name is read whole, with blanks at its end
  sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); echo "$file $sum"; [ "$sum" = "$known" ] || other="$other $file $sum"
done <<END
9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0 $VOX
3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f $native/areas/voxc
537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7 $(command -v z3 || echo z3)
END
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler or solver:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler or solver than the known one:$other"; exit 0; }
# The files and their order. A file more or one less could change what the others say. The second statement, plain and plain_answers, comes before the
# files of the definition that it must not use, crop_spec, question_spec and text_spec, so a word of these in it is an error.
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray zones/real_spec zones/walk_spec zones/maps_spec land_spec point_laws parity_laws half_planes squares gap_spec plain plain_answers meaning_laws shelves crop_spec division picks seasons question_spec text_spec scan text_laws fit_laws replies program read_laws refusal_laws land_laws first_laws farm_laws year_laws crop_laws wider_laws unique_laws whole_laws same_laws"
[ "$(tr '\n' ' ' < $here/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# A name of a module means one file only: no two files have the same name, none has that of a module of the compiler, and no file of this folder holds a
# module, but for the short name View, opens anything but a file, or has an attribute that is not one of five. Else a module in an opened file could stand
# in front of the program that the contract speaks of.
twice=$(sed 's#.*/##' $here/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat $here/order.txt) run contract; do
  b=${m##*/}; { [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ]; } || { echo "$b has the name of a module of the compiler"; exit 1; }
  case $m in */* | contract) ;; *)
    if grep -HnE '\<(module|include|functor|struct|sig|object|class|val)\>' $here/$m.ml | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi ;; esac
done
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$($python -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
common=$(grep -E '^zones/' $here/order.txt)
compiled=$(echo "^native/$here/"; sed 's#.*#^native/&\\.ml:#' <<< "$common")
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# What the files of this folder open, and their attributes.
for m in $(grep -v / $here/order.txt) run; do
  if sed 's/^open [A-Z][a-z_]*$//' $here/$m.ml | grep -nE '\<open\>'; then echo "a file of the proof opens something else than a file: $m"; exit 1; fi
  if sed -E 's/\[@(def|def transparent|@inductive|inline)\]|\[@@decreases //g' $here/$m.ml | grep -nE '\[@|\[$|\[%|\{%'; then echo "a file of the proof has an attribute that is not known: $m"; exit 1; fi
done
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' $here/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The three shared files.
shared_sum=$(for m in $common; do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# A compiled file from another build could stand for one that is gone.
rm -f $out/*.ml $out/*.mli $out/*.cm* $out/*.o $out/$here
cat > $out/contract.ml <<'END'
(* What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. All names are full and no file of the proof is opened: a
   module inside one could otherwise stand in front of the program. *)
(* For every input the pieces that the program gives, one after the other until there is none, make up the lines of the definition; each of these is right
   by the second statement for the line of the input in its place; *)
let rec (given @ total) (s : string) (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p}) :
    {r : Text_spec.text list | Text_spec.together r === Program.to_come (Vox_string_view.contents s) p} =
  ghost_ (Read_laws.amount_up p.Program.todo; Plain.amount_def p.Program.todo; Text_spec.together_def []);
  match Program.next s p with
  | Program.Done -> []
  | Program.Piece (t, later) -> ghost_ (Read_laws.amount_up later.Program.todo); let more = given s later in ghost_ (Text_spec.together_def (t :: more)); t :: more
[@@decreases (Stdlib.( - ) (Vox_string_view.length s) p.Program.from), (Plain.amount p.Program.todo)]
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in
      Text_spec.together r === Text_spec.together (Text_spec.output b) && Text_laws.cut_into b l && Whole_laws.all_right l (Text_spec.output b)} =
  let p = Program.first s in let r = given s p in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Program.to_come_def b p; Whole_laws.all_says_def b e; Text_spec.output_def b); r
(* and no other lines are. The input can be cut into lines, and a line into words, in this way only. *)
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) :
    {u : unit | x === y} = Same_laws.only_one l x y

let (no_other_lines @ total) (b : Text_spec.characters) (l : {l : Text_spec.text list | Text_laws.cut_into b l}) (m : {m : Text_spec.text list | Text_laws.cut_into b m}) : {u : unit | l === m} = ghost_ (Same_laws.one_cutting b l m)
let (no_other_words @ total) (t : Text_spec.text) (a : {a : Text_spec.text list | Text_laws.is_cut t a}) (b : {b : Text_spec.text list | Text_laws.is_cut t b}) : {u : unit | a === b} = Same_laws.one_cut t a b

(* A character of the input by its place, and -1 where there is none. *)
let (at_ @ total) (b : Text_spec.characters) (i : int) : {u : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
(* The types carry no condition: a thing of each type that the contract names can be made from any parts. Else "every square" could leave some out. *)
let (any_characters @ total) (l : char iarray) : {r : Text_spec.characters | r === l} = l
let (any_text @ total) (l : int list) : {r : Text_spec.text | r === l} = l
let (any_corner @ total) (x : Bigint.t) (y : Bigint.t) : {r : Land_spec.corner | r.x = x && r.y = y} = { x; y }
let (any_ring @ total) (l : Land_spec.corner list) : {r : Land_spec.ring | r === l} = l
let (any_part @ total) (l : Land_spec.ring list) : {r : Land_spec.part | r === l} = l
let (any_shed @ total) (l : Land_spec.part list) : {r : Land_spec.shed | r === l} = l
let (any_spot @ total) (a : Bigint.t) (b : Bigint.t) (n : Bigint.t) : {r : Half_planes.spot | r.a = a && r.b = b && r.n = n} = { a; b; n }
let (any_point @ total) (x_ : Bigint.t) (y_ : Bigint.t) (m : Bigint.t) : {r : Meaning_laws.point | r.x_ = x_ && r.y_ = y_ && r.m = m} = { x_; y_; m }
let (any_sort @ total) (d : Bigint.t) : Text_laws.sort list = [ Text_laws.Between; Text_laws.Feed; Text_laws.Minus; Text_laws.Digit d; Text_laws.Other ]
let (any_place @ total) (todo : Bigint.t list) (from : int) : {r : Program.place | r.todo === todo && r.from = from} = { todo; from }
let (any_step @ total) (t : Text_spec.text) (p : Program.place) : Program.step list = [ Program.Done; Program.Piece (t, p) ]

(* What both statements share, fixed by what it does. Texts are put together, and numbers divided. *)
let (together_is @ total) (c : int) (a : Text_spec.text) (b : Text_spec.text) (l : Text_spec.text list) :
    {u : unit | Text_spec.append [] b === b && Text_spec.append (c :: a) b === c :: Text_spec.append a b && Text_spec.together [] === []
      && Text_spec.together (a :: l) === Text_spec.append a (Text_spec.together l)} =
  Text_spec.append_def [] b; Text_spec.append_def (c :: a) b; Text_spec.together_def []; Text_spec.together_def (a :: l)
let (divided @ total) (x : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s}) (q : Bigint.t) :
    {u : unit | (Bigint.( / ) x s = q) === (Bigint.( <= ) (Bigint.( * ) q s) x && Bigint.( < ) x (Bigint.( + ) (Bigint.( * ) q s) s))
      && Bigint.( mod ) x s = Bigint.( - ) x (Bigint.( * ) (Bigint.( / ) x s) s)} = Year_laws.between x s q

(* Section 2 in points of the plane. A point is (x_ / m, y_ / m) for whole numbers and m above 0. [in_it s w z]: the point z is in the square with the side s
   and its south-west corner at (a / n, b / n), or on its border. [on_it l z]: it is on the land l, which is the land of the second statement with x and y
   of each corner m times as large, at (x_, y_). *)
let[@def transparent] in_it (s : Bigint.t) (w : Half_planes.spot) (z : Meaning_laws.point) : bool =
  let ( * ) = Bigint.( * ) in let ( + ) = Bigint.( + ) in let ( <= ) = Bigint.( <= ) in
  Bigint.( < ) 0Z w.n && Bigint.( < ) 0Z z.m && z.m * w.a <= w.n * z.x_ && w.n * z.x_ <= z.m * (w.a + s * w.n) && z.m * w.b <= w.n * z.y_ && w.n * z.y_ <= z.m * (w.b + s * w.n)
let[@def transparent] on_it (l : Land_spec.shed list) (z : Meaning_laws.point) : bool = Plain_answers.land_point (Meaning_laws.land_by z.m l) z.x_ z.y_
let[@def transparent] itself (p : Land_spec.corner) : Meaning_laws.point = { x_ = p.x; y_ = p.y; m = 1Z }
let (land_by_is @ total) (m : Bigint.t) (c : Land_spec.corner) (r : Land_spec.ring) (p : Land_spec.part) (o : Land_spec.shed) (l : Land_spec.shed list) :
    {u : unit | Meaning_laws.land_by m [] === [] && Meaning_laws.land_by m (o :: l) === Meaning_laws.shed_by m o :: Meaning_laws.land_by m l
      && Meaning_laws.shed_by m [] === [] && Meaning_laws.shed_by m (p :: o) === Meaning_laws.part_by m p :: Meaning_laws.shed_by m o
      && Meaning_laws.part_by m [] === [] && Meaning_laws.part_by m (r :: p) === Meaning_laws.ring_by m r :: Meaning_laws.part_by m p
      && Meaning_laws.ring_by m [] === [] && Meaning_laws.ring_by m (c :: r) === { Land_spec.x = Bigint.( * ) m c.x; y = Bigint.( * ) m c.y } :: Meaning_laws.ring_by m r} =
  Meaning_laws.land_by_def m []; Meaning_laws.land_by_def m (o :: l); Meaning_laws.shed_by_def m []; Meaning_laws.shed_by_def m (p :: o); Meaning_laws.part_by_def m []; Meaning_laws.part_by_def m (r :: p);
  Meaning_laws.ring_by_def m []; Meaning_laws.ring_by_def m (c :: r); Meaning_laws.corner_by_def m c
(* When a point is answered with 0, the square that is found has the point and no point of the land. *)
let (free_has_it @ total) (t : {t : Bigint.t | Bigint.( <= ) 0Z t}) (l : Land_spec.shed list) (p : Land_spec.corner) :
    {u : unit | match Gap_spec.free_square t l p with None -> true | Some w -> in_it (Bigint.( * ) 2Z t) w (itself p)} =
  Meaning_laws.it_has_the_point t l p; Meaning_laws.whole_def p; match Gap_spec.free_square t l p with None -> () | Some w -> Meaning_laws.in_square_def (Bigint.( * ) 2Z t) w (Meaning_laws.whole p)
let (free_is_free @ total) (t : {t : Bigint.t | Bigint.( <= ) 0Z t}) (l : Land_spec.shed list) (p : {p : Land_spec.corner | not (Plain_answers.land_point l p.x p.y)})
    (z : {z : Meaning_laws.point | match Gap_spec.free_square t l p with None -> false | Some w -> in_it (Bigint.( * ) 2Z t) w z}) : {u : unit | not (on_it l z)} =
  Land_laws.land_is l p.x p.y; Land_laws.land_is (Meaning_laws.land_by z.m l) z.x_ z.y_; Meaning_laws.has_point_def l z;
  (match Gap_spec.free_square t l p with None -> () | Some w -> Meaning_laws.in_square_def (Bigint.( * ) 2Z t) w z); Meaning_laws.it_is_free t l p z
(* When it is answered with 2, every square that has the point, with its corner at fractions, has a point of the land. *)
let (none_is_free @ total) (t : {t : Bigint.t | Bigint.( <= ) 0Z t}) (l : Land_spec.shed list) (p : {p : Land_spec.corner | match Gap_spec.free_square t l p with None -> true | Some _ -> false})
    (w : {w : Half_planes.spot | in_it (Bigint.( * ) 2Z t) w (itself p)}) : {z : Meaning_laws.point | in_it (Bigint.( * ) 2Z t) w z && on_it l z} =
  ghost_ (Meaning_laws.whole_def p; Meaning_laws.in_square_def (Bigint.( * ) 2Z t) w (Meaning_laws.whole p));
  let z = Meaning_laws.none_is_free t l p w in
  ghost_ (Meaning_laws.in_square_def (Bigint.( * ) 2Z t) w z; Meaning_laws.has_point_def l z; Land_laws.land_is (Meaning_laws.land_by z.m l) z.x_ z.y_); z
(* The number for a point, and a larger width never takes a point away. *)
let (kind_is_so @ total) (t : Bigint.t) (l : Land_spec.shed list) (p : Land_spec.corner) :
    {u : unit | Gap_spec.kind_of t l p === (if Plain_answers.land_point l p.x p.y then 1Z else match Gap_spec.free_square t l p with Some _ -> 0Z | None -> 2Z)} = Gap_spec.kind_of_def t l p; Land_laws.land_is l p.x p.y
let (wider @ total) (t : {t : Bigint.t | Bigint.( <= ) 0Z t}) (more : {u : Bigint.t | Bigint.( <= ) t u}) (l : Land_spec.shed list) (p : {p : Land_spec.corner | not (Bigint.equal (Gap_spec.kind_of t l p) 0Z)}) :
    {u : unit | Bigint.equal (Gap_spec.kind_of more l p) (Gap_spec.kind_of t l p)} = Wider_laws.wider t more l p
(* The two forms of the calendar: 1 July of a year is 184 days before the next 1 January, that is 31, 31, 30, 31, 30 and 31 days, 1 January 1970 is day 0,
   and a year has 366 days when 4 divides it, but not when 100 does and 400 does not, and else 365. *)
let (calendar @ total) (y : Bigint.t) :
    {u : unit | let year = Bigint.( - ) (Plain_answers.january (Bigint.( + ) y 1Z)) (Plain_answers.january y) in let by (n : Bigint.t) = Bigint.equal (Bigint.( mod ) y n) 0Z in
      Bigint.equal (Plain_answers.january 1970Z) 0Z && Bigint.equal year (if by 400Z || (by 4Z && not (by 100Z)) then 366Z else 365Z)
      && Bigint.equal (Plain_answers.july y) (Bigint.( - ) (Plain_answers.january (Bigint.( + ) y 1Z)) 184Z)} =
  Year_laws.january_is y; Year_laws.january_is (Bigint.( + ) y 1Z); Crop_spec.days_in_def y; Crop_spec.is_leap_def y; Plain_answers.january_def 1970Z; Plain_answers.january_def y; Plain_answers.january_def (Bigint.( + ) y 1Z); Plain_answers.july_def y
(* What the second statement says, written out: each of its words, down to numbers and characters. So these are the words that a reader has to read, and one
   that is changed or made empty in the files of the proof ends the build. First the characters: how the input is cut into lines, and a line into words, which
   numbers the words are, and how an answer is written. *)
let (sort_of_ @ total) (c : int) : {u : unit | Text_laws.sort_of c === (match c with | 32 | 9 | 13 -> Text_laws.Between | 10 -> Text_laws.Feed | 45 -> Text_laws.Minus |
    48 -> Text_laws.Digit 0Z | 49 -> Text_laws.Digit 1Z | 50 -> Text_laws.Digit 2Z | 51 -> Text_laws.Digit 3Z | 52 -> Text_laws.Digit 4Z | 53 -> Text_laws.Digit 5Z | 54
    -> Text_laws.Digit 6Z | 55 -> Text_laws.Digit 7Z | 56 -> Text_laws.Digit 8Z | 57 -> Text_laws.Digit 9Z | _ -> Text_laws.Other)} = Text_laws.sort_of_def c
let (bytes_ @ total) (b : Text_spec.characters) (i : int) (stop : int) : {u : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else (match
    Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (glued_ @ total) (l : Text_spec.text list) : {u : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later -> Text_spec.append w (10 ::
    Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_ @ total) (w : Text_spec.text) : {u : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed later)} =
    Text_laws.no_feed_def w
let (no_feeds_ @ total) (l : Text_spec.text list) : {u : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w &&
    Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_ @ total) (b : Text_spec.characters) : {u : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n - 1) = 10 then n
    - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_ @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {u : unit | Text_laws.cut_into b l === (Text_laws.no_feeds l && Text_laws.glued l ===
    Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b))} = Text_laws.cut_into_def b l
let (solid_ @ total) (w : Text_spec.text) : {u : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with Text_laws.Between
    -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_ @ total) (t : Text_spec.text) (w : Text_spec.text) : {u : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more -> (match t with [] -> None |
    d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (is_cut_ @ total) (t : Text_spec.text) (l : Text_spec.text list) : {u : unit | Text_laws.is_cut t l === (match l with | [] -> false | w :: more -> Text_laws.solid w
    && (match Text_laws.after t w with | None -> false | Some [] -> (match more with [] -> true | _ -> false) | Some (c :: later) -> (match Text_laws.sort_of c with
    Text_laws.Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (places_ @ total) (w : Text_spec.text) : {u : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places later) 10Z)} =
    Text_laws.places_def w
let (value_ @ total) (w : Text_spec.text) : {u : unit | Text_laws.value w === (match w with | [] -> Some 0Z | c :: later -> (match Text_laws.sort_of c, Text_laws.value
    later with Text_laws.Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
let (stands_for_ @ total) (w : Text_spec.text) : {u : unit | Text_laws.stands_for w === (match w with | [] -> None | [ _ ] -> Text_laws.value w | c :: later -> (match
    Text_laws.sort_of c, Text_laws.value later with Text_laws.Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} = Text_laws.stands_for_def w
let (some_bad_ @ total) (l : Text_spec.text list) : {u : unit | Text_laws.some_bad l === (match l with [] -> false | w :: later -> (match w with [] -> false | _ ->
    (match Text_laws.stands_for w with None -> true | Some _ -> false)) || Text_laws.some_bad later)} = Text_laws.some_bad_def l
let (values_ @ total) (l : Text_spec.text list) : {u : unit | Text_laws.values l === (match l with [] -> [] | w :: later -> (match w with [] -> Text_laws.values later |
    _ -> (match Text_laws.stands_for w with Some v -> v | None -> 1_000_000_000_000_000_000_000_000_000_000Z) :: Text_laws.values later))} = Text_laws.values_def l
let (neat_ @ total) (place : int) (t : Text_spec.text) : {u : unit | Text_laws.neat place t === (match t with | [ 10 ] -> 2 <= place | 32 :: rest -> 2 <= place &&
    Text_laws.neat 0 rest | 45 :: rest -> place = 0 && Text_laws.neat 1 rest | 48 :: rest -> place <> 1 && place <> 3 && Text_laws.neat (if place = 0 then 3 else 2) rest
    | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && Text_laws.neat 2 rest | _ -> false)} = Text_laws.neat_def place t
let (bare_ @ total) (t : Text_spec.text) : {u : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c :: Text_laws.bare
    later))} = Text_laws.bare_def t
let (one_line_ @ total) (t : Text_spec.text) : {u : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later with [] -> c = 10 | _ -> c <>
    10 && Text_laws.one_line later))} = Text_laws.one_line_def t
(* From here on + - * / < <= = and mod are those of whole numbers of any size, from Bigint, a module of the compiler. No file of the proof is opened. *)
open Bigint
(* What the numbers of a line are by their places, which lines are a question, and why one is refused. *)
let (amount_ @ total) (l : Bigint.t list) : {u : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)} = Plain.amount_def l
let (number_at_ @ total) (l : Bigint.t list) (i : Bigint.t) : {u : unit | Plain.number_at l i === (match l with [] -> 0Z | v :: rest -> if i <= 0Z then v else
    Plain.number_at rest (i - 1Z))} = Plain.number_at_def l i
let (inside_ @ total) (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) : {u : unit | Plain.inside low v high === (not (v < low) && not (high < v))} = ()
let (corner_at_ @ total) (l : Bigint.t list) (p : Bigint.t) : {u : unit | Plain.corner_at l p === (({ x = Plain.number_at l p; y = Plain.number_at l (p + 1Z) } :
    Land_spec.corner))} = Plain.corner_at_def l p
let (corners_from_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.corners_from l p n === (if n < 1Z then [] else Plain.corner_at l p ::
    Plain.corners_from l (p + 2Z) (n - 1Z))} = Plain.corners_from_def l p n
let (ring_end_ @ total) (l : Bigint.t list) (p : Bigint.t) : {u : unit | Plain.ring_end l p === (p + 1Z + 2Z * Plain.number_at l p)} = Plain.ring_end_def l p
let (rings_from_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.rings_from l p n === (if n < 1Z then [] else Plain.corners_from l (p +
    1Z) (Plain.number_at l p) :: Plain.rings_from l (Plain.ring_end l p) (n - 1Z))} = Plain.rings_from_def l p n
let (rings_end_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.rings_end l p n === (if n < 1Z then p else Plain.rings_end l
    (Plain.ring_end l p) (n - 1Z))} = Plain.rings_end_def l p n
let (parts_from_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.parts_from l p n === (if n < 1Z then [] else Plain.rings_from l (p + 1Z)
    (Plain.number_at l p) :: Plain.parts_from l (Plain.rings_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z))} = Plain.parts_from_def l p n
let (parts_end_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.parts_end l p n === (if n < 1Z then p else Plain.parts_end l
    (Plain.rings_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z))} = Plain.parts_end_def l p n
let (sheds_from_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.sheds_from l p n === (if n < 1Z then [] else Plain.parts_from l (p + 1Z)
    (Plain.number_at l p) :: Plain.sheds_from l (Plain.parts_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z))} = Plain.sheds_from_def l p n
let (sheds_end_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.sheds_end l p n === (if n < 1Z then p else Plain.sheds_end l
    (Plain.parts_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z))} = Plain.sheds_end_def l p n
let (rings_fit_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.rings_fit l p n === (n = 0Z || (0Z < n && p < Plain.amount l && 0Z <=
    Plain.number_at l p && Plain.ring_end l p <= Plain.amount l && Plain.rings_fit l (Plain.ring_end l p) (n - 1Z)))} = Plain.rings_fit_def l p n
let (parts_fit_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.parts_fit l p n === (n = 0Z || (0Z < n && p < Plain.amount l &&
    Plain.rings_fit l (p + 1Z) (Plain.number_at l p) && Plain.parts_fit l (Plain.rings_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z)))} = Plain.parts_fit_def l p n
let (sheds_fit_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.sheds_fit l p n === (n = 0Z || (0Z < n && p < Plain.amount l &&
    Plain.parts_fit l (p + 1Z) (Plain.number_at l p) && Plain.sheds_fit l (Plain.parts_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z)))} = Plain.sheds_fit_def l p n
let (land_of_ @ total) (l : Bigint.t list) : {u : unit | Plain.land_of l === (Plain.sheds_from l 3Z (Plain.number_at l 2Z))} = Plain.land_of_def l
let (points_place_ @ total) (l : Bigint.t list) : {u : unit | Plain.points_place l === (Plain.sheds_end l 3Z (Plain.number_at l 2Z))} = Plain.points_place_def l
let (points_count_ @ total) (l : Bigint.t list) : {u : unit | Plain.points_count l === (Plain.number_at l (Plain.points_place l))} = Plain.points_count_def l
let (is_question_ @ total) (l : Bigint.t list) : {u : unit | Plain.is_question l === (let n = Plain.amount l in let v (i : t) = Plain.number_at l i in let section = v 0Z
    in (section = 2Z && 4Z <= n && Plain.sheds_fit l 3Z (v 2Z) && Plain.points_place l < n && 0Z <= Plain.points_count l && n = Plain.points_place l + 1Z + 2Z *
    Plain.points_count l) || (section = 3Z && 4Z <= n && Plain.inside 0Z (v 1Z) 1Z && Plain.inside 0Z (v 2Z) 1Z && n = 4Z + 5Z * v 3Z) || (section = 4Z && n = 4Z) ||
    (section = 5Z && 4Z <= n && Plain.inside 0Z (v 2Z) 1Z && n = 4Z + 9Z * v 3Z) || (section = 6Z && n = 3Z))} = Plain.is_question_def l
let (one_out_ @ total) (l : Bigint.t list) (p : Bigint.t) (step : Bigint.t) (low : Bigint.t) (high : Bigint.t) (but : Bigint.t) : {u : unit | Plain.one_out l p step low
    high but === (0Z < step && p < Plain.amount l && ((Plain.number_at l p <> but && not (Plain.inside low (Plain.number_at l p) high)) || Plain.one_out l (p + step)
    step low high but))} = Plain.one_out_def l p step low high but
let (thin_ring_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.thin_ring l p n === (1Z <= n && (Plain.number_at l p <= 2Z ||
    Plain.thin_ring l (Plain.ring_end l p) (n - 1Z)))} = Plain.thin_ring_def l p n
let (thin_part_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.thin_part l p n === (1Z <= n && (Plain.number_at l p <= 0Z ||
    Plain.thin_ring l (p + 1Z) (Plain.number_at l p) || Plain.thin_part l (Plain.rings_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z)))} = Plain.thin_part_def l p n
let (thin_shed_ @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.thin_shed l p n === (1Z <= n && (Plain.number_at l p <= 0Z ||
    Plain.thin_part l (p + 1Z) (Plain.number_at l p) || Plain.thin_shed l (Plain.parts_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z)))} = Plain.thin_shed_def l p n
let (off_map_ @ total) (c : Land_spec.corner) : {u : unit | Plain.off_map c === (c.x < -180_000_000_000_000_000Z || 180_000_000_000_000_000Z < c.x || c.y <
    -90_000_000_000_000_000Z || 90_000_000_000_000_000Z < c.y)} = Plain.off_map_def c
let (off_ring_ @ total) (r : Land_spec.ring) : {u : unit | Plain.off_ring r === (match r with [] -> false | c :: rest -> Plain.off_ring rest || Plain.off_map c)} =
    Plain.off_ring_def r
let (off_part_ @ total) (p : Land_spec.part) : {u : unit | Plain.off_part p === (match p with [] -> false | r :: rest -> Plain.off_part rest || Plain.off_ring r)} =
    Plain.off_part_def p
let (off_shed_ @ total) (o : Land_spec.shed) : {u : unit | Plain.off_shed o === (match o with [] -> false | p :: rest -> Plain.off_shed rest || Plain.off_part p)} =
    Plain.off_shed_def o
let (off_land_ @ total) (l : Land_spec.shed list) : {u : unit | Plain.off_land l === (match l with [] -> false | o :: rest -> Plain.off_land rest || Plain.off_shed o)} =
    Plain.off_land_def l
let (never_ @ total) (u : unit) : {u : unit | Plain.never u === (0Z)} = ()
let (gone_ @ total) (u : unit) : {u : unit | Plain.gone u === (-1_000_000_000_000_000_000Z)} = ()
let (any_ @ total) (l : Bigint.t list) (field : Bigint.t) (width : Bigint.t) (low : Bigint.t) (high : Bigint.t) : {u : unit | Plain.any l field width low high ===
    (Plain.one_out l (4Z + field) width low high (Plain.never ()))} = ()
let (some_ @ total) (l : Bigint.t list) (field : Bigint.t) (width : Bigint.t) (low : Bigint.t) (high : Bigint.t) : {u : unit | Plain.some l field width low high ===
    (Plain.one_out l (4Z + field) width low high (Plain.gone ()))} = ()
let (wrong_ @ total) (l : Bigint.t list) (why : Bigint.t) : {u : unit | Plain.wrong l why === (let v (i : t) = Plain.number_at l i in if why = 21Z then v 1Z < 0Z ||
    1_000_000_000_000Z < v 1Z else if why = 22Z then v 2Z = 0Z else if why = 23Z then Plain.thin_shed l 3Z (v 2Z) else if why = 24Z then Plain.off_land (Plain.land_of l)
    else if why = 25Z then Plain.one_out l (Plain.points_place l + 1Z) 2Z (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z (Plain.never ()) || Plain.one_out l
    (Plain.points_place l + 2Z) 2Z (-90_000_000_000_000_000Z) 90_000_000_000_000_000Z (Plain.never ()) else if why = 31Z then Plain.any l 0Z 5Z 0Z 1_000_000_000Z else if
    why = 32Z then Plain.any l 1Z 5Z 0Z 1Z else if why = 33Z then Plain.some l 2Z 5Z (-1_000_000_000_000Z) 1_000_000_000_000Z || Plain.some l 3Z 5Z 0Z
    1_000_000_000_000_000_000Z || Plain.some l 4Z 5Z 0Z 1_000_000_000_000_000_000Z else if why = 41Z then not (Plain.inside (-2_208_988_800Z) (v 1Z) 4_102_444_799Z) ||
    not (Plain.inside (-2_208_988_800Z) (v 2Z) 4_102_444_799Z) else if why = 42Z then not (Plain.inside (-50_400Z) (v 3Z) 50_400Z) else if why = 51Z then not
    (Plain.inside (-50_400Z) (v 1Z) 50_400Z) else if why = 52Z then Plain.any l 0Z 9Z 0Z 1_000_000_000Z else if why = 53Z then Plain.any l 1Z 9Z (-2_208_988_800Z)
    4_102_444_799Z || Plain.any l 2Z 9Z (-2_208_988_800Z) 4_102_444_799Z else if why = 54Z then Plain.any l 3Z 9Z 0Z 1_000_000_000Z || Plain.any l 4Z 9Z 0Z
    1_000_000_000Z || Plain.any l 5Z 9Z 0Z 1_000_000_000Z else if why = 55Z then Plain.some l 6Z 9Z 0Z 1_000_000_000_000_000_000Z || Plain.some l 7Z 9Z 0Z
    1_000_000_000_000_000_000Z || Plain.some l 8Z 9Z 0Z 1_000_000_000_000_000_000Z else if why = 61Z then not (Plain.inside (-25_567Z) (v 1Z) 47_481Z) || not
    (Plain.inside (-25_567Z) (v 2Z) 47_481Z) else false)} = Plain.wrong_def l why
let (last_reason_ @ total) (section : Bigint.t) : {u : unit | Plain.last_reason section === (if section = 2Z then 25Z else if section = 3Z then 33Z else if section = 4Z
    then 42Z else if section = 5Z then 55Z else 61Z)} = Plain.last_reason_def section
let (none_holds_ @ total) (l : Bigint.t list) (from : Bigint.t) (last : Bigint.t) : {u : unit | Plain.none_holds l from last === (last < from || (not (Plain.wrong l
    from) && Plain.none_holds l (from + 1Z) last))} = Plain.none_holds_def l from last
let (is_refused_ @ total) (l : Bigint.t list) (why : Bigint.t) : {u : unit | Plain.is_refused l why === (let first = 10Z * Plain.number_at l 0Z + 1Z in Plain.inside
    first why (Plain.last_reason (Plain.number_at l 0Z)) && Plain.wrong l why && Plain.none_holds l first (why - 1Z))} = Plain.is_refused_def l why
let (is_accepted_ @ total) (l : Bigint.t list) : {u : unit | Plain.is_accepted l === (Plain.none_holds l (10Z * Plain.number_at l 0Z + 1Z) (Plain.last_reason
    (Plain.number_at l 0Z)))} = Plain.is_accepted_def l
(* What the numbers of an answer have to be. *)
let (on_side_ @ total) (p : Land_spec.corner) (c : Land_spec.corner) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.on_side p c x y === ((y - p.y) * (c.x -
    p.x) = (x - p.x) * (c.y - p.y) && (x - p.x) * (x - c.x) <= 0Z && (y - p.y) * (y - c.y) <= 0Z)} = Plain_answers.on_side_def p c x y
let (passes_east_ @ total) (p : Land_spec.corner) (c : Land_spec.corner) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.passes_east p c x y === (let rise =
    c.y - p.y in ((p.y <= y && y < c.y) || (c.y <= y && y < p.y)) && 0Z < (p.x * rise + (y - p.y) * (c.x - p.x) - x * rise) * rise)} = Plain_answers.passes_east_def p c
    x y
let (last_corner_ @ total) (c : Land_spec.corner) (r : Land_spec.ring) : {u : unit | Plain_answers.last_corner c r === (match r with [] -> c | d :: rest ->
    Plain_answers.last_corner d rest)} = Plain_answers.last_corner_def c r
let (passing_ @ total) (p : Land_spec.corner) (r : Land_spec.ring) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.passing p r x y === (match r with [] -> 0Z |
    c :: rest -> Plain_answers.passing c rest x y + (if Plain_answers.passes_east p c x y then 1Z else 0Z))} = Plain_answers.passing_def p r x y
let (on_ring_ @ total) (p : Land_spec.corner) (r : Land_spec.ring) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.on_ring p r x y === (match r with [] ->
    false | c :: rest -> Plain_answers.on_ring c rest x y || Plain_answers.on_side p c x y)} = Plain_answers.on_ring_def p r x y
let (part_passing_ @ total) (p : Land_spec.part) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.part_passing p x y === (match p with [] -> 0Z | r :: rest ->
    Plain_answers.part_passing rest x y + (match r with [] -> 0Z | c :: later -> Plain_answers.passing (Plain_answers.last_corner c later) r x y))} =
    Plain_answers.part_passing_def p x y
let (part_side_ @ total) (p : Land_spec.part) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.part_side p x y === (match p with [] -> false | r :: rest ->
    Plain_answers.part_side rest x y || (match r with [] -> false | c :: later -> Plain_answers.on_ring (Plain_answers.last_corner c later) r x y))} =
    Plain_answers.part_side_def p x y
let (shed_point_ @ total) (o : Land_spec.shed) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.shed_point o x y === (match o with [] -> false | p :: rest ->
    Plain_answers.shed_point rest x y || Plain_answers.part_side p x y || Plain_answers.part_passing p x y mod 2Z = 1Z)} = Plain_answers.shed_point_def o x y
let (land_point_ @ total) (l : Land_spec.shed list) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.land_point l x y === (match l with [] -> false | o :: rest
    -> Plain_answers.land_point rest x y || Plain_answers.shed_point o x y)} = Plain_answers.land_point_def l x y
let (point_at_ @ total) (l : Bigint.t list) (i : Bigint.t) : {u : unit | Plain_answers.point_at l i === (let p = Plain.points_place l + 2Z * i - 1Z in ({ x =
    Plain.number_at l p; y = Plain.number_at l (p + 1Z) } : Land_spec.corner))} = Plain_answers.point_at_def l i
let (kind_is_ @ total) (l : Bigint.t list) (c : Land_spec.corner) (v : Bigint.t) : {u : unit | Plain_answers.kind_is l c v === (if Plain_answers.land_point
    (Plain.land_of l) c.x c.y then v = 1Z else (match Gap_spec.free_square (Plain.number_at l 1Z) (Plain.land_of l) c with Some _ -> v = 0Z | None -> v = 2Z))} =
    Plain_answers.kind_is_def l c v
let (kinds_are_ @ total) (l : Bigint.t list) (a : Bigint.t list) (i : Bigint.t) : {u : unit | Plain_answers.kinds_are l a i === (Plain.points_count l < i ||
    (Plain_answers.kind_is l (Plain_answers.point_at l i) (Plain.number_at a i) && Plain_answers.kinds_are l a (i + 1Z)))} = Plain_answers.kinds_are_def l a i
let (record_ @ total) (l : Bigint.t list) (k : Bigint.t) (i : Bigint.t) : {u : unit | Plain_answers.record l k i === (Plain.number_at l (5Z * k + i - 2Z))} =
    Plain_answers.record_def l k i
let (is_cut_off_ @ total) (l : Bigint.t list) (k : Bigint.t) : {u : unit | Plain_answers.is_cut_off l k === (Plain.number_at l 1Z = 1Z && Plain_answers.record l k 2Z =
    0Z)} = Plain_answers.is_cut_off_def l k
let (is_blank_ @ total) (l : Bigint.t list) (k : Bigint.t) : {u : unit | Plain_answers.is_blank l k === (Plain.number_at l 2Z = 0Z && Plain_answers.record l k 1Z = 0Z)}
    = Plain_answers.is_blank_def l k
let (is_left_ @ total) (l : Bigint.t list) (k : Bigint.t) : {u : unit | Plain_answers.is_left l k === (not (Plain_answers.is_cut_off l k) && not (Plain_answers.is_blank
    l k))} = Plain_answers.is_left_def l k
let (newer_ @ total) (l : Bigint.t list) (j : Bigint.t) (k : Bigint.t) : {u : unit | Plain_answers.newer l j k === (let more (i : t) = Plain_answers.record l k i <
    Plain_answers.record l j i in let same (i : t) = Plain_answers.record l j i = Plain_answers.record l k i in more 3Z || (same 3Z && more 4Z) || (same 3Z && same 4Z &&
    more 5Z) || (same 3Z && same 4Z && same 5Z && j < k))} = Plain_answers.newer_def l j k
let (no_newer_ @ total) (l : Bigint.t list) (k : Bigint.t) (j : Bigint.t) : {u : unit | Plain_answers.no_newer l k j === (Plain.number_at l 3Z < j || (not
    (Plain_answers.is_left l j && Plain_answers.record l j 1Z = Plain_answers.record l k 1Z && Plain_answers.newer l j k) && Plain_answers.no_newer l k (j + 1Z)))} =
    Plain_answers.no_newer_def l k j
let (marks_are_ @ total) (l : Bigint.t list) (a : Bigint.t list) (k : Bigint.t) : {u : unit | Plain_answers.marks_are l a k === (Plain.number_at l 3Z < k ||
    (Plain.number_at a k = (if Plain_answers.is_left l k && Plain_answers.no_newer l k 1Z then 1Z else 0Z) && Plain_answers.marks_are l a (k + 1Z)))} =
    Plain_answers.marks_are_def l a k
let (earlier_ @ total) (l : Bigint.t list) (k : Bigint.t) (j : Bigint.t) : {u : unit | Plain_answers.earlier l k j === (if j <= 1Z then 0Z else Plain_answers.earlier l k
    (j - 1Z) + (if Plain_answers.is_left l (j - 1Z) && Plain_answers.record l (j - 1Z) 1Z = Plain_answers.record l k 1Z then 1Z else 0Z))} = Plain_answers.earlier_def l
    k j
let (second_records_ @ total) (l : Bigint.t list) (k : Bigint.t) : {u : unit | Plain_answers.second_records l k === (if Plain.number_at l 3Z < k then 0Z else
    Plain_answers.second_records l (k + 1Z) + (if Plain_answers.is_left l k && Plain_answers.earlier l k k = 1Z then 1Z else 0Z))} = Plain_answers.second_records_def l k
let (blanks_ @ total) (l : Bigint.t list) (k : Bigint.t) : {u : unit | Plain_answers.blanks l k === (if Plain.number_at l 3Z < k then 0Z else Plain_answers.blanks l (k +
    1Z) + (if Plain_answers.is_blank l k && not (Plain_answers.is_cut_off l k) then 1Z else 0Z))} = Plain_answers.blanks_def l k
let (january_ @ total) (y : Bigint.t) : {u : unit | Plain_answers.january y === (365Z * y + (y - 1Z) / 4Z - (y - 1Z) / 100Z + (y - 1Z) / 400Z - 719_527Z)} =
    Plain_answers.january_def y
let (july_ @ total) (y : Bigint.t) : {u : unit | Plain_answers.july y === (365Z * y + y / 4Z - y / 100Z + y / 400Z - 719_346Z)} = Plain_answers.july_def y
let (shared_ @ total) (start : Bigint.t) (stop : Bigint.t) (shift : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.shared start stop shift y === (let opens =
    Plain_answers.july y * 86_400Z - shift in let next = Plain_answers.july (y + 1Z) * 86_400Z - shift in stop - start - (if start < opens then opens - start else 0Z) -
    (if next < stop then stop - next else 0Z))} = Plain_answers.shared_def start stop shift y
let (none_larger_ @ total) (start : Bigint.t) (stop : Bigint.t) (shift : Bigint.t) (y : Bigint.t) (from : Bigint.t) : {u : unit | Plain_answers.none_larger start stop
    shift y from === (2099Z < from || ((if from < y then Plain_answers.shared start stop shift from < Plain_answers.shared start stop shift y else Plain_answers.shared
    start stop shift from <= Plain_answers.shared start stop shift y) && Plain_answers.none_larger start stop shift y (from + 1Z)))} = Plain_answers.none_larger_def
    start stop shift y from
let (is_crop_year_ @ total) (start : Bigint.t) (stop : Bigint.t) (shift : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.is_crop_year start stop shift y === (1899Z
    <= y && y <= 2099Z && Plain_answers.none_larger start stop shift y 1899Z)} = Plain_answers.is_crop_year_def start stop shift y
let (item_ @ total) (l : Bigint.t list) (k : Bigint.t) (i : Bigint.t) : {u : unit | Plain_answers.item l k i === (Plain.number_at l (9Z * k + i - 6Z))} =
    Plain_answers.item_def l k i
let (item_part_ @ total) (l : Bigint.t list) (k : Bigint.t) (y : Bigint.t) : {u : unit | Plain_answers.item_part l k y === (Plain_answers.shared (Plain_answers.item l k
    2Z) (Plain_answers.item l k 3Z) (Plain.number_at l 1Z) y)} = Plain_answers.item_part_def l k y
let (is_of_ @ total) (l : Bigint.t list) (farm : Bigint.t) (y : Bigint.t) (k : Bigint.t) : {u : unit | Plain_answers.is_of l farm y k === (Plain_answers.item l k 1Z =
    farm && Plain_answers.item l k 1Z <> 0Z && Plain_answers.item l k 4Z <> 0Z && Plain_answers.item l k 2Z < Plain_answers.item l k 3Z && Plain_answers.is_crop_year
    (Plain_answers.item l k 2Z) (Plain_answers.item l k 3Z) (Plain.number_at l 1Z) y)} = Plain_answers.is_of_def l farm y k
let (stronger_ @ total) (l : Bigint.t list) (y : Bigint.t) (j : Bigint.t) (k : Bigint.t) : {u : unit | Plain_answers.stronger l y j k === (let p =
    Plain_answers.item_part l j y - Plain_answers.item_part l k y in let s = Plain_answers.item l j 7Z - Plain_answers.item l k 7Z in let start = Plain_answers.item l k
    2Z - Plain_answers.item l j 2Z in let one = if Plain.number_at l 2Z = 0Z then p else s in let two = if Plain.number_at l 2Z = 0Z then s else p in 0Z < one || (one =
    0Z && 0Z < two) || (one = 0Z && two = 0Z && 0Z < start) || (one = 0Z && two = 0Z && start = 0Z && j < k))} = Plain_answers.stronger_def l y j k
let (no_stronger_ @ total) (l : Bigint.t list) (farm : Bigint.t) (y : Bigint.t) (k : Bigint.t) (j : Bigint.t) : {u : unit | Plain_answers.no_stronger l farm y k j ===
    (Plain.number_at l 3Z < j || (not (Plain_answers.is_of l farm y j && Plain_answers.stronger l y j k) && Plain_answers.no_stronger l farm y k (j + 1Z)))} =
    Plain_answers.no_stronger_def l farm y k j
let (count_of_ @ total) (l : Bigint.t list) (farm : Bigint.t) (y : Bigint.t) (j : Bigint.t) : {u : unit | Plain_answers.count_of l farm y j === (if Plain.number_at l 3Z
    < j then 0Z else Plain_answers.count_of l farm y (j + 1Z) + (if Plain_answers.is_of l farm y j then 1Z else 0Z))} = Plain_answers.count_of_def l farm y j
let (is_day_ @ total) (l : Bigint.t list) (time : Bigint.t) (day : Bigint.t) : {u : unit | Plain_answers.is_day l time day === (let local = time + Plain.number_at l 1Z
    in day * 86_400Z <= local && local < day * 86_400Z + 86_400Z)} = Plain_answers.is_day_def l time day
let (line_is_ @ total) (l : Bigint.t list) (a : Bigint.t list) (farm : Bigint.t) (y : Bigint.t) (i : Bigint.t) : {u : unit | Plain_answers.line_is l a farm y i === (let
    v (j : t) = Plain.number_at a (i + j) in let k = v 2Z in v 0Z = farm && v 1Z = y && 1Z <= k && k <= Plain.number_at l 3Z && Plain_answers.is_of l farm y k &&
    Plain_answers.no_stronger l farm y k 1Z && v 3Z = Plain_answers.item l k 4Z && v 4Z = Plain_answers.item l k 5Z && v 5Z = Plain_answers.item l k 6Z && v 6Z =
    Plain_answers.item l k 7Z && v 7Z = Plain_answers.item l k 8Z && v 8Z = Plain_answers.item l k 9Z && Plain_answers.is_day l (Plain_answers.item l k 2Z) (v 9Z) &&
    Plain_answers.is_day l (Plain_answers.item l k 3Z) (v 10Z) && v 11Z = Plain_answers.item_part l k y && v 12Z = Plain_answers.count_of l farm y 1Z)} =
    Plain_answers.line_is_def l a farm y i
let (lines_are_ @ total) (l : Bigint.t list) (a : Bigint.t list) (farm : Bigint.t) (y : Bigint.t) (i : Bigint.t) : {u : unit | Plain_answers.lines_are l a farm y i ===
    (if 1_000_000_000Z < farm then Plain.amount a = i else if 2099Z < y then Plain_answers.lines_are l a (farm + 1Z) 1899Z i else if 1Z <= Plain_answers.count_of l farm
    y 1Z then Plain_answers.line_is l a farm y i && Plain_answers.lines_are l a farm (y + 1Z) (i + 13Z) else Plain_answers.lines_are l a farm (y + 1Z) i)} =
    Plain_answers.lines_are_def l a farm y i
let (windows_are_ @ total) (first : Bigint.t) (a : Bigint.t list) (n : Bigint.t) (w : Bigint.t) : {u : unit | Plain_answers.windows_are first a n w === (n <= w || (let
    day = first + 364Z * w in let p = 2Z + 3Z * w in let y = Plain.number_at a (p + 2Z) in Plain.number_at a p = day && Plain.number_at a (p + 1Z) = day + 364Z &&
    Plain_answers.january y <= day && day < Plain_answers.january (y + 1Z) && Plain_answers.windows_are first a n (w + 1Z)))} = Plain_answers.windows_are_def first a n w
let (dates_are_ @ total) (first : Bigint.t) (a : Bigint.t list) (p : Bigint.t) (n : Bigint.t) (j : Bigint.t) : {u : unit | Plain_answers.dates_are first a p n j === (n
    <= j || (Plain.number_at a (p + j) = first + 14Z * j && Plain_answers.dates_are first a p n (j + 1Z)))} = Plain_answers.dates_are_def first a p n j
let (series_is_ @ total) (first : Bigint.t) (last : Bigint.t) (a : Bigint.t list) : {u : unit | Plain_answers.series_is first last a === (let n = Plain.number_at a 1Z in
    let dates = if n = 0Z then 0Z else 26Z * n + 1Z in 0Z <= n && (n = 0Z || first + 364Z * n <= last) && last < first + 364Z * n + 364Z && Plain.amount a = 3Z + 3Z * n
    + dates && Plain_answers.windows_are first a n 0Z && Plain.number_at a (2Z + 3Z * n) = first + 364Z * n && Plain_answers.dates_are first a (3Z + 3Z * n) dates 0Z)} =
    Plain_answers.series_is_def first last a
let (answer_says_ @ total) (l : Bigint.t list) (a : Bigint.t list) : {u : unit | Plain_answers.answer_says l a === (let v (i : t) = Plain.number_at l i in let section =
    v 0Z in Plain.number_at a 0Z = 0Z && (if section = 2Z then Plain.amount a = 1Z + Plain.points_count l && Plain_answers.kinds_are l a 1Z else if section = 3Z then
    Plain.amount a = v 3Z + 3Z && Plain_answers.marks_are l a 1Z && Plain.number_at a (v 3Z + 1Z) = Plain_answers.second_records l 1Z && Plain.number_at a (v 3Z + 2Z) =
    Plain_answers.blanks l 1Z else if section = 4Z then (if v 2Z <= v 1Z then Plain.amount a = 2Z && Plain.number_at a 1Z = 0Z else Plain.amount a = 4Z &&
    Plain.number_at a 1Z = 1Z && Plain_answers.is_crop_year (v 1Z) (v 2Z) (v 3Z) (Plain.number_at a 2Z) && Plain.number_at a 3Z = Plain_answers.shared (v 1Z) (v 2Z) (v
    3Z) (Plain.number_at a 2Z)) else if section = 5Z then Plain_answers.lines_are l a 1Z 1899Z 1Z else Plain_answers.series_is (v 1Z) (v 2Z) a))} =
    Plain_answers.answer_says_def l a
(* One line, and all lines. *)
let (line_right_ @ total) (t : Text_spec.text) (out : Text_spec.text) : {u : unit | Whole_laws.line_right t out === (let v = Text_laws.values (Text_spec.cut t) in let a
    = Text_laws.values (Text_spec.cut (Text_laws.bare out)) in Text_laws.one_line out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out)
    (Text_spec.cut (Text_laws.bare out)) && Text_laws.neat 0 out && not (Text_laws.some_bad (Text_spec.cut (Text_laws.bare out))) && (if not (Plain.is_question v) then a
    === [ 2Z ] else if Plain.is_accepted v then Plain_answers.answer_says v a else Plain.amount a = 1Z && Plain.is_refused v (Plain.number_at a 0Z)))} =
    Whole_laws.line_right_def t out
let (all_right_ @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {u : unit | Whole_laws.all_right l out === (match l, out with [], [] -> true | t :: l, o
    :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false)} = Whole_laws.all_right_def l out
(* Of several reasons the one with the smallest number is given: when [why] is given and [other] holds too, one of the same section, then [other] is not
   smaller. *)
let (smallest @ total) (l : Bigint.t list) (why : {w : Bigint.t | Plain.is_refused l w}) (other : {w : Bigint.t | 10Z * Plain.number_at l 0Z + 1Z <= w && Plain.wrong l w}) : {u : unit | why <= other} =
  Unique_laws.smallest l why other
END
voxc=$native/areas/voxc; cmx=(); own=(); shared=(); strict="-O3 -w +228-222 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) are no mistake.
for m in $(cat $here/order.txt); do
  b=${m##*/}; cmx+=($b.cmx)
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    */*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp $here/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp $here/run.ml $out/; cd $out; $voxc $strict -c contract.ml
# Every function is total, also one that nothing uses.
$python -I $native/$here/marks.py "${own[@]}" contract.ml -- "${shared[@]}"
[ "$ONLY" != proof ] || finish
$voxc $strict "${cmx[@]}" run.ml -o $here
for t in examples effects runner_test; do $python -I -B $native/$here/$t.py $out/$here; done
finish
