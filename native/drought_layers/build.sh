#!/bin/bash -p
# Checks everything, links the runner to native/build/drought_layers/drought_layers, and tests it. order.txt has the files in their order: vox/ is the
# array library of Vox, zones/, ground/ and overlaps/ are those folders of native, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no words. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. No tool is looked for in a folder that the caller names. [-p] keeps bash from reading BASH_ENV and from taking functions out of the
# settings.
[ $# = 0 ] || { echo "build.sh takes no words"; exit 1; }
case "$HOME$TMPDIR$PATH$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting of build.sh has a line feed"; exit 1 ;; esac
path=/opt/homebrew/bin:/usr/bin:/bin
strange=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -v -x -E 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$strange" ] || [ "$PATH" != "$path" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH="$path" VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0"
fi
set -e; cd "$(dirname "$0")/.."; mkdir -p build/drought_layers; native=$PWD; out=$native/build/drought_layers; vox=$native/../.tools/vox; here=drought_layers
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
while IFS= read -r line; do
  known=${line%% *}; file=${line#* }  # with a blank at the end of the name, if there is one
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
# No name in order.txt leads to another folder, and all files with a statement are there.
if grep -vE '^((vox|zones|ground|overlaps)/)?[a-z_]+$' $here/order.txt; then echo "order.txt has a name that is not allowed"; exit 1; fi
# A name of a module means one file only: no two files have the same name, none has that of a module of the compiler, and no file of this folder holds a
# module, also one without a name, but for the short name View. Else a module in an opened file could stand in front of the program that the contract
# speaks of.
twice=$(sed 's#.*/##' $here/order.txt | sort | uniq -d); [ -z "$twice" ] || { echo "two files have one name: $twice"; exit 1; }
library=$("$VOX" -where)
for m in $(cat $here/order.txt) run words contract; do
  b=${m##*/}; { [ ! -e "$library/$b.cmi" ] && [ -z "$(find "$library" -maxdepth 1 -iname "stdlib__$b.cmi")" ]; } || { echo "$b has the name of a module of the compiler"; exit 1; }
  case $m in */* | contract) ;; *) if grep -HnE '\<(module|include|functor|struct|sig)\>' $here/$m.ml | grep -v ':module View = Vox_string_view$'; then echo "a file of the proof holds a module"; exit 1; fi ;; esac
done
if grep -qxE 'run|words|contract' $here/order.txt; then echo "run, words or contract is in order.txt"; exit 1; fi
for m in figure_spec geometry_spec map_spec question_spec text_spec program plain plain_figures plain_maps text_laws figure_laws answer_laws tile_laws sense_laws unique_laws whole_laws same_laws; do
  grep -qx $m $here/order.txt || { echo "$m is not in order.txt"; exit 1; }
done
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
common=$(grep -E '^(zones|ground|overlaps)/' $here/order.txt)
compiled=$(echo "^native/$here/"; sed 's#.*#^native/&\\.ml:#' <<< "$common")
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# Attributes are the four in use here, written in one way, and there are no extensions.
for m in $(grep -v / $here/order.txt) run words; do
  if sed -E 's/\[@def( transparent)?\]|\[@@decreases |\[@@inductive\]//g' $here/$m.ml | grep -nE '\[[[:space:]]*[@%]|\{%|\[$'; then echo "$m.ml has an attribute or an extension that is not allowed"; exit 1; fi
done
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of its ten files; any other text ends the build.
arrays=$(for m in $(grep '^vox/' $here/order.txt); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The five shared files. area_spec.ml is what the theorems of native/overlaps/lean speak of, and both statements of this folder take the area from it.
shared_sum=$(for m in $common; do cat $m.ml; done | shasum -a 256)
[ "${shared_sum%% *}" = 143f3e38fa2e77b0ac52e2552fd60cdf12dc1d3656a80c0504cc73d8ad368cf2 ] || { echo "a shared file has changed: $shared_sum"; exit 1; }
# What the words of the second statement mean. This is a part of the contract below, in a file of its own because of its length.
words=$(shasum -a 256 $here/words.ml); [ "${words%% *}" = 04965627ea14cdfdcf5d6e6dd2dff76494a2f3ca3787d3c0dc129e370ef9cc73 ] || { echo "words.ml has changed: $words"; exit 1; }
# A compiled file from another build could stand for one that is gone.
rm -f $out/*.cm* $out/*.o $out/$here
cat > $out/contract.ml <<'END'
(* What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. All names are full and nothing is opened: a module
   inside a file of the proof could otherwise stand in front of the program. *)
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
(* and no other lines are. *)
let (no_other @ total) (l : int list list) (x : {x : int list list | Whole_laws.all_right l x}) (y : {y : int list list | Whole_laws.all_right l y}) :
    {u : unit | x === y} = Same_laws.only_one l x y

(* What both statements share, fixed by what it does. Texts are put together, and numbers divided. *)
let (together_is @ total) (c : int) (a : int list) (b : int list) (l : int list list) :
    {u : unit | Text_spec.append [] b === b && Text_spec.append (c :: a) b === c :: Text_spec.append a b && Text_spec.together [] === []
      && Text_spec.together (a :: l) === Text_spec.append a (Text_spec.together l)} =
  Text_spec.append_def [] b; Text_spec.append_def (c :: a) b; Text_spec.together_def []; Text_spec.together_def (a :: l)
let (divided @ total) (x : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s}) (q : Bigint.t) :
    {u : unit | (Bigint.( / ) x s = q) === (Bigint.( <= ) (Bigint.( * ) q s) x && Bigint.( < ) x (Bigint.( + ) (Bigint.( * ) q s) s))
      && Bigint.( mod ) x s = Bigint.( - ) x (Bigint.( * ) (Bigint.( / ) x s) s)} = Tile_laws.between x s q
(* The premises below are written in numbers, and a point, a side and an outline are given by plain numbers and lists. No type or word of the laws
   stands in front of an input, so a law for fewer inputs is seen here. *)
let ( <= ) = Bigint.( <= )
let ( < ) = Bigint.( < )
let ( + ) = Bigint.( + )
let ( - ) = Bigint.( - )
let ( * ) = Bigint.( * )
let[@def transparent] sized (side : Bigint.t) (x0 : Bigint.t) (y0 : Bigint.t) : bool =
  2Z <= side && side <= 100_000_000_000_000_000_000Z && Bigint.( mod ) side 2Z = 0Z && -100_000_000_000_000_000_000_000Z <= x0 && x0 <= 100_000_000_000_000_000_000_000Z
  && -100_000_000_000_000_000_000_000Z <= y0 && y0 <= 100_000_000_000_000_000_000_000Z
let (is_sized @ total) (side : Bigint.t) (x0 : Bigint.t) (y0 : {y0 : Bigint.t | sized side x0 y0}) : {u : unit | not (Plain.odd_grid side x0 y0)} =
  Plain.odd_grid_def side x0 y0; Plain.far_off_def x0; Plain.far_off_def y0
let[@def transparent] side_from (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by : Bigint.t) : Geometry_spec.edge = { Geometry_spec.a = { Area_spec.x = ax; y = ay }; b = { Area_spec.x = bx; y = by } }
(* A pixel is touched exactly when its centre is in the outline or a point of a side is strictly within its square. The point is (x / n, y / n), k / n of
   the way from the end (ax, ay) of the side to the end (bx, by). *)
let (touched @ total) (l : {l : Bigint.t list | sized (Plain.number_at l 2Z) (Plain.number_at l 3Z) (Plain.number_at l 4Z)}) (o : Area_spec.corner list list list) (p : Bigint.t)
    (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by : Bigint.t) (k : Bigint.t) (n : Bigint.t) (x : Bigint.t)
    (y : {y : Bigint.t | Sense_laws.on_side o (side_from ax ay bx by) k n x y && Sense_laws.strictly_within l p n x y}) : {u : unit | Plain_maps.is_touched l o p} =
  is_sized (Plain.number_at l 2Z) (Plain.number_at l 3Z) (Plain.number_at l 4Z); Sense_laws.touched_so l o p { Sense_laws.side = side_from ax ay bx by; k; n; x; y }
let (touched_there @ total) (l : {l : Bigint.t list | sized (Plain.number_at l 2Z) (Plain.number_at l 3Z) (Plain.number_at l 4Z)}) (o : Area_spec.corner list list list) (p : {p : Bigint.t | Plain_maps.is_touched l o p}) :
    {r : Sense_laws.point option | match r with None -> Plain_maps.centre_is_in l o p | Some w -> Sense_laws.on_side o w.side w.k w.n w.x w.y && Sense_laws.strictly_within l p w.n w.x w.y} =
  ghost_ (is_sized (Plain.number_at l 2Z) (Plain.number_at l 3Z) (Plain.number_at l 4Z)); if Plain_maps.centre_is_in l o p then None else Some (Sense_laws.touched_by l o p)
let (touched_centre @ total) (l : Bigint.t list) (o : Area_spec.corner list list list) (p : {p : Bigint.t | Plain_maps.centre_is_in l o p}) : {u : unit | Plain_maps.is_touched l o p} = Plain_maps.is_touched_def l o p
(* A pixel is in the mask exactly when a point of the outline, (px / m, py / m), and one of its square, (u / m, v / m), are at most the reach apart. The
   first is in the outline, or in [masked_side] k / m of the way along a side. *)
let (masked @ total) (l : {l : Bigint.t list | sized (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z) && 0Z <= Plain.number_at l 4Z}) (o : Area_spec.corner list list list) (r : Bigint.t) (c : Bigint.t)
    (m : Bigint.t) (px : Bigint.t) (py : Bigint.t) (u : Bigint.t) (v : {v : Bigint.t | Sense_laws.is_close l o r c { Sense_laws.on = None; m; px; py; u; v }}) : {w : unit | Plain_maps.near_enough l o r c} =
  is_sized (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z); Sense_laws.near_so l o r c { Sense_laws.on = None; m; px; py; u; v }
let (masked_side @ total) (l : {l : Bigint.t list | sized (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z) && 0Z <= Plain.number_at l 4Z}) (o : Area_spec.corner list list list) (r : Bigint.t) (c : Bigint.t)
    (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by : Bigint.t) (k : Bigint.t) (m : Bigint.t) (px : Bigint.t) (py : Bigint.t) (u : Bigint.t)
    (v : {v : Bigint.t | Sense_laws.is_close l o r c { Sense_laws.on = Some { Sense_laws.side = side_from ax ay bx by; k; n = m; x = px; y = py }; m; px; py; u; v }}) : {w : unit | Plain_maps.near_enough l o r c} =
  is_sized (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z);
  Sense_laws.near_so l o r c { Sense_laws.on = Some { Sense_laws.side = side_from ax ay bx by; k; n = m; x = px; y = py }; m; px; py; u; v }
let (masked_there @ total) (l : {l : Bigint.t list | sized (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z) && 0Z <= Plain.number_at l 4Z}) (o : Area_spec.corner list list list) (r : Bigint.t)
    (c : {c : Bigint.t | Plain_maps.near_enough l o r c}) : {w : Sense_laws.close | Sense_laws.is_close l o r c w} =
  ghost_ (is_sized (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z)); Sense_laws.near_by l o r c
(* Between a point in an outline and one that is not in it is always a point of a side. [way m a b k] / m is the number k / m of the way from a to b. *)
let[@def transparent] way (m : Bigint.t) (a : Bigint.t) (b : Bigint.t) (k : Bigint.t) : Bigint.t = m * a + k * (b - a)
let (parted_there @ total) (o : Area_spec.corner list list list) (n : Bigint.t) (px : Bigint.t) (py : Bigint.t) (qx : Bigint.t)
    (qy : {qy : Bigint.t | not (Plain_maps.is_in (Plain_maps.outline_times n o) px py === Plain_maps.is_in (Plain_maps.outline_times n o) qx qy)}) :
    {w : Sense_laws.passage | Plain_maps.is_side o w.through && 0Z < w.m && 0Z <= w.at && w.at <= w.m && 0Z <= w.of_way && w.of_way <= w.m
      && way w.m px qx w.of_way = n * way w.m w.through.a.x w.through.b.x w.at && way w.m py qy w.of_way = n * way w.m w.through.a.y w.through.b.y w.at} =
  Sense_laws.parted o n { Area_spec.x = px; y = py } { Area_spec.x = qx; y = qy }

(* The premises hold for inputs of any size. Every grid in the limits of the rule is one of [sized], behind any numbers and in front of any. *)
let (grids_met @ total) (first : Bigint.t) (claim : Bigint.t) (side : Bigint.t) (x0 : Bigint.t) (y0 : Bigint.t) (rest : Bigint.t list) :
    {u : unit | (let l = first :: claim :: side :: x0 :: y0 :: rest in Plain.number_at l 2Z = side && Plain.number_at l 3Z = x0 && Plain.number_at l 4Z = y0)
      && (let l = first :: side :: x0 :: y0 :: claim :: rest in Plain.number_at l 1Z = side && Plain.number_at l 2Z = x0 && Plain.number_at l 3Z = y0 && Plain.number_at l 4Z = claim)} =
  let at (a : Bigint.t) (r : Bigint.t list) (i : {i : Bigint.t | 0Z <= i}) : {u : unit | Plain.number_at (a :: r) i = (if i = 0Z then a else Plain.number_at r (i - 1Z))} = Plain.number_at_def (a :: r) i in
  let a = claim :: side :: x0 :: y0 :: rest in let b = side :: x0 :: y0 :: rest in let c = x0 :: y0 :: rest in let d = y0 :: rest in
  at first a 2Z; at first a 3Z; at first a 4Z; at claim b 1Z; at claim b 2Z; at claim b 3Z; at side c 0Z; at side c 1Z; at side c 2Z; at x0 d 0Z; at x0 d 1Z; at y0 rest 0Z;
  let a = side :: x0 :: y0 :: claim :: rest in let b = x0 :: y0 :: claim :: rest in let c = y0 :: claim :: rest in let d = claim :: rest in
  at first a 1Z; at first a 2Z; at first a 3Z; at first a 4Z; at side b 0Z; at side b 1Z; at side b 2Z; at side b 3Z; at x0 c 0Z; at x0 c 1Z; at x0 c 2Z; at y0 d 0Z; at y0 d 1Z; at claim rest 0Z
(* A pixel is touched by a side of any length and direction through its middle: from the middle this far east and north, and as far back. *)
let (middle_met @ total) (x : Bigint.t) (y : Bigint.t) (east : Bigint.t) (north : Bigint.t) :
    {u : unit | Sense_laws.on_side [ [ [ { Area_spec.x = x - east; y = y - north }; { Area_spec.x = x + east; y = y + north } ] ] ] (side_from (x - east) (y - north) (x + east) (y + north)) 1Z 2Z (2Z * x) (2Z * y)} =
  let a = { Area_spec.x = x - east; y = y - north } in let b = { Area_spec.x = x + east; y = y + north } in let e = side_from (x - east) (y - north) (x + east) (y + north) in
  let r = [ a; b ] in let p = [ r ] in let o = [ p ] in Sense_laws.on_side_def o e 1Z 2Z (2Z * x) (2Z * y); Plain_maps.is_side_def o e; Plain_maps.is_side_def [] e; Plain_maps.part_side_def p e; Plain_maps.part_side_def [] e;
  Plain_maps.side_of_def (Plain_maps.last_corner a [ b ]) r e; Plain_maps.side_of_def a [ b ] e; Plain_maps.side_of_def b [] e
let (touched_met @ total) (l : {l : Bigint.t list | sized (Plain.number_at l 2Z) (Plain.number_at l 3Z) (Plain.number_at l 4Z)}) (p : Bigint.t) (east : Bigint.t) (north : Bigint.t) :
    {u : unit | let s = Plain.number_at l 2Z in let across = Plain.number_at l 6Z in
      let x = Plain.number_at l 3Z + Bigint.( mod ) p across * s + Bigint.( / ) s 2Z in let y = Plain.number_at l 4Z - Bigint.( / ) p across * s - Bigint.( / ) s 2Z in
      Plain_maps.is_touched l [ [ [ { Area_spec.x = x - east; y = y - north }; { Area_spec.x = x + east; y = y + north } ] ] ] p} =
  let s = Plain.number_at l 2Z in let across = Plain.number_at l 6Z in
  let x = Plain.number_at l 3Z + Bigint.( mod ) p across * s + Bigint.( / ) s 2Z in let y = Plain.number_at l 4Z - Bigint.( / ) p across * s - Bigint.( / ) s 2Z in
  let o = [ [ [ { Area_spec.x = x - east; y = y - north }; { Area_spec.x = x + east; y = y + north } ] ] ] in
  middle_met x y east north; Sense_laws.strictly_within_def l p 2Z (2Z * x) (2Z * y); touched l o p (x - east) (y - north) (x + east) (y + north) 1Z 2Z (2Z * x) (2Z * y)
(* A pixel is near such a side whose middle is exactly the reach to the east of the pixel's corner, for every reach. *)
let (masked_met @ total) (l : {l : Bigint.t list | sized (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z) && 0Z <= Plain.number_at l 4Z}) (r : Bigint.t) (c : Bigint.t) (east : Bigint.t) (north : Bigint.t) :
    {w : unit | let s = Plain.number_at l 1Z in let x = Plain.number_at l 2Z + c * s + s + Plain.number_at l 4Z in let y = Plain.number_at l 3Z - r * s in
      Plain_maps.near_enough l [ [ [ { Area_spec.x = x - east; y = y - north }; { Area_spec.x = x + east; y = y + north } ] ] ] r c} =
  let s = Plain.number_at l 1Z in let far = Plain.number_at l 4Z in let x = Plain.number_at l 2Z + c * s + s + far in let y = Plain.number_at l 3Z - r * s in
  let o = [ [ [ { Area_spec.x = x - east; y = y - north }; { Area_spec.x = x + east; y = y + north } ] ] ] in let u = 2Z * (x - far) in
  middle_met x y east north;
  let w = { Sense_laws.on = Some { Sense_laws.side = side_from (x - east) (y - north) (x + east) (y + north); k = 1Z; n = 2Z; x = 2Z * x; y = 2Z * y }; m = 2Z; px = 2Z * x; py = 2Z * y; u; v = 2Z * y } in
  Sense_laws.is_close_def l o r c w; masked_side l o r c (x - east) (y - north) (x + east) (y + north) 1Z 2Z (2Z * x) (2Z * y) u (2Z * y)
let (signed @ total) (v : Bigint.t) (q : {q : Bigint.t | not (q = 0Z)}) : {u : unit | (0Z < v * q * q) === (0Z < v)} =
  let square (q : {q : Bigint.t | not (q = 0Z)}) : {u : unit | 0Z < q * q} = () in square q;
  let up (v : {v : Bigint.t | 0Z < v}) (w : {w : Bigint.t | 0Z < w}) : {u : unit | 0Z < v * w} = () in
  let same (v : Bigint.t) : {u : unit | v * q * q = v * (q * q) && (0Z - v) * (q * q) = 0Z - v * (q * q)} = () in same v;
  if 0Z < v then up v (q * q) else if v < 0Z then up (0Z - v) (q * q) else ()
(* A square of any size has its middle in it and not the point as far again to the east of its side, over any n. So the premises of [touched_centre],
   of [masked] and of [parted_there] are met. *)
let (square_met @ total) (n : {n : Bigint.t | 0Z < n}) (x : Bigint.t) (y : Bigint.t) (d : {d : Bigint.t | 0Z < d}) :
    {u : unit | let o = Plain_maps.outline_times n [ [ [ { Area_spec.x = x - d; y = y - d }; { Area_spec.x = x + d; y = y - d }; { Area_spec.x = x + d; y = y + d }; { Area_spec.x = x - d; y = y + d } ] ] ] in
      Plain_maps.is_in o (n * x) (n * y) && not (Plain_maps.is_in o (n * (x + 2Z * d)) (n * y))} =
  let sw = { Area_spec.x = x - d; y = y - d } in let se = { Area_spec.x = x + d; y = y - d } in let ne = { Area_spec.x = x + d; y = y + d } in let nw = { Area_spec.x = x - d; y = y + d } in
  let t (c : Area_spec.corner) (r : Area_spec.corner list) : {u : unit | Plain_maps.ring_times n (c :: r) === { Area_spec.x = n * c.Area_spec.x; y = n * c.Area_spec.y } :: Plain_maps.ring_times n r} = Plain_maps.ring_times_def n (c :: r) in
  let ring = [ sw; se; ne; nw ] in Plain_maps.outline_times_def n [ [ ring ] ]; Plain_maps.outline_times_def n []; Plain_maps.part_times_def n [ ring ]; Plain_maps.part_times_def n [];
  t sw [ se; ne; nw ]; t se [ ne; nw ]; t ne [ nw ]; t nw []; Plain_maps.ring_times_def n [];
  let w = n * x - n * d in let e = n * x + n * d in let s = n * y - n * d in let h = n * y + n * d in
  let a = { Area_spec.x = w; y = s } in let b = { Area_spec.x = e; y = s } in let f = { Area_spec.x = e; y = h } in let g = { Area_spec.x = w; y = h } in
  let big = ghost_ (n * d) in
  let upright (at : Bigint.t) (z : Bigint.t) (from : Bigint.t) (upto : {u : Bigint.t | 0Z < big && ((from = s && u = h) || (from = h && u = s))}) :
      {u : unit | Plain_maps.passes_east { Area_spec.x = at; y = from } { Area_spec.x = at; y = upto } z (n * y) === (z < at)} =
    Plain_maps.passes_east_def { Area_spec.x = at; y = from } { Area_spec.x = at; y = upto } z (n * y); signed (at - z) (upto - from);
    let by_rise (q : Bigint.t) : {u : unit | (at * q + (n * y - from) * (at - at) - z * q) * q = (at - z) * q * q} = () in by_rise (upto - from) in
  let flat (h : {h : Bigint.t | h <> n * y}) (u : Bigint.t) (v : Bigint.t) (z : Bigint.t) : {r : unit | not (Plain_maps.passes_east { Area_spec.x = u; y = h } { Area_spec.x = v; y = h } z (n * y))} =
    Plain_maps.passes_east_def { Area_spec.x = u; y = h } { Area_spec.x = v; y = h } z (n * y) in
  let count (z : Bigint.t) : {u : unit | Plain_maps.is_in [ [ [ a; b; f; g ] ] ] z (n * y) === (w <= z && z < e)} =
    let r = [ a; b; f; g ] in Plain_maps.is_in_def [ [ r ] ] z (n * y); Plain_maps.is_in_def [] z (n * y); Plain_maps.part_passing_def [ r ] z (n * y); Plain_maps.part_passing_def [] z (n * y);
    Plain_maps.last_corner_def a [ b; f; g ]; Plain_maps.last_corner_def b [ f; g ]; Plain_maps.last_corner_def f [ g ]; Plain_maps.last_corner_def g [];
    Plain_maps.passing_def g r z (n * y); Plain_maps.passing_def a [ b; f; g ] z (n * y); Plain_maps.passing_def b [ f; g ] z (n * y); Plain_maps.passing_def f [ g ] z (n * y); Plain_maps.passing_def g [] z (n * y);
    upright w z h s; flat s w e z; upright e z s h; flat h e w z in
  count (n * x); count (n * (x + 2Z * d))
(* What is read back: missing only for a missing value, and for a number that was kept at most 1 / (2 scale) from p / q. Which half, kind and limit it is
   is chosen by numbers here, so each of them is spoken of. *)
let[@def transparent] half_of (up : bool) : Figure_spec.half = if up then Figure_spec.Upward else Figure_spec.Even
let[@def transparent] kind_of (unsigned : bool) : Figure_spec.kind = if unsigned then Figure_spec.Uint16 else Figure_spec.Int16
let[@def transparent] limit_of (which : Bigint.t) (a : Bigint.t) (b : Bigint.t) : Figure_spec.limit =
  if which = 1Z then Figure_spec.Below (a, b) else if which = 2Z then Figure_spec.Upto (a, b) else Figure_spec.No_limit
let[@def transparent] off (k : Bigint.t) (q : Bigint.t) (p : Bigint.t) (scale : Bigint.t) : Bigint.t = 2Z * (k * q) - 2Z * (p * scale)
let (read_again @ total) (up : bool) (unsigned : bool) (scale : {s : Bigint.t | 0Z < s}) (which : Bigint.t) (a : Bigint.t) (b : Bigint.t) (p : Bigint.t) (q : {q : Bigint.t | 0Z < q}) :
    {u : unit | let s = Figure_spec.store (half_of up) (kind_of unsigned) scale (limit_of which a b) (Figure_spec.Over (p, q)) in
      Figure_spec.read_back (kind_of unsigned) scale s.number === Figure_spec.Over (s.number, scale)
      && (match s.word with Figure_spec.Kept -> 0Z - q <= off s.number q p scale && off s.number q p scale <= q | _ -> true)} =
  Figure_laws.back_near (half_of up) (kind_of unsigned) scale (limit_of which a b) p q
let (missing_again @ total) (up : bool) (unsigned : bool) (scale : Bigint.t) (which : Bigint.t) (a : Bigint.t) (b : Bigint.t) :
    {u : unit | let s = Figure_spec.store (half_of up) (kind_of unsigned) scale (limit_of which a b) Figure_spec.No_number in
      Figure_spec.read_back (kind_of unsigned) scale s.number === Figure_spec.No_number && not s.moved} =
  Figure_laws.back_missing (half_of up) (kind_of unsigned) scale (limit_of which a b)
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
cp $here/run.ml $here/words.ml $out/; cd $out; $voxc $strict -c contract.ml words.ml
# Every function is total, also one that nothing uses.
"$python" -I $native/$here/marks.py "${own[@]}" contract.ml -- words.ml "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o $here
for t in examples effects runner_test; do "$python" -I -B $native/$here/$t.py $out/$here; done
finish
