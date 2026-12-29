#!/bin/bash -p
# Checks everything, links the runner to native/build/recharge/recharge, and tests it. order.txt has the files in their order: vox/ is the array
# library of Vox, zones/ is native/zones, and the others are in this folder.
#   ONLY=proof   no program and no tests
#   VOX          another compiler, which needs OTHER_VOX=1 when its checksum is not the known one; the last line then says so
#   PYTHON       another interpreter, which needs OTHER_VOX=1 too
# It takes no words. When it finds a setting of the caller's besides these, HOME and TMPDIR, or another PATH than its own, it runs itself again without
# them. No tool is looked for in a folder that the caller names. [-p] keeps bash from reading BASH_ENV and from taking functions out of the settings.
[ $# = 0 ] || { echo "build.sh takes no words"; exit 1; }
case "$HOME$TMPDIR$PATH$VOX$PYTHON$ONLY$OTHER_VOX" in *$'\n'*) echo "a setting has a line break"; exit 1 ;; esac
unset CDPATH; path=/opt/homebrew/bin:/usr/bin:/bin
more=$(/usr/bin/env | /usr/bin/sed 's/=.*//' | /usr/bin/grep -Evx 'HOME|TMPDIR|PATH|VOX|PYTHON|ONLY|OTHER_VOX|PWD|OLDPWD|SHLVL|_|__CF_USER_TEXT_ENCODING')
if [ -n "$more" ] || [ "$PATH" != "$path" ]; then
  exec /usr/bin/env -i HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" PATH="$path" VOX="$VOX" PYTHON="$PYTHON" ONLY="$ONLY" OTHER_VOX="$OTHER_VOX" /bin/bash -p "$0"
fi
set -e; cd "$(dirname "$0")/.."; mkdir -p build/recharge; native=$PWD; out=$native/build/recharge; vox=$native/../.tools/vox
export VOX=${VOX:-$vox/_install/bin/ocamlopt} PYTHONDONTWRITEBYTECODE=1
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls
# it with the two extensions, and the solver, which the compiler looks for by its name.
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX"); other=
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
files="vox/vox_sequence vox/vox_int_sequence vox/vox_iarray vox/vox_string_view vox/borrow_iarray vox/vox_real zones/real_spec zones/walk_spec zones/maps_spec letters_spec yield_spec rock_spec fraction_spec region_spec raster_spec stream_spec read_spec question_spec text_spec scan put_spec bytes_spec potential_spec clart_spec heights_spec yield_plain rock_plain raster_plain stream_plain plain text_laws bytes_plain potential_plain clart_plain heights_plain put_laws yield_laws rock_laws region_laws real_laws share_laws bytes_laws bytes_read potential potential_laws clart clart_laws heights heights_laws stream raster answer program raster_laws touch_laws stream_laws plain_laws whole_laws same_laws"
[ "$(tr '\n' ' ' < recharge/order.txt)" = "$files " ] || { echo "order.txt has other files than build.sh"; exit 1; }
# Steps that the proofs would take on trust: only those that trusted.py allows may be in this folder or in a shared file named in order.txt.
steps=$("$python" -I trusted.py || true); case "${steps##*$'\n'}" in *" not allowed") ;; *) echo "trusted.py did not finish: $steps"; exit 1 ;; esac
compiled=$(echo '^native/recharge/'; grep '^zones/' recharge/order.txt | sed 's#.*#^native/&\\.ml:#')
found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which does have trusted steps. This is the checksum of ten of its files; any other text ends the build.
# vox_real, the real numbers of the solver, has its own checksum: it is that of the two files in revision deae06a of Vox. They are used in proofs only.
arrays=$(for m in $(grep '^vox/' recharge/order.txt | grep -v vox_real); do cat $vox/verification/library/${m#vox/}.mli $vox/verification/library/${m#vox/}.ml; done | shasum -a 256)
[ "${arrays%% *}" = 2979491277ede2e5993be9fb89ad0237da2fe4277dbe71650edf7edd443a4032 ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
reals=$(cat $vox/verification/library/vox_real.mli $vox/verification/library/vox_real.ml | shasum -a 256)
[ "${reals%% *}" = 3795bdb991e274edaad45ce155ca14f57ee8038ee9f508ac49db0772f7a59137 ] || { echo "the real numbers of Vox have changed: $reals"; exit 1; }
# The files of native/zones that are used here have a checksum too, one for all three in their order.
zones=$(for m in $(grep '^zones/' recharge/order.txt); do cat $m.ml; done | shasum -a 256)
[ "${zones%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "a file of native/zones has changed: $zones"; exit 1; }
# Of attributes only these four may be in the files of this folder, written in this way, and there are no extensions. A form such as [@def.x] is another attribute.
for m in $(grep -v / recharge/order.txt) run meanings; do
  if sed -E 's/\[@def( transparent)?\]|\[@@decreases |\[@inline\]//g' recharge/$m.ml | grep -nE '\[[[:space:]]*([@%]|\(\*)|\{%|\[$'; then echo "$m.ml has an attribute or an extension that is not allowed"; exit 1; fi
done
# What the words of the second statement mean. This is a part of the contract below, in a file of its own because of its length.
if grep -qxE 'run|meanings|contract' recharge/order.txt; then echo "run, meanings or contract is in order.txt"; exit 1; fi
words=$(shasum -a 256 recharge/meanings.ml); [ "${words%% *}" = dddcf060813fb05d329150ed9bf59ed36131bfac4b86a3b26186022afc4e10d2 ] || { echo "meanings.ml has changed: $words"; exit 1; }
# A compiled file from another build could stand for one that is gone.
rm -f build/recharge/*.ml build/recharge/*.mli build/recharge/*.cm* build/recharge/*.o build/recharge/recharge
# What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. For every file of questions the lines that the
# program gives, one after the other until there is none, are those of the definition; each is right by the second statement for the line of the
# input in its place; no other lines are; and the input can be cut into lines, and a line into words, in this way only. For every file of sections 5
# and 6 the program gives the reason or the bytes of the definition, this is right by the second statement for the bytes of the file, and nothing
# else is. Between them stand the laws of what the two statements share. Nothing is opened and each name is in full, so that nothing in the other
# files can stand for something else here.
cat > build/recharge/contract.ml <<'END'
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
(* Each type that a law here or a word of meanings.ml ranges over holds every number, list and text: with a condition inside a type "every question" would
   mean fewer. Only the lower number of a fraction, the size of a place and the side of a grid are above 0. *)
let (free_letters @ total) (l : Bigint.t list) : {r : Letters_spec.letters | r === l} = l
let (free_text @ total) (l : Letters_spec.letters) : {r : Letters_spec.words | r === Letters_spec.Text l} = Letters_spec.Text l
let (free_fraction @ total) (n : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) : {r : Fraction_spec.fraction | r.Fraction_spec.n = n && r.Fraction_spec.d = d} = { Fraction_spec.n = n; d }
let (free_point @ total) (x : Bigint.t) (y : Bigint.t) : {r : Region_spec.point | r.Region_spec.x = x && r.Region_spec.y = y} = { Region_spec.x = x; y }
let (free_path @ total) (l : Region_spec.point list) : {r : Region_spec.path | r === l} = l
let (free_part @ total) (l : Region_spec.path list) : {r : Region_spec.part | r === l} = l
let (free_region @ total) (l : Region_spec.part list) : {r : Region_spec.region | r === l} = l
let (free_edge @ total) (a : Region_spec.point) (b : Region_spec.point) : {r : Region_spec.edge | r.Region_spec.a === a && r.Region_spec.b === b} = { Region_spec.a = a; b }
let (free_outline @ total) (value : Bigint.t) (parts : Region_spec.region) : {r : Raster_spec.outline | r.Raster_spec.value = value && r.Raster_spec.parts === parts} = { Raster_spec.value = value; parts }
let (free_map @ total) (side : Bigint.t) (ends : Raster_spec.ends) (take : Raster_spec.take) (l : Raster_spec.outline list) :
    {r : Raster_spec.map | r.Raster_spec.pixel_side = side && r.Raster_spec.ends === ends && r.Raster_spec.take === take && r.Raster_spec.outlines === l} = { Raster_spec.pixel_side = side; ends; take; outlines = l }
let (free_stream @ total) (order : Bigint.t) (paths : Region_spec.path list) : {r : Stream_spec.stream | r.Stream_spec.order = order && r.Stream_spec.paths === paths} = { Stream_spec.order = order; paths }
let (free_ground @ total) (kx : Bigint.t) (ky : Bigint.t) (area : Bigint.t) (times : Bigint.t) :
    {r : Stream_spec.ground | r.Stream_spec.kx = kx && r.Stream_spec.ky = ky && r.Stream_spec.area = area && r.Stream_spec.times = times} = { Stream_spec.kx = kx; ky; area; times }
let (free_aquifer @ total) (p : Letters_spec.words) (m : Letters_spec.words) (a : Letters_spec.words) (factor : Bigint.t) :
    {r : Rock_spec.aquifer | r.Rock_spec.principal === p && r.Rock_spec.major === m && r.Rock_spec.age === a && r.Rock_spec.factor = factor} = { Rock_spec.principal = p; major = m; age = a; factor }
let (free_rock @ total) (how : Rock_spec.how) (skip : bool) (once : bool) (g : Letters_spec.words) (n : Letters_spec.words) (a : Letters_spec.words) (l : Rock_spec.aquifer list) (may : Bigint.t list) :
    {r : Question_spec.asked_rock | r.Question_spec.how_ === how && r.Question_spec.skip_ = skip && r.Question_spec.once_ = once && r.Question_spec.group === g && r.Question_spec.name === n && r.Question_spec.age_ === a && r.Question_spec.list === l && r.Question_spec.may === may} =
  { Question_spec.how_ = how; skip_ = skip; once_ = once; group = g; name = n; age_ = a; list = l; may }
let (free_lengths @ total) (g : Stream_spec.ground) (r : Region_spec.region) (s : Stream_spec.stream list) : {q : Question_spec.question | q === Question_spec.Lengths (g, r, s)} = Question_spec.Lengths (g, r, s)
let (free_question @ total) (m : Raster_spec.map) : {q : Question_spec.question | q === Question_spec.Map m} = Question_spec.Map m
let (free_class @ total) (c : Question_spec.asked_rock) : {q : Question_spec.question | q === Question_spec.Class c} = Question_spec.Class c
let (free_yields @ total) (t : Yield_spec.take) (l : Letters_spec.words list) : {q : Question_spec.question | q === Question_spec.Yields (t, l)} = Question_spec.Yields (t, l)
let (free_too_many @ total) (why : Bigint.t) (l : Bigint.t list) : {q : Question_spec.question | q === Question_spec.Too_many (why, l)} = Question_spec.Too_many (why, l)
let (free_spot @ total) (x : Bigint.t) (y : Bigint.t) (k : {k : Bigint.t | Bigint.( < ) 0Z k}) : {r : Region_spec.spot | r.Region_spec.sx = x && r.Region_spec.sy = y && r.Region_spec.size = k} = { Region_spec.sx = x; sy = y; size = k }
let (free_grid @ total) (left : Bigint.t) (top : Bigint.t) (k : {k : Bigint.t | Bigint.( < ) 0Z k}) (rows : Bigint.t) (cols : Bigint.t) :
    {r : Raster_spec.grid | r.Raster_spec.left = left && r.Raster_spec.top = top && r.Raster_spec.side = k && r.Raster_spec.rows = rows && r.Raster_spec.cols = cols} = { Raster_spec.left = left; top; side = k; rows; cols }
let (free_sides @ total) (w : Bigint.t) (s : Bigint.t) (e : Bigint.t) (n : Bigint.t) :
    {r : Raster_spec.sides | r.Raster_spec.west = w && r.Raster_spec.south = s && r.Raster_spec.east = e && r.Raster_spec.north = n} = { Raster_spec.west = w; south = s; east = e; north = n }
let (free_square @ total) (w : Bigint.t) (s : Bigint.t) (e : Bigint.t) (n : Bigint.t) :
    {r : Touch_laws.square | r.Touch_laws.w = w && r.Touch_laws.s = s && r.Touch_laws.e = e && r.Touch_laws.n = n} = { Touch_laws.w = w; s; e; n }
let (free_piece @ total) (upto : Fraction_spec.fraction) (is_in : bool) : {r : Share_laws.piece | r.Share_laws.upto === upto && r.Share_laws.is_in = is_in} = { Share_laws.upto = upto; is_in }
let (free_choices @ total) (how : Rock_spec.how) (skip : bool) (once : bool) : {r : Rock_spec.choices | r.Rock_spec.how === how && r.Rock_spec.skip = skip && r.Rock_spec.once = once} = { Rock_spec.how = how; skip; once }
let (free_texts @ total) (g : Letters_spec.words) (n : Letters_spec.words) (a : Letters_spec.words) :
    {r : Rock_plain.texts | r.Rock_plain.of_group === g && r.Rock_plain.of_name === n && r.Rock_plain.of_age === a} = { Rock_plain.of_group = g; of_name = n; of_age = a }
let (free_slope @ total) (n : Bigint.t) (d : Bigint.t) : {r : Clart_plain.slope | r.Clart_plain.n = n && r.Clart_plain.d = d} = { Clart_plain.n = n; d }
let (free_line @ total) (l : int list) : {r : Text_spec.text | r === l} = l
let (free_file @ total) (b : char iarray) : {r : Text_spec.characters | r === b} = b
let (free_pixels @ total) (b : char iarray) : {r : Bytes_plain.file | r === b} = b
let (free_potentials @ total) (why : int) (lo : Bigint.t) (hi : Bigint.t) (l : int list) :
    {r : Potential_plain.told list | r === [ Potential_plain.No why; Potential_plain.Yes (Potential_plain.Without, l); Potential_plain.Yes (Potential_plain.Between (lo, hi), l) ]} =
  [ Potential_plain.No why; Potential_plain.Yes (Potential_plain.Without, l); Potential_plain.Yes (Potential_plain.Between (lo, hi), l) ]
let (free_classes @ total) (why : int) (m : Clart_plain.slope) (l : int list) : {r : Clart_plain.told list | r === [ Clart_plain.No why; Clart_plain.Yes (m, l) ]} = [ Clart_plain.No why; Clart_plain.Yes (m, l) ]
let (free_slopes @ total) (why : int) (l : int list list) : {r : Heights_plain.told list | r === [ Heights_plain.No why; Heights_plain.Yes l ]} = [ Heights_plain.No why; Heights_plain.Yes l ]
(* A line is a question exactly when it is what this question is written with. *)
let (read_as @ total) (l : Bigint.t list) : {u : unit | match Question_spec.read l with None -> true | Some q -> Put_spec.line_of q === l && Put_spec.is_whole q} = Put_laws.read_right l
let (read_all @ total) (q : {q : Question_spec.question | Put_spec.is_whole q}) : {u : unit | Question_spec.read (Put_spec.line_of q) === Some q} = Put_laws.put_read q
(* The length of an edge of a line. *)
let (length @ total) (kx : Bigint.t) (ky : Bigint.t) (p : Region_spec.point) (q : Region_spec.point) : {u : unit | Stream_laws.is_length (Stream_laws.square kx ky p q) (Stream_spec.length_of kx ky p q)} = Stream_laws.length_is kx ky p q
let (no_other_length @ total) (q : Bigint.t) (d : {d : Bigint.t | Stream_laws.is_length q d}) (e : {e : Bigint.t | Stream_laws.is_length q e}) : {u : unit | Bigint.equal d e} = Stream_laws.one_length q d e
(* The share of an edge: it is what the pieces that are in have together, for a way to cut that says of each place strictly between two cuts whether it is
   in the outline; and every such way gives this number. *)
let (cut_so @ total) (r : Region_spec.region) (p : Region_spec.point) (q : Region_spec.point) :
    {l : Share_laws.piece list | Share_laws.is_cutting l && Share_laws.total l (Real_laws.real 0Z) === Real_laws.value (Stream_spec.share (Region_spec.edges_of r) p q) && l === Share_laws.cutting (Region_spec.edges_of r) p q} =
  ghost_ (Share_laws.share_pieces (Region_spec.edges_of r) p q); Share_laws.cutting (Region_spec.edges_of r) p q
let (cut_right @ total) (r : Region_spec.region) (p : Region_spec.point) (q : Region_spec.point) (s : {s : Fraction_spec.fraction | Share_laws.is_inner (Share_laws.zero ()) s (Share_laws.one ())}) :
    {u : unit | Share_laws.agrees (Share_laws.said_at (Share_laws.cutting (Region_spec.edges_of r) p q) s) (Raster_plain.has r (Stream_spec.at_share p q s))} @ ghost =
  ghost_ (Share_laws.share_says r p q s; Raster_laws.has_is r (Stream_spec.at_share p q s))
let (no_other_share @ total) (r : Region_spec.region) (p : Region_spec.point) (q : Region_spec.point) (l : {l : Share_laws.piece list | Share_laws.is_cutting l})
    (right : ((s : {s : Fraction_spec.fraction | Share_laws.is_inner (Share_laws.zero ()) s (Share_laws.one ())}) -> {u : unit | Share_laws.agrees (Share_laws.said_at l s) (Raster_plain.has r (Stream_spec.at_share p q s))} @ ghost) @ total) :
    {u : unit | Share_laws.total l (Real_laws.real 0Z) === Real_laws.value (Stream_spec.share (Region_spec.edges_of r) p q)} @ ghost =
  ghost_ (Share_laws.share_only r p q l (fun s -> right s; Raster_laws.has_is r (Stream_spec.at_share p q s)))
(* A map has a grid exactly when a pixel has a side and there is a corner. The grid lies on the box around all corners. *)
let (grid_there @ total) (m : Raster_spec.map) :
    {u : unit | match Raster_spec.grid_of m with
      | Raster_spec.No_side -> Bigint.( <= ) m.Raster_spec.pixel_side 0Z
      | Raster_spec.Empty -> Bigint.( <= ) 1Z m.Raster_spec.pixel_side && Raster_plain.no_outline m.Raster_spec.outlines
      | Raster_spec.Grid _ -> Bigint.( <= ) 1Z m.Raster_spec.pixel_side && not (Raster_plain.no_outline m.Raster_spec.outlines)} = Raster_laws.grid_there m
let (grid @ total) (m : Raster_spec.map) (g : {g : Raster_spec.grid | Raster_spec.grid_of m === Raster_spec.Grid g}) : {b : Raster_spec.sides | Raster_laws.is_laid m b g} = Raster_laws.grid_is m g
let (no_other_count @ total) (e : Raster_spec.ends) (length : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s}) (n : {n : Bigint.t | Raster_laws.is_count e length s n}) (m : {m : Bigint.t | Raster_laws.is_count e length s m}) : {u : unit | Bigint.equal n m} = Raster_laws.one_count e length s n m
(* An edge enters a pixel exactly when it has a point strictly within the square. *)
let (point_in @ total) (g : Raster_spec.grid) (e : Region_spec.edge) (r : Bigint.t) (c : {c : Bigint.t | Raster_spec.enters g e r c}) :
    {f : Fraction_spec.fraction | Touch_laws.is_share f && Touch_laws.is_within (Touch_laws.square_of g r c) (Touch_laws.point_at e f)} @ ghost = ghost_ (Touch_laws.point_in g e r c)
let (no_point @ total) (g : Raster_spec.grid) (e : Region_spec.edge) (r : Bigint.t) (c : {c : Bigint.t | not (Raster_spec.enters g e r c)}) (f : {f : Fraction_spec.fraction | Touch_laws.is_share f}) :
    {u : unit | not (Touch_laws.is_within (Touch_laws.square_of g r c) (Touch_laws.point_at e f))} @ ghost = ghost_ (Touch_laws.no_point g e r c f)
(* A rock that no aquifer fits has no class. *)
let (no_class @ total) (k : Rock_spec.choices) (r : Rock_plain.texts) (may : Bigint.t list) (l : {l : Rock_spec.aquifer list | Rock_laws.none_fits k r may l 1Z}) (a : {a : Bigint.t list | Rock_plain.rock_right k r may l a}) :
    {u : unit | a === [ 0Z; 0Z; -1Z; 0Z ]} = Rock_laws.no_answer k r may l a
(* A rock of this kind is there for every list of aquifers: with no text at all nothing is in common. *)
let rec (some_rock_fits_none @ total) (k : Rock_spec.choices) (may : Bigint.t list) (l : Rock_spec.aquifer list) (i : Bigint.t) :
    {u : unit | let gone = Letters_spec.Gone in Rock_laws.none_fits k { Rock_plain.of_group = gone; of_name = gone; of_age = gone } may l i} =
  let gone = Letters_spec.Gone in let r = { Rock_plain.of_group = gone; of_name = gone; of_age = gone } in Rock_laws.none_fits_def k r may l i;
  match l with
  | [] -> ()
  | a :: rest -> Rock_plain.match__def k r a; Rock_plain.shared_def k gone a.Rock_spec.principal; Rock_plain.shared_def k gone a.Rock_spec.major; some_rock_fits_none k may rest (Bigint.add i 1Z)
(* Section 5. *)
let rec (potentials @ total) (s : {s : string | Potential_spec.refusal (Vox_string_view.contents s) = 0}) (j : {j : Potential.job | Potential.is_job (Vox_string_view.contents s) j}) (q : {q : Potential.spot | Potential.is_spot (Vox_string_view.contents s) q.Potential.i} @ unique) :
    {r : Text_spec.text | let b = Vox_string_view.contents s in r === Potential_spec.potentials b (Potential_spec.limits_of b) q.Potential.i} =
  ghost_ (Potential.is_job_def (Vox_string_view.contents s) j; Potential.is_whole_def (Vox_string_view.contents s) j.Potential.n);
  match Potential.next s j q with Potential.Done -> [] | Potential.One (v, later) -> let more = potentials s j later in v :: more
[@@decreases Stdlib.( - ) 1_000_000_000 q.Potential.i]
let (potential_given @ total) (s : string) : {r : Potential_plain.told | Potential_plain.right (Vox_string_view.contents s) r && r === Potential_laws.told_of (Potential_spec.result (Vox_string_view.contents s))} =
  ghost_ (let b = Vox_string_view.contents s in Potential_laws.result_told b; Potential_spec.result_def b; Potential_laws.told_of_def (Potential_spec.result b));
  match Potential.judge s with
  | Potential.Bad why -> Potential_plain.No why
  | Potential.Good n ->
    let j = Potential.job_of s n in let f = j.Potential.limits in
    ghost_ (let l = Potential_spec.limits_of (Vox_string_view.contents s) in Potential.is_job_def (Vox_string_view.contents s) j; Potential.is_found_def f l; Potential_laws.range_of_def l);
    Potential_plain.Yes ((if f.Potential.any then Potential_plain.Between (Bigint.of_int f.Potential.lo, Bigint.of_int f.Potential.hi) else Potential_plain.Without), potentials s j (Potential.origin s j))
let (no_other_potential @ total) (b : Bytes_plain.file) (x : {x : Potential_plain.told | Potential_plain.right b x}) (y : {y : Potential_plain.told | Potential_plain.right b y}) : {u : unit | x === y} = Potential_laws.only_one b x y
(* Section 6. The steepest slope may be written as another fraction of the same value; the bytes are the same. *)
let rec (classes @ total) (s : string) (j : {j : Clart.job | Clart.is_job (Vox_string_view.contents s) j}) (q : {q : Clart.spot | Clart.is_spot (Vox_string_view.contents s) q.Clart.i} @ unique) :
    {r : Text_spec.text | let b = Vox_string_view.contents s in r === Clart_spec.classes b (Clart_spec.top_of b) q.Clart.i} =
  ghost_ (Clart.is_job_def (Vox_string_view.contents s) j; Clart.is_whole_def (Vox_string_view.contents s) j.Clart.count_);
  match Clart.next s j q with Clart.Done -> [] | Clart.One (v, later) -> let more = classes s j later in v :: more
[@@decreases Stdlib.( - ) 1_000_000_000 q.Clart.i]
let (clart_given @ total) (s : string) : {r : Clart_plain.told | Clart_plain.right (Vox_string_view.contents s) r && r === Clart_laws.told_of (Clart_spec.result (Vox_string_view.contents s))} =
  ghost_ (let b = Vox_string_view.contents s in Clart_laws.result_told b; Clart_spec.result_def b; Clart_laws.told_of_def (Clart_spec.result b));
  match Clart.judge s with
  | Clart.Bad why -> Clart_plain.No why
  | Clart.Good n ->
    let j = Clart.job_of s n in ghost_ (Clart.is_job_def (Vox_string_view.contents s) j; Clart_laws.slope_of_def (Clart_spec.top_of (Vox_string_view.contents s)));
    Clart_plain.Yes ({ Clart_plain.n = j.Clart.top.Clart_spec.n; d = j.Clart.top.Clart_spec.d }, classes s j (Clart.origin s j))
let (no_other_clart @ total) (b : Bytes_plain.file) (x : {x : Clart_plain.told | Clart_plain.right b x}) (y : {y : Clart_plain.told | Clart_plain.right b y}) :
    {u : unit | match x, y with Clart_plain.No v, Clart_plain.No w -> v === w | Clart_plain.Yes (m, x), Clart_plain.Yes (k, y) -> Clart_laws.same m k && x === y | _ -> false} = Clart_laws.only_one b x y
(* A denominator is small enough exactly when some number goes into numerator and denominator and leaves at most 1.6 10^25 of the denominator. *)
let (small_shown @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (d : {d : Bigint.t | Bigint.( < ) 0Z d && Clart_spec.is_plain n d}) :
    {g : Bigint.t | Bigint.( <= ) 1Z g && Bigint.equal (Bigint.modulo n g) 0Z && Bigint.equal (Bigint.modulo d g) 0Z && Bigint.( <= ) d (Bigint.mul 16_000_000_000_000_000_000_000_000Z g)} =
  let g = Clart_laws.plain_shown n d in ghost_ (Clart_laws.goes_def g n; Clart_laws.goes_def g d); g
let (small_enough @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (d : {d : Bigint.t | Bigint.( < ) 0Z d})
    (g : {g : Bigint.t | Bigint.( <= ) 1Z g && Bigint.equal (Bigint.modulo n g) 0Z && Bigint.equal (Bigint.modulo d g) 0Z && Bigint.( <= ) d (Bigint.mul 16_000_000_000_000_000_000_000_000Z g)}) : {u : unit | Clart_spec.is_plain n d} =
  Clart_laws.goes_def g n; Clart_laws.goes_def g d; Clart_laws.plain_only n d g
(* With a given top the class of a pixel comes from its own bytes, the top and the marks. With the own top it does not. *)
let (fixed_top @ total) (b : Text_spec.characters)
    (c : {c : Text_spec.characters | Bigint.equal (Bytes_spec.word b 0) (Bytes_spec.word c 0) && Bigint.equal (Bytes_spec.word b 16) (Bytes_spec.word c 16) && not (Clart_spec.is_own b) && not (Clart_spec.is_own c)}) (i : int)
    (j : {j : int | Clart_spec.in_area b i === Clart_spec.in_area c j && Clart_spec.potential b i === Clart_spec.potential c j && Bigint.equal (Clart_spec.upper_part b i) (Clart_spec.upper_part c j) && Bigint.equal (Clart_spec.lower_part b i) (Clart_spec.lower_part c j)}) :
    {u : unit | Clart_spec.class_at b (Clart_spec.top_of b) i === Clart_spec.class_at c (Clart_spec.top_of c) j} = Clart_laws.given_top b c i j
let (own_top @ total) (u : unit) :
    {u : unit | Clart_spec.class_of false 1 { Clart_spec.n = 1Z; d = 100Z } { Clart_spec.n = 16Z; d = 100Z } === 4 && Clart_spec.class_of false 1 { Clart_spec.n = 1Z; d = 100Z } { Clart_spec.n = 9Z; d = 1Z } === 1} = Clart_laws.own_top u
(* The same two in the words of the second statement, whose meaning meanings.ml gives. *)
let (fixed_top_plain @ total) (b : Bytes_plain.file)
    (c : {c : Bytes_plain.file | Clart_plain.is_given b && Clart_plain.is_given c && Bigint.equal (Bytes_plain.signed b 16Z) (Bytes_plain.signed c 16Z) && Bigint.equal (Bytes_plain.signed b 0Z) (Bytes_plain.signed c 0Z)})
    (m : {m : Clart_plain.slope | Clart_plain.steepest_right b m}) (k : {k : Clart_plain.slope | Clart_plain.steepest_right c k}) (p : Bigint.t)
    (q : {q : Bigint.t | Clart_plain.region b p === Clart_plain.region c q && Clart_plain.potential b p === Clart_plain.potential c q && Bigint.equal (Clart_plain.over b p) (Clart_plain.over c q) && Bigint.equal (Clart_plain.under b p) (Clart_plain.under c q)})
    (v : {v : int | Clart_plain.pixel_right b m p v}) (w : {w : int | Clart_plain.pixel_right c k q w}) : {u : unit | v === w} = Clart_laws.given_top_plain b c m k p q v w
let (own_top_plain @ total) (u : unit) :
    {u : unit | let low = { Clart_plain.n = 16Z; d = 100Z } in let high = { Clart_plain.n = 9Z; d = 1Z } in Clart_plain.class_right false 1 1Z 100Z low 4 && not (Clart_plain.class_right false 1 1Z 100Z low 1) && Clart_plain.class_right false 1 1Z 100Z high 1 && not (Clart_plain.class_right false 1 1Z 100Z high 4)} = Clart_laws.own_top_plain u
(* T from heights. *)
let rec (slopes @ total) (s : string) (z : {z : Heights.sizes | Heights.is_sized (Vox_string_view.contents s) z && Heights.is_full z}) (q : {q : Heights.spot | Heights.is_place z q.Heights.r q.Heights.c q.Heights.p && Stdlib.( <= ) 0 q.Heights.p && Stdlib.( <= ) q.Heights.p z.Heights.n} @ unique) :
    {r : Text_spec.text list | r === Heights_spec.records (Vox_string_view.contents s) q.Heights.r q.Heights.c q.Heights.p} =
  ghost_ (Heights.is_sized_def (Vox_string_view.contents s) z);
  match Heights.next s z q with Heights.Done -> [] | Heights.Next (l, later) -> let more = slopes s z later in l :: more
[@@decreases Stdlib.( - ) z.Heights.n q.Heights.p]
let (heights_given @ total) (s : string) : {r : Heights_plain.told | Heights_plain.right (Vox_string_view.contents s) r && r === Heights_laws.told_of (Heights_spec.result (Vox_string_view.contents s))} =
  ghost_ (let b = Vox_string_view.contents s in Heights_laws.result_told b; Heights_spec.result_def b; Heights_laws.told_of_def (Heights_spec.result b));
  match Heights.judge s with
  | Heights.Bad why -> Heights_plain.No why
  | Heights.Good z -> ghost_ (Heights.full (Vox_string_view.contents s) z; Heights.is_sized_def (Vox_string_view.contents s) z); Heights_plain.Yes (slopes s z (Heights.origin s z))
let (no_other_heights @ total) (b : Bytes_plain.file) (x : {x : Heights_plain.told | Heights_plain.right b x}) (y : {y : Heights_plain.told | Heights_plain.right b y}) : {u : unit | x === y} = Heights_laws.only_one b x y
END
voxc=$native/areas/voxc; cmx=(); own=(); shared=(); strict="-O3 -w +228-222-226 -warn-error +228"
# Warning 228 names a trusted step: in this folder it is an error. Slow calls of ghost functions (222) and names that hide others (226) are no mistake.
for m in $(cat recharge/order.txt); do
  b=${m##*/}; cmx+=($b.cmx)
  case $m in
    vox/*) cp $vox/verification/library/$b.ml $vox/verification/library/$b.mli $out/; (cd $out; $voxc -O3 -w -228 -c $b.mli $b.ml) ;;
    zones/*) cp $m.ml $out/; shared+=($b.ml); (cd $out; $voxc -O3 -w -222-228 -c $b.ml) ;;
    *) cp recharge/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;
  esac
done
cp recharge/run.ml recharge/meanings.ml $out/; cd $out; $voxc $strict -c contract.ml meanings.ml
# Every function is total, also one that nothing uses, and no module has the name of a file. meanings.ml gives names to the signs of arithmetic, which are constants.
"$python" -I $native/recharge/marks.py "${own[@]}" contract.ml -- meanings.ml "${shared[@]}"
[ "$ONLY" != proof ] || { echo "ONLY=proof: no program was linked, and examples.py, effects.py and runner_test.py did not run"; finish; }
$voxc $strict "${cmx[@]}" run.ml -o recharge
for t in examples effects runner_test; do "$python" -I $native/recharge/$t.py $out/recharge; done
finish
