#!/bin/bash
# Proves the three programs with Vox, builds them and runs the examples and the tests. Everything goes to native/build/forest_maps_proof.
#   OUT  another folder to build in, empty or from an earlier run   ONLY=proof  no program   ONLY=program  no tests
#   VOX  another compiler, which needs OTHER_VOX=1 when its checksum is not the known one, as z3 does. The last line then says so
#   build.sh lean  then also checks the bounds in Lean, with lean/check.py. It takes no ONLY
set -e
case "$*:$ONLY" in :|lean:|:proof|:program) ;; *) echo "build.sh [lean], and with ONLY=proof or ONLY=program without lean"; exit 1;; esac
here=$(cd "$(dirname "$0")" && pwd); native=$(dirname "$here"); vox=$native/../.tools/vox/verification/library
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
out=${OUT:-$native/build/forest_maps_proof}
# Who checks the proofs: a script in the place of the compiler or of the solver could accept everything. These are the compiler, the script that calls it
# with the two extensions, and the solver, which the compiler looks for by its name. Nothing is taken from a store of earlier proofs.
# The compiler finds its own library itself, and not where a setting of the caller says.
unset OCAMLPARAM VOX_VERIFY_CACHE OCAMLLIB CAMLLIB OCAMLRUNPARAM CAMLRUNPARAM PYTHONOPTIMIZE PYTHONPATH PYTHONHOME
VOX=$(command -v "$VOX") || { echo "no compiler"; exit 1; }; VOX=$(cd "$(dirname "$VOX")" && pwd)/$(basename "$VOX")
other=
while IFS= read -r line; do known=${line%% *}; file=${line#* }
  sum=$(shasum -a 256 "$file" | cut -d ' ' -f 1); echo "$file $sum"; [ "$sum" = "$known" ] || other="$other $file $sum"
done <<END
9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0 $VOX
3bcd5797c58f2764e089b9e9e458c70ab834b3b605b0a042327acf7d993a4d3f $native/areas/voxc
537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7 $(command -v z3 || echo z3)
END
[ -z "$other" ] || [ "$OTHER_VOX" = 1 ] || { echo "not the known compiler or solver:$other"; exit 1; }
finish() { [ -z "$other" ] || echo "checked by another compiler or solver than the known one:$other"; exit 0; }
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view"
library="values fill best mode"
years="years_spec rounds corrected digits merge_spec three_spec words map_spec"
others="zones/walk_spec ground/ground_spec hazards/product trees/made"
near="products near_laws near"
shared="near_spec $near near_all bytes_spec bytes_read bounds_spec"
code="axis_spec axis maps_spec maps_read whole_root maps threshold maps_program classes_spec classes classes_program slope_spec slope slope_program"
laws="bytes_laws lists maps_numbers maps_refusals maps_laws distance_laws threshold_laws maps_output maps_page classes_laws classes_refusals classes_page slope_laws slope_refusals slope_page
  maps_unique classes_unique slope_unique"
# Steps that the proofs would take on trust: in all files that are compiled only those that trusted.py allows.
looked=$(python3 -I "$native/trusted.py" || true)
# Only a search that has seen every file ends with this line.
case "$(printf '%s\n' "$looked" | tail -n 1)" in *" not allowed") ;; *) echo "trusted.py did not finish"; exit 1;; esac
compiled="native/forest_maps/"
for m in $library; do compiled="$compiled|native/library/$m[.]ml:"; done; for m in $years; do compiled="$compiled|native/land_cover_years/$m[.]ml:"; done
for m in $others; do compiled="$compiled|native/$m[.]ml:"; done; for m in $near; do compiled="$compiled|native/suitability/$m[.]ml:"; done
found=$(printf '%s\n' "$looked" | grep -E "^($compiled)" || true); [ -z "$found" ] || { echo "$found"; exit 1; }
# trusted.py does not look at the array library of Vox, which has trusted steps of its own. This is the checksum of the ten files that the proofs were
# made with; any other text ends the build.
arrays=$(for m in $trusted; do cat "$vox/$m.mli" "$vox/$m.ml"; done | shasum -a 256)
[ "${arrays%% *}" = 48644ef30dbbd35987773428ea687b7605cba490c783b18228ad5e1c47a2417a ] || { echo "the array library of Vox has changed: $arrays"; exit 1; }
# The shared step that makes arrays has its trusted lines in this file.
[ "$(shasum -a 256 < "$native/library/fill.ml" | cut -d ' ' -f 1)" = c73b2b132f5fcd2016d574cb25d6226420f9040c6186db63bfee6fb35b42d638 ] || { echo "fill.ml has changed"; exit 1; }
mkdir -p "$out"; out=$(cd "$out" && pwd)
# A file that is gone must not serve on as an earlier copy or in its compiled form. All of them go, so the folder has to be one of ours.
[ -e "$out/built_here" ] || [ "$out" = "$native/build/forest_maps_proof" ] || [ -z "$(ls -A "$out")" ] || { echo "$out has other files"; exit 1; }
touch "$out/built_here"
find "$out" -maxdepth 1 -type f \( -name "*.ml" -o -name "*.mli" -o -name "*.cm*" -o -name "*.o" -o -name forest_maps \) -delete
for m in $trusted; do cp "$vox/$m.ml" "$vox/$m.mli" "$out"/; done
for m in $library; do cp "$native/library/$m.ml" "$out"/; done
for m in $years; do cp "$native/land_cover_years/$m.ml" "$out"/; done
for m in $others; do cp "$native/$m.ml" "$out"/; done
# The distance map is the one of the suitability maps, for grids of any shape up to 16,777,216 pixels: the limits of the three files are changed,
# in 4, 5 and 3 lines.
for m in $near; do
  sed -E -e 's/^open Spec$/open Near_spec/' -e 's/4_000_000_000_000/1_125_899_906_842_624/g' -e 's/1_000_000_000_000/281_474_976_710_656/g' \
    -e '/^type (natural|place|step)|-1 <= y && y < 1_000_000}/s/1_000_000/16_777_216/g' "$native/suitability/$m.ml" > "$out/$m.ml"
  lines=$(diff "$native/suitability/$m.ml" "$out/$m.ml" | grep -c '^>' || true)
  case $m:$lines in products:4|near_laws:5|near:3) ;; *) echo "$m.ml of the suitability maps is not what it was: $lines lines change"; exit 1;; esac
done
for m in $shared $code $laws run; do case " $near " in *" $m "*) ;; *) cp "$here/$m.ml" "$out"/ ;; esac; done
# What has to be proved, written out here, so that a theorem that is gone, stands in a comment or says less is seen: the compiler proves these
# statements from those of the files. For each program [run] is what run.ml does with a file, and the others are what is so of each answer. The
# types that a statement takes for granted are written out too. All names are full ones and nothing is opened, so that no name of a file of the proof can
# stand in front of another.
contracts="maps_contract classes_contract slope_contract"
cat > "$out/maps_contract.ml" <<'END'
module View = Vox_string_view
type accepted = {b : Bytes_spec.bytes | Maps_spec.refused b === None}
type year = {y : int | 1 <= y && y <= 3}
type t = Bigint.t
type row_one = (y0 : t) -> (dy : t) -> (last : t) -> (k : t) -> (v : {v : t | Bounds_spec.rows_lie y0 dy last && Bounds_spec.row_is y0 dy last k v})
  -> (w : {w : t | Bounds_spec.row_is y0 dy last k w}) -> {u : unit | v = w}
type column_one = (dx : t) -> (last : t) -> (k : t) -> (v : {v : t | Bounds_spec.columns_lie dx last && Bounds_spec.column_is dx last k v})
  -> (w : {w : t | Bounds_spec.column_is dx last k w}) -> {u : unit | v = w}
(* What run.ml does with a file: the page, and the bytes when it is not refused. *)
type result = { text : int list; bytes : int list option; of_ : Maps_spec.made option @@ ghost }
let (run @ total) (s : string) (p : {p : Maps_program.plan | Maps_program.plan_right (View.contents s) p}) (for_pixels : {r : int iarray | Iarray.length r = Maps_program.pixels_asked p})
    (for_lines : {r : int iarray iarray | Iarray.length r = Maps_program.rows_asked p}) :
    {r : result | let b = View.contents s in match Maps_spec.refused b, r.of_ with
      | Some why, None -> r.bytes === None && r.text === Maps_page.refusal why
      | None, Some m -> Maps_laws.made_from b m && r.bytes === Some (Maps_output.out b m) && r.text === Maps_spec.page (Made m)
      | _ -> false} =
  let a = Maps_program.answer_of s p for_pixels for_lines in let b = ghost_ (View.contents s) in ghost_ (Maps_spec.right_def b a);
  let text = Maps_program.page_of a in
  match Maps_program.output_of s p a with
  | Maps_program.Nothing -> ghost_ (Maps_program.is_output_def b a Maps_program.Nothing; match Maps_spec.refused b with Some why -> Maps_page.names_a_map b why; Maps_page.refusal_told why | None -> ()); { text; bytes = None; of_ = ghost_ None }
  | Maps_program.Ready (j, m) -> ghost_ (Maps_program.is_output_def b a (Maps_program.Ready (j, m)); Maps_program.can_write_def b m; Maps_laws.made_from_def b m; Maps_output.out_def b m);
    let l = Maps_output.all_asked s j m (Maps_program.first s m) (ghost_ 0) in { text; bytes = Some l; of_ = ghost_ (Some m) }
(* What the statements below ask for before they say anything. *)
let (on_grid_ @ total) (m : Maps_spec.made) (r : int) (c : int) : {u : unit | Maps_laws.on_grid m r c = (0 <= r && r < m.grid.h && 0 <= c && c < m.grid.d)} = Maps_laws.on_grid_def m r c
let (found_ @ total) (m : Maps_spec.made) : {u : unit | Threshold_laws.found m = (match m.limit with Within (_, _, _) -> true | _ -> false)} = Threshold_laws.found_def m
let (stops_ @ total) (b : Bytes_spec.bytes) (m : Maps_spec.made) (y : int) (r : int) (c : int) :
    {u : unit | let s = Maps_laws.counts b m y r c in let border = Bytes_laws.Says.first b 8 = 1Z && Maps_laws.on_new b m 0 r c <> 1 in
      Distance_laws.stops b m y r c = (s = 0 || border || (s <> 1 && Bytes_laws.Says.first b 9 = 1Z))} = Distance_laws.stops_def b m y r c
let (gone_ @ total) (b : Bytes_spec.bytes) (m : Maps_spec.made) (r : int) (c : int) :
    {u : unit | Threshold_laws.gone b m r c = (Maps_laws.on_new b m 0 r c = 1 && Maps_laws.counts b m 1 r c = 1 && Maps_laws.counts b m 3 r c = 0)} = Threshold_laws.gone_def b m r c
let (nothing_wrong_ @ total) (b : accepted) (f : Maps_refusals.Fault.fault) :
    {u : unit | not (Maps_refusals.Fault.wrong b f)} = Maps_refusals.nothing_wrong b f
let (something_wrong_ @ total) (b : Bytes_spec.bytes) (why : {w : Maps_spec.reason | Maps_spec.refused b === Some w}) :
    {f : Maps_refusals.Fault.fault | Maps_refusals.Fault.wrong b f && Maps_refusals.Fault.rank f = Maps_refusals.Fault.rank_said why} = Maps_refusals.something_wrong b why
let (first_told_ @ total) (b : Bytes_spec.bytes) (why : {w : Maps_spec.reason | Maps_spec.refused b === Some w}) (f : {f : Maps_refusals.Fault.fault | Maps_refusals.Fault.wrong b f}) :
    {u : unit | Maps_refusals.Fault.rank_said why <= Maps_refusals.Fault.rank f} = Maps_refusals.first_told b why f
let (sides_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) :
    {u : unit | Maps_refusals.Fault.covers b true (Bigint.of_int m.grid.h) && Maps_refusals.Fault.covers b false (Bigint.of_int m.grid.d)
    && Bigint.( <= ) (Bigint.( * ) (Bigint.of_int m.grid.h) (Bigint.of_int m.grid.d)) 16_777_216Z} = Maps_laws.sides_told b m
let (source_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (down : bool) (k : {k : int | 0 <= k && k < (if down then m.grid.h else m.grid.d)}) :
    {u : unit | let v = Maps_laws.source_of m down k in let p = Maps_laws.middle b down k in let last = if down then Maps_spec.rows b else Maps_spec.cols b in
    Bigint.of_int last = Bytes_laws.Says.first b (if down then 1 else 2)
    && (if v = -1 then Bigint.( <= ) (Maps_laws.begins b down false last) p
    else 0 <= v && v < last && Bigint.( <= ) (Maps_laws.begins b down true v) p && Bigint.( < ) p (Maps_laws.begins b down true (v + 1)) && Bigint.( < ) p (Maps_laws.begins b down false last))
    && (not m.sure || (if v = -1 then Bigint.( <= ) (Maps_laws.begins b down true last) p else Bigint.( < ) p (Maps_laws.begins b down false (v + 1))))} = Maps_laws.source_told b m down k
let (metres_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && Bytes_laws.Says.first b 0 = 2Z}) (down : bool) (k : {k : int | 0 <= k && k < (if down then m.grid.h else m.grid.d)}) :
    {u : unit | let v = Bigint.of_int (Maps_laws.source_of m down k) in let size = Bytes_laws.Says.first b (if down then 6 else 5) in let last = Bytes_laws.Says.first b (if down then 1 else 2) in
    let p = Bigint.( * ) 12_500Z (Bigint.( + ) (Bigint.of_int k) (Bigint.( + ) (Bigint.of_int k) 1Z)) in
    if v = -1Z then Bigint.( <= ) (Bigint.( * ) last size) p
    else Bigint.( <= ) 0Z v && Bigint.( < ) v last && Bigint.( <= ) (Bigint.( * ) v size) p && Bigint.( < ) p (Bigint.( * ) (Bigint.( + ) v 1Z) size)} = Maps_laws.metres_told b m down k
let (grid_in_metres_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && Bytes_laws.Says.first b 0 = 2Z}) (down : bool) :
    {u : unit | let n = Bigint.of_int (if down then m.grid.h else m.grid.d) in let long = Bigint.( * ) (Bytes_laws.Says.first b (if down then 1 else 2)) (Bytes_laws.Says.first b (if down then 6 else 5)) in
    Bigint.( <= ) 1Z n && Bigint.( <= ) long (Bigint.( * ) 25_000Z n) && Bigint.( < ) (Bigint.( * ) 25_000Z (Bigint.sub n 1Z)) long} = Maps_laws.grid_in_metres b m down
let (metres_sure_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && Bytes_laws.Says.first b 0 = 2Z}) :
    {u : unit | m.sure} = Maps_laws.metres_sure b m
let (sure_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && m.sure}) (d : Maps_laws.doubt) :
    {u : unit | not (Maps_laws.in_doubt b m d)} = Maps_laws.sure_told b m d
let (unsure_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && not m.sure}) :
    {d : Maps_laws.doubt | Maps_laws.in_doubt b m d} @ ghost = Maps_laws.unsure_told b m
let (grid_in_degrees_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && Bytes_laws.Says.first b 0 = 1Z}) :
    {u : unit | let n k = Bytes_laws.Says.first b k in Bounds_spec.rows_lie (n 4) (n 6) (n 1) && Bounds_spec.columns_lie (n 5) (n 2)
    && Bounds_spec.rows_are (n 4) (n 6) (n 1) (Bigint.of_int m.grid.h) && Bounds_spec.columns_are (n 5) (n 2) (Bigint.of_int m.grid.d)} = Maps_laws.degrees_def b; Maps_laws.grid_in_degrees b m
let (row_in_degrees_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && Bytes_laws.Says.first b 0 = 1Z}) (r : {r : int | 0 <= r && r < m.grid.h}) :
    {u : unit | let n k = Bytes_laws.Says.first b k in Bounds_spec.row_is (n 4) (n 6) (n 1) (Bigint.of_int r) (Bigint.of_int (Maps_laws.source_of m true r))} = Maps_laws.degrees_def b; Maps_laws.row_in_degrees b m r
let (column_in_degrees_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && Bytes_laws.Says.first b 0 = 1Z}) (c : {c : int | 0 <= c && c < m.grid.d}) :
    {u : unit | Bounds_spec.column_is (Bytes_laws.Says.first b 5) (Bytes_laws.Says.first b 2) (Bigint.of_int c) (Bigint.of_int (Maps_laws.source_of m false c))} = Maps_laws.degrees_def b; Maps_laws.column_in_degrees b m c
let (doubt_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && Bytes_laws.Says.first b 0 = 1Z}) (d : Maps_laws.doubt) :
    {u : unit | Maps_laws.in_doubt b m d = Maps_laws.doubt_in_degrees b m d} = Maps_laws.degrees_def b; Maps_laws.doubt_told b m d
let (taken_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (k : {k : int | 0 <= k && k <= 4}) (r : int) (c : {c : int | Maps_laws.on_grid m r c}) :
    {u : unit | Maps_spec.taken { b; g = m.grid } k r c = Maps_laws.on_new b m k r c && Maps_refusals.Fault.value k (Maps_laws.on_new b m k r c)} = Maps_laws.taken_told b m k r c
let (state_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (y : {y : int | 1 <= y && y <= 3}) (r : int) (c : {c : int | Maps_laws.on_grid m r c}) :
    {u : unit | Maps_spec.state { b; g = m.grid } y r c = Maps_laws.counts b m y r c && -1 <= Maps_laws.counts b m y r c && Maps_laws.counts b m y r c <= 1} = Maps_laws.state_told b m y r c
let (change_told_ @ total) (a : {a : int | -1 <= a && a <= 1}) (b : {b : int | -1 <= b && b <= 1}) :
    {u : unit | Maps_spec.change a b = (if Maps_laws.known a && Maps_laws.known b then a - b else 2)
    && Maps_spec.loss (Maps_spec.change a b) = (if not (Maps_laws.known a && Maps_laws.known b) then -1 else if a > b then 1 else 0) && Maps_spec.gain (Maps_spec.change a b) = (if not (Maps_laws.known a && Maps_laws.known b) then -1 else if b > a then 1 else 0)} = Maps_laws.change_told a b
let (no_gain_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && Bytes_laws.Says.first b 7 = 0Z}) (y : {y : int | 1 <= y && y <= 3}) (z : {z : int | y <= z && z <= 3}) (r : int) (c : {c : int | Maps_laws.on_grid m r c}) :
    {u : unit | Maps_spec.gain (Maps_spec.change (Maps_laws.counts b m y r c) (Maps_laws.counts b m z r c)) <> 1} = Maps_laws.no_gain b m y z r c
let (at_edge_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (y : year) (r : int) (c : {c : int | Maps_laws.on_grid m r c}) :
    {u : unit | (Distance_laws.distance m y r c = 0) = Distance_laws.stops b m y r c && -1 <= Distance_laws.distance m y r c && (Distance_laws.distance m y r c < 1 || 25 <= Distance_laws.distance m y r c)} = Distance_laws.at_edge b m y r c
let (not_known_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (y : year) (r : int) (c : {c : int | Maps_laws.on_grid m r c && not (Distance_laws.stops b m y r c) && Maps_laws.counts b m y r c <> 1}) :
    {u : unit | Distance_laws.distance m y r c = -1 && Maps_laws.counts b m y r c = -1} = Distance_laws.not_known b m y r c
let (no_edge_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (y : year) (r : int) (c : {c : int | Maps_laws.on_grid m r c && Maps_laws.counts b m y r c = 1 && Distance_laws.distance m y r c = -1}) (i : int) (j : {j : int | Maps_laws.on_grid m i j}) :
    {u : unit | not (Distance_laws.stops b m y i j)} = Distance_laws.no_edge b m y r c i j
let (none_nearer_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (y : year) (r : int) (c : {c : int | Maps_laws.on_grid m r c && 0 < Distance_laws.distance m y r c}) (i : int) (j : {j : int | Maps_laws.on_grid m i j && Distance_laws.stops b m y i j}) :
    {u : unit | Bigint.( <= ) (Distance_laws.Squares.square (Bigint.of_int (Distance_laws.distance m y r c))) (Distance_laws.Squares.apart r c i j)} = Distance_laws.none_nearer b m y r c i j
let (one_near_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (y : year) (r : int) (c : {c : int | Maps_laws.on_grid m r c && 0 < Distance_laws.distance m y r c}) :
    {e : Distance_laws.spot | Maps_laws.on_grid m e.line e.column && Distance_laws.stops b m y e.line e.column && Bigint.( < ) (Distance_laws.Squares.apart r c e.line e.column) (Distance_laws.Squares.square (Bigint.of_int (Distance_laws.distance m y r c + 1)))} @ ghost = Distance_laws.one_near b m y r c
let (no_loss_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) :
    {u : unit | (match m.limit with No_loss -> true | _ -> false) = (Threshold_laws.lost_pixels b m Any = 0)} = Threshold_laws.no_loss_told b m
let (no_edge_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && (match m.limit with No_edge -> true | _ -> false)}) (i : int) (j : {j : int | Maps_laws.on_grid m i j}) :
    {u : unit | 0 < Threshold_laws.lost_pixels b m Any && not (Distance_laws.stops b m 1 i j)} = Threshold_laws.no_edge_told b m i j
let (threshold_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) :
    {u : unit | match m.limit with
    | Within (low, k, v) -> 0 <= k && k <= 24_000_000 && 25 <= low && low <= 600_000_000 && v = low + 25 * k + 12 && Threshold_laws.hold b m low (k + 1)
    | _ -> true} = Threshold_laws.threshold_told b m
let (first_bin_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (fewer : {n : int | 0 <= n}) :
    {u : unit | match m.limit with Within (low, k, _) -> k < fewer || not (Threshold_laws.hold b m low fewer) | _ -> true} = Threshold_laws.first_bin_told b m fewer
let (smallest_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (r : int) (c : {c : int | Maps_laws.on_grid m r c && Threshold_laws.gone b m r c}) :
    {u : unit | match m.limit with Within (low, _, _) -> low <= Distance_laws.distance m 1 r c | _ -> true} = Threshold_laws.smallest_told b m r c
let (least_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m && Threshold_laws.found m}) :
    {e : Distance_laws.spot | Maps_laws.on_grid m e.line e.column && Threshold_laws.gone b m e.line e.column && (match m.limit with Within (low, _, _) -> Distance_laws.distance m 1 e.line e.column = low | _ -> false)} @ ghost = Threshold_laws.least_told b m
let (size_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) :
    {u : unit | let h = Bigint.of_int m.grid.h in let d = Bigint.of_int m.grid.d in Lists.size (Maps_output.out b m) = Bigint.( + ) (Bigint.( * ) 4Z (Bigint.( + ) h d)) (Bigint.( * ) 41Z (Bigint.( * ) h d))} = Maps_output.size_told b m
let (row_at_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (r : {r : int | 0 <= r && r < m.grid.h}) :
    {u : unit | Lists.read [4] (Lists.drop (Maps_output.out b m) (Bigint.( * ) 4Z (Bigint.of_int r))) === Some [Maps_laws.source_of m true r]} = Maps_output.row_at b m r
let (column_at_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (c : {c : int | 0 <= c && c < m.grid.d}) :
    {u : unit | Lists.read [4] (Lists.drop (Maps_output.out b m) (Bigint.( * ) 4Z (Bigint.( + ) (Bigint.of_int m.grid.h) (Bigint.of_int c)))) === Some [Maps_laws.source_of m false c]} = Maps_output.column_at b m c
let (pixel_at_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (r : int) (c : {c : int | Maps_laws.on_grid m r c}) :
    {u : unit | let h = Bigint.of_int m.grid.h in let d = Bigint.of_int m.grid.d in
    Lists.read (Maps_output.widths ()) (Lists.drop (Maps_output.out b m) (Bigint.( + ) (Bigint.( * ) 4Z (Bigint.( + ) h d)) (Bigint.( * ) 41Z (Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) d) (Bigint.of_int c))))) === Some (Maps_output.numbers b m r c)} = Maps_output.pixel_at b m r c
let (refusal_told_ @ total) (why : {w : Maps_spec.reason | match w with Size m | Value m -> 0 <= m && m <= 4 | _ -> true}) :
    {u : unit | Maps_spec.page (Refused why) === Maps_page.refusal why} = Maps_page.refusal_told why
let (made_page_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) :
    {w : Maps_page.words | Maps_spec.page (Made m) === 109 :: 97 :: 100 :: 101 :: 32 :: Words.append w.rows_ (32 :: Words.append w.cols_ (10 :: Maps_page.sure_text m.sure (Maps_page.limit_text m.limit w.limit_)))
    && Lists.writes (Bigint.of_int m.grid.h) w.rows_ && Lists.writes (Bigint.of_int m.grid.d) w.cols_ && (match m.limit with Within (_, _, v) -> Lists.writes (Bigint.of_int v) w.limit_ | _ -> true)} @ ghost = Maps_page.made_page_told b m
let (names_a_map_ @ total) (b : Bytes_spec.bytes) (why : {w : Maps_spec.reason | Maps_spec.refused b === Some w}) :
    {u : unit | match why with Size m | Value m -> 0 <= m && m <= 4 | _ -> true} = Maps_page.names_a_map b why
let (only_one_ @ total) (same_row : row_one @ total) (same_column : column_one @ total) (b : Bytes_spec.bytes) (m : {m : Maps_spec.made | Maps_laws.made_from b m}) (n : {n : Maps_spec.made | Maps_laws.made_from b n}) :
    {u : unit | Maps_output.out b m === Maps_output.out b n && Maps_spec.page (Made m) === Maps_spec.page (Made n)} = Maps_unique.only_one same_row same_column b m n
let (only_reason_ @ total) (b : Bytes_spec.bytes) (why : {w : Maps_spec.reason | Maps_spec.refused b === Some w}) (other : {w : Maps_spec.reason | match w with Size m | Value m -> 0 <= m && m <= 4 | _ -> true}) (f : {f : Maps_refusals.Fault.fault | Maps_refusals.Fault.wrong b f && Maps_refusals.Fault.rank f = Maps_refusals.Fault.rank_said other}) (none_before : ((g : {g : Maps_refusals.Fault.fault | Maps_refusals.Fault.wrong b g}) -> {u : unit | Maps_refusals.Fault.rank_said other <= Maps_refusals.Fault.rank g}) @ total) :
    {u : unit | other === why} = Maps_unique.only_reason b why other f none_before
END
cat > "$out/classes_contract.ml" <<'END'
module View = Vox_string_view
type accepted = {b : Bytes_spec.bytes | Classes_spec.refused b === None}
type result = { text : int list; bytes : int list option; of_ : Classes_spec.made option @@ ghost }
let (run @ total) (s : string) :
    {r : result | let b = View.contents s in match Classes_spec.refused b, r.of_ with
      | Some why, None -> r.bytes === None && r.text === Classes_page.refusal why
      | None, Some m -> Classes_laws.made_from b m && r.bytes === Some (Classes_page.out b) && r.text === Classes_spec.page (Made m)
      | _ -> false} =
  let a = Classes_program.answer_of s in let b = ghost_ (View.contents s) in ghost_ (Classes_spec.right_def b a; Classes_program.can_write_def b a);
  let text = Classes_program.page_of a in
  match Classes_program.output_of s a with
  | Classes_program.Nothing -> ghost_ (match Classes_spec.refused b with Some why -> Classes_page.refusal_told why | None -> ()); { text; bytes = None; of_ = ghost_ None }
  | Classes_program.Ready m -> ghost_ (Classes_laws.made_from_def b m; Classes_page.out_def b);
    let l = Classes_page.all_asked s (Classes_program.classes_in s) m (Classes_program.first s m) (ghost_ 0) in { text; bytes = Some l; of_ = ghost_ (Some m) }
let (in_use_ @ total) (b : Bytes_spec.bytes) (n : int) (i : int) :
    {u : unit | Classes_laws.in_use b n i = (Bytes_laws.Says.word b (32 + 4 * n + 4 * i) = 1 && Bytes_laws.Says.word b (32 + 4 * i) >= 0)} =
  Classes_laws.in_use_def b n i; Classes_laws.use_at_def b n i; Classes_laws.risk_at_def b i
let (given_top_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m}) (i : {i : int | 0 <= i && i < m.pixels && Classes_laws.in_use b m.pixels i}) :
    {u : unit | Classes_laws.risk_at b i <= m.upper_ && 1 <= m.upper_ && (Bytes_laws.Says.first b 3 = 0Z || Bigint.of_int m.upper_ = Bytes_laws.Says.first b 3) && Bytes_laws.Says.first b 0 = Bigint.of_int m.pixels} = Classes_laws.given_top b m i
let (own_top_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m && Bytes_laws.Says.first b 3 = 0Z && m.upper_ <> 0}) :
    {i : int | 0 <= i && i < m.pixels && Classes_laws.in_use b m.pixels i && Classes_laws.risk_at b i = m.upper_} @ ghost = Classes_laws.own_top b m
let (no_top_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m && m.upper_ = 0}) (i : {i : int | 0 <= i && i < m.pixels}) :
    {u : unit | not (Classes_laws.in_use b m.pixels i)} = Classes_laws.no_top b m i
let (some_top_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m && m.upper_ <> 0}) :
    {i : int | 0 <= i && i < m.pixels && Classes_laws.in_use b m.pixels i} @ ghost = Classes_laws.some_top b m
let (result_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m}) (i : {i : int | 0 <= i && i < m.pixels}) :
    {u : unit | let c = Classes_laws.class_at b i in let n = Classes_spec.classes b in Bytes_laws.Says.first b 2 = Bigint.of_int n && -1 <= c && c <= 60
    && (if Classes_laws.use_at b m.pixels i = 0 then c = 0 else Classes_laws.use_at b m.pixels i = 1 && (if Classes_laws.risk_at b i = -1 then c = -1 else Classes_laws.in_use b m.pixels i && 1 <= c && c <= n && Classes_laws.Scale.holds (Bigint.of_int m.upper_) n (Bigint.of_int (Classes_laws.risk_at b i)) c))} = Classes_laws.result_told b m i
let (only_class_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m}) (i : {i : int | 0 <= i && i < m.pixels && Classes_laws.in_use b m.pixels i}) (c : {c : int | 1 <= c && c <= Classes_spec.classes b && Classes_laws.Scale.holds (Bigint.of_int m.upper_) (Classes_spec.classes b) (Bigint.of_int (Classes_laws.risk_at b i)) c}) :
    {u : unit | c = Classes_laws.class_at b i} = Classes_laws.only_class b m i c
let (class_grows_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m}) (i : {i : int | 0 <= i && i < m.pixels && Classes_laws.in_use b m.pixels i}) (k : {k : int | 0 <= k && k < m.pixels && Classes_laws.in_use b m.pixels k && Classes_laws.risk_at b i <= Classes_laws.risk_at b k}) :
    {u : unit | Classes_laws.class_at b i <= Classes_laws.class_at b k && (Classes_laws.risk_at b i <> 0 || Classes_laws.class_at b i = 1) && (Classes_laws.risk_at b i <> m.upper_ || Classes_laws.class_at b i = Classes_spec.classes b)} = Classes_laws.class_grows b m i k
let (nothing_wrong_ @ total) (b : accepted) (f : Classes_refusals.Fault.fault) :
    {u : unit | not (Classes_refusals.Fault.wrong b f)} = Classes_refusals.nothing_wrong b f
let (something_wrong_ @ total) (b : Bytes_spec.bytes) (why : {w : Classes_spec.reason | Classes_spec.refused b === Some w}) :
    {f : Classes_refusals.Fault.fault | Classes_refusals.Fault.wrong b f && Classes_refusals.Fault.rank f = Classes_refusals.Fault.rank_said why} = Classes_refusals.something_wrong b why
let (first_told_ @ total) (b : Bytes_spec.bytes) (why : {w : Classes_spec.reason | Classes_spec.refused b === Some w}) (f : {f : Classes_refusals.Fault.fault | Classes_refusals.Fault.wrong b f}) :
    {u : unit | Classes_refusals.Fault.rank_said why <= Classes_refusals.Fault.rank f} = Classes_refusals.first_told b why f
let (byte_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m}) (i : {i : int | 0 <= i && i < m.pixels}) :
    {u : unit | Lists.size (Classes_page.out b) = Bigint.of_int m.pixels && Lists.read [1] (Lists.drop (Classes_page.out b) (Bigint.of_int i)) === Some [Classes_laws.class_at b i]} = Classes_page.byte_told b m i
let (refusal_told_ @ total) (why : Classes_spec.reason) :
    {u : unit | Classes_spec.page (Refused why) === Classes_page.refusal why} = Classes_page.refusal_told why
let (made_page_told_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m}) :
    {w : Classes_page.words | Classes_spec.page (Made m) === 109 :: 97 :: 100 :: 101 :: 32 :: Words.append w.pixels_ (32 :: Words.append w.top_ [10]) && Lists.writes (Bigint.of_int m.pixels) w.pixels_ && Lists.writes (Bigint.of_int m.upper_) w.top_} @ ghost = Classes_page.made_page_told b m
let (only_result_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m}) (i : {i : int | 0 <= i && i < m.pixels}) (c : {c : int | if Classes_laws.use_at b m.pixels i = 0 then c = 0 else if Classes_laws.risk_at b i = -1 then c = -1 else 1 <= c && Bytes_laws.Says.first b 2 >= Bigint.of_int c && Classes_laws.Scale.holds (Bigint.of_int m.upper_) (Classes_spec.classes b) (Bigint.of_int (Classes_laws.risk_at b i)) c}) :
    {u : unit | c = Classes_laws.class_at b i} = Classes_unique.only_result b m i c
let (only_one_ @ total) (b : Bytes_spec.bytes) (m : {m : Classes_spec.made | Classes_laws.made_from b m}) (n : {n : Classes_spec.made | Classes_laws.made_from b n}) :
    {u : unit | m.pixels = n.pixels && m.upper_ = n.upper_ && Classes_spec.page (Made m) === Classes_spec.page (Made n)} = Classes_unique.only_one b m n
let (only_reason_ @ total) (b : Bytes_spec.bytes) (why : {w : Classes_spec.reason | Classes_spec.refused b === Some w}) (other : Classes_spec.reason) (f : {f : Classes_refusals.Fault.fault | Classes_refusals.Fault.wrong b f && Classes_refusals.Fault.rank f = Classes_refusals.Fault.rank_said other}) (none_before : ((g : {g : Classes_refusals.Fault.fault | Classes_refusals.Fault.wrong b g}) -> {u : unit | Classes_refusals.Fault.rank_said other <= Classes_refusals.Fault.rank g}) @ total) :
    {u : unit | other === why} = Classes_unique.only_reason b why other f none_before
END
cat > "$out/slope_contract.ml" <<'END'
module View = Vox_string_view
type accepted = {b : Bytes_spec.bytes | Slope_spec.refused b === None}
type laid = {b : Bytes_spec.bytes | 48 <= Iarray.length b && 1 <= Slope_spec.rows b && Slope_spec.rows b <= 40_000 && 1 <= Slope_spec.cols b && Slope_spec.cols b <= 40_000 && 48 + 16 * Slope_spec.rows b <= Iarray.length b}
type t = Bigint.t
type slope_one = (n : t) -> (d : {d : t | Bounds_spec.slope_fits n d}) -> (s : {s : t | Bounds_spec.slope_is s n d}) -> (v : {v : t | Bounds_spec.slope_is v n d}) -> {u : unit | s = v}
type result = { text : int list; bytes : int list option; of_ : Slope_spec.answer @@ ghost }
let (run @ total) (s : string) :
    {r : result | let b = View.contents s in Slope_spec.right b r.of_ && match Slope_spec.refused b, r.bytes with
      | Some why, None -> r.text === Slope_page.refusal why
      | None, Some l -> Slope_page.holds b 0 l && r.text === Slope_spec.page r.of_
      | _ -> false} =
  let p = Slope_program.plan s in let a = Slope_program.answer_of s p in let b = ghost_ (View.contents s) in ghost_ (Slope_spec.right_def b a);
  let text = Slope_program.page_of a in
  match Slope_program.output_of s p with
  | Slope_program.Nothing -> ghost_ (match Slope_spec.refused b with Some why -> Slope_page.refusal_told why | None -> ()); { text; bytes = None; of_ = ghost_ a }
  | Slope_program.Ready j -> ghost_ (Slope_program.can_write_def b j);
    let l = Slope_page.all_asked s j (Slope.levels j.Slope.n) (Slope_program.first s j) (ghost_ 0) in { text; bytes = Some l; of_ = ghost_ a }
let (slope_told_ @ total) (b : Bytes_spec.bytes) (r : int) (c : int) (s : int) (sure : bool) :
    {u : unit | Slope_laws.slope_told b r c s sure = (match Slope_laws.steepness b r c with
      | None -> s = -1_000_000 && sure
      | Some q -> let v = Bigint.of_int s in Bounds_spec.slope_fits q.n q.d && Bounds_spec.slope_is v q.n q.d && sure = Bounds_spec.slope_sure v q.n q.d)} = Slope_laws.slope_told_def b r c s sure
let (sides_told_ @ total) (b : laid) :
    {u : unit | Bytes_laws.Says.first b 0 = Bigint.of_int (Slope_spec.rows b) && Bytes_laws.Says.first b 1 = Bigint.of_int (Slope_spec.cols b) && Slope_laws.side b 0 = Slope_spec.rows b && Slope_laws.side b 1 = Slope_spec.cols b} = Slope_laws.sides_told b
let (height_is_ @ total) (b : {b : laid | Slope_laws.full b}) (r : int) (c : int) :
    {u : unit | Slope_spec.there b r c = (match Slope_laws.height_at b r c with Some v -> v | None -> Slope_spec.missing) && (match Slope_laws.height_at b r c with Some v -> v <> Slope_spec.missing | None -> true)
    && (not (0 <= r && r < Slope_spec.rows b && 0 <= c && c < Slope_spec.cols b) || (let p = Slope_spec.spot (Slope_spec.cols b) r c in 0 <= p && p < Slope_spec.pixels b && Slope_spec.height b p = Slope_spec.there b r c && Bigint.( <= ) 0Z (Slope_laws.byte_of b r c)
    && (match Bigint.to_int_opt (Slope_laws.byte_of b r c) with Some i -> Slope_spec.height b p = Bytes_laws.Says.word b i | None -> false)))} = Slope_laws.height_is b r c
let (steepness_told_ @ total) (b : Bytes_spec.bytes) (r : int) (c : int) :
    {u : unit | match Slope_laws.height_at b r c, Slope_laws.height_at b r (c - 1), Slope_laws.height_at b r (c + 1), Slope_laws.height_at b (r - 1) c, Slope_laws.height_at b (r + 1) c with
    | Some _, Some west, Some east, Some north, Some south ->
    let a = Bigint.( * ) 10Z (Bigint.sub (Bigint.of_int east) (Bigint.of_int west)) in let e = Bigint.( * ) 2Z (Slope_laws.step_of b false r) in
    let g = Bigint.( * ) 10Z (Bigint.sub (Bigint.of_int south) (Bigint.of_int north)) in let f = Bigint.( * ) 2Z (Slope_laws.step_of b true r) in
    Slope_laws.steepness b r c === Some { n = Bigint.( + ) (Slope_laws.twice (Bigint.( * ) a f)) (Slope_laws.twice (Bigint.( * ) g e)); d = Slope_laws.twice (Bigint.( * ) e f) }
    | _ -> true} = Slope_laws.steepness_told b r c
let (result_is_ @ total) (b : accepted) (r : {r : int | 0 <= r && r < Slope_spec.rows b}) (c : {c : int | 0 <= c && c < Slope_spec.cols b}) (v : {v : Slope_spec.slope | Slope_spec.is_result b r c v}) :
    {u : unit | Slope_laws.slope_told b r c v.s v.sure} = Slope_laws.result_is b r c v
let (nothing_wrong_ @ total) (b : accepted) (f : Slope_refusals.Fault.fault) :
    {u : unit | not (Slope_refusals.Fault.wrong b f)} = Slope_refusals.nothing_wrong b f
let (something_wrong_ @ total) (b : Bytes_spec.bytes) (why : {w : Slope_spec.reason | Slope_spec.refused b === Some w}) :
    {f : Slope_refusals.Fault.fault | Slope_refusals.Fault.wrong b f && Slope_refusals.Fault.rank f = Slope_refusals.Fault.rank_said why} = Slope_refusals.something_wrong b why
let (first_told_ @ total) (b : Bytes_spec.bytes) (why : {w : Slope_spec.reason | Slope_spec.refused b === Some w}) (f : {f : Slope_refusals.Fault.fault | Slope_refusals.Fault.wrong b f}) :
    {u : unit | Slope_refusals.Fault.rank_said why <= Slope_refusals.Fault.rank f} = Slope_refusals.first_told b why f
let (pixel_at_ @ total) (b : accepted) (l : {l : int list | Slope_page.holds b 0 l}) (r : {r : int | 0 <= r && r < Slope_spec.rows b}) (c : {c : int | 0 <= c && c < Slope_spec.cols b}) :
    {v : Slope_page.pair | let h = Bytes_laws.Says.first b 0 in let w = Bytes_laws.Says.first b 1 in Lists.size l = Bigint.( * ) 5Z (Bigint.( * ) h w)
    && Lists.read [4; 1] (Lists.drop l (Bigint.( * ) 5Z (Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) w) (Bigint.of_int c)))) === Some [v.slope_; v.sure_] && (v.sure_ = 0 || v.sure_ = 1) && Slope_laws.slope_told b r c v.slope_ (v.sure_ = 1)} = Slope_page.pixel_at b l r c
let (refusal_told_ @ total) (why : Slope_spec.reason) :
    {u : unit | Slope_spec.page (Refused why) === Slope_page.refusal why} = Slope_page.refusal_told why
let (made_page_told_ @ total) (b : accepted) (a : {a : Slope_spec.answer | Slope_spec.right b a}) :
    {w : Slope_page.words | Slope_spec.page a === 109 :: 97 :: 100 :: 101 :: 32 :: Words.append w.rows_ (32 :: Words.append w.cols_ [10]) && Lists.writes (Bytes_laws.Says.first b 0) w.rows_ && Lists.writes (Bytes_laws.Says.first b 1) w.cols_} @ ghost = Slope_page.made_page_told b a
let (only_one_ @ total) (same_slope : slope_one @ total) (b : accepted) (l : {l : int list | Slope_page.holds b 0 l}) (o : {o : int list | Slope_page.holds b 0 o}) (x : {a : Slope_spec.answer | Slope_spec.right b a}) (y : {a : Slope_spec.answer | Slope_spec.right b a}) :
    {u : unit | l === o && Slope_spec.page x === Slope_spec.page y} = Slope_unique.only_one same_slope b l o x y
let (only_reason_ @ total) (b : Bytes_spec.bytes) (why : {w : Slope_spec.reason | Slope_spec.refused b === Some w}) (other : Slope_spec.reason) (f : {f : Slope_refusals.Fault.fault | Slope_refusals.Fault.wrong b f && Slope_refusals.Fault.rank f = Slope_refusals.Fault.rank_said other}) (none_before : ((g : {g : Slope_refusals.Fault.fault | Slope_refusals.Fault.wrong b g}) -> {u : unit | Slope_refusals.Fault.rank_said other <= Slope_refusals.Fault.rank g}) @ total) :
    {u : unit | other === why} = Slope_unique.only_reason b why other f none_before
END
cd "$out"; voxc=$native/areas/voxc
for m in $trusted; do $voxc -O3 -w -228 -c $m.mli $m.ml; done
# Warning 228 names a trusted step: in these files it is an error. The one in map_spec.ml switches it off, and trusted.py allows that line.
strict="-O3 -w +228 -warn-error +228"
objects=""
for m in $library $years $others $shared $code; do m=${m##*/}; objects="$objects $m.cmx"; done
for m in $library $years $others; do $voxc $strict -c ${m##*/}.ml; done
for m in $shared $code $laws; do echo "$m"; $voxc $strict -c $m.ml; done
for m in $contracts; do echo "$m"; $voxc $strict -w -223 -c $m.ml; done
# All functions are total, also one that nothing uses: one that is not says nothing. In the laws and the contracts nothing else is done, and
# no file holds a module with the name of another one.
python3 -I "$here/totals.py" $(for m in $laws $contracts; do echo $m.ml; done) -- $(for m in $library $years $others $shared $code; do echo ${m##*/}.ml; done)
[ "$ONLY" = proof ] && finish
$voxc $strict $(for m in $trusted; do echo $m.cmx; done) $objects run.ml -o forest_maps
[ "$ONLY" = program ] && finish
for t in examples step_test compare effects runner_test; do python3 -I "$here/$t.py" "$out/forest_maps"; done
if [ "$1" = lean ]; then python3 -I "$here/lean/check.py"; fi
finish
