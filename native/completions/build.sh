#!/bin/bash
# Checks the proofs of the entries and links the examples and the runner to build/completions, or to the folder given.
# Only the files that they call are built. The pipelines have files with the same names, so each part is packed into a
# module of its own: Areas, Plant, Forest, Relief. Needs the Vox compiler in .tools/vox and z3.
#   build.sh [folder [part ...]]   parts: base land sown curve plant forest relief link
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=${1:-build/completions}; shift || true
parts=${*:-base land sown curve plant forest relief link}
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; voxc=$native/areas/voxc
[[ " $parts " == *" base "* ]] && rm -rf "$out"; mkdir -p "$out"; out=$(cd "$out" && pwd)
vox=../.tools/vox/verification/library
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_real"
library="library/values library/rounding library/fill library/by_key library/levels library/shares completions/helpers"
water="runoff/arith runoff/day runoff/spec runoff/laws runoff/kernel runoff/table balance/balance_spec join/join_spec join/join_laws join/join_kernel"

# Warning 228 names each step that Vox takes without a proof. It is an error in all files but those of the library of
# Vox. The next line searches the text of the files here for what could go round it: a primitive, an [assume], a way to
# another type, and every attribute but [@def], [@def transparent] and [@@decreases ...], as others can turn a warning off.
if grep -nE 'external|assume|Obj|[Mm]agic|Marshal|unsafe|\[%|\{%|\[@' completions/*.ml* | sed -E 's/\[@def( transparent)?\]//g; s/\[@@decreases //g' | grep -E 'external|assume|Obj|[Mm]agic|Marshal|unsafe|\[%|\{%|\[@'; then echo "not allowed in completions" >&2; exit 1; fi
checked="-w +228 -warn-error +228"

# single FILE ...: checks files in the main folder. packed NAME FILE ...: checks files as parts of the module NAME.
single() { for m in "$@"; do cp $m.ml "$out/"; (cd "$out" && $voxc $checked -O3 -c $(basename $m).ml); done; }
packed() {
  local name=$1 dir; dir=$out/$(echo $1 | tr A-Z a-z)_part; shift; rm -rf "$dir"; mkdir -p "$dir"; local cmx=()
  for m in "$@"; do
    cp $m.ml "$dir/"; [ -f $m.mli ] && { cp $m.mli "$dir/"; (cd "$dir" && $voxc $checked -I .. -O3 -for-pack $name -c $(basename $m).mli); }
    (cd "$dir" && $voxc $checked -I .. -O3 -for-pack $name -c $(basename $m).ml); cmx+=($(basename $m).cmx)
  done
  (cd "$dir" && $voxc -I .. -O3 -pack -o ../$(echo $name | tr A-Z a-z).cmx "${cmx[@]}")
}
for part in $parts; do case $part in
  base) # Warning 228 names each primitive of the Vox library that is trusted.
    for m in $trusted; do cp $vox/$m.ml $vox/$m.mli "$out/"; (cd "$out" && $voxc -O3 -w -228 -c $m.mli $m.ml); done
    single $library; packed Areas areas/zone areas/laws areas/kernel ;;
  land) single completions/two_codes completions/trees completions/single ;;
  sown) single drought/drought_spec drought/drought_kernel completions/sown_percent ;;
  curve) single $water completions/curve_number ;;
  plant) packed Plant suitability/spec suitability/products suitability/near_laws suitability/near \
    completions/distances completions/to_target completions/to_feature ;;
  forest) packed Forest deforestation/{risk_spec,spreading,lines,threshold,classes,tables,stage,risk,laws,meaning,plain,says} completions/density ;;
  relief) packed Relief landforms/{filled,landforms_spec,ring,measure,limits,landforms} completions/position_index ;;
  link) cp completions/{told,job,edges,run}.ml "$out/"; cd "$out"
    all="$(for m in $trusted $library; do echo $(basename $m).cmx; done) areas.cmx two_codes.cmx trees.cmx single.cmx
      drought_spec.cmx drought_kernel.cmx sown_percent.cmx $(for m in $water; do echo $(basename $m).cmx; done) curve_number.cmx plant.cmx forest.cmx relief.cmx"; echo $all > link.txt
    $voxc $checked -O3 -c told.ml
# What has to be proved, written out here, so that a law that says less, or nothing, does not pass the build.
cat > completions_contract.ml <<'END'
module Trees_says = struct
open Values
open Two_codes
open Trees
let (accepted_says @ total) (p : plot) (f : {f : figure | is_trees p (Some f)}) (w : fault) :
    {u : unit | on_pixels p f && not (is_fault p w)} =
  Trees.accepted_says p f w
let (refused_says @ total) (p : {p : plot | is_trees p None}) :
    {w : fault | is_fault p w} =
  Trees.refused_says p
end
module Single_says = struct
open Values
open Two_codes
open Single
let (accepted_says @ total) (p : plot) (f : {f : figure | is_single p (Some f)}) (w : fault) :
    {u : unit | on_pixels p f && not (is_fault p w)} =
  Single.accepted_says p f w
let (refused_says @ total) (p : {p : plot | is_single p None}) :
    {w : fault | is_fault p w} =
  Single.refused_says p
end
module Sown_percent_says = struct
open Values
open Two_codes
open Sown_percent
let (same_class @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) (r : int) (k : int) :
    {u : unit | is_class i j r k = has_data (value_at i j r k)} =
  Sown_percent.same_class i j r k
let (same_common @ total) (i : {i : input | accepted i}) (r : int) (k : int) :
    {u : unit | is_compared i r k = is_common i r k} =
  Sown_percent.same_common i r k
let (same_part @ total) (i : {i : input | accepted i}) (p : part) (r : int) (k : int) :
    {u : unit | is_counted i p r k = in_part i p r k} =
  Sown_percent.same_part i p r k
let (says @ total) (i : input) (a : {a : answer | defined i a}) (m : int) :
    {u : unit | on_maps i a m} =
  Sown_percent.says i a m
let (refused_says @ total) (i : {i : input | defined i Refused}) :
    {t : trouble | is_trouble i t} =
  Sown_percent.refused_says i
let (accepted_says @ total) (i : input) (a : {a : answer | defined i a && (match a with Refused -> false | _ -> true)}) (t : trouble) :
    {u : unit | not (is_trouble i t)} =
  Sown_percent.accepted_says i a t
let (one_answer @ total) (i : input) (a : {a : answer | defined i a}) (b : {b : answer | defined i b}) :
    {u : unit | a === b} =
  Sown_percent.one_answer i a b
let (in_order @ total) (i : {i : input | accepted i}) (j : int) :
    {u : unit | 0 <= sown i j && sown i j <= part_area i Common && part_area i Common <= part_area i All} =
  Sown_percent.in_order i j
let (no_common_says @ total) (i : input) (l : {l : extent | defined i (Found (l, No_common))}) (r : int) (k : {k : int | is_place i r k}) :
    {u : unit | not (is_compared i r k)} =
  Sown_percent.no_common_says i l r k
let (common_says @ total) (i : input) (l : extent) (f : {f : found | defined i (Found (l, f)) && (match f with No_common -> false | _ -> true)}) (none
  : ((r : int) -> (k : int) -> {u : unit | not (is_compared i r k)}) @ total) :
    {u : unit | false} =
  Sown_percent.common_says i l f none
let (only_common_counts @ total) (i : input) (h : {h : input | i.ground === h.ground && rows_at i 0 = rows_at h 0 && i.season = h.season}) (l :
  extent) (f : {f : found | defined i (Found (l, f))}) (m : extent) (g : {g : found | defined h (Found (m, g))}) (wide : ((r : int) -> {u : unit |
  length_at i 0 r = length_at h 0 r}) @ total) (crops : ((j : int) -> (r : int) -> (k : int) -> {u : unit | same_crops i h j r k}) @ total) :
    {u : unit | l.common = m.common && f === g} =
  Sown_percent.only_common_counts i h l f m g wide crops
let (no_gap_says @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) (full : ((r : int) -> (k : int) -> {u :
  unit | has_no_gap i r k}) @ total) :
    {u : unit | part_area i Common = part_area i All && (let m = Iarray.Refined.get i.maps j in sown i j = area (Three (8, 10, 11)) { values = m;
      ground = i.ground } (Iarray.length m))} =
  Sown_percent.no_gap_says i j full
(* The conditions of the last two laws. *)
let (same_crops_says @ total) (i : input) (h : input) (j : int) (r : int) (k : int) :
    {u : unit | same_crops i h j r k = (is_common i r k = is_common h r k && (not (is_common i r k) || is_kharif (value_at i j r k) = is_kharif (value_at h j r k)))} =
  same_crops_def i h j r k
let (has_no_gap_says @ total) (i : input) (r : int) (k : int) : {u : unit | has_no_gap i r k = (value_at i i.season r k < 0 || is_common i r k)} = has_no_gap_def i r k
end
module Curve_number_says = struct
open Values
open Curve_number
let (only_one @ total) (runs : bool) (cover : int) (g : int) (n : {n : int | answer_of runs cover g (Number n)}) (m : {m : int | 1 <= m && m <= 100 &&
  Exact.between (steeper runs cover g) (flatter runs cover g) m}) :
    {u : unit | m = n && 1 <= n && n <= 100} =
  Curve_number.only_one runs cover g n m
let (soil_order @ total) (cover : {c : int | 0 <= c && c <= 7}) (g : {g : int | 0 <= g && g <= 3}) (h : {h : int | g <= h && h <= 3}) :
    {u : unit | number cover g <= number cover h} =
  Curve_number.soil_order cover g h
let (cover_order @ total) (g : {g : int | 0 <= g && g <= 3}) :
    {u : unit | number 0 g < number 1 g && number 1 g = number 2 g && number 2 g < number 3 g && number 3 g < number 4 g && number 4 g < number 5 g &&
      number 5 g < number 6 g && number 6 g = 100 && number 7 g = 100} =
  Curve_number.cover_order g
let (label_order @ total) (g : {g : int | 0 <= g && g <= 3}) :
    {u : unit | (let has (label : int) = number (cover_of_label label) g in has 1 < has 2 && has 2 = has 5 && has 5 < has 7 && has 7 < has 4 && has 4
      < has 6)} =
  Curve_number.label_order g
let (water_says @ total) (runs : bool) (label : {l : int | l = 0 || l = 3}) (soil : {c : int | 0 <= Join_spec.group c}) (a : {a : answer |
  label_answer runs label soil a}) :
    {u : unit | match a with Number n -> runs && n = 100 | Holds_all -> not runs | _ -> a === Differs && runs} =
  Curve_number.water_says runs label soil a
let (in_words @ total) (runs : bool) (ground : ground) (cover : {c : int | same_ground ground c}) (soil : int) (a : {a : answer | answer_of runs cover
  (Join_spec.group soil) a}) :
    {u : unit | says ground runs soil a} =
  Curve_number.in_words runs ground cover soil a
let (label_says @ total) (runs : bool) (label : int) (soil : int) (a : {a : answer | label_answer runs label soil a}) :
    {u : unit | says (ground_of_label label) runs soil a} =
  Curve_number.label_says runs label soil a
let (land_says @ total) (runs : bool) (kind : int) (season : int) (soil : int) (a : {a : answer | land_answer runs kind season soil a}) :
    {u : unit | land_says_that runs kind season soil a} =
  Curve_number.land_says runs kind season soil a
let (unit_says @ total) (l : Join_spec.terrain) (s : int) (r : {r : int iarray | are_units l s (Some r)}) (i : {i : int | 0 <= i && i < Iarray.length
  l.kind}) :
    {a : answer | land_says_that l.water_runs_off (item l.kind i) s (item l.soil i) a && (match a with Number n -> item r i = n && 1 <= n && n <= 100
      | Holds_all -> item r i = 0 | No_season -> false | _ -> item r i = -1)} =
  Curve_number.unit_says l s r i
let (no_units @ total) (l : Join_spec.terrain) (s : int) (o : {o : int iarray option | are_units l s o}) :
    {u : unit | match o with | None -> s < 0 || 2 < s || Iarray.length l.soil <> Iarray.length l.kind | Some r -> (s = 0 || s = 1 || s = 2) &&
      Iarray.length l.soil = Iarray.length l.kind && Iarray.length r = Iarray.length l.kind} =
  Curve_number.no_units l s o
end
module To_target_says = struct
open Plant
open Spec
open Near_laws
open Distances
open To_target
let (reached @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < Iarray.length i.values}) (x : {x : int |
  0 <= x && x < columns_in i.values && cell r.distances x y <> -1}) :
    {p : spot | 0 <= p.#column && p.#column < columns_in i.values && 0 <= p.#line && p.#line < Iarray.length i.values && is_target i p.#column p.#line
      && 0 <= cell r.distances x y && Length.at_least (cell r.distances x y) (Length.span i.side x y p.#column p.#line) && Length.less_than_one_more
      (cell r.distances x y) (Length.span i.side x y p.#column p.#line)} =
  Plant.To_target.reached i r y x
let (nearest @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < Iarray.length i.values}) (x : {x : int |
  0 <= x && x < columns_in i.values}) (a : {a : int | 0 <= a && a < columns_in i.values}) (b : {b : int | 0 <= b && b < Iarray.length i.values &&
  is_target i a b}) :
    {u : unit | 0 <= cell r.distances x y && Length.at_least (cell r.distances x y) (Length.span i.side x y a b) && (a <> x || b <> y || cell
      r.distances x y = 0)} =
  Plant.To_target.nearest i r y x a b
let (mask_says @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < Iarray.length i.values}) (x : {x : int
  | 0 <= x && x < columns_in i.values}) :
    {u : unit | cell r.mask x y = (if is_target i x y then 1 else 0)} =
  Plant.To_target.mask_says i r y x
let (sizes_say @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < Iarray.length i.values}) :
    {u : unit | Iarray.length r.mask = Iarray.length i.values && Iarray.length r.distances = Iarray.length i.values && length_of r.mask y = length_of
      i.values y && length_of r.distances y = length_of i.values y} =
  Plant.To_target.sizes_say i r y
let (refused_says @ total) (i : {i : input | right i None}) :
    {f : fault | is_fault i f} =
  Plant.To_target.refused_says i
let (accepted_says @ total) (i : input) (r : {r : maps | right i (Some r)}) (f : fault) :
    {u : unit | not (is_fault i f) && accepted i && measured i r} =
  Plant.To_target.accepted_says i r f
end
module To_feature_says = struct
open Plant
open Spec
open Near_laws
open Distances
open To_feature
let (reached @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < rows_in i.feature}) (x : {x : int | 0 <=
  x && x < columns_of i.feature && cell r.distances x y <> -1}) :
    {p : spot | 0 <= p.#column && p.#column < columns_of i.feature && 0 <= p.#line && p.#line < rows_in i.feature && is_feature i.feature p.#column
      p.#line && 0 <= cell r.distances x y && Length.at_least (cell r.distances x y) (Length.span i.ground x y p.#column p.#line) &&
      Length.less_than_one_more (cell r.distances x y) (Length.span i.ground x y p.#column p.#line)} =
  Plant.To_feature.reached i r y x
let (nearest @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < rows_in i.feature}) (x : {x : int | 0 <=
  x && x < columns_of i.feature}) (a : {a : int | 0 <= a && a < columns_of i.feature}) (b : {b : int | 0 <= b && b < rows_in i.feature && is_feature
  i.feature a b}) :
    {u : unit | 0 <= cell r.distances x y && Length.at_least (cell r.distances x y) (Length.span i.ground x y a b) && (a <> x || b <> y || cell
      r.distances x y = 0)} =
  Plant.To_feature.nearest i r y x a b
let (sizes_say @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < rows_in i.feature}) :
    {u : unit | Iarray.length r.distances = rows_in i.feature && length_of r.distances y = columns_of i.feature} =
  Plant.To_feature.sizes_say i r y
let (accepted_says @ total) (i : input) (r : {r : maps | right i (Some r)}) (f : fault) :
    {u : unit | not (is_fault i f) && accepted i && measured i r} =
  Plant.To_feature.accepted_says i r f
let (refused_says @ total) (i : {i : input | right i None}) :
    {f : fault | is_fault i f} =
  Plant.To_feature.refused_says i
end
module Density_says = struct
open Forest
open Values
open Risk_spec
open Tables
open Plain
open Density
let (test_fitted @ total) (m : maps_of) (b : {b : both | defined m (Densities b)}) (c : cls) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | (let far = b.threshold.far in let g = item m.division i in let d = item b.test.fitted i in if item m.inside i = 1 && item m.s1 i = 1
      && 0 <= item m.s2 i then not (in_class far (item m.d1 i) c) || Part.of_pixel (how_many ((((test_lost m) far) c) g) (size m)) (how_many
      ((((test_counted m) far) c) g) (size m)) d else without_forest (item m.inside i) (item m.s1 i) d)} =
  ghost_ (Forest.Density.test_fitted m b c i)
let (test_predicted @ total) (m : maps_of) (b : {b : both | defined m (Densities b)}) (c : cls) (j : cls) (i : {i : int | 0 <= i && i < size m}) :
    {from : cls | (let far = b.threshold.far in let g = item m.division i in let d = item b.test.predicted i in let n = size m in let all (k : int) =
      how_many (((test_counted_class m) far) k) n in let lost (k : int) = how_many (((test_lost_class m) far) k) n in if item m.inside i = 1 && item
      m.s2 i = 1 then not (in_class far (item m.d2 i) c) || predicted_says m.gap c (how_many ((((test_counted m) far) c) g) n) (how_many ((((test_lost
      m) far) c) g) n) (all c) (lost c) from (all from) (lost from) j (all j) d else without_forest (item m.inside i) (item m.s2 i) d)} @ ghost =
  ghost_ (Forest.Density.test_predicted m b c j i)
let (application_fitted @ total) (m : maps_of) (b : {b : both | defined m (Densities b)}) (c : cls) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | (let far = b.threshold.far in let g = item m.division i in let d = item b.application.fitted i in if item m.inside i = 1 && item m.s1
      i = 1 && 0 <= item m.s3 i then not (in_class far (item m.d1 i) c) || Part.of_pixel (how_many ((((application_lost m) far) c) g) (size m))
      (how_many ((((application_counted m) far) c) g) (size m)) d else without_forest (item m.inside i) (item m.s1 i) d)} =
  ghost_ (Forest.Density.application_fitted m b c i)
let (application_predicted @ total) (m : maps_of) (b : {b : both | defined m (Densities b)}) (c : cls) (j : cls) (i : {i : int | 0 <= i && i < size
  m}) :
    {from : cls | (let far = b.threshold.far in let g = item m.division i in let d = item b.application.predicted i in let n = size m in let all (k :
      int) = how_many (((application_counted_class m) far) k) n in let lost (k : int) = how_many (((application_lost_class m) far) k) n in if item
      m.inside i = 1 && item m.s3 i = 1 then not (in_class far (item m.d3 i) c) || predicted_says m.gap c (how_many ((((application_counted m) far) c)
      g) n) (how_many ((((application_lost m) far) c) g) n) (all c) (lost c) from (all from) (lost from) j (all j) d else without_forest (item
      m.inside i) (item m.s3 i) d)} @ ghost =
  ghost_ (Forest.Density.application_predicted m b c j i)
let (refused_says @ total) (m : {m : maps | defined m Bad_maps}) :
    {f : fault | is_fault m f} =
  ghost_ (Forest.Density.refused_says m)
let (accepted_says @ total) (m : maps) (b : {b : both | defined m (Densities b)}) (f : fault) :
    {i : int | not (is_fault m f) && 0 <= i && i < size m && item m.inside i = 1 && item m.s1 i = 1 && item m.s3 i = 0} =
  ghost_ (Forest.Density.accepted_says m b f)
let (no_classes_says @ total) (m : {m : maps | defined m No_classes}) (f : fault) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | not (is_fault m f) && not (item m.inside i = 1 && item m.s1 i = 1 && item m.s3 i = 0)} =
  ghost_ (Forest.Density.no_classes_says m f i)
let (threshold_says @ total) (m : maps) (b : {b : both | defined m (Densities b)}) :
    {u : unit | threshold_is m b.threshold} =
  ghost_ (Forest.Density.threshold_says m b)
let (sizes_say @ total) (m : maps) (b : {b : both | defined m (Densities b)}) :
    {u : unit | (let n = Iarray.length m.inside in Iarray.length b.test.fitted = n && Iarray.length b.test.predicted = n && Iarray.length
      b.application.fitted = n && Iarray.length b.application.predicted = n)} =
  ghost_ (Forest.Density.sizes_say m b)
end
module Position_index_says = struct
open Relief
open Landforms_spec
open Ring
open Measure
open Landforms
open Position_index
let (pixel_index @ total) (r : rule) (m : land_maps) (o : {o : result | is_result r m o && surveyed m}) (large : bool) (y : int) (x : int) :
    {u : unit | sums_of (positions_at large o) (sums_at large o) && is_index (sums_at large o) (at (positions_at large o) y x) (at (indexes_at large
      o) y x) && (if 0 <= x && x < width m.ground y && inside (at m.area y x) then is_position (seen_in r m o) (ring_at large r) y x (at (positions_at
      large o) y x) else at (positions_at large o) y x = none () && at (indexes_at large o) y x = none ())} =
  Relief.Position_index.pixel_index r m o large y x
let (index_says @ total) (s : sums) (t : {t : int | t <> none () && 0 < Bigint.compare (spread s) 0Z}) (q : {q : int | is_index s t q}) (u : above)
  (low : Bigint.t) (high : {h : Bigint.t | about_root (spread s) u low h}) :
    {w : unit | Said.near s.n s.sum t u low high q} =
  Relief.Position_index.index_says s t q u low high
let (none_says @ total) (s : sums) (t : int) (q : {q : int | is_index s t q}) :
    {w : unit | (q = none ()) = (t = none () || Bigint.compare (Bigint.mul s.n s.squares) (Bigint.mul s.sum s.sum) <= 0)} =
  Relief.Position_index.none_says s t q
let (in_order @ total) (s : {s : sums | 0 < Bigint.compare (spread s) 0Z}) (t : {t : int | t <> none ()}) (u : {u : int | u <> none () && t <= u}) (q
  : {q : int | is_index s t q}) (r : {r : int | is_index s u r}) :
    {w : unit | Bigint.compare s.n 0Z < 0 || q <= r} =
  Relief.Position_index.in_order s t u q r
let (half @ total) (s : {s : sums | 0 < Bigint.compare (spread s) 0Z}) (t : {t : int | t <> none ()}) (q : {q : int | is_index s t q}) :
    {w : unit | (500 <= q) = (Bigint.compare s.sum (Bigint.mul s.n (Bigint.of_int t)) <= 0)} =
  Relief.Position_index.half s t q
let (classes_agree @ total) (s : {s : sums | 0 < Bigint.compare (spread s) 0Z}) (t : {t : int | t <> none ()}) (k : {k : int | 300 <= k && k <= 3000})
  (q : {q : int | is_index s t q}) :
    {w : unit | (place_of s k t === High) = (100 * k <= q) && (not (place_of s k t === Low) || q <= -100 * k) && (not (q < -100 * k) || place_of s k t
      === Low)} =
  Relief.Position_index.classes_agree s t k q
let (squares_say @ total) (s : sums) (t : {t : int | t <> none () && 0 < Bigint.compare (spread s) 0Z}) (q : {q : int | is_index s t q}) :
    {w : unit | Squared.says s.n s.sum s.squares t q} =
  Relief.Position_index.squares_say s t q
let (sizes_say @ total) (r : rule) (m : land_maps) (o : {o : result | is_result r m o && surveyed m}) (large : bool) (y : int) :
    {u : unit | Iarray.length (indexes_at large o) = Iarray.length m.ground && width (indexes_at large o) y = width m.ground y} =
  Relief.Position_index.sizes_say r m o large y
let (result_says @ total) (r : rule) (m : land_maps) (o : {o : result | is_result r m o}) (f : fault) :
    {a : said | match a with | Refused e -> is_fault m e && not (surveyed m) && Iarray.length o.small = 0 && Iarray.length o.large = 0 | Answered ->
      not (is_fault m f) && surveyed m && Iarray.length o.small = Iarray.length m.ground && Iarray.length o.large = Iarray.length m.ground} =
  Relief.Position_index.result_says r m o f
end
module Told_says = struct
open Two_codes
open Told
let (trees @ total) (s : space) (p : plot) (w : fault) :
    {o : figure option | match o with Some f -> Trees.on_pixels p f && not (is_fault p w) | None -> not (good p)} =
  Told.trees s p w
let (single @ total) (s : space) (p : plot) (w : fault) :
    {o : figure option | match o with Some f -> Single.on_pixels p f && not (is_fault p w) | None -> not (good p)} =
  Told.single s p w
let (sown_percent @ total) (s : space) (i : Sown_percent.input) (m : int) (t : Sown_percent.trouble) :
    {a : Sown_percent.answer | Sown_percent.on_maps i a m && (match a with Refused -> not (Sown_percent.accepted i) | _ -> not
      (Sown_percent.is_trouble i t))} =
  Told.sown_percent s i m t
let (of_label @ total) (runs : bool) (label : int) (soil : int) :
    {a : Curve_number.answer | Curve_number.says (Curve_number.ground_of_label label) runs soil a} =
  Told.of_label runs label soil
let (of_land @ total) (runs : bool) (kind : int) (season : int) (soil : int) :
    {a : Curve_number.answer | Curve_number.land_says_that runs kind season soil a} =
  Told.of_land runs kind season soil
let (units @ total) (l : Join_spec.terrain) (s : int) (i : int) :
    {o : row | match o.numbers with | None -> s < 0 || 2 < s || Iarray.length l.soil <> Iarray.length l.kind | Some r -> 0 <= s && s <= 2 &&
      Iarray.length l.soil = Iarray.length l.kind && Iarray.length r = Iarray.length l.kind && (i < 0 || Iarray.length l.kind <= i ||
      (Curve_number.land_says_that l.water_runs_off (Values.item l.kind i) s (Values.item l.soil i) o.behind && (match o.behind with | Number n ->
      Values.item r i = n && 1 <= n && n <= 100 | Holds_all -> Values.item r i = 0 | No_season -> false | _ -> Values.item r i = -1)))} =
  Told.units l s i
end
module Told_says_density_of = struct
open Two_codes
open Told
open Forest
open Density_of
let (density @ total) (z : {z : Risk_spec.column | Iarray.length z = 200_000}) (m : Risk_spec.input) (f : Density.fault) (i : int) :
    {a : Density.answer | match a with | Bad_maps -> not (Risk_spec.valid m) | No_classes -> not (Density.is_fault m f) && (i < 0 || Risk_spec.size m
      <= i || not (Values.item m.inside i = 1 && Values.item m.s1 i = 1 && Values.item m.s3 i = 0)) | Densities b -> not (Density.is_fault m f) &&
      Density.threshold_is m b.threshold && Density.defined m a} =
  Told.Density_of.density z m f i
end
module Told_says_distance_of = struct
open Two_codes
open Told
open Plant
open Distance_of
let (to_target @ total) (i : To_target.input) (f : To_target.fault) (y : int) (x : int) (b : int) (a : int) :
    {o : To_target.maps found | match o.maps with | None -> not (To_target.accepted i) | Some r -> not (To_target.is_fault i f) && To_target.measured
      i r && (let inside (y : int) (x : int) = 0 <= y && y < Iarray.length i.values && 0 <= x && x < Distances.columns_in i.values in let d =
      Spec.cell r.distances x y in not (inside y x) || (Spec.cell r.mask x y = (if To_target.is_target i x y then 1 else 0) && -1 <= d && (d = -1 ||
      (inside o.line o.column && To_target.is_target i o.column o.line && (let far = To_target.Length.span i.side x y o.column o.line in
      To_target.Length.at_least d far && To_target.Length.less_than_one_more d far))) && (not (inside b a && To_target.is_target i a b) || (0 <= d &&
      To_target.Length.at_least d (To_target.Length.span i.side x y a b)))))} =
  Told.Distance_of.to_target i f y x b a
let (to_feature @ total) (i : To_feature.input) (f : To_feature.fault) (y : int) (x : int) (b : int) (a : int) :
    {o : To_feature.maps found | match o.maps with | None -> not (To_feature.accepted i) | Some r -> not (To_feature.is_fault i f) &&
      To_feature.measured i r && (let h : int = To_feature.rows_in i.feature in let w : int = To_feature.columns_of i.feature in let d = Spec.cell
      r.distances x y in y < 0 || h <= y || x < 0 || w <= x || (-1 <= d && (d = -1 || (0 <= o.line && o.line < h && 0 <= o.column && o.column < w &&
      To_feature.is_feature i.feature o.column o.line && (let far = To_feature.Length.span i.ground x y o.column o.line in To_feature.Length.at_least
      d far && To_feature.Length.less_than_one_more d far))) && (b < 0 || h <= b || a < 0 || w <= a || not (To_feature.is_feature i.feature a b) || (0
      <= d && To_feature.Length.at_least d (To_feature.Length.span i.ground x y a b)))))} =
  Told.Distance_of.to_feature i f y x b a
end
module Told_says_index_of = struct
open Two_codes
open Told
open Relief
open Index_of
let (position_index @ total) (r : Landforms.rule) (m : Landforms.land_maps) (a : {a : Landforms.answer | Landforms.from_right r m a}) (f :
  Position_index.fault) (large : bool) (y : int) (x : int) :
    {o : Position_index.result | Position_index.is_result r m o && (if Landforms.surveyed m then not (Position_index.is_fault m f) && (let s =
      Position_index.sums_at large o in let t = Landforms_spec.at (Position_index.positions_at large o) y x in let q = Landforms_spec.at
      (Position_index.indexes_at large o) y x in if t = -1_000_000_000_000 || Bigint.( <= ) (Bigint.mul s.n s.squares) (Bigint.mul s.sum s.sum) then q
      = -1_000_000_000_000 else Position_index.Squared.says s.n s.sum s.squares t q) else Iarray.length o.small = 0 && Iarray.length o.large = 0)} =
  Told.Index_of.position_index r m a f large y x
end
END
    $voxc $checked -O3 -c completions_contract.ml
    $voxc $checked -O3 $all job.ml edges.ml -o edges; $voxc $checked -O3 $all job.ml run.ml -o run; ./edges; cd "$native" ;;
esac; done
