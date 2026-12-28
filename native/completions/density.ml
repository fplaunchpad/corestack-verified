(* Entry 193, deforestation-density-map: the share of its region that was deforested, times the area of a pixel, for every
   pixel, before the density is adjusted to an amount.

   The classes of distance, the counts of the regions and the rates are those of [Threshold], [Classes] and [Tables]. A
   density is in square millimetres for a pixel of 25 m by 25 m, which has 625,000,000. A hectare is 10^10 of them. *)
open Values
open Risk_spec
open Tables

(* {1 Definition} *)

module Exact = struct
  open Bigint
  (* [d] is 625,000,000 * lost / all, rounded down. *)
  let[@def] is_density (lost : int) (all : int) (d : int) =
    of_int d * of_int all <= 625_000_000Z * of_int lost && 625_000_000Z * of_int lost < (of_int d + 1Z) * of_int all
end

(* A pixel that was forest at the start, with a known state at the end, has the density of its own region. One that was no
   forest has 0, and all others -1. *)
let[@def] fitted_is (s : stage) (i : int) (d : int) =
  let r : int = learnt s i in
  if 0 <= r then 1 <= all_of s r && 0 <= d && Exact.is_density (lost_of s r) (all_of s r) d
  else if item s.within i = 1 && item s.before i = 0 then d = 0 else d = -1

(* A pixel with forest at the start of the prediction has the density of the rate of its region, which can come from its
   class or from another class, and -2 when there is no rate. One without forest has 0, and all others -1. *)
let[@def] predicted_is (s : stage) (i : int) (d : int) =
  let r : int = place s i in
  if 0 <= r then (match rate_of s r with Some f -> 0 <= d && Exact.is_density f.hit f.out_of d | None -> d = -2)
  else if item s.within i = 1 && item s.now i = 0 then d = 0 else d = -1

type densities = { fitted : column; predicted : column }

let[@def] are_densities (s : stage) (d : densities) =
  let n : int = Iarray.length s.within in
  Iarray.length d.fitted = n && Iarray.length d.predicted = n
  && Fill.every (fitted_is s) d.fitted 0 n && Fill.every (predicted_is s) d.predicted 0 n

(* The stages of [Risk_spec]. The amounts do not matter here. *)
let[@def] test_of (m : maps) (far : int) = test_stage m far 0
let[@def] application_of (m : maps) (far : int) = application_stage m far 0

type both = { threshold : threshold; test : densities; application : densities }

type answer =
  | Bad_maps      (* the input is not valid *)
  | No_classes    (* no forest was lost from the first year to the last, so there is no limit for the classes *)
  | Densities of both

let[@def] defined (m : maps) (a : answer) =
  match a with
  | Bad_maps -> not (valid m)
  | No_classes -> valid m && losses m.inside m.s1 m.s3 (size m) = 0
  | Densities b ->
    valid m && losses m.inside m.s1 m.s3 (size m) <> 0 && is_threshold m b.threshold
    && are_densities (test_of m b.threshold.far) b.test && are_densities (application_of m b.threshold.far) b.application

(* {1 The regions} *)

let[@def] fit_of (s : stage) (r : int) (d : int) = if 1 <= all_of s r then 0 <= d && Exact.is_density (lost_of s r) (all_of s r) d else d = -2
let[@def] prediction_of (s : stage) (r : int) (d : int) =
  match rate_of s r with Some f -> 0 <= d && Exact.is_density f.hit f.out_of d | None -> d = -2

let (times_area @ total) (l : {l : int | 0 <= l}) (a : {a : int | 1 <= a && l <= a}) : {d : int | 0 <= d && Exact.is_density l a d} =
  let x : Spreading.fraction = { yn = 625_000_000Z; yd = 1Z } in
  let d = Spreading.density x l a in
  ghost_ (Spreading.floors_def (Bigint.mul x.yn (Bigint.of_int l)) (Bigint.mul x.yd (Bigint.of_int a)) d; Exact.is_density_def l a d);
  d

type regions = {c : column | Iarray.length c = 30_000}

let (fits @ total) (t : tally) (z : regions) : {d : regions | Fill.every (fit_of t.s) d 0 30_000} =
  let s = t.s in
  Fill.tabulate (fit_of s) 30_000 (fun r ->
    let a = all_at t r in
    let l = lost_at t r in
    ghost_ (region_range s r);
    let d = if 1 <= a then times_area l a else -2 in
    ghost_ (fit_of_def s r d); d) z

let (predictions @ total) (t : tally) (k : {k : sums | sums_of t.s k}) (z : regions) : {d : regions | Fill.every (prediction_of t.s) d 0 30_000} =
  let s = t.s in
  Fill.tabulate (prediction_of s) 30_000 (fun r ->
    match rate_at t k r with
    | Some f ->
      ghost_ (is_fraction_def (Some f));
      let d = times_area f.hit f.out_of in
      ghost_ (prediction_of_def s r d); d
    | None -> ghost_ (prediction_of_def s r (-2)); -2) z

(* {1 The pixels} *)

(* The region of a counted pixel has a counted pixel. *)
let rec (has_one @ total) (s : stage) (i : int) (n : {n : int | 0 <= i && i < n}) : {u : unit | 1 <= By_key.sum (learnt s) By_key.one (learnt s i) n} =
  ghost_ (let r = learnt s i in
    By_key.sum_def (learnt s) By_key.one r n; By_key.one_def (n - 1);
    By_key.count_def (learnt s) r (n - 1); By_key.count_range (learnt s) r (n - 1);
    if i = n - 1 then () else has_one s i (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

let (learnt_range @ total) (s : ready) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {u : unit | learnt s i < 30_000 && (learnt s i < 0 || 1 <= all_of s (learnt s i)) && (0 <= learnt s i) = counted s.within s.before s.after i} =
  ghost_ (learnt_def s i; ready_def s; clean_at s (Iarray.length s.within) i; clean_def s i; counted_def s.within s.before s.after i;
    Classes.class_range s.limit (item s.near i); number_def (class_of s.limit (item s.near i)) (item s.part i);
    has_one s i (Iarray.length s.within); all_of_def s (learnt s i); By_key.count_def (learnt s) (learnt s i) (Iarray.length s.within))

let (stage_densities @ total) (s : ready) (c : {c : column | knows s c}) (z : regions) (y : {y : column | Iarray.length y = 30}) :
    {d : densities | are_densities s d} =
  let k = count s c z in
  let t = { s; k } in
  let u = add_up t y in
  let own = fits t z in
  let rates = predictions t u z in
  let n = Iarray.length s.within in
  let fitted = Fill.tabulate (fitted_is s) n (fun i ->
    let r = learnt_at s c i in
    ghost_ (learnt_range s i);
    if 0 <= r then begin
      let d = get own r in
      ghost_ (Fill.every_at (fit_of s) own r 0 30_000; item_def own r; fit_of_def s r d; fitted_is_def s i d); d
    end else begin
      let d = if get s.within i = 1 && get s.before i = 0 then 0 else -1 in
      ghost_ (fitted_is_def s i d); d
    end) s.within in
  let predicted = Fill.tabulate (predicted_is s) n (fun i ->
    let r = place_at s c i in
    if 0 <= r then begin
      let d = get rates r in
      ghost_ (Fill.every_at (prediction_of s) rates r 0 30_000; item_def rates r; prediction_of_def s r d; predicted_is_def s i d); d
    end else begin
      let d = if get s.within i = 1 && get s.now i = 0 then 0 else -1 in
      ghost_ (predicted_is_def s i d); d
    end) s.within in
  let d = { fitted; predicted } in
  ghost_ (are_densities_def s d);
  d

(* {1 The program}  [z] is an array to take others from, as for [Risk.risk]. *)
let (density @ total) (z : {z : column | Iarray.length z = 200_000}) (m : input) : {a : answer | defined m a} =
  if not (Threshold.is_valid m) then begin ghost_ (defined_def m Bad_maps); Bad_maps end
  else begin
    let { Threshold.all; later = _; smallest } = Threshold.look_at m in
    ghost_ (Threshold.losses_range m.inside m.s1 m.s3 (size m));
    if all = 0 then begin ghost_ (defined_def m No_classes); No_classes end
    else begin
      let threshold = Threshold.find m all smallest (Risk.first z 4_000) in
      let far = threshold.far in
      let c = Classes.classes far (Risk.first z far) in
      let regions = Risk.first z 30_000 in
      let thirty = Risk.first z 30 in
      let s = test_stage m far 0 in
      ghost_ (valid_def m; test_of_def m far; test_stage_def m far 0; Risk.test_clean m far 0 (size m); ready_def s; knows_def s c);
      let test = stage_densities s c regions thirty in
      let a = application_stage m far 0 in
      ghost_ (application_of_def m far; application_stage_def m far 0; Risk.application_clean m far 0 (size m); ready_def a; knows_def a c);
      let application = stage_densities a c regions thirty in
      let b = { threshold; test; application } in
      ghost_ (defined_def m (Densities b));
      Densities b
    end
  end

(* {1 A second time, on the columns of the input}

   [Plain] says each count of a region as a number of pixels: [how_many f n] is the number of places below [n] for which
   [f] holds, and [f] reads the columns. *)
open Plain

module Part = struct
  open Bigint
  (* The [lost] of [all] pixels, as a part of a pixel of 25,000 by 25,000 millimetres, to less than a square millimetre. *)
  let[@def] of_pixel (lost : int) (all : int) (d : int) =
    0Z < of_int all && 0Z <= of_int d && of_int d <= 25_000Z * 25_000Z
    && of_int all * of_int d <= of_int lost * 25_000Z * 25_000Z && of_int lost * 25_000Z * 25_000Z < of_int all * of_int d + of_int all
  let (from_density @ total) (lost : int) (all : {a : int | 0Z < of_int a && of_int lost <= of_int a}) (d : {d : int | 0Z <= of_int d && Exact.is_density lost all d}) :
      {u : unit | of_pixel lost all d} =
    Exact.is_density_def lost all d; of_pixel_def lost all d;
    if of_int d <= 625_000_000Z then () else begin
      let (over @ total) (a : {a : Bigint.t | 0Z < a}) (d : {d : Bigint.t | 625_000_000Z < d}) : {u : unit | 625_000_000Z * a < d * a} = () in
      over (of_int all) (of_int d)
    end
end

let (of_stage @ total) (s : ready) (d : {d : densities | are_densities s d}) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {u : unit | fitted_is s i (item d.fitted i) && predicted_is s i (item d.predicted i)} =
  ghost_ (are_densities_def s d; let n = Iarray.length s.within in
    Fill.every_at (fitted_is s) d.fitted i 0 n; Fill.every_at (predicted_is s) d.predicted i 0 n; item_def d.fitted i; item_def d.predicted i)

(* What a pixel of the prediction gets. [n] and [l] are the counted and the lost pixels of its own region, [nc] and [lc]
   those of its class. When both have none, it is the rate of another class [from], if the choice [gap] allows one and there
   is one: [nf] and [lf] are its pixels. [nj] is the number of counted pixels in any other class [j]. *)
let[@def] predicted_says (gap : int) (c : int) (n : int) (l : int) (nc : int) (lc : int) (from : int) (nf : int) (lf : int) (j : int) (nj : int) (d : int) =
  if 1 <= n then Part.of_pixel l n d
  else if 1 <= nc then Part.of_pixel lc nc d
  else if d = -2 then gap = 0 || nj < 1
  else gap <> 0 && from <> c && Part.of_pixel lf nf d && (nj < 1 || Says.stands_in gap c from j)

(* The class from which the rate of a region comes, and 1 when it has none. *)
let[@def] origin (s : stage) (r : int) = match rate_of s r with Some f -> f.origin | None -> 1

let (origin_range @ total) (s : ready) (r : region) : {u : unit | 1 <= origin s r && origin s r <= 30} =
  ghost_ (origin_def s r; fraction s r; is_fraction_def (rate_of s r))

type division = {g : int | 0 <= g && g <= 999}

let (stage_says @ total) (s : ready) (c : cls) (g : division) (j : cls) (i : {i : int | place s i = number c g}) (d : {d : int | predicted_is s i d}) :
    {u : unit | (let r = number c g in let e = origin s r in
      predicted_says s.choice c (all_of s r) (lost_of s r) (class_all s c 1000) (class_lost s c 1000) e (class_all s e 1000) (class_lost s e 1000)
        j (class_all s j 1000) d)} =
  ghost_ (let r = number c g in
    let _ = region c g in
    predicted_is_def s i d; origin_def s r; Says.rate_line s c g j; fraction s r; is_fraction_def (rate_of s r);
    let e = origin s r in
    predicted_says_def s.choice c (all_of s r) (lost_of s r) (class_all s c 1000) (class_lost s c 1000) e (class_all s e 1000) (class_lost s e 1000) j (class_all s j 1000) d;
    match rate_of s r with
    | Some f -> Says.rate_says_def s c g f.origin f.hit f.out_of; Part.from_density f.hit f.out_of d
    | None -> ())

(* The state of a pixel, in words: 1 forest, 0 none, -1 not known. *)
let[@def] without_forest (inside : int) (state : int) (d : int) = if inside = 1 && state = 0 then d = 0 else d = -1

type maps_of = {m : maps | valid m}

(* {2 The test: from the first year to the second, and the forest of the second year}  [c] and [g] are the class of distance and the division of the pixel. *)

let (test_fitted @ total) (m : maps_of) (b : {b : both | defined m (Densities b)}) (c : cls) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | (let far = b.threshold.far in let g = item m.division i in let d = item b.test.fitted i in
      if item m.inside i = 1 && item m.s1 i = 1 && 0 <= item m.s2 i then
        not (in_class far (item m.d1 i) c)
        || Part.of_pixel (how_many ((((test_lost m) far) c) g) (size m)) (how_many ((((test_counted m) far) c) g) (size m)) d
      else without_forest (item m.inside i) (item m.s1 i) d)} =
  ghost_ (defined_def m (Densities b); let far = b.threshold.far in let g = item m.division i in let d = item b.test.fitted i in
    Laws.threshold_range m b.threshold; Laws.stages_ready m far 0;
    test_of_def m far; let s = test_stage m far 0 in test_stage_def m far 0;
    of_stage s b.test i; fitted_is_def s i d; without_forest_def (item m.inside i) (item m.s1 i) d;
    learnt_range s i; counted_def m.inside m.s1 m.s2 i; valid_says m i; pixel_says_def m i; year_says_def (item m.s2 i) (item m.d2 i);
    if item m.inside i = 1 then begin
      test_pixel m far 0 c g i; test_figures m far 0 c g; test_counted_def m far c g i; let _ = region c g in
      region_range s (number c g); if learnt s i = number c g then Part.from_density (lost_of s (number c g)) (all_of s (number c g)) d else ()
    end else ())

let (test_predicted @ total) (m : maps_of) (b : {b : both | defined m (Densities b)}) (c : cls) (j : cls) (i : {i : int | 0 <= i && i < size m}) :
    {from : cls | (let far = b.threshold.far in let g = item m.division i in let d = item b.test.predicted i in let n = size m in
      let all (k : int) = how_many (((test_counted_class m) far) k) n in
      let lost (k : int) = how_many (((test_lost_class m) far) k) n in
      if item m.inside i = 1 && item m.s2 i = 1 then
        not (in_class far (item m.d2 i) c)
        || predicted_says m.gap c (how_many ((((test_counted m) far) c) g) n) (how_many ((((test_lost m) far) c) g) n) (all c) (lost c)
             from (all from) (lost from) j (all j) d
      else without_forest (item m.inside i) (item m.s2 i) d)} @ ghost =
  ghost_ (defined_def m (Densities b); let far = b.threshold.far in let g = item m.division i in let d = item b.test.predicted i in
    Laws.threshold_range m b.threshold; Laws.stages_ready m far 0;
    test_of_def m far; let s = test_stage m far 0 in test_stage_def m far 0;
    of_stage s b.test i; predicted_is_def s i d; without_forest_def (item m.inside i) (item m.s2 i) d;
    Stage.place_range s i; valid_says m i; pixel_says_def m i;
    if item m.inside i = 1 then begin
      test_pixel m far 0 c g i; test_figures m far 0 c g; test_forest_def m far c g i; let r = region c g in
      let e = origin s r in origin_range s r;
      test_figures m far 0 e g; test_figures m far 0 j g;
      if place s i = r then stage_says s c g j i d else ();
      e
    end else 1)

(* {2 The application: from the first year to the third, and the forest of the third year}  [c] and [g] are the class of distance and the division of the pixel. *)

let (application_fitted @ total) (m : maps_of) (b : {b : both | defined m (Densities b)}) (c : cls) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | (let far = b.threshold.far in let g = item m.division i in let d = item b.application.fitted i in
      if item m.inside i = 1 && item m.s1 i = 1 && 0 <= item m.s3 i then
        not (in_class far (item m.d1 i) c)
        || Part.of_pixel (how_many ((((application_lost m) far) c) g) (size m)) (how_many ((((application_counted m) far) c) g) (size m)) d
      else without_forest (item m.inside i) (item m.s1 i) d)} =
  ghost_ (defined_def m (Densities b); let far = b.threshold.far in let g = item m.division i in let d = item b.application.fitted i in
    Laws.threshold_range m b.threshold; Laws.stages_ready m far 0;
    application_of_def m far; let s = application_stage m far 0 in application_stage_def m far 0;
    of_stage s b.application i; fitted_is_def s i d; without_forest_def (item m.inside i) (item m.s1 i) d;
    learnt_range s i; counted_def m.inside m.s1 m.s3 i; valid_says m i; pixel_says_def m i; year_says_def (item m.s3 i) (item m.d3 i);
    if item m.inside i = 1 then begin
      application_pixel m far 0 c g i; application_figures m far 0 c g; application_counted_def m far c g i; let _ = region c g in
      region_range s (number c g); if learnt s i = number c g then Part.from_density (lost_of s (number c g)) (all_of s (number c g)) d else ()
    end else ())

let (application_predicted @ total) (m : maps_of) (b : {b : both | defined m (Densities b)}) (c : cls) (j : cls) (i : {i : int | 0 <= i && i < size m}) :
    {from : cls | (let far = b.threshold.far in let g = item m.division i in let d = item b.application.predicted i in let n = size m in
      let all (k : int) = how_many (((application_counted_class m) far) k) n in
      let lost (k : int) = how_many (((application_lost_class m) far) k) n in
      if item m.inside i = 1 && item m.s3 i = 1 then
        not (in_class far (item m.d3 i) c)
        || predicted_says m.gap c (how_many ((((application_counted m) far) c) g) n) (how_many ((((application_lost m) far) c) g) n) (all c) (lost c)
             from (all from) (lost from) j (all j) d
      else without_forest (item m.inside i) (item m.s3 i) d)} @ ghost =
  ghost_ (defined_def m (Densities b); let far = b.threshold.far in let g = item m.division i in let d = item b.application.predicted i in
    Laws.threshold_range m b.threshold; Laws.stages_ready m far 0;
    application_of_def m far; let s = application_stage m far 0 in application_stage_def m far 0;
    of_stage s b.application i; predicted_is_def s i d; without_forest_def (item m.inside i) (item m.s3 i) d;
    Stage.place_range s i; valid_says m i; pixel_says_def m i;
    if item m.inside i = 1 then begin
      application_pixel m far 0 c g i; application_figures m far 0 c g; application_forest_def m far c g i; let r = region c g in
      let e = origin s r in origin_range s r;
      application_figures m far 0 e g; application_figures m far 0 j g;
      if place s i = r then stage_says s c g j i d else ();
      e
    end else 1)

(* {2 When there are no maps}  What can be wrong with the input. The input is refused when, and only when, one of these is
   so: [refused_says] and [accepted_says]. *)

type fault =
  | Pixels         (* no pixel, or more than 4,096 by 4,096 *)
  | Years          (* not in order, or more than 100 years in all *)
  | Gap            (* not 0, 1 or 2 *)
  | Ahead          (* not from 1 to 100 *)
  | Pixel of int   (* the entries of this pixel *)

(* A state with its distance is wrong when it is none of the three states, or when forest has a distance below 25 m or above
   100 km, or other land has one. *)
let[@def] bad_year (state : int) (d : int) =
  match state with -1 -> false | 0 -> d <> 0 | 1 -> d < 25 || 100_000 < d | _ -> true

let[@def] is_fault (m : maps) (f : fault) =
  let n : int = Iarray.length m.inside in
  match f with
  | Pixels -> n = 0 || 16_777_216 < n
  | Years -> Bigint.( <= ) m.year2 m.year1 || Bigint.( <= ) m.year3 m.year2 || Bigint.( < ) (Bigint.add m.year1 100Z) m.year3
  | Gap -> m.gap <> 0 && m.gap <> 1 && m.gap <> 2
  | Ahead -> m.ahead <= 0 || 100 < m.ahead
  | Pixel i ->
    0 <= i && i < n && item m.inside i <> 0
    && (item m.inside i <> 1 || item m.division i < 0 || 999 < item m.division i
        || bad_year (item m.s1 i) (item m.d1 i) || bad_year (item m.s2 i) (item m.d2 i) || bad_year (item m.s3 i) (item m.d3 i))

let (pixel_fault @ total) (m : maps) (i : {i : int | 0 <= i && i < size m}) : {u : unit | is_fault m (Pixel i) = not (pixel_says m i)} =
  ghost_ (is_fault_def m (Pixel i); pixel_says_def m i;
    bad_year_def (item m.s1 i) (item m.d1 i); bad_year_def (item m.s2 i) (item m.d2 i); bad_year_def (item m.s3 i) (item m.d3 i);
    year_says_def (item m.s1 i) (item m.d1 i); year_says_def (item m.s2 i) (item m.d2 i); year_says_def (item m.s3 i) (item m.d3 i))

let (refused_says @ total) (m : {m : maps | defined m Bad_maps}) : {f : fault | is_fault m f} =
  ghost_ (defined_def m Bad_maps; frame_says_def m; is_fault_def m Pixels; is_fault_def m Years; is_fault_def m Gap; is_fault_def m Ahead);
  let n = Iarray.length m.inside in
  if n = 0 || 16_777_216 < n then Pixels
  else if Bigint.( <= ) m.year2 m.year1 || Bigint.( <= ) m.year3 m.year2 || Bigint.( < ) (Bigint.add m.year1 100Z) m.year3 then Years
  else if m.gap <> 0 && m.gap <> 1 && m.gap <> 2 then Gap
  else if m.ahead <= 0 || 100 < m.ahead then Ahead
  else begin let i = refused_input m in ghost_ (pixel_fault m i); Pixel i end

(* With maps nothing is wrong, and the pixel [i] was lost from the first year to the third. *)
let (accepted_says @ total) (m : maps) (b : {b : both | defined m (Densities b)}) (f : fault) :
    {i : int | not (is_fault m f) && 0 <= i && i < size m && item m.inside i = 1 && item m.s1 i = 1 && item m.s3 i = 0} =
  ghost_ (defined_def m (Densities b); valid_def m; valid_says m 0; frame_says_def m; is_fault_def m f;
    (match f with Pixel i -> if 0 <= i && i < size m then begin valid_says m i; pixel_fault m i end else () | _ -> ());
    losses_13 m (size m); number_range (gone_13 m) (size m));
  let i = one_of_them (gone_13 m) (Iarray.length m.inside) in
  ghost_ (gone_13_def m i); i

(* Without classes nothing is wrong either, and no pixel was lost from the first year to the third. *)
let (no_classes_says @ total) (m : {m : maps | defined m No_classes}) (f : fault) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | not (is_fault m f) && not (item m.inside i = 1 && item m.s1 i = 1 && item m.s3 i = 0)} =
  ghost_ (defined_def m No_classes; valid_def m; valid_says m 0; frame_says_def m; is_fault_def m f;
    (match f with Pixel k -> if 0 <= k && k < size m then begin valid_says m k; pixel_fault m k end else () | _ -> ());
    losses_13 m (size m); gone_13_def m i;
    if (gone_13 m) i then one_is_enough (gone_13 m) (size m) i else ())

(* {2 The threshold, and the size of the maps}

   The threshold lies 12 m and a whole number of bins of 25 m above the least distance of a lost pixel. At most one lost
   pixel in 200 is 13 m or more beyond it, and this would not be so with one bin less. *)
let[@def] threshold_is (m : maps) (t : threshold) =
  let all : int = how_many (gone_13 m) (size m) in
  t.far = t.low + 25 * t.k + 12 && 0 <= t.k
  && 200 * (all - how_many ((gone_nearer m) (t.far + 13)) (size m)) <= all
  && (t.k = 0 || 200 * (all - how_many ((gone_nearer m) (t.far - 12)) (size m)) > all)

let (threshold_says @ total) (m : maps) (b : {b : both | defined m (Densities b)}) : {u : unit | threshold_is m b.threshold} =
  ghost_ (defined_def m (Densities b); valid_def m; let t = b.threshold in
    threshold_is_def m t; is_threshold_def m t; losses_13 m (size m); number_range (gone_13 m) (size m); Laws.threshold_range m t;
    Threshold.least_range m (size m);
    number_range ((gone_nearer m) (t.far + 13)) (size m); number_range ((gone_nearer m) (t.far - 12)) (size m);
    enough_def m t.low t.k; up_to_def m t.low t.k; By_key.kept ((bin m) t.low) By_key.one (t.k + 1) (size m); bins_are_nearer m t.low (t.k + 1) (size m);
    if t.k = 0 then () else begin
      none_before_def m t.low t.k; enough_def m t.low (t.k - 1); up_to_def m t.low (t.k - 1);
      By_key.kept ((bin m) t.low) By_key.one t.k (size m); bins_are_nearer m t.low t.k (size m)
    end)

(* The least distance is that of the lost pixel [i], and no lost pixel [j] is nearer. *)
let (least_says @ total) (m : maps) (b : {b : both | defined m (Densities b)}) (j : {j : int | 0 <= j && j < size m && (gone_13 m) j}) :
    {i : int | 0 <= i && i < size m && (gone_13 m) i && item m.d1 i = b.threshold.low && b.threshold.low <= item m.d1 j} =
  ghost_ (defined_def m (Densities b); is_threshold_def m b.threshold; gone_13_def m j; lost_in_all_def m j; lost_def m.inside m.s1 m.s3 j; counted_def m.inside m.s1 m.s3 j;
    Threshold.least_below m (size m) j);
  let i = Meaning.least_place m (Iarray.length m.inside) in
  ghost_ (gone_13_def m i; lost_in_all_def m i; lost_def m.inside m.s1 m.s3 i; counted_def m.inside m.s1 m.s3 i);
  i

let (sizes_say @ total) (m : maps) (b : {b : both | defined m (Densities b)}) :
    {u : unit | (let n = Iarray.length m.inside in
      Iarray.length b.test.fitted = n && Iarray.length b.test.predicted = n && Iarray.length b.application.fitted = n && Iarray.length b.application.predicted = n)} =
  ghost_ (defined_def m (Densities b); let far = b.threshold.far in test_of_def m far; application_of_def m far; test_stage_def m far 0; application_stage_def m far 0;
    are_densities_def (test_of m far) b.test; are_densities_def (application_of m far) b.application)
