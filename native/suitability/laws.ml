(* What the contract means for one pixel and one site, and laws of the definition that hold
   for every accepted input. *)
open Values
open Spec

let none : {u : unit | absent = -1 && unlisted = -1} = let _n = absent in let _m = unlisted in ()

(* {1 Reading the contract} *)

(* An accepted input gives every pixel of the map the figures of the definition. *)
let (pixel @ total) (i : input) (r : {r : result | is_result i r && r.accepted})
    (y : {y : int | 0 <= y && y < Iarray.length r.pixels}) :
    (x : {x : int | 0 <= x && x < width i}) -> {f : figures | f === figures i x y} =
  is_result_def i r;
  let row = Iarray.Refined.get r.pixels y in
  Fill.every_at (row_right i) r.pixels y 0 (height i); row_right_def i y row;
  fun x ->
    let f = Iarray.Refined.get row x in
    Fill.every_at (at_pixel i y) row x 0 (width i); at_pixel_def i y x f; same_def f (figures i x y);
    f

(* There is a row for each row of the map. *)
let (all_rows @ total) (i : input) (r : {r : result | is_result i r && r.accepted}) :
    {u : unit | Iarray.length r.pixels = height i && Iarray.length r.answers = Iarray.length i.sites} =
  is_result_def i r

(* Each row has a pixel for each column of the map. *)
let (row_length @ total) (i : input) (r : {r : result | is_result i r && r.accepted})
    (y : {y : int | 0 <= y && y < Iarray.length r.pixels}) : {u : unit | Iarray.length (Iarray.Refined.get r.pixels y) = width i} =
  is_result_def i r;
  Fill.every_at (row_right i) r.pixels y 0 (height i); row_right_def i y (Iarray.Refined.get r.pixels y)

let (site @ total) (i : input) (r : {r : result | is_result i r && r.accepted})
    (k : {k : int | 0 <= k && k < Iarray.length i.sites}) : {a : answer | is_answer i (Iarray.Refined.get i.sites k) a} =
  is_result_def i r;
  let a = Iarray.Refined.get r.answers k in
  Fill.every_at (at_site i) r.answers k 0 (Iarray.length i.sites); at_site_def i k a;
  a

(* The program accepts exactly what is acceptable. A refused input has no results. *)
let (refused @ total) (i : input) (r : {r : result | is_result i r}) :
    {u : unit | r.accepted = acceptable i
      && (acceptable i || (Iarray.length r.pixels = 0 && Iarray.length r.answers = 0))} =
  is_result_def i r

(* {1 Land cover} *)

(* The order of the years matters only for the tie [Latest]. *)
let (any_order @ total) (tie : {t : tie | match t with Lowest -> true | Latest -> false | No_class -> true})
    (a : int) (b : int) (c : int) :
    {u : unit | usual tie a b c = usual tie b a c && usual tie a b c = usual tie a c b} =
  usual_def tie a b c; usual_def tie b a c; usual_def tie a c b;
  votes_def a; votes_def b; votes_def c;
  lower_def a b; lower_def b a; lower_def a c; lower_def (lower a b) c; lower_def (lower b a) c; lower_def (lower a c) b;
  votes_def (lower a b); votes_def (lower a c); votes_def (lower b a)

(* The class is that of a year, or none, and never above 13. *)
let (of_a_year @ total) (tie : tie) (a : int) (b : int) (c : int) :
    {u : unit | let k = usual tie a b c in k = 0 || (1 <= k && k <= 13 && (k = a || k = b || k = c))} =
  usual_def tie a b c; votes_def a; votes_def b; votes_def c; lower_def a b; lower_def (lower a b) c; votes_def (lower a b)

(* {1 Labels} *)

(* On a map without a "yes" the distance passes every test. *)
let rec (no_yes @ total) (t : table) (k : {k : int | 0 <= k && k <= Iarray.length t.tests}) :
    {u : unit | first_label t Nowhere k = t.otherwise} =
  first_label_def t Nowhere k;
  if k = Iarray.length t.tests then () else begin
    let s = Iarray.Refined.get t.tests k in
    holds_def s Nowhere; below_def Nowhere s.limit; equal_to_def Nowhere s.limit;
    no_yes t (k + 1)
  end
[@@decreases let k : int = k in Iarray.length t.tests - k]

(* A label or a score is absent, or lies between two bounds. *)
let[@def transparent] within (low : int) (high : int) (s : int) = s = absent || (low <= s && s <= high)

(* The best label of a profile and the worst: 1 and 5, or 0 and 1. *)
let[@def transparent] low (p : profile) = match p with Default _ -> 1 | Own _ -> 0
let[@def transparent] high (p : profile) = match p with Default _ -> 5 | Own _ -> 1

let rec (test_labels @ total) (t : table) (far : bool) (q : quantity)
    (k : {k : int | 0 <= k && k <= Iarray.length t.tests && tests_ok t.tests far k
      && (label_ok t.otherwise || t.otherwise = unlisted)}) :
    {u : unit | within 1 5 (first_label t q k) && within 1 5 (worst_test t k)} =
  first_label_def t q k; worst_test_def t k; tests_ok_def t.tests far k; label_ok_def t.otherwise;
  if k = Iarray.length t.tests then () else begin
    let s = Iarray.Refined.get t.tests k in
    label_ok_def s.label; larger_def s.label (worst_test t (k + 1));
    test_labels t far q (k + 1)
  end
[@@decreases let k : int = k in Iarray.length t.tests - k]

let rec (line_labels @ total) (t : line iarray) (c : int)
    (k : {k : int | 0 <= k && k <= Iarray.length t && lines_ok t k}) :
    {u : unit | within 1 5 (code_label t c k) && within 1 5 (worst_line t k)} =
  code_label_def t c k; worst_line_def t k; lines_ok_def t k;
  if k = Iarray.length t then () else begin
    let l = Iarray.Refined.get t k in
    label_ok_def l.gives; larger_def l.gives (worst_line t (k + 1));
    line_labels t c (k + 1)
  end
[@@decreases let k : int = k in Iarray.length t - k]

let rec (table_of @ total) (t : table iarray) (k : {k : int | 0 <= k && k < Iarray.length t})
    (n : {n : int | 0 <= n && n <= k && tables_ok t n}) :
    {u : unit | table_ok (Iarray.Refined.get t k) (road <= k)} =
  tables_ok_def t n; if n = k then () else table_of t k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (lines_of @ total) (t : line iarray iarray) (k : {k : int | 0 <= k && k < Iarray.length t})
    (n : {n : int | 0 <= n && n <= k && code_tables_ok t n}) :
    {u : unit | lines_ok (Iarray.Refined.get t k) 0} =
  code_tables_ok_def t n; if n = k then () else lines_of t k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let (label_range @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : int) (q : quantity) :
    {u : unit | within (low p) (high p) (label p c k q)} =
  profile_ok_def p; label_def p c k q;
  match p with
  | Default d ->
    if 0 <= k && k < Iarray.length d.tables then begin
      let t = Iarray.Refined.get d.tables k in
      table_of d.tables k 0; table_ok_def t (road <= k); test_labels t (road <= k) q 0;
      settled_def c.missing (worst_test t 0); settled_def c.unknown (worst_test t 0)
    end else ()
  | Own o -> settled_def c.missing 0

let (code_label_range @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : int) (v : int) :
    {u : unit | within (low p) (high p) (label_of_code p c k v)} =
  profile_ok_def p; label_of_code_def p c k v;
  match p with
  | Default d ->
    if 0 <= k && k < Iarray.length d.lines then begin
      let t = Iarray.Refined.get d.lines k in
      lines_of d.lines k 0; line_labels t v 0;
      settled_def c.missing (worst_line t 0); settled_def c.unknown (worst_line t 0)
    end else ()
  | Own o -> settled_def c.missing 0; settled_def c.unknown 0

(* {1 Scores}  They stay small, so the products and sums of the definition are the exact ones. *)

let rec (weight_at @ total) (w : int iarray) (k : {k : int | 0 <= k && k < Iarray.length w})
    (n : {n : int | 0 <= n && n <= k && numbers_ok w 0 100 0 n}) : {u : unit | 0 <= item w k && item w k <= 100} =
  numbers_ok_def w 0 100 0 n; if n = k then () else weight_at w k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

type bound = {b : int | 0 <= b && b <= 1_000_000}

(* The largest sum of [n] scores up to [h] is [n * 100 * h]. When the weights add up to 100,
   the sum is between 100 times the smallest and 100 times the largest score. *)
let[@def transparent] full (t : total) = match t with Refuse -> true | Accept -> false

let (more_weight @ total) (w : {w : int | 0 <= w && w <= 100}) (h : bound) : {u : unit | w * h <= 100 * h} =
  Products.together w (100 - w) h; Products.weighted (100 - w) h

let (term @ total) (w : {w : int | 0 <= w && w <= 100}) (l : bound) (h : {h : bound | l <= h})
    (s : {s : int | within l h s}) :
    {u : unit | s = absent || (0 <= w * l && w * l <= w * s && w * s <= w * h && w * h <= 100 * h)} =
  if s = absent then () else begin
    Products.larger_score w l s; Products.larger_score w s h; Products.weighted w s; Products.weighted w l;
    more_weight w h
  end

let (two_weights @ total) (t : total) (w : {w : int iarray | group_ok t w 2}) (l : bound) (h : {h : bound | l <= h})
    (a : {s : int | within l h s}) (b : {s : int | within l h s}) :
    {u : unit | within 0 (200 * h) (sum2 w a b) && (not (full t) || within (100 * l) (100 * h) (sum2 w a b))} =
  group_ok_def t w 2; sum2_def w a b; weight_at w 0 0; weight_at w 1 0;
  let v0 = item w 0 in let v1 = item w 1 in
  term v0 l h a; term v1 l h b;
  added_def w 2; added_def w 1; added_def w 0;
  Products.together v0 v1 l; Products.together v0 v1 h;
  Products.hundred (v0 + v1) l; Products.hundred (v0 + v1) h

let (three_weights @ total) (t : total) (w : {w : int iarray | group_ok t w 3}) (l : bound) (h : {h : bound | l <= h})
    (a : {s : int | within l h s}) (b : {s : int | within l h s}) (c : {s : int | within l h s}) :
    {u : unit | within 0 (300 * h) (sum3 w a b c) && (not (full t) || within (100 * l) (100 * h) (sum3 w a b c))} =
  group_ok_def t w 3; sum3_def w a b c; weight_at w 0 0; weight_at w 1 0; weight_at w 2 0;
  let v0 = item w 0 in let v1 = item w 1 in let v2 = item w 2 in
  term v0 l h a; term v1 l h b; term v2 l h c;
  added_def w 3; added_def w 2; added_def w 1; added_def w 0;
  Products.together v0 v1 l; Products.together v0 v1 h; Products.together (v0 + v1) v2 l; Products.together (v0 + v1) v2 h;
  Products.hundred (v0 + v1 + v2) l; Products.hundred (v0 + v1 + v2) h

let (four_weights @ total) (t : total) (w : {w : int iarray | group_ok t w 4}) (l : bound) (h : {h : bound | l <= h})
    (a : {s : int | within l h s}) (b : {s : int | within l h s}) (c : {s : int | within l h s}) (d : {s : int | within l h s}) :
    {u : unit | within 0 (400 * h) (sum4 w a b c d) && (not (full t) || within (100 * l) (100 * h) (sum4 w a b c d))} =
  group_ok_def t w 4; sum4_def w a b c d; weight_at w 0 0; weight_at w 1 0; weight_at w 2 0; weight_at w 3 0;
  let v0 = item w 0 in let v1 = item w 1 in let v2 = item w 2 in let v3 = item w 3 in
  term v0 l h a; term v1 l h b; term v2 l h c; term v3 l h d;
  added_def w 4; added_def w 3; added_def w 2; added_def w 1; added_def w 0;
  Products.together v0 v1 l; Products.together v0 v1 h; Products.together (v0 + v1) v2 l; Products.together (v0 + v1) v2 h;
  Products.together (v0 + v1 + v2) v3 l; Products.together (v0 + v1 + v2) v3 h;
  Products.hundred (v0 + v1 + v2 + v3) l; Products.hundred (v0 + v1 + v2 + v3) h

let (five_weights @ total) (t : total) (w : {w : int iarray | group_ok t w 5}) (l : bound) (h : {h : bound | l <= h})
    (a : {s : int | within l h s}) (b : {s : int | within l h s}) (c : {s : int | within l h s}) (d : {s : int | within l h s})
    (e : {s : int | within l h s}) :
    {u : unit | within 0 (500 * h) (sum5 w a b c d e) && (not (full t) || within (100 * l) (100 * h) (sum5 w a b c d e))} =
  group_ok_def t w 5; sum5_def w a b c d e;
  weight_at w 0 0; weight_at w 1 0; weight_at w 2 0; weight_at w 3 0; weight_at w 4 0;
  let v0 = item w 0 in let v1 = item w 1 in let v2 = item w 2 in let v3 = item w 3 in let v4 = item w 4 in
  term v0 l h a; term v1 l h b; term v2 l h c; term v3 l h d; term v4 l h e;
  added_def w 5; added_def w 4; added_def w 3; added_def w 2; added_def w 1; added_def w 0;
  Products.together v0 v1 l; Products.together v0 v1 h; Products.together (v0 + v1) v2 l; Products.together (v0 + v1) v2 h;
  Products.together (v0 + v1 + v2) v3 l; Products.together (v0 + v1 + v2) v3 h;
  Products.together (v0 + v1 + v2 + v3) v4 l; Products.together (v0 + v1 + v2 + v3) v4 h;
  Products.hundred (v0 + v1 + v2 + v3 + v4) l; Products.hundred (v0 + v1 + v2 + v3 + v4) h

type accepted = {i : input | acceptable i}

let (measured_range @ total) (i : accepted) (k : int) (x : int) (y : int) :
    {u : unit | within (low i.profile) (high i.profile) (measured_label i k x y)} =
  acceptable_def i; measured_label_def i k x y;
  label_range i.profile i.choices k (Value (layer_cell i.measured k x y))

let (soil_range @ total) (i : accepted) (k : int) (x : int) (y : int) :
    {u : unit | within (low i.profile) (high i.profile) (soil_label i k x y)} =
  acceptable_def i; soil_label_def i k x y; code_label_range i.profile i.choices k (layer_cell i.codes k x y)

(* [s] is small with any weights, and a mean of labels, in ten-thousandths, with weights that
   add up to 100. *)
let[@def transparent] theme (i : input) (s : int) =
  within 0 1_000_000 s && (not (full i.choices.total) || within (10_000 * low i.profile) (10_000 * high i.profile) s)

let (climate_range @ total) (i : accepted) (x : int) (y : int) : {u : unit | theme i (climate_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights;
  let t = i.choices.total in let l = low i.profile in let h = high i.profile in
  measured_range i rain x y; measured_range i temperature x y; measured_range i aridity x y; measured_range i evapotranspiration x y;
  climate_of_def i x y;
  four_weights t i.weights.climate l h (measured_label i rain x y) (measured_label i temperature x y)
    (measured_label i aridity x y) (measured_label i evapotranspiration x y);
  hundredfold_def (sum4 i.weights.climate (measured_label i rain x y) (measured_label i temperature x y)
    (measured_label i aridity x y) (measured_label i evapotranspiration x y))

let (soil_range_of @ total) (i : accepted) (x : int) (y : int) : {u : unit | theme i (soil_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights;
  let t = i.choices.total in let l = low i.profile in let h = high i.profile in
  measured_range i topsoil_ph x y; measured_range i topsoil_carbon x y; measured_range i topsoil_cec x y; soil_range i topsoil_texture x y;
  topsoil_of_def i x y;
  four_weights t i.weights.topsoil l h (measured_label i topsoil_ph x y) (measured_label i topsoil_carbon x y)
    (measured_label i topsoil_cec x y) (soil_label i topsoil_texture x y);
  measured_range i subsoil_ph x y; measured_range i subsoil_carbon x y; measured_range i subsoil_cec x y; soil_range i subsoil_texture x y;
  subsoil_of_def i x y;
  four_weights t i.weights.subsoil l h (measured_label i subsoil_ph x y) (measured_label i subsoil_carbon x y)
    (measured_label i subsoil_cec x y) (soil_label i subsoil_texture x y);
  measured_range i topsoil_density x y; measured_range i subsoil_density x y;
  rooting_of_def i x y;
  four_weights t i.weights.rooting l h (measured_label i topsoil_ph x y) (measured_label i topsoil_density x y)
    (measured_label i subsoil_ph x y) (measured_label i subsoil_density x y);
  soil_range i drainage x y; soil_range i water x y;
  hundredfold_def (soil_label i drainage x y); hundredfold_def (soil_label i water x y);
  soil_of_def i x y;
  five_weights t i.weights.soil 0 (400 * h) (topsoil_of i x y) (subsoil_of i x y) (rooting_of i x y)
    (hundredfold (soil_label i drainage x y)) (hundredfold (soil_label i water x y));
  (match t with Accept -> () | Refuse ->
    five_weights t i.weights.soil (100 * l) (100 * h) (topsoil_of i x y) (subsoil_of i x y) (rooting_of i x y)
      (hundredfold (soil_label i drainage x y)) (hundredfold (soil_label i water x y)))

let (topography_range @ total) (i : accepted) (x : int) (y : int) : {u : unit | theme i (topography_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights;
  let t = i.choices.total in let l = low i.profile in let h = high i.profile in
  measured_range i elevation x y; measured_range i slope x y; measured_range i aspect x y;
  topography_of_def i x y;
  three_weights t i.weights.topography l h (measured_label i elevation x y) (measured_label i slope x y) (measured_label i aspect x y);
  hundredfold_def (sum3 i.weights.topography (measured_label i elevation x y) (measured_label i slope x y) (measured_label i aspect x y))

let (ecology_range @ total) (i : accepted) (x : int) (y : int) : {u : unit | theme i (ecology_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights;
  let t = i.choices.total in let l = low i.profile in let h = high i.profile in
  measured_range i ndvi x y; land_label_def i x y;
  code_label_range i.profile i.choices land_cover (if class_at i x y = 0 then no_code else class_at i x y);
  ecology_of_def i x y;
  two_weights t i.weights.ecology l h (measured_label i ndvi x y) (land_label i x y);
  hundredfold_def (sum2 i.weights.ecology (measured_label i ndvi x y) (land_label i x y))

let (distances_range @ total) (i : accepted) (x : int) (y : int) : {u : unit | theme i (distances_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights;
  let t = i.choices.total in let l = low i.profile in let h = high i.profile in
  road_label_def i x y; stream_label_def i x y; settlement_label_def i x y;
  label_range i.profile i.choices road (distance (smallest (Marked i.roads) x y (height i) (width i)) (item i.areas y));
  label_range i.profile i.choices stream (distance (smallest (Marked i.streams) x y (height i) (width i)) (item i.areas y));
  label_range i.profile i.choices settlement
    (distance (smallest (Built_up (i.choices.tie, i.years)) (3 * x + 1) (3 * y + 1) (3 * height i) (3 * width i))
      (item i.small_areas (3 * y + 1)));
  distances_of_def i x y;
  three_weights t i.weights.distances l h (road_label i x y) (stream_label i x y) (settlement_label i x y);
  hundredfold_def (sum3 i.weights.distances (road_label i x y) (stream_label i x y) (settlement_label i x y))

(* The final score of the default profile is from 1 to 5, and that of an own one from 0 to 1,
   when the weights add up to 100. *)
let (final_range @ total) (i : accepted) (x : int) (y : int) :
    {u : unit | within 0 500_000_000 (final_of i x y)
      && (not (full i.choices.total) || within (1_000_000 * low i.profile) (1_000_000 * high i.profile) (final_of i x y))} =
  acceptable_def i; weights_ok_def i.choices.total i.weights; 
  climate_range i x y; soil_range_of i x y; topography_range i x y; ecology_range i x y; distances_range i x y;
  final_of_def i x y;
  let t = i.choices.total in
  five_weights t i.weights.final 0 1_000_000 (climate_of i x y) (soil_of i x y) (topography_of i x y) (ecology_of i x y) (distances_of i x y);
  match t with Accept -> () | Refuse ->
    five_weights t i.weights.final (10_000 * low i.profile) (10_000 * high i.profile)
      (climate_of i x y) (soil_of i x y) (topography_of i x y) (ecology_of i x y) (distances_of i x y)

(* {1 A site} *)

(* Pixels with class 1 have a class, and those are pixels of the site. *)
let (one_counts @ total) (i : input) (s : site) (x : int) (y : int) :
    {u : unit | (not (counts i s Suitable x y) || counts i s With_class x y)
      && (not (counts i s With_class x y) || counts i s Every x y)} =
  counts_def i s Suitable x y; counts_def i s With_class x y; counts_def i s Every x y;
  figures_def i x y; let _outside = outside in ()

let rec (row_counts @ total) (i : input) (s : site) (y : int) (x : {x : int | 0 <= x && x <= 1_000_000}) :
    {u : unit | 0 <= in_row i s Suitable y x && in_row i s Suitable y x <= in_row i s With_class y x
      && in_row i s With_class y x <= in_row i s Every y x && in_row i s Every y x <= x} =
  in_row_def i s Suitable y x; in_row_def i s With_class y x; in_row_def i s Every y x;
  if x = 0 then () else begin row_counts i s y (x - 1); one_counts i s (x - 1) y end
[@@decreases let x : int = x in x]

let rec (rows_count @ total) (i : {i : input | 0 <= width i && width i <= 1_000_000}) (s : site)
    (y : {y : int | 0 <= y && y <= 1_000_000}) :
    {u : unit | 0 <= in_rows i s Suitable y && in_rows i s Suitable y <= in_rows i s With_class y
      && in_rows i s With_class y <= in_rows i s Every y && in_rows i s Every y <= 1_000_000 * y} =
  in_rows_def i s Suitable y; in_rows_def i s With_class y; in_rows_def i s Every y;
  if y = 0 then () else begin rows_count i s (y - 1); row_counts i s (y - 1) (width i) end
[@@decreases let y : int = y in y]

(* An answer comes with a confidence from a half to the whole. *)
let (confidence_range @ total) (i : accepted) (s : site) (a : {a : answer | is_answer i s a}) :
    {u : unit | (a.suitable = absent && a.confidence = absent)
      || ((a.suitable = 0 || a.suitable = 1) && 5_000 <= a.confidence && a.confidence <= 10_000)} =
  acceptable_def i; is_answer_def i s a; is_verdict_def i.choices.scale (divisor i s) (number i s Suitable) a.suitable a.confidence; width_def i; height_def i;
  rows_count i s (height i);
  number_def i s Suitable; number_def i s With_class; number_def i s Every; divisor_def i s;
  let n = divisor i s in let good = number i s Suitable in
  let part = if 2 * good >= n then good else n - good in
  let how = Rounding.Down in let unit = Shares.Per_ten_thousand in
  if not (binary i.choices.scale) || n = 0 then () else begin
    Shares.is_share_def how unit part n absent a.confidence; Shares.scaled_def unit part;
    Rounding.Exact.between_def 5_000 10_000 (part * 10_000) n;
    Rounding.stays how 5_000 10_000 (part * 10_000) n a.confidence
  end
