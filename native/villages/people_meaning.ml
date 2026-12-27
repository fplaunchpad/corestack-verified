(* What the results of parts A and B mean, in the words of the rule and on the lines of the
   tables. Each law is about the record that [Whole.run_in] returns. *)
open Tables
open Figures
open Results
open People_laws
open Again

(* {1 Lines} *)

let[@def] has_overlap (t : tables) (l : int) (watershed : int) (village : int) =
  match Vox_iarray.at t.overlaps l with Some o -> o.o_watershed = watershed && o.o_village = village | None -> false

let (line @ total) (t : tables) (l : {l : int | 0 <= l && l < Iarray.length t.overlaps}) :
    {u : unit | match Vox_iarray.at t.overlaps l with
      | Some o -> overlap_watershed t l = o.o_watershed && overlap_village t l = o.o_village && overlap_area t l = o.o_area && o === Iarray.Refined.get t.overlaps l
      | None -> false} =
  Vox_iarray.at_get t.overlaps l; overlap_watershed_def t l; overlap_village_def t l; overlap_area_def t l

(* {1 Step 1} *)

(* The overlap [l] is at least as large as [o], and its region has the lower number when they are equal. *)
let[@def] leads (t : tables) (l : int) (area : int) (region : int) (of_village : bool) =
  match Vox_iarray.at t.overlaps l with
  | Some b -> area < b.o_area || (area = b.o_area && (if of_village then b.o_watershed <= region else b.o_village <= region))
  | None -> false

(* A watershed that meets the village of the overlap [j] has a main village: that of an overlap
   which no other one of the watershed beats. *)
let (main_is @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.watersheds})
    (j : int) (o : {o : overlap | Vox_iarray.at t.overlaps j === Some o && o.o_watershed = i + 1}) :
    {l : int | (let w = Iarray.Refined.get r.watersheds i in
      1 <= w.main && has_overlap t l (i + 1) w.main && leads t l o.o_area o.o_village false)} =
  opened t; is_results_def t r; let n = Iarray.length t.overlaps in
  Vox_iarray.at_outside t.overlaps j; let w = Iarray.Refined.get r.watersheds i in
  Fill.every_at (is_watershed t) r.watersheds i 0 (Iarray.length t.watersheds); is_watershed_def t i w; main_village_def t (i + 1);
  line t j; Bounds.overlap_at t j;
  best_means true (overlap_watershed t) (overlap_area t) (overlap_village t) (i + 1) n j;
  let l = Keyed.best true (overlap_watershed t) (overlap_area t) (overlap_village t) (i + 1) n in
  line t l; Bounds.overlap_at t l; has_overlap_def t l (i + 1) w.main; leads_def t l o.o_area o.o_village false;
  l

(* And one that has a main village meets it. *)
let (main_meets @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.watersheds}) :
    {l : int | (let w = Iarray.Refined.get r.watersheds i in if l < 0 then w.main = 0 else has_overlap t l (i + 1) w.main)} =
  opened t; is_results_def t r; let n = Iarray.length t.overlaps in
  let w = Iarray.Refined.get r.watersheds i in
  Fill.every_at (is_watershed t) r.watersheds i 0 (Iarray.length t.watersheds); is_watershed_def t i w; main_village_def t (i + 1);
  Keyed.best_range true (overlap_watershed t) (overlap_area t) (overlap_village t) (i + 1) n;
  let l = Keyed.best true (overlap_watershed t) (overlap_area t) (overlap_village t) (i + 1) n in
  if l < 0 then () else begin line t l; has_overlap_def t l (i + 1) w.main end;
  l

let (home_is @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages})
    (j : int) (o : {o : overlap | Vox_iarray.at t.overlaps j === Some o && o.o_village = i + 1}) :
    {l : int | (let v = Iarray.Refined.get r.villages i in
      1 <= v.home && has_overlap t l v.home (i + 1) && leads t l o.o_area o.o_watershed true)} =
  opened t; is_results_def t r; let n = Iarray.length t.overlaps in
  Vox_iarray.at_outside t.overlaps j; let v = Iarray.Refined.get r.villages i in
  Fill.every_at (is_village t) r.villages i 0 (Iarray.length t.villages); is_village_def t i v; home_def t (i + 1);
  line t j; Bounds.overlap_at t j;
  best_means true (overlap_village t) (overlap_area t) (overlap_watershed t) (i + 1) n j;
  let l = Keyed.best true (overlap_village t) (overlap_area t) (overlap_watershed t) (i + 1) n in
  line t l; Bounds.overlap_at t l; has_overlap_def t l v.home (i + 1); leads_def t l o.o_area o.o_watershed true;
  l

let (home_meets @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages}) :
    {l : int | (let v = Iarray.Refined.get r.villages i in if l < 0 then v.home = 0 else has_overlap t l v.home (i + 1))} =
  opened t; is_results_def t r; let n = Iarray.length t.overlaps in
  let v = Iarray.Refined.get r.villages i in
  Fill.every_at (is_village t) r.villages i 0 (Iarray.length t.villages); is_village_def t i v; home_def t (i + 1);
  Keyed.best_range true (overlap_village t) (overlap_area t) (overlap_watershed t) (i + 1) n;
  let l = Keyed.best true (overlap_village t) (overlap_area t) (overlap_watershed t) (i + 1) n in
  if l < 0 then () else begin line t l; has_overlap_def t l v.home (i + 1) end;
  l

let[@def] area_of_watershed : int -> (int -> overlap -> int) @ total stateless = fun w _ o -> if o.o_watershed = w then o.o_area else 0
let[@def] area_of_village : int -> (int -> overlap -> int) @ total stateless = fun v _ o -> if o.o_village = v then o.o_area else 0

(* The area of a watershed and what is counted twice are its overlaps and what is open. *)
let (open_and_double @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.watersheds}) :
    {u : unit | (let w = Iarray.Refined.get r.watersheds i in
      0 <= w.opened && 0 <= w.doubled && (w.opened = 0 || w.doubled = 0)
      && (match Vox_iarray.at t.watersheds i with
        | Some area -> area + w.doubled = from (area_of_watershed (i + 1)) t.overlaps 0 + w.opened
        | None -> false))} =
  opened t; is_results_def t r; Vox_iarray.at_get t.watersheds i; let w = Iarray.Refined.get r.watersheds i in
  Fill.every_at (is_watershed t) r.watersheds i 0 (Iarray.length t.watersheds); is_watershed_def t i w; covered_def t (i + 1);
  Values.item_def t.watersheds i; Bounds.watershed_at t i; Bounds.covered_at t (i + 1);
  above_def (Values.item t.watersheds i) (covered t (i + 1)); above_def (covered t (i + 1)) (Values.item t.watersheds i);
  sum_from (area_of_watershed (i + 1)) t.overlaps (overlap_watershed t) (overlap_area t) (i + 1) (fun j ->
    line t j; area_of_watershed_def (i + 1) j (Iarray.Refined.get t.overlaps j))

let (share_of_overlap @ total) (t : accepted) (r : {r : results | is_results t r}) (j : {j : int | 0 <= j && j < Iarray.length t.overlaps}) :
    {u : unit | (let o = Iarray.Refined.get t.overlaps j in
      match Vox_iarray.at t.watersheds (o.o_watershed - 1), Vox_iarray.at r.overlap_shares j with
      | Some area, Some q -> share o.o_area area q
      | _ -> false)} =
  opened t; is_results_def t r; let q = Iarray.Refined.get r.overlap_shares j in
  Fill.every_at (is_overlap_share t) r.overlap_shares j 0 (Iarray.length t.overlaps); is_overlap_share_def t j q;
  line t j; Bounds.overlap_at t j; Vox_iarray.at_get r.overlap_shares j; let w = overlap_watershed t j - 1 in
  Bounds.watershed_at t w; Vox_iarray.at_get t.watersheds w; Values.item_def t.watersheds w;
  share_means (overlap_area t j) (Values.item t.watersheds w) q

(* {1 Step 2} *)

(* The counts by number: 0 people, 1 literate, 2 SC, 3 ST. *)
let[@def] in_row (c : int) (r : village_row) = match c with 0 -> r.r_people | 1 -> r.r_literate | 2 -> r.r_sc | _ -> r.r_st
let[@def] in_folk (c : int) (f : folk) = match c with 0 -> f.people | 1 -> f.literate | 2 -> f.sc | _ -> f.st

type index = {c : int | 0 <= c && c <= 3}

let (count_is @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages}) (c : index) :
    {u : unit | (let v = Iarray.Refined.get r.villages i in in_folk c v.living = count t c (i + 1))} =
  is_results_def t r; let v = Iarray.Refined.get r.villages i in
  Fill.every_at (is_village t) r.villages i 0 (Iarray.length t.villages); is_village_def t i v;
  is_folk_def (count t 0 (i + 1)) (count t 1 (i + 1)) (count t 2 (i + 1)) (count t 3 (i + 1)) v.living; in_folk_def c v.living

let (row_line @ total) (t : tables) (j : {j : int | 0 <= j && j < Iarray.length t.rows}) (c : index) :
    {u : unit | match Vox_iarray.at t.rows j with
      | Some o -> row_village t j = o.r_village && ((row_count t) c) j = in_row c o && o === Iarray.Refined.get t.rows j
      | None -> false} =
  Vox_iarray.at_get t.rows j; row_village_def t j; row_count_def t c j; in_row_def c (Iarray.Refined.get t.rows j)

(* The row [l] is one of the village, with known people, and holds the count [c] of the results. *)
let[@def] stands_for (t : tables) (l : int) (village : int) (c : int) (f : folk) =
  match Vox_iarray.at t.rows l with Some o -> o.r_village = village && 0 <= o.r_people && in_folk c f = in_row c o | None -> false

(* The row [l] has more people than [people], or as many and does not come after [j]. *)
let[@def] fuller (t : tables) (l : int) (people : int) (j : int) =
  match Vox_iarray.at t.rows l with Some o -> people < o.r_people || (people = o.r_people && l <= j) | None -> false

(* With [parts] 0 a village has the counts of one row, the same for each [c]: no row [j] with
   known people is before it. *)
let (one_row @ total) (t : {t : accepted | t.a.parts = 0}) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages})
    (j : int) (o : {o : village_row | Vox_iarray.at t.rows j === Some o && o.r_village = i + 1 && 0 <= o.r_people}) :
    {l : int | (let v = Iarray.Refined.get r.villages i in
      stands_for t l (i + 1) 0 v.living && stands_for t l (i + 1) 1 v.living && stands_for t l (i + 1) 2 v.living && stands_for t l (i + 1) 3 v.living
      && fuller t l o.r_people j)} =
  let v = Iarray.Refined.get r.villages i in let n = Iarray.length t.rows in Vox_iarray.at_outside t.rows j;
  row_line t j 0; in_row_def 0 o; fullest_def t (i + 1); place_def j;
  best_means true (row_village t) ((row_count t) 0) place (i + 1) n j;
  let l = Keyed.best true (row_village t) ((row_count t) 0) place (i + 1) n in
  let b = Iarray.Refined.get t.rows l in
  place_def l; fuller_def t l o.r_people j; in_row_def 0 b;
  count_is t r i 0; count_is t r i 1; count_is t r i 2; count_is t r i 3;
  count_def t 0 (i + 1); count_def t 1 (i + 1); count_def t 2 (i + 1); count_def t 3 (i + 1);
  row_line t l 0; row_line t l 1; row_line t l 2; row_line t l 3;
  stands_for_def t l (i + 1) 0 v.living; stands_for_def t l (i + 1) 1 v.living; stands_for_def t l (i + 1) 2 v.living; stands_for_def t l (i + 1) 3 v.living;
  l

(* Its counts are those of a row with known people, or all four are missing. *)
let (some_row @ total) (t : {t : accepted | t.a.parts = 0}) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages}) :
    {l : int | (let v = Iarray.Refined.get r.villages i in
      if l < 0 then v.living.people = -1 && v.living.literate = -1 && v.living.sc = -1 && v.living.st = -1
      else stands_for t l (i + 1) 0 v.living)} =
  let v = Iarray.Refined.get r.villages i in let n = Iarray.length t.rows in
  fullest_def t (i + 1); Keyed.best_range true (row_village t) ((row_count t) 0) place (i + 1) n;
  let l = Keyed.best true (row_village t) ((row_count t) 0) place (i + 1) n in
  count_is t r i 0; count_is t r i 1; count_is t r i 2; count_is t r i 3;
  count_def t 0 (i + 1); count_def t 1 (i + 1); count_def t 2 (i + 1); count_def t 3 (i + 1);
  in_folk_def 0 v.living; in_folk_def 1 v.living; in_folk_def 2 v.living; in_folk_def 3 v.living;
  if l < 0 then () else begin row_line t l 0; stands_for_def t l (i + 1) 0 v.living; in_row_def 0 (Iarray.Refined.get t.rows l) end;
  l

let[@def] row_of : int -> (int -> village_row -> int) @ total stateless = fun v _ o -> if o.r_village = v then 1 else 0
let[@def] missing_in : int -> (int -> (int -> village_row -> int) @ total stateless) @ total stateless = fun v c _ o -> if o.r_village = v && in_row c o = -1 then 1 else 0
let[@def] part_in : int -> (int -> (int -> village_row -> int) @ total stateless) @ total stateless = fun v c _ o -> if o.r_village = v && in_row c o <> -1 then in_row c o else 0

(* [added] on the rows. *)
let (added_is @ total) (t : tables) (c : index) (v : int) :
    {u : unit | added t c v = (if from (row_of v) t.rows 0 = 0 || 0 < from ((missing_in v) c) t.rows 0 then -1 else from ((part_in v) c) t.rows 0)} =
  added_def t c v; By_key.count_def (row_village t) v (Iarray.length t.rows);
  sum_from (row_of v) t.rows (row_village t) By_key.one v (fun j -> row_line t j 0; row_of_def v j (Iarray.Refined.get t.rows j); By_key.one_def j);
  sum_from ((missing_in v) c) t.rows (row_village t) ((row_gap t) c) v (fun j -> row_line t j c; missing_in_def v c j (Iarray.Refined.get t.rows j); row_gap_def t c j);
  sum_from ((part_in v) c) t.rows (row_village t) ((row_known t) c) v (fun j -> row_line t j c; part_in_def v c j (Iarray.Refined.get t.rows j); row_known_def t c j)

(* With [parts] 1 each count is the sum over the rows, or missing. *)
let (rows_added @ total) (t : {t : accepted | t.a.parts = 1}) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages}) (c : index) :
    {u : unit | (let v = Iarray.Refined.get r.villages i in
      in_folk c v.living = (if from (row_of (i + 1)) t.rows 0 = 0 || 0 < from ((missing_in (i + 1)) c) t.rows 0 then -1 else from ((part_in (i + 1)) c) t.rows 0))} =
  count_is t r i c; count_def t c (i + 1); added_is t c (i + 1)

(* {1 Step 3} *)

let (village_shares @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages}) :
    {u : unit | (let v = Iarray.Refined.get r.villages i in let f = v.living in
      share f.literate f.people f.literate_share && share f.sc f.people f.sc_share && share f.st f.people f.st_share
      && share (if f.sc = -1 || f.st = -1 then -1 else f.sc + f.st) f.people v.both_share)} =
  opened t; is_results_def t r; let v = Iarray.Refined.get r.villages i in let f = v.living in let k = i + 1 in
  Fill.every_at (is_village t) r.villages i 0 (Iarray.length t.villages); is_village_def t i v;
  is_folk_def (count t 0 k) (count t 1 k) (count t 2 k) (count t 3 k) f;
  Bounds.count_at t 1 k; Bounds.count_at t 2 k; Bounds.count_at t 3 k; both_def t k;
  share_means f.literate f.people f.literate_share; share_means f.sc f.people f.sc_share; share_means f.st f.people f.st_share;
  share_means (both t k) f.people v.both_share;
  let s = if f.sc = -1 || f.st = -1 then -1 else f.sc + f.st in
  share_def (both t k) f.people v.both_share; share_def s f.people v.both_share

(* {1 Step 4} *)

(* A village of the results takes part when its four counts are known. *)
let[@def] whole_known (f : folk) = f.people <> -1 && f.literate <> -1 && f.sc <> -1 && f.st <> -1

(* The larger of the area of a village and its overlaps. *)
let[@def] base (t : tables) (village : int) =
  match Vox_iarray.at t.villages (village - 1) with
  | Some s -> if s < from (area_of_village village) t.overlaps 0 then from (area_of_village village) t.overlaps 0 else s
  | None -> 1

(* What the watershed of an overlap gets, from the counts and homes of the results. *)
let[@def] gets (t : tables) (vs : village iarray) (c : int) (o : overlap) =
  match Vox_iarray.at vs (o.o_village - 1) with
  | None -> 0
  | Some v ->
    if not (whole_known v.living) then 0
    else match t.a.carry with
      | 0 -> floor (100 * in_folk c v.living) o.o_area (base t o.o_village)
      | 1 -> 100 * in_folk c v.living
      | _ -> if v.home = o.o_watershed then 100 * in_folk c v.living else 0

let[@def] gets_in : tables @ immutable total -> (village iarray @ immutable total -> (int -> (int -> (int -> overlap -> int) @ total stateless) @ total stateless) @ total stateless) @ total stateless =
  fun t vs c w _ o -> if o.o_watershed = w then gets t vs c o else 0
let[@def] met_in : village iarray @ immutable total -> (bool -> (int -> (int -> overlap -> int) @ total stateless) @ total stateless) @ total stateless =
  fun vs taking w _ o ->
  match Vox_iarray.at vs (o.o_village - 1) with Some v -> if o.o_watershed = w && whole_known v.living = taking then 1 else 0 | None -> 0
let[@def] gives_from : tables @ immutable total -> (village iarray @ immutable total -> (int -> (int -> overlap -> int) @ total stateless) @ total stateless) @ total stateless =
  fun t vs v _ o -> if o.o_village = v then gets t vs 0 o else 0

let (overlapped_is @ total) (t : tables) (v : int) : {u : unit | overlapped t v = from (area_of_village v) t.overlaps 0} =
  overlapped_def t v;
  sum_from (area_of_village v) t.overlaps (overlap_village t) (overlap_area t) v (fun j -> line t j; area_of_village_def v j (Iarray.Refined.get t.overlaps j))

let (taking_is @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages}) :
    {u : unit | (let v = Iarray.Refined.get r.villages i in whole_known v.living = takes_part t (i + 1) && v.home = home t (i + 1))} =
  opened t; is_results_def t r; let v = Iarray.Refined.get r.villages i in let f = v.living in let k = i + 1 in
  Fill.every_at (is_village t) r.villages i 0 (Iarray.length t.villages); is_village_def t i v;
  is_folk_def (count t 0 k) (count t 1 k) (count t 2 k) (count t 3 k) f;
  Bounds.count_at t 0 k; Bounds.count_at t 1 k; Bounds.count_at t 2 k; Bounds.count_at t 3 k; takes_part_def t k; whole_known_def f

let (gets_is @ total) (t : accepted) (r : {r : results | is_results t r}) (c : index) (j : {j : int | 0 <= j && j < Iarray.length t.overlaps}) :
    {u : unit | ((carried t) c) j = gets t r.villages c (Iarray.Refined.get t.overlaps j)} =
  opened t; is_results_def t r; line t j; Bounds.overlap_at t j;
  let o = Iarray.Refined.get t.overlaps j in let k = o.o_village in let i = k - 1 in
  Vox_iarray.at_get r.villages i; Vox_iarray.at_get t.villages i; Values.item_def t.villages i;
  taking_is t r i; count_is t r i c; overlapped_is t k; base_def t k;
  gets_def t r.villages c o; carried_def t c j; portion_def t c o.o_watershed k o.o_area; larger_def (Values.item t.villages i) (overlapped t k);
  args_right_def t.a; within_def 0 2 t.a.carry

(* The quotient of [carry] 0 is the one of the rule, with a divisor that is at least the area of
   the village and at least its overlaps, and one of the two. *)
let (by_area_is @ total) (t : {t : accepted | t.a.carry = 0}) (r : {r : results | is_results t r}) (c : index)
    (j : int) (o : {o : overlap | Vox_iarray.at t.overlaps j === Some o}) (v : {v : village | Vox_iarray.at r.villages (o.o_village - 1) === Some v && whole_known v.living}) :
    {u : unit | Exact.quotient (100 * in_folk c v.living) o.o_area (base t o.o_village) (gets t r.villages c o)} =
  Vox_iarray.at_outside t.overlaps j; let i = o.o_village - 1 in Vox_iarray.at_outside r.villages i;
  opened t; is_results_def t r; line t j; Bounds.overlap_at t j; Bounds.village_at t i;
  Vox_iarray.at_get r.villages i; Vox_iarray.at_get t.villages i; Values.item_def t.villages i; base_def t (i + 1);
  taking_is t r i; count_is t r i c; Bounds.taking_part t c (i + 1); gets_def t r.villages c o;
  floor_means (100 * in_folk c v.living) o.o_area (base t (i + 1))

let (people_of_is @ total) (t : accepted) (r : {r : results | is_results t r}) (c : index) (w : int) :
    {u : unit | people_of t c w = (if from (((met_in r.villages) true) w) t.overlaps 0 = 0 then -1 else from ((((gets_in t) r.villages) c) w) t.overlaps 0)
      && gaps t w = from (((met_in r.villages) false) w) t.overlaps 0} =
  people_of_def t c w; gaps_def t w; is_results_def t r; opened t;
  let (known @ total) (j : {j : int | 0 <= j && j < Iarray.length t.overlaps}) :
      {u : unit | (let o = Iarray.Refined.get t.overlaps j in
        match Vox_iarray.at r.villages (o.o_village - 1) with Some v -> whole_known v.living = takes_part t o.o_village | None -> false)} =
    line t j; Bounds.overlap_at t j; let o = Iarray.Refined.get t.overlaps j in Vox_iarray.at_get r.villages (o.o_village - 1); taking_is t r (o.o_village - 1) in
  sum_from (((met_in r.villages) true) w) t.overlaps (overlap_watershed t) (joins t) w (fun j ->
    line t j; known j; joins_def t j; met_in_def r.villages true w j (Iarray.Refined.get t.overlaps j));
  sum_from (((met_in r.villages) false) w) t.overlaps (overlap_watershed t) (stays_out t) w (fun j ->
    line t j; known j; stays_out_def t j; met_in_def r.villages false w j (Iarray.Refined.get t.overlaps j));
  sum_from ((((gets_in t) r.villages) c) w) t.overlaps (overlap_watershed t) ((carried t) c) w (fun j ->
    line t j; gets_is t r c j; gets_in_def t r.villages c w j (Iarray.Refined.get t.overlaps j))

(* The people of a watershed, their shares, and the gaps. *)
let (watershed_people @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.watersheds}) (c : index) :
    {u : unit | (let w = Iarray.Refined.get r.watersheds i in let f = w.folk in
      in_folk c f = (if from (((met_in r.villages) true) (i + 1)) t.overlaps 0 = 0 then -1 else from ((((gets_in t) r.villages) c) (i + 1)) t.overlaps 0)
      && w.gaps = from (((met_in r.villages) false) (i + 1)) t.overlaps 0
      && share f.literate f.people f.literate_share && share f.sc f.people f.sc_share && share f.st f.people f.st_share)} =
  opened t; is_results_def t r; let w = Iarray.Refined.get r.watersheds i in let f = w.folk in let k = i + 1 in
  Fill.every_at (is_watershed t) r.watersheds i 0 (Iarray.length t.watersheds); is_watershed_def t i w;
  is_folk_def (people_of t 0 k) (people_of t 1 k) (people_of t 2 k) (people_of t 3 k) f; in_folk_def c f;
  people_of_is t r c k; Bounds.people_at t 0 k; Bounds.people_at t 1 k; Bounds.people_at t 2 k; Bounds.people_at t 3 k;
  share_means f.literate f.people f.literate_share; share_means f.sc f.people f.sc_share; share_means f.st f.people f.st_share

(* {1 Step 5} *)

let (rest_is @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages}) :
    {u : unit | (let v = Iarray.Refined.get r.villages i in
      if t.a.carry = 1 || v.living.people = -1 then v.rest = -1
      else 0 <= v.rest && v.rest + from (((gives_from t) r.villages) (i + 1)) t.overlaps 0 = 100 * v.living.people)} =
  opened t; is_results_def t r; let v = Iarray.Refined.get r.villages i in let k = i + 1 in
  Fill.every_at (is_village t) r.villages i 0 (Iarray.length t.villages); is_village_def t i v; count_is t r i 0; in_folk_def 0 v.living; rest_def t k; given_def t k;
  sum_from (((gives_from t) r.villages) k) t.overlaps (overlap_village t) ((carried t) 0) k (fun j ->
    line t j; gets_is t r 0 j; gives_from_def t r.villages k j (Iarray.Refined.get t.overlaps j));
  if t.a.carry = 1 || count t 0 k = -1 then () else people_kept t k
