(* The contract leaves nothing open: two outcomes for the same tables are equal. *)
open Values
open Tables
open Figures
open Results
open People_laws

(* Two arrays of which each place can hold one value only. *)
let (same_array @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (n : int) -> (a : {a : 'a iarray | Iarray.length a = n && Fill.every ok a 0 n}) @ immutable total ->
    (b : {b : 'a iarray | Iarray.length b = n && Fill.every ok b 0 n}) @ immutable total ->
    (one : ((i : {i : int | 0 <= i && i < n}) -> (u : 'a) @ immutable total -> (v : 'a) @ immutable total -> {t : unit | not (ok i u && ok i v) || u === v})) @ total ->
    {t : unit | a === b} =
  fun ok n a b one ->
  Vox_iarray.extensional a b (fun i ->
    Vox_iarray.at_outside a i; Vox_iarray.at_outside b i;
    if 0 <= i && i < n then begin
      Fill.every_at ok a i 0 n; Fill.every_at ok b i 0 n; Vox_iarray.at_get a i; Vox_iarray.at_get b i; one i (Iarray.Refined.get a i) (Iarray.Refined.get b i)
    end else ())

let (one_share @ total) (a : {a : int | a <= 400_000_000_000_000}) (b : int) (p : int) (q : int) : {u : unit | not (is_share a b p && is_share a b q) || p = q} =
  is_share_def a b p; is_share_def a b q;
  if is_share a b p && is_share a b q then Shares.share_unique Rounding.Down Shares.Per_ten_thousand a b (-1) p q else ()

let (one_folk @ total) (a : int) (b : {b : int | b <= 400_000_000_000_000}) (c : {c : int | c <= 400_000_000_000_000}) (d : {d : int | d <= 400_000_000_000_000})
    (f : folk) (g : folk) : {u : unit | not (is_folk a b c d f && is_folk a b c d g) || f === g} =
  is_folk_def a b c d f; is_folk_def a b c d g; one_share b a f.literate_share g.literate_share; one_share c a f.sc_share g.sc_share; one_share d a f.st_share g.st_share

let (one_watershed @ total) (t : accepted) (i : {i : int | 0 <= i && i < Iarray.length t.watersheds}) (u : watershed) (v : watershed) :
    {e : unit | not (((is_watershed t) i) u && ((is_watershed t) i) v) || u === v} =
  opened t; is_watershed_def t i u; is_watershed_def t i v; let k = i + 1 in
  Bounds.people_at t 1 k; Bounds.people_at t 2 k; Bounds.people_at t 3 k;
  one_folk (people_of t 0 k) (people_of t 1 k) (people_of t 2 k) (people_of t 3 k) u.folk v.folk

let (one_village @ total) (t : accepted) (i : {i : int | 0 <= i && i < Iarray.length t.villages}) (u : village) (v : village) :
    {e : unit | not (((is_village t) i) u && ((is_village t) i) v) || u === v} =
  opened t; is_village_def t i u; is_village_def t i v; let k = i + 1 in
  Bounds.count_at t 1 k; Bounds.count_at t 2 k; Bounds.count_at t 3 k; both_def t k;
  one_folk (count t 0 k) (count t 1 k) (count t 2 k) (count t 3 k) u.living v.living; one_share (both t k) (count t 0 k) u.both_share v.both_share

let (one_overlap_share @ total) (t : accepted) (i : {i : int | 0 <= i && i < Iarray.length t.overlaps}) (u : int) (v : int) :
    {e : unit | not (((is_overlap_share t) i) u && ((is_overlap_share t) i) v) || u = v} =
  opened t; is_overlap_share_def t i u; is_overlap_share_def t i v; Bounds.overlap_at t i; Bounds.watershed_at t (overlap_watershed t i - 1);
  one_share (overlap_area t i) (item t.watersheds (overlap_watershed t i - 1)) u v

let (one_region @ total) (t : accepted) (s : side) (i : {i : int | 0 <= i && i < 10_000}) (u : region) (v : region) :
    {e : unit | not (((is_region t) s) i u && ((is_region t) s) i v) || u === v} =
  opened t; is_region_def t s i u; is_region_def t s i v;
  if ((is_region t) s) i u && ((is_region t) s) i v then begin
    Works_laws.width t; args_right_def t.a; within_def 0 1 t.a.have;
    years_def t; within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year;
    let n = 8 * years t in
    same_array (((is_cell t) s) (i + 1)) n u.cells v.cells (fun j p q -> is_cell_def t s (i + 1) j p; is_cell_def t s (i + 1) j q);
    if t.a.have = 1 then Works.added_up_range u.cells n (fun j -> Works_meaning.cell_range t s (i + 1) u.cells j) else ();
    same_array (((is_category_share u.cells) (years t)) u.total) 8 u.shares v.shares (fun c p q ->
      is_category_share_def u.cells (years t) u.total c p; is_category_share_def u.cells (years t) u.total c q;
      if t.a.have = 0 then () else begin
        Works.over_years_range u.cells c (years t) (fun j -> Works_meaning.cell_range t s (i + 1) u.cells j);
        one_share (over_years u.cells c (years t)) u.total p q
      end)
  end else ()

let (one_body @ total) (t : accepted) (i : int) (u : body) (v : body) : {e : unit | not (((is_body t) i) u && ((is_body t) i) v) || u === v} =
  is_body_def t i u; is_body_def t i v

let (one_result @ total) (t : accepted) (q : {r : results | is_results t r}) (r : {r : results | is_results t r}) : {u : unit | q === r} =
  is_results_def t q; is_results_def t r; Works_meaning.region_in t q;
  same_array (is_watershed t) (Iarray.length t.watersheds) q.watersheds r.watersheds (fun i u v -> one_watershed t i u v);
  same_array (is_village t) (Iarray.length t.villages) q.villages r.villages (fun i u v -> one_village t i u v);
  same_array (is_overlap_share t) (Iarray.length t.overlaps) q.overlap_shares r.overlap_shares (fun i u v -> one_overlap_share t i u v);
  same_array ((is_region t) Watersheds) (Iarray.length t.watersheds) q.watershed_works r.watershed_works (fun i u v -> one_region t Watersheds i u v);
  same_array ((is_region t) Villages) (Iarray.length t.villages) q.village_works r.village_works (fun i u v -> one_region t Villages i u v);
  same_array ((is_low t.a.least) q.watershed_works) (Iarray.length t.watersheds) q.low r.low (fun i u v ->
    is_low_def t.a.least q.watershed_works i u; is_low_def t.a.least q.watershed_works i v);
  same_array (is_body t) (Iarray.length t.bodies) q.bodies r.bodies (fun i u v -> one_body t i u v);
  same_array (is_choice t) (Iarray.length t.points) q.points r.points (fun i u v -> is_choice_def t i u; is_choice_def t i v);
  is_numbers_def t Watersheds q.watershed_numbers; is_numbers_def t Watersheds r.watershed_numbers;
  is_numbers_def t Villages q.village_numbers; is_numbers_def t Villages r.village_numbers

let (one_outcome @ total) (t : tables) (o : {o : outcome | is_outcome t o}) (p : {o : outcome | is_outcome t o}) : {u : unit | o === p} =
  is_outcome_def t o; is_outcome_def t p;
  match o, p with Accepted q, Accepted r -> one_result t q r | _ -> ()

(* {1 One answer}  The same words have one meaning, and one outcome has one output. *)
open Format

let (one_tables @ total) (w : words) (t : {t : tables | is_tables w t}) (v : {t : tables | is_tables w t}) : {u : unit | t === v} =
  is_tables_def w t; is_tables_def w v; args_are_def w t.a; args_are_def w v.a;
  let (numbers @ total) (k : int) (a : {a : int iarray | numbers_are w k a}) (b : {b : int iarray | numbers_are w k b}) : {u : unit | a === b} =
    numbers_are_def w k a; numbers_are_def w k b;
    same_array ((number_is w) k) (Iarray.length a) a b (fun i p q -> number_is_def w k i p; number_is_def w k i q) in
  let (pairs @ total) (k : int) (a : {a : pair iarray | pairs_are w k a}) (b : {b : pair iarray | pairs_are w k b}) : {u : unit | a === b} =
    pairs_are_def w k a; pairs_are_def w k b;
    same_array ((pair_is w) k) (Iarray.length a) a b (fun i p q -> pair_is_def w k i p; pair_is_def w k i q) in
  numbers (start w 0) t.watersheds v.watersheds; numbers (start w 1) t.villages v.villages; numbers (start w 6) t.bodies v.bodies;
  pairs (start w 5) t.work_villages v.work_villages; pairs (start w 7) t.body_watersheds v.body_watersheds; pairs (start w 8) t.body_villages v.body_villages;
  pairs (start w 10) t.near v.near;
  let k = Reading.start_of w 2 in same_array ((row_is w) k) (Iarray.length t.rows) t.rows v.rows (fun i p q -> row_is_def w k i p; row_is_def w k i q);
  let k = Reading.start_of w 3 in same_array ((overlap_is w) k) (Iarray.length t.overlaps) t.overlaps v.overlaps (fun i p q -> overlap_is_def w k i p; overlap_is_def w k i q);
  let k = Reading.start_of w 4 in same_array ((work_is w) k) (Iarray.length t.works) t.works v.works (fun i p q -> work_is_def w k i p; work_is_def w k i q);
  let k = Reading.start_of w 9 in same_array ((point_is w) k) (Iarray.length t.points) t.points v.points (fun i p q -> point_is_def w k i p; point_is_def w k i q)

(* From place [k] on, where region [i] begins, two lines are the same. *)
let rec (one_place @ total) (a : region iarray) (shares : bool) (l : int iarray) (m : int iarray) (i : {i : int | 0 <= i && i <= Iarray.length a})
    (k : {k : int | 0 <= k && k <= Iarray.length l && k <= Iarray.length m && one_by_one a shares l i k && one_by_one a shares m i k}) (p : {p : int | k <= p}) :
    {u : unit | Iarray.length l = Iarray.length m && Vox_iarray.at l p === Vox_iarray.at m p} =
  one_by_one_def a shares l i k; one_by_one_def a shares m i k; Vox_iarray.at_outside l p; Vox_iarray.at_outside m p;
  if i < Iarray.length a then begin
    Vox_iarray.at_get a i; let x = Writing.part_of shares (Iarray.Refined.get a i) in let n = Iarray.length x in
    one_place a shares l m (i + 1) (k + n) (if p < k + n then k + n else p);
    if p < k + n then begin
      let j = p - k in let v = Iarray.Refined.get x j in
      Fill.every_at ((stands l) k) x j 0 n; Fill.every_at ((stands m) k) x j 0 n; stands_def l k j v; stands_def m k j v; Keyed.reads l p; Keyed.reads m p
    end else ()
  end else ()
[@@decreases let i : int = i in let n : int = Iarray.length a in n - i]

let (one_flat @ total) (a : region iarray) (shares : bool) (l : {l : int iarray | one_by_one a shares l 0 0}) (m : {l : int iarray | one_by_one a shares l 0 0}) : {u : unit | l === m} =
  Vox_iarray.extensional l m (fun p ->
    Vox_iarray.at_outside l p; Vox_iarray.at_outside m p; one_place a shares l m 0 0 (if p < 0 then 0 else p))

let (one_line @ total) (r : results) (line : int) (l : {l : int iarray | is_result_line r line l}) (m : {l : int iarray | is_result_line r line l}) : {u : unit | l === m} =
  is_result_line_def r line l; is_result_line_def r line m; let n = Iarray.length l in
  if line <= 11 then same_array ((watershed_cell r.watersheds) line) n l m (fun i p q -> watershed_cell_def r.watersheds line i p; watershed_cell_def r.watersheds line i q)
  else if line = 12 then one_flat r.watershed_works false l m
  else if line = 13 then same_array (total_cell r.watershed_works) n l m (fun i p q -> total_cell_def r.watershed_works i p; total_cell_def r.watershed_works i q)
  else if line = 14 then one_flat r.watershed_works true l m
  else if line = 15 then same_array (same_cell r.low) n l m (fun i p q -> same_cell_def r.low i p; same_cell_def r.low i q)
  else if line = 16 then same_array (same_cell r.overlap_shares) n l m (fun i p q -> same_cell_def r.overlap_shares i p; same_cell_def r.overlap_shares i q)
  else if line <= 26 then same_array ((village_cell r.villages) line) n l m (fun i p q -> village_cell_def r.villages line i p; village_cell_def r.villages line i q)
  else if line = 27 then one_flat r.village_works false l m
  else if line = 28 then same_array (total_cell r.village_works) n l m (fun i p q -> total_cell_def r.village_works i p; total_cell_def r.village_works i q)
  else if line = 29 then one_flat r.village_works true l m
  else if line = 30 then same_array (numbers_cell r.watershed_numbers) n l m (fun i p q -> numbers_cell_def r.watershed_numbers i p; numbers_cell_def r.watershed_numbers i q)
  else if line = 31 then same_array (numbers_cell r.village_numbers) n l m (fun i p q -> numbers_cell_def r.village_numbers i p; numbers_cell_def r.village_numbers i q)
  else if line <= 34 then same_array ((body_cell r.bodies) line) n l m (fun i p q -> body_cell_def r.bodies line i p; body_cell_def r.bodies line i q)
  else same_array (same_cell r.points) n l m (fun i p q -> same_cell_def r.points i p; same_cell_def r.points i q)

let (one_output @ total) (o : outcome) (l : {l : int iarray iarray | is_output o l}) (m : {l : int iarray iarray | is_output o l}) : {u : unit | l === m} =
  is_output_def o l; is_output_def o m;
  same_array (is_line o) (Iarray.length l) l m (fun i p q ->
    is_line_def o i p; is_line_def o i q;
    if ((is_line o) i) p && ((is_line o) i) q then
      match o with
      | Accepted r when i <> 0 -> one_line r i p q
      | _ -> Vox_iarray.extensional p q (fun j -> Keyed.reads p j; Keyed.reads q j)
    else ())

(* Two answers for the same words are equal. *)
let (one_answer @ total) (w : words) (a : {a : answer | is_answer w a}) (b : {a : answer | is_answer w a}) : {u : unit | a === b} =
  is_answer_def w a; is_answer_def w b;
  match a, b with
  | Answered x, Answered y -> one_tables w x.tables y.tables; one_outcome x.tables x.outcome y.outcome; one_output x.outcome x.lines y.lines
  | _ -> ()
