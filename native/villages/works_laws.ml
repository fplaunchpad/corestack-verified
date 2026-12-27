(* Step 7: the five numbers of works are all works, and the entries of the table are the counted
   ones. *)
open Values
open Tables
open Figures
open Results
open People_laws

(* {1 The five numbers} *)

let rec (each_has_a_fate @ total) (t : tables) (s : side) (n : {n : int | 0 <= n}) :
    {u : unit | By_key.with_key ((fate t) s) By_key.one 5 n = n} =
  By_key.with_key_def ((fate t) s) By_key.one 5 n;
  if n = 0 then () else begin fate_def t s (n - 1); By_key.one_def (n - 1); each_has_a_fate t s (n - 1) end
[@@decreases let n : int = n in n]

let (all_works @ total) (t : {t : accepted | t.a.have = 1}) (s : side) (n : {n : numbers | is_numbers t s n}) :
    {u : unit | n.undated + n.other_years + n.left_out + n.outside + n.counted = Iarray.length t.works} =
  let m = Iarray.length t.works in 
  is_numbers_def t s n; works_with_def t s 0; works_with_def t s 1; works_with_def t s 2; works_with_def t s 3; works_with_def t s 4;
  By_key.count_def ((fate t) s) 0 m; By_key.count_def ((fate t) s) 1 m; By_key.count_def ((fate t) s) 2 m; By_key.count_def ((fate t) s) 3 m; By_key.count_def ((fate t) s) 4 m;
  By_key.kept ((fate t) s) By_key.one 5 m; each_has_a_fate t s m;
  By_key.all_keys_def ((fate t) s) By_key.one 5 m; By_key.all_keys_def ((fate t) s) By_key.one 4 m; By_key.all_keys_def ((fate t) s) By_key.one 3 m;
  By_key.all_keys_def ((fate t) s) By_key.one 2 m; By_key.all_keys_def ((fate t) s) By_key.one 1 m; By_key.all_keys_def ((fate t) s) By_key.one 0 m

(* {1 One region: its cells are its links with a counted work} *)

let[@def] counts : tables @ immutable total -> (side -> (int -> int) @ total stateless) @ total stateless = fun t s l ->
  if ((fate t) s) (((link_work t) s) l) = 4 then 1 else 0

(* The first [m] cells of a region, over the first [n] links. *)
let[@def] rec row_sum (t : tables) (s : side) (region : int) (m : int) (n : int) =
  if 0 < m then row_sum t s region (m - 1) n + works_in t s region (t.a.first_year + eighth (m - 1)) (mod8 (m - 1)) n else 0
[@@decreases let m : int = m in if 0 < m then m else 0]

type place = {r : int | 1 <= r && r <= 10_000}

let rec (one_link @ total) (t : accepted) (s : side) (region : place) (m : {m : int | 0 <= m && m <= 800}) (n : {n : int | 1 <= n && n <= links t s}) :
    {u : unit | row_sum t s region m n = row_sum t s region m (n - 1)
      + (if 800 * region <= Works.slot t s (n - 1) && Works.slot t s (n - 1) < 800 * region + m then 1 else 0)} =
  row_sum_def t s region m n; row_sum_def t s region m (n - 1);
  if m = 0 then () else begin
    opened t; works_in_def t s region (t.a.first_year + eighth (m - 1)) (mod8 (m - 1)) n; Works.one_place t s (n - 1) region (m - 1);
    one_link t s region (m - 1) n
  end
[@@decreases let m : int = m in m]

let rec (no_links @ total) (t : tables) (s : side) (region : int) (m : {m : int | 0 <= m}) : {u : unit | row_sum t s region m 0 = 0} =
  row_sum_def t s region m 0;
  if m = 0 then () else begin works_in_def t s region (t.a.first_year + eighth (m - 1)) (mod8 (m - 1)) 0; no_links t s region (m - 1) end
[@@decreases let m : int = m in m]

let (width @ total) (t : accepted) : {u : unit | 8 <= 8 * years t && 8 * years t <= 800} =
  opened t; years_def t; args_right_def t.a; within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year

let (few @ total) (t : accepted) (s : side) : {u : unit | 0 <= Works.regions t s && Works.regions t s <= 10_000} =
  opened t; Works.regions_def t s; watersheds_right_def t; villages_right_def t; within_def 1 10_000 (Iarray.length t.watersheds)

(* The slot of a counted link is in the row of its region. *)
let (in_row @ total) (t : accepted) (s : side) (region : place) (l : {l : int | 0 <= l && l < links t s}) :
    {u : unit | (if 800 * region <= Works.slot t s l && Works.slot t s l < 800 * region + 8 * years t then 1 else 0)
      = (if ((link_region t) s) l = region then ((counts t) s) l else 0)} =
  opened t; let i = ((link_work t) s) l in
  Works.link_at t s l; Works.slot_def t s l; counts_def t s l; fate_def t s i; category_def t i; Bounds.work_at t i; years_def t;
  args_right_def t.a; within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year;
  few t s

let rec (row_is @ total) (t : accepted) (s : side) (region : place) (n : {n : int | 0 <= n && n <= links t s}) :
    {u : unit | row_sum t s region (8 * years t) n = By_key.sum ((link_region t) s) ((counts t) s) region n} =
  By_key.sum_def ((link_region t) s) ((counts t) s) region n;
  width t;
  if n = 0 then no_links t s region (8 * years t)
  else begin one_link t s region (8 * years t) n; in_row t s region (n - 1); row_is t s region (n - 1) end
[@@decreases let n : int = n in n]

let rec (cells_are @ total) (t : {t : accepted | t.a.have = 1}) (s : side) (region : place)
    (cells : {c : int iarray | Iarray.length c = 8 * years t && Fill.every (((is_cell t) s) region) c 0 (8 * years t)})
    (m : {m : int | 0 <= m && m <= 8 * years t}) :
    {u : unit | added_up cells m = row_sum t s region m (links t s)} =
  width t;
  added_up_def cells m; row_sum_def t s region m (links t s);
  if m = 0 then () else begin
    let v = Keyed.known (((is_cell t) s) region) cells (8 * years t) (m - 1) in
    is_cell_def t s region (m - 1) v; cell_def t s region (t.a.first_year + eighth (m - 1)) (mod8 (m - 1));
    cells_are t s region cells (m - 1)
  end
[@@decreases let m : int = m in m]

(* {1 All regions} *)

let[@def] total_of (a : region iarray) (i : int) = match Vox_iarray.at a i with Some r -> r.total | None -> 0

let[@def] rec totals (a : region iarray) (n : int) = if 0 < n then totals a (n - 1) + total_of a (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let (one_region @ total) (t : {t : accepted | t.a.have = 1}) (s : side)
    (a : {a : region iarray | Iarray.length a = Works.regions t s && Fill.every ((is_region t) s) a 0 (Works.regions t s)})
    (i : {i : int | 0 <= i && i < Works.regions t s}) :
    {u : unit | total_of a i = By_key.sum ((link_region t) s) ((counts t) s) (i + 1) (links t s)} =
  opened t; few t s;
  let r = Iarray.Refined.get a i in
  Fill.every_at ((is_region t) s) a i 0 (Works.regions t s); Vox_iarray.at_get a i; total_of_def a i; is_region_def t s i r;
  width t; Works.links_few t s;
  cells_are t s (i + 1) r.cells (8 * years t); row_is t s (i + 1) (links t s)

let rec (all_regions @ total) (t : {t : accepted | t.a.have = 1}) (s : side)
    (a : {a : region iarray | Iarray.length a = Works.regions t s && Fill.every ((is_region t) s) a 0 (Works.regions t s)})
    (n : {n : int | 0 <= n && n <= Works.regions t s}) :
    {u : unit | totals a n + By_key.sum ((link_region t) s) ((counts t) s) 0 (links t s) = By_key.all_keys ((link_region t) s) ((counts t) s) (n + 1) (links t s)} =
  totals_def a n; By_key.all_keys_def ((link_region t) s) ((counts t) s) (n + 1) (links t s);
  if n = 0 then By_key.all_keys_def ((link_region t) s) ((counts t) s) 0 (links t s)
  else begin all_regions t s a (n - 1); one_region t s a (n - 1) end
[@@decreases let n : int = n in n]

(* 1 for a link that has a region and a counted work. *)
let[@def] good : tables @ immutable total -> (side -> (int -> int) @ total stateless) @ total stateless = fun t s l ->
  if ((link_region t) s) l <> 0 then ((counts t) s) l else 0

let[@def] rec good_links (t : tables) (s : side) (n : int) = if 0 < n then good_links t s (n - 1) + ((good t) s) (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (all_good @ total) (t : accepted) (s : side) (n : {n : int | 0 <= n && n <= links t s}) :
    {u : unit | By_key.with_key ((link_region t) s) ((counts t) s) (Works.regions t s + 1) n = good_links t s n + By_key.sum ((link_region t) s) ((counts t) s) 0 n} =
  By_key.with_key_def ((link_region t) s) ((counts t) s) (Works.regions t s + 1) n; good_links_def t s n; By_key.sum_def ((link_region t) s) ((counts t) s) 0 n;
  if n = 0 then () else begin opened t; few t s; Works.link_at t s (n - 1); good_def t s (n - 1); all_good t s (n - 1) end
[@@decreases let n : int = n in n]

(* {1 Each counted work has one good link} *)

let rec (of_watersheds @ total) (t : tables) (n : {n : int | 0 <= n && n <= Iarray.length t.works}) :
    {u : unit | good_links t Watersheds n = By_key.count ((fate t) Watersheds) 4 n} =
  good_links_def t Watersheds n; By_key.count_def ((fate t) Watersheds) 4 n; By_key.sum_def ((fate t) Watersheds) By_key.one 4 n;
  if n = 0 then () else begin
    let i = n - 1 in
    good_def t Watersheds i; counts_def t Watersheds i; link_work_def t Watersheds i; link_region_def t Watersheds i;
    fate_def t Watersheds i; placed_def t Watersheds i; By_key.one_def i;
    By_key.count_def ((fate t) Watersheds) 4 i; of_watersheds t i
  end
[@@decreases let n : int = n in n]

(* The pairs of the work [work], from 1: one of them is good when the work is counted. *)
let (one_work @ total) (t : {t : accepted | t.a.shared = 0}) (work : {w : int | 1 <= w && w <= Iarray.length t.works}) :
    {u : unit | By_key.sum (pair_one t.work_villages) ((good t) Villages) work (Iarray.length t.work_villages)
      = (if ((fate t) Villages) (work - 1) = 4 then 1 else 0)} =
  opened t; works_right_def t; let l = t.work_villages in let n = Iarray.length l in let ones = Iarray.length t.works in let twos = Iarray.length t.villages in
  let (pair @ total) (i : {i : int | 0 <= i && i < n}) : {u : unit | 1 <= pair_two l i
      && (i = 0 || pair_one l (i - 1) < pair_one l i || (pair_one l (i - 1) = pair_one l i && pair_two l (i - 1) < pair_two l i))} = Bounds.pair_at l ones twos i in
  lowest_def t (work - 1); fate_def t Villages (work - 1); placed_def t Villages (work - 1);
  Keyed.best_range false (pair_one l) (pair_two l) (pair_two l) work n;
  let b = Keyed.best false (pair_one l) (pair_two l) (pair_two l) work n in
  if b < 0 then Totals.no_line false (pair_one l) (pair_two l) (pair_two l) ((good t) Villages) work n (fun i -> pair i)
  else begin
    pair b;
    Totals.single true (pair_one l) (pair_two l) ((good t) Villages) work (lowest t (work - 1)) (if ((fate t) Villages) (work - 1) = 4 then 1 else 0) n n b
      (fun i -> pair i)
      (fun i -> pair i; good_def t Villages i; counts_def t Villages i; link_work_def t Villages i; link_region_def t Villages i)
  end

let rec (by_work @ total) (t : {t : accepted | t.a.shared = 0}) (m : {m : int | 0 <= m && m <= Iarray.length t.works}) :
    {u : unit | By_key.all_keys (pair_one t.work_villages) ((good t) Villages) (m + 1) (Iarray.length t.work_villages)
      = By_key.sum (pair_one t.work_villages) ((good t) Villages) 0 (Iarray.length t.work_villages) + By_key.count ((fate t) Villages) 4 m} =
  let n = Iarray.length t.work_villages in
  By_key.all_keys_def (pair_one t.work_villages) ((good t) Villages) (m + 1) n; By_key.count_def ((fate t) Villages) 4 m; By_key.sum_def ((fate t) Villages) By_key.one 4 m;
  if m = 0 then By_key.all_keys_def (pair_one t.work_villages) ((good t) Villages) 0 n
  else begin one_work t m; By_key.one_def (m - 1); By_key.count_def ((fate t) Villages) 4 (m - 1); by_work t (m - 1) end
[@@decreases let m : int = m in m]

let rec (by_pair @ total) (t : accepted) (n : {n : int | 0 <= n && n <= Iarray.length t.work_villages}) :
    {u : unit | By_key.with_key (pair_one t.work_villages) ((good t) Villages) (Iarray.length t.works + 1) n = good_links t Villages n
      && By_key.sum (pair_one t.work_villages) ((good t) Villages) 0 n = 0} =
  By_key.with_key_def (pair_one t.work_villages) ((good t) Villages) (Iarray.length t.works + 1) n; good_links_def t Villages n;
  By_key.sum_def (pair_one t.work_villages) ((good t) Villages) 0 n;
  if n = 0 then () else begin
    opened t; works_right_def t; Bounds.pair_at t.work_villages (Iarray.length t.works) (Iarray.length t.villages) (n - 1); by_pair t (n - 1)
  end
[@@decreases let n : int = n in n]

let (of_villages @ total) (t : {t : accepted | t.a.shared = 0}) :
    {u : unit | good_links t Villages (Iarray.length t.work_villages) = By_key.count ((fate t) Villages) 4 (Iarray.length t.works)} =
  let n = Iarray.length t.work_villages in
  By_key.kept (pair_one t.work_villages) ((good t) Villages) (Iarray.length t.works + 1) n; by_work t (Iarray.length t.works); by_pair t n

(* {1 Step 7 for the table}  For watersheds, and for villages with [shared] 0. The total of a region
   is all its cells added up, by the definition. *)
let (table_is_counted @ total) (t : {t : accepted | t.a.have = 1}) (s : {s : side | t.a.shared = 0 || (match s with Watersheds -> true | Villages -> false)})
    (a : {a : region iarray | Iarray.length a = Works.regions t s && Fill.every ((is_region t) s) a 0 (Works.regions t s)})
    (n : {n : numbers | is_numbers t s n}) :
    {u : unit | totals a (Works.regions t s) = n.counted} =
  opened t; few t s; Works.links_few t s; links_def t s; Works.regions_def t s; is_numbers_def t s n; works_with_def t s 4;
  all_regions t s a (Works.regions t s); By_key.kept ((link_region t) s) ((counts t) s) (Works.regions t s + 1) (links t s); all_good t s (links t s);
  match s with Watersheds -> of_watersheds t (Iarray.length t.works) | Villages -> of_villages t

(* Both laws for all results. *)
let (works_kept @ total) (t : {t : accepted | t.a.have = 1}) (r : {r : results | is_results t r}) :
    {u : unit | (let n = r.watershed_numbers in n.undated + n.other_years + n.left_out + n.outside + n.counted = Iarray.length t.works)
      && (let n = r.village_numbers in n.undated + n.other_years + n.left_out + n.outside + n.counted = Iarray.length t.works)
      && totals r.watershed_works (Iarray.length t.watersheds) = r.watershed_numbers.counted
      && (t.a.shared = 1 || totals r.village_works (Iarray.length t.villages) = r.village_numbers.counted)} =
  is_results_def t r; Works.regions_def t Watersheds; Works.regions_def t Villages; opened t; args_right_def t.a; within_def 0 1 t.a.shared;
  all_works t Watersheds r.watershed_numbers; all_works t Villages r.village_numbers;
  table_is_counted t Watersheds r.watershed_works r.watershed_numbers;
  if t.a.shared = 0 then table_is_counted t Villages r.village_works r.village_numbers else ()
