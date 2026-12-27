(* What the results of part C mean, on the lines of the tables. *)
open Values
open Tables
open Figures
open Results
open People_laws
open Again

(* {1 The regions of a work} *)

(* A pair with the same work and a village with a lower number. *)
let[@def] lower_than : pair -> (int -> pair -> int) @ total stateless = fun p _ q -> if q.one = p.one && q.two < p.two then 1 else 0
let[@def] of_first : int -> (int -> pair -> int) @ total stateless = fun w _ q -> if q.one = w then 1 else 0

(* A pair counts with [shared] 1, or when no other village of its work has a lower number. *)
let[@def] pair_counts (t : tables) (p : pair) = t.a.shared = 1 || from (lower_than p) t.work_villages 0 = 0

let[@def] has_region (t : tables) (s : side) (i : int) (w : work) =
  match s with Watersheds -> w.w_watershed <> 0 | Villages -> 1 <= from (of_first (i + 1)) t.work_villages 0

let (pair_line @ total) (l : pair iarray) (j : {j : int | 0 <= j && j < Iarray.length l}) :
    {u : unit | match Vox_iarray.at l j with Some p -> pair_one l j = p.one && pair_two l j = p.two && p === Iarray.Refined.get l j | None -> false} =
  Vox_iarray.at_get l j; pair_one_def l j; pair_two_def l j

let (work_line @ total) (t : tables) (j : {j : int | 0 <= j && j < Iarray.length t.works}) :
    {u : unit | match Vox_iarray.at t.works j with
      | Some w -> work_watershed t j = w.w_watershed && work_year t j = w.w_year && work_category t j = w.w_category && w === Iarray.Refined.get t.works j
      | None -> false} =
  Vox_iarray.at_get t.works j; work_watershed_def t j; work_year_def t j; work_category_def t j

let (lowest_is @ total) (t : accepted) (j : {j : int | 0 <= j && j < Iarray.length t.work_villages}) :
    {u : unit | (let p = Iarray.Refined.get t.work_villages j in (p.two = lowest t (p.one - 1)) = (from (lower_than p) t.work_villages 0 = 0))} =
  let l = t.work_villages in let n = Iarray.length l in let p = Iarray.Refined.get l j in
  opened t; works_right_def t; pair_line l j; Bounds.pair_at l (Iarray.length t.works) (Iarray.length t.villages) j;
  lowest_def t (p.one - 1);
  best_means false (pair_one l) (pair_two l) (pair_two l) p.one n j;
  let b = Keyed.best false (pair_one l) (pair_two l) (pair_two l) p.one n in
  pair_line l b;
  if p.two = pair_two l b then
    none_there (lower_than p) l 0 (fun q ->
      pair_line l q; lower_than_def p q (Iarray.Refined.get l q);
      Bounds.pair_at l (Iarray.length t.works) (Iarray.length t.villages) q;
      if pair_one l q = p.one then best_means false (pair_one l) (pair_two l) (pair_two l) p.one n q else ())
  else one_there (lower_than p) l b 0 (fun q -> pair_line l q; lower_than_def p q (Iarray.Refined.get l q))

let (placed_is @ total) (t : accepted) (s : side) (i : {i : int | 0 <= i && i < Iarray.length t.works}) :
    {u : unit | placed t s i = has_region t s i (Iarray.Refined.get t.works i)} =
  let l = t.work_villages in let n = Iarray.length l in
  opened t; works_right_def t; placed_def t s i; has_region_def t s i (Iarray.Refined.get t.works i); work_line t i;
  match s with
  | Watersheds -> ()
  | Villages ->
    lowest_def t i; Keyed.best_range false (pair_one l) (pair_two l) (pair_two l) (i + 1) n;
    let b = Keyed.best false (pair_one l) (pair_two l) (pair_two l) (i + 1) n in
    if 0 <= b then begin
      pair_line l b; Bounds.pair_at l (Iarray.length t.works) (Iarray.length t.villages) b;
      one_there (of_first (i + 1)) l b 0 (fun q -> pair_line l q; of_first_def (i + 1) q (Iarray.Refined.get l q))
    end else
      none_there (of_first (i + 1)) l 0 (fun q ->
        pair_line l q; of_first_def (i + 1) q (Iarray.Refined.get l q);
        Bounds.pair_at l (Iarray.length t.works) (Iarray.length t.villages) q;
        if pair_one l q = i + 1 then best_means false (pair_one l) (pair_two l) (pair_two l) (i + 1) n q else ())

(* {1 Step 7: the five numbers} *)

type kind = Undated | Other_years | Left_out | Outside | Counted

let[@def] in_years (t : tables) (y : int) = y <> -1 && t.a.first_year <= y && y <= t.a.last_year
let[@def] not_wanted (t : tables) (c : int) = c = 0 && t.a.unknown = 2

let[@def] is_kind (t : tables) (s : side) (k : kind) (i : int) (w : work) =
  match k with
  | Undated -> w.w_year = -1
  | Other_years -> w.w_year <> -1 && not (in_years t w.w_year)
  | Left_out -> in_years t w.w_year && not_wanted t w.w_category
  | Outside -> in_years t w.w_year && not (not_wanted t w.w_category) && not (has_region t s i w)
  | Counted -> in_years t w.w_year && not (not_wanted t w.w_category) && has_region t s i w

let[@def] of_kind : tables @ immutable total -> (side -> (kind -> (int -> work -> int) @ total stateless) @ total stateless) @ total stateless =
  fun t s k i w -> if is_kind t s k i w then 1 else 0

let[@def] number_of (k : kind) = match k with Undated -> 0 | Other_years -> 1 | Left_out -> 2 | Outside -> 3 | Counted -> 4

let (fate_is @ total) (t : accepted) (s : side) (k : kind) (i : {i : int | 0 <= i && i < Iarray.length t.works}) :
    {u : unit | (((fate t) s) i = number_of k) = is_kind t s k i (Iarray.Refined.get t.works i)} =
  let w = Iarray.Refined.get t.works i in
  work_line t i; placed_is t s i; fate_def t s i; number_of_def k; is_kind_def t s k i w; in_years_def t w.w_year; not_wanted_def t w.w_category;
  opened t; args_right_def t.a; within_def 1900 2200 t.a.first_year

let (with_kind @ total) (t : accepted) (s : side) (k : kind) :
    {u : unit | works_with t s (number_of k) = (if t.a.have = 0 then -1 else from (((of_kind t) s) k) t.works 0)} =
  works_with_def t s (number_of k); By_key.count_def ((fate t) s) (number_of k) (Iarray.length t.works);
  sum_from (((of_kind t) s) k) t.works ((fate t) s) By_key.one (number_of k) (fun j ->
    work_line t j; fate_is t s k j; of_kind_def t s k j (Iarray.Refined.get t.works j); By_key.one_def j)

let[@def] counted_so (t : tables) (s : side) (k : kind) (x : int) = x = (if t.a.have = 0 then -1 else from (((of_kind t) s) k) t.works 0)

let (numbers_are @ total) (t : accepted) (s : side) (n : {n : numbers | is_numbers t s n}) :
    {u : unit | counted_so t s Undated n.undated && counted_so t s Other_years n.other_years && counted_so t s Left_out n.left_out
      && counted_so t s Outside n.outside && counted_so t s Counted n.counted} =
  is_numbers_def t s n; with_kind t s Undated; with_kind t s Other_years; with_kind t s Left_out; with_kind t s Outside; with_kind t s Counted;
  number_of_def Undated; number_of_def Other_years; number_of_def Left_out; number_of_def Outside; number_of_def Counted;
  counted_so_def t s Undated n.undated; counted_so_def t s Other_years n.other_years; counted_so_def t s Left_out n.left_out;
  counted_so_def t s Outside n.outside; counted_so_def t s Counted n.counted

let (five_numbers @ total) (t : accepted) (r : {r : results | is_results t r}) :
    {u : unit | (let n = r.watershed_numbers in counted_so t Watersheds Undated n.undated && counted_so t Watersheds Other_years n.other_years
        && counted_so t Watersheds Left_out n.left_out && counted_so t Watersheds Outside n.outside && counted_so t Watersheds Counted n.counted)
      && (let n = r.village_numbers in counted_so t Villages Undated n.undated && counted_so t Villages Other_years n.other_years
        && counted_so t Villages Left_out n.left_out && counted_so t Villages Outside n.outside && counted_so t Villages Counted n.counted)} =
  is_results_def t r; numbers_are t Watersheds r.watershed_numbers; numbers_are t Villages r.village_numbers

(* {1 Step 7: the table} *)

(* A work of the category [given] stands in the column [c]. *)
let[@def] in_column (t : tables) (given : int) (c : int) =
  if given <> 0 then c = given else (t.a.unknown = 0 && c = 0) || (t.a.unknown = 1 && c = 7)

let[@def] work_here : tables @ immutable total -> (int -> (int -> (int -> (int -> work -> int) @ total stateless) @ total stateless) @ total stateless) @ total stateless =
  fun t region year c _ w -> if w.w_watershed = region && w.w_year = year && in_column t w.w_category c then 1 else 0

let[@def] pair_here : tables @ immutable total -> (int -> (int -> (int -> (int -> pair -> int) @ total stateless) @ total stateless) @ total stateless) @ total stateless =
  fun t region year c _ p ->
  match Vox_iarray.at t.works (p.one - 1) with
  | Some w -> if p.two = region && pair_counts t p && w.w_year = year && in_column t w.w_category c then 1 else 0
  | None -> 0

let rec (two_ways @ total) : ('a : immutable_data). (f : (int -> 'a -> int)) @ total stateless -> (a : 'a iarray) @ immutable total ->
    (t : tables) -> (s : side) -> (region : int) -> (year : int) -> (c : int) -> (i : {i : int | 0 <= i && i <= Iarray.length a}) ->
    (fact : ((j : {j : int | 0 <= j && j < Iarray.length a}) -> {u : unit | match Vox_iarray.at a j with Some x -> f j x = here t s region year c j | None -> false})) @ total ->
    {u : unit | works_in t s region year c i + from f a i = works_in t s region year c (Iarray.length a)} =
  fun f a t s region year c i fact ->
  from_def f a i;
  if i < Iarray.length a then begin fact i; works_in_def t s region year c (i + 1); two_ways f a t s region year c (i + 1) (fun j -> fact j) end else ()
[@@decreases let i : int = i in let n : int = Iarray.length a in n - i]

let (here_is @ total) (t : accepted) (s : side) (region : {r : int | 1 <= r}) (year : {y : int | t.a.first_year <= y && y <= t.a.last_year}) (c : int)
    (l : {l : int | 0 <= l && l < links t s}) (i : {i : int | i = ((link_work t) s) l}) (w : {w : work | Vox_iarray.at t.works i === Some w}) :
    {u : unit | here t s region year c l = (if ((link_region t) s) l = region && w.w_year = year && in_column t w.w_category c then 1 else 0)} =
  Vox_iarray.at_outside t.works i;
  opened t; Works.link_at t s l; work_line t i; here_def t s region year c l; category_def t i; in_column_def t w.w_category c; fate_def t s i;
  args_right_def t.a; within_def 1900 2200 t.a.first_year; within_def 0 2 t.a.unknown; Bounds.work_at t i; placed_def t s i;
  link_region_def t s l; link_work_def t s l;
  match s with
  | Watersheds -> ()
  | Villages ->
    let p = t.work_villages in let n = Iarray.length p in
    links_def t s; works_right_def t; Bounds.pair_at p (Iarray.length t.works) (Iarray.length t.villages) l; lowest_def t i;
    best_means false (pair_one p) (pair_two p) (pair_two p) (i + 1) n l;
    Bounds.pair_at p (Iarray.length t.works) (Iarray.length t.villages) (Keyed.best false (pair_one p) (pair_two p) (pair_two p) (i + 1) n)

let[@def] in_table (t : tables) (s : side) (region : int) (year : int) (c : int) (x : int) =
  x = (if t.a.have = 0 then -1 else match s with
    | Watersheds -> from ((((work_here t) region) year) c) t.works 0
    | Villages -> from ((((pair_here t) region) year) c) t.work_villages 0)

(* The place [8 * (year - first) + c] of a region holds the works of that year in the column [c]. *)
let (cell_is @ total) (t : accepted) (s : side) (i : {i : int | 0 <= i && i < 10_000}) (x : {x : region | ((is_region t) s) i x})
    (year : {y : int | t.a.first_year <= y && y <= t.a.last_year}) (c : {c : int | 0 <= c && c <= 7}) :
    {u : unit | match Vox_iarray.at x.cells (8 * (year - t.a.first_year) + c) with Some v -> in_table t s (i + 1) year c v | None -> false} =
  opened t; args_right_def t.a; within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year; years_def t; is_region_def t s i x;
  let j = 8 * (year - t.a.first_year) + c in let region = i + 1 in
  let v = Keyed.known (((is_cell t) s) region) x.cells (8 * years t) j in
  Vox_iarray.at_get x.cells j; item_def x.cells j; is_cell_def t s region j v; eighth_def j; mod8_def j; cell_def t s region year c; in_table_def t s region year c v;
  works_in_def t s region year c 0; links_def t s;
  match s with
  | Watersheds ->
    two_ways ((((work_here t) region) year) c) t.works t Watersheds region year c 0 (fun l ->
      Works.link_at t Watersheds l; link_work_def t Watersheds l; link_region_def t Watersheds l; work_line t l; here_is t Watersheds region year c l l (Iarray.Refined.get t.works l);
      work_here_def t region year c l (Iarray.Refined.get t.works l))
  | Villages ->
    two_ways ((((pair_here t) region) year) c) t.work_villages t Villages region year c 0 (fun l ->
      let p = Iarray.Refined.get t.work_villages l in
      Works.link_at t Villages l; link_work_def t Villages l; link_region_def t Villages l; pair_line t.work_villages l;
      work_line t (p.one - 1); here_is t Villages region year c l (p.one - 1) (Iarray.Refined.get t.works (p.one - 1)); lowest_is t l; pair_counts_def t p; args_right_def t.a; within_def 0 1 t.a.shared;
      pair_here_def t region year c l p)

(* {1 Step 8} *)

let[@def] itself : int -> int -> int = fun _ x -> x
let[@def] of_column : int -> (int -> int -> int) @ total stateless = fun c j x -> if mod8 j = c then x else 0

let rec (all_cells @ total) (cells : int iarray) (i : {i : int | 0 <= i && i <= Iarray.length cells}) :
    {u : unit | added_up cells i + from itself cells i = added_up cells (Iarray.length cells)} =
  from_def itself cells i;
  if i < Iarray.length cells then begin
    added_up_def cells (i + 1); Vox_iarray.at_get cells i; item_def cells i; itself_def i (Iarray.Refined.get cells i); all_cells cells (i + 1)
  end else ()
[@@decreases let i : int = i in let n : int = Iarray.length cells in n - i]

let (one_cell @ total) (cells : int iarray) (c : int) (j : {j : int | 0 <= j && j < Iarray.length cells}) :
    {u : unit | from (of_column c) cells j = (if mod8 j = c then item cells j else 0) + from (of_column c) cells (j + 1)} =
  from_def (of_column c) cells j; Vox_iarray.at_get cells j; item_def cells j; of_column_def c j (Iarray.Refined.get cells j)

let (column @ total) (y : {y : int | 0 <= y && y < 100}) (k : {k : int | 0 <= k && k <= 7}) : {u : unit | mod8 (8 * y + k) = k} = mod8_def (8 * y + k)

(* A year has one cell of the column [c]. *)
let (one_year @ total) (cells : int iarray) (c : {c : int | 0 <= c && c <= 7}) (y : {y : int | 0 <= y && y < 100 && 8 * y + 8 <= Iarray.length cells}) :
    {u : unit | from (of_column c) cells (8 * y) = item cells (8 * y + c) + from (of_column c) cells (8 * y + 8)} =
  let j = 8 * y in
  one_cell cells c j; one_cell cells c (j + 1); one_cell cells c (j + 2); one_cell cells c (j + 3);
  one_cell cells c (j + 4); one_cell cells c (j + 5); one_cell cells c (j + 6); one_cell cells c (j + 7);
  column y 0; column y 1; column y 2; column y 3; column y 4; column y 5; column y 6; column y 7

let rec (one_column @ total) (cells : int iarray) (c : {c : int | 0 <= c && c <= 7}) (years : {y : int | 0 <= y && y <= 100 && 8 * y = Iarray.length cells})
    (y : {y : int | 0 <= y && y <= years}) :
    {u : unit | over_years cells c y + from (of_column c) cells (8 * y) = over_years cells c years} =
  if y = years then from_def (of_column c) cells (8 * y)
  else begin over_years_def cells c (y + 1); one_year cells c y; one_column cells c years (y + 1) end
[@@decreases let y : int = y in let n : int = years in n - y]

let (total_is @ total) (t : accepted) (s : side) (i : {i : int | 0 <= i && i < 10_000}) (x : {x : region | ((is_region t) s) i x}) :
    {u : unit | x.total = (if t.a.have = 0 then -1 else from itself x.cells 0)} =
  is_region_def t s i x; added_up_def x.cells 0; all_cells x.cells 0

let (cell_range @ total) (t : {t : accepted | t.a.have = 1}) (s : side) (region : int)
    (cells : {c : int iarray | Iarray.length c = 8 * years t && Fill.every (((is_cell t) s) region) c 0 (8 * years t)}) (j : {j : int | 0 <= j && j < 8 * years t}) :
    {u : unit | 0 <= item cells j && item cells j <= 1_000_000} =
  let v = Keyed.known (((is_cell t) s) region) cells (8 * years t) j in
  opened t; is_cell_def t s region j v; cell_def t s region (t.a.first_year + eighth j) (mod8 j); Works.links_few t s;
  Works.works_in_range t s region (t.a.first_year + eighth j) (mod8 j) (links t s)

(* The share of a category in the total: the works of one column. *)
let (category_share_is @ total) (t : accepted) (s : side) (i : {i : int | 0 <= i && i < 10_000}) (x : {x : region | ((is_region t) s) i x})
    (c : {c : int | 0 <= c && c <= 7}) :
    {u : unit | match Vox_iarray.at x.shares c with
      | Some q -> if t.a.have = 0 then q = -1 else share (from (of_column c) x.cells 0) x.total q
      | None -> false} =
  opened t; Works_laws.width t; is_region_def t s i x; args_right_def t.a; within_def 0 1 t.a.have;
  years_def t; within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year;
  let q = Keyed.known (((is_category_share x.cells) (years t)) x.total) x.shares 8 c in
  item_def x.shares c; Vox_iarray.at_get x.shares c; is_category_share_def x.cells (years t) x.total c q;
  if t.a.have = 0 then () else begin
    over_years_def x.cells c 0; one_column x.cells c (years t) 0;
    Works.added_up_range x.cells (8 * years t) (fun j -> cell_range t s (i + 1) x.cells j);
    Works.over_years_range x.cells c (years t) (fun j -> cell_range t s (i + 1) x.cells j);
    share_means (over_years x.cells c (years t)) x.total q
  end

(* 1 below [least] works, 0 from there on, and missing without a layer. *)
let (low_is @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length t.watersheds}) :
    {u : unit | match Vox_iarray.at r.low i, Vox_iarray.at r.watershed_works i with
      | Some low, Some x -> if t.a.have = 0 then low = -1 else (low = 1 && x.total + 1 <= t.a.least) || (low = 0 && t.a.least <= x.total)
      | _ -> false} =
  opened t; is_results_def t r; let x = Iarray.Refined.get r.watershed_works i in let low = Iarray.Refined.get r.low i in
  Vox_iarray.at_get r.watershed_works i; Vox_iarray.at_get r.low i; watersheds_right_def t; within_def 1 10_000 (Iarray.length t.watersheds);
  Fill.every_at ((is_region t) Watersheds) r.watershed_works i 0 (Iarray.length t.watersheds); is_region_def t Watersheds i x;
  Fill.every_at ((is_low t.a.least) r.watershed_works) r.low i 0 (Iarray.length t.watersheds); is_low_def t.a.least r.watershed_works i low;
  args_right_def t.a; within_def 0 1 t.a.have; Works_laws.width t;
  if t.a.have = 0 then () else Works.added_up_range x.cells (8 * years t) (fun j -> cell_range t Watersheds (i + 1) x.cells j)

(* {1 For all results}  Each region of a side is one that these laws are about. *)
let (region_in @ total) (t : accepted) (r : {r : results | is_results t r}) :
    {u : unit | Iarray.length r.watershed_works = Iarray.length t.watersheds && Iarray.length r.village_works = Iarray.length t.villages
      && Fill.every ((is_region t) Watersheds) r.watershed_works 0 (Iarray.length t.watersheds)
      && Fill.every ((is_region t) Villages) r.village_works 0 (Iarray.length t.villages)
      && Iarray.length t.watersheds <= 10_000 && Iarray.length t.villages <= 10_000} =
  is_results_def t r; opened t; watersheds_right_def t; villages_right_def t; within_def 1 10_000 (Iarray.length t.watersheds)
