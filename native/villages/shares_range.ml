(* No share of accepted tables is above 10,000. *)
open Values
open Tables
open Figures
open Results
open People_laws

(* -1, or from 0 to 10,000. *)
let[@def] is_small (q : int) = -1 <= q && q <= 10_000

let (small @ total) (a : {a : int | a <= 400_000_000_000_000}) (b : int) (q : {q : int | is_share a b q && (a = -1 || b = -1 || (0 <= a && a <= b))}) : {u : unit | is_small q} =
  is_share_def a b q; is_small_def q; Shares.is_share_def Rounding.Down Shares.Per_ten_thousand a b (-1) q; Shares.full_def Shares.Per_ten_thousand;
  if 0 <= a && 0 < b then Shares.share_range Rounding.Down Shares.Per_ten_thousand a b (-1) q else ()

(* {1 Villages} *)

let (both_row @ total) (t : {t : tables | rows_right t}) (i : {i : int | 0 <= i && i < Iarray.length t.rows}) :
    {u : unit | ((row_count t) 0) i = -1 || ((row_count t) 2) i = -1 || ((row_count t) 3) i = -1 || ((row_count t) 2) i + ((row_count t) 3) i <= ((row_count t) 0) i} =
  rows_right_def t; let r = Iarray.Refined.get t.rows i in let n = Iarray.length t.villages in
  Fill.every_at (row_right n) t.rows i 0 (Iarray.length t.rows); row_right_def n i r; Vox_iarray.at_get t.rows i;
  row_count_def t 0 i; row_count_def t 2 i; row_count_def t 3 i

let rec (both_added @ total) (t : {t : tables | rows_right t}) (v : int) (n : {n : int | 0 <= n && n <= Iarray.length t.rows && n <= 100_000}) :
    {u : unit | 0 < By_key.sum (row_village t) ((row_gap t) 0) v n || 0 < By_key.sum (row_village t) ((row_gap t) 2) v n || 0 < By_key.sum (row_village t) ((row_gap t) 3) v n
      || By_key.sum (row_village t) ((row_known t) 2) v n + By_key.sum (row_village t) ((row_known t) 3) v n <= By_key.sum (row_village t) ((row_known t) 0) v n} =
  By_key.sum_def (row_village t) ((row_gap t) 0) v n; By_key.sum_def (row_village t) ((row_gap t) 2) v n; By_key.sum_def (row_village t) ((row_gap t) 3) v n;
  By_key.sum_def (row_village t) ((row_known t) 0) v n; By_key.sum_def (row_village t) ((row_known t) 2) v n; By_key.sum_def (row_village t) ((row_known t) 3) v n;
  Bounds.added_range t 2 v n; Bounds.added_range t 3 v n;
  if n = 0 then () else begin
    both_added t v (n - 1); let i = n - 1 in Bounds.added_range t 2 v i; Bounds.added_range t 3 v i; both_row t i;
    row_gap_def t 0 i; row_gap_def t 2 i; row_gap_def t 3 i; row_known_def t 0 i; row_known_def t 2 i; row_known_def t 3 i
  end
[@@decreases let n : int = n in n]

let (both_at @ total) (t : accepted) (v : {v : int | 1 <= v && v <= Iarray.length t.villages}) :
    {u : unit | both t v = -1 || (0 <= both t v && both t v <= count t 0 v)} =
  opened t; both_def t v; count_def t 0 v; count_def t 2 v; count_def t 3 v; rows_right_def t; args_right_def t.a; within_def 0 1 t.a.parts;
  Bounds.count_at t 2 v; Bounds.count_at t 3 v;
  if t.a.parts = 0 then begin
    fullest_def t v; Keyed.best_range true (row_village t) ((row_count t) 0) place v (Iarray.length t.rows);
    if fullest t v < 0 then () else both_row t (fullest t v)
  end else begin added_def t 0 v; added_def t 2 v; added_def t 3 v; both_added t v (Iarray.length t.rows) end

let (village_small @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.villages}) :
    {u : unit | (let v = Iarray.Refined.get r.villages i in
      is_small v.living.literate_share && is_small v.living.sc_share && is_small v.living.st_share && is_small v.both_share)} =
  opened t; is_results_def t r; let v = Iarray.Refined.get r.villages i in let f = v.living in let k = i + 1 in
  Fill.every_at (is_village t) r.villages i 0 (Iarray.length t.villages); is_village_def t i v; is_folk_def (count t 0 k) (count t 1 k) (count t 2 k) (count t 3 k) f;
  Bounds.count_at t 1 k; Bounds.count_at t 2 k; Bounds.count_at t 3 k; both_at t k;
  small f.literate f.people f.literate_share; small f.sc f.people f.sc_share; small f.st f.people f.st_share; small (both t k) (count t 0 k) v.both_share

(* {1 Watersheds} *)

module Exact = struct
  open Bigint
  let[@def] below (a : int) (c : int) (b : int) = of_int a * of_int b <= of_int c * of_int b
end

let (floor_grows @ total) (a : {a : int | 0 <= a && a <= 1_000_000_000}) (c : {c : int | a <= c && c <= 1_000_000_000}) (b : {b : int | 0 <= b && b <= 1_001_000_000}) (d : {d : int | 0 < d}) :
    {u : unit | floor a b d <= floor c b d} =
  Bounds.floor_is a b d; Bounds.floor_is c b d; Bounds.Exact.is_floor_def a b d (floor a b d); Bounds.Exact.is_floor_def c b d (floor c b d); Exact.below_def a c b;
  let _ : {u : unit | Exact.below a c b} = () in ()

let (carried_less @ total) (t : accepted) (c : {c : int | 0 <= c && c <= 3}) (i : {i : int | 0 <= i && i < Iarray.length t.overlaps}) :
    {u : unit | 0 <= ((carried t) c) i && ((carried t) c) i <= ((carried t) 0) i && ((carried t) 0) i <= 1_000_000_000} =
  opened t; Bounds.carried_at t c i; Bounds.carried_at t 0 i; Bounds.overlap_at t i; carried_def t c i; carried_def t 0 i;
  let v = overlap_village t i in let p = overlap_area t i in
  if takes_part t v then begin
    Bounds.taking_part t c v; Bounds.village_at t (v - 1); portion_def t c (overlap_watershed t i) v p; portion_def t 0 (overlap_watershed t i) v p;
    let s = item t.villages (v - 1) in
    larger_def s (overlapped t v);
    if t.a.carry = 0 then floor_grows (100 * count t c v) (100 * count t 0 v) p (larger s (overlapped t v)) else ()
  end else ()

let rec (sums_less @ total) (key : (int -> int) @ total stateless) (a : (int -> int) @ total stateless) (b : (int -> int) @ total stateless) (k : int)
    (n : {n : int | 0 <= n && n <= 1_000_000})
    (less : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= a i && a i <= b i && b i <= 1_000_000_000}) @ total) :
    {u : unit | 0 <= By_key.sum key a k n && By_key.sum key a k n <= By_key.sum key b k n && By_key.sum key b k n <= 1_000_000_000 * n} =
  By_key.sum_def key a k n; By_key.sum_def key b k n;
  if n = 0 then () else begin less (n - 1); sums_less key a b k (n - 1) (fun i -> less i) end
[@@decreases let n : int = n in n]

let (watershed_small @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.watersheds}) :
    {u : unit | (let f = (Iarray.Refined.get r.watersheds i).folk in is_small f.literate_share && is_small f.sc_share && is_small f.st_share)} =
  opened t; overlaps_right_def t; is_results_def t r; let w = Iarray.Refined.get r.watersheds i in let f = w.folk in let k = i + 1 in
  Fill.every_at (is_watershed t) r.watersheds i 0 (Iarray.length t.watersheds); is_watershed_def t i w;
  is_folk_def (people_of t 0 k) (people_of t 1 k) (people_of t 2 k) (people_of t 3 k) f;
  let (each @ total) (c : {c : int | 0 <= c && c <= 3}) : {u : unit | people_of t c k <= 10_000_000_000_000 && (people_of t c k = -1 || (0 <= people_of t c k && people_of t c k <= people_of t 0 k))} =
    people_of_def t c k; people_of_def t 0 k; Bounds.people_at t c k;
    sums_less (overlap_watershed t) ((carried t) c) ((carried t) 0) k (Iarray.length t.overlaps) (fun i -> carried_less t c i) in
  each 1; each 2; each 3; small f.literate f.people f.literate_share; small f.sc f.people f.sc_share; small f.st f.people f.st_share

let (overlap_small @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.overlap_shares}) :
    {u : unit | is_small (Iarray.Refined.get r.overlap_shares i)} =
  opened t; is_results_def t r; let q = Iarray.Refined.get r.overlap_shares i in
  Fill.every_at (is_overlap_share t) r.overlap_shares i 0 (Iarray.length t.overlaps); is_overlap_share_def t i q; Bounds.overlap_at t i;
  Bounds.watershed_at t (overlap_watershed t i - 1); small (overlap_area t i) (item t.watersheds (overlap_watershed t i - 1)) q

(* {1 Categories} *)

(* The works of one category are among all works. *)
let rec (category_in_all @ total) (cells : int iarray) (c : {c : int | 0 <= c && c <= 7}) (y : {y : int | 0 <= y && y <= 100 && 8 * y <= Iarray.length cells})
    (each : ((j : {j : int | 0 <= j && j < 8 * y}) -> {u : unit | 0 <= item cells j && item cells j <= 1_000_000}) @ total) :
    {u : unit | 0 <= over_years cells c y && over_years cells c y <= added_up cells (8 * y) && added_up cells (8 * y) <= 8_000_000 * y} =
  over_years_def cells c y; let n = 8 * y in
  added_up_def cells n;
  if y = 0 then () else begin
    added_up_def cells (n - 1); added_up_def cells (n - 2); added_up_def cells (n - 3); added_up_def cells (n - 4);
    added_up_def cells (n - 5); added_up_def cells (n - 6); added_up_def cells (n - 7);
    each (n - 1); each (n - 2); each (n - 3); each (n - 4); each (n - 5); each (n - 6); each (n - 7); each (n - 8);
    category_in_all cells c (y - 1) (fun j -> each j)
  end
[@@decreases let y : int = y in y]

let (category_small @ total) (t : accepted) (s : side) (i : {i : int | 0 <= i && i < 10_000}) (x : {x : region | ((is_region t) s) i x}) (c : {c : int | 0 <= c && c <= 7}) :
    {u : unit | match Vox_iarray.at x.shares c with Some q -> is_small q | None -> false} =
  opened t; Works_laws.width t; is_region_def t s i x; args_right_def t.a; within_def 0 1 t.a.have;
  years_def t; within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year;
  let q = Keyed.known (((is_category_share x.cells) (years t)) x.total) x.shares 8 c in
  item_def x.shares c; Vox_iarray.at_get x.shares c; is_category_share_def x.cells (years t) x.total c q; is_small_def q;
  if t.a.have = 0 then () else begin
    category_in_all x.cells c (years t) (fun j -> Works_meaning.cell_range t s (i + 1) x.cells j);
    small (over_years x.cells c (years t)) x.total q
  end
