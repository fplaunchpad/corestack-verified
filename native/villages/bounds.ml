(* How large the figures of accepted tables can be, so that nothing overflows and every part fits
   the shares of the library. *)
open Values
open Tables
open Figures

type size = By_key.size

(* {1 Quotients} *)

module Exact = struct
  open Bigint
  (* q <= a * b / d < q + 1 *)
  let[@def] is_floor (a : int) (b : int) (d : int) (q : int) =
    of_int q * of_int d <= of_int a * of_int b && of_int a * of_int b < of_int q * of_int d + of_int d
  (* q * d is at most a * b *)
  let[@def] part (q : int) (d : int) (a : int) (b : int) = of_int q * of_int d <= of_int a * of_int b
end

let (floor_is @ total) (a : {a : int | 0 <= a && a <= 1_000_000_000}) (b : {b : int | 0 <= b && b <= 1_001_000_000}) (d : {d : int | 0 < d}) :
    {u : unit | Exact.is_floor a b d (floor a b d) && 0 <= floor a b d && Exact.part (floor a b d) d a b} =
  Exact.is_floor_def a b d (floor a b d); Exact.part_def (floor a b d) d a b; floor_def a b d

let (floor_most @ total) (a : {a : int | 0 <= a && a <= 1_000_000_000}) (b : {b : int | 0 <= b && b <= 1_001_000_000}) (d : {d : int | 0 < d && b <= d}) :
    {u : unit | 0 <= floor a b d && floor a b d <= a} =
  floor_is a b d; Exact.is_floor_def a b d (floor a b d)

(* {1 What the checks say of one line} *)

let (watershed_at @ total) (t : {t : tables | watersheds_right t}) (i : {i : int | 0 <= i && i < Iarray.length t.watersheds}) :
    {u : unit | 1 <= item t.watersheds i && item t.watersheds i <= 1_000_000_000} =
  watersheds_right_def t; let v = Iarray.Refined.get t.watersheds i in
  Fill.every_at (area_right 1_000_000_000) t.watersheds i 0 (Iarray.length t.watersheds);
  area_right_def 1_000_000_000 i v; within_def 1 1_000_000_000 v; item_def t.watersheds i

let (village_at @ total) (t : {t : tables | villages_right t}) (i : {i : int | 0 <= i && i < Iarray.length t.villages}) :
    {u : unit | 1 <= item t.villages i && item t.villages i <= 1_000_000_000} =
  villages_right_def t; let v = Iarray.Refined.get t.villages i in
  Fill.every_at (area_right 1_000_000_000) t.villages i 0 (Iarray.length t.villages);
  area_right_def 1_000_000_000 i v; within_def 1 1_000_000_000 v; item_def t.villages i

let (row_at @ total) (t : {t : tables | rows_right t}) (i : {i : int | 0 <= i && i < Iarray.length t.rows}) (c : {c : int | 0 <= c && c <= 3}) :
    {u : unit | -1 <= ((row_count t) c) i && ((row_count t) c) i <= 10_000_000
      && (((row_count t) c) i = -1 || ((row_count t) 0) i = -1 || ((row_count t) c) i <= ((row_count t) 0) i)} =
  rows_right_def t; let r = Iarray.Refined.get t.rows i in
  let n = Iarray.length t.villages in
  Fill.every_at (row_right n) t.rows i 0 (Iarray.length t.rows);
  row_right_def n i r; Vox_iarray.at_get t.rows i; row_count_def t c i; row_count_def t 0 i;
  missing_or_def 0 10_000_000 r.r_people; missing_or_def 0 10_000_000 r.r_literate;
  missing_or_def 0 10_000_000 r.r_sc; missing_or_def 0 10_000_000 r.r_st;
  within_def 0 10_000_000 r.r_people; within_def 0 10_000_000 r.r_literate;
  within_def 0 10_000_000 r.r_sc; within_def 0 10_000_000 r.r_st;
  at_most_def r.r_literate r.r_people; at_most_def r.r_sc r.r_people; at_most_def r.r_st r.r_people

let (overlap_at @ total) (t : {t : tables | overlaps_right t}) (i : {i : int | 0 <= i && i < Iarray.length t.overlaps}) :
    {u : unit | 1 <= overlap_watershed t i && overlap_watershed t i <= Iarray.length t.watersheds
      && 1 <= overlap_village t i && overlap_village t i <= Iarray.length t.villages
      && 1 <= overlap_area t i && overlap_area t i <= item t.watersheds (overlap_watershed t i - 1)
      && overlap_area t i <= item t.villages (overlap_village t i - 1)
      && (i = 0 || overlap_watershed t (i - 1) < overlap_watershed t i
        || (overlap_watershed t (i - 1) = overlap_watershed t i && overlap_village t (i - 1) < overlap_village t i))} =
  overlaps_right_def t; let o = Iarray.Refined.get t.overlaps i in
  Fill.every_at (overlap_right t) t.overlaps i 0 (Iarray.length t.overlaps); overlap_right_def t i o;
  Vox_iarray.at_get t.overlaps i; overlap_watershed_def t i; overlap_village_def t i; overlap_area_def t i;
  within_def 1 (Iarray.length t.watersheds) o.o_watershed; within_def 1 (Iarray.length t.villages) o.o_village;
  before_def (overlap_watershed t (i - 1)) (overlap_village t (i - 1)) o.o_watershed o.o_village

let (overlapped_at @ total) (t : {t : tables | overlaps_right t}) (v : {v : int | 1 <= v && v <= Iarray.length t.villages}) :
    {u : unit | overlapped t v <= item t.villages (v - 1) + t.a.slack} =
  overlaps_right_def t; let area = Iarray.Refined.get t.villages (v - 1) in
  Fill.every_at (overlaps_fit t) t.villages (v - 1) 0 (Iarray.length t.villages); overlaps_fit_def t (v - 1) area; item_def t.villages (v - 1)

let (pair_at @ total) (l : pair iarray) (ones : int) (twos : int) (i : {i : int | pairs_right l ones twos && 0 <= i && i < Iarray.length l}) :
    {u : unit | Iarray.length l <= 1_000_000 && 1 <= pair_one l i && pair_one l i <= ones && 1 <= pair_two l i && pair_two l i <= twos
      && (i = 0 || pair_one l (i - 1) < pair_one l i || (pair_one l (i - 1) = pair_one l i && pair_two l (i - 1) < pair_two l i))} =
  pairs_right_def l ones twos; let p = Iarray.Refined.get l i in
  Fill.every_at (((pair_right l) ones) twos) l i 0 (Iarray.length l); pair_right_def l ones twos i p;
  Vox_iarray.at_get l i; pair_one_def l i; pair_two_def l i; within_def 1 ones p.one; within_def 1 twos p.two;
  before_def (pair_one l (i - 1)) (pair_two l (i - 1)) p.one p.two

let (work_at @ total) (t : {t : tables | works_right t}) (i : {i : int | 0 <= i && i < Iarray.length t.works}) :
    {u : unit | 0 <= work_watershed t i && work_watershed t i <= Iarray.length t.watersheds && 0 <= work_category t i && work_category t i <= 7} =
  works_right_def t; let w = Iarray.Refined.get t.works i in
  Fill.every_at (work_right (Iarray.length t.watersheds)) t.works i 0 (Iarray.length t.works);
  work_right_def (Iarray.length t.watersheds) i w;
  Vox_iarray.at_get t.works i; work_watershed_def t i; work_category_def t i;
  within_def 0 (Iarray.length t.watersheds) w.w_watershed; within_def 0 7 w.w_category

(* {1 Sums} *)

(* Values from 0 to [10^9]. *)
let rec (sum_range @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (k : int)
    (n : {n : int | 0 <= n && n <= 1_000_000})
    (fact : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= value i && value i <= 1_000_000_000}) @ total) :
    {u : unit | 0 <= By_key.sum key value k n && By_key.sum key value k n <= 1_000_000_000 * n} =
  By_key.sum_def key value k n;
  if n = 0 then () else begin fact (n - 1); sum_range key value k (n - 1) (fun i -> fact i) end
[@@decreases let n : int = n in n]

(* In strict order a watershed meets each village once, so the lines of one watershed are at most
   as many as there are villages. *)
let rec (once_each @ total) (one : (int -> int) @ total stateless) (two : (int -> int) @ total stateless) (value : (int -> int) @ total stateless)
    (k : int) (n : {n : int | 0 <= n && n <= 1_000_000})
    (fact : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 0 <= value i && value i <= 1_000_000_000 && 1 <= two i && two i <= 10_000
      && (i = 0 || one (i - 1) < one i || (one (i - 1) = one i && two (i - 1) < two i))}) @ total) :
    {u : unit | 0 <= By_key.sum one value k n && By_key.sum one value k n <= 10_000_000_000_000
      && (n = 0 || one (n - 1) > k || (one (n - 1) = k && By_key.sum one value k n <= 1_000_000_000 * two (n - 1))
        || By_key.sum one value k n = 0)} =
  By_key.sum_def one value k n;
  if n = 0 then () else begin
    fact (n - 1); once_each one two value k (n - 1) (fun i -> fact i);
    if n = 1 then By_key.sum_def one value k 0 else fact (n - 2)
  end
[@@decreases let n : int = n in n]

(* {1 Counts of a village} *)

let rec (added_range @ total) (t : {t : tables | rows_right t}) (c : {c : int | 0 <= c && c <= 3}) (v : int) (n : {n : int | 0 <= n && n <= Iarray.length t.rows && n <= 100_000}) :
    {u : unit | 0 <= By_key.sum (row_village t) ((row_gap t) c) v n && By_key.sum (row_village t) ((row_gap t) c) v n <= n
      && 0 <= By_key.sum (row_village t) ((row_known t) c) v n && By_key.sum (row_village t) ((row_known t) c) v n <= 10_000_000 * n
      && 0 <= By_key.sum (row_village t) ((row_gap t) 0) v n && By_key.sum (row_village t) ((row_gap t) 0) v n <= n
      && 0 <= By_key.sum (row_village t) ((row_known t) 0) v n && By_key.sum (row_village t) ((row_known t) 0) v n <= 10_000_000 * n
      && (0 < By_key.sum (row_village t) ((row_gap t) c) v n || 0 < By_key.sum (row_village t) ((row_gap t) 0) v n
        || By_key.sum (row_village t) ((row_known t) c) v n <= By_key.sum (row_village t) ((row_known t) 0) v n)} =
  By_key.sum_def (row_village t) ((row_gap t) c) v n; By_key.sum_def (row_village t) ((row_known t) c) v n;
  By_key.sum_def (row_village t) ((row_gap t) 0) v n; By_key.sum_def (row_village t) ((row_known t) 0) v n;
  if n = 0 then () else begin
    row_at t (n - 1) c; row_at t (n - 1) 0; row_gap_def t c (n - 1); row_known_def t c (n - 1); row_gap_def t 0 (n - 1); row_known_def t 0 (n - 1);
    added_range t c v (n - 1)
  end
[@@decreases let n : int = n in n]

(* A count is -1 or up to 10^12, and up to the people when both are known. The people are at most
   10^7. *)
let (count_at @ total) (t : {t : tables | rows_right t && args_right t.a}) (c : {c : int | 0 <= c && c <= 3}) (v : {v : int | 1 <= v && v <= Iarray.length t.villages}) :
    {u : unit | -1 <= count t c v && count t c v <= 1_000_000_000_000 && -1 <= count t 0 v && count t 0 v <= 10_000_000
      && (count t c v = -1 || count t 0 v = -1 || count t c v <= count t 0 v)} =
  rows_right_def t; args_right_def t.a; within_def 0 1 t.a.parts; count_def t c v; count_def t 0 v; let n = Iarray.length t.rows in
  if t.a.parts = 0 then begin
    fullest_def t v; Keyed.best_range true (row_village t) ((row_count t) 0) place v n;
    if fullest t v < 0 then () else begin row_at t (fullest t v) c; row_at t (fullest t v) 0 end
  end else begin
    let area = Iarray.Refined.get t.villages (v - 1) in
    Fill.every_at (people_fit t) t.villages (v - 1) 0 (Iarray.length t.villages); people_fit_def t (v - 1) area;
    added_def t c v; added_def t 0 v; added_range t c v n
  end

let (taking_part @ total) (t : {t : tables | rows_right t && args_right t.a}) (c : {c : int | 0 <= c && c <= 3})
    (v : {v : int | 1 <= v && v <= Iarray.length t.villages && takes_part t v}) :
    {u : unit | 0 <= count t c v && count t c v <= count t 0 v && count t 0 v <= 10_000_000} =
  takes_part_def t v; count_at t c v

(* {1 People that are carried} *)

let[@def] fine (t : tables) = args_right t.a && watersheds_right t && villages_right t && rows_right t && overlaps_right t

let (carried_at @ total) (t : {t : tables | fine t}) (c : {c : int | 0 <= c && c <= 3}) (i : {i : int | 0 <= i && i < Iarray.length t.overlaps}) :
    {u : unit | 0 <= ((carried t) c) i && ((carried t) c) i <= 1_000_000_000} =
  fine_def t; overlap_at t i; carried_def t c i;
  let v = overlap_village t i in let p = overlap_area t i in
  if takes_part t v then begin
    taking_part t c v; village_at t (v - 1); portion_def t c (overlap_watershed t i) v p;
    let s = item t.villages (v - 1) in
    larger_def s (overlapped t v);
    if t.a.carry = 0 then floor_most (100 * count t c v) p (larger s (overlapped t v)) else ()
  end else ()

let (people_at @ total) (t : {t : tables | fine t}) (c : {c : int | 0 <= c && c <= 3}) (w : int) :
    {u : unit | -1 <= people_of t c w && people_of t c w <= 10_000_000_000_000
      && 0 <= By_key.sum (overlap_watershed t) ((carried t) c) w (Iarray.length t.overlaps)} =
  fine_def t; people_of_def t c w; overlaps_right_def t; villages_right_def t;
  once_each (overlap_watershed t) (overlap_village t) ((carried t) c) w (Iarray.length t.overlaps) (fun i -> carried_at t c i; overlap_at t i)

let (covered_at @ total) (t : {t : tables | fine t}) (w : int) :
    {u : unit | 0 <= covered t w && covered t w <= 10_000_000_000_000} =
  fine_def t; covered_def t w; overlaps_right_def t; villages_right_def t;
  once_each (overlap_watershed t) (overlap_village t) (overlap_area t) w (Iarray.length t.overlaps) (fun i -> overlap_at t i; village_at t (overlap_village t i - 1))

(* {1 Points and bodies} *)

(* An area from the capacity is the exact quotient, and at most 10^15. *)
let (capacity_at @ total) (p : {p : census_point | point_right 0 p}) (unit : {u : int | 1 <= u && u <= 1_000}) :
    {u : unit | -1 <= from_capacity p unit && from_capacity p unit <= 1_000_000_000_000_000
      && (from_capacity p unit = -1 || Exact.is_floor p.capacity (unit * 1_000) p.depth (from_capacity p unit))} =
  point_right_def 0 p; missing_or_def 0 1_000_000_000 p.capacity; within_def 0 1_000_000_000 p.capacity; from_capacity_def p unit;
  if 1 <= p.capacity && 1 <= p.depth then begin
    floor_is p.capacity (unit * 1_000) p.depth;
    Exact.is_floor_def p.capacity (unit * 1_000) p.depth (floor p.capacity (unit * 1_000) p.depth)
  end else ()

let (area_at @ total) (t : {t : tables | args_right t.a && census_right t}) (i : {i : int | 0 <= i && i < Iarray.length t.points}) :
    {u : unit | -1 <= point_area t i && point_area t i <= 1_000_000_000_000_000} =
  args_right_def t.a; within_def 1 1_000 t.a.unit; census_right_def t;
  let p = Iarray.Refined.get t.points i in
  Fill.every_at point_right t.points i 0 (Iarray.length t.points); Vox_iarray.at_get t.points i;
  point_right_def i p; point_right_def 0 p; missing_or_def 0 10_000_000_000 p.spread; within_def 0 10_000_000_000 p.spread;
  capacity_at p t.a.unit; point_area_def t i

let (body_at @ total) (t : {t : tables | bodies_right t}) (i : {i : int | 0 <= i && i < Iarray.length t.bodies}) :
    {u : unit | 1 <= item t.bodies i && item t.bodies i <= 10_000_000_000} =
  bodies_right_def t; let b = Iarray.Refined.get t.bodies i in
  Fill.every_at (area_right 10_000_000_000) t.bodies i 0 (Iarray.length t.bodies); item_def t.bodies i;
  area_right_def 10_000_000_000 i b; within_def 1 10_000_000_000 b

(* The difference of a body and a point is less than 4 * 10^18, unless it stands for no area. *)
let (difference_at @ total) (t : {t : tables | args_right t.a && bodies_right t && census_right t})
    (i : {i : int | 0 <= i && i < Iarray.length t.points}) (body : {b : int | 1 <= b && b <= Iarray.length t.bodies}) :
    {u : unit | 0 <= difference t i body
      && (if point_area t i = -1 && t.a.noarea = 1 then difference t i body = 4_000_000_000_000_000_000 else difference t i body < 4_000_000_000_000_000_000)} =
  area_at t i; body_at t (body - 1); difference_def t i body;
  let b = item t.bodies (body - 1) in let a = point_area t i in
  apart_def b 0; apart_def b a
