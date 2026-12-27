(* What is refused, said once more on the lines of the tables, without a check of [Tables]. The
   laws hold in both directions: an input that passes the eight checks of this file is accepted,
   and a refusal has the number of the first of them that fails. *)
open Tables
open Results
open Again
open People_meaning

(* {1 The checks} *)

let[@def] plain_args (a : args) =
  0 <= a.slack && a.slack <= 1_000_000 && (a.parts = 0 || a.parts = 1) && (a.carry = 0 || a.carry = 1 || a.carry = 2)
  && 1900 <= a.first_year && a.first_year <= a.last_year && a.last_year <= 2200 && a.last_year < a.first_year + 100
  && (a.unknown = 0 || a.unknown = 1 || a.unknown = 2) && (a.shared = 0 || a.shared = 1) && (a.have = 0 || a.have = 1)
  && 0 <= a.least && a.least <= 1_000_000 && 1 <= a.unit && a.unit <= 1_000 && (a.noarea = 0 || a.noarea = 1) && (a.keep = 0 || a.keep = 1)

let[@def] plain_area : int -> (int -> int -> bool) @ total stateless = fun most _ v -> 0 < v && v <= most

(* -1, or from 0 to [most]. *)
let[@def] known_up_to (most : int) (x : int) = -1 <= x && x <= most

let[@def] plain_row : int -> (int -> village_row -> bool) @ total stateless = fun villages _ r ->
  0 <= r.r_village && r.r_village <= villages
  && known_up_to 10_000_000 r.r_people && known_up_to 10_000_000 r.r_literate && known_up_to 10_000_000 r.r_sc && known_up_to 10_000_000 r.r_st
  && (r.r_people = -1
    || (r.r_literate <= r.r_people && r.r_sc <= r.r_people && r.r_st <= r.r_people
      && (if r.r_sc <> -1 && r.r_st <> -1 then r.r_sc + r.r_st <= r.r_people else true)))

(* The people of a village add up to at most 10^7, or are missing in a row. *)
let[@def] plain_people : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i _ ->
  0 < from ((missing_in (i + 1)) 0) t.rows 0 || from ((part_in (i + 1)) 0) t.rows 0 <= 10_000_000

let[@def] plain_overlap : tables @ immutable total -> (int -> overlap -> bool) @ total stateless = fun t i o ->
  0 < o.o_area
  && (match Vox_iarray.at t.watersheds (o.o_watershed - 1) with Some area -> o.o_area <= area | None -> false)
  && (match Vox_iarray.at t.villages (o.o_village - 1) with Some area -> o.o_area <= area | None -> false)
  && (match Vox_iarray.at t.overlaps (i - 1) with
    | Some p -> p.o_watershed < o.o_watershed || (p.o_watershed = o.o_watershed && p.o_village < o.o_village)
    | None -> true)

let[@def] plain_sum : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i area ->
  from (area_of_village (i + 1)) t.overlaps 0 <= area + t.a.slack

let[@def] plain_pair : pair iarray @ immutable total -> (int -> (int -> (int -> pair -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun l ones twos i p ->
  0 < p.one && p.one <= ones && 0 < p.two && p.two <= twos
  && (match Vox_iarray.at l (i - 1) with Some q -> q.one < p.one || (q.one = p.one && q.two < p.two) | None -> true)

let[@def] plain_pairs (l : pair iarray) (ones : int) (twos : int) =
  Iarray.length l <= 1_000_000 && Fill.every (((plain_pair l) ones) twos) l 0 (Iarray.length l)

let[@def] plain_work : int -> (int -> work -> bool) @ total stateless = fun watersheds _ w ->
  0 <= w.w_watershed && w.w_watershed <= watersheds && (w.w_year = -1 || (1900 <= w.w_year && w.w_year <= 2200)) && 0 <= w.w_category && w.w_category <= 7

let[@def] plain_point (_ : int) (p : census_point) =
  known_up_to 10_000_000_000 p.spread && known_up_to 1_000_000_000 p.capacity && known_up_to 1_000_000 p.depth

(* The check with the number [k]. *)
let[@def] passes (t : tables) (k : int) =
  match k with
  | 1 -> plain_args t.a
  | 2 -> 0 < Iarray.length t.watersheds && Iarray.length t.watersheds <= 10_000 && Fill.every (plain_area 1_000_000_000) t.watersheds 0 (Iarray.length t.watersheds)
  | 3 -> Iarray.length t.villages <= 10_000 && Fill.every (plain_area 1_000_000_000) t.villages 0 (Iarray.length t.villages)
  | 4 -> Iarray.length t.rows <= 100_000 && Fill.every (plain_row (Iarray.length t.villages)) t.rows 0 (Iarray.length t.rows)
    && (if t.a.parts = 1 then Fill.every (plain_people t) t.villages 0 (Iarray.length t.villages) else true)
  | 5 -> Iarray.length t.overlaps <= 1_000_000 && Fill.every (plain_overlap t) t.overlaps 0 (Iarray.length t.overlaps)
    && Fill.every (plain_sum t) t.villages 0 (Iarray.length t.villages)
  | 6 -> Iarray.length t.works <= 1_000_000 && Fill.every (plain_work (Iarray.length t.watersheds)) t.works 0 (Iarray.length t.works)
    && plain_pairs t.work_villages (Iarray.length t.works) (Iarray.length t.villages) && (if t.a.have = 0 then Iarray.length t.works = 0 else true)
  | 7 -> Iarray.length t.bodies <= 100_000 && Fill.every (plain_area 10_000_000_000) t.bodies 0 (Iarray.length t.bodies)
    && plain_pairs t.body_watersheds (Iarray.length t.bodies) (Iarray.length t.watersheds)
    && plain_pairs t.body_villages (Iarray.length t.bodies) (Iarray.length t.villages)
  | _ -> Iarray.length t.points <= 100_000 && Fill.every plain_point t.points 0 (Iarray.length t.points)
    && plain_pairs t.near (Iarray.length t.points) (Iarray.length t.bodies)

(* {1 They are the checks of the contract} *)

let rec (same_lines @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total stateless -> (ok' : (int -> 'a -> bool)) @ total stateless ->
    (a : 'a iarray) @ immutable total -> (i : {i : int | 0 <= i && i <= Iarray.length a}) ->
    (same : ((j : {j : int | 0 <= j && j < Iarray.length a}) -> {u : unit | match Vox_iarray.at a j with Some x -> ok j x = ok' j x | None -> false})) @ total ->
    {u : unit | Fill.every ok a i (Iarray.length a) = Fill.every ok' a i (Iarray.length a)} =
  fun ok ok' a i same ->
  Fill.every_def ok a i (Iarray.length a); Fill.every_def ok' a i (Iarray.length a);
  if i < Iarray.length a then begin same i; same_lines ok ok' a (i + 1) (fun j -> same j) end else ()
[@@decreases let i : int = i in let n : int = Iarray.length a in n - i]

let (args_same @ total) (a : args) : {u : unit | args_right a = plain_args a} =
  args_right_def a; plain_args_def a; within_def 0 1_000_000 a.slack; within_def 0 1 a.parts; within_def 0 2 a.carry;
  within_def 1900 2200 a.first_year; within_def 1900 2200 a.last_year; within_def 0 2 a.unknown; within_def 0 1 a.shared; within_def 0 1 a.have;
  within_def 0 1_000_000 a.least; within_def 1 1_000 a.unit; within_def 0 1 a.noarea; within_def 0 1 a.keep

let (areas_same @ total) (most : int) (l : int iarray) : {u : unit | Fill.every (area_right most) l 0 (Iarray.length l) = Fill.every (plain_area most) l 0 (Iarray.length l)} =
  same_lines (area_right most) (plain_area most) l 0 (fun j ->
    Vox_iarray.at_get l j; let v = Iarray.Refined.get l j in area_right_def most j v; within_def 1 most v; plain_area_def most j v)

let (known_same @ total) (most : {m : int | 0 <= m}) (x : int) : {u : unit | missing_or 0 most x = known_up_to most x} =
  missing_or_def 0 most x; within_def 0 most x; known_up_to_def most x

(* A village without rows has nothing missing and no people in them. *)
let rec (no_rows @ total) (t : tables) (v : int) (i : {i : int | 0 <= i && i <= Iarray.length t.rows}) :
    {u : unit | 0 <= from (row_of v) t.rows i && (from (row_of v) t.rows i <> 0 || (from ((missing_in v) 0) t.rows i = 0 && from ((part_in v) 0) t.rows i = 0))
      && from (row_of v) t.rows i <= Iarray.length t.rows - i} =
  from_def (row_of v) t.rows i; from_def ((missing_in v) 0) t.rows i; from_def ((part_in v) 0) t.rows i;
  if i < Iarray.length t.rows then begin
    row_line t i 0; let r = Iarray.Refined.get t.rows i in row_of_def v i r; missing_in_def v 0 i r; part_in_def v 0 i r; no_rows t v (i + 1)
  end else ()
[@@decreases let i : int = i in let n : int = Iarray.length t.rows in n - i]

let (rows_same @ total) (t : {t : tables | plain_args t.a}) : {u : unit | rows_right t = passes t 4} =
  rows_right_def t; passes_def t 4; plain_args_def t.a; let n = Iarray.length t.villages in
  same_lines (row_right n) (plain_row n) t.rows 0 (fun j ->
    Vox_iarray.at_get t.rows j; let r = Iarray.Refined.get t.rows j in
    row_right_def n j r; plain_row_def n j r; within_def 0 n r.r_village;
    known_same 10_000_000 r.r_people; known_same 10_000_000 r.r_literate; known_same 10_000_000 r.r_sc; known_same 10_000_000 r.r_st;
    known_up_to_def 10_000_000 r.r_people; known_up_to_def 10_000_000 r.r_literate; known_up_to_def 10_000_000 r.r_sc; known_up_to_def 10_000_000 r.r_st;
    at_most_def r.r_literate r.r_people; at_most_def r.r_sc r.r_people; at_most_def r.r_st r.r_people);
  same_lines (people_fit t) (plain_people t) t.villages 0 (fun j ->
    Vox_iarray.at_get t.villages j; let v = Iarray.Refined.get t.villages j in
    people_fit_def t j v; plain_people_def t j v; added_is t 0 (j + 1);
    if from (row_of (j + 1)) t.rows 0 = 0 then no_rows t (j + 1) 0 else ())

let (reads @ total) (a : int iarray) (i : int) :
    {u : unit | match Vox_iarray.at a i with Some v -> 0 <= i && i < Iarray.length a && Values.item a i = v | None -> i < 0 || Iarray.length a <= i} =
  Values.item_def a i; if 0 <= i && i < Iarray.length a then Vox_iarray.at_get a i else Vox_iarray.at_outside a i

let (overlaps_same @ total) (t : tables) : {u : unit | overlaps_right t = passes t 5} =
  overlaps_right_def t; passes_def t 5;
  same_lines (overlap_right t) (plain_overlap t) t.overlaps 0 (fun j ->
    line t j; let o = Iarray.Refined.get t.overlaps j in
    overlap_right_def t j o; plain_overlap_def t j o; within_def 1 (Iarray.length t.watersheds) o.o_watershed; within_def 1 (Iarray.length t.villages) o.o_village;
    reads t.watersheds (o.o_watershed - 1); reads t.villages (o.o_village - 1);
    if j = 0 then Vox_iarray.at_outside t.overlaps (j - 1)
    else begin line t (j - 1); before_def (overlap_watershed t (j - 1)) (overlap_village t (j - 1)) o.o_watershed o.o_village end);
  same_lines (overlaps_fit t) (plain_sum t) t.villages 0 (fun j ->
    Vox_iarray.at_get t.villages j; let v = Iarray.Refined.get t.villages j in overlaps_fit_def t j v; plain_sum_def t j v; overlapped_is t (j + 1))

let (pairs_same @ total) (l : pair iarray) (ones : int) (twos : int) : {u : unit | pairs_right l ones twos = plain_pairs l ones twos} =
  pairs_right_def l ones twos; plain_pairs_def l ones twos;
  same_lines (((pair_right l) ones) twos) (((plain_pair l) ones) twos) l 0 (fun j ->
    Works_meaning.pair_line l j; let p = Iarray.Refined.get l j in
    pair_right_def l ones twos j p; plain_pair_def l ones twos j p; within_def 1 ones p.one; within_def 1 twos p.two;
    if j = 0 then Vox_iarray.at_outside l (j - 1)
    else begin Works_meaning.pair_line l (j - 1); before_def (pair_one l (j - 1)) (pair_two l (j - 1)) p.one p.two end)

let (works_same @ total) (t : {t : tables | plain_args t.a}) : {u : unit | works_right t = passes t 6} =
  works_right_def t; passes_def t 6; plain_args_def t.a; let n = Iarray.length t.watersheds in
  same_lines (work_right n) (plain_work n) t.works 0 (fun j ->
    Vox_iarray.at_get t.works j; let w = Iarray.Refined.get t.works j in
    work_right_def n j w; plain_work_def n j w; within_def 0 n w.w_watershed; missing_or_def 1900 2200 w.w_year; within_def 1900 2200 w.w_year; within_def 0 7 w.w_category);
  pairs_same t.work_villages (Iarray.length t.works) (Iarray.length t.villages)

let (census_same @ total) (t : tables) : {u : unit | census_right t = passes t 8} =
  census_right_def t; passes_def t 8;
  same_lines point_right plain_point t.points 0 (fun j ->
    Vox_iarray.at_get t.points j; let p = Iarray.Refined.get t.points j in
    point_right_def j p; plain_point_def j p; known_same 10_000_000_000 p.spread; known_same 1_000_000_000 p.capacity; known_same 1_000_000 p.depth);
  pairs_same t.near (Iarray.length t.points) (Iarray.length t.bodies)

let (status_is @ total) (t : tables) :
    {u : unit | (match status t with
      | 0 -> passes t 1 && passes t 2 && passes t 3 && passes t 4 && passes t 5 && passes t 6 && passes t 7 && passes t 8
      | 1 -> not (passes t 1)
      | 2 -> passes t 1 && not (passes t 2)
      | 3 -> passes t 1 && passes t 2 && not (passes t 3)
      | 4 -> passes t 1 && passes t 2 && passes t 3 && not (passes t 4)
      | 5 -> passes t 1 && passes t 2 && passes t 3 && passes t 4 && not (passes t 5)
      | 6 -> passes t 1 && passes t 2 && passes t 3 && passes t 4 && passes t 5 && not (passes t 6)
      | 7 -> passes t 1 && passes t 2 && passes t 3 && passes t 4 && passes t 5 && passes t 6 && not (passes t 7)
      | 8 -> passes t 1 && passes t 2 && passes t 3 && passes t 4 && passes t 5 && passes t 6 && passes t 7 && not (passes t 8)
      | _ -> false)} =
  status_def t; args_same t.a; passes_def t 1;
  if not (plain_args t.a) then () else begin
    watersheds_right_def t; within_def 1 10_000 (Iarray.length t.watersheds); areas_same 1_000_000_000 t.watersheds; passes_def t 2;
    villages_right_def t; areas_same 1_000_000_000 t.villages; passes_def t 3;
    rows_same t; overlaps_same t; works_same t;
    bodies_right_def t; areas_same 10_000_000_000 t.bodies; pairs_same t.body_watersheds (Iarray.length t.bodies) (Iarray.length t.watersheds);
    pairs_same t.body_villages (Iarray.length t.bodies) (Iarray.length t.villages); passes_def t 7;
    census_same t
  end

(* {1 What the caller learns from an outcome} *)

(* A refusal: the check with its number fails and those before it pass. *)
let (refused @ total) (t : tables) (s : {s : int | is_outcome t (Refused s)}) (k : {k : int | 1 <= k && k <= s}) :
    {u : unit | 1 <= s && s <= 8 && passes t k = (k < s)} =
  is_outcome_def t (Refused s); status_is t

(* An input that passes is not refused, and gets the results. *)
let (never_refused @ total) (t : {t : tables | passes t 1 && passes t 2 && passes t 3 && passes t 4 && passes t 5 && passes t 6 && passes t 7 && passes t 8})
    (o : {o : outcome | is_outcome t o}) : {u : unit | match o with Accepted r -> is_results t r | Refused _ -> false} =
  is_outcome_def t o; status_is t

(* And one that gets results passes. *)
let (results_mean @ total) (t : tables) (r : {r : results | is_outcome t (Accepted r)}) :
    {u : unit | status t = 0 && is_results t r && passes t 1 && passes t 2 && passes t 3 && passes t 4 && passes t 5 && passes t 6 && passes t 7 && passes t 8} =
  is_outcome_def t (Accepted r); status_is t
