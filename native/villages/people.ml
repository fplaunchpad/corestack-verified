(* The code for villages, overlaps and people. An array for all villages or all watersheds has the
   number of the region as its place; place 0 is nobody's. *)
open Values
open Tables
open Figures

let[@def] is_fullest : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v -> v = fullest t k
let[@def] is_count : tables @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun t c k v -> v = count t c k
let[@def] is_added : tables @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun t c k v -> v = added t c k

let (fullest_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) :
    {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (is_fullest t) r 0 (Iarray.length t.villages + 1)} =
  let n = Iarray.length t.rows in
  let keys = Columns.column room t Columns.Row_village n in
  let scores = Columns.column room t (Columns.Row_count 0) n in
  let names = Columns.column room t Columns.Place n in
  Keyed.bests_as (is_fullest t) true keys scores names (Keyed.space room (Iarray.length t.villages + 1)) (fun k v ->
    is_fullest_def t k v; fullest_def t k;
    Keyed.same_best true (item keys) (item scores) (item names) (row_village t) ((row_count t) 0) place k n (fun i ->
      Columns.at t Columns.Row_village keys i; Columns.at t (Columns.Row_count 0) scores i; Columns.at t Columns.Place names i))

let[@def] is_lines : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v ->
  v = By_key.count (row_village t) k (Iarray.length t.rows)
let[@def] is_gaps : tables @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun t c k v ->
  v = By_key.sum (row_village t) ((row_gap t) c) k (Iarray.length t.rows)
let[@def] is_known : tables @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun t c k v ->
  v = By_key.sum (row_village t) ((row_known t) c) k (Iarray.length t.rows)

let (added_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (c : int) :
    {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every ((is_added t) c) r 0 (Iarray.length t.villages + 1)} =
  let n = Iarray.length t.rows in
  let m = Iarray.length t.villages + 1 in
  let blank = Keyed.space room m in
  let keys = Columns.column room t Columns.Row_village n in
  let ones = Columns.column room t Columns.One n in
  let gap = Columns.column room t (Columns.Row_gap c) n in
  let known = Columns.column room t (Columns.Row_known c) n in
  let lines = By_key.sums_as (is_lines t) keys ones blank (fun k v ->
    is_lines_def t k v; By_key.count_def (row_village t) k n;
    By_key.same_sum (item keys) (item ones) (row_village t) By_key.one k n (fun i ->
      Columns.at t Columns.Row_village keys i; Columns.at t Columns.One ones i)) in
  let gaps = By_key.sums_as ((is_gaps t) c) keys gap blank (fun k v ->
    is_gaps_def t c k v;
    By_key.same_sum (item keys) (item gap) (row_village t) ((row_gap t) c) k n (fun i ->
      Columns.at t Columns.Row_village keys i; Columns.at t (Columns.Row_gap c) gap i)) in
  let sums = By_key.sums_as ((is_known t) c) keys known blank (fun k v ->
    is_known_def t c k v;
    By_key.same_sum (item keys) (item known) (row_village t) ((row_known t) c) k n (fun i ->
      Columns.at t Columns.Row_village keys i; Columns.at t (Columns.Row_known c) known i)) in
  Fill.tabulate ((is_added t) c) m (fun k ->
    let l = Keyed.known (is_lines t) lines m k in
    let g = Keyed.known ((is_gaps t) c) gaps m k in
    let s = Keyed.known ((is_known t) c) sums m k in
    let v = if l = 0 || 0 < g then -1 else s in
    ghost_ (is_lines_def t k l; is_gaps_def t c k g; is_known_def t c k s; added_def t c k; is_added_def t c k v); v) blank

(* The counts [c] of all villages. *)
let (count_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (c : int)
    (rows : {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && (t.a.parts <> 0 || Fill.every (is_fullest t) r 0 (Iarray.length t.villages + 1))}) :
    {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every ((is_count t) c) r 0 (Iarray.length t.villages + 1)} =
  let m = Iarray.length t.villages + 1 in
  if t.a.parts = 0 then
    Fill.tabulate ((is_count t) c) m (fun k ->
      let b = Keyed.known (is_fullest t) rows m k in
      let v = if b < 0 then -1 else ((row_count t) c) b in
      ghost_ (is_fullest_def t k b; count_def t c k; is_count_def t c k v); v) rows
  else begin
    let r = added_of t room c in
    ghost_ (By_key.turned ((is_added t) c) ((is_count t) c) r m 0 (fun k v -> is_added_def t c k v; is_count_def t c k v; count_def t c k));
    r
  end

(* {1 The checks that need sums} *)

let[@def] is_overlapped : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v -> v = overlapped t k

let (overlapped_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) :
    {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (is_overlapped t) r 0 (Iarray.length t.villages + 1)} =
  let n = Iarray.length t.overlaps in
  let keys = Columns.column room t Columns.Overlap_village n in
  let areas = Columns.column room t Columns.Overlap_area n in
  By_key.sums_as (is_overlapped t) keys areas (Keyed.space room (Iarray.length t.villages + 1)) (fun k v ->
    is_overlapped_def t k v; overlapped_def t k;
    By_key.same_sum (item keys) (item areas) (overlap_village t) (overlap_area t) k n (fun i ->
      Columns.at t Columns.Overlap_village keys i; Columns.at t Columns.Overlap_area areas i))

(* The numbers of an array, from place 1 on, against 10^7 and against the areas and a slack. *)
let[@def] small_after : int iarray @ immutable total -> (int -> int -> bool) @ total stateless = fun a i _ -> item a (i + 1) <= 10_000_000
let[@def] fits_after : int iarray @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun a slack i area -> item a (i + 1) <= area + slack

let (rows_are_right @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) : {b : bool | b = rows_right t} =
  ghost_ (rows_right_def t);
  Iarray.length t.rows <= 100_000
  && Fill.every (row_right (Iarray.length t.villages)) t.rows 0 (Iarray.length t.rows)
  && (t.a.parts = 0 || begin
    let a = added_of t room 0 in
    let m = Iarray.length t.villages in
    ghost_ (Keyed.same_every (small_after a) (people_fit t) t.villages m 0 (fun k v ->
      let x = Keyed.known ((is_added t) 0) a (m + 1) (k + 1) in
      small_after_def a k v; people_fit_def t k v; is_added_def t 0 (k + 1) x; item_def a (k + 1)));
    Fill.every (small_after a) t.villages 0 m
  end)

(* [a] holds the overlaps of each village. *)
let (overlaps_are_right @ total) (t : tables)
    (a : {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (is_overlapped t) r 0 (Iarray.length t.villages + 1)}) :
    {b : bool | b = overlaps_right t} =
  let m = Iarray.length t.villages in
  ghost_ (overlaps_right_def t;
    Keyed.same_every ((fits_after a) t.a.slack) (overlaps_fit t) t.villages m 0 (fun k v ->
      let x = Keyed.known (is_overlapped t) a (m + 1) (k + 1) in
      fits_after_def a t.a.slack k v; overlaps_fit_def t k v; is_overlapped_def t (k + 1) x; item_def a (k + 1)));
  Iarray.length t.overlaps <= 1_000_000
  && Fill.every (overlap_right t) t.overlaps 0 (Iarray.length t.overlaps)
  && Fill.every ((fits_after a) t.a.slack) t.villages 0 m
