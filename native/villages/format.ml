(* The numbers of the input and of the output, and what they stand for.

   The input is an array of numbers, its words: 12 arguments, then 11 tables, each its length and
   then its lines. The output is a list of lines of numbers: the status, and when it is 0 one line
   for each name in the README, in the order given there. The characters of a number and the names
   of the lines are not part of this. *)
open Values
open Tables
open Results

type words = int iarray

(* {1 Where the tables stand}  The tables have the numbers 0 to 10, in the order of [Tables.tables]. *)

(* How many numbers a line of a table has. *)
let[@def] width (table : int) =
  match table with 0 | 1 | 6 -> 1 | 2 -> 5 | 3 | 4 | 9 -> 3 | _ -> 2

let[@def] times (width : int) (n : int) = match width with 1 -> n | 2 -> 2 * n | 3 -> 3 * n | _ -> 5 * n

(* The place after a table that begins at [k], or -1 when the words are too few or its length is
   below 0. *)
let[@def] table_end (w : words) (width : int) (k : int) =
  if 0 <= k && k < Iarray.length w && 0 <= item w k && item w k < Iarray.length w - k && times width (item w k) < Iarray.length w - k
  then k + 1 + times width (item w k) else -1

(* The place of the length of a table. For 11 it is the place after the last table. *)
let[@def] rec start (w : words) (table : int) =
  if table <= 0 then 12 else table_end w (width (table - 1)) (start w (table - 1))
[@@decreases let table : int = table in if 0 < table then table else 0]

(* The words are the arguments and the tables, and nothing after them. *)
let[@def] well_formed (w : words) = start w 11 = Iarray.length w

(* {1 What they stand for} *)

let[@def] args_are (w : words) (a : args) =
  a.slack = item w 0 && a.parts = item w 1 && a.carry = item w 2 && a.first_year = item w 3 && a.last_year = item w 4
  && a.unknown = item w 5 && a.shared = item w 6 && a.have = item w 7 && a.least = item w 8 && a.unit = item w 9
  && a.noarea = item w 10 && a.keep = item w 11

(* Line [i] of a table with its length at [k]. *)
let[@def] number_is : words @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun w k i v ->
  v = item w (k + 1 + i)
let[@def] row_is : words @ immutable total -> (int -> (int -> village_row -> bool) @ total stateless) @ total stateless = fun w k i r ->
  let j : int = k + 1 + 5 * i in
  r.r_village = item w j && r.r_people = item w (j + 1) && r.r_literate = item w (j + 2) && r.r_sc = item w (j + 3) && r.r_st = item w (j + 4)
let[@def] overlap_is : words @ immutable total -> (int -> (int -> overlap -> bool) @ total stateless) @ total stateless = fun w k i o ->
  let j : int = k + 1 + 3 * i in o.o_watershed = item w j && o.o_village = item w (j + 1) && o.o_area = item w (j + 2)
let[@def] work_is : words @ immutable total -> (int -> (int -> work -> bool) @ total stateless) @ total stateless = fun w k i o ->
  let j : int = k + 1 + 3 * i in o.w_watershed = item w j && o.w_year = item w (j + 1) && o.w_category = item w (j + 2)
let[@def] pair_is : words @ immutable total -> (int -> (int -> pair -> bool) @ total stateless) @ total stateless = fun w k i p ->
  let j : int = k + 1 + 2 * i in p.one = item w j && p.two = item w (j + 1)
let[@def] point_is : words @ immutable total -> (int -> (int -> census_point -> bool) @ total stateless) @ total stateless = fun w k i p ->
  let j : int = k + 1 + 3 * i in p.spread = item w j && p.capacity = item w (j + 1) && p.depth = item w (j + 2)

let[@def] numbers_are (w : words) (k : int) (a : int iarray) = Iarray.length a = item w k && Fill.every ((number_is w) k) a 0 (Iarray.length a)
let[@def] pairs_are (w : words) (k : int) (a : pair iarray) = Iarray.length a = item w k && Fill.every ((pair_is w) k) a 0 (Iarray.length a)

let[@def] is_tables (w : words) (t : tables) =
  args_are w t.a
  && numbers_are w (start w 0) t.watersheds
  && numbers_are w (start w 1) t.villages
  && Iarray.length t.rows = item w (start w 2) && Fill.every ((row_is w) (start w 2)) t.rows 0 (Iarray.length t.rows)
  && Iarray.length t.overlaps = item w (start w 3) && Fill.every ((overlap_is w) (start w 3)) t.overlaps 0 (Iarray.length t.overlaps)
  && Iarray.length t.works = item w (start w 4) && Fill.every ((work_is w) (start w 4)) t.works 0 (Iarray.length t.works)
  && pairs_are w (start w 5) t.work_villages
  && numbers_are w (start w 6) t.bodies
  && pairs_are w (start w 7) t.body_watersheds
  && pairs_are w (start w 8) t.body_villages
  && Iarray.length t.points = item w (start w 9) && Fill.every ((point_is w) (start w 9)) t.points 0 (Iarray.length t.points)
  && pairs_are w (start w 10) t.near

(* {1 The lines of the output} *)

let[@def] of_watershed (line : int) (w : watershed) =
  match line with
  | 1 -> w.main | 2 -> w.opened | 3 -> w.doubled
  | 4 -> w.folk.people | 5 -> w.folk.literate | 6 -> w.folk.sc | 7 -> w.folk.st
  | 8 -> w.folk.literate_share | 9 -> w.folk.sc_share | 10 -> w.folk.st_share | _ -> w.gaps

let[@def] of_village (line : int) (v : village) =
  match line with
  | 17 -> v.home
  | 18 -> v.living.people | 19 -> v.living.literate | 20 -> v.living.sc | 21 -> v.living.st
  | 22 -> v.living.literate_share | 23 -> v.living.sc_share | 24 -> v.living.st_share
  | 25 -> v.both_share | _ -> v.rest

let[@def] of_body (line : int) (b : body) = match line with 32 -> b.in_watersheds | 33 -> b.in_villages | _ -> b.point

(* The number at place [i] of a line, from the table that the line is about. *)
let[@def] watershed_cell : watershed iarray @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun a line i v ->
  match Vox_iarray.at a i with Some x -> v = of_watershed line x | None -> false
let[@def] village_cell : village iarray @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun a line i v ->
  match Vox_iarray.at a i with Some x -> v = of_village line x | None -> false
let[@def] body_cell : body iarray @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun a line i v ->
  match Vox_iarray.at a i with Some x -> v = of_body line x | None -> false
let[@def] total_cell : region iarray @ immutable total -> (int -> int -> bool) @ total stateless = fun a i v ->
  match Vox_iarray.at a i with Some x -> v = x.total | None -> false
let[@def] same_cell : int iarray @ immutable total -> (int -> int -> bool) @ total stateless = fun a i v -> v = item a i
let[@def] numbers_cell : numbers @ immutable total -> (int -> int -> bool) @ total stateless = fun n i v ->
  v = (match i with 0 -> n.undated | 1 -> n.other_years | 2 -> n.left_out | 3 -> n.outside | _ -> n.counted)

(* The number [j] of a part that begins at place [k] of the line. *)
let[@def] stands : int iarray @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun l k j v -> v = item l (k + j)

(* The numbers of the regions from place [i] on, one region after another, from place [k] of the line
   to its end: the works, or the shares of the categories. *)
let[@def] part (shares : bool) (x : region) = if shares then x.shares else x.cells

let[@def] rec one_by_one (a : region iarray) (shares : bool) (l : int iarray) (i : int) (k : int) =
  if 0 <= i && i < Iarray.length a then
    (match Vox_iarray.at a i with
     | Some x -> Iarray.length (part shares x) <= Iarray.length l - k && Fill.every ((stands l) k) (part shares x) 0 (Iarray.length (part shares x))
       && one_by_one a shares l (i + 1) (k + Iarray.length (part shares x))
     | None -> false)
  else k = Iarray.length l
[@@decreases let i : int = i in let n : int = Iarray.length a in if 0 <= i && i < n then n - i else 0]

let[@def] is_result_line (r : results) (line : int) (l : int iarray) =
  if line <= 11 then Iarray.length l = Iarray.length r.watersheds && Fill.every ((watershed_cell r.watersheds) line) l 0 (Iarray.length l)
  else if line = 12 then one_by_one r.watershed_works false l 0 0
  else if line = 13 then Iarray.length l = Iarray.length r.watershed_works && Fill.every (total_cell r.watershed_works) l 0 (Iarray.length l)
  else if line = 14 then one_by_one r.watershed_works true l 0 0
  else if line = 15 then Iarray.length l = Iarray.length r.low && Fill.every (same_cell r.low) l 0 (Iarray.length l)
  else if line = 16 then Iarray.length l = Iarray.length r.overlap_shares && Fill.every (same_cell r.overlap_shares) l 0 (Iarray.length l)
  else if line <= 26 then Iarray.length l = Iarray.length r.villages && Fill.every ((village_cell r.villages) line) l 0 (Iarray.length l)
  else if line = 27 then one_by_one r.village_works false l 0 0
  else if line = 28 then Iarray.length l = Iarray.length r.village_works && Fill.every (total_cell r.village_works) l 0 (Iarray.length l)
  else if line = 29 then one_by_one r.village_works true l 0 0
  else if line = 30 then Iarray.length l = 5 && Fill.every (numbers_cell r.watershed_numbers) l 0 5
  else if line = 31 then Iarray.length l = 5 && Fill.every (numbers_cell r.village_numbers) l 0 5
  else if line <= 34 then Iarray.length l = Iarray.length r.bodies && Fill.every ((body_cell r.bodies) line) l 0 (Iarray.length l)
  else Iarray.length l = Iarray.length r.points && Fill.every (same_cell r.points) l 0 (Iarray.length l)

let[@def] is_line : outcome @ immutable total -> (int -> int iarray -> bool) @ total stateless = fun o line l ->
  match o with
  | Refused s -> Iarray.length l = 1 && item l 0 = s
  | Accepted r -> if line = 0 then Iarray.length l = 1 && item l 0 = 0 else is_result_line r line l

let[@def] is_output (o : outcome) (lines : int iarray iarray) =
  Iarray.length lines = (match o with Refused _ -> 1 | Accepted _ -> 36) && Fill.every (is_line o) lines 0 (Iarray.length lines)

(* {1 The answer} *)

(* [tables] and [outcome] say what was read and what was found. [lines] is what is written. *)
type answered = { tables : tables; outcome : outcome; lines : int iarray iarray }

type answer = Too_long | Malformed | Answered of answered

let[@def] is_answer (w : words) (a : answer) =
  match a with
  | Too_long -> 1_000_000_000_000 < Iarray.length w
  | Malformed -> Iarray.length w <= 1_000_000_000_000 && not (well_formed w)
  | Answered x -> Iarray.length w <= 1_000_000_000_000 && well_formed w && is_tables w x.tables && is_outcome x.tables x.outcome && is_output x.outcome x.lines
