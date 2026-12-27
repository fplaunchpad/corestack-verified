(* The tables of the calculation, their lines, and which of them are refused.

   Numbers of watersheds, villages, bodies, works and points begin at 1, places in a table at 0:
   watershed 1 stands at place 0. *)
open Values

(* {1 Inputs}  The names are those of section 2 of the rule. *)

type args = {
  slack : int; parts : int; carry : int; first_year : int; last_year : int; unknown : int; shared : int;
  have : int; least : int; unit : int; noarea : int; keep : int }

type village_row = { r_village : int; r_people : int; r_literate : int; r_sc : int; r_st : int }
type overlap = { o_watershed : int; o_village : int; o_area : int }
type work = { w_watershed : int; w_year : int; w_category : int }
type pair = { one : int; two : int }
type census_point = { spread : int; capacity : int; depth : int }

type tables = {
  a : args;
  watersheds : int iarray;
  villages : int iarray;
  rows : village_row iarray;
  overlaps : overlap iarray;
  works : work iarray;
  work_villages : pair iarray;
  bodies : int iarray;
  body_watersheds : pair iarray;
  body_villages : pair iarray;
  points : census_point iarray;
  near : pair iarray }

(* {1 Columns}  A place outside the table reads as 0. The types say that a column of given tables
   is a function by itself. *)

let[@def] row_village : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  match Vox_iarray.at t.rows i with Some r -> r.r_village | None -> 0

(* The four counts of a row: 0 people, 1 literate, 2 SC, 3 ST. *)
let[@def] row_count : tables @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun t c i ->
  match Vox_iarray.at t.rows i with
  | Some r -> if c = 0 then r.r_people else if c = 1 then r.r_literate else if c = 2 then r.r_sc else r.r_st
  | None -> 0

let[@def] overlap_watershed : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  match Vox_iarray.at t.overlaps i with Some o -> o.o_watershed | None -> 0
let[@def] overlap_village : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  match Vox_iarray.at t.overlaps i with Some o -> o.o_village | None -> 0
let[@def] overlap_area : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  match Vox_iarray.at t.overlaps i with Some o -> o.o_area | None -> 0

let[@def] work_watershed : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  match Vox_iarray.at t.works i with Some w -> w.w_watershed | None -> 0
let[@def] work_year : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  match Vox_iarray.at t.works i with Some w -> w.w_year | None -> 0
let[@def] work_category : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  match Vox_iarray.at t.works i with Some w -> w.w_category | None -> 0

let[@def] pair_one : pair iarray @ immutable total -> (int -> int) @ total stateless = fun l i ->
  match Vox_iarray.at l i with Some p -> p.one | None -> 0
let[@def] pair_two : pair iarray @ immutable total -> (int -> int) @ total stateless = fun l i ->
  match Vox_iarray.at l i with Some p -> p.two | None -> 0

(* {1 Status} *)

let[@def] within (low : int) (high : int) (x : int) = low <= x && x <= high
let[@def] missing_or (low : int) (high : int) (x : int) = x = -1 || within low high x

(* Status 1. *)
let[@def] args_right (a : args) =
  within 0 1_000_000 a.slack && within 0 1 a.parts && within 0 2 a.carry
  && within 1900 2200 a.first_year && within 1900 2200 a.last_year
  && a.first_year <= a.last_year && a.last_year - a.first_year + 1 <= 100
  && within 0 2 a.unknown && within 0 1 a.shared && within 0 1 a.have && within 0 1_000_000 a.least
  && within 1 1_000 a.unit && within 0 1 a.noarea && within 0 1 a.keep

let[@def] area_right : int -> (int -> int -> bool) @ total stateless = fun most _ v -> within 1 most v

(* Status 2. *)
let[@def] watersheds_right (t : tables) =
  within 1 10_000 (Iarray.length t.watersheds)
  && Fill.every (area_right 1_000_000_000) t.watersheds 0 (Iarray.length t.watersheds)

(* Status 3. *)
let[@def] villages_right (t : tables) =
  Iarray.length t.villages <= 10_000 && Fill.every (area_right 1_000_000_000) t.villages 0 (Iarray.length t.villages)

(* [x] is at most [y] when both are known. *)
let[@def] at_most (x : int) (y : int) = x = -1 || y = -1 || x <= y

let[@def] row_right : int -> (int -> village_row -> bool) @ total stateless = fun villages _ r ->
  within 0 villages r.r_village
  && missing_or 0 10_000_000 r.r_people && missing_or 0 10_000_000 r.r_literate
  && missing_or 0 10_000_000 r.r_sc && missing_or 0 10_000_000 r.r_st
  && at_most r.r_literate r.r_people && at_most r.r_sc r.r_people && at_most r.r_st r.r_people
  && (r.r_people = -1 || r.r_sc = -1 || r.r_st = -1 || r.r_sc + r.r_st <= r.r_people)

(* A missing count, and the number that a known one adds. *)
let[@def] row_gap : tables @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun t c i ->
  if ((row_count t) c) i = -1 then 1 else 0
let[@def] row_known : tables @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun t c i ->
  if ((row_count t) c) i = -1 then 0 else ((row_count t) c) i

(* The sum of a count over the rows of a village. It is -1 when a row has -1 there, or when there
   is no row. *)
let[@def] added (t : tables) (c : int) (village : int) =
  let n : int = Iarray.length t.rows in
  if By_key.count (row_village t) village n = 0 || 0 < By_key.sum (row_village t) ((row_gap t) c) village n then -1
  else By_key.sum (row_village t) ((row_known t) c) village n

let[@def] people_fit : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i _ -> added t 0 (i + 1) <= 10_000_000

(* Status 4. *)
let[@def] rows_right (t : tables) =
  Iarray.length t.rows <= 100_000
  && Fill.every (row_right (Iarray.length t.villages)) t.rows 0 (Iarray.length t.rows)
  && (t.a.parts = 0 || Fill.every (people_fit t) t.villages 0 (Iarray.length t.villages))

(* The pair (a, b) comes before (c, d) in strict order. *)
let[@def] before (a : int) (b : int) (c : int) (d : int) = a < c || (a = c && b < d)

let[@def] overlap_right : tables @ immutable total -> (int -> overlap -> bool) @ total stateless = fun t i o ->
  within 1 (Iarray.length t.watersheds) o.o_watershed && within 1 (Iarray.length t.villages) o.o_village
  && 1 <= o.o_area && o.o_area <= item t.watersheds (o.o_watershed - 1) && o.o_area <= item t.villages (o.o_village - 1)
  && (i = 0 || before (overlap_watershed t (i - 1)) (overlap_village t (i - 1)) o.o_watershed o.o_village)

(* The overlaps of a village, over all watersheds. *)
let[@def] overlapped (t : tables) (village : int) =
  By_key.sum (overlap_village t) (overlap_area t) village (Iarray.length t.overlaps)

let[@def] overlaps_fit : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i area ->
  overlapped t (i + 1) <= area + t.a.slack

(* Status 5. *)
let[@def] overlaps_right (t : tables) =
  Iarray.length t.overlaps <= 1_000_000
  && Fill.every (overlap_right t) t.overlaps 0 (Iarray.length t.overlaps)
  && Fill.every (overlaps_fit t) t.villages 0 (Iarray.length t.villages)

(* A line of a list of pairs in strict order, of numbers up to [ones] and [twos]. *)
let[@def] pair_right : pair iarray @ immutable total -> (int -> (int -> (int -> pair -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun l ones twos i p ->
  within 1 ones p.one && within 1 twos p.two && (i = 0 || before (pair_one l (i - 1)) (pair_two l (i - 1)) p.one p.two)

let[@def] pairs_right (l : pair iarray) (ones : int) (twos : int) =
  Iarray.length l <= 1_000_000 && Fill.every (((pair_right l) ones) twos) l 0 (Iarray.length l)

let[@def] work_right : int -> (int -> work -> bool) @ total stateless = fun watersheds _ w ->
  within 0 watersheds w.w_watershed && missing_or 1900 2200 w.w_year && within 0 7 w.w_category

(* Status 6. Without a work there can be no pair, as a pair has the number of a work. *)
let[@def] works_right (t : tables) =
  Iarray.length t.works <= 1_000_000
  && Fill.every (work_right (Iarray.length t.watersheds)) t.works 0 (Iarray.length t.works)
  && pairs_right t.work_villages (Iarray.length t.works) (Iarray.length t.villages)
  && (t.a.have = 1 || Iarray.length t.works = 0)

(* Status 7. *)
let[@def] bodies_right (t : tables) =
  Iarray.length t.bodies <= 100_000 && Fill.every (area_right 10_000_000_000) t.bodies 0 (Iarray.length t.bodies)
  && pairs_right t.body_watersheds (Iarray.length t.bodies) (Iarray.length t.watersheds)
  && pairs_right t.body_villages (Iarray.length t.bodies) (Iarray.length t.villages)

let[@def] point_right (_ : int) (p : census_point) =
  missing_or 0 10_000_000_000 p.spread && missing_or 0 1_000_000_000 p.capacity && missing_or 0 1_000_000 p.depth

(* Status 8. *)
let[@def] census_right (t : tables) =
  Iarray.length t.points <= 100_000 && Fill.every point_right t.points 0 (Iarray.length t.points)
  && pairs_right t.near (Iarray.length t.points) (Iarray.length t.bodies)

(* The number of the first check that fails, or 0. *)
let[@def] status (t : tables) =
  if not (args_right t.a) then 1
  else if not (watersheds_right t) then 2
  else if not (villages_right t) then 3
  else if not (rows_right t) then 4
  else if not (overlaps_right t) then 5
  else if not (works_right t) then 6
  else if not (bodies_right t) then 7
  else if not (census_right t) then 8
  else 0
