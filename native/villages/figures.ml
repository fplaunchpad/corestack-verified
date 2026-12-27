(* What the results are, after the steps of the rule. Every number of a region, work or point is
   from 1 on; [i] is a place in a table, from 0 on. *)
open Values
open Tables

(* {1 Numbers} *)

(* a * b / d, rounded down, in exact arithmetic. *)
let[@def] floor (a : int) (b : int) (d : int) =
  match Bigint.to_int_opt (Bigint.div (Bigint.mul (Bigint.of_int a) (Bigint.of_int b)) (Bigint.of_int d)) with
  | Some q -> q
  | None -> 0

(* [q] is the share [P(a, b)] of the rule. *)
let[@def] is_share (a : int) (b : int) (q : int) = Shares.is_share Rounding.Down Shares.Per_ten_thousand a b (-1) q

(* The place of a line, for ties that go to the first one. *)
let[@def] place : (int -> int) @ total stateless = fun i -> i

(* {1 Part A. Villages of a watershed} *)

(* Step 1. *)
let[@def] main_village (t : tables) (watershed : int) =
  let i : int = Keyed.best true (overlap_watershed t) (overlap_area t) (overlap_village t) watershed (Iarray.length t.overlaps) in
  if i < 0 then 0 else overlap_village t i

let[@def] home (t : tables) (village : int) =
  let i : int = Keyed.best true (overlap_village t) (overlap_area t) (overlap_watershed t) village (Iarray.length t.overlaps) in
  if i < 0 then 0 else overlap_watershed t i

(* The part of [a] that is more than [b]. *)
let[@def] above (a : int) (b : int) = if b < a then a - b else 0

(* The overlaps of a watershed, over all villages. *)
let[@def] covered (t : tables) (watershed : int) =
  By_key.sum (overlap_watershed t) (overlap_area t) watershed (Iarray.length t.overlaps)

(* {1 Part B. People} *)

(* Step 2. The row with the most people, or -1 when no row has its people. *)
let[@def] fullest (t : tables) (village : int) =
  Keyed.best true (row_village t) ((row_count t) 0) place village (Iarray.length t.rows)

let[@def] count (t : tables) (c : int) (village : int) =
  if t.a.parts = 0 then (if fullest t village < 0 then -1 else ((row_count t) c) (fullest t village))
  else added t c village

(* Step 3. SC and ST together. *)
let[@def] both (t : tables) (village : int) =
  if count t 0 village = -1 || count t 2 village = -1 || count t 3 village = -1 then -1
  else count t 2 village + count t 3 village

(* Step 4. *)
let[@def] takes_part (t : tables) (village : int) =
  0 <= count t 0 village && 0 <= count t 1 village && 0 <= count t 2 village && 0 <= count t 3 village

let[@def] larger (a : int) (b : int) = if a < b then b else a

(* What the watershed of an overlap gets from its village, in hundredths of a person. *)
let[@def] portion (t : tables) (c : int) (watershed : int) (village : int) (area : int) =
  if t.a.carry = 0 then floor (100 * count t c village) area (larger (item t.villages (village - 1)) (overlapped t village))
  else if t.a.carry = 1 then 100 * count t c village
  else if home t village = watershed then 100 * count t c village
  else 0

let[@def] carried : tables @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun t c i ->
  if takes_part t (overlap_village t i) then portion t c (overlap_watershed t i) (overlap_village t i) (overlap_area t i) else 0

(* Overlaps with a village that takes part, and with one that does not. *)
let[@def] joins : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  if takes_part t (overlap_village t i) then 1 else 0
let[@def] stays_out : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  if takes_part t (overlap_village t i) then 0 else 1

let[@def] gaps (t : tables) (watershed : int) = By_key.sum (overlap_watershed t) (stays_out t) watershed (Iarray.length t.overlaps)

let[@def] people_of (t : tables) (c : int) (watershed : int) =
  if By_key.sum (overlap_watershed t) (joins t) watershed (Iarray.length t.overlaps) = 0 then -1
  else By_key.sum (overlap_watershed t) ((carried t) c) watershed (Iarray.length t.overlaps)

(* Step 5. What all watersheds got from a village, and what is left of it. *)
let[@def] given (t : tables) (village : int) = By_key.sum (overlap_village t) ((carried t) 0) village (Iarray.length t.overlaps)

let[@def] rest (t : tables) (village : int) =
  if t.a.carry = 1 || count t 0 village = -1 then -1 else 100 * count t 0 village - given t village

(* {1 Part C. Employment works}  The steps are the same for watersheds and for villages. A link
   joins a work and a region: the place of a work with its watershed, or a pair of a work and a
   village. *)

type side = Watersheds | Villages

let[@def] links (t : tables) (s : side) =
  match s with Watersheds -> Iarray.length t.works | Villages -> Iarray.length t.work_villages

(* The place of the work of a link. *)
let[@def] link_work : tables @ immutable total -> (side -> (int -> int) @ total stateless) @ total stateless = fun t s l ->
  match s with Watersheds -> l | Villages -> pair_one t.work_villages l - 1

(* The village with the lowest number that holds the work at place [i], or 0. *)
let[@def] lowest (t : tables) (i : int) =
  let l : int = Keyed.best false (pair_one t.work_villages) (pair_two t.work_villages) (pair_two t.work_villages) (i + 1) (Iarray.length t.work_villages) in
  if l < 0 then 0 else pair_two t.work_villages l

(* Step 6. The region of a link, or 0 when it does not count. *)
let[@def] link_region : tables @ immutable total -> (side -> (int -> int) @ total stateless) @ total stateless = fun t s l ->
  match s with
  | Watersheds -> work_watershed t l
  | Villages ->
    if t.a.shared = 1 || pair_two t.work_villages l = lowest t (pair_one t.work_villages l - 1) then pair_two t.work_villages l else 0

(* The work at place [i] has a region. *)
let[@def] placed (t : tables) (s : side) (i : int) =
  match s with Watersheds -> work_watershed t i <> 0 | Villages -> lowest t i <> 0

(* Step 7. Undated 0, other years 1, left out 2, outside 3, counted 4. *)
let[@def] fate : tables @ immutable total -> (side -> (int -> int) @ total stateless) @ total stateless = fun t s i ->
  if work_year t i = -1 then 0
  else if work_year t i < t.a.first_year || t.a.last_year < work_year t i then 1
  else if work_category t i = 0 && t.a.unknown = 2 then 2
  else if not (placed t s i) then 3
  else 4

let[@def] works_with (t : tables) (s : side) (f : int) = 
  if t.a.have = 0 then -1 else By_key.count ((fate t) s) f (Iarray.length t.works)

let[@def] category (t : tables) (i : int) = if work_category t i = 0 && t.a.unknown = 1 then 7 else work_category t i

(* 1 for a link of the region with a counted work of the year and category. *)
let[@def] here (t : tables) (s : side) (region : int) (year : int) (c : int) (l : int) =
  if ((link_region t) s) l = region && ((fate t) s) (((link_work t) s) l) = 4
     && work_year t (((link_work t) s) l) = year && category t (((link_work t) s) l) = c then 1 else 0

(* The works of a region in a year and category, among the first [n] links. *)
let[@def] rec works_in (t : tables) (s : side) (region : int) (year : int) (c : int) (n : int) =
  if 0 < n then works_in t s region year c (n - 1) + here t s region year c (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Part D. Water bodies} *)

(* Step 9. *)
let[@def] regions_of (l : pair iarray) (body : int) = By_key.count (pair_one l) body (Iarray.length l)

(* Step 10. The area of the point at place [i], or -1. *)
let[@def] from_capacity (p : census_point) (unit : int) =
  if 1 <= p.capacity && 1 <= p.depth then
    (if 1 <= floor p.capacity (unit * 1_000) p.depth then floor p.capacity (unit * 1_000) p.depth else -1)
  else -1

let[@def] point_area (t : tables) (i : int) =
  match Vox_iarray.at t.points i with
  | Some p -> if 1 <= p.spread then p.spread else from_capacity p t.a.unit
  | None -> -1

(* Step 11. *)
let[@def] apart (a : int) (b : int) = if a < b then b - a else a - b

(* The difference between a body and the point at place [i]. 4 * 10^18 is larger than every number
   that two areas can give: [Bounds.difference_at]. *)
let[@def] difference (t : tables) (i : int) (body : int) =
  if point_area t i = -1 then (if t.a.noarea = 1 then 4_000_000_000_000_000_000 else apart (item t.bodies (body - 1)) 0)
  else apart (item t.bodies (body - 1)) (point_area t i)

let[@def] near_difference : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  difference t (pair_one t.near i - 1) (pair_two t.near i)

(* The body that the point at place [i] chooses, or 0. *)
let[@def] choice : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  if point_area t i = -1 && t.a.noarea = 1 && By_key.count (pair_one t.near) (i + 1) (Iarray.length t.near) <> 1 then 0
  else
    let l : int = Keyed.best false (pair_one t.near) (near_difference t) (pair_two t.near) (i + 1) (Iarray.length t.near) in
    if l < 0 then 0 else pair_two t.near l

(* Step 12. What a body compares its points by, and then the lowest number. *)
let[@def] loss : tables @ immutable total -> (int -> int) @ total stateless = fun t i ->
  if t.a.keep = 1 then 0 else difference t i (choice t i)

let[@def] kept (t : tables) (body : int) = Keyed.best false (choice t) (loss t) place body (Iarray.length t.points) + 1
