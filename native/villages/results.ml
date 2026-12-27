(* The results of section 5, and what each of them has to be. *)
open Values
open Tables
open Figures

(* {1 Results} *)

(* Four counts of people, and three of them as shares of the first. *)
type folk = {
  people : int; literate : int; sc : int; st : int;
  literate_share : int; sc_share : int; st_share : int }

type watershed = { main : int; opened : int; doubled : int; folk : folk; gaps : int }
type village = { home : int; living : folk; both_share : int; rest : int }

(* The works of a region: [cells] has 8 numbers for each year, for the categories 0 to 7. *)
type region = { cells : int iarray; total : int; shares : int iarray }

type numbers = { undated : int; other_years : int; left_out : int; outside : int; counted : int }

type body = { in_watersheds : int; in_villages : int; point : int }

type results = {
  watersheds : watershed iarray;
  watershed_works : region iarray;
  low : int iarray;
  overlap_shares : int iarray;
  villages : village iarray;
  village_works : region iarray;
  watershed_numbers : numbers;
  village_numbers : numbers;
  bodies : body iarray;
  points : int iarray }

(* A refusal has a status and nothing else. *)
type outcome = Refused of int | Accepted of results

(* {1 Definition} *)

let[@def] is_folk (people : int) (literate : int) (sc : int) (st : int) (f : folk) =
  f.people = people && f.literate = literate && f.sc = sc && f.st = st
  && is_share literate people f.literate_share && is_share sc people f.sc_share && is_share st people f.st_share

let[@def] is_watershed : tables @ immutable total -> (int -> watershed -> bool) @ total stateless = fun t i w ->
  w.main = main_village t (i + 1)
  && w.opened = above (item t.watersheds i) (covered t (i + 1)) && w.doubled = above (covered t (i + 1)) (item t.watersheds i)
  && is_folk (people_of t 0 (i + 1)) (people_of t 1 (i + 1)) (people_of t 2 (i + 1)) (people_of t 3 (i + 1)) w.folk
  && w.gaps = gaps t (i + 1)

let[@def] is_overlap_share : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i q ->
  is_share (overlap_area t i) (item t.watersheds (overlap_watershed t i - 1)) q

let[@def] is_village : tables @ immutable total -> (int -> village -> bool) @ total stateless = fun t i v ->
  v.home = home t (i + 1)
  && is_folk (count t 0 (i + 1)) (count t 1 (i + 1)) (count t 2 (i + 1)) (count t 3 (i + 1)) v.living
  && is_share (both t (i + 1)) (count t 0 (i + 1)) v.both_share
  && v.rest = rest t (i + 1)

(* Place [j] of the cells of a region has the year [first_year + j / 8] and the category [j mod 8]. *)
let[@def] eighth (j : int) = Int.Refined.div j 8
let[@def] mod8 (j : int) = Int.Refined.rem j 8

let[@def] years (t : tables) = t.a.last_year - t.a.first_year + 1

let[@def] cell (t : tables) (s : side) (region : int) (year : int) (c : int) =
  if t.a.have = 0 then -1 else works_in t s region year c (links t s)

let[@def] is_cell : tables @ immutable total -> (side -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun t s region j v -> v = cell t s region (t.a.first_year + eighth j) (mod8 j)

(* Step 8. All cells added up, and those of one category over the first [n] years. *)
let[@def] rec added_up (cells : int iarray) (n : int) =
  if 0 < n then added_up cells (n - 1) + item cells (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec over_years (cells : int iarray) (c : int) (n : int) =
  if 0 < n then over_years cells c (n - 1) + item cells (8 * (n - 1) + c) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] is_category_share : int iarray @ immutable total -> (int -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun cells years total c q -> if total = -1 then q = -1 else is_share (over_years cells c years) total q

let[@def] is_region : tables @ immutable total -> (side -> (int -> region -> bool) @ total stateless) @ total stateless = fun t s i r ->
  Iarray.length r.cells = 8 * years t
  && Fill.every (((is_cell t) s) (i + 1)) r.cells 0 (8 * years t)
  && r.total = (if t.a.have = 0 then -1 else added_up r.cells (8 * years t))
  && Iarray.length r.shares = 8
  && Fill.every (((is_category_share r.cells) (years t)) r.total) r.shares 0 8

(* 1 for a watershed with fewer than [least] works. [works] are the results of the watersheds. *)
let[@def] is_low : int -> (region iarray @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun least works i v ->
  match Vox_iarray.at works i with
  | Some r -> v = (if r.total = -1 then -1 else if r.total < least then 1 else 0)
  | None -> false

let[@def] is_numbers (t : tables) (s : side) (n : numbers) =
  n.undated = works_with t s 0 && n.other_years = works_with t s 1 && n.left_out = works_with t s 2
  && n.outside = works_with t s 3 && n.counted = works_with t s 4

let[@def] is_body : tables @ immutable total -> (int -> body -> bool) @ total stateless = fun t i b ->
  b.in_watersheds = regions_of t.body_watersheds (i + 1) && b.in_villages = regions_of t.body_villages (i + 1)
  && b.point = kept t (i + 1)

let[@def] is_choice : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i b -> b = choice t i

let[@def] is_results (t : tables) (r : results) =
  Iarray.length r.watersheds = Iarray.length t.watersheds && Fill.every (is_watershed t) r.watersheds 0 (Iarray.length t.watersheds)
  && Iarray.length r.watershed_works = Iarray.length t.watersheds
  && Fill.every ((is_region t) Watersheds) r.watershed_works 0 (Iarray.length t.watersheds)
  && Iarray.length r.low = Iarray.length t.watersheds
  && Fill.every ((is_low t.a.least) r.watershed_works) r.low 0 (Iarray.length t.watersheds)
  && Iarray.length r.overlap_shares = Iarray.length t.overlaps && Fill.every (is_overlap_share t) r.overlap_shares 0 (Iarray.length t.overlaps)
  && Iarray.length r.villages = Iarray.length t.villages && Fill.every (is_village t) r.villages 0 (Iarray.length t.villages)
  && Iarray.length r.village_works = Iarray.length t.villages
  && Fill.every ((is_region t) Villages) r.village_works 0 (Iarray.length t.villages)
  && is_numbers t Watersheds r.watershed_numbers && is_numbers t Villages r.village_numbers
  && Iarray.length r.bodies = Iarray.length t.bodies && Fill.every (is_body t) r.bodies 0 (Iarray.length t.bodies)
  && Iarray.length r.points = Iarray.length t.points && Fill.every (is_choice t) r.points 0 (Iarray.length t.points)

(* The status of the first check that fails and nothing else, or all results. *)
let[@def] is_outcome (t : tables) (o : outcome) =
  match o with
  | Refused s -> s = status t && s <> 0
  | Accepted r -> status t = 0 && is_results t r
