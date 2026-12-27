(* Step 5: with [carry] 0 and 2 the rest of a village and what all watersheds got from it are its
   people. *)
open Values
open Tables
open Figures
open Results

type accepted = {t : tables | status t = 0}

let (opened @ total) (t : accepted) : {u : unit | args_right t.a && watersheds_right t && villages_right t && rows_right t && overlaps_right t
    && works_right t && bodies_right t && census_right t && Bounds.fine t && Works.fine t} =
  status_def t; Bounds.fine_def t; Works.fine_def t

(* {1 One village} *)

(* What the watershed of an overlap got, when the overlap is with the village [v]. *)
let[@def] from_village : tables @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun t v i ->
  if overlap_village t i = v then ((carried t) 0) i else 0

(* What one watershed got from the village [v], and what all of them got. *)
let[@def] got_from (t : tables) (v : int) (w : int) = By_key.sum (overlap_watershed t) ((from_village t) v) w (Iarray.length t.overlaps)

let[@def] rec all_got (t : tables) (v : int) (w : int) = if 0 < w then all_got t v (w - 1) + got_from t v w else 0
[@@decreases let w : int = w in if 0 < w then w else 0]

let rec (given_twice @ total) (t : accepted) (v : int) (n : {n : int | 0 <= n && n <= Iarray.length t.overlaps}) :
    {u : unit | By_key.with_key (overlap_watershed t) ((from_village t) v) (Iarray.length t.watersheds + 1) n = By_key.sum (overlap_village t) ((carried t) 0) v n} =
  By_key.with_key_def (overlap_watershed t) ((from_village t) v) (Iarray.length t.watersheds + 1) n; By_key.sum_def (overlap_village t) ((carried t) 0) v n;
  if n = 0 then () else begin opened t; Bounds.overlap_at t (n - 1); from_village_def t v (n - 1); given_twice t v (n - 1) end
[@@decreases let n : int = n in n]

let rec (no_watershed_0 @ total) (t : accepted) (v : int) (n : {n : int | 0 <= n && n <= Iarray.length t.overlaps}) :
    {u : unit | By_key.sum (overlap_watershed t) ((from_village t) v) 0 n = 0} =
  By_key.sum_def (overlap_watershed t) ((from_village t) v) 0 n;
  if n = 0 then () else begin opened t; Bounds.overlap_at t (n - 1); no_watershed_0 t v (n - 1) end
[@@decreases let n : int = n in n]

let rec (all_got_is @ total) (t : accepted) (v : int) (w : {w : int | 0 <= w && w <= 10_000}) :
    {u : unit | all_got t v w = By_key.all_keys (overlap_watershed t) ((from_village t) v) (w + 1) (Iarray.length t.overlaps)} =
  let n = Iarray.length t.overlaps in
  all_got_def t v w; By_key.all_keys_def (overlap_watershed t) ((from_village t) v) (w + 1) n;
  if w = 0 then begin By_key.all_keys_def (overlap_watershed t) ((from_village t) v) 0 n; no_watershed_0 t v n end
  else begin got_from_def t v w; all_got_is t v (w - 1) end
[@@decreases let w : int = w in w]

let (all_got_given @ total) (t : accepted) (v : int) : {u : unit | all_got t v (Iarray.length t.watersheds) = given t v} =
  let n = Iarray.length t.overlaps in
  opened t; watersheds_right_def t; within_def 1 10_000 (Iarray.length t.watersheds);
  all_got_is t v (Iarray.length t.watersheds); By_key.kept (overlap_watershed t) ((from_village t) v) (Iarray.length t.watersheds + 1) n;
  given_twice t v n; given_def t v

(* {1 No village gives more than it has} *)

(* A village that takes no part gives nothing. *)
let rec (gives_none @ total) (t : tables) (v : {v : int | not (takes_part t v)}) (n : {n : int | 0 <= n}) :
    {u : unit | By_key.sum (overlap_village t) ((carried t) 0) v n = 0} =
  By_key.sum_def (overlap_village t) ((carried t) 0) v n;
  if n = 0 then () else begin carried_def t 0 (n - 1); gives_none t v (n - 1) end
[@@decreases let n : int = n in n]

(* By area: the given people times the divisor are at most all people times the overlaps so far. *)
let rec (by_area @ total) (t : {t : accepted | t.a.carry = 0}) (v : {v : int | 1 <= v && v <= Iarray.length t.villages && takes_part t v})
    (d : {d : int | d = larger (item t.villages (v - 1)) (overlapped t v)}) (n : {n : int | 0 <= n && n <= Iarray.length t.overlaps}) :
    {u : unit | Bounds.Exact.part (By_key.sum (overlap_village t) ((carried t) 0) v n) d (100 * count t 0 v) (By_key.sum (overlap_village t) (overlap_area t) v n)
      && 0 <= By_key.sum (overlap_village t) ((carried t) 0) v n && By_key.sum (overlap_village t) ((carried t) 0) v n <= 1_000_000_000 * n
      && 0 <= By_key.sum (overlap_village t) (overlap_area t) v n && By_key.sum (overlap_village t) (overlap_area t) v n <= 1_000_000_000 * n} =
  opened t; overlaps_right_def t;
  let s = By_key.sum (overlap_village t) ((carried t) 0) v n in let p = By_key.sum (overlap_village t) (overlap_area t) v n in
  Bounds.Exact.part_def s d (100 * count t 0 v) p;
  By_key.sum_def (overlap_village t) ((carried t) 0) v n; By_key.sum_def (overlap_village t) (overlap_area t) v n;
  if n = 0 then () else begin
    by_area t v d (n - 1);
    let i = n - 1 in
    let s' = By_key.sum (overlap_village t) ((carried t) 0) v i in let p' = By_key.sum (overlap_village t) (overlap_area t) v i in
    Bounds.Exact.part_def s' d (100 * count t 0 v) p';
    Bounds.overlap_at t i; Bounds.village_at t (v - 1); Bounds.taking_part t 0 v; Bounds.carried_at t 0 i;
    if overlap_village t i = v then begin
      let a = overlap_area t i in
      carried_def t 0 i; portion_def t 0 (overlap_watershed t i) v a; larger_def (item t.villages (v - 1)) (overlapped t v);
      Bounds.floor_is (100 * count t 0 v) a d; Bounds.Exact.part_def (floor (100 * count t 0 v) a d) d (100 * count t 0 v) a
    end else ()
  end
[@@decreases let n : int = n in n]

let (at_most_all @ total) (s : {s : int | 0 <= s}) (d : {d : int | 0 < d}) (a : {a : int | 0 <= a}) (p : {p : int | 0 <= p && p <= d && Bounds.Exact.part s d a p}) :
    {u : unit | s <= a} = Bounds.Exact.part_def s d a p

(* To the home: it gets all, once. *)
let (to_home @ total) (t : {t : accepted | t.a.carry = 2}) (v : {v : int | 1 <= v && v <= Iarray.length t.villages && takes_part t v}) :
    {u : unit | given t v = (if home t v = 0 then 0 else 100 * count t 0 v)} =
  let n = Iarray.length t.overlaps in
  opened t; given_def t v; home_def t v;
  let (scores @ total) (i : {i : int | 0 <= i && i < n}) : {u : unit | 0 <= overlap_area t i} = Bounds.overlap_at t i in
  Keyed.best_range true (overlap_village t) (overlap_area t) (overlap_watershed t) v n;
  let l = Keyed.best true (overlap_village t) (overlap_area t) (overlap_watershed t) v n in
  if l < 0 then Totals.no_line true (overlap_village t) (overlap_area t) (overlap_watershed t) ((carried t) 0) v n (fun i -> scores i)
  else begin
    Bounds.overlap_at t l;
    Totals.single false (overlap_village t) (overlap_watershed t) ((carried t) 0) v (home t v) (100 * count t 0 v) n n l
      (fun i -> Bounds.overlap_at t i)
      (fun i -> carried_def t 0 i; portion_def t 0 (overlap_watershed t i) v (overlap_area t i))
  end

(* {1 Step 5}  For each village whose people are known. *)
let (people_kept @ total) (t : {t : accepted | t.a.carry <> 1}) (v : {v : int | 1 <= v && v <= Iarray.length t.villages && count t 0 v <> -1}) :
    {u : unit | 0 <= rest t v && rest t v + all_got t v (Iarray.length t.watersheds) = 100 * count t 0 v} =
  let n = Iarray.length t.overlaps in
  opened t; all_got_given t v; rest_def t v; given_def t v; Bounds.count_at t 0 v; args_right_def t.a; within_def 0 2 t.a.carry;
  if not (takes_part t v) then gives_none t v n
  else if t.a.carry = 0 then begin
    let d = larger (item t.villages (v - 1)) (overlapped t v) in
    larger_def (item t.villages (v - 1)) (overlapped t v); Bounds.village_at t (v - 1); overlapped_def t v;
    by_area t v d n; at_most_all (given t v) d (100 * count t 0 v) (overlapped t v)
  end else to_home t v

(* With [carry] 2 a village that takes part and meets a watershed has no rest. *)
let (none_left @ total) (t : {t : accepted | t.a.carry = 2}) (v : {v : int | 1 <= v && v <= Iarray.length t.villages && takes_part t v && home t v <> 0}) :
    {u : unit | rest t v = 0} =
  takes_part_def t v; to_home t v; rest_def t v

(* {1 All results together} *)

let[@def] if_any (x : int) = if x = -1 then 0 else x

(* The rest and the people of the village at place [i]. *)
let[@def] left_of (a : village iarray) (i : int) = match Vox_iarray.at a i with Some v -> if_any v.rest | None -> 0
let[@def] living_of (a : village iarray) (i : int) = match Vox_iarray.at a i with Some v -> if_any v.living.people | None -> 0

(* The known people of the first [n] watersheds, in hundredths, and of the first [n] villages; and what is left of these. *)
let[@def] rec people_in (a : watershed iarray) (n : int) =
  if 0 < n then people_in a (n - 1) + (match Vox_iarray.at a (n - 1) with Some w -> if_any w.folk.people | None -> 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec people_living (a : village iarray) (n : int) =
  if 0 < n then people_living a (n - 1) + living_of a (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec people_left (a : village iarray) (n : int) =
  if 0 < n then people_left a (n - 1) + left_of a (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A watershed with no village that takes part gets nothing. *)
let rec (joins_none @ total) (t : accepted) (w : int) (n : {n : int | 0 <= n && n <= Iarray.length t.overlaps}) :
    {u : unit | 0 <= By_key.sum (overlap_watershed t) (joins t) w n && By_key.sum (overlap_watershed t) (joins t) w n <= n
      && (0 < By_key.sum (overlap_watershed t) (joins t) w n || By_key.sum (overlap_watershed t) ((carried t) 0) w n = 0)} =
  By_key.sum_def (overlap_watershed t) (joins t) w n; By_key.sum_def (overlap_watershed t) ((carried t) 0) w n;
  if n = 0 then () else begin joins_def t (n - 1); carried_def t 0 (n - 1); joins_none t w (n - 1) end
[@@decreases let n : int = n in n]

let rec (all_watersheds @ total) (t : accepted) (r : {r : results | is_results t r}) (m : {m : int | 0 <= m && m <= Iarray.length t.watersheds}) :
    {u : unit | people_in r.watersheds m + By_key.sum (overlap_watershed t) ((carried t) 0) 0 (Iarray.length t.overlaps)
      = By_key.all_keys (overlap_watershed t) ((carried t) 0) (m + 1) (Iarray.length t.overlaps)} =
  let n = Iarray.length t.overlaps in
  people_in_def r.watersheds m; By_key.all_keys_def (overlap_watershed t) ((carried t) 0) (m + 1) n;
  if m = 0 then By_key.all_keys_def (overlap_watershed t) ((carried t) 0) 0 n
  else begin
    all_watersheds t r (m - 1); is_results_def t r;
    let w = Iarray.Refined.get r.watersheds (m - 1) in
    Fill.every_at (is_watershed t) r.watersheds (m - 1) 0 (Iarray.length t.watersheds); Vox_iarray.at_get r.watersheds (m - 1);
    is_watershed_def t (m - 1) w; is_folk_def (people_of t 0 m) (people_of t 1 m) (people_of t 2 m) (people_of t 3 m) w.folk;
    people_of_def t 0 m; if_any_def w.folk.people; joins_none t m n; opened t; Bounds.people_at t 0 m
  end
[@@decreases let m : int = m in m]

let (village_line @ total) (t : tables) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length t.villages}) :
    {u : unit | left_of r.villages i = if_any (rest t (i + 1)) && living_of r.villages i = if_any (count t 0 (i + 1))} =
  is_results_def t r;
  let v = Iarray.Refined.get r.villages i in let m = i + 1 in
  Fill.every_at (is_village t) r.villages i 0 (Iarray.length t.villages); Vox_iarray.at_get r.villages i;
  is_village_def t i v; is_folk_def (count t 0 m) (count t 1 m) (count t 2 m) (count t 3 m) v.living;
  left_of_def r.villages i; living_of_def r.villages i

let (one_village @ total) (t : {t : accepted | t.a.carry <> 1}) (m : {m : int | 1 <= m && m <= Iarray.length t.villages}) :
    {u : unit | if_any (rest t m) + By_key.sum (overlap_village t) ((carried t) 0) m (Iarray.length t.overlaps) = 100 * if_any (count t 0 m)
      && 0 <= if_any (count t 0 m) && if_any (count t 0 m) <= 10_000_000} =
  if_any_def (rest t m); if_any_def (count t 0 m); given_def t m; rest_def t m; opened t; Bounds.count_at t 0 m;
  if count t 0 m = -1 then begin takes_part_def t m; gives_none t m (Iarray.length t.overlaps) end else people_kept t m

(* 100 times a sum, for numbers that do not overflow. *)
let (hundred @ total) (a : {a : int | 0 <= a && a <= 1_000_000_000_000}) (b : {b : int | 0 <= b && b <= 10_000_000}) :
    {u : unit | 100 * (a + b) = 100 * a + 100 * b} = ()

let rec (all_villages @ total) (t : {t : accepted | t.a.carry <> 1}) (r : {r : results | is_results t r}) (m : {m : int | 0 <= m && m <= Iarray.length t.villages}) :
    {u : unit | people_left r.villages m + By_key.all_keys (overlap_village t) ((carried t) 0) (m + 1) (Iarray.length t.overlaps)
      = 100 * people_living r.villages m + By_key.sum (overlap_village t) ((carried t) 0) 0 (Iarray.length t.overlaps)
      && 0 <= people_living r.villages m && people_living r.villages m <= 10_000_000 * m} =
  let n = Iarray.length t.overlaps in
  opened t; villages_right_def t; people_left_def r.villages m; people_living_def r.villages m; By_key.all_keys_def (overlap_village t) ((carried t) 0) (m + 1) n;
  if m = 0 then By_key.all_keys_def (overlap_village t) ((carried t) 0) 0 n
  else begin all_villages t r (m - 1); village_line t r (m - 1); one_village t m;
    hundred (people_living r.villages (m - 1)) (living_of r.villages (m - 1)) end
[@@decreases let m : int = m in m]

let rec (no_region_0 @ total) (t : accepted) (n : {n : int | 0 <= n && n <= Iarray.length t.overlaps}) :
    {u : unit | By_key.sum (overlap_watershed t) ((carried t) 0) 0 n = 0 && By_key.sum (overlap_village t) ((carried t) 0) 0 n = 0
      && By_key.with_key (overlap_watershed t) ((carried t) 0) (Iarray.length t.watersheds + 1) n
        = By_key.with_key (overlap_village t) ((carried t) 0) (Iarray.length t.villages + 1) n} =
  By_key.sum_def (overlap_watershed t) ((carried t) 0) 0 n; By_key.sum_def (overlap_village t) ((carried t) 0) 0 n;
  By_key.with_key_def (overlap_watershed t) ((carried t) 0) (Iarray.length t.watersheds + 1) n;
  By_key.with_key_def (overlap_village t) ((carried t) 0) (Iarray.length t.villages + 1) n;
  if n = 0 then () else begin opened t; Bounds.overlap_at t (n - 1); no_region_0 t (n - 1) end
[@@decreases let n : int = n in n]

(* In the results: the people of all watersheds and the rests of all villages are the people of
   all villages. *)
let (nobody_lost @ total) (t : {t : accepted | t.a.carry <> 1}) (r : {r : results | is_results t r}) :
    {u : unit | people_in r.watersheds (Iarray.length t.watersheds) + people_left r.villages (Iarray.length t.villages)
      = 100 * people_living r.villages (Iarray.length t.villages)} =
  let n = Iarray.length t.overlaps in
  all_watersheds t r (Iarray.length t.watersheds); all_villages t r (Iarray.length t.villages); no_region_0 t n;
  By_key.kept (overlap_watershed t) ((carried t) 0) (Iarray.length t.watersheds + 1) n;
  By_key.kept (overlap_village t) ((carried t) 0) (Iarray.length t.villages + 1) n
