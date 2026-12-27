(* What the results of part D mean, on the lines of the tables. *)
open Values
open Tables
open Figures
open Results
open People_laws
open Again
open Works_meaning

(* {1 Step 9} *)

let (pairs_of @ total) (l : pair iarray) (body : int) : {u : unit | regions_of l body = from (of_first body) l 0} =
  regions_of_def l body; By_key.count_def (pair_one l) body (Iarray.length l);
  sum_from (of_first body) l (pair_one l) By_key.one body (fun j -> pair_line l j; of_first_def body j (Iarray.Refined.get l j); By_key.one_def j)

let (regions_are @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.bodies}) :
    {u : unit | (let b = Iarray.Refined.get r.bodies i in
      b.in_watersheds = from (of_first (i + 1)) t.body_watersheds 0 && b.in_villages = from (of_first (i + 1)) t.body_villages 0)} =
  is_results_def t r; let b = Iarray.Refined.get r.bodies i in
  Fill.every_at (is_body t) r.bodies i 0 (Iarray.length t.bodies); is_body_def t i b;
  pairs_of t.body_watersheds (i + 1); pairs_of t.body_villages (i + 1)

(* {1 Step 10} *)

(* [a] is the area of a census point, or -1 when it has none. *)
let[@def] measured (unit : int) (p : census_point) (a : int) =
  if 1 <= p.spread then a = p.spread
  else if 1 <= p.capacity && 1 <= p.depth then
    (1 <= a && Exact.quotient p.capacity (unit * 1_000) p.depth a) || (a = -1 && Exact.quotient p.capacity (unit * 1_000) p.depth 0)
  else a = -1

let (area_is @ total) (t : accepted) (i : int) (p : {p : census_point | Vox_iarray.at t.points i === Some p}) : {u : unit | measured t.a.unit p (point_area t i)} =
  opened t; Vox_iarray.at_outside t.points i; args_right_def t.a; within_def 1 1_000 t.a.unit; census_right_def t;
  Fill.every_at point_right t.points i 0 (Iarray.length t.points); Vox_iarray.at_get t.points i;
  point_right_def i p; missing_or_def 0 1_000_000_000 p.capacity; within_def 0 1_000_000_000 p.capacity;
  measured_def t.a.unit p (point_area t i); point_area_def t i; from_capacity_def p t.a.unit;
  if 1 <= p.capacity && 1 <= p.depth then floor_means p.capacity (t.a.unit * 1_000) p.depth else ()

(* {1 Step 11} *)

(* How far the size of a body is from an area. A missing one is taken as 0. *)
let[@def] off (area : int) (size : int) = let a : int = if area = -1 then 0 else area in if size <= a then a - size else size - a

(* The difference counts as larger than every number. *)
let[@def] endless (t : tables) (area : int) = area = -1 && t.a.noarea = 1

type chosen = { line : int; area : int }

let (difference_is @ total) (t : accepted) (i : {i : int | 0 <= i && i < Iarray.length t.points}) (body : {b : int | 1 <= b && b <= Iarray.length t.bodies}) :
    {u : unit | difference t i body = (if endless t (point_area t i) then 4_000_000_000_000_000_000 else off (point_area t i) (item t.bodies (body - 1)))
      && 0 <= difference t i body && (endless t (point_area t i) || difference t i body < 4_000_000_000_000_000_000)} =
  opened t; Bounds.difference_at t i body; Bounds.area_at t i; Bounds.body_at t (body - 1); difference_def t i body; endless_def t (point_area t i);
  off_def (point_area t i) (item t.bodies (body - 1)); apart_def (item t.bodies (body - 1)) 0; apart_def (item t.bodies (body - 1)) (point_area t i)

(* The pair [line] of the table of near bodies is of the point and the body. *)
let[@def] is_near (t : tables) (line : int) (point : int) (body : int) =
  match Vox_iarray.at t.near line with Some q -> q.one = point && q.two = body | None -> false

(* The body [b] of an area is not worse than [other]: closer in size, or as close with no higher number. *)
let[@def] not_worse (t : tables) (area : int) (b : int) (other : int) =
  match Vox_iarray.at t.bodies (b - 1), Vox_iarray.at t.bodies (other - 1) with
  | Some x, Some y -> off area x < off area y || (off area x = off area y && b <= other)
  | _ -> false

let (choice_at @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length t.points}) :
    {u : unit | Vox_iarray.at r.points i === Some (choice t i)} =
  is_results_def t r; let b = Iarray.Refined.get r.points i in
  Fill.every_at (is_choice t) r.points i 0 (Iarray.length t.points); is_choice_def t i b; Vox_iarray.at_get r.points i

(* Two lines of a point make its number of near bodies at least 2. *)
let rec (two_lines @ total) (l : pair iarray) (key : int) (a : {a : int | 0 <= a && a < Iarray.length l}) (b : {b : int | 0 <= b && b < Iarray.length l && b <> a}) (i : {i : int | 0 <= i && i <= Iarray.length l})
    (fact : {u : unit | pair_one l a = key && pair_one l b = key}) :
    {u : unit | 0 <= from (of_first key) l i && from (of_first key) l i <= Iarray.length l - i
      && (if i <= a then 1 else 0) + (if i <= b then 1 else 0) <= from (of_first key) l i} =
  from_def (of_first key) l i;
  if i < Iarray.length l then begin pair_line l i; of_first_def key i (Iarray.Refined.get l i); two_lines l key a b (i + 1) fact end else ()
[@@decreases let i : int = i in let n : int = Iarray.length l in n - i]

(* A point with the near body [q.two] chooses a near body that is not worse. Without an area and
   with [noarea] 1 it chooses [q.two] when that is the only one, and otherwise none. *)
let (choice_is @ total) (t : accepted) (r : {r : results | is_results t r}) (i : int) (p : {p : census_point | Vox_iarray.at t.points i === Some p})
    (j : int) (q : {q : pair | Vox_iarray.at t.near j === Some q && q.one = i + 1}) :
    {c : chosen | measured t.a.unit p c.area && (match Vox_iarray.at r.points i with
      | Some b ->
        if endless t c.area then b = (if from (of_first (i + 1)) t.near 0 = 1 then q.two else 0)
        else is_near t c.line (i + 1) b && not_worse t c.area b q.two
      | None -> false)} =
  Vox_iarray.at_outside t.points i; Vox_iarray.at_outside t.near j;
  let l = t.near in let n = Iarray.length l in let area = point_area t i in
  opened t; census_right_def t; area_is t i p; choice_at t r i; choice_def t i; endless_def t area;
  pair_line l j; Bounds.pair_at l (Iarray.length t.points) (Iarray.length t.bodies) j; near_difference_def t j; difference_is t i q.two;
  By_key.count_def (pair_one l) (i + 1) n; pairs_of l (i + 1); regions_of_def l (i + 1);
  best_means false (pair_one l) (near_difference t) (pair_two l) (i + 1) n j;
  let b = Keyed.best false (pair_one l) (near_difference t) (pair_two l) (i + 1) n in
  pair_line l b; Bounds.pair_at l (Iarray.length t.points) (Iarray.length t.bodies) b; near_difference_def t b;
  let two = pair_two l b in
  difference_is t i two; is_near_def t b (i + 1) two; not_worse_def t area two q.two;
  Vox_iarray.at_get t.bodies (two - 1); Vox_iarray.at_get t.bodies (q.two - 1); item_def t.bodies (two - 1); item_def t.bodies (q.two - 1);
  (if endless t area && from (of_first (i + 1)) l 0 = 1 && b <> j then two_lines l (i + 1) b j 0 () else ());
  { line = b; area }

(* A point chooses no body, or one that is near it. *)
let (choice_meets @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length t.points}) :
    {l : int | match Vox_iarray.at r.points i with Some b -> b = 0 || is_near t l (i + 1) b | None -> false} =
  let l = t.near in let n = Iarray.length l in
  choice_at t r i; choice_def t i; Keyed.best_range false (pair_one l) (near_difference t) (pair_two l) (i + 1) n;
  let b = Keyed.best false (pair_one l) (near_difference t) (pair_two l) (i + 1) n in
  if 0 <= b then begin pair_line l b; is_near_def t b (i + 1) (pair_two l b) end else ();
  b

(* {1 Step 12} *)

(* The point at place [k], with the area [a], comes before the one at place [j], or is it. *)
let[@def] is_first (t : tables) (size : int) (k : int) (a : int) (j : int) (other : int) =
  if t.a.keep = 1 then k <= j
  else if endless t other then not (endless t a) || k <= j
  else not (endless t a) && (off a size < off other size || (off a size = off other size && k <= j))

let (body_line @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.bodies}) :
    {u : unit | (let b = Iarray.Refined.get r.bodies i in b.point = kept t (i + 1)) && Iarray.length r.bodies = Iarray.length t.bodies} =
  is_results_def t r; let b = Iarray.Refined.get r.bodies i in
  Fill.every_at (is_body t) r.bodies i 0 (Iarray.length t.bodies); is_body_def t i b

type pair_of_areas = { own : int; others : int }

(* A body that the point at place [j] chose keeps a point that chose it, and no other comes before. *)
let (kept_is @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.bodies})
    (size : {s : int | Vox_iarray.at t.bodies i === Some s})
    (j : int) (p : {p : census_point | Vox_iarray.at t.points j === Some p && Vox_iarray.at r.points j === Some (i + 1)}) :
    {a : pair_of_areas | (let b = Iarray.Refined.get r.bodies i in
      1 <= b.point && Vox_iarray.at r.points (b.point - 1) === Some (i + 1) && is_first t size (b.point - 1) a.own j a.others
      && measured t.a.unit p a.others && (match Vox_iarray.at t.points (b.point - 1) with Some k -> measured t.a.unit k a.own | None -> false))} =
  Vox_iarray.at_outside t.points j; let n = Iarray.length t.points in let body = i + 1 in
  body_line t r i; kept_def t body; choice_at t r j; area_is t j p; loss_def t j; place_def j; difference_is t j body; item_def t.bodies i; Vox_iarray.at_get t.bodies i;
  best_means false (choice t) (loss t) place body n j;
  let k = Keyed.best false (choice t) (loss t) place body n in
  choice_at t r k; Vox_iarray.at_get t.points k; area_is t k (Iarray.Refined.get t.points k); loss_def t k; place_def k; difference_is t k body;
  is_first_def t size k (point_area t k) j (point_area t j);
  { own = point_area t k; others = point_area t j }

(* A body keeps no point, or one that chose it. *)
let (kept_meets @ total) (t : accepted) (r : {r : results | is_results t r}) (i : {i : int | 0 <= i && i < Iarray.length r.bodies}) :
    {u : unit | (let b = Iarray.Refined.get r.bodies i in b.point = 0 || (1 <= b.point && Vox_iarray.at r.points (b.point - 1) === Some (i + 1)))} =
  body_line t r i; kept_def t (i + 1); let n = Iarray.length t.points in
  Keyed.best_range false (choice t) (loss t) place (i + 1) n;
  let k = Keyed.best false (choice t) (loss t) place (i + 1) n in
  if 0 <= k then choice_at t r k else ()
