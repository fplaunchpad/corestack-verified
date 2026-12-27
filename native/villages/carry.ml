(* The code for the results of parts A and B, for tables that passed the first five checks. *)
open Values
open Tables
open Figures
open Results

(* {1 What the arrays hold} *)

(* The four counts of every village, with the number of the village as place. *)
type counts = { people_of_all : int iarray; literate_of_all : int iarray; sc_of_all : int iarray; st_of_all : int iarray }

let[@def] column_of (r : counts) (c : int) =
  if c = 0 then r.people_of_all else if c = 1 then r.literate_of_all else if c = 2 then r.sc_of_all else r.st_of_all

let[@def] is_counts_column (t : tables) (r : counts) (c : int) =
  Iarray.length (column_of r c) = Iarray.length t.villages + 1 && Fill.every ((People.is_count t) c) (column_of r c) 0 (Iarray.length t.villages + 1)

let[@def] is_counts (t : tables) (r : counts) =
  is_counts_column t r 0 && is_counts_column t r 1 && is_counts_column t r 2 && is_counts_column t r 3

type index = {c : int | 0 <= c && c <= 3}

let (count_in @ total) (t : tables) (r : {r : counts | is_counts t r}) (c : index) (k : {k : int | 0 <= k && k <= Iarray.length t.villages}) :
    {v : int | v = count t c k} =
  ghost_ (is_counts_def t r; is_counts_column_def t r c; column_of_def r c);
  let a = if c = 0 then r.people_of_all else if c = 1 then r.literate_of_all else if c = 2 then r.sc_of_all else r.st_of_all in
  let v = Keyed.known ((People.is_count t) c) a (Iarray.length t.villages + 1) k in
  ghost_ (People.is_count_def t c k v);
  v

let (counts_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) : {r : counts | is_counts t r} =
  let rows = if t.a.parts = 0 then People.fullest_of t room else Keyed.space room (Iarray.length t.villages + 1) in
  let a = People.count_of t room 0 rows in
  let b = People.count_of t room 1 rows in
  let c = People.count_of t room 2 rows in
  let d = People.count_of t room 3 rows in
  let r = { people_of_all = a; literate_of_all = b; sc_of_all = c; st_of_all = d } in
  ghost_ (is_counts_def t r; is_counts_column_def t r 0; is_counts_column_def t r 1; is_counts_column_def t r 2; is_counts_column_def t r 3;
    column_of_def r 0; column_of_def r 1; column_of_def r 2; column_of_def r 3);
  r

let[@def] is_home : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v -> v = home t k
let[@def] is_main : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v -> v = main_village t k
let[@def] is_covered : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v -> v = covered t k
let[@def] is_carried : tables @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun t c i v -> v = ((carried t) c) i
let[@def] is_joins : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i v -> v = joins t i
let[@def] is_stays_out : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i v -> v = stays_out t i
let[@def] is_gaps : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v -> v = gaps t k
let[@def] is_met : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v ->
  v = By_key.sum (overlap_watershed t) (joins t) k (Iarray.length t.overlaps)
let[@def] is_got : tables @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun t c k v ->
  v = By_key.sum (overlap_watershed t) ((carried t) c) k (Iarray.length t.overlaps)
let[@def] is_given : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v -> v = given t k

(* {1 The columns of the overlaps} *)

type sides = { of_watershed : int iarray; of_village : int iarray; of_area : int iarray }

let[@def] is_sides (t : tables) (s : sides) =
  let n : int = Iarray.length t.overlaps in
  Iarray.length s.of_watershed = n && Fill.every ((Columns.is_column t) Columns.Overlap_watershed) s.of_watershed 0 n
  && Iarray.length s.of_village = n && Fill.every ((Columns.is_column t) Columns.Overlap_village) s.of_village 0 n
  && Iarray.length s.of_area = n && Fill.every ((Columns.is_column t) Columns.Overlap_area) s.of_area 0 n

let (sides_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) : {s : sides | is_sides t s} =
  let n = Iarray.length t.overlaps in
  let of_watershed = Columns.column room t Columns.Overlap_watershed n in
  let of_village = Columns.column room t Columns.Overlap_village n in
  let of_area = Columns.column room t Columns.Overlap_area n in
  let s = { of_watershed; of_village; of_area } in
  ghost_ (is_sides_def t s); s

let (side_at @ total) (t : tables) (s : {s : sides | is_sides t s}) (i : {i : int | 0 <= i && i < Iarray.length t.overlaps}) :
    {u : unit | item s.of_watershed i = overlap_watershed t i && item s.of_village i = overlap_village t i && item s.of_area i = overlap_area t i} =
  is_sides_def t s;
  Columns.at t Columns.Overlap_watershed s.of_watershed i; Columns.at t Columns.Overlap_village s.of_village i;
  Columns.at t Columns.Overlap_area s.of_area i

let (home_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (s : {s : sides | is_sides t s}) :
    {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (is_home t) r 0 (Iarray.length t.villages + 1)} =
  let n = Iarray.length t.overlaps in let m = Iarray.length t.villages + 1 in
  ghost_ (is_sides_def t s);
  let b = Keyed.bests true s.of_village s.of_area s.of_watershed (Keyed.space room m) in
  Fill.tabulate (is_home t) m (fun k ->
    let i = Keyed.known (((((Keyed.is_best true) s.of_village) s.of_area) s.of_watershed) n) b m k in
    ghost_ (Keyed.is_best_def true s.of_village s.of_area s.of_watershed n k i; home_def t k;
      Keyed.same_best true (item s.of_village) (item s.of_area) (item s.of_watershed) (overlap_village t) (overlap_area t) (overlap_watershed t) k n
        (fun i -> side_at t s i));
    let v = if i < 0 then 0 else overlap_watershed t i in
    ghost_ (is_home_def t k v); v) b

let (main_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (s : {s : sides | is_sides t s}) :
    {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every (is_main t) r 0 (Iarray.length t.watersheds + 1)} =
  let n = Iarray.length t.overlaps in let m = Iarray.length t.watersheds + 1 in
  ghost_ (is_sides_def t s);
  let b = Keyed.bests true s.of_watershed s.of_area s.of_village (Keyed.space room m) in
  Fill.tabulate (is_main t) m (fun k ->
    let i = Keyed.known (((((Keyed.is_best true) s.of_watershed) s.of_area) s.of_village) n) b m k in
    ghost_ (Keyed.is_best_def true s.of_watershed s.of_area s.of_village n k i; main_village_def t k;
      Keyed.same_best true (item s.of_watershed) (item s.of_area) (item s.of_village) (overlap_watershed t) (overlap_area t) (overlap_village t) k n
        (fun i -> side_at t s i));
    let v = if i < 0 then 0 else overlap_village t i in
    ghost_ (is_main_def t k v); v) b

let (covered_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (s : {s : sides | is_sides t s}) :
    {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every (is_covered t) r 0 (Iarray.length t.watersheds + 1)} =
  let n = Iarray.length t.overlaps in
  ghost_ (is_sides_def t s);
  By_key.sums_as (is_covered t) s.of_watershed s.of_area (Keyed.space room (Iarray.length t.watersheds + 1)) (fun k v ->
    is_covered_def t k v; covered_def t k;
    By_key.same_sum (item s.of_watershed) (item s.of_area) (overlap_watershed t) (overlap_area t) k n (fun i -> side_at t s i))

(* {1 What each overlap carries} *)

let (takes @ total) (t : tables) (r : {r : counts | is_counts t r}) (k : {k : int | 0 <= k && k <= Iarray.length t.villages}) :
    {b : bool | b = takes_part t k} =
  ghost_ (takes_part_def t k);
  0 <= count_in t r 0 k && 0 <= count_in t r 1 k && 0 <= count_in t r 2 k && 0 <= count_in t r 3 k

let (carried_of @ total) (t : {t : tables | Bounds.fine t}) (room : {p : int iarray | Columns.has_room t p}) (r : {r : counts | is_counts t r}) (c : index)
    (homes : {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (is_home t) r 0 (Iarray.length t.villages + 1)})
    (sums : {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (People.is_overlapped t) r 0 (Iarray.length t.villages + 1)}) :
    {a : int iarray | Iarray.length a = Iarray.length t.overlaps && Fill.every ((is_carried t) c) a 0 (Iarray.length t.overlaps)} =
  let n = Iarray.length t.overlaps in let m = Iarray.length t.villages + 1 in
  Fill.tabulate ((is_carried t) c) n (fun i ->
    let k = overlap_village t i in let w = overlap_watershed t i in let p = overlap_area t i in
    ghost_ (Bounds.fine_def t; Bounds.overlap_at t i; carried_def t c i; portion_def t c w k p);
    let v =
      if takes t r k then begin
        let x = 100 * count_in t r c k in
        if t.a.carry = 0 then begin
          let area = get t.villages (k - 1) in
          let all = Keyed.known (People.is_overlapped t) sums m k in
          ghost_ (People.is_overlapped_def t k all; larger_def area all);
          floor x p (if area < all then all else area)
        end
        else if t.a.carry = 1 then x
        else begin
          let h = Keyed.known (is_home t) homes m k in
          ghost_ (is_home_def t k h);
          if h = w then x else 0
        end
      end else 0 in
    ghost_ (is_carried_def t c i v); v) (Keyed.space room n)

let (joins_of @ total) (t : {t : tables | Bounds.fine t}) (room : {p : int iarray | Columns.has_room t p}) (r : {r : counts | is_counts t r}) :
    {a : int iarray | Iarray.length a = Iarray.length t.overlaps && Fill.every (is_joins t) a 0 (Iarray.length t.overlaps)} =
  let n = Iarray.length t.overlaps in
  Fill.tabulate (is_joins t) n (fun i ->
    ghost_ (Bounds.fine_def t; Bounds.overlap_at t i; joins_def t i);
    let v = if takes t r (overlap_village t i) then 1 else 0 in
    ghost_ (is_joins_def t i v); v) (Keyed.space room n)

let (stays_out_of @ total) (t : {t : tables | Bounds.fine t}) (room : {p : int iarray | Columns.has_room t p}) (r : {r : counts | is_counts t r}) :
    {a : int iarray | Iarray.length a = Iarray.length t.overlaps && Fill.every (is_stays_out t) a 0 (Iarray.length t.overlaps)} =
  let n = Iarray.length t.overlaps in
  Fill.tabulate (is_stays_out t) n (fun i ->
    ghost_ (Bounds.fine_def t; Bounds.overlap_at t i; stays_out_def t i);
    let v = if takes t r (overlap_village t i) then 0 else 1 in
    ghost_ (is_stays_out_def t i v); v) (Keyed.space room n)

(* {1 What each region gets} *)

let (met_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (s : {s : sides | is_sides t s})
    (a : {a : int iarray | Iarray.length a = Iarray.length t.overlaps && Fill.every (is_joins t) a 0 (Iarray.length t.overlaps)}) :
    {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every (is_met t) r 0 (Iarray.length t.watersheds + 1)} =
  let n = Iarray.length t.overlaps in
  ghost_ (is_sides_def t s);
  By_key.sums_as (is_met t) s.of_watershed a (Keyed.space room (Iarray.length t.watersheds + 1)) (fun k v ->
    is_met_def t k v;
    By_key.same_sum (item s.of_watershed) (item a) (overlap_watershed t) (joins t) k n (fun i ->
      side_at t s i; let x = Keyed.known (is_joins t) a n i in is_joins_def t i x))

let (gaps_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (s : {s : sides | is_sides t s})
    (a : {a : int iarray | Iarray.length a = Iarray.length t.overlaps && Fill.every (is_stays_out t) a 0 (Iarray.length t.overlaps)}) :
    {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every (is_gaps t) r 0 (Iarray.length t.watersheds + 1)} =
  let n = Iarray.length t.overlaps in
  ghost_ (is_sides_def t s);
  By_key.sums_as (is_gaps t) s.of_watershed a (Keyed.space room (Iarray.length t.watersheds + 1)) (fun k v ->
    is_gaps_def t k v; gaps_def t k;
    By_key.same_sum (item s.of_watershed) (item a) (overlap_watershed t) (stays_out t) k n (fun i ->
      side_at t s i; let x = Keyed.known (is_stays_out t) a n i in is_stays_out_def t i x))

let (got_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (s : {s : sides | is_sides t s}) (c : index)
    (a : {a : int iarray | Iarray.length a = Iarray.length t.overlaps && Fill.every ((is_carried t) c) a 0 (Iarray.length t.overlaps)}) :
    {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every ((is_got t) c) r 0 (Iarray.length t.watersheds + 1)} =
  let n = Iarray.length t.overlaps in
  ghost_ (is_sides_def t s);
  By_key.sums_as ((is_got t) c) s.of_watershed a (Keyed.space room (Iarray.length t.watersheds + 1)) (fun k v ->
    is_got_def t c k v;
    By_key.same_sum (item s.of_watershed) (item a) (overlap_watershed t) ((carried t) c) k n (fun i ->
      side_at t s i; let x = Keyed.known ((is_carried t) c) a n i in is_carried_def t c i x))

let (given_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (s : {s : sides | is_sides t s})
    (a : {a : int iarray | Iarray.length a = Iarray.length t.overlaps && Fill.every ((is_carried t) 0) a 0 (Iarray.length t.overlaps)}) :
    {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (is_given t) r 0 (Iarray.length t.villages + 1)} =
  let n = Iarray.length t.overlaps in
  ghost_ (is_sides_def t s);
  By_key.sums_as (is_given t) s.of_village a (Keyed.space room (Iarray.length t.villages + 1)) (fun k v ->
    is_given_def t k v; given_def t k;
    By_key.same_sum (item s.of_village) (item a) (overlap_village t) ((carried t) 0) k n (fun i ->
      side_at t s i; let x = Keyed.known ((is_carried t) 0) a n i in is_carried_def t 0 i x))

(* {1 Results} *)

let[@inline] (share @ total) (a : {a : int | a <= 400_000_000_000_000}) (b : {b : int | b <= 2_000_000_000_000_000_000}) : {q : int | is_share a b q} =
  let q = Shares.share_of Rounding.Down Shares.Per_ten_thousand a b (-1) in
  ghost_ (is_share_def a b q); q

let (folk @ total) (p : {p : int | p <= 10_000_000_000_000}) (l : {p : int | p <= 10_000_000_000_000})
    (c : {p : int | p <= 10_000_000_000_000}) (d : {p : int | p <= 10_000_000_000_000}) : {f : folk | is_folk p l c d f} =
  let f = { people = p; literate = l; sc = c; st = d; literate_share = share l p; sc_share = share c p; st_share = share d p } in
  ghost_ (is_folk_def p l c d f); f

let (watersheds_of @ total) (t : {t : tables | Bounds.fine t}) (like : {a : watershed iarray | Iarray.length a = Iarray.length t.watersheds})
    (mains : {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every (is_main t) r 0 (Iarray.length t.watersheds + 1)})
    (areas : {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every (is_covered t) r 0 (Iarray.length t.watersheds + 1)})
    (met : {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every (is_met t) r 0 (Iarray.length t.watersheds + 1)})
    (gap : {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every (is_gaps t) r 0 (Iarray.length t.watersheds + 1)})
    (got0 : {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every ((is_got t) 0) r 0 (Iarray.length t.watersheds + 1)})
    (got1 : {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every ((is_got t) 1) r 0 (Iarray.length t.watersheds + 1)})
    (got2 : {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every ((is_got t) 2) r 0 (Iarray.length t.watersheds + 1)})
    (got3 : {r : int iarray | Iarray.length r = Iarray.length t.watersheds + 1 && Fill.every ((is_got t) 3) r 0 (Iarray.length t.watersheds + 1)}) :
    {r : watershed iarray | Iarray.length r = Iarray.length t.watersheds && Fill.every (is_watershed t) r 0 (Iarray.length t.watersheds)} =
  let n = Iarray.length t.watersheds in let m = n + 1 in
  Fill.tabulate (is_watershed t) n (fun i ->
    let k = i + 1 in
    let main = Keyed.known (is_main t) mains m k in
    let covered = Keyed.known (is_covered t) areas m k in
    let area = get t.watersheds i in
    let gaps = Keyed.known (is_gaps t) gap m k in
    let j = Keyed.known (is_met t) met m k in
    let x0 = Keyed.known ((is_got t) 0) got0 m k in
    let x1 = Keyed.known ((is_got t) 1) got1 m k in
    let x2 = Keyed.known ((is_got t) 2) got2 m k in
    let x3 = Keyed.known ((is_got t) 3) got3 m k in
    ghost_ (is_main_def t k main; is_covered_def t k covered; is_gaps_def t k gaps; is_met_def t k j;
      is_got_def t 0 k x0; is_got_def t 1 k x1; is_got_def t 2 k x2; is_got_def t 3 k x3;
      people_of_def t 0 k; people_of_def t 1 k; people_of_def t 2 k; people_of_def t 3 k;
      Bounds.people_at t 0 k; Bounds.people_at t 1 k; Bounds.people_at t 2 k; Bounds.people_at t 3 k;
      above_def area covered; above_def covered area);
    let folk = if j = 0 then folk (-1) (-1) (-1) (-1) else folk x0 x1 x2 x3 in
    let w = { main; opened = (if covered < area then area - covered else 0); doubled = (if area < covered then covered - area else 0); folk; gaps } in
    ghost_ (is_watershed_def t i w); w)
    like

let (overlap_shares_of @ total) (t : {t : tables | Bounds.fine t}) (room : {p : int iarray | Columns.has_room t p}) :
    {r : int iarray | Iarray.length r = Iarray.length t.overlaps && Fill.every (is_overlap_share t) r 0 (Iarray.length t.overlaps)} =
  let n = Iarray.length t.overlaps in
  Fill.tabulate (is_overlap_share t) n (fun i ->
    ghost_ (Bounds.fine_def t; Bounds.overlap_at t i; Bounds.watershed_at t (overlap_watershed t i - 1));
    let q = share (overlap_area t i) (get t.watersheds (overlap_watershed t i - 1)) in
    ghost_ (is_overlap_share_def t i q); q) (Keyed.space room n)

let (villages_of @ total) (t : {t : tables | Bounds.fine t}) (like : {a : village iarray | Iarray.length a = Iarray.length t.villages}) (r : {r : counts | is_counts t r})
    (homes : {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (is_home t) r 0 (Iarray.length t.villages + 1)})
    (gives : {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (is_given t) r 0 (Iarray.length t.villages + 1)}) :
    {r : village iarray | Iarray.length r = Iarray.length t.villages && Fill.every (is_village t) r 0 (Iarray.length t.villages)} =
  let n = Iarray.length t.villages in let m = n + 1 in
  Fill.tabulate (is_village t) n (fun i ->
    let k = i + 1 in
    let home = Keyed.known (is_home t) homes m k in
    let g = Keyed.known (is_given t) gives m k in
    let x0 = count_in t r 0 k in let x1 = count_in t r 1 k in let x2 = count_in t r 2 k in let x3 = count_in t r 3 k in
    ghost_ (Bounds.fine_def t; is_home_def t k home; is_given_def t k g; Bounds.count_at t 0 k; Bounds.count_at t 1 k; Bounds.count_at t 2 k; Bounds.count_at t 3 k;
      both_def t k; rest_def t k);
    let both_share = share (if x0 = -1 || x2 = -1 || x3 = -1 then -1 else x2 + x3) x0 in
    let v = { home; living = folk x0 x1 x2 x3; both_share; rest = (if t.a.carry = 1 || x0 = -1 then -1 else 100 * x0 - g) } in
    ghost_ (is_village_def t i v); v)
    like
