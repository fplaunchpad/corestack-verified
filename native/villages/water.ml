(* The code for part D. *)
open Values
open Tables
open Figures
open Results

let[@def] is_regions : pair iarray @ immutable total -> (int -> int -> bool) @ total stateless = fun l k v -> v = regions_of l k

(* [c] is the column with the bodies of the list [l]. *)
let (regions @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (l : {l : pair iarray | Iarray.length l <= Iarray.length room}) (c : Columns.name) (same : ((i : int) -> {u : unit | ((Columns.read t) c) i = pair_one l i}) @ total) :
    {r : int iarray | Iarray.length r = Iarray.length t.bodies + 1 && Fill.every (is_regions l) r 0 (Iarray.length t.bodies + 1)} =
  let n = Iarray.length l in
  let keys = Columns.column room t c n in
  let ones = Columns.column room t Columns.One n in
  By_key.sums_as (is_regions l) keys ones (Keyed.space room (Iarray.length t.bodies + 1)) (fun k v ->
    is_regions_def l k v; regions_of_def l k; By_key.count_def (pair_one l) k n;
    By_key.same_sum (item keys) (item ones) (pair_one l) By_key.one k n (fun i ->
      let x = Keyed.known ((Columns.is_column t) c) keys n i in Columns.is_column_def t c i x; same i; Columns.at t Columns.One ones i))

let[@def] is_area : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i v -> v = point_area t i
let[@def] is_near : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v -> v = By_key.count (pair_one t.near) k (Iarray.length t.near)
let[@def] is_difference : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i v -> v = near_difference t i
let[@def] is_loss : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i v -> v = loss t i
let[@def] is_kept : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t k v -> v = kept t k

(* The difference from the area [a] of the point at place [i]. *)
let[@inline] (from_area @ total) (t : tables) (i : int) (a : {a : int | a = point_area t i}) (body : int) : {d : int | d = difference t i body} =
  let b = get t.bodies (body - 1) in
  ghost_ (difference_def t i body; apart_def b 0; apart_def b a);
  if a = -1 then (if t.a.noarea = 1 then 4_000_000_000_000_000_000 else if b < 0 then 0 - b else b) else if b < a then a - b else b - a

let (areas_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) : {r : int iarray | Iarray.length r = Iarray.length t.points && Fill.every (is_area t) r 0 (Iarray.length t.points)} =
  Fill.tabulate (is_area t) (Iarray.length t.points) (fun i -> let v = point_area t i in ghost_ (is_area_def t i v); v) (Keyed.space room (Iarray.length t.points))

let (choices_of @ total) (t : {t : tables | census_right t}) (room : {p : int iarray | Columns.has_room t p})
    (areas : {r : int iarray | Iarray.length r = Iarray.length t.points && Fill.every (is_area t) r 0 (Iarray.length t.points)}) :
    {r : int iarray | Iarray.length r = Iarray.length t.points && Fill.every (is_choice t) r 0 (Iarray.length t.points)} =
  let n = Iarray.length t.near in let m = Iarray.length t.points in
  let ones = Columns.column room t Columns.Near_one n in
  let twos = Columns.column room t Columns.Near_two n in
  let unit = Columns.column room t Columns.One n in
  let blank = Keyed.space room (m + 1) in
  let count = By_key.sums_as (is_near t) ones unit blank (fun k v ->
    is_near_def t k v; By_key.count_def (pair_one t.near) k n;
    By_key.same_sum (item ones) (item unit) (pair_one t.near) By_key.one k n (fun i -> Columns.at t Columns.Near_one ones i; Columns.at t Columns.One unit i)) in
  let differences = Fill.tabulate (is_difference t) n (fun i ->
    ghost_ (census_right_def t; Bounds.pair_at t.near (Iarray.length t.points) (Iarray.length t.bodies) i; near_difference_def t i);
    let p = pair_one t.near i - 1 in
    let a = Keyed.known (is_area t) areas m p in
    ghost_ (is_area_def t p a);
    let v = from_area t p a (pair_two t.near i) in
    ghost_ (is_difference_def t i v); v) (Keyed.space room n) in
  let b = Keyed.bests false ones differences twos blank in
  Fill.tabulate (is_choice t) m (fun i ->
    let a = Keyed.known (is_area t) areas m i in
    let c = Keyed.known (is_near t) count (m + 1) (i + 1) in
    let l = Keyed.known (((((Keyed.is_best false) ones) differences) twos) n) b (m + 1) (i + 1) in
    ghost_ (is_area_def t i a; is_near_def t (i + 1) c; Keyed.is_best_def false ones differences twos n (i + 1) l; choice_def t i;
      Keyed.same_best false (item ones) (item differences) (item twos) (pair_one t.near) (near_difference t) (pair_two t.near) (i + 1) n (fun i ->
        Columns.at t Columns.Near_one ones i; Columns.at t Columns.Near_two twos i;
        let x = Keyed.known (is_difference t) differences n i in is_difference_def t i x));
    let v = if a = -1 && t.a.noarea = 1 && c <> 1 then 0 else if l < 0 then 0 else pair_two t.near l in
    ghost_ (is_choice_def t i v); v) (Keyed.space room m)

let (kept_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p})
    (areas : {r : int iarray | Iarray.length r = Iarray.length t.points && Fill.every (is_area t) r 0 (Iarray.length t.points)})
    (choices : {r : int iarray | Iarray.length r = Iarray.length t.points && Fill.every (is_choice t) r 0 (Iarray.length t.points)}) :
    {r : int iarray | Iarray.length r = Iarray.length t.bodies + 1 && Fill.every (is_kept t) r 0 (Iarray.length t.bodies + 1)} =
  let n = Iarray.length t.points in let m = Iarray.length t.bodies + 1 in
  let losses = Fill.tabulate (is_loss t) n (fun i ->
    let a = Keyed.known (is_area t) areas n i in
    let c = Keyed.known (is_choice t) choices n i in
    ghost_ (is_area_def t i a; is_choice_def t i c; loss_def t i);
    let v = if t.a.keep = 1 then 0 else from_area t i a c in
    ghost_ (is_loss_def t i v); v) (Keyed.space room n) in
  let places = Columns.column room t Columns.Place n in
  let b = Keyed.bests false choices losses places (Keyed.space room m) in
  Fill.tabulate (is_kept t) m (fun k ->
    let l = Keyed.known (((((Keyed.is_best false) choices) losses) places) n) b m k in
    ghost_ (Keyed.is_best_def false choices losses places n k l; kept_def t k;
      Keyed.same_best false (item choices) (item losses) (item places) (choice t) (loss t) place k n (fun i ->
        let x = Keyed.known (is_choice t) choices n i in is_choice_def t i x;
        let y = Keyed.known (is_loss t) losses n i in is_loss_def t i y; Columns.at t Columns.Place places i));
    let v = l + 1 in
    ghost_ (is_kept_def t k v); v) b

let (bodies_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (like : {a : body iarray | Iarray.length a = Iarray.length t.bodies})
    (kepts : {r : int iarray | Iarray.length r = Iarray.length t.bodies + 1 && Fill.every (is_kept t) r 0 (Iarray.length t.bodies + 1)}) :
    {r : body iarray | Iarray.length r = Iarray.length t.bodies && Fill.every (is_body t) r 0 (Iarray.length t.bodies)} =
  let n = Iarray.length t.bodies in let m = n + 1 in
  let sheds = regions t room t.body_watersheds Columns.Body_watersheds_one (fun i -> Columns.read_def t Columns.Body_watersheds_one i) in
  let places = regions t room t.body_villages Columns.Body_villages_one (fun i -> Columns.read_def t Columns.Body_villages_one i) in
  Fill.tabulate (is_body t) n (fun i ->
    let k = i + 1 in
    let a = Keyed.known (is_regions t.body_watersheds) sheds m k in
    let b = Keyed.known (is_regions t.body_villages) places m k in
    let p = Keyed.known (is_kept t) kepts m k in
    ghost_ (is_regions_def t.body_watersheds k a; is_regions_def t.body_villages k b; is_kept_def t k p);
    let v = { in_watersheds = a; in_villages = b; point = p } in
    ghost_ (is_body_def t i v); v) like
