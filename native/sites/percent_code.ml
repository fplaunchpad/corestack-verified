(* The code for the percentiles of a map: its known values as a list, the places that are asked for, and the figures from what stands there. *)
open Number_spec
open Pixel_spec
open Pixel_code
open Order_code
module View = Vox_string_view

(* A map with values in the range of the rule and not too many pixels. *)
let[@def] fair (m : map) : bool = 0 <= m.n && m.n <= 1_000_000_000 && -10_000_000_000_000 <= m.low && m.high <= 10_000_000_000_000

(* {1 The known values}  Of the pixels from [i] on: the list, how many they are, and between which numbers they lie. *)

type gathered = { l : int list; c : int; lo : int; hi : int }
let[@def] is_gathered (b : bytes) (m : map) (i : int) (g : gathered) : bool @ ghost = ghost_ (
  g.l === listed b m i && 0 <= g.c && g.c <= m.n - i && size g.l = Bigint.of_int g.c && sum b m Pixels i = Bigint.of_int g.c
  && (g.c = 0 || (-10_000_000_000_000 <= g.lo && g.lo <= g.hi && g.hi <= 10_000_000_000_000 && within g.l g.lo g.hi)))
let rec (wider @ total) (l : int list) (lo : int) (hi : {h : int | within l lo h}) (a : {a : int | a <= lo}) (z : {z : int | hi <= z}) : {u : unit | within l a z} =
  within_def l lo hi; within_def l a z; match l with [] -> () | _ :: later -> wider later lo hi a z
let rec (gather @ total) (s : string) (m : {m : map | fair m}) (i : {i : int | 0 <= i && i <= m.n}) (g : {g : gathered | is_gathered (View.contents s) m i g}) : {g : gathered | is_gathered (View.contents s) m 0 g} =
  if i = 0 then g
  else begin
    let j = i - 1 in let v = seen_of s m j in let b = ghost_ (View.contents s) in
    ghost_ (is_gathered_def b m i g; listed_def b m j; sum_def b m Pixels j; term_of_def b m Pixels j; seen_def b m j; fair_def m);
    if v = missing then begin ghost_ (is_gathered_def b m j g); gather s m j g end
    else begin
      let lo = if g.c = 0 || v < g.lo then v else g.lo in let hi = if g.c = 0 || g.hi < v then v else g.hi in
      let h = { l = v :: g.l; c = g.c + 1; lo; hi } in
      ghost_ (is_gathered_def b m j h; size_def h.l; size_def g.l; within_def h.l lo hi; within_def g.l lo hi; if g.c = 0 then (match g.l with [] -> () | _ :: later -> size_above later) else wider g.l g.lo g.hi lo hi);
      gather s m j h end end
[@@decreases let i : int = i in if 0 < i then i else 0]
let (gathered @ total) (s : string) (m : {m : map | fair m}) : {g : gathered | is_gathered (View.contents s) m 0 g} =
  let g = { l = []; c = 0; lo = 0; hi = 0 } in let b = ghost_ (View.contents s) in
  ghost_ (is_gathered_def b m m.n g; listed_def b m m.n; sum_def b m Pixels m.n; size_def []; fair_def m); gather s m m.n g

(* {1 The places of a percentile}  Number q of the order and the one behind it, or the last one twice. *)

type two = { q : int; r : Bigint.t }
let (steps_of @ total) (c : {c : int | 1 <= c && c <= 1_000_000_000}) (p : {p : Bigint.t | Bigint.( <= ) 0Z p && Bigint.( <= ) p 100Z}) :
    {t : two | let steps = Bigint.mul (Bigint.sub (Bigint.of_int c) 1Z) p in Bigint.of_int t.q = Bigint.div steps 100Z && t.r = Bigint.modulo steps 100Z && 0 <= t.q && t.q < c && (t.q < c - 1 || t.r = 0Z)} =
  let n = Bigint.of_int (c - 1) in let steps = Bigint.mul n p in
  let q = Bigint.div steps 100Z in let r = Bigint.modulo steps 100Z in
  ghost_ (let _ : {u : unit | Bigint.( <= ) 0Z steps} = () in let _ : {u : unit | Bigint.( <= ) steps (Bigint.mul n 100Z)} = () in ());
  match Bigint.to_int_opt q with Some q -> { q; r } | None -> { q = 0; r }
let[@def] rec fair_percents (l : Bigint.t list) : bool = match l with [] -> true | p :: later -> Bigint.( <= ) 0Z p && Bigint.( <= ) p 100Z && fair_percents later
let[@def] rec are_places (c : int) (l : Bigint.t list) (ks : int list) : bool =
  match l, ks with
  | [], [] -> true
  | p :: l, k :: j :: ks -> Bigint.equal (Bigint.of_int k) (Bigint.div (Bigint.mul (Bigint.sub (Bigint.of_int c) 1Z) p) 100Z) && j = (if k < c - 1 then k + 1 else k) && are_places c l ks
  | _ -> false
let rec (places @ total) (c : {c : int | 1 <= c && c <= 1_000_000_000}) (l : {l : Bigint.t list | fair_percents l}) : {ks : int list | asked ks (Bigint.of_int c) && are_places c l ks} =
  ghost_ (fair_percents_def l; are_places_def c l []);
  match l with
  | [] -> ghost_ (asked_def [] (Bigint.of_int c)); []
  | p :: later ->
    let t = steps_of c p in let next = if t.q < c - 1 then t.q + 1 else t.q in let ks = places c later in
    ghost_ (asked_def (next :: ks) (Bigint.of_int c); asked_def (t.q :: next :: ks) (Bigint.of_int c); are_places_def c l (t.q :: next :: ks)); t.q :: next :: ks

(* The figure from the values at these places. *)
let (percentile_from @ total) (s : string) (m : map) (g : {g : gathered | is_gathered (View.contents s) m 0 g}) (c : {c : int | 1 <= c && c <= 1_000_000_000 && c = g.c})
    (p : {p : Bigint.t | Bigint.( <= ) 0Z p && Bigint.( <= ) p 100Z}) (k : {k : int | Bigint.equal (Bigint.of_int k) (Bigint.div (Bigint.mul (Bigint.sub (Bigint.of_int c) 1Z) p) 100Z)} @ ghost)
    (v : {v : int | at_place g.l (Bigint.of_int k) v}) (w : {w : int | at_place g.l (Bigint.of_int (if k < c - 1 then k + 1 else k)) w}) : {f : field | f === percentile (View.contents s) m p} =
  let b = ghost_ (View.contents s) in let t = steps_of c p in let here = Bigint.of_int v in
  ghost_ (is_gathered_def b m 0 g; percentile_def b m p; known_def b m; item_is g.l (Bigint.of_int k) v; item_is g.l (Bigint.of_int (if k < c - 1 then k + 1 else k)) w);
  if Bigint.equal t.r 0Z then Number (nearest here 100Z)
  else Number (nearest (Bigint.add (Bigint.mul 100Z here) (Bigint.mul (Bigint.sub (Bigint.of_int w) here) t.r)) 10_000Z)
let rec (from_places @ total) (s : string) (m : map) (g : {g : gathered | is_gathered (View.contents s) m 0 g}) (c : {c : int | 1 <= c && c <= 1_000_000_000 && c = g.c}) (l : {l : Bigint.t list | fair_percents l})
    (ks : {ks : int list | are_places c l ks} @ ghost) (vs : {vs : int list | placed g.l ks vs}) (rest : field list) : {r : field list | r === percentiles (View.contents s) m l rest} =
  let b = ghost_ (View.contents s) in ghost_ (fair_percents_def l; percentiles_def b m l rest; placed_def g.l ks vs; are_places_def c l ks);
  match l with
  | [] -> rest
  | p :: later ->
    match vs with
    | v :: w :: vs ->
      ghost_ (match ks with _ :: more -> placed_def g.l more (w :: vs) | [] -> ());
      let k = ghost_ (match ks with k :: _ -> k | [] -> 0) in
      let f = percentile_from s m g c p k v w in f :: from_places s m g c later (ghost_ (match ks with _ :: _ :: more -> more | _ -> [])) vs rest
    | _ -> ghost_ (match ks with _ :: more -> (match vs with _ :: v -> placed_def g.l more v | [] -> ()) | [] -> ()); []
(* Without a known pixel. *)
let rec (nothing_for @ total) (b : bytes @ ghost) (m : {m : map | known b m = 0Z} @ ghost) (l : Bigint.t list) (rest : field list) : {r : field list | r === percentiles b m l rest} =
  ghost_ (percentiles_def b m l rest);
  match l with [] -> rest | p :: later -> ghost_ (percentile_def b m p); Nothing :: nothing_for (ghost_ b) (ghost_ m) later rest

let (percentiles_of @ total) (s : string) (m : {m : map | fair m}) (l : {l : Bigint.t list | fair_percents l}) (rest : field list) : {r : field list | r === percentiles (View.contents s) m l rest} =
  let b = ghost_ (View.contents s) in let g = gathered s m in
  ghost_ (is_gathered_def b m 0 g; known_def b m; fair_def m; few_def g.l);
  if g.c = 0 then nothing_for (ghost_ b) (ghost_ m) l rest
  else begin
    let c = g.c in let ks = places c l in let vs = pick g.l g.lo g.hi ks in from_places s m g c l (ghost_ ks) vs rest end
