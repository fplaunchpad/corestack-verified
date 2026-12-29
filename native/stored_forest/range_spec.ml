(* Section 1 of rule_8.md and the refusals of section 3: whether each part is in its range. Definition, and also the code.
   The names are 11 Size, 12 Scene, 13 Time, 14 Weather, 15 Place, 16 Zone, 17 Tree and 18 Scale. *)
open Bigint
open Word_spec
open Asked_spec

let[@def] in_ (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] in_or_missing (low : t) (v : t option) (high : t) : bool = match v with None -> true | Some v -> in_ low v high

let[@def] stored_in (v : t option) : bool = in_or_missing 0Z v 65_535Z
let[@def] rec scenes_in (l : pixel list) : bool =
  match l with [] -> true | p :: r -> stored_in p.b1 && stored_in p.b2 && stored_in p.b3 && stored_in p.b4 && stored_in p.b5 && stored_in p.b6 && stored_in p.b7 && stored_in p.heat && scenes_in r
let[@def] time_in (v : t) : bool = in_ (-100_000_000_000_000Z) v 100_000_000_000_000Z
(* Each time is in its range and later than the one before it, which is [last]. *)
let[@def] rec times_rise (last : t) (l : image list) : bool = match l with [] -> true | i :: r -> last < i.taken && i.taken <= 100_000_000_000_000Z && times_rise i.taken r
let[@def] weather_in (v : t option) : bool = in_or_missing (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z
let[@def] rec fours_in (l : four list) : bool = match l with [] -> true | v :: r -> weather_in v.lower_left && weather_in v.lower_right && weather_in v.upper_left && weather_in v.upper_right && fours_in r
let[@def] rec weathers_in (l : image list) : bool = match l with [] -> true | i :: r -> fours_in i.quantities && weathers_in r
let[@def] far_in (v : t) : bool = in_ (-1_000_000_000_000Z) v 1_000_000_000_000Z
let[@def] place_in (p : place) : bool = far_in p.left && far_in p.right && far_in p.below && far_in p.above && p.left < p.right && p.below < p.above
let[@def] rec pixels_inside (p : place) (l : pixel list) : bool = match l with [] -> true | v :: r -> in_ p.left v.x p.right && in_ p.below v.y p.above && pixels_inside p r
let[@def] rec is_new (v : t) (l : t list) : bool = match l with [] -> true | w :: r -> v <> w && is_new v r
let[@def] rec zones_in (l : t list) : bool = match l with [] -> true | z :: r -> in_ 1Z z 100Z && is_new z r && zones_in r
let[@def] rec zones_of (l : forest list) : t list = match l with [] -> [] | f :: r -> f.zone :: zones_of r

(* Node [i] of a tree with [n] nodes. Both ways of a split lead to a node behind it, so no way comes back. *)
let[@def] node_in (n : t) (i : t) (v : node) : bool =
  match v with
  | Leaf v -> in_ (-1_000_000_000_000Z) v 1_000_000_000_000Z
  | Split s -> in_ 0Z s.feature 25Z && in_ (-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z && i < s.at_most && s.at_most < n && i < s.beyond && s.beyond < n
let[@def] rec nodes_in (n : t) (i : t) (l : node list) : bool = match l with [] -> true | v :: r -> node_in n i v && nodes_in n (i + 1Z) r
(* The nodes that are named by the splits, one after the other. *)
let[@def] rec children_of (l : node list) (front : t list) : t list =
  match l with [] -> front | v :: r -> children_of r (match v with Leaf _ -> front | Split s -> s.at_most :: s.beyond :: front)
type halves = { under : t list; over : t list }
let[@def] rec cut_at (m : t) (l : t list) (h : halves) : halves = match l with [] -> h | v :: r -> cut_at m r (if v < m then { under = v :: h.under; over = h.over } else { under = h.under; over = v :: h.over })
(* The list has each of the [size] numbers from [low] on once, and no other. *)
let[@def] rec each_once (low : t) (size : t) (l : t list) : bool =
  if size <= 0Z then (match l with [] -> true | _ -> false)
  else if size = 1Z then (match l with [ v ] -> v = low | _ -> false)
  else let half = size / 2Z in let h = cut_at (low + half) l { under = []; over = [] } in each_once low half h.under && each_once (low + half) (size - half) h.over
[@@decreases if size <= 0Z then 0Z else size]
let[@def] rec trees_in (l : tree list) : bool = match l with [] -> true | v :: r -> let n = many v.nodes in in_ 1Z n 100_000Z && nodes_in n 0Z v.nodes && each_once 1Z (n - 1Z) (children_of v.nodes []) && trees_in r
let[@def] rec forests_in (l : forest list) : bool = match l with [] -> true | f :: r -> in_ 1Z (many f.trees) 1_000Z && trees_in f.trees && forests_in r
let[@def] scale_in (s : scale) : bool = in_ 1Z s.a 1_000_000_000Z && in_ 1Z s.b 1_000_000_000Z

let[@def] refusal_of (q : question) : t =
  if not (many q.images <= 100Z && many q.zones <= 20Z && many q.forests <= 20Z) then 11Z else if not (scenes_in q.pixels) then 12Z
  else if not (time_in q.time && times_rise (-100_000_000_000_001Z) q.images) then 13Z else if not (weathers_in q.images) then 14Z else if not (place_in q.place && pixels_inside q.place q.pixels) then 15Z
  else if not (zones_in q.zones && zones_in (zones_of q.forests)) then 16Z else if not (forests_in q.forests) then 17Z else if not (scale_in q.scale) then 18Z else 0Z
