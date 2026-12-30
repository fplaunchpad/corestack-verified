(* The features of the pixel, its way through a tree, and the forests: both statements say the same. The laws are those of native/stored_forest with the weather of this rule in the
   place of the four numbers there. *)
open Bigint
open Asked_spec
open Forest_spec
open Range_spec
open Reading_laws
open Plain_range
open Plain_forest
open Range_laws
open Weather_laws
open Feature_laws
open Lead_laws
open Side_laws
open Walk_laws
open Day_asked
open Place_spec
open Day_spec
open Day_plain
open Day_weather

(* {1 The features} *)

let[@def] is_sound_day (c : day) : bool = 1Z <= (place_of c.spot).under && is_stored (pixel_of c (spread_at c))
(* [f] are the features of the pixel: each answers a question as the second statement does. *)
let[@def] features_at (c : day) : feature_value list option =
  match bands_of (pixel_of c (spread_at c)) with None -> None | Some v -> (match quantities_at c.leave (weights_at c) (quantities_from c (spread_at c) 0Z) with None -> None | Some l -> Some (nine v l))
let (land_is @ total) (c : day) : {u : unit | let p = pixel_of c (spread_at c) in some_unknown p === land_unknown c.bands && p.b1 === c.bands.b1 && p.b2 === c.bands.b2 && p.b3 === c.bands.b3 && p.b4 === c.bands.b4
    && p.b5 === c.bands.b5 && p.b6 === c.bands.b6 && p.b7 === c.bands.b7 && p.heat === c.bands.heat} =
  let p = pixel_of c (spread_at c) in pixel_of_def c (spread_at c); some_unknown_def p; land_unknown_def c.bands
let (numbers_are @ total) (c : {c : day | is_sound_day c}) (n : {n : t | 0Z <= n && n <= 25Z}) (limit : t) :
    {u : unit | match features_at c with None -> land_unknown c.bands || one_lost c 17Z | Some f -> not (land_unknown c.bands) && not (one_lost c 17Z) && at_most_limit (feature_at n f) limit === not (is_higher c n limit)} =
  let p = pixel_of c (spread_at c) in is_sound_day_def c; features_at_def c; bands_are p; land_is c; all_values c (if n < 9Z then 0Z else n - 9Z) limit; is_higher_def c n limit;
  match bands_of p with
  | None -> ()
  | Some v ->
    (match quantities_at c.leave (weights_at c) (quantities_from c (spread_at c) 0Z) with
      | None -> ()
      | Some l ->
        nine_are v l n;
        if n = 0Z then root_told v.v4 v.v5 limit else if n = 1Z then apart_is v.v5 v.v6 limit else if n = 2Z then apart_is v.v5 v.v4 limit else if n = 3Z then apart_is v.v3 v.v5 limit
        else if n = 4Z then adjusted_is v.v4 v.v5 limit else if n = 5Z then apart_is v.v6 v.v5 limit else if n = 6Z then apart_is v.v5 v.v7 limit else if n = 7Z then brightness_is v limit else if n = 8Z then warmth_is v.v8 limit else ())

(* {1 The way through a tree} *)

(* The node to which a split sends the pixel. *)
let[@def] goes_to (c : day) (s : split) : t = if is_higher c s.feature s.limit then s.beyond else s.at_most
(* The way of the pixel from node [k] comes to node [i]. *)
let[@def] rec comes_to (c : day) (l : node list) (k : t) (i : t) : bool =
  k = i || (k < i && (match node_at l k with Some (Split s) -> k < goes_to c s && comes_to c l (goes_to c s) i | Some (Leaf _) | None -> false))
[@@decreases if k < i then i - k else 0Z]
let (comes_forward @ total) (c : day) (l : node list) (k : t) (i : {i : t | comes_to c l k i}) : {u : unit | k <= i} = comes_to_def c l k i
let rec (comes_back @ total) (c : day) (l : {l : node list | is_tree l}) (k : {k : t | 0Z <= k}) (i : {i : t | k < i && comes_to c l k i && times_named i l = 1Z}) (j : {j : t | 0Z <= j && names (node_at l j) i}) :
    {u : unit | k <= j && comes_to c l k j && (match node_at l j with Some (Split s) -> goes_to c s = i | _ -> false)} =
  comes_to_def c l k i; comes_to_def c l k j; names_def (node_at l k) i;
  match node_at l k with
  | Some (Split s) -> split_good l k s; let m = goes_to c s in goes_to_def c s; comes_forward c l m i; if m = i then one_names i l j k else comes_back c l m i j
  | _ -> ()
[@@decreases i - k]
let rec (way_is_on @ total) (c : day) (l : {l : node list | is_tree l}) (i : {i : t | 0Z <= i && i < many l && comes_to c l 0Z i}) (k : {k : t | 0Z <= k}) : {u : unit | on_way c l k i} =
  on_way_def c l k i;
  match node_at l k with
  | Some (Split s) ->
    split_good l k s; goes_to_def c s; let o = if is_higher c s.feature s.limit then s.at_most else s.beyond in
    if is_behind l o i then begin
      behind_forward l o i; let j = front_of l i in comes_back c l 0Z i j; names_def (node_at l k) i;
      if o = i then one_names i l j k else begin behind_back l o i j; way_is_on c l j k; on_way_def c l k j end end
    else ()
  | _ -> ()
[@@decreases i]
let rec (way_all_on @ total) (c : day) (l : {l : node list | is_tree l}) (i : {i : t | 0Z <= i && i < many l && comes_to c l 0Z i}) (n : t) : {u : unit | all_on_way c l n i} =
  all_on_way_def c l n i; if n <= 0Z then () else begin way_is_on c l i (n - 1Z); way_all_on c l i (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (on_way_at @ total) (c : day) (l : node list) (n : t) (i : {i : t | all_on_way c l n i}) (k : {k : t | 0Z <= k && k < n}) : {u : unit | on_way c l k i} =
  all_on_way_def c l n i; if k = n - 1Z then () else on_way_at c l (n - 1Z) i k
[@@decreases if n <= 0Z then 0Z else n]
let rec (sides_come @ total) (c : day) (l : {l : node list | is_tree l}) (i : {i : t | i < many l && all_on_way c l (many l) i}) (k : {k : t | 0Z <= k && is_behind l k i}) : {u : unit | comes_to c l k i} =
  is_behind_def l k i; comes_to_def c l k i;
  if k = i then ()
  else match node_at l k with
    | Some (Split s) -> split_good l k s; on_way_at c l (many l) i k; on_way_def c l k i; goes_to_def c s; let m = goes_to c s in behind_forward l m i; sides_come c l i m
    | _ -> ()
[@@decreases if k < i then i - k else 0Z]
let (comes_is @ total) (c : day) (l : {l : node list | is_tree l}) (i : {i : t | 0Z <= i && i < many l && is_leaf (node_at l i)}) : {u : unit | is_its_leaf c l i === comes_to c l 0Z i} =
  is_its_leaf_def c l i; is_leaf_def (node_at l i); amount_is l; if comes_to c l 0Z i then way_all_on c l i (many l) else if all_on_way c l (many l) i then begin all_behind l i; sides_come c l i 0Z end else ()

(* The next node, by both statements. It is behind this one and in the table. *)
let (step_to @ total) (c : {c : day | is_sound_day c}) (f : {f : feature_value list | features_at c === Some f}) (l : {l : node list | is_tree l}) (k : {k : t | 0Z <= k}) (s : {s : split | node_at l k === Some (Split s)}) :
    {u : unit | (if at_most_limit (feature_at s.feature f) s.limit then s.at_most else s.beyond) = goes_to c s && k < goes_to c s && goes_to c s < many l} =
  is_tree_def l;  node_good (many l) 0Z l k; node_in_def (many l) k (Split s); in__def 0Z s.feature 25Z; numbers_are c s.feature s.limit; goes_to_def c s
(* The leaf at the end: its place is given. *)
let rec (way_is @ total) (c : {c : day | is_sound_day c}) (f : {f : feature_value list | features_at c === Some f}) (l : {l : node list | is_tree l}) (i : {i : t | 0Z <= i}) (k : {k : t | i <= k && k < many l}) :
    {e : t | k <= e && e < many l && walk f i k (nodes_from i l) === Some (number_of (node_at l e)) && comes_to c l k e && (match node_at l e with Some (Leaf _) -> true | _ -> false)} =
  let r = nodes_from i l in walk_def f i k r; node_on l i; comes_to_def c l k i;
  match r with
  | [] -> i
  | v :: _ ->
    if i < k then way_is c f l (i + 1Z) k
    else (match v with
      | Leaf _ -> number_of_def (node_at l i); i
      | Split s -> step_to c f l i s; let e = way_is c f l (i + 1Z) (goes_to c s) in comes_to_def c l k e; e)
[@@decreases many l - i]
(* Two leaves to which the answers lead are one. *)
let rec (comes_one @ total) (c : day) (l : node list) (k : t) (i : {i : t | is_leaf (node_at l i) && comes_to c l k i}) (j : {j : t | is_leaf (node_at l j) && comes_to c l k j}) : {u : unit | i = j && k <= i} =
  comes_to_def c l k i; comes_to_def c l k j; is_leaf_def (node_at l i); is_leaf_def (node_at l j);
  if k = i then () else if k = j then () else match node_at l k with Some (Split s) -> comes_one c l (goes_to c s) i j | _ -> ()
[@@decreases if k < i then i - k else 0Z]
(* So one leaf is counted, and its number is the sum. *)
let rec (one_leaf_counted @ total) (c : day) (l : {l : node list | is_tree l}) (e : {e : t | 0Z <= e && e < many l && is_leaf (node_at l e) && comes_to c l 0Z e}) (n : {n : t | 0Z <= n && n <= many l}) :
    {u : unit | its_leaves c l n = (if e < n then 1Z else 0Z) && its_sum c l n = (if e < n then number_of (node_at l e) else 0Z)} =
  its_leaves_def c l n; its_sum_def c l n; if n = 0Z then () else begin one_leaf_counted c l e (n - 1Z); is_its_leaf_def c l (n - 1Z); is_leaf_def (node_at l (n - 1Z)); if is_leaf (node_at l (n - 1Z)) then begin comes_is c l (n - 1Z); if comes_to c l 0Z (n - 1Z) then comes_one c l 0Z e (n - 1Z) else () end else () end
[@@decreases n]
let (its_tree @ total) (c : {c : day | is_sound_day c}) (f : {f : feature_value list | features_at c === Some f}) (l : {l : node list | is_tree l}) :
    {e : t | 0Z <= e && e < many l && is_leaf (node_at l e) && comes_to c l 0Z e && walk f 0Z 0Z l === Some (its_sum c l (many l)) && its_leaves c l (many l) = 1Z && its_sum c l (many l) = number_of (node_at l e)} =
  is_tree_def l; nodes_from_def 0Z l; let e = way_is c f l 0Z 0Z in is_leaf_def (node_at l e); one_leaf_counted c l e (many l); e

(* {1 A forest} *)

let rec (sums_are @ total) (c : {c : day | is_sound_day c}) (f : {f : feature_value list | features_at c === Some f}) (l : {l : tree list | trees_in l}) (sum : t) : {u : unit | over_trees f l sum = sum + sum_of_trees c l} =
  over_trees_def f l sum; sum_of_trees_def c l; trees_in_def l;
  match l with
  | [] -> ()
  | v :: r -> let n = many v.nodes in in__def 1Z n 100_000Z; is_tree_def v.nodes; amount_is v.nodes; Named_laws.named_is n v.nodes; let _ = its_tree c f v.nodes in sums_are c f r (match walk f 0Z 0Z v.nodes with Some n -> sum + n | None -> sum)
let rec (zone_absent @ total) (c : day) (z : t) (l : {l : forest list | times_there z (zones_with l) = 0Z}) : {u : unit | trees_for z l === None && trees_with z l = 0Z && sum_of_zone c z l = 0Z} =
  zones_with_def l; times_there_def z (zones_with l); trees_for_def z l; trees_with_def z l; sum_of_zone_def c z l;
  match l with [] -> () | _ :: r -> new_is z (zones_with r); zone_absent c z r
let rec (zone_has @ total) (c : day) (z : t) (l : {l : forest list | zones_in (zones_with l) && forests_in l}) :
    {u : unit | match trees_for z l with None -> times_there z (zones_with l) = 0Z | Some v -> times_there z (zones_with l) <> 0Z && trees_in v && 1Z <= many v && trees_with z l = many v && sum_of_zone c z l = sum_of_trees c v} =
  let y = zones_with l in zones_with_def l; zones_in_def y; forests_in_def l; times_there_def z y; trees_for_def z l; trees_with_def z l; sum_of_zone_def c z l;
  match l with
  | [] -> ()
  | f :: r -> new_is f.zone (zones_with r); new_is z (zones_with r); amount_is f.trees; in__def 1Z (many f.trees) 1_000Z; if f.zone = z then zone_absent c z r else zone_has c z r
