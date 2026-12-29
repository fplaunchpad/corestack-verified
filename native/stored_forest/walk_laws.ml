(* The way through a tree: it ends in a leaf, and this leaf is the only one to which the answers of the pixel lead. *)
open Bigint
open Word_spec
open Asked_spec
open Range_spec
open Forest_spec
open Reading_laws
open Plain_range
open Plain_forest
open Range_laws
open Weather_laws
open Feature_laws

(* The nodes from [k] on. *)
let[@def] rec nodes_from (k : t) (l : node list) : node list = if k <= 0Z then l else match l with [] -> [] | _ :: r -> nodes_from (k - 1Z) r
let rec (node_on @ total) (l : node list) (k : {k : t | 0Z <= k}) : {u : unit | match nodes_from k l with [] -> many l <= k && node_at l k === None | v :: r -> k < many l && node_at l k === Some v && nodes_from (k + 1Z) l === r} =
  nodes_from_def k l; nodes_from_def (k + 1Z) l; node_at_def l k; many_none l; match l with [] -> () | v :: r -> many_step v r; if k = 0Z then nodes_from_def 0Z r else node_on r (k - 1Z)
let rec (node_good @ total) (n : t) (i : t) (l : {l : node list | nodes_in n i l}) (k : {k : t | 0Z <= k}) : {u : unit | match node_at l k with Some v -> node_in n (i + k) v && k < many l | None -> many l <= k} =
  nodes_in_def n i l; node_at_def l k; many_none l; match l with [] -> () | v :: r -> many_step v r; if k = 0Z then () else node_good n (i + 1Z) r (k - 1Z)

(* A tree that is not refused, and the features of the pixel for it. *)
let[@def] is_tree (l : node list) : bool = 1Z <= many l && nodes_in (many l) 0Z l
let[@def] is_pixel (q : question) (p : pixel) : bool = is_even q && is_stored p && is_inside q p
(* The next node, by both statements. It is behind this one and in the table. *)
let (next_is @ total) (q : question) (p : {p : pixel | is_pixel q p}) (f : {f : feature_value list | features_of q p === Some f}) (l : {l : node list | is_tree l}) (k : {k : t | 0Z <= k}) (s : {s : split | node_at l k === Some (Split s)}) :
    {u : unit | (if at_most_limit (feature_at s.feature f) s.limit then s.at_most else s.beyond) = sent_to q p s && k < sent_to q p s && sent_to q p s < many l} =
  is_tree_def l; is_pixel_def q p; node_good (many l) 0Z l k; node_in_def (many l) k (Split s); in__def 0Z s.feature 25Z; features_are q p s.feature s.limit; sent_to_def q p s

(* The leaf at the end: its place is given. *)
let rec (walk_is @ total) (q : question) (p : {p : pixel | is_pixel q p}) (f : {f : feature_value list | features_of q p === Some f}) (l : {l : node list | is_tree l}) (i : {i : t | 0Z <= i}) (k : {k : t | i <= k && k < many l}) :
    {e : t | k <= e && e < many l && walk f i k (nodes_from i l) === Some (number_of (node_at l e)) && leads q p l k e && (match node_at l e with Some (Leaf _) -> true | _ -> false)} =
  let r = nodes_from i l in walk_def f i k r; node_on l i; leads_def q p l k i;
  match r with
  | [] -> i
  | v :: _ ->
    if i < k then walk_is q p f l (i + 1Z) k
    else (match v with
      | Leaf _ -> number_of_def (node_at l i); i
      | Split s -> next_is q p f l i s; let e = walk_is q p f l (i + 1Z) (sent_to q p s) in leads_def q p l k e; e)
[@@decreases many l - i]
(* Two leaves to which the answers lead are one. *)
let[@def] is_leaf (v : node option) : bool = match v with Some (Leaf _) -> true | Some (Split _) | None -> false
let rec (leads_one @ total) (q : question) (p : pixel) (l : node list) (k : t) (i : {i : t | is_leaf (node_at l i) && leads q p l k i}) (j : {j : t | is_leaf (node_at l j) && leads q p l k j}) : {u : unit | i = j && k <= i} =
  leads_def q p l k i; leads_def q p l k j; is_leaf_def (node_at l i); is_leaf_def (node_at l j);
  if k = i then () else if k = j then () else match node_at l k with Some (Split s) -> leads_one q p l (sent_to q p s) i j | _ -> ()
[@@decreases if k < i then i - k else 0Z]
(* So one leaf is counted, and its number is the sum. *)
let rec (one_counted @ total) (q : question) (p : pixel) (l : node list) (e : {e : t | 0Z <= e && is_leaf (node_at l e) && leads q p l 0Z e}) (n : {n : t | 0Z <= n}) :
    {u : unit | leaves_among q p l n = (if e < n then 1Z else 0Z) && leaf_sum q p l n = (if e < n then number_of (node_at l e) else 0Z)} =
  leaves_among_def q p l n; leaf_sum_def q p l n; if n = 0Z then () else begin one_counted q p l e (n - 1Z); is_leaf_of_def q p l (n - 1Z); is_leaf_def (node_at l (n - 1Z)); if is_leaf_of q p l (n - 1Z) then leads_one q p l 0Z e (n - 1Z) else () end
[@@decreases n]
let (tree_is @ total) (q : question) (p : {p : pixel | is_pixel q p}) (f : {f : feature_value list | features_of q p === Some f}) (l : {l : node list | is_tree l}) :
    {e : t | 0Z <= e && e < many l && is_leaf (node_at l e) && leads q p l 0Z e && walk f 0Z 0Z l === Some (leaf_sum q p l (many l)) && leaves_among q p l (many l) = 1Z && leaf_sum q p l (many l) = number_of (node_at l e)} =
  is_tree_def l; nodes_from_def 0Z l; let e = walk_is q p f l 0Z 0Z in is_leaf_def (node_at l e); one_counted q p l e (many l); e

(* {1 A forest} *)

(* The number of the leaf that the definition comes to. *)
let[@def] leaf_given (f : feature_value list) (v : tree) : t = match walk f 0Z 0Z v.nodes with Some n -> n | None -> 0Z

let rec (trees_sum_is @ total) (q : question) (p : {p : pixel | is_pixel q p}) (f : {f : feature_value list | features_of q p === Some f}) (l : {l : tree list | trees_in l}) (sum : t) : {u : unit | over_trees f l sum = sum + trees_sum q p l} =
  over_trees_def f l sum; trees_sum_def q p l; trees_in_def l;
  match l with
  | [] -> ()
  | v :: r -> let n = many v.nodes in in__def 1Z n 100_000Z; is_tree_def v.nodes; amount_is v.nodes; let _ = tree_is q p f v.nodes in trees_sum_is q p f r (match walk f 0Z 0Z v.nodes with Some n -> sum + n | None -> sum)
let rec (no_such_zone @ total) (q : question) (p : pixel) (z : t) (l : {l : forest list | times_there z (zones_with l) = 0Z}) : {u : unit | trees_for z l === None && trees_with z l = 0Z && zone_sum q p z l = 0Z} =
  zones_with_def l; times_there_def z (zones_with l); trees_for_def z l; trees_with_def z l; zone_sum_def q p z l;
  match l with [] -> () | _ :: r -> new_is z (zones_with r); no_such_zone q p z r
let rec (zone_is @ total) (q : question) (p : pixel) (z : t) (l : {l : forest list | zones_in (zones_with l) && forests_in l}) :
    {u : unit | match trees_for z l with None -> times_there z (zones_with l) = 0Z | Some v -> times_there z (zones_with l) <> 0Z && trees_in v && 1Z <= many v && trees_with z l = many v && zone_sum q p z l = trees_sum q p v} =
  let y = zones_with l in zones_with_def l; zones_in_def y; forests_in_def l; times_there_def z y; trees_for_def z l; trees_with_def z l; zone_sum_def q p z l;
  match l with
  | [] -> ()
  | f :: r -> new_is f.zone (zones_with r); new_is z (zones_with r); amount_is f.trees; in__def 1Z (many f.trees) 1_000Z; if f.zone = z then no_such_zone q p z r else zone_is q p z r
