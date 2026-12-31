(* Laws for a reader on the trees, in the numbers of a node: what a node and a tree may be, the way at a split, what a tree adds, and when each of the features 0 to 8 is at most a
   limit. They speak of the definition alone, with no word of the second statement but [some_misnamed]. So they hold also where the two are changed alike. *)
open Bigint
open Asked_spec

(* {1 What a tree may be} *)

(* The node at place [i] of [n] in front of the others: a leaf from -10^9 to 10^9, or a split of feature 0 to 25 at a limit from -10^18 to 10^18, whose two nodes stand behind it in the tree. *)
let (node_told @ total) (n : t) (i : t) (r : node list) (leaf : t) (s : split) :
    {ok : unit | Range_spec.nodes_in n i [] && Range_spec.nodes_in n i (Leaf leaf :: r) === ((0Z - 1_000_000_000Z) <= leaf && leaf <= 1_000_000_000Z && Range_spec.nodes_in n (i + 1Z) r)
      && Range_spec.nodes_in n i (Split s :: r) === (0Z <= s.feature && s.feature <= 25Z && (0Z - 1_000_000_000_000_000_000Z) <= s.limit && s.limit <= 1_000_000_000_000_000_000Z
        && i < s.at_most && s.at_most < n && i < s.beyond && s.beyond < n && Range_spec.nodes_in n (i + 1Z) r)} =
  Range_spec.nodes_in_def n i []; Range_spec.nodes_in_def n i (Leaf leaf :: r); Range_spec.nodes_in_def n i (Split s :: r); Range_spec.node_in_def n i (Leaf leaf); Range_spec.node_in_def n i (Split s);
  Range_spec.in__def (-1_000_000_000Z) leaf 1_000_000_000Z; Range_spec.in__def 0Z s.feature 25Z; Range_spec.in__def (-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z
let[@def] rec length (l : ('a : immutable_data) list) : t = match l with [] -> 0Z | _ :: r -> 1Z + length r
let rec (length_is @ total) (l : ('a : immutable_data) list) : {u : unit | length l = many l && 0Z <= length l} = length_def l; Reading_laws.many_none l; match l with [] -> () | v :: r -> Reading_laws.many_step v r; length_is r
(* A tree has 1 to 100,000 nodes, and the splits name each node but the first once. A forest has 1 to 1,000 trees. *)
let (tree_told @ total) (v : tree) (r : tree list) :
    {ok : unit | let n = length v.nodes in Range_spec.trees_in [] && Range_spec.trees_in (v :: r) === (1Z <= n && n <= 100_000Z && Range_spec.nodes_in n 0Z v.nodes && not (Plain_range.some_misnamed (n - 1Z) v.nodes) && Range_spec.trees_in r)} =
  Range_spec.trees_in_def []; Range_spec.trees_in_def (v :: r); length_is v.nodes; let n = many v.nodes in Range_spec.in__def 1Z n 100_000Z; if Range_spec.nodes_in n 0Z v.nodes then Named_laws.named_is n v.nodes else ()
let (forest_told @ total) (f : forest) (r : forest list) :
    {ok : unit | let n = length f.trees in Range_spec.forests_in [] && Range_spec.forests_in (f :: r) === (1Z <= n && n <= 1_000Z && Range_spec.trees_in f.trees && Range_spec.forests_in r)} =
  Range_spec.forests_in_def []; Range_spec.forests_in_def (f :: r); length_is f.trees; Range_spec.in__def 1Z (many f.trees) 1_000Z

(* {1 The way through a tree} *)

(* [walk f i k l] has the nodes [l] from node [i] on, and node [k] is the next one of the way. A node in front of it is passed over, a leaf ends the way, and a split goes on to its first node when
   the feature is at most the limit, and else to its second. *)
let (way_told @ total) (f : Forest_spec.feature_value list) (i : t) (k : t) (leaf : t) (s : split) (r : node list) :
    {ok : unit | (i < k || Forest_spec.walk f i k (Leaf leaf :: r) === Some leaf) && (not (i < k) || Forest_spec.walk f i k (Leaf leaf :: r) === Forest_spec.walk f (i + 1Z) k r) && (not (i < k) || Forest_spec.walk f i k (Split s :: r) === Forest_spec.walk f (i + 1Z) k r)
      && (i < k || Forest_spec.walk f i k (Split s :: r) === Forest_spec.walk f (i + 1Z) (if Forest_spec.at_most_limit (Forest_spec.feature_at s.feature f) s.limit then s.at_most else s.beyond) r)} =
  Forest_spec.walk_def f i k (Leaf leaf :: r); Forest_spec.walk_def f i k (Split s :: r)
(* Each tree adds the leaf of its way, which begins at node 0, once. *)
let (tree_adds @ total) (f : Forest_spec.feature_value list) (v : tree) (r : tree list) (sum : t) :
    {ok : unit | Forest_spec.over_trees f [] sum = sum && Forest_spec.over_trees f (v :: r) sum = Forest_spec.over_trees f r (match Forest_spec.walk f 0Z 0Z v.nodes with Some leaf -> sum + leaf | None -> sum)} =
  Forest_spec.over_trees_def f [] sum; Forest_spec.over_trees_def f (v :: r) sum

(* {1 The features} *)

(* When each of features 0 to 8 is at most a limit in billionths, in the eight stored numbers. Two bands u and v have (u - v) / (u + v), or 0 when both are 0. Feature 0 is above x when s = 2 B5 + 1 - 2 x is
   above 0 and its square above (2 B5 - 1)^2 + 8 B4. *)
let (features_told @ total) (v : Forest_spec.bands) (l : Forest_spec.feature_value list) (limit : t) :
    {ok : unit | let two (a : t) (b : t) : bool = if a + b = 0Z then 0Z <= limit else (a - b) * 1_000_000_000Z <= limit * (a + b) in let is (n : t) = Forest_spec.at_most_limit (Forest_spec.feature_at n (Forest_spec.nine v l)) limit in
      let b1 = v.Forest_spec.v1 in let b2 = v.Forest_spec.v2 in let b3 = v.Forest_spec.v3 in let b4 = v.Forest_spec.v4 in let b5 = v.Forest_spec.v5 in let b6 = v.Forest_spec.v6 in let b7 = v.Forest_spec.v7 in
      let s0 = 1_000_000_000Z * (2Z * b5 + 1Z) - 2Z * limit in is 0Z === not (0Z < s0 && 1_000_000_000_000_000_000Z * ((2Z * b5 - 1Z) * (2Z * b5 - 1Z) + 8Z * b4) < s0 * s0)
      && is 1Z === two b5 b6 && is 2Z === two b5 b4 && is 3Z === two b3 b5 && is 4Z === (3Z * (b5 - b4) * 1_000_000_000Z <= limit * (2Z * (b5 + b4) + 1Z)) && is 5Z === two b6 b5 && is 6Z === two b5 b7
      && is 7Z === ((356Z * b1 + 130Z * b2 + 373Z * b3 + 85Z * b4 + 72Z * b5 - 18Z) * 1_000_000_000Z <= limit * 1_016Z) && is 8Z === ((341_802Z * v.Forest_spec.v8 + 14_900_000_000Z) * 10Z <= limit)} =
  let b3 = v.Forest_spec.v3 in let b4 = v.Forest_spec.v4 in let b5 = v.Forest_spec.v5 in let b6 = v.Forest_spec.v6 in let b7 = v.Forest_spec.v7 in
  let pair (a : t) (b : t) : {ok : unit | Forest_spec.at_most_limit (Forest_spec.apart a b) limit === (if a + b = 0Z then 0Z <= limit else (a - b) * 1_000_000_000Z <= limit * (a + b))} = Forest_spec.apart_def a b; Forest_spec.at_most_limit_def (Forest_spec.apart a b) limit in
  Feature_laws.nine_are v l 0Z; Feature_laws.root_told b4 b5 limit; Plain_forest.root_above_def b4 b5 limit;
  (let n = ghost_ (1_000_000_000Z * (2Z * b5 + 1Z)) in let _ : {ok : unit | (n - 2Z * limit) * (n - 2Z * limit) = n * n - 4Z * (n * limit) + 4Z * (limit * limit)} = () in
   let _ : {ok : unit | n * n = 1_000_000_000_000_000_000Z * ((2Z * b5 - 1Z) * (2Z * b5 - 1Z)) + 8_000_000_000_000_000_000Z * b5} = () in ());
  Feature_laws.nine_are v l 1Z; pair b5 b6; Feature_laws.nine_are v l 2Z; pair b5 b4; Feature_laws.nine_are v l 3Z; pair b3 b5; Feature_laws.nine_are v l 4Z; Forest_spec.adjusted_def b4 b5; Forest_spec.at_most_limit_def (Forest_spec.adjusted b4 b5) limit;
  Feature_laws.nine_are v l 5Z; pair b6 b5; Feature_laws.nine_are v l 6Z; pair b5 b7; Feature_laws.nine_are v l 7Z; Forest_spec.brightness_def v; Forest_spec.at_most_limit_def (Forest_spec.brightness v) limit;
  Feature_laws.nine_are v l 8Z; Forest_spec.warmth_def v.Forest_spec.v8; Forest_spec.at_most_limit_def (Forest_spec.warmth v.Forest_spec.v8) limit
