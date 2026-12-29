(* The way of a pixel through a tree as a list of nodes, and feature 0 beside the numbers above and below the real root. *)
open Bigint
open Word_spec
open Asked_spec
open Range_spec
open Reading_laws
open Plain_range
open Plain_forest
open Range_laws
open Lead_laws
open Side_laws
open Walk_laws

(* {1 The way}  [way] begins at node [k], at each split it goes on as the pixel answers the question, and it ends at a leaf. *)

let[@def] rec is_way (q : question) (p : pixel) (l : node list) (k : t) (way : t list) : bool =
  match way with
  | [] -> false
  | i :: r -> i = k && (match node_at l k with None -> false | Some (Leaf _) -> (match r with [] -> true | _ :: _ -> false) | Some (Split s) -> is_way q p l (sent_to q p s) r)
let[@def] rec last_of (way : t list) : t = match way with [] -> 0Z | i :: r -> (match r with [] -> i | _ :: _ -> last_of r)
(* Each node of the way stands behind the one before it, and before node [n]. *)
let[@def] rec goes_forward (n : t) (way : t list) : bool = match way with [] -> true | i :: r -> i < n && (match r with [] -> true | j :: _ -> i < j) && goes_forward n r

let (good_tree @ total) (v : {v : tree | not (bad_tree v)}) : {u : unit | is_tree v.nodes} = bad_tree_def v; is_tree_def v.nodes; amount_is v.nodes; off_def 1Z (amount_of v.nodes) 100_000Z; nodes_are (many v.nodes) 0Z v.nodes
let (sent_on @ total) (q : question) (p : pixel) (l : {l : node list | is_tree l}) (k : {k : t | 0Z <= k}) (s : {s : split | node_at l k === Some (Split s)}) : {u : unit | k < sent_to q p s && sent_to q p s < many l} =
  is_tree_def l; node_good (many l) 0Z l k; node_in_def (many l) k (Split s); sent_to_def q p s
let rec (way_there @ total) (q : question) (p : pixel) (l : {l : node list | is_tree l}) (k : {k : t | 0Z <= k && k < many l}) :
    {w : t list | is_way q p l k w && goes_forward (many l) w && k <= last_of w && last_of w < many l && is_leaf (node_at l (last_of w)) && leads q p l k (last_of w) && (match w with i :: _ -> i = k | [] -> false)} =
  is_tree_def l; node_good (many l) 0Z l k; leads_def q p l k k; is_leaf_def (node_at l k);
  match node_at l k with
  | Some (Split s) -> sent_on q p l k s; let r = way_there q p l (sent_to q p s) in let w = k :: r in is_way_def q p l k w; last_of_def w; goes_forward_def (many l) w; leads_def q p l k (last_of r); w
  | Some (Leaf _) | None -> let w = [ k ] in is_way_def q p l k w; is_way_def q p l k []; last_of_def w; goes_forward_def (many l) w; goes_forward_def (many l) []; w
[@@decreases many l - k]
let rec (one_way @ total) (q : question) (p : pixel) (l : node list) (k : t) (v : {v : t list | is_way q p l k v}) (w : {w : t list | is_way q p l k w}) : {u : unit | v === w} =
  is_way_def q p l k v; is_way_def q p l k w; match node_at l k, v, w with Some (Split s), _ :: r, _ :: x -> one_way q p l (sent_to q p s) r x | _ -> ()
(* The way from node 0, given: the only leaf of the pixel is at its end, and the tree gives the number of this leaf. *)
let (way_told @ total) (q : question) (p : pixel) (v : {v : tree | not (bad_tree v)}) :
    {w : t list | let l = v.nodes in let e = last_of w in is_way q p l 0Z w && goes_forward (amount_of l) w && 0Z <= e && e < amount_of l && is_leaf_of q p l e && leaves_among q p l (amount_of l) = 1Z && leaf_sum q p l (amount_of l) = number_of (node_at l e)} =
  good_tree v; let l = v.nodes in is_tree_def l; amount_is l; let w = way_there q p l 0Z in let e = last_of w in one_counted q p l e (many l); is_leaf_def (node_at l e); leads_is q p l e; w
(* Any other leaf is on the wrong side of a split. *)
let (no_other_leaf @ total) (q : question) (p : pixel) (v : {v : tree | not (bad_tree v)}) (w : {w : t list | is_way q p v.nodes 0Z w}) (i : {i : t | 0Z <= i && i < amount_of v.nodes && is_leaf_of q p v.nodes i}) : {u : unit | i = last_of w} =
  good_tree v; let l = v.nodes in is_tree_def l; let x = way_there q p l 0Z in one_way q p l 0Z w x; is_leaf_of_def q p l i; amount_is l; is_leaf_def (node_at l i); leads_is q p l i; leads_one q p l 0Z i (last_of x)

(* {1 The root}  D is the number below the root. The fraction u / v is not below 0, and s = 2 near + 1 - 2 limit / 10^9 is what is compared with the root of D. *)

let[@def] below_root (red : t) (near : t) : t = (2Z * near + 1Z) * (2Z * near + 1Z) - 8Z * (near - red)
let[@def] compared (near : t) (limit : t) : t = (2Z * near + 1Z) * 1_000_000_000Z - 2Z * limit
let (squares @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b && a <= b}) : {u : unit | a * a <= b * b} = let _ : {u : unit | 0Z <= (b - a) * (b + a)} = () in ()
let (times_up @ total) (a : t) (b : {b : t | a <= b}) (c : {c : t | 0Z <= c}) : {u : unit | a * c <= b * c} = let _ : {u : unit | 0Z <= (b - a) * c} = () in ()
let (root_same @ total) (red : t) (near : t) (limit : t) : {u : unit | root_above red near limit === (let s = compared near limit in 0Z < s && below_root red near * 1_000_000_000_000_000_000Z < s * s)} =
  root_above_def red near limit; compared_def near limit; below_root_def red near; let s = ghost_ (compared near limit) in
  let _ : {u : unit | s * s - below_root red near * 1_000_000_000_000_000_000Z = 4Z * (limit * limit - 1_000_000_000Z * (2Z * near + 1Z) * limit + 2_000_000_000_000_000_000Z * (near - red))} = () in ()
let (squared @ total) (a : t) (b : t) : {u : unit | (a * b) * (a * b) = (a * a) * (b * b)} = ()
(* When the feature is not above the limit, s is below each fraction whose square is above D, so it is at most the root. *)
let (never_below_0 @ total) (red : {r : t | 0Z <= r}) (near : t) : {u : unit | 0Z <= below_root red near} = below_root_def red near; let _ : {u : unit | below_root red near = (2Z * near - 1Z) * (2Z * near - 1Z) + 8Z * red} = () in ()
let (not_above_root @ total) (red : {r : t | 0Z <= r}) (near : t) (limit : {l : t | not (root_above red near l)}) (u : {u : t | 0Z <= u}) (v : {v : t | 0Z < v && below_root red near * (v * v) < u * u}) : {ok : unit | compared near limit * v < 1_000_000_000Z * u} =
  root_same red near limit; let s = compared near limit in let d = below_root red near in let e = 1_000_000_000Z in
  if s <= 0Z then begin times_up s 0Z v; never_below_0 red near; times_up 0Z v v; times_up 0Z d (v * v); (if u = 0Z then () else ()) end
  else if e * u <= s * v then begin squares (e * u) (s * v); squared e u; squared s v; times_up (s * s) (d * 1_000_000_000_000_000_000Z) (v * v) end else ()
(* When it is above the limit, s is above each fraction whose square is at most D, so it is above the root. *)
let (above_root @ total) (red : t) (near : t) (limit : {l : t | root_above red near l}) (u : {u : t | 0Z <= u}) (v : {v : t | 0Z < v && u * u <= below_root red near * (v * v)}) : {ok : unit | 1_000_000_000Z * u < compared near limit * v} =
  root_same red near limit; let s = compared near limit in let d = below_root red near in let e = 1_000_000_000Z in
  if s * v <= e * u then begin times_up 0Z s v; squares (s * v) (e * u); squared e u; squared s v; let _ : {ok : unit | 0Z < (s * s - d * 1_000_000_000_000_000_000Z) * (v * v)} = Weather_laws.up_product v v; Weather_laws.up_product (s * s - d * 1_000_000_000_000_000_000Z) (v * v) in () end else ()

(* {1 The names}  Of the nodes 1 to n - 1 of a tree that is not refused, each is named by one split, and once. *)
let (named_once @ total) (v : {v : tree | not (bad_tree v)}) (k : {k : t | 1Z <= k && k < amount_of v.nodes}) : {u : unit | times_named k v.nodes = 1Z} = bad_tree_def v; none_misnamed (amount_of v.nodes - 1Z) v.nodes k
(* The leaf that is on no wrong side is the one to which the answers lead. *)
let (sides_and_way @ total) (q : question) (p : pixel) (v : {v : tree | not (bad_tree v)}) (i : {i : t | 0Z <= i && i < amount_of v.nodes && is_leaf (node_at v.nodes i)}) : {u : unit | is_leaf_of q p v.nodes i === leads q p v.nodes 0Z i} =
  good_tree v; amount_is v.nodes; leads_is q p v.nodes i
