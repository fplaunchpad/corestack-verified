(* The leaf of a pixel, said by the way and said by the sides: following the answers from node 0 comes to a leaf exactly when no split has this leaf on its wrong side. It holds for
   a tree that is not refused, as there each node but node 0 is named once. *)
open Bigint
open Word_spec
open Asked_spec
open Range_spec
open Reading_laws
open Plain_range
open Plain_forest
open Range_laws
open Lead_laws

(* A tree that is not refused. *)
let[@def] is_tree (l : node list) : bool = 1Z <= many l && nodes_in (many l) 0Z l && not (some_misnamed (many l - 1Z) l)
let rec (node_good @ total) (n : t) (i : t) (l : {l : node list | nodes_in n i l}) (k : {k : t | 0Z <= k}) : {u : unit | match node_at l k with Some v -> node_in n (i + k) v && k < many l | None -> many l <= k} =
  nodes_in_def n i l; node_at_def l k; many_none l; match l with [] -> () | v :: r -> many_step v r; if k = 0Z then () else node_good n (i + 1Z) r (k - 1Z)

let (split_good @ total) (l : {l : node list | is_tree l}) (k : {k : t | 0Z <= k}) (s : {s : split | node_at l k === Some (Split s)}) : {u : unit | k < s.at_most && s.at_most < many l && k < s.beyond && s.beyond < many l} =
  is_tree_def l; node_good (many l) 0Z l k; node_in_def (many l) k (Split s)

(* {1 The one split that names a node} *)

let[@def] names (v : node option) (i : t) : bool = match v with Some (Split s) -> s.at_most = i || s.beyond = i | Some (Leaf _) | None -> false
let rec (none_misnamed @ total) (n : t) (l : {l : node list | not (some_misnamed n l)}) (k : {k : t | 1Z <= k && k <= n}) : {u : unit | times_named k l = 1Z} =
  some_misnamed_def n l; if k = n then () else none_misnamed (n - 1Z) l k
[@@decreases if n <= 0Z then 0Z else n]
let rec (times_there_is @ total) (i : t) (l : node list) (k : {k : t | 0Z <= k}) : {u : unit | 0Z <= times_named i l && (not (names (node_at l k) i) || 1Z <= times_named i l)} =
  times_named_def i l; node_at_def l k; names_def (node_at l k) i; match l with [] -> () | _ :: r -> if k = 0Z then times_there_is i r 0Z else times_there_is i r (k - 1Z)
let rec (one_names @ total) (i : t) (l : {l : node list | times_named i l = 1Z}) (j : {j : t | 0Z <= j && names (node_at l j) i}) (k : {k : t | 0Z <= k && names (node_at l k) i}) :
    {u : unit | j = k && (match node_at l j with Some (Split s) -> s.at_most <> s.beyond | _ -> true)} =
  times_named_def i l; node_at_def l j; node_at_def l k; names_def (node_at l j) i; names_def (node_at l k) i;
  match l with
  | [] -> ()
  | _ :: r -> (if j = 0Z then times_there_is i r 0Z else times_there_is i r (j - 1Z)); (if k = 0Z then () else times_there_is i r (k - 1Z)); if j = 0Z || k = 0Z then () else one_names i r (j - 1Z) (k - 1Z)
let rec (named_by @ total) (i : t) (l : {l : node list | 1Z <= times_named i l}) : {j : t | 0Z <= j && j < many l && names (node_at l j) i} =
  times_named_def i l; many_none l;
  match l with
  | [] -> 0Z
  | v :: r -> many_step v r; names_def (Some v) i; if names (Some v) i then (node_at_def l 0Z; 0Z) else begin many_none r; let j = named_by i r in node_at_def l (j + 1Z); j + 1Z end
(* The split in front of node [i]. *)
let (front_of @ total) (l : {l : node list | is_tree l}) (i : {i : t | 1Z <= i && i < many l}) : {j : t | 0Z <= j && j < i && names (node_at l j) i && times_named i l = 1Z} =
  is_tree_def l; none_misnamed (many l - 1Z) l i; let j = named_by i l in names_def (node_at l j) i; (match node_at l j with Some (Split s) -> split_good l j s | _ -> ()); j

(* {1 One step back}  What comes to node [i], or has it behind it, does so with the node [j] in front of it. *)

let (leads_forward @ total) (q : question) (p : pixel) (l : node list) (k : t) (i : {i : t | leads q p l k i}) : {u : unit | k <= i} = leads_def q p l k i
let rec (leads_back @ total) (q : question) (p : pixel) (l : {l : node list | is_tree l}) (k : {k : t | 0Z <= k}) (i : {i : t | k < i && leads q p l k i && times_named i l = 1Z}) (j : {j : t | 0Z <= j && names (node_at l j) i}) :
    {u : unit | k <= j && leads q p l k j && (match node_at l j with Some (Split s) -> sent_to q p s = i | _ -> false)} =
  leads_def q p l k i; leads_def q p l k j; names_def (node_at l k) i;
  match node_at l k with
  | Some (Split s) -> split_good l k s; let c = sent_to q p s in sent_to_def q p s; leads_forward q p l c i; if c = i then one_names i l j k else leads_back q p l c i j
  | _ -> ()
[@@decreases i - k]
let (behind_forward @ total) (l : node list) (k : t) (i : {i : t | is_behind l k i}) : {u : unit | k <= i} = is_behind_def l k i
let rec (behind_back @ total) (l : {l : node list | is_tree l}) (k : {k : t | 0Z <= k}) (i : {i : t | k < i && is_behind l k i && times_named i l = 1Z}) (j : {j : t | 0Z <= j && names (node_at l j) i}) : {u : unit | k <= j && is_behind l k j} =
  is_behind_def l k i; is_behind_def l k j; names_def (node_at l k) i;
  match node_at l k with
  | Some (Split s) ->
    split_good l k s; let c = if is_behind l s.at_most i then s.at_most else s.beyond in behind_forward l c i; if c = i then one_names i l j k else behind_back l c i j
  | _ -> ()
[@@decreases i - k]
let rec (behind_on @ total) (l : {l : node list | is_tree l}) (k : {k : t | 0Z <= k}) (j : {j : t | is_behind l k j}) (i : {i : t | names (node_at l j) i}) : {u : unit | k < i && is_behind l k i} =
  is_behind_def l k j; is_behind_def l k i; names_def (node_at l j) i;
  match node_at l k with
  | Some (Split s) ->
    split_good l k s;
    if k = j then begin is_behind_def l i i end else begin let c = if is_behind l s.at_most j then s.at_most else s.beyond in behind_forward l c j; behind_on l c j i end
  | _ -> ()
[@@decreases if k < j then j - k else 0Z]
(* All nodes are behind node 0. *)
let rec (all_behind @ total) (l : {l : node list | is_tree l}) (i : {i : t | 0Z <= i && i < many l}) : {u : unit | is_behind l 0Z i} =
  if i = 0Z then is_behind_def l 0Z 0Z else begin let j = front_of l i in all_behind l j; behind_on l 0Z j i end
[@@decreases i]

(* {1 Both say the same} *)

let rec (way_not_wrong @ total) (q : question) (p : pixel) (l : {l : node list | is_tree l}) (i : {i : t | 0Z <= i && i < many l && leads q p l 0Z i}) (k : {k : t | 0Z <= k}) : {u : unit | not_wrong q p l k i} =
  not_wrong_def q p l k i;
  match node_at l k with
  | Some (Split s) ->
    split_good l k s; sent_to_def q p s; let o = if is_above q p s.feature s.limit then s.at_most else s.beyond in
    if is_behind l o i then begin
      behind_forward l o i; let j = front_of l i in leads_back q p l 0Z i j; names_def (node_at l k) i;
      if o = i then one_names i l j k else begin behind_back l o i j; way_not_wrong q p l j k; not_wrong_def q p l k j end end
    else ()
  | _ -> ()
[@@decreases i]
let rec (way_never_wrong @ total) (q : question) (p : pixel) (l : {l : node list | is_tree l}) (i : {i : t | 0Z <= i && i < many l && leads q p l 0Z i}) (n : t) : {u : unit | never_wrong q p l n i} =
  never_wrong_def q p l n i; if n <= 0Z then () else begin way_not_wrong q p l i (n - 1Z); way_never_wrong q p l i (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (not_wrong_at @ total) (q : question) (p : pixel) (l : node list) (n : t) (i : {i : t | never_wrong q p l n i}) (k : {k : t | 0Z <= k && k < n}) : {u : unit | not_wrong q p l k i} =
  never_wrong_def q p l n i; if k = n - 1Z then () else not_wrong_at q p l (n - 1Z) i k
[@@decreases if n <= 0Z then 0Z else n]
let rec (sides_lead @ total) (q : question) (p : pixel) (l : {l : node list | is_tree l}) (i : {i : t | i < many l && never_wrong q p l (many l) i}) (k : {k : t | 0Z <= k && is_behind l k i}) : {u : unit | leads q p l k i} =
  is_behind_def l k i; leads_def q p l k i;
  if k = i then ()
  else match node_at l k with
    | Some (Split s) -> split_good l k s; not_wrong_at q p l (many l) i k; not_wrong_def q p l k i; sent_to_def q p s; let c = sent_to q p s in behind_forward l c i; sides_lead q p l i c
    | _ -> ()
[@@decreases if k < i then i - k else 0Z]
let (leads_is @ total) (q : question) (p : pixel) (l : {l : node list | is_tree l}) (i : {i : t | 0Z <= i && i < many l && is_leaf (node_at l i)}) : {u : unit | is_leaf_of q p l i === leads q p l 0Z i} =
  is_leaf_of_def q p l i; is_leaf_def (node_at l i); amount_is l; if leads q p l 0Z i then way_never_wrong q p l i (many l) else if never_wrong q p l (many l) i then begin all_behind l i; sides_lead q p l i 0Z end else ()
