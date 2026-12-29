(* What a question is refused for, said a second time by what is outside, from the last of a list to its first. Nothing of the definition is used but the types
   of the question. *)
open Bigint
open Common_plain
open Asked_spec

let[@def] off (low : t) (v : t) (high : t) : bool = v < low || high < v
let[@def] off_known (low : t) (v : t option) (high : t) : bool = match v with Some v -> off low v high | None -> false
let[@def] rec amount_of (l : ('a : immutable_data) list) : t = match l with [] -> 0Z | _ :: r -> amount_of r + 1Z

let[@def] bad_stored (v : t option) : bool = off_known 0Z v 65_535Z
let[@def] rec bad_scene (l : pixel list) : bool =
  match l with [] -> false | p :: r -> bad_scene r || bad_stored p.heat || bad_stored p.b7 || bad_stored p.b6 || bad_stored p.b5 || bad_stored p.b4 || bad_stored p.b3 || bad_stored p.b2 || bad_stored p.b1
let[@def] bad_moment (v : t) : bool = off (-100_000_000_000_000Z) v 100_000_000_000_000Z
(* A time outside its range, or one that is not later than the one before it. *)
let[@def] rec bad_times (l : image list) : bool = match l with [] -> false | i :: r -> bad_times r || bad_moment i.taken || (match r with [] -> false | n :: _ -> n.taken <= i.taken)
let[@def] bad_measure (v : t option) : bool = off_known (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z
let[@def] rec bad_fours (l : four list) : bool =
  match l with [] -> false | v :: r -> bad_fours r || bad_measure v.upper_right || bad_measure v.upper_left || bad_measure v.lower_right || bad_measure v.lower_left
let[@def] rec bad_weather (l : image list) : bool = match l with [] -> false | i :: r -> bad_weather r || bad_fours i.quantities
let[@def] bad_far (v : t) : bool = off (-1_000_000_000_000Z) v 1_000_000_000_000Z
let[@def] bad_place (p : place) : bool = bad_far p.left || bad_far p.right || bad_far p.below || bad_far p.above || p.right <= p.left || p.above <= p.below
let[@def] rec some_outside (p : place) (l : pixel list) : bool = match l with [] -> false | v :: r -> some_outside p r || v.x < p.left || p.right < v.x || v.y < p.below || p.above < v.y

(* Zone [z] stands [times_there z l] times in the list. *)
let[@def] rec times_there (z : t) (l : t list) : t = match l with [] -> 0Z | w :: r -> times_there z r + (if w = z then 1Z else 0Z)
let[@def] rec bad_zones (l : t list) : bool = match l with [] -> false | z :: r -> bad_zones r || off 1Z z 100Z || 1Z <= times_there z r
let[@def] rec zones_with (l : forest list) : t list = match l with [] -> [] | f :: r -> f.zone :: zones_with r

(* A way from node [i] of [n] that goes back, stays or leads out of the table. *)
let[@def] bad_way (n : t) (i : t) (k : t) : bool = k <= i || n <= k
let[@def] bad_node (n : t) (i : t) (v : node) : bool =
  match v with
  | Leaf v -> off (-1_000_000_000_000Z) v 1_000_000_000_000Z
  | Split s -> off 0Z s.feature 25Z || off (-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z || bad_way n i s.at_most || bad_way n i s.beyond
let[@def] rec bad_nodes (n : t) (i : t) (l : node list) : bool = match l with [] -> false | v :: r -> bad_nodes n (i + 1Z) r || bad_node n i v
(* How many ways lead to node [k], and whether one of the nodes 1 to [n] has none or more than one. *)
let[@def] rec times_named (k : t) (l : node list) : t =
  match l with [] -> 0Z | v :: r -> times_named k r + (match v with Leaf _ -> 0Z | Split s -> (if s.at_most = k then 1Z else 0Z) + (if s.beyond = k then 1Z else 0Z))
let[@def] rec some_misnamed (n : t) (l : node list) : bool = 0Z < n && (times_named n l <> 1Z || some_misnamed (n - 1Z) l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] bad_tree (v : tree) : bool = off 1Z (amount_of v.nodes) 100_000Z || bad_nodes (amount_of v.nodes) 0Z v.nodes || some_misnamed (amount_of v.nodes - 1Z) v.nodes
let[@def] rec bad_trees (l : tree list) : bool = match l with [] -> false | v :: r -> bad_trees r || bad_tree v
let[@def] rec bad_forests (l : forest list) : bool = match l with [] -> false | f :: r -> bad_forests r || off 1Z (amount_of f.trees) 1_000Z || bad_trees f.trees
let[@def] bad_scale (s : scale) : bool = off 1Z s.a 1_000_000_000Z || off 1Z s.b 1_000_000_000Z

(* Size, Scene, Time, Weather, Place, Zone, Tree and Scale. *)
let[@def] checks_of (q : question) : check list =
  [ { code = 11Z; holds_ = 101Z <= amount_of q.images || 21Z <= amount_of q.zones || 21Z <= amount_of q.forests }; { code = 12Z; holds_ = bad_scene q.pixels }; { code = 13Z; holds_ = bad_moment q.time || bad_times q.images };
    { code = 14Z; holds_ = bad_weather q.images }; { code = 15Z; holds_ = bad_place q.place || some_outside q.place q.pixels }; { code = 16Z; holds_ = bad_zones q.zones || bad_zones (zones_with q.forests) };
    { code = 17Z; holds_ = bad_forests q.forests }; { code = 18Z; holds_ = bad_scale q.scale } ]
