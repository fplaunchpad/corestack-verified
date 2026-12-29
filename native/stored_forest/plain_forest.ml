(* What is right for a pixel, said a second time. Nothing of the definition is used but the types of the question. *)
open Bigint
open Word_spec
open Asked_spec
open Plain_range

(* {1 The weather}  A cell is said by its side: right or left, upper or lower. *)

let[@def] cell_of_four (is_right : bool) (is_upper : bool) (v : four) : t option =
  if is_upper then (if is_right then v.upper_right else v.upper_left) else if is_right then v.lower_right else v.lower_left
(* Quantity [k] of an image, from 0 on. *)
let[@def] rec quantity (k : t) (l : four list) : four =
  match l with [] -> { lower_left = None; lower_right = None; upper_left = None; upper_right = None } | v :: r -> if k <= 0Z then v else quantity (k - 1Z) r
let[@def] in_day (time : t) (taken : t) : bool = not (off (-43_200_000Z) (taken - time) 43_199_999Z)
let[@def] rec images_in_day (time : t) (l : image list) : t = match l with [] -> 0Z | i :: r -> images_in_day time r + (if in_day time i.taken then 1Z else 0Z)
(* How many images of the day have quantity [k] in this cell, and what their numbers add up to. *)
let[@def] rec known_in (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : image list) : t =
  match l with [] -> 0Z | i :: r -> known_in time k is_right is_upper r + (if in_day time i.taken then (match cell_of_four is_right is_upper (quantity k i.quantities) with Some _ -> 1Z | None -> 0Z) else 0Z)
let[@def] rec total_in (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : image list) : t =
  match l with [] -> 0Z | i :: r -> total_in time k is_right is_upper r + (if in_day time i.taken then (match cell_of_four is_right is_upper (quantity k i.quantities) with Some v -> v | None -> 0Z) else 0Z)

(* The part of a cell: how wide and high the piece of the field on the other side of the pixel is. *)
let[@def] weight_in (q : place) (p : pixel) (is_right : bool) (is_upper : bool) : t = (if is_upper then p.y - q.below else q.above - p.y) * (if is_right then p.x - q.left else q.right - p.x)
type part = { heavy : t; adds : t; known : t }
let[@def] part_in (q : question) (p : pixel) (k : t) (is_right : bool) (is_upper : bool) : part =
  { heavy = weight_in q.place p is_right is_upper; adds = total_in q.time k is_right is_upper q.images; known = known_in q.time k is_right is_upper q.images }
let[@def] parts_of (q : question) (p : pixel) (k : t) : part list = [ part_in q p k false false; part_in q p k true false; part_in q p k false true; part_in q p k true true ]
let[@def] rec some_empty (l : part list) : bool = match l with [] -> false | c :: r -> some_empty r || (c.heavy <> 0Z && c.known = 0Z)
let[@def] rec all_empty (l : part list) : bool = match l with [] -> true | c :: r -> all_empty r && (c.heavy = 0Z || c.known = 0Z)
let[@def] is_missing (leave : bool) (l : part list) : bool = if leave then all_empty l else some_empty l
(* How far the quantity is above the limit, times the weights and the numbers of images: the sum of heavy (adds / known - limit), without its denominators. *)
let[@def] rec unders (l : part list) : t = match l with [] -> 1Z | c :: r -> if c.heavy = 0Z || c.known = 0Z then unders r else c.known * unders r
let[@def] rec excess (limit : t) (l : part list) : t = match l with [] -> 0Z | c :: r -> if c.heavy = 0Z || c.known = 0Z then excess limit r else c.known * excess limit r + c.heavy * (c.adds - limit * c.known) * unders r
(* One of the first [n] quantities has no value. *)
let[@def] rec one_missing (q : question) (p : pixel) (n : t) : bool = 0Z < n && (is_missing q.leave (parts_of q p (n - 1Z)) || one_missing q p (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]

(* {1 The features}  Whether feature [n] is above [limit] billionths. *)

let[@def] band (v : t option) : t = match v with Some v -> v | None -> 0Z
(* (u - v) / (u + v), and 0 when both are 0. *)
let[@def] apart_above (u : t) (v : t) (limit : t) : bool = if u = 0Z && v = 0Z then limit < 0Z else limit * u + limit * v < 1_000_000_000Z * u - 1_000_000_000Z * v
(* Feature 0 is the smaller x with x^2 - (2 near + 1) x + 2 (near - red) = 0. It is above the limit when the left side is above 0 at the limit, and the limit is in front of the
   lowest point, x = near + 1/2. *)
let[@def] root_above (red : t) (near : t) (limit : t) : bool =
  2Z * limit < 1_000_000_000Z * (2Z * near + 1Z) && 0Z < limit * limit - 1_000_000_000Z * (2Z * near + 1Z) * limit + 2_000_000_000_000_000_000Z * (near - red)
let[@def] is_above (q : question) (p : pixel) (n : t) (limit : t) : bool =
  if n = 0Z then root_above (band p.b4) (band p.b5) limit
  else if n = 1Z then apart_above (band p.b5) (band p.b6) limit
  else if n = 2Z then apart_above (band p.b5) (band p.b4) limit
  else if n = 3Z then apart_above (band p.b3) (band p.b5) limit
  else if n = 4Z then limit * (2Z * band p.b5 + 2Z * band p.b4 + 1Z) < 3_000_000_000Z * band p.b5 - 3_000_000_000Z * band p.b4
  else if n = 5Z then apart_above (band p.b6) (band p.b5) limit
  else if n = 6Z then apart_above (band p.b5) (band p.b7) limit
  else if n = 7Z then 1_016Z * limit < 1_000Z * (356_000_000Z * band p.b1 + 130_000_000Z * band p.b2 + 373_000_000Z * band p.b3 + 85_000_000Z * band p.b4 + 72_000_000Z * band p.b5 - 18_000_000Z)
  else if n = 8Z then limit < 3_418_020Z * band p.heat + 149_000_000_000Z
  else 0Z < excess limit (parts_of q p (n - 9Z))

(* {1 The trees}  No way is followed here. Each leaf is looked at beside each split of the tree. It is the leaf of the pixel when no split has it on the side to which the
   answer of the pixel does not lead. Whether a node is on a side is told by the names alone. *)

let[@def] rec node_at (l : node list) (k : t) : node option = match l with [] -> None | v :: r -> if k <= 0Z then Some v else node_at r (k - 1Z)
(* Node [i] is node [k], or is named by node [k] or by one that is behind it. *)
let[@def] rec is_behind (l : node list) (k : t) (i : t) : bool =
  k = i || (k < i && (match node_at l k with Some (Split s) -> (k < s.at_most && is_behind l s.at_most i) || (k < s.beyond && is_behind l s.beyond i) | Some (Leaf _) | None -> false))
[@@decreases if k < i then i - k else 0Z]
(* Node [i] is not on the wrong side of node [k]: behind its second name when the feature is at most the limit, or behind its first name when it is above. *)
let[@def] not_wrong (q : question) (p : pixel) (l : node list) (k : t) (i : t) : bool =
  match node_at l k with Some (Split s) -> not (is_behind l (if is_above q p s.feature s.limit then s.at_most else s.beyond) i) | Some (Leaf _) | None -> true
let[@def] rec never_wrong (q : question) (p : pixel) (l : node list) (n : t) (i : t) : bool = n <= 0Z || (not_wrong q p l (n - 1Z) i && never_wrong q p l (n - 1Z) i)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] is_leaf_of (q : question) (p : pixel) (l : node list) (i : t) : bool = match node_at l i with Some (Leaf _) -> never_wrong q p l (amount_of l) i | Some (Split _) | None -> false
(* The leaves of the pixel among the first [n] nodes: how many they are, and what their numbers add up to. *)
let[@def] rec leaves_among (q : question) (p : pixel) (l : node list) (n : t) : t = if n <= 0Z then 0Z else leaves_among q p l (n - 1Z) + (if is_leaf_of q p l (n - 1Z) then 1Z else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] number_of (v : node option) : t = match v with Some (Leaf v) -> v | Some (Split _) | None -> 0Z
let[@def] rec leaf_sum (q : question) (p : pixel) (l : node list) (n : t) : t = if n <= 0Z then 0Z else leaf_sum q p l (n - 1Z) + (if is_leaf_of q p l (n - 1Z) then number_of (node_at l (n - 1Z)) else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec trees_sum (q : question) (p : pixel) (l : tree list) : t = match l with [] -> 0Z | v :: r -> trees_sum q p r + leaf_sum q p v.nodes (amount_of v.nodes)
(* Over all forests with this zone. No two have one. *)
let[@def] rec trees_with (zone : t) (l : forest list) : t = match l with [] -> 0Z | f :: r -> trees_with zone r + (if f.zone = zone then amount_of f.trees else 0Z)
let[@def] rec zone_sum (q : question) (p : pixel) (zone : t) (l : forest list) : t = match l with [] -> 0Z | f :: r -> zone_sum q p zone r + (if f.zone = zone then trees_sum q p f.trees else 0Z)

(* {1 The answer} *)

let[@def] first_zone (q : question) : t option = match q.zones with [] -> None | z :: _ -> Some z
let[@def] is_unknown (v : t option) : bool = match v with None -> true | Some _ -> false
let[@def] some_unknown (p : pixel) : bool = is_unknown p.heat || is_unknown p.b1 || is_unknown p.b2 || is_unknown p.b3 || is_unknown p.b4 || is_unknown p.b5 || is_unknown p.b6 || is_unknown p.b7
let[@def] reason (q : question) (p : pixel) : t =
  match first_zone q with
  | None -> 1Z
  | Some z -> if times_there z (zones_with q.forests) = 0Z then 2Z else if some_unknown p then 3Z else if images_in_day q.time q.images = 0Z then 4Z else if one_missing q p 17Z then 5Z else 0Z
(* Both are the same number, or neither is one. *)
let[@def] is_same (v : t option) (w : t option) : bool = match v, w with Some v, Some w -> v = w | None, None -> true | _ -> false
let[@def] says_pixel (q : question) (p : pixel) (n : t option) (why : t option) (zone : t option) : bool =
  is_same zone (first_zone q) && is_same why (Some (reason q p))
  && (match n, zone with
    | Some n, Some z -> reason q p = 0Z && Plain.is_nearest (zone_sum q p z q.forests * q.scale.a) (trees_with z q.forests * q.scale.b) n
    | None, _ -> reason q p <> 0Z
    | Some _, None -> false)
(* Three values for each pixel, in their order, and nothing else. *)
let[@def] rec says_pixels (q : question) (l : pixel list) (a : t option list) : bool =
  match l, a with [], [] -> true | p :: r, n :: why :: zone :: rest -> says_pixel q p n why zone && says_pixels q r rest | _ -> false
let[@def] says_question (q : question) (a : t option list) : bool = match a with _ :: r -> says_pixels q q.pixels r | [] -> false
