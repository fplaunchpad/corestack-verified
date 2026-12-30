(* Steps 1 to 3 of section 2 of rule_10.md a second time: whether a scene has a value, and what it is. Of the definition only the types of the question are used.
   What a feature is that comes from the eight numbers of the scene, and which nodes are behind which, is said by the second statement of native/stored_forest. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec
open Plain_forest

(* {1 A corner}  It is said by its side: right or left, upper or lower. [j] is the place of one of its numbers, from 0 on, and [k] the quantity. *)

let[@def] rec layer_said (j : t) (l : four list list) : four list = match l with [] -> [] | v :: r -> if j = 0Z then v else layer_said (j - 1Z) r
let[@def] number_said (j : t) (k : t) (is_right : bool) (is_upper : bool) (w : weather) : t option = cell_of_four is_right is_upper (quantity k (layer_said j w.layers))
(* One image: how many of its numbers from place [j] up to [n] are there, and what they add up to. *)
let[@def] number_there (j : t) (k : t) (is_right : bool) (is_upper : bool) (w : weather) : t = match number_said j k is_right is_upper w with Some _ -> 1Z | None -> 0Z
let[@def] number_adds (j : t) (k : t) (is_right : bool) (is_upper : bool) (w : weather) : t = match number_said j k is_right is_upper w with Some v -> v | None -> 0Z
let[@def] rec image_known (k : t) (is_right : bool) (is_upper : bool) (w : weather) (j : t) (n : t) : t = if n <= j then 0Z else number_there j k is_right is_upper w + image_known k is_right is_upper w (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let[@def] rec image_adds (k : t) (is_right : bool) (is_upper : bool) (w : weather) (j : t) (n : t) : t = if n <= j then 0Z else number_adds j k is_right is_upper w + image_adds k is_right is_upper w (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
(* The images of the day, each with the weight 1 and the mean of its numbers from place 0 up to [n]. *)
let[@def] rec images_told (time : t) (k : t) (is_right : bool) (is_upper : bool) (n : t) (l : weather list) : part list =
  match l with
  | [] -> []
  | w :: r -> let m = images_told time k is_right is_upper n r in if in_day time w.given_at then { heavy = 1Z; adds = image_adds k is_right is_upper w 0Z n; known = image_known k is_right is_upper w 0Z n } :: m else m
let[@def] rec members_known (l : part list) : t = match l with [] -> 0Z | m :: r -> members_known r + (if m.known = 0Z then 0Z else 1Z)
(* The mean of the means adds / known is one fraction: the product of all [known] times the sum of the means, over this product times the number of the means. *)
let[@def] corner (c : chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) : part =
  let l = images_told time k is_right is_upper (c.side * c.side) c.weathers in
  { heavy = (if is_upper then c.upward else 1_000_000_000Z - c.upward) * (if is_right then c.to_right else 1_000_000_000Z - c.to_right); adds = excess 0Z l; known = members_known l * unders l }
let[@def] four_corners (c : chain) (time : t) (k : t) : part list = [ corner c time k false false; corner c time k true false; corner c time k false true; corner c time k true true ]
(* One of the first [n] quantities has no value. *)
let[@def] rec some_missing (c : chain) (time : t) (n : t) : bool = 0Z < n && (is_missing c.leave (four_corners c time (n - 1Z)) || some_missing c time (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec no_weather (time : t) (l : weather list) : bool = match l with [] -> true | w :: r -> not (in_day time w.given_at) && no_weather time r

(* {1 The trees} *)

(* The scene as native/stored_forest has a pixel. Of the question there only the pixel counts for the features 0 to 8. *)
let[@def] seen_at (c : chain) (s : scene) : pixel = { x = c.to_right; y = c.upward; b1 = s.n1; b2 = s.n2; b3 = s.n3; b4 = s.n4; b5 = s.n5; b6 = s.n6; b7 = s.n7; heat = s.n8 }
let[@def] no_images (c : chain) (s : scene) : question =
  { leave = c.leave; scale = c.scale; time = s.at; place = { left = 0Z; right = 1_000_000_000Z; below = 0Z; above = 1_000_000_000Z }; zones = []; images = []; forests = []; pixels = [] }
let[@def] above (c : chain) (s : scene) (n : t) (limit : t) : bool = if 9Z <= n then 0Z < excess limit (four_corners c s.at (n - 9Z)) else is_above (no_images c s) (seen_at c s) n limit
(* A leaf is that of the scene when no split has it on the side to which the answer of the scene does not lead. *)
let[@def] fits_split (c : chain) (s : scene) (l : node list) (k : t) (i : t) : bool =
  match node_at l k with Some (Split v) -> not (is_behind l (if above c s v.feature v.limit then v.at_most else v.beyond) i) | Some (Leaf _) | None -> true
let[@def] rec fits_all (c : chain) (s : scene) (l : node list) (n : t) (i : t) : bool = n <= 0Z || (fits_split c s l (n - 1Z) i && fits_all c s l (n - 1Z) i)
[@@decreases if n <= 0Z then 0Z else n]
(* What the leaves of the scene among the first [n] nodes add up to. There is one in each tree. *)
let[@def] rec leaf_adds (c : chain) (s : scene) (l : node list) (n : t) : t =
  if n <= 0Z then 0Z
  else leaf_adds c s l (n - 1Z) + (match node_at l (n - 1Z) with Some (Leaf v) -> if fits_all c s l (Plain_range.amount_of l) (n - 1Z) then v else 0Z | Some (Split _) | None -> 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec trees_add (c : chain) (s : scene) (l : tree list) : t = match l with [] -> 0Z | v :: r -> trees_add c s r + leaf_adds c s v.nodes (Plain_range.amount_of v.nodes)

(* {1 One scene} *)

let[@def] has_value (c : chain) (s : scene) : bool = not (some_unknown (seen_at c s)) && not (no_weather s.at c.weathers) && not (some_missing c s.at 17Z)
