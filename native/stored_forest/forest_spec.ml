(* Section 3 of rule_8.md: the evapotranspiration of a pixel from the stored trees. Definition, and also the code. *)
open Bigint
open Word_spec
open Asked_spec

(* {1 The weather of the day}  For each quantity and each cell the sum of the numbers that are there, and how many they are. *)

type held = { total : t; count : t }
type held_four = { h1 : held; h2 : held; h3 : held; h4 : held }
let[@def] with_number (h : held) (v : t option) : held = match v with None -> h | Some v -> { total = h.total + v; count = h.count + 1Z }
let[@def] rec with_image (day : held_four list) (l : four list) : held_four list =
  match day, l with
  | h :: d, v :: r -> { h1 = with_number h.h1 v.lower_left; h2 = with_number h.h2 v.lower_right; h3 = with_number h.h3 v.upper_left; h4 = with_number h.h4 v.upper_right } :: with_image d r
  | _ -> []
let[@def] nothing (u : unit) : held_four = let n = { total = 0Z; count = 0Z } in { h1 = n; h2 = n; h3 = n; h4 = n }
let[@def] rec nothings (n : t) : held_four list = if n <= 0Z then [] else nothing () :: nothings (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* From 12 hours before the pixel up to and without 12 hours behind it. *)
let[@def] is_of_day (time : t) (i : image) : bool = time - 43_200_000Z <= i.taken && i.taken < time + 43_200_000Z
let[@def] rec day_over (time : t) (l : image list) (day : held_four list) : held_four list = match l with [] -> day | i :: r -> day_over time r (if is_of_day time i then with_image day i.quantities else day)
let[@def] rec has_day (time : t) (l : image list) : bool = match l with [] -> false | i :: r -> is_of_day time i || has_day time r

(* {1 At the pixel}  [low] is above 0. *)

type fraction = { top : t; low : t }
type weights = { w1 : t; w2 : t; w3 : t; w4 : t }
let[@def] weights_of (p : place) (x : t) (y : t) : weights =
  { w1 = (p.right - x) * (p.above - y); w2 = (x - p.left) * (p.above - y); w3 = (p.right - x) * (y - p.below); w4 = (x - p.left) * (y - p.below) }
(* The sum of weight and mean so far, the sum of the weights, and whether a cell with a weight has no number. *)
type line = { sum : fraction; weight : t; lost : bool }
let[@def] with_cell (y : line) (w : t) (h : held) : line =
  if w = 0Z then y else if h.count = 0Z then { sum = y.sum; weight = y.weight; lost = true }
  else { sum = { top = y.sum.top * h.count + w * h.total * y.sum.low; low = y.sum.low * h.count }; weight = y.weight + w; lost = y.lost }
let[@def] between_four (leave : bool) (w : weights) (h : held_four) : fraction option =
  let y = with_cell (with_cell (with_cell (with_cell { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false } w.w1 h.h1) w.w2 h.h2) w.w3 h.h3) w.w4 h.h4 in
  if y.weight = 0Z || (y.lost && not leave) then None else Some { top = y.sum.top; low = y.sum.low * y.weight }

(* {1 The features}  [Part f] is a feature with the value f in billionths, and [Root] is feature 0. *)

type root = { red : t; near : t }
type feature_value = Root of root | Part of fraction
type bands = { v1 : t; v2 : t; v3 : t; v4 : t; v5 : t; v6 : t; v7 : t; v8 : t }
let[@def] bands_of (p : pixel) : bands option =
  match p.b1, p.b2, p.b3, p.b4 with
  | Some v1, Some v2, Some v3, Some v4 -> (match p.b5, p.b6, p.b7, p.heat with Some v5, Some v6, Some v7, Some v8 -> Some { v1; v2; v3; v4; v5; v6; v7; v8 } | _ -> None)
  | _ -> None
(* u : v of the rule, for two numbers that are not below 0. *)
let[@def] apart (u : t) (v : t) : feature_value = if u + v = 0Z then Part { top = 0Z; low = 1Z } else Part { top = (u - v) * 1_000_000_000Z; low = u + v }
let[@def] adjusted (red : t) (near : t) : feature_value = Part { top = 3Z * (near - red) * 1_000_000_000Z; low = 2Z * (near + red) + 1Z }
let[@def] brightness (v : bands) : feature_value =
  Part { top = (356Z * v.v1 + 130Z * v.v2 + 373Z * v.v3 + 85Z * v.v4 + 72Z * v.v5 - 18Z) * 1_000_000_000Z; low = 1_016Z }
let[@def] warmth (heat : t) : feature_value = Part { top = (341_802Z * heat + 14_900_000_000Z) * 10Z; low = 1Z }
let[@def] nine (v : bands) (l : feature_value list) : feature_value list =
  Root { red = v.v4; near = v.v5 } :: apart v.v5 v.v6 :: apart v.v5 v.v4 :: apart v.v3 v.v5 :: adjusted v.v4 v.v5 :: apart v.v6 v.v5 :: apart v.v5 v.v7 :: brightness v :: warmth v.v8 :: l
(* The quantities of the day at the pixel, or none when one is missing. *)
let[@def] rec quantities_at (leave : bool) (w : weights) (day : held_four list) : feature_value list option =
  match day with
  | [] -> Some []
  | h :: r -> (match between_four leave w h with None -> None | Some f -> (match quantities_at leave w r with None -> None | Some l -> Some (Part f :: l)))

(* {1 The trees} *)

let[@def] at_most_limit (f : feature_value) (limit : t) : bool = match f with Root r -> Root_spec.root_at_most r.red r.near limit | Part f -> f.top <= limit * f.low
let[@def] rec feature_at (n : t) (l : feature_value list) : feature_value = match l with [] -> Part { top = 0Z; low = 1Z } | f :: r -> if n <= 0Z then f else feature_at (n - 1Z) r
(* The leaf that the way to node [k] and from there leads to. [l] are the nodes from node [i] on: a way goes forward only. *)
let[@def] rec walk (features : feature_value list) (i : t) (k : t) (l : node list) : t option =
  match l with
  | [] -> None
  | v :: r -> if i < k then walk features (i + 1Z) k r else (match v with Leaf v -> Some v | Split s -> walk features (i + 1Z) (if at_most_limit (feature_at s.feature features) s.limit then s.at_most else s.beyond) r)
let[@def] rec over_trees (features : feature_value list) (l : tree list) (sum : t) : t =
  match l with [] -> sum | v :: r -> over_trees features r (match walk features 0Z 0Z v.nodes with Some n -> sum + n | None -> sum)
let[@def] rec trees_for (zone : t) (l : forest list) : tree list option = match l with [] -> None | f :: r -> if f.zone = zone then Some f.trees else trees_for zone r

(* {1 The answer}  For each pixel a number, a reason and the zone. *)

type told = { number : t option; why : t }
let[@def] without (why : t) : told = { number = None; why }
let[@def] pixel_told (q : question) (day : held_four list) (some : bool) (trees : tree list) (p : pixel) : told =
  match bands_of p with
  | None -> without 3Z
  | Some v ->
    if not some then without 4Z
    else (match quantities_at q.leave (weights_of q.place p.x p.y) day with
      | None -> without 5Z
      | Some l -> { number = Some (Cell_spec.nearest (over_trees (nine v l) trees 0Z * q.scale.a) (many trees * q.scale.b)); why = 0Z })
(* [front] is the pile of the values that are there. *)
let[@def] rec over_pixels (q : question) (day : held_four list) (some : bool) (trees : tree list) (zone : t) (l : pixel list) (front : t option list) : t option list =
  match l with [] -> onto front [] | p :: r -> let a = pixel_told q day some trees p in over_pixels q day some trees zone r (Some zone :: Some a.why :: a.number :: front)
let[@def] rec each_without (why : t) (zone : t option) (l : pixel list) (front : t option list) : t option list =
  match l with [] -> onto front [] | _ :: r -> each_without why zone r (zone :: Some why :: None :: front)
let[@def] figures (q : question) : t option list =
  match q.zones with
  | [] -> each_without 1Z None q.pixels []
  | zone :: _ -> (match trees_for zone q.forests with None -> each_without 2Z (Some zone) q.pixels [] | Some trees -> over_pixels q (day_over q.time q.images (nothings 17Z)) (has_day q.time q.images) trees zone q.pixels [])
