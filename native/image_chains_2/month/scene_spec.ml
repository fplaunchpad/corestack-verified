(* Section 2 of rule_10.md, steps 1 to 3: the value of one scene, before the scale. Definition, and also the code. The weather of a day, the line between four cells,
   the features and the way through the trees are those of native/stored_forest. *)
open Bigint
open Word_spec
open Asked_spec
open Forest_spec
open Chain_spec

(* {1 The corners of a day} *)

let[@def] rec layer_in (j : t) (l : four list list) : four list = match l with [] -> [] | v :: r -> if j <= 0Z then v else layer_in (j - 1Z) r
(* The layers [j] up to [n] of one weather image, each as an image of its time. *)
let[@def] rec layers_from (w : weather) (j : t) (n : t) : image list = if n <= j then [] else { taken = w.given_at; quantities = layer_in j w.layers } :: layers_from w (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
(* One image: what the numbers of each corner add up to, and how many are there. *)
let[@def] image_sums (w : weather) (n : t) : held_four list = day_over w.given_at (layers_from w 0Z n) (nothings 17Z)
let[@def] is_of_scene (time : t) (w : weather) : bool = is_of_day time { taken = w.given_at; quantities = [] }
let[@def] rec has_images (time : t) (l : weather list) : bool = match l with [] -> false | w :: r -> is_of_scene time w || has_images time r
(* A corner is a line over the images of the day in which each has the weight 1. An image stands for the mean of its numbers of the corner. *)
type four_lines = { l1 : line; l2 : line; l3 : line; l4 : line }
let[@def] start (u : unit) : four_lines = let y = { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false } in { l1 = y; l2 = y; l3 = y; l4 = y }
let[@def] rec starts (n : t) : four_lines list = if n <= 0Z then [] else start () :: starts (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec with_sums (y : four_lines list) (d : held_four list) : four_lines list =
  match y, d with
  | y :: s, h :: r -> { l1 = with_cell y.l1 1Z h.h1; l2 = with_cell y.l2 1Z h.h2; l3 = with_cell y.l3 1Z h.h3; l4 = with_cell y.l4 1Z h.h4 } :: with_sums s r
  | _ -> []
let[@def] rec over_images (time : t) (n : t) (l : weather list) (y : four_lines list) : four_lines list =
  match l with [] -> y | w :: r -> over_images time n r (if is_of_scene time w then with_sums y (image_sums w n) else y)
(* A mean as a sum and a number: the fraction [total] / [count], and 0 and 0 when no number is there. *)
let[@def] mean_held (y : line) : held = if y.weight = 0Z then { total = 0Z; count = 0Z } else { total = y.sum.top; count = y.sum.low * y.weight }
let[@def] rec corners_of (l : four_lines list) : held_four list =
  match l with [] -> [] | y :: r -> { h1 = mean_held y.l1; h2 = mean_held y.l2; h3 = mean_held y.l3; h4 = mean_held y.l4 } :: corners_of r
let[@def] corners (c : chain) (time : t) : held_four list = corners_of (over_images time (c.side * c.side) c.weathers (starts 17Z))

(* {1 The value}  The sum over the trees. The mean is this over the number of trees, which is the same for all scenes. *)

(* The four centres are 0 and 10^9 to the right and upward. *)
let[@def] square (u : unit) : place = { left = 0Z; right = 1_000_000_000Z; below = 0Z; above = 1_000_000_000Z }
let[@def] pixel_of (c : chain) (s : scene) : pixel = { x = c.to_right; y = c.upward; b1 = s.n1; b2 = s.n2; b3 = s.n3; b4 = s.n4; b5 = s.n5; b6 = s.n6; b7 = s.n7; heat = s.n8 }
let[@def] value_of (c : chain) (trees : tree list) (s : scene) : t option =
  match bands_of (pixel_of c s) with
  | None -> None
  | Some v ->
    if not (has_images s.at c.weathers) then None
    else (match quantities_at c.leave (weights_of (square ()) c.to_right c.upward) (corners c s.at) with None -> None | Some l -> Some (over_trees (nine v l) trees 0Z))
