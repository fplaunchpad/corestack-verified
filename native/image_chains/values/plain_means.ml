(* Sections 4 and 5 of rule_9.md a second time: what the figures of the windows are. [r] are the values of an answer from the figure of a window on. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Chain_spec
open Plain_image

(* {1 The images of a window}  Their local day is one of its days. *)

let[@def] rec images_in (c : chain) (from : t) (behind : t) (l : shot list) : t = match l with [] -> 0Z | s :: r -> images_in c from behind r + flag (falls_in from behind c.zone s.time)
type of_image = First | Second | Of_index
let[@def] value_of (c : chain) (w : of_image) (s : shot) : Frac_spec.frac option = match w with First -> band_value c false s | Second -> band_value c true s | Of_index -> own_index c s
(* The values that are there. *)
let[@def] rec values_of (c : chain) (w : of_image) (from : t) (behind : t) (l : shot list) : Frac_spec.frac list =
  match l with
  | [] -> []
  | s :: r -> let more = values_of c w from behind r in if not (falls_in from behind c.zone s.time) then more else (match value_of c w s with None -> more | Some v -> v :: more)

(* {1 Means}  The sum of a list is [all_top] / [all_low], put together from the last one on. *)

let[@def] rec all_low (l : Frac_spec.frac list) : t = match l with [] -> 1Z | v :: r -> v.Frac_spec.low * all_low r
let[@def] rec all_top (l : Frac_spec.frac list) : t = match l with [] -> 0Z | v :: r -> v.Frac_spec.top * all_low r + v.Frac_spec.low * all_top r
let[@def] average (l : Frac_spec.frac list) : Frac_spec.frac = { Frac_spec.top = all_top l; low = all_low l * Plain_middle.size_of l }

(* {1 What is right for a window} *)

(* The figure is the whole number nearest to v a / b. *)
let[@def] rounded_right (c : chain) (v : Frac_spec.frac) (figure : t option) : bool = match figure with None -> false | Some r -> is_nearest (v.Frac_spec.top * c.scale.Asked_spec.a) (v.Frac_spec.low * c.scale.Asked_spec.b) r
let[@def] is_gone (v : t option) : bool = match v with None -> true | Some _ -> false
let[@def] is (v : t option) (w : t) : bool = match v with None -> false | Some v -> v = w
let[@def] means_right (c : chain) (from : t) (behind : t) (figure : t option) (why : t option) (n : t option) (k : t option) (m : t option) : bool =
  let u = values_of c First from behind c.shots in let v = values_of c Second from behind c.shots in let i = images_in c from behind c.shots in
  is n i && is k (Plain_middle.size_of u) && is m (Plain_middle.size_of v)
  && (if i = 0Z then is_gone figure && is why 1Z
      else match u, v with
        | [], _ | _, [] -> is_gone figure && is why 2Z
        | _ ->
          let p = average u in let q = average v in
          if c.strict && below_0 p q then is_gone figure && is why 3Z else if add_up_to_0 p q then is why 4Z && (if c.zeroed then is figure 0Z else is_gone figure) else is why 0Z && rounded_right c (quotient p q) figure)
(* The square of a fraction, and the first index with a given square, without its sign. *)
let[@def] squared (v : Frac_spec.frac) : Frac_spec.frac = { Frac_spec.top = v.Frac_spec.top * v.Frac_spec.top; low = v.Frac_spec.low * v.Frac_spec.low }
let[@def] rec squares (l : Frac_spec.frac list) : Frac_spec.frac list = match l with [] -> [] | v :: r -> squared v :: squares r
let[@def] unsigned (v : Frac_spec.frac) : Frac_spec.frac = if 0Z <= v.Frac_spec.top then v else { v with Frac_spec.top = -1Z * v.Frac_spec.top }
let[@def] rec with_square (w : Frac_spec.frac) (l : Frac_spec.frac list) : Frac_spec.frac = match l with [] -> { Frac_spec.top = 0Z; low = 1Z } | v :: r -> if v.Frac_spec.top * v.Frac_spec.top = w.Frac_spec.top && v.Frac_spec.low * v.Frac_spec.low = w.Frac_spec.low then unsigned v else with_square w r
(* The index whose square has place [j] among the squares. *)
let[@def] place_of_square (l : Frac_spec.frac list) (j : t) : Frac_spec.frac = with_square (Plain_middle.at_place (squares l) j (squares l)) l
(* [figure] is the whole number nearest to (tanh s + tanh t) / 2 a / b for the squares s and t in the middle, or it is not decided which one that is. The numbers of pair_spec.ml have
   the nearest number between them, and when they differ a half is within 10^-30: that is proved in ../lean. *)
let[@def] squared_right (c : chain) (l : Frac_spec.frac list) (figure : t option) (why : t option) : bool =
  let k = Plain_middle.size_of l in let s = place_of_square l ((k + 1Z) / 2Z) in let t_ = place_of_square l (k / 2Z + 1Z) in let a = c.scale.Asked_spec.a in let b = c.scale.Asked_spec.b in
  let low = Pair_spec.low_pair s.Frac_spec.top s.Frac_spec.low t_.Frac_spec.top t_.Frac_spec.low a b in let high = Pair_spec.high_pair s.Frac_spec.top s.Frac_spec.low t_.Frac_spec.top t_.Frac_spec.low a b in
  if low = high then is why 0Z && is figure low else is why 5Z && is_gone figure
let[@def] indices_right (c : chain) (from : t) (behind : t) (figure : t option) (why : t option) (n : t option) (k : t option) : bool =
  let d = values_of c Of_index from behind c.shots in let i = images_in c from behind c.shots in
  is n i && is k (Plain_middle.size_of d)
  && (if i = 0Z then is_gone figure && is why 1Z
      else match d with [] -> is_gone figure && is why 2Z | _ -> (match c.what with Squared -> squared_right c d figure why | Middle -> is why 0Z && rounded_right c (Plain_middle.centre d) figure | _ -> is why 0Z && rounded_right c (average d) figure))
(* The windows are pairs of numbers: the first day, and the day behind the last. Each has its values, in the same order, and there is nothing else. *)
let[@def] rec each_right (c : chain) (days : t option list) (r : t option list) : bool =
  match days with
  | Some from :: Some behind :: more ->
    (match c.what, r with
      | Of_means, figure :: why :: n :: k :: m :: later -> means_right c from behind figure why n k m && each_right c more later
      | Of_means, _ -> false
      | _, figure :: why :: n :: k :: later -> indices_right c from behind figure why n k && each_right c more later
      | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false)
