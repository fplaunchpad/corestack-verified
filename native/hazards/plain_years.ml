(* Steps 2 to 7 a second time, for one year of a pixel, on the values of the input. Limits are written out as numbers. *)
open Plain

(* {1 Steps 2 and 3} *)

(* One of the [d] years before year [t] has trees, or one of the [d] years after it that are not after [last]. *)
let[@def] rec before (tree : int list) (t : int) (d : int) = if d < 1 then false else before tree t (d - 1) || (1 <= t - d && value tree (t - d) = 1)
[@@decreases let d : int = d in if d < 1 then 0 else d]
let[@def] rec after (tree : int list) (last : int) (t : int) (d : int) = if d < 1 then false else after tree last t (d - 1) || (t + d <= last && value tree (t + d) = 1)
[@@decreases let d : int = d in if d < 1 then 0 else d]

let[@def] wood (p : Spec.pixel) (t : int) =
  value p.tree t = 1 || (match p.fill with 0 -> before p.tree t p.reach || after p.tree p.last t p.reach | _ -> before p.tree t p.reach && after p.tree p.last t p.reach)

(* No forest from year [t] to the last. *)
let[@def] rec bare (p : Spec.pixel) (t : int) = if t < 1 || t > p.last then true else not (wood p t) && bare p (t + 1)
[@@decreases let t : int = t in let n : int = p.last in if t < 1 || t > n then 0 else n - t + 1]

(* From year [t] on there is forest to the end, or with [latest] 1 to a break behind which there is none. *)
let[@def] rec unbroken (p : Spec.pixel) (t : int) = if t < 1 || t > p.last then true else if wood p t then unbroken p (t + 1) else p.latest = 1 && bare p t
[@@decreases let t : int = t in let n : int = p.last in if t < 1 || t > n then 0 else n - t + 1]

let[@def] held (p : Spec.pixel) (t : int) = 1 <= t && t <= p.last && wood p t && unbroken p t

(* What the answer says of the period: every year in it, and no other. *)
let[@def] period_says (p : Spec.pixel) (n : int) (first : int) (last : int) (t : int) =
  if n = 0 then first = 0 && last = 0 && not (held p t) else 1 <= first && first <= last && n = last - first + 1 && held p t = (first <= t && t <= last)

(* {1 Step 4} *)

let[@def] usual_green (p : Spec.pixel) (t : int) =
  (match year_is p (value p.index t) with Usual -> true | _ -> false) && not (missing (value p.green t)) && (p.always = 1 || held p t)

(* The years from [t] to [stop]. *)
let[@def] rec usual_years (p : Spec.pixel) (t : int) : Bigint.t = if t < 1 || t > p.stop then 0Z else Bigint.add (if usual_green p t then 1Z else 0Z) (usual_years p (t + 1))
[@@decreases let t : int = t in let n : int = p.stop in if t < 1 || t > n then 0 else n - t + 1]
let[@def] rec usual_sum (p : Spec.pixel) (t : int) : Bigint.t = if t < 1 || t > p.stop then 0Z else Bigint.add (if usual_green p t then Bigint.of_int (value p.green t) else 0Z) (usual_sum p (t + 1))
[@@decreases let t : int = t in let n : int = p.stop in if t < 1 || t > n then 0 else n - t + 1]

let[@def] some_base (p : Spec.pixel) (c : Bigint.t) (s : Bigint.t) = Bigint.( >= ) c (Bigint.of_int p.least) && s <> 0Z

module Exact = struct
  open Bigint
  (* [r] is a / b, a half up. *)
  let[@def] nearest (a : t) (b : t) (r : t) = (2Z * r - 1Z) * b <= 2Z * a && 2Z * a < (2Z * r + 1Z) * b

  (* {1 Step 6}  Everything times [c]: the year has [v] = g c, the next one [w] = h c, and the baseline [s]. *)

  (* 1000 baselines over the change of the year, with a minus sign for a loss. A change below a millionth is one. *)
  let[@def] hold_says (c : t) (s : t) (v : t) (r : t) =
    if v >= s + c then nearest (1000Z * s) (v - s) r else if v >= s then nearest (1000Z * s) c r
    else if s - v <= c then nearest (1000Z * s) c (~- r) else nearest (1000Z * s) (s - v) (~- r)

  let[@def] hold_class_says (s : t) (v : t) (class_ : t) =
    if class_ = 1Z then 20Z * v < 19Z * s else if class_ = 2Z then 19Z * s <= 20Z * v && v < s
    else if class_ = 3Z then s <= v && 20Z * v < 21Z * s else class_ = 4Z && 21Z * s <= 20Z * v

  (* The change of the year over what is left a year later. The year lost more than 5%, so [v] is below [s]. *)
  let[@def] again_says (c : t) (s : t) (v : t) (w : t) (r : t) =
    let change = if s - v <= c then c else s - v in
    if w >= s + c then nearest (1000Z * change) (w - s) r else if w >= s then nearest (1000Z * change) c r
    else if s - w <= c then nearest (1000Z * change) c (~- r) else nearest (1000Z * change) (s - w) (~- r)

  let[@def] again_class_says (s : t) (v : t) (w : t) (class_ : t) =
    if class_ = 1Z then 20Z * w < 19Z * s && w <= v else if class_ = 2Z then 20Z * w < 19Z * s && v < w else if class_ = 3Z then 19Z * s <= 20Z * w && w < s
    else if class_ = 4Z then s <= w && 20Z * w < 21Z * s else class_ = 5Z && 21Z * s <= 20Z * w
end

(* {1 Step 5} *)

let[@def] all_missing (s : Spec.score) = missing s.resistance && missing s.resilience && missing s.hold && missing s.again

let[@def] figures_say (g : int) (h : int) (c : Bigint.t) (s : Bigint.t) (r : Spec.score) =
  let v = Bigint.mul (Bigint.of_int g) c in let w = Bigint.mul (Bigint.of_int h) c in
  Exact.hold_says c s v (Bigint.of_int r.resistance) && Exact.hold_class_says s v (Bigint.of_int r.hold)
  && (if r.hold = 1 then Exact.again_says c s v w (Bigint.of_int r.resilience) && Exact.again_class_says s v w (Bigint.of_int r.again) else missing r.resilience && r.again = 0)

(* Year [t], from 1 to the last. *)
let[@def] score_says (p : Spec.pixel) (t : int) (r : Spec.score) =
  let g = value p.green t in let h = value p.green (t + 1) in
  let c = usual_years p p.start in let s = usual_sum p p.start in
  if not (held p t) then r.state = 0 && all_missing r
  else match year_is p (value p.index t) with
    | Nothing_known -> r.state = 1 && all_missing r
    | Usual | Between -> r.state = 2 && all_missing r
    | Hit -> if missing g || missing h || not (some_base p c s) then r.state = 3 && all_missing r else r.state = 4 && figures_say g h c s r

(* {1 Step 7} *)

(* How many years have the class [k] of resistance, or of resilience. *)
let[@def] rec with_hold (l : Spec.score list) (k : int) : Bigint.t = match l with [] -> 0Z | r :: later -> Bigint.add (if r.hold = k then 1Z else 0Z) (with_hold later k)
let[@def] rec with_again (l : Spec.score list) (k : int) : Bigint.t = match l with [] -> 0Z | r :: later -> Bigint.add (if r.again = k then 1Z else 0Z) (with_again later k)

module Means = struct
  open Bigint
  (* How many years have a class, and the sum of the class numbers. *)
  let[@def] held_years (l : Spec.score list) : t = with_hold l 1 + with_hold l 2 + with_hold l 3 + with_hold l 4
  let[@def] hold_sum (l : Spec.score list) : t = with_hold l 1 + 2Z * with_hold l 2 + 3Z * with_hold l 3 + 4Z * with_hold l 4
  let[@def] lost_years (l : Spec.score list) : t = with_again l 1 + with_again l 2 + with_again l 3 + with_again l 4 + with_again l 5
  let[@def] again_sum (l : Spec.score list) : t = with_again l 1 + 2Z * with_again l 2 + 3Z * with_again l 3 + 4Z * with_again l 4 + 5Z * with_again l 5

  let[@def] hold_says (l : Spec.score list) (mean : int) = if held_years l = 0Z then missing mean else Exact.nearest (hold_sum l) (held_years l) (of_int mean)
  let[@def] again_says (l : Spec.score list) (mean : int) =
    if held_years l = 0Z then missing mean else if lost_years l = 0Z then of_int mean = 0Z else Exact.nearest (again_sum l) (lost_years l) (of_int mean)
end
