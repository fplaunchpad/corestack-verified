(* The second statement of the figure of a window, once the images that count are known, and how many of their days. It knows of bounds_spec.ml only what a bound is: a whole number,
   the rest of the column times [whole]. lean speaks of this text: a figure that is right here is the figure of the real place. *)
open Bigint

type cell = { counts : t; number : t option }
type ratio = { top : t; low : t }
(* The four stored numbers of an image that are valid, how many of its days count, and how many it has. *)
type share = { lower_left : t option; lower_right : t option; upper_left : t option; upper_right : t option; days : t; span : t }
(* The pixel is [right] / [whole] of the way from the left centres to the right ones, and [down] / [tall] of the way from the upper ones to the lower ones. *)
type way = { right : t; whole : t; down : t; tall : t }

(* {1 One image} *)

let[@def] cells (w : way) (s : share) : cell list =
  { counts = (w.whole - w.right) * w.down; number = s.lower_left } :: { counts = w.right * w.down; number = s.lower_right }
  :: { counts = (w.whole - w.right) * (w.tall - w.down); number = s.upper_left } :: { counts = w.right * (w.tall - w.down); number = s.upper_right } :: []
let[@def] rec counted (l : cell list) : t = match l with [] -> 0Z | k :: r -> counted r + (match k.number with None -> 0Z | Some v -> k.counts)
let[@def] rec drawn (l : cell list) : t = match l with [] -> 0Z | k :: r -> drawn r + (match k.number with None -> 0Z | Some v -> k.counts * v)
let[@def] rec some_gap (l : cell list) : bool = match l with [] -> false | k :: r -> some_gap r || (not (k.counts = 0Z) && (match k.number with None -> true | Some v -> false))
(* The numbers that are there, each times its part, over the sum of these parts. *)
let[@def] has_value (leave : bool) (w : way) (s : share) : bool = let l = cells w s in not (counted l = 0Z) && (leave || not (some_gap l))
let[@def] value_at (w : way) (s : share) : ratio = let l = cells w s in { top = drawn l; low = counted l }

(* {1 All images}  [a] and [b] are the two bounds of the way. The images with all their cells lie at one place, so they are added at the bound [a], and again at the bound [b]. The
   value of an image with a gap does not grow evenly from bound to bound, so each of these gives the smaller of its two values, or the larger one. *)

let[@def] at_most (r : ratio) (s : ratio) : bool = r.top * s.low <= s.top * r.low
let[@def] smaller (r : ratio) (s : ratio) : ratio = if at_most r s then r else s
let[@def] larger (r : ratio) (s : ratio) : ratio = if at_most r s then s else r
let[@def] plus (f : ratio) (v : ratio) (s : share) : ratio = { top = f.top * (v.low * s.span) + s.days * v.top * f.low; low = f.low * (v.low * s.span) }
let[@def] is_whole (w : way) (s : share) : bool = not (some_gap (cells w s))
(* The sum of value days / span over the images with all their cells. *)
let[@def] rec whole_sum (w : way) (l : share list) : ratio = match l with [] -> { top = 0Z; low = 1Z } | s :: r -> if is_whole w s then plus (whole_sum w r) (value_at w s) s else whole_sum w r
(* The same over the images with a gap and a value, for the smaller values and for the larger ones. *)
let[@def] has_part (leave : bool) (w : way) (s : share) : bool = has_value leave w s && not (is_whole w s)
let[@def] rec small_sum (leave : bool) (a : way) (b : way) (l : share list) : ratio =
  match l with [] -> { top = 0Z; low = 1Z } | s :: r -> if has_part leave a s then plus (small_sum leave a b r) (smaller (value_at a s) (value_at b s)) s else small_sum leave a b r
let[@def] rec large_sum (leave : bool) (a : way) (b : way) (l : share list) : ratio =
  match l with [] -> { top = 0Z; low = 1Z } | s :: r -> if has_part leave a s then plus (large_sum leave a b r) (larger (value_at a s) (value_at b s)) s else large_sum leave a b r
let[@def] both (r : ratio) (s : ratio) : ratio = { top = r.top * s.low + s.top * r.low; low = r.low * s.low }
let[@def] least_sum (leave : bool) (a : way) (b : way) (l : share list) : ratio = both (smaller (whole_sum a l) (whole_sum b l)) (small_sum leave a b l)
let[@def] most_sum (leave : bool) (a : way) (b : way) (l : share list) : ratio = both (larger (whole_sum a l) (whole_sum b l)) (large_sum leave a b l)

(* {1 The figure} *)

(* [g] is the whole number nearest to p / q, a half up: p / q - 1/2 < g <= p / q + 1/2. *)
let[@def] nearest_to (p : t) (q : t) (g : t) : bool = 2Z * p - q < 2Z * (g * q) && 2Z * (g * q) <= 2Z * p + q
(* [g] is the figure for the least sum and for the most, where the sum is divided by [over] and the scale is [by] / [per]. *)
let[@def] gives_both (leave : bool) (a : way) (b : way) (l : share list) (over : t) (by : t) (per : t) (g : t) : bool =
  let f = least_sum leave a b l in let h = most_sum leave a b l in nearest_to (f.top * by) (f.low * (over * per)) g && nearest_to (h.top * by) (h.low * (over * per)) g
(* The two sums have two figures, so there is none. *)
let[@def] figure_from (f : ratio) (over : t) (by : t) (per : t) : t = let q = f.low * (over * per) in (2Z * (f.top * by) + q) / (2Z * q)
let[@def] is_split (leave : bool) (a : way) (b : way) (l : share list) (over : t) (by : t) (per : t) : bool =
  not (figure_from (least_sum leave a b l) over by per = figure_from (most_sum leave a b l) over by per)
