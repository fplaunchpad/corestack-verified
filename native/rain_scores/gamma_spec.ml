(* The answer of section 2 of rule_7.md with the method [gamma]: the reason, and the search for the index with the bounds of bounds_spec.ml. Definition, and also the
   code. The totals of the windows are those of native/image_scores. *)
open Bigint
open Asked_spec
open Bounds_spec

(* {1 The search}  The edge below [low] is reached and the one below [high] is missed. The one in the middle is one of both, or the search ends there. *)

type found = { index_ : t; sure : bool }
let[@def] rec search (a : t) (b : t) (x : t) (many : t) (wet : t) (lng : t) (low : t) (high : t) : found =
  if high - low <= 1Z then { index_ = low; sure = true }
  else
    let k = low + (high - low) / 2Z in
    if reached_at a b x many wet lng k then search a b x many wet lng k high else if missed_at a b x many wet lng k then search a b x many wet lng low k else { index_ = k; sure = false }
[@@decreases if high - low <= 1Z then 0Z else high - low]

(* {1 The answer}  The score or M, the reason, the number of past totals that are there, and of those above 0. *)

type marked = { mark : t option; why : t; years : t; wet_years_ : t }
let[@def] reason_first (r : rain_asked) (x : t option) (l : t list) : t =
  match x with None -> 1Z | Some _ -> if past_count l <> many r.past then 2Z else if wet_count l < r.least_years then 3Z else if wet_least l = most l then 4Z else 0Z
(* [gap] is the sum of the logarithms, which is not worked out for a window without rain. *)
let[@def] gap_of (x : t) (l : t list) : t = if x <= 0Z then 0Z else wet_gap (wet_total l) (wet_count l) l
let[@def] height_of (x : t) (l : t list) (gap : t) : t = if x <= 0Z then 0Z else ln_gamma (x * wet_count l) (wet_total l) (shape_of gap (wet_count l))
let[@def] index_for (s : scale) (x : t) (l : t list) : found =
  let gap = gap_of x l in
  if 0Z < x && not (has_shape gap (wet_count l)) then { index_ = 0Z; sure = false }
  else search s.a s.b x (past_count l) (wet_count l) (height_of x l gap) (0Z - 6Z * s.a) (6Z * s.a + 1Z)
let[@def] marked_of (r : rain_asked) : marked =
  let x = Rain_spec.total_of r r.season in let l = Rain_spec.there (Rain_spec.totals_of r r.past) in let y = reason_first r x l in
  let f = if y <> 0Z then { index_ = 0Z; sure = false } else match x with Some x -> index_for r.rain_scale x l | None -> { index_ = 0Z; sure = false } in
  { mark = (if f.sure then Some f.index_ else None); why = (if y <> 0Z then y else if f.sure then 0Z else 5Z); years = past_count l; wet_years_ = wet_count l }
let[@def] score_figures (r : rain_asked) : t option list = let a = marked_of r in [ a.mark; Some a.why; Some a.years; Some a.wet_years_ ]
