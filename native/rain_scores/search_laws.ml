(* What the search finds is an answer by [is_answer]: an index whose edge is reached and whose next one is missed, or an edge where the bounds do not decide. So an answer comes in each
   case, and reason 5 only where there is such an edge or the shape is outside. *)
open Bigint
open Asked_spec
open Bounds_spec
open Gamma_spec

let rec (search_is @ total) (a : t) (b : t) (x : t) (many : t) (wet : t) (lng : t) (low : {k : t | reached_at a b x many wet lng k}) (high : {k : t | low < k && missed_at a b x many wet lng k}) :
    {u : unit | let f = search a b x many wet lng low high in let k = f.index_ in low <= k && k < high
      && (if f.sure then reached_at a b x many wet lng k && missed_at a b x many wet lng (k + 1Z) else not (reached_at a b x many wet lng k) && not (missed_at a b x many wet lng k))} =
  search_def a b x many wet lng low high;
  if high - low <= 1Z then ()
  else let k = low + (high - low) / 2Z in
    let _ : {u : unit | low < k && k < high} = () in if reached_at a b x many wet lng k then search_is a b x many wet lng k high else if missed_at a b x many wet lng k then search_is a b x many wet lng low k else ()
[@@decreases high - low]
(* The two edges at which it begins are beyond 6 on both sides. *)
let (more_times @ total) (p : {p : t | 0Z <= p}) (b : {b : t | 1Z <= b}) : {u : unit | p <= p * b} = let _ : {u : unit | 0Z <= p * (b - 1Z)} = () in ()
let (ends_are @ total) (a : {a : t | 1Z <= a}) (b : {b : t | 1Z <= b}) (x : t) (many : t) (wet : t) (lng : t) :
    {u : unit | reached_at a b x many wet lng (0Z - 6Z * a) && missed_at a b x many wet lng (6Z * a + 1Z)} =
  let low = 0Z - 6Z * a in let high = 6Z * a + 1Z in let p = 12Z * a + 1Z in more_times p b; edge_top_def b low; edge_top_def b high;
  let _ : {u : unit | (2Z * low - 1Z) * b = 0Z - p * b} = () in let _ : {u : unit | (2Z * high - 1Z) * b = p * b} = () in reached_at_def a b x many wet lng low; missed_at_def a b x many wet lng high
let rec (open_told @ total) (a : t) (b : t) (x : t) (l : t list) (j : t) (stop : t) (k : {k : t | j <= k && k <= stop && is_open a b x l k}) : {u : unit | some_open a b x l j stop} =
  some_open_def a b x l j stop; if j = k then () else open_told a b x l (j + 1Z) stop k
[@@decreases if stop < j then 0Z else stop + 1Z - j]
let (index_right @ total) (s : {s : scale | 1Z <= s.a && 1Z <= s.b}) (x : t) (l : t list) :
    {u : unit | let f = index_for s x l in if f.sure then is_answer s.a s.b x l f.index_ 0Z else is_answer s.a s.b x l 0Z 5Z} =
  let a = s.a in let b = s.b in let gap = gap_of x l in let lng = height_of x l gap in let many = past_count l in let wet = wet_count l in
  index_for_def s x l; gap_of_def x l; height_of_def x l gap; given_def x l; no_shape_def x l; let low = 0Z - 6Z * a in let high = 6Z * a + 1Z in
  let f = index_for s x l in let k = f.index_ in is_answer_def a b x l k 0Z; is_answer_def a b x l 0Z 5Z;
  if no_shape x l then ()
  else begin ends_are a b x many wet lng; search_is a b x many wet lng low high; is_index_def a b x l k; if f.sure then () else begin is_open_def a b x l k; open_told a b x l low high k end end
