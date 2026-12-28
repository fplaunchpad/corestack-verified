(* The second statement fixes the numbers of an answer: two lists of numbers that it takes for one accepted line are the same, and at most one
   reason of refusal fits a line. *)
open Bigint
open Figure_spec
open Geometry_spec
open Map_spec
open Plain
open Plain_figures
open Plain_maps

(* {1 Lists by their places} *)

(* The numbers at the places from [i] up to and without [stop] are the same. *)
let[@def] rec same_from (a : t list) (b : t list) (i : t) (stop : t) : bool = stop <= i || (number_at a i = number_at b i && same_from a b (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let rec (amount_0 @ total) (l : t list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: r -> amount_0 r
let rec (shifted @ total) (x : t) (y : t) (a : t list) (b : t list) (i : {i : t | 0Z <= i}) (stop : {s : t | same_from (x :: a) (y :: b) (i + 1Z) (s + 1Z)}) : {u : unit | same_from a b i stop} =
  same_from_def (x :: a) (y :: b) (i + 1Z) (stop + 1Z); same_from_def a b i stop; number_at_def (x :: a) (i + 1Z); number_at_def (y :: b) (i + 1Z);
  if i < stop then shifted x y a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (same_list @ total) (a : t list) (b : {b : t list | amount a = amount b && same_from a b 0Z (amount a)}) : {u : unit | a === b} =
  amount_def a; amount_def b; same_from_def a b 0Z (amount a); number_at_def a 0Z; number_at_def b 0Z;
  match a, b with [], [] -> () | x :: a, y :: b -> amount_0 a; amount_0 b; shifted x y a b 0Z (amount a); same_list a b | [], _ :: r -> amount_0 r | _ :: r, [] -> amount_0 r
let rec (longer @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | i <= s && same_from a b i s && number_at a s = number_at b s}) : {u : unit | same_from a b i (stop + 1Z)} =
  same_from_def a b i stop; same_from_def a b i (stop + 1Z); same_from_def a b (stop + 1Z) (stop + 1Z); if i < stop then longer a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
(* In front of place [i] the lists are the same. *)
let[@def transparent] so_far (a : t list) (b : t list) (i : t) : bool = 0Z <= i && same_from a b 0Z i
let (nothing @ total) (a : t list) (b : t list) : {u : unit | same_from a b 0Z 0Z} = same_from_def a b 0Z 0Z

(* {1 Section 3} *)

let (apart @ total) (m : t) (k : {k : t | m < k}) (n : {n : t | 1Z <= n}) : {u : unit | m * n + n <= k * n} = let _ : {u : unit | k * n = m * n + (k - m) * n && n <= (k - m) * n} = () in ()
let (one_turned @ total) (turn : t) (n : t) (d : {d : t | 1Z <= d}) (x : {x : t | turned turn n d x}) (y : {y : t | turned turn n d y}) : {u : unit | x = y} =
  turned_def turn n d x; turned_def turn n d y; if x < y then apart x y d else if y < x then apart y x d else ()
type light = {l : member list | not (odd_weight l)}
let rec (weights_1 @ total) (g : t) (l : light) : {u : unit | 0Z <= tally false g l && (if tally false g l = 0Z then 0Z <= below false g l else 1Z <= below false g l)} =
  odd_weight_def l; tally_def false g l; below_def false g l; match l with [] -> () | _ :: rest -> weights_1 g rest
let rec (either_side @ total) (g : t) (l : light) (x : t) (y : {y : t | x < y}) : {u : unit | below false g l <= lighter g l y + heavier g l x} =
  odd_weight_def l; below_def false g l; lighter_def g l y; heavier_def g l x; match l with [] -> () | _ :: rest -> either_side g rest x y
let (one_figure @ total) (l : t list) (m : light) (g : t) (s : t) (x : {x : t | figure_says l m g s x}) (r : t) (y : {y : t | figure_says l m g r y}) : {u : unit | s = r && x = y} =
  figure_says_def l m g s x; figure_says_def l m g r y; weights_1 g m;
  let figure = number_at l 1Z in let ratio = figure = 2Z in
  if tally ratio g m = 0Z || (ratio && below true g m <= 0Z) then ()
  else if figure = 3Z then (if x < y then either_side g m x y else if y < x then either_side g m y x else ())
  else one_turned (number_at l 2Z) (number_at l 3Z * above ratio g m) (below ratio g m) x y
let rec (one_groups @ total) (l : t list) (m : light) (a : {a : t list | figures_answer l a}) (b : {b : t list | figures_answer l b})
    (g : {g : t | 1Z <= g && g <= number_at l 4Z + 1Z && groups_say l m a g && groups_say l m b g && so_far a b (2Z * g - 1Z)}) : {u : unit | a === b} =
  figures_answer_def l a; figures_answer_def l b; groups_say_def l m a g; groups_say_def l m b g;
  if g <= number_at l 4Z then begin
    let p = 2Z * g - 1Z in one_figure l m g (number_at a p) (number_at a (p + 1Z)) (number_at b p) (number_at b (p + 1Z));
    longer a b 0Z p; longer a b 0Z (p + 1Z); one_groups l m a b (g + 1Z) end
  else same_list a b
[@@decreases let last = number_at l 4Z in if g <= last then last + 1Z - g else 0Z]

(* {1 Section 4} *)

let (rounds_up @ total) (l : t list) (p : t) (q : {q : t | 1Z <= q}) (k : t) (j : {j : t | k < j}) : {u : unit | not (rounds_below l p q (k + 1Z)) || rounds_below l p q j} =
  rounds_below_def l p q (k + 1Z); rounds_below_def l p q j; if k + 1Z < j then apart (k + 1Z) j q else ()
let (one_value @ total) (l : t list) (is_there : t) (p : t) (q : {q : t | is_there = 0Z || 1Z <= q}) (s1 : t) (w1 : t) (m1 : t) (b1 : t) (v1 : {v : t | value_says l is_there p q s1 w1 m1 b1 v})
    (s2 : t) (w2 : t) (m2 : t) (b2 : t) (v2 : {v : t | value_says l is_there p q s2 w2 m2 b2 v}) : {u : unit | s1 = s2 && w1 = w2 && m1 = m2 && b1 = b2 && v1 = v2} =
  value_says_def l is_there p q s1 w1 m1 b1 v1; value_says_def l is_there p q s2 w2 m2 b2 v2; if is_there = 0Z then () else if s1 < s2 then rounds_up l p q s1 s2 else if s2 < s1 then rounds_up l p q s2 s1 else ()
let rec (one_values @ total) (l : t list) (a : {a : t list | stored_answer l a}) (b : {b : t list | stored_answer l b})
    (i : {i : t | 0Z <= i && i <= number_at l 7Z && fractions_fit l (8Z + 3Z * i) (number_at l 7Z - i) && values_say l a i && values_say l b i && so_far a b (5Z * i + 1Z)}) : {u : unit | a === b} =
  stored_answer_def l a; stored_answer_def l b; values_say_def l a i; values_say_def l b i; let p = 8Z + 3Z * i in let o = 5Z * i + 1Z in fractions_fit_def l p (number_at l 7Z - i);
  if i < number_at l 7Z then begin
    one_value l (number_at l p) (number_at l (p + 1Z)) (number_at l (p + 2Z)) (number_at a o) (number_at a (o + 1Z)) (number_at a (o + 2Z)) (number_at a (o + 3Z)) (number_at a (o + 4Z))
      (number_at b o) (number_at b (o + 1Z)) (number_at b (o + 2Z)) (number_at b (o + 3Z)) (number_at b (o + 4Z));
    longer a b 0Z o; longer a b 0Z (o + 1Z); longer a b 0Z (o + 2Z); longer a b 0Z (o + 3Z); longer a b 0Z (o + 4Z); one_values l a b (i + 1Z) end
  else same_list a b
[@@decreases let n = number_at l 7Z in if i < n then n - i else 0Z]

(* {1 Sections 1 and 2} *)

let rec (one_areas @ total) (o : outline list) (a : t list) (b : t list) (i : {i : t | areas_say o a i && areas_say o b i && so_far a b i}) : {u : unit | a === b} =
  areas_say_def o a i; areas_say_def o b i;
  match o with [] -> same_list a b | s :: rest -> area_says_def s (number_at a i); area_says_def s (number_at b i); longer a b 0Z i; one_areas rest a b (i + 1Z)
let rec (one_pick @ total) (l : t list) (own : bool) (o : outline) (later : outline list) (a : t list) (b : t list) (p : t) (i : t) (stop : {s : t | picked l own o later a p i s}) (stop2 : {s : t | picked l own o later b p i s && so_far a b i}) :
    {u : unit | stop = stop2 && so_far a b stop} =
  picked_def l own o later a p i stop; picked_def l own o later b p i stop2; let n = pixels_of l in
  if n <= p then () else if is_chosen l own o later p then begin longer a b 0Z i; one_pick l own o later a b (p + 1Z) (i + 1Z) stop stop2 end else one_pick l own o later a b (p + 1Z) i stop stop2
[@@decreases let n = pixels_of l in if p < n then n - p else 0Z]
(* The walk alone fixes where it stops, also when the places before it are not known to be the same. *)
let rec (count_picks @ total) (l : t list) (own : bool) (o : outline) (later : outline list) (a : t list) (b : t list) (p : t) (i : t) (stop : {s : t | picked l own o later a p i s}) (stop2 : {s : t | picked l own o later b p i s}) : {u : unit | stop = stop2} =
  picked_def l own o later a p i stop; picked_def l own o later b p i stop2; let n = pixels_of l in
  if n <= p then () else if is_chosen l own o later p then count_picks l own o later a b (p + 1Z) (i + 1Z) stop stop2 else count_picks l own o later a b (p + 1Z) i stop stop2
[@@decreases let n = pixels_of l in if p < n then n - p else 0Z]
let rec (one_watersheds @ total) (l : t list) (o : outline list) (a : t list) (b : t list) (i : {i : t | watersheds_say l o a i && watersheds_say l o b i && so_far a b i}) : {u : unit | a === b} =
  watersheds_say_def l o a i; watersheds_say_def l o b i;
  match o with
  | [] -> same_list a b
  | s :: later ->
    let own = has_own l s later 0Z in let n = number_at a (i + 1Z) in let m = number_at b (i + 1Z) in
    count_picks l own s later a b 0Z (i + 2Z) (i + 2Z + n) (i + 2Z + m); longer a b 0Z i; longer a b 0Z (i + 1Z); one_pick l own s later a b 0Z (i + 2Z) (i + 2Z + n) (i + 2Z + m); one_watersheds l later a b (i + 2Z + n)

(* {1 Section 5} *)

let rec (one_mask @ total) (l : t list) (o : outline) (a : t list) (b : t list) (p : {p : t | 0Z <= p && mask_says l o a p && mask_says l o b p && so_far a b (5Z + p) && p <= number_at a 3Z * number_at a 4Z
      && number_at a 1Z = number_at b 1Z && number_at a 2Z = number_at b 2Z && number_at a 3Z = number_at b 3Z && number_at a 4Z = number_at b 4Z}) : {u : unit | a === b} =
  mask_says_def l o a p; mask_says_def l o b p; if p < number_at a 3Z * number_at a 4Z then begin longer a b 0Z (5Z + p); one_mask l o a b (p + 1Z) end else same_list a b
[@@decreases let n = number_at a 3Z * number_at a 4Z in if p < n then n - p else 0Z]
let (one_whole_mask @ total) (l : {l : t list | 1Z <= number_at l 1Z && 0Z <= number_at l 4Z}) (a : {a : t list | number_at a 0Z = 0Z && mask_answer l a}) (b : {b : t list | number_at b 0Z = 0Z && mask_answer l b}) : {u : unit | a === b} =
  mask_answer_def l a; mask_answer_def l b; nothing a b; longer a b 0Z 0Z; longer a b 0Z 1Z; longer a b 0Z 2Z; longer a b 0Z 3Z; longer a b 0Z 4Z;
  let o = parts_from l 6Z (number_at l 5Z) in match all_corners o with [] -> () | c :: r -> Answer_laws.sides_right l c r; Distance_laws.not_below (number_at a 3Z) (number_at a 4Z); one_mask l o a b 0Z

(* {1 Section 6} *)

let rec (one_cells @ total) (l : t list) (k : tile list) (a : t list) (b : t list) (i : {i : t | 0Z <= i && i <= cells l && cells_say l k a i && cells_say l k b i && so_far a b (1Z + i)}) : {u : unit | so_far a b (1Z + cells l)} =
  cells_say_def l k a i; cells_say_def l k b i; if i < cells l then begin cell_says_def l k i (number_at a (1Z + i)); cell_says_def l k i (number_at b (1Z + i)); longer a b 0Z (1Z + i); one_cells l k a b (i + 1Z) end else ()
[@@decreases let n = cells l in if i < n then n - i else 0Z]
let rec (one_lacking @ total) (l : t list) (k : tile list) (s : span) (a : t list) (b : t list) (j : t) (i : {i : t | lacking l k a s j i && lacking l k b s j i && so_far a b i}) : {u : unit | a === b} =
  lacking_def l k a s j i; lacking_def l k b s j i;
  if s.tall * s.wide_ <= j then same_list a b
  else if lacks l k (s.h1 + j / s.wide_) (s.v1 + j mod s.wide_) then begin longer a b 0Z i; longer a b 0Z (i + 1Z); one_lacking l k s a b (j + 1Z) (i + 2Z) end else one_lacking l k s a b (j + 1Z) i
[@@decreases let n = s.tall * s.wide_ in if j < n then n - j else 0Z]
(* The number of missing tiles stands in front of them, and follows from how long the answer is. *)
let rec (longer_by @ total) (l : t list) (k : tile list) (s : span) (a : t list) (b : t list) (j : t) (i : {i : t | lacking l k a s j i && lacking l k b s j i}) : {u : unit | amount a = amount b} =
  lacking_def l k a s j i; lacking_def l k b s j i;
  if s.tall * s.wide_ <= j then () else if lacks l k (s.h1 + j / s.wide_) (s.v1 + j mod s.wide_) then longer_by l k s a b (j + 1Z) (i + 2Z) else longer_by l k s a b (j + 1Z) i
[@@decreases let n = s.tall * s.wide_ in if j < n then n - j else 0Z]
let (one_tiles @ total) (l : {l : t list | 0Z <= cells l}) (a : {a : t list | number_at a 0Z = 0Z && tiles_answer l a}) (b : {b : t list | number_at b 0Z = 0Z && tiles_answer l b}) : {u : unit | a === b} =
  tiles_answer_def l a; tiles_answer_def l b; nothing a b; longer a b 0Z 0Z; let k = tiles_from l (9Z + number_at l 7Z) (number_at l (8Z + number_at l 7Z)) in let n = cells l in
  one_cells l k a b 0Z; longer_by l k (span_of l) a b 0Z (2Z + n); longer a b 0Z (1Z + n); one_lacking l k (span_of l) a b 0Z (2Z + n)

(* {1 Every line of numbers} *)

(* None of the reasons holds. *)
let rec (none_at @ total) (l : t list) (from : t) (last : {n : t | none_holds l from n}) (k : {k : t | from <= k && k <= last}) : {u : unit | not (wrong l k)} =
  none_holds_def l from last; if k = from then () else none_at l (from + 1Z) last k
[@@decreases if from <= last then last + 1Z - from else 0Z]
let (one_answer @ total) (l : {l : t list | is_question l && is_accepted l}) (a : {a : t list | answer_says l a}) (b : {b : t list | answer_says l b}) : {u : unit | a === b} =
  is_question_def l; is_accepted_def l; answer_says_def l a; answer_says_def l b; let kind = number_at l 0Z in last_reason_def kind; nothing a b; longer a b 0Z 0Z;
  let last = last_reason kind in let first = 10Z * kind in
  if kind = 1Z then one_areas (outlines_from l 2Z (number_at l 1Z)) a b 1Z
  else if kind = 2Z then one_watersheds l (outlines_from l 8Z (number_at l 7Z)) a b 1Z
  else if kind = 3Z then begin
    none_at l first last 30Z; none_at l first last 32Z; wrong_def l 30Z; wrong_def l 32Z; figures_answer_def l a; figures_answer_def l b; one_groups l (members_from l (width_of l) 6Z (number_at l 5Z)) a b 1Z end
  else if kind = 4Z then begin stored_answer_def l a; stored_answer_def l b; fractions_fit_def l 8Z (number_at l 7Z); one_values l a b 0Z end
  else if kind = 5Z then begin none_at l first last 50Z; none_at l first last 52Z; wrong_def l 50Z; wrong_def l 52Z; odd_grid_def (number_at l 1Z) (number_at l 2Z) (number_at l 3Z); one_whole_mask l a b end
  else begin none_at l first last 60Z; wrong_def l 60Z; cells_def l; Distance_laws.not_below (number_at l 2Z) (number_at l 3Z); one_tiles l a b end
(* And at most one reason fits. *)
let (one_reason @ total) (l : t list) (v : {v : t | is_refused l v}) (w : {w : t | is_refused l w}) : {u : unit | v = w} =
  is_refused_def l v; is_refused_def l w; let r = 10Z * number_at l 0Z in if v < w then none_at l r (w - 1Z) v else if w < v then none_at l r (v - 1Z) w else ()
(* A line with a reason is not an accepted one. *)
let (not_both @ total) (l : t list) (v : {v : t | is_refused l v}) : {u : unit | not (is_accepted l)} =
  is_refused_def l v; is_accepted_def l; if is_accepted l then none_at l (10Z * number_at l 0Z) (last_reason (number_at l 0Z)) v else ()
