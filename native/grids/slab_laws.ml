(* Between two neighbouring heights no side begins, ends or crosses another one: so the sides keep their order there. *)
open Bigint
open Outline_spec
open Cell_spec
open Point_laws
open Sort_laws

(* {1 Fractions in order} *)

let (reach_over @ total) (p : item) (q : {q : item | 0Z < q.below && before p q}) (r : {r : item | before q r && 0Z < p.below && 0Z < r.below}) : {u : unit | before p r} =
  before_def p q; before_def q r; before_def p r;
  scaled r.below (p.above * q.below) (q.above * p.below); scaled p.below (q.above * r.below) (r.above * q.below); scaled q.below (p.above * r.below) (r.above * p.below);
  let _ : {u : unit | r.below * (p.above * q.below) = q.below * (p.above * r.below) && r.below * (q.above * p.below) = p.below * (q.above * r.below) && p.below * (r.above * q.below) = q.below * (r.above * p.below)} = () in ()

(* {1 The heights of a strip} *)

let[@def transparent] same_height (h : item) (k : item) : bool = before h k && before k h
let[@def] rec has_height (l : item list) (h : item) : bool = match l with [] -> false | k :: rest -> same_height h k || has_height rest h
(* Each height is not after [a], or is one of those that are to come. *)
let[@def] rec in_order_of (all : item list) (a : item) (later : item list) : bool = match all with [] -> true | h :: rest -> (before h a || has_height later h) && in_order_of rest a later
let rec (placed_more @ total) (all : item list) (a : item) (k : item) (later : {l : item list | in_order_of all a l}) : {u : unit | in_order_of all a (k :: later)} =
  in_order_of_def all a later; in_order_of_def all a (k :: later); match all with [] -> () | h :: rest -> has_height_def (k :: later) h; placed_more rest a k later
let rec (placed_first @ total) (all : item list) (a : item) : {u : unit | in_order_of all a all} =
  in_order_of_def all a all; match all with [] -> () | h :: rest -> has_height_def all h; before_def h h; placed_first rest a; placed_more rest a h rest
let rec (placed_on @ total) (all : {l : item list | all_pass Positive l}) (a : {a : item | 0Z < a.below}) (b : {b : item | 0Z < b.below && before a b}) (later : {l : item list | in_order_of all a (b :: l)}) : {u : unit | in_order_of all b later} =
  in_order_of_def all a (b :: later); in_order_of_def all b later; all_pass_def Positive all;
  match all with [] -> () | h :: rest -> passes_def Positive h; has_height_def (b :: later) h; (if before h a then reach_over h a b else ()); placed_on rest a b later
let rec (not_sooner @ total) (b : {b : item | 0Z < b.below}) (later : {l : item list | rising (b :: l) && all_pass Positive l}) (h : {h : item | 0Z < h.below && has_height (b :: later) h}) : {u : unit | before b h} =
  has_height_def (b :: later) h; rising_def (b :: later); all_pass_def Positive later; has_height_def later h;
  if same_height h b then () else match later with [] -> () | c :: rest -> passes_def Positive c; not_sooner c rest h; reach_over b c h
let rec (all_outside @ total) (all : {l : item list | all_pass Positive l}) (a : item) (b : {b : item | 0Z < b.below}) (later : {l : item list | rising (b :: l) && all_pass Positive l && in_order_of all a (b :: l)}) : {u : unit | all_pass (Outside (a, b)) all} =
  in_order_of_def all a (b :: later); all_pass_def (Outside (a, b)) all; all_pass_def Positive all;
  match all with [] -> () | h :: rest -> passes_def Positive h; passes_def (Outside (a, b)) h; (if before h a then () else not_sooner b later h); all_outside rest a b later

(* {1 No side begins or ends} *)

let[@def] beside (e : side) (a : item) (b : item) : bool = e.high * a.below <= a.above || b.above <= e.low * b.below
let[@def] rec sides_clear (l : side list) (a : item) (b : item) : bool = match l with [] -> true | e :: rest -> right_side e && (reaches e a b || beside e a b) && sides_clear rest a b
let[@def] rec right_sides (l : side list) : bool = match l with [] -> true | e :: rest -> right_side e && right_sides rest
type span = { bottom_ : t; top_ : t }
let[@def] in_span (s : span) (a : item) (b : item) : bool = 0Z < a.below && 0Z < b.below && s.bottom_ * a.below <= a.above && b.above <= s.top_ * b.below
let (inner_kept @ total) (s : span) (v : t) (rest : item list) (q : test) : {u : unit | all_pass q (inner s.bottom_ s.top_ v rest) === ((not (s.bottom_ < v && v < s.top_) || passes q (height v 1Z)) && all_pass q rest)} =
  inner_def s.bottom_ s.top_ v rest; all_pass_def q (height v 1Z :: rest)
let (end_outside @ total) (s : span) (v : t) (a : item) (b : {b : item | in_span s a b && (not (s.bottom_ < v && v < s.top_) || passes (Outside (a, b)) (height v 1Z))}) : {u : unit | v * a.below <= a.above || b.above <= v * b.below} =
  in_span_def s a b; let h = height v 1Z in height_def v 1Z; passes_def (Outside (a, b)) h; before_def h a; before_def b h;
  if v <= s.bottom_ then scaled a.below v s.bottom_ else if s.top_ <= v then scaled b.below s.top_ v else ()
let rec (ends_clear @ total) (s : span) (l : {l : side list | right_sides l}) (rest : item list) (a : item) (b : {b : item | in_span s a b && before a b && all_pass (Outside (a, b)) (side_ends s.bottom_ s.top_ l rest)}) :
    {u : unit | sides_clear l a b && all_pass (Outside (a, b)) rest} =
  right_sides_def l; side_ends_def s.bottom_ s.top_ l rest; sides_clear_def l a b;
  match l with
  | [] -> ()
  | e :: later ->
    let q = Outside (a, b) in let more = side_ends s.bottom_ s.top_ later rest in
    inner_kept s e.high more q; inner_kept s e.low (inner s.bottom_ s.top_ e.high more) q; end_outside s e.low a b; end_outside s e.high a b;
    in_span_def s a b; right_side_def e; reaches_def e a b; beside_def e a b; before_def a b; ends_clear s later rest a b;
    (* The side ends above b when it begins above b, and the other way round. *)
    scaled a.below e.low e.high; scaled b.below e.low e.high

(* {1 No two sides cross} *)

let (never_itself @ total) (e : side) (a : item) (b : item) : {u : unit | not (cross_between e e a b)} = cross_between_def e e a b; turn_between_def e e; strictly_between_def (e.cut * e.rise - e.cut * e.rise) (turn_between e e) a b
let (either_way @ total) (e : side) (f : side) (a : item) (b : item) : {u : unit | cross_between e f a b === cross_between f e a b} =
  cross_between_def e f a b; cross_between_def f e a b; turn_between_def e f; turn_between_def f e;
  let v = f.cut * e.rise - e.cut * f.rise in let turn = turn_between e f in strictly_between_def v turn a b; strictly_between_def (0Z - v) (0Z - turn) a b
(* A whole number that is at most a, times the turn, is below what stands between a and b. *)
let (under_it @ total) (v : t) (a : {a : item | 0Z < a.below && v * a.below <= a.above}) (turn : {t_ : t | 0Z < t_}) (above : {x : t | a.above * turn < x * a.below}) : {u : unit | v * turn < above} =
  scaled turn (v * a.below) a.above; scaled a.below (v * turn) above; let _ : {u : unit | turn * (v * a.below) = a.below * (v * turn)} = () in ()
let (over_it @ total) (v : t) (b : {b : item | 0Z < b.below && b.above <= v * b.below}) (turn : {t_ : t | 0Z < t_}) (above : {x : t | x * b.below < b.above * turn}) : {u : unit | above < v * turn} =
  scaled turn b.above (v * b.below); scaled b.below above (v * turn); let _ : {u : unit | turn * (v * b.below) = b.below * (v * turn)} = () in ()
let (is_slab_cut @ total) (s : span) (e : side) (f : side) (rest : item list) (a : item) (b : {b : item | in_span s a b && reaches e a b && reaches f a b && all_pass (Outside (a, b)) (crossing s.bottom_ s.top_ e f rest)}) :
    {u : unit | not (cross_between e f a b) && all_pass (Outside (a, b)) rest} =
  let q = Outside (a, b) in in_span_def s a b; reaches_def e a b; reaches_def f a b; crossing_def s.bottom_ s.top_ e f rest; cross_between_def e f a b; turn_between_def e f;
  let turn = e.lean * f.rise - f.lean * e.rise in let v = f.cut * e.rise - e.cut * f.rise in strictly_between_def v turn a b;
  let above = if turn < 0Z then 0Z - v else v in let below = if turn < 0Z then 0Z - turn else turn in let h = height above below in
  let from = most s.bottom_ (most e.low f.low) in let upto = least s.top_ (least e.high f.high) in
  most_def e.low f.low; most_def s.bottom_ (most e.low f.low); least_def e.high f.high; least_def s.top_ (least e.high f.high);
  all_pass_def q (h :: rest); passes_def q h; before_def h a; before_def b h; height_def above below;
  if cross_between e f a b then begin under_it from a below above; over_it upto b below above; scaled below from upto end else ()
let (is_cut_past @ total) (s : span) (e : side) (f : side) (rest : item list) (q : {q : test | all_pass q (crossing s.bottom_ s.top_ e f rest)}) : {u : unit | all_pass q rest} =
  crossing_def s.bottom_ s.top_ e f rest;
  let turn = e.lean * f.rise - f.lean * e.rise in let v = f.cut * e.rise - e.cut * f.rise in
  all_pass_def q (height (if turn < 0Z then 0Z - v else v) (if turn < 0Z then 0Z - turn else turn) :: rest)
let[@def] rec calm_sides (e : side) (l : side list) (a : item) (b : item) : bool = match l with [] -> true | f :: rest -> (not (reaches f a b) || not (cross_between e f a b)) && calm_sides e rest a b
let[@def] rec pairs_calm (l : side list) (a : item) (b : item) : bool = match l with [] -> true | e :: rest -> (not (reaches e a b) || calm_sides e rest a b) && pairs_calm rest a b
let rec (of_one_clear @ total) (s : span) (e : side) (l : side list) (rest : item list) (a : item) (b : {b : item | in_span s a b && all_pass (Outside (a, b)) (crossings_of s.bottom_ s.top_ e l rest)}) :
    {u : unit | (not (reaches e a b) || calm_sides e l a b) && all_pass (Outside (a, b)) rest} =
  crossings_of_def s.bottom_ s.top_ e l rest; calm_sides_def e l a b;
  match l with [] -> () | f :: later ->
    let more = crossings_of s.bottom_ s.top_ e later rest in is_cut_past s e f more (Outside (a, b)); (if reaches e a b && reaches f a b then is_slab_cut s e f more a b else ()); of_one_clear s e later rest a b
let rec (pairs_clear @ total) (s : span) (l : side list) (rest : item list) (a : item) (b : {b : item | in_span s a b && all_pass (Outside (a, b)) (crossings s.bottom_ s.top_ l rest)}) : {u : unit | pairs_calm l a b && all_pass (Outside (a, b)) rest} =
  crossings_def s.bottom_ s.top_ l rest; pairs_calm_def l a b; match l with [] -> () | e :: later -> of_one_clear s e later (crossings s.bottom_ s.top_ later rest) a b; pairs_clear s later rest a b

(* All heights are above 0 below the line, from the bottom on and up to the top. *)
let[@def transparent] first_test (s : span) : test = Is_from (height s.bottom_ 1Z)
let[@def transparent] last_test (s : span) : test = Until (height s.top_ 1Z)
let (inner_right @ total) (s : span) (v : t) (rest : {l : item list | all_pass Positive l && all_pass (first_test s) l && all_pass (last_test s) l}) : {u : unit | let l = inner s.bottom_ s.top_ v rest in all_pass Positive l && all_pass (first_test s) l && all_pass (last_test s) l} =
  inner_kept s v rest Positive; inner_kept s v rest (first_test s); inner_kept s v rest (last_test s); height_def s.top_ 1Z; passes_def (last_test s) (height v 1Z); before_def (height v 1Z) (height s.top_ 1Z); height_def v 1Z; height_def s.bottom_ 1Z; passes_def Positive (height v 1Z); passes_def (first_test s) (height v 1Z); before_def (height s.bottom_ 1Z) (height v 1Z)
let rec (ends_right @ total) (s : span) (l : side list) (rest : {l : item list | all_pass Positive l && all_pass (first_test s) l && all_pass (last_test s) l}) : {u : unit | let k = side_ends s.bottom_ s.top_ l rest in all_pass Positive k && all_pass (first_test s) k && all_pass (last_test s) k} =
  side_ends_def s.bottom_ s.top_ l rest; match l with [] -> () | e :: later -> ends_right s later rest; let more = side_ends s.bottom_ s.top_ later rest in inner_right s e.high more; inner_right s e.low (inner s.bottom_ s.top_ e.high more)
let (crossing_right @ total) (s : span) (e : side) (f : side) (rest : {l : item list | all_pass Positive l && all_pass (first_test s) l && all_pass (last_test s) l}) : {u : unit | let l = crossing s.bottom_ s.top_ e f rest in all_pass Positive l && all_pass (first_test s) l && all_pass (last_test s) l} =
  crossing_def s.bottom_ s.top_ e f rest;
  let turn = e.lean * f.rise - f.lean * e.rise in let v = f.cut * e.rise - e.cut * f.rise in let above = if turn < 0Z then 0Z - v else v in let below = if turn < 0Z then 0Z - turn else turn in let h = height above below in
  let from = most s.bottom_ (most e.low f.low) in most_def s.bottom_ (most e.low f.low);
  height_def above below; height_def s.bottom_ 1Z; all_pass_def Positive (h :: rest); all_pass_def (first_test s) (h :: rest); all_pass_def (last_test s) (h :: rest); passes_def (last_test s) h; height_def s.top_ 1Z; before_def h (height s.top_ 1Z);
  let upto = least s.top_ (least e.high f.high) in least_def s.top_ (least e.high f.high); passes_def Positive h; passes_def (first_test s) h; before_def (height s.bottom_ 1Z) h;
  if turn = 0Z then () else begin scaled below s.bottom_ from; scaled below upto s.top_ end
let rec (crossings_of_right @ total) (s : span) (e : side) (l : side list) (rest : {l : item list | all_pass Positive l && all_pass (first_test s) l && all_pass (last_test s) l}) : {u : unit | let k = crossings_of s.bottom_ s.top_ e l rest in all_pass Positive k && all_pass (first_test s) k && all_pass (last_test s) k} =
  crossings_of_def s.bottom_ s.top_ e l rest; match l with [] -> () | f :: later -> crossings_of_right s e later rest; crossing_right s e f (crossings_of s.bottom_ s.top_ e later rest)
let rec (crossings_right @ total) (s : span) (l : side list) (rest : {l : item list | all_pass Positive l && all_pass (first_test s) l && all_pass (last_test s) l}) : {u : unit | let k = crossings s.bottom_ s.top_ l rest in all_pass Positive k && all_pass (first_test s) k && all_pass (last_test s) k} =
  crossings_def s.bottom_ s.top_ l rest; match l with [] -> () | e :: later -> crossings_right s later rest; crossings_of_right s e later (crossings s.bottom_ s.top_ later rest)

(* {1 The sides of one slab} *)

(* The point is strictly between the heights. *)
let[@def] is_between (a : item) (b : item) (w : height_spot) : bool = a.above * w.n_ < w.y_ * a.below && w.y_ * b.below < b.above * w.n_
let[@def transparent] good_slab (a : item) (b : item) : bool = 0Z < a.below && 0Z < b.below && a.above * b.below < b.above * a.below
let (slab_is_good @ total) (a : item) (b : {b : item | 0Z < a.below && 0Z < b.below}) (w : {w : height_spot | is_between a b w}) : {u : unit | good_slab a b} =
  is_between_def a b w; scaled b.below (a.above * w.n_) (w.y_ * a.below); scaled a.below (w.y_ * b.below) (b.above * w.n_); scaled w.n_ (a.above * b.below) (b.above * a.below);
  let _ : {u : unit | b.below * (a.above * w.n_) = w.n_ * (a.above * b.below) && b.below * (w.y_ * a.below) = a.below * (w.y_ * b.below) && a.below * (b.above * w.n_) = w.n_ * (b.above * a.below)} = () in ()
let (mid_right @ total) (a : item) (b : {b : item | good_slab a b}) : {u : unit | let m = mid_above a b in let d = mid_below a b in 0Z < d && a.above * d < m * a.below && m * b.below < b.above * d} =
  product a.below b.below; let g = b.above * a.below - a.above * b.below in product a.below g; product b.below g;
  let _ : {u : unit | mid_above a b * a.below - a.above * mid_below a b = a.below * g && b.above * mid_below a b - mid_above a b * b.below = b.below * g} = () in ()
(* A whole number [v] beside a height that is not after another one. *)
let (below_both @ total) (v : t) (a : {a : item | 0Z < a.below && v * a.below <= a.above}) (m : t) (d : {d : t | 0Z < d && a.above * d < m * a.below}) : {u : unit | v * d < m} =
  scaled d (v * a.below) a.above; scaled a.below (v * d) m; let _ : {u : unit | d * (v * a.below) = a.below * (v * d)} = () in ()
let (above_both @ total) (v : t) (b : {b : item | 0Z < b.below && b.above <= v * b.below}) (m : t) (d : {d : t | 0Z < d && m * b.below < b.above * d}) : {u : unit | m < v * d} =
  scaled d b.above (v * b.below); scaled b.below m (v * d); let _ : {u : unit | d * (v * b.below) = b.below * (v * d)} = () in ()
(* At every height of the slab the same sides are there. *)
let (there_or_not @ total) (e : side) (a : item) (b : {b : item | good_slab a b && (reaches e a b || beside e a b)}) (m : t) (d : {d : t | 0Z < d && a.above * d < m * a.below && m * b.below < b.above * d}) :
    {u : unit | (e.low * d <= m && m < e.high * d) === reaches e a b} =
  reaches_def e a b; beside_def e a b;
  if reaches e a b then begin below_both e.low a m d; above_both e.high b m d end
  else if e.high * a.below <= a.above then below_both e.high a m d else above_both e.low b m d
let rec (picked_items @ total) (sum : t) (l : side list) (a : item) (b : {b : item | good_slab a b && sides_clear l a b}) (w : {w : height_spot | is_between a b w}) :
    {u : unit | let m = mid_above a b in let d = mid_below a b in let k = at_height m d l in all_pass (There (m, d, a, b)) k && tally sum l w = east_tally sum k w} =
  let m = mid_above a b in let d = mid_below a b in let k = at_height m d l in let q = There (m, d, a, b) in
  at_height_def m d l; sides_clear_def l a b; all_pass_def q k; tally_def sum l w; east_tally_def sum k w; mid_right a b; is_between_def a b w;
  match l with [] -> () | e :: later ->
    picked_items sum later a b w; there_or_not e a b m d; there_or_not e a b w.y_ w.n_; counts_def e w; spans_def e w;
    let i = { above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e } in passes_def q i
let rec (calm_picked @ total) (e : side) (l : side list) (a : item) (b : {b : item | good_slab a b && sides_clear l a b && calm_sides e l a b}) : {u : unit | calm_with e (at_height (mid_above a b) (mid_below a b) l) a b} =
  let m = mid_above a b in let d = mid_below a b in at_height_def m d l; sides_clear_def l a b; calm_sides_def e l a b; calm_with_def e (at_height m d l) a b; mid_right a b;
  match l with [] -> () | f :: later -> there_or_not f a b m d; calm_picked e later a b
let rec (calm_one_more @ total) (e : item) (k : item list) (l : {l : item list | true}) (a : item) (b : {b : item | all_pass (Calm_all (l, a, b)) k && calm_with e.of_ k a b}) : {u : unit | all_pass (Calm_all (e :: l, a, b)) k} =
  let q = Calm_all (l, a, b) in let q2 = Calm_all (e :: l, a, b) in all_pass_def q k; all_pass_def q2 k; calm_with_def e.of_ k a b;
  match k with [] -> () | f :: rest -> passes_def q f; passes_def q2 f; calm_with_def f.of_ (e :: l) a b; either_way e.of_ f.of_ a b; calm_one_more e rest l a b
let rec (all_calm @ total) (l : side list) (a : item) (b : {b : item | good_slab a b && sides_clear l a b && pairs_calm l a b}) : {u : unit | let k = at_height (mid_above a b) (mid_below a b) l in all_pass (Calm_all (k, a, b)) k} =
  let m = mid_above a b in let d = mid_below a b in let k = at_height m d l in at_height_def m d l; sides_clear_def l a b; pairs_calm_def l a b; let q = Calm_all (k, a, b) in all_pass_def q k; mid_right a b;
  match l with [] -> () | e :: later ->
    there_or_not e a b m d; all_calm later a b;
    if reaches e a b then begin
      let j = at_height m d later in let i = { above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e } in
      calm_picked e later a b; calm_one_more i j j a b; passes_def q i; calm_with_def e k a b; never_itself e a b end else ()

(* The same for the sorted list. *)
let rec (calm_is @ total) (e : side) (l : item list) (a : item) (b : item) : {u : unit | calm_with e l a b === all_pass (Calm (e, a, b)) l} =
  calm_with_def e l a b; all_pass_def (Calm (e, a, b)) l; match l with [] -> () | f :: rest -> passes_def (Calm (e, a, b)) f; calm_is e rest a b
let rec (calm_sorted @ total) (k : item list) (l : item list) (a : item) (b : item) (w : height_spot) : {u : unit | all_pass (Calm_all (sorted l, a, b)) k === all_pass (Calm_all (l, a, b)) k} =
  let q = Calm_all (sorted l, a, b) in let r = Calm_all (l, a, b) in all_pass_def q k; all_pass_def r k;
  match k with [] -> () | e :: rest -> passes_def q e; passes_def r e; calm_is e.of_ l a b; calm_is e.of_ (sorted l) a b; sorted_keeps (Calm (e.of_, a, b)) 0Z w l; calm_sorted rest l a b w
let rec (calm_less @ total) (k : item list) (p : item) (l : item list) (a : item) (b : {b : item | all_pass (Calm_all (p :: l, a, b)) k}) : {u : unit | all_pass (Calm_all (l, a, b)) k} =
  let q = Calm_all (p :: l, a, b) in let r = Calm_all (l, a, b) in all_pass_def q k; all_pass_def r k; match k with [] -> () | e :: rest -> passes_def q e; passes_def r e; calm_with_def e.of_ (p :: l) a b; calm_less rest p l a b

(* {1 The order at the middle is the order at every height of the slab} *)

(* [v] / [turn] is where the lines cross. It is before the middle, and not strictly between the two heights, so it is not after any height between them. *)
let (not_yet @ total) (v : t) (turn : t) (a : item) (b : {b : item | 0Z < a.below && 0Z < b.below}) (m : t) (d : {d : t | 0Z < d && m * b.below < b.above * d && a.above * d < m * a.below && v * d <= m * turn}) (y : t)
    (n : {n : t | 0Z < n && a.above * n < y * a.below && y * b.below < b.above * n
      && not (strictly_between v turn a b)}) : {u : unit | v * n <= y * turn} =
  strictly_between_def v turn a b;
  if v * n <= y * turn then ()
  else if turn = 0Z then begin product v d; product v n end
  else begin
    let above = if turn < 0Z then 0Z - v else v in let below = if turn < 0Z then 0Z - turn else turn in
    (* from a height p / q strictly before (above / below), and a = A / c before p / q *)
    let up (p : t) (q : {q : t | 0Z < q && p * below < above * q && a.above * q < p * a.below}) : {u : unit | a.above * below < above * a.below} =
      scaled below (a.above * q) (p * a.below); scaled a.below (p * below) (above * q); scaled q (a.above * below) (above * a.below);
      let _ : {u : unit | below * (a.above * q) = q * (a.above * below) && below * (p * a.below) = a.below * (p * below) && a.below * (above * q) = q * (above * a.below)} = () in () in
    let down (p : t) (q : {q : t | 0Z < q && above * q <= p * below && p * b.below < b.above * q}) : {u : unit | above * b.below < b.above * below} =
      scaled b.below (above * q) (p * below); scaled below (p * b.below) (b.above * q); scaled q (above * b.below) (b.above * below);
      let _ : {u : unit | b.below * (above * q) = q * (above * b.below) && b.below * (p * below) = below * (p * b.below) && below * (b.above * q) = q * (b.above * below)} = () in () in
    let _ : {u : unit | (0Z - v) * n = 0Z - v * n && (0Z - v) * d = 0Z - v * d && y * (0Z - turn) = 0Z - y * turn && m * (0Z - turn) = 0Z - m * turn} = () in
    if 0Z < turn then begin up y n; down m d end else begin up m d; down y n end
  end
let (gap_is @ total) (g : side) (h : side) (v : {v : t | v = g.cut * h.rise - h.cut * g.rise}) (turn : {t_ : t | t_ = h.lean * g.rise - g.lean * h.rise}) (p : t) (q : t) :
    {u : unit | (g.cut * q + p * g.lean) * h.rise - (h.cut * q + p * h.lean) * g.rise = v * q - p * turn} = ()
(* The line of [f] is not east of the line of [e] at the height of the point. *)
let[@def] not_east (f : side) (e : side) (w : height_spot) : bool = (f.cut * w.n_ + w.y_ * f.lean) * e.rise <= (e.cut * w.n_ + w.y_ * e.lean) * f.rise
let (keeps_order @ total) (e : item) (f : {f : item | before e f}) (a : item) (b : {b : item | good_slab a b && not (cross_between e.of_ f.of_ a b)
      && passes (There (mid_above a b, mid_below a b, a, b)) e && passes (There (mid_above a b, mid_below a b, a, b)) f}) (w : {w : height_spot | is_between a b w}) : {u : unit | not_east f.of_ e.of_ w} =
  let m = mid_above a b in let d = mid_below a b in let q = There (m, d, a, b) in let g = f.of_ in let h = e.of_ in
  passes_def q e; passes_def q f; before_def e f; mid_right a b; is_between_def a b w; not_east_def g h w; cross_between_def h g a b; turn_between_def h g;
  let v = g.cut * h.rise - h.cut * g.rise in let turn = h.lean * g.rise - g.lean * h.rise in
  gap_is g h v turn m d; gap_is g h v turn w.y_ w.n_;
  let _ : {u : unit | (0Z - (h.cut * d + m * h.lean)) * g.rise = 0Z - (h.cut * d + m * h.lean) * g.rise && (0Z - (g.cut * d + m * g.lean)) * h.rise = 0Z - (g.cut * d + m * g.lean) * h.rise} = () in
  let _ : {u : unit | v * d <= m * turn} = () in
  not_yet v turn a b m d w.y_ w.n_
(* So if the point is west of [f] it is west of [e], and if it is east of [e] or on it, it is so of [f]. *)
let (west_of_both @ total) (f : side) (e : {e : side | right_side e && right_side f}) (w : {w : height_spot | not_east f e w}) : {u : unit | (not (west_of_side f w) || west_of_side e w) && (not (east_of_side e w) || east_of_side f w)} =
  right_side_def e; right_side_def f; not_east_def f e w; west_of_side_def f w; west_of_side_def e w; east_of_side_def e w; east_of_side_def f w;
  let le = e.cut * w.n_ + w.y_ * e.lean in let lf = f.cut * w.n_ + w.y_ * f.lean in let x = w.x_ in
  scaled e.rise (x * f.rise) lf; scaled f.rise (x * e.rise) le; scaled e.rise lf (x * f.rise); scaled f.rise le (x * e.rise);
  let _ : {u : unit | e.rise * (x * f.rise) = f.rise * (x * e.rise)} = () in ()
