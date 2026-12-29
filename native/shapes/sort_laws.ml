(* Sorting of items keeps what holds for each of them, and what they add up to for a point, and puts them in order. *)
open Bigint
open Shape_spec
open Cell_spec

(* {1 A point}  (x / n, y / n). *)

type height_spot = { x_ : t; y_ : t; n_ : {n : t | 0Z < n} }
(* The point is to the west of the line of the side, at its own height; and the height of the point is that of a point of the side. *)
let[@def] west_of_side (e : side) (w : height_spot) : bool = w.x_ * e.rise < e.cut * w.n_ + w.y_ * e.lean
let[@def] east_of_side (e : side) (w : height_spot) : bool = e.cut * w.n_ + w.y_ * e.lean < w.x_ * e.rise
let[@def] on_line_of (e : side) (w : height_spot) : bool = not (west_of_side e w) && not (east_of_side e w)
let[@def] spans (e : side) (w : height_spot) : bool = e.low * w.n_ <= w.y_ && w.y_ < e.high * w.n_
let[@def] counts (e : side) (w : height_spot) : bool = spans e w && west_of_side e w

(* {1 What sides add up to}  The number of sides of a part, the turns of a ring, and the sum of turns times weight. *)

type sum = Of_part of t | Of_ring of t * t | Weighted
let[@def] weight_at (s : sum) (e : side) : t =
  match s with Of_part p -> if e.of_part = p then 1Z else 0Z | Of_ring (p, r) -> if e.of_part = p && e.of_ring = r then e.climbs else 0Z | Weighted -> e.climbs * e.weight
(* Over the sides that count for the point. *)
let[@def] rec tally (s : sum) (l : side list) (w : height_spot) : t = match l with [] -> 0Z | e :: rest -> tally s rest w + (if counts e w then weight_at s e else 0Z)
(* Over the items whose line passes east of the point, and over all of them. *)
let[@def] rec east_tally (s : sum) (l : item list) (w : height_spot) : t = match l with [] -> 0Z | e :: rest -> east_tally s rest w + (if west_of_side e.of_ w then weight_at s e.of_ else 0Z)
let[@def] rec whole_tally (s : sum) (l : item list) : t = match l with [] -> 0Z | e :: rest -> whole_tally s rest + weight_at s e.of_

(* {1 What holds for each item} *)

let[@def] right_side (e : side) : bool = 0Z < e.rise && e.high = e.low + e.rise
(* The side is there from the height [a] to the height [b]. *)
let[@def] reaches (e : side) (a : item) (b : item) : bool = e.low * a.below <= a.above && b.above <= e.high * b.below
(* The lines of two sides cross strictly between the heights [a] and [b]. *)
let[@def] turn_between (e : side) (f : side) : t = e.lean * f.rise - f.lean * e.rise
(* The height [v] / [turn] is strictly between [a] and [b]. *)
let[@def] strictly_between (v : t) (turn : t) (a : item) (b : item) : bool =
  if 0Z < turn then a.above * turn < v * a.below && v * b.below < b.above * turn
  else if turn < 0Z then a.above * (0Z - turn) < (0Z - v) * a.below && (0Z - v) * b.below < b.above * (0Z - turn)
  else false
let[@def] cross_between (e : side) (f : side) (a : item) (b : item) : bool = strictly_between (f.cut * e.rise - e.cut * f.rise) (turn_between e f) a b
let[@def] rec calm_with (e : side) (l : item list) (a : item) (b : item) : bool = match l with [] -> true | f :: rest -> not (cross_between e f.of_ a b) && calm_with e rest a b

type test = Positive | From of item | Outside of item * item | There of t * t * item * item | Calm of side * item * item | Calm_all of item list * item * item | West of height_spot | Off of height_spot | Until of item | Below of item | At_mid of t * t
let[@def] passes (q : test) (i : item) : bool =
  match q with
  | Positive -> 0Z < i.below
  | From a -> before a i
  | Outside (a, b) -> before i a || before b i
  | There (m, d, a, b) -> i.above = 0Z - (i.of_.cut * d + m * i.of_.lean) && i.below = i.of_.rise && right_side i.of_ && reaches i.of_ a b
  | Calm (e, a, b) -> not (cross_between e i.of_ a b)
  | Calm_all (l, a, b) -> calm_with i.of_ l a b
  | West w -> west_of_side i.of_ w
  | Off w -> not (on_line_of i.of_ w)
  | Until b -> before i b
  | Below b -> not (before b i)
  | At_mid (m, d) -> i.above = 0Z - (i.of_.cut * d + m * i.of_.lean) && i.below = i.of_.rise && right_side i.of_
let[@def] rec all_pass (q : test) (l : item list) : bool = match l with [] -> true | i :: rest -> passes q i && all_pass q rest

(* {1 Merging} *)

let[@def] rec each_pass (q : test) (l : item list list) : bool = match l with [] -> true | k :: rest -> all_pass q k && each_pass q rest
let[@def] rec each_east (s : sum) (l : item list list) (w : height_spot) : t = match l with [] -> 0Z | k :: rest -> east_tally s k w + each_east s rest w
let[@def] rec each_whole (s : sum) (l : item list list) : t = match l with [] -> 0Z | k :: rest -> whole_tally s k + each_whole s rest

let rec (merged_keeps @ total) (q : test) (s : sum) (w : height_spot) (k : item list) (l : item list) :
    {u : unit | all_pass q (merged k l) === (all_pass q k && all_pass q l) && east_tally s (merged k l) w = east_tally s k w + east_tally s l w && whole_tally s (merged k l) = whole_tally s k + whole_tally s l} =
  merged_def k l; let m = merged k l in
  all_pass_def q k; all_pass_def q l; all_pass_def q m; east_tally_def s k w; east_tally_def s l w; east_tally_def s m w; whole_tally_def s k; whole_tally_def s l; whole_tally_def s m;
  match k with
  | [] -> ()
  | p :: k_later ->
    (match l with
     | [] -> ()
     | r :: l_later -> size_def k; size_def l; size_up k_later; size_up l_later; if before p r then merged_keeps q s w k_later l else merged_keeps q s w k l_later)
[@@decreases size k + size l]
let rec (by_two_keeps @ total) (q : test) (s : sum) (w : height_spot) (l : item list list) :
    {u : unit | each_pass q (merged_by_two l) === each_pass q l && each_east s (merged_by_two l) w = each_east s l w && each_whole s (merged_by_two l) = each_whole s l} =
  merged_by_two_def l; let m = merged_by_two l in each_pass_def q l; each_pass_def q m; each_east_def s l w; each_east_def s m w; each_whole_def s l; each_whole_def s m;
  match l with [] -> () | k :: later -> each_pass_def q later; each_east_def s later w; each_whole_def s later; (match later with [] -> () | n :: rest -> merged_keeps q s w k n; by_two_keeps q s w rest)
let rec (all_merged_keeps @ total) (q : test) (s : sum) (w : height_spot) (l : item list list) :
    {u : unit | all_pass q (all_merged l) === each_pass q l && east_tally s (all_merged l) w = each_east s l w && whole_tally s (all_merged l) = each_whole s l} =
  all_merged_def l; each_pass_def q l; each_east_def s l w; each_whole_def s l; all_pass_def q []; east_tally_def s [] w; whole_tally_def s [];
  match l with [] -> () | k :: rest -> all_merged_keeps q s w rest; merged_keeps q s w k (all_merged rest)
let rec (merged_in_keeps @ total) (rounds : t) (q : test) (s : sum) (w : height_spot) (l : item list list) :
    {u : unit | let m = merged_in rounds l in all_pass q m === each_pass q l && east_tally s m w = each_east s l w && whole_tally s m = each_whole s l} =
  merged_in_def rounds l; if 0Z < rounds then begin by_two_keeps q s w l; merged_in_keeps (rounds - 1Z) q s w (merged_by_two l) end else all_merged_keeps q s w l
[@@decreases if 0Z < rounds then rounds else 0Z]
let rec (single_keeps @ total) (q : test) (s : sum) (w : height_spot) (l : item list) :
    {u : unit | each_pass q (single l) === all_pass q l && each_east s (single l) w = east_tally s l w && each_whole s (single l) = whole_tally s l} =
  let m = single l in single_def l; each_pass_def q m; each_east_def s m w; each_whole_def s m; all_pass_def q l; east_tally_def s l w; whole_tally_def s l;
  match l with [] -> () | p :: rest -> let k = [ p ] in all_pass_def q k; east_tally_def s k w; whole_tally_def s k; all_pass_def q []; east_tally_def s [] w; whole_tally_def s []; single_keeps q s w rest
let (sorted_keeps @ total) (q : test) (s : sum) (w : height_spot) (l : item list) :
    {u : unit | let m = sorted l in all_pass q m === all_pass q l && east_tally s m w = east_tally s l w && whole_tally s m = whole_tally s l} =
  sorted_def l; single_keeps q s w l; merged_in_keeps 24Z q s w (single l)

(* {1 In order}  Each item is not after the next. *)

let[@def] rec rising (l : item list) : bool = match l with [] -> true | p :: rest -> (match rest with [] -> true | q :: _ -> before p q) && rising rest
let[@def] rec all_rising (l : item list list) : bool = match l with [] -> true | k :: rest -> rising k && all_rising rest
let[@def] first_from (p : item) (l : item list) : bool = match l with [] -> true | q :: _ -> before p q
let rec (merged_rises @ total) (p : item) (k : {k : item list | rising k}) (l : {l : item list | rising l}) :
    {u : unit | rising (merged k l) && (not (first_from p k && first_from p l) || first_from p (merged k l))} =
  merged_def k l; let m = merged k l in rising_def k; rising_def l; rising_def m; first_from_def p k; first_from_def p l; first_from_def p m;
  match k with
  | [] -> ()
  | a :: k_later ->
    (match l with
     | [] -> ()
     | b :: l_later ->
       size_def k; size_def l; size_up k_later; size_up l_later; before_def a b; before_def b a;
       if before a b then begin merged_rises a k_later l; first_from_def a k_later; first_from_def a l; first_from_def a (merged k_later l) end
       else begin merged_rises b k l_later; first_from_def b k; first_from_def b l_later; first_from_def b (merged k l_later) end)
[@@decreases size k + size l]
let rec (by_two_rises @ total) (l : {l : item list list | all_rising l}) : {u : unit | all_rising (merged_by_two l)} =
  merged_by_two_def l; all_rising_def l; all_rising_def (merged_by_two l);
  match l with [] -> () | k :: later -> all_rising_def later; (match later with [] -> () | m :: rest -> merged_rises (height 0Z 1Z) k m; by_two_rises rest)
let rec (all_merged_rises @ total) (l : {l : item list list | all_rising l}) : {u : unit | rising (all_merged l)} =
  all_merged_def l; all_rising_def l; rising_def []; match l with [] -> () | k :: rest -> all_merged_rises rest; merged_rises (height 0Z 1Z) k (all_merged rest)
let rec (merged_in_rises @ total) (rounds : t) (l : {l : item list list | all_rising l}) : {u : unit | rising (merged_in rounds l)} =
  merged_in_def rounds l; if 0Z < rounds then begin by_two_rises l; merged_in_rises (rounds - 1Z) (merged_by_two l) end else all_merged_rises l
[@@decreases if 0Z < rounds then rounds else 0Z]
let rec (single_rises @ total) (l : item list) : {u : unit | all_rising (single l)} =
  single_def l; all_rising_def (single l); match l with [] -> () | p :: rest -> rising_def [ p ]; rising_def []; single_rises rest
let (sorted_rises @ total) (l : item list) : {u : unit | rising (sorted l)} = sorted_def l; single_rises l; merged_in_rises 24Z (single l)
