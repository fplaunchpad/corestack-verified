(* Why the figures of sorting.ml are those of figure_spec.ml, and the step of the program that gives them. *)
open Bigint
open Figure_spec
open Sorting

(* {1 The order changes no sum} *)

type what = Sum of sum * t | Has of t * t (* group, value *) | Light (* a weight below 1 *) | Lower of t (* a group below this *)
let[@def] gives (w : what) (m : member) : t =
  match w with
  | Sum (s, g) -> adds s g m
  | Has (g, v) -> if m.group <> g then 0Z else (match m.first with Missing -> 0Z | Known a -> if a = v then 1Z else 0Z)
  | Light -> if m.weight < 1Z then 1Z else 0Z
  | Lower g -> if m.group < g then 1Z else 0Z
let[@def] rec sum_of (w : what) (l : member list) : t = match l with [] -> 0Z | m :: rest -> gives w m + sum_of w rest
let[@def] rec sum_all (w : what) (l : member list list) : t = match l with [] -> 0Z | a :: rest -> sum_of w a + sum_all w rest

let rec (total_is @ total) (s : sum) (g : t) (l : member list) : {u : unit | total s g l = sum_of (Sum (s, g)) l} =
  let w = Sum (s, g) in total_def s g l; sum_of_def w l; match l with [] -> () | m :: rest -> gives_def w m; total_is s g rest
let rec (merged_adds @ total) (w : what) (a : member list) (b : member list) : {u : unit | sum_of w (merged a b) = sum_of w a + sum_of w b} =
  merged_def a b; sum_of_def w a; sum_of_def w b; sum_of_def w (merged a b); size_def a; size_def b;
  match a, b with p :: later, q :: more -> size_up later; size_up more; if before p q then merged_adds w later b else merged_adds w a more | _ -> ()
[@@decreases size a + size b]
let rec (by_two_adds @ total) (w : what) (l : member list list) : {u : unit | sum_all w (by_two l) = sum_all w l} =
  by_two_def l; sum_all_def w l; sum_all_def w (by_two l); match l with [] -> () | a :: later -> sum_all_def w later; (match later with [] -> () | b :: rest -> merged_adds w a b; by_two_adds w rest)
let rec (all_adds @ total) (w : what) (l : member list list) : {u : unit | sum_of w (all_merged l) = sum_all w l} =
  all_merged_def l; sum_all_def w l; sum_of_def w []; match l with [] -> () | a :: later -> merged_adds w a (all_merged later); all_adds w later
let rec (rounds_add @ total) (w : what) (n : t) (l : member list list) : {u : unit | sum_of w (merged_in n l) = sum_all w l} =
  merged_in_def n l; if 0Z < n then begin by_two_adds w l; rounds_add w (n - 1Z) (by_two l) end else all_adds w l
[@@decreases if 0Z < n then n else 0Z]
let rec (single_adds @ total) (w : what) (l : member list) : {u : unit | sum_all w (single l) = sum_of w l} =
  single_def l; sum_all_def w (single l); sum_of_def w l; match l with [] -> () | m :: rest -> sum_of_def w [ m ]; sum_of_def w []; single_adds w rest
let (sorted_adds @ total) (w : what) (l : member list) : {u : unit | sum_of w (sorted l) = sum_of w l} = sorted_def l; rounds_add w 24Z (single l); single_adds w l

(* {1 They are in order} *)

let[@def] rec ordered (l : member list) : bool = match l with [] -> true | p :: rest -> (match rest with [] -> true | q :: _ -> before p q) && ordered rest
let[@def] rec all_ordered (l : member list list) : bool = match l with [] -> true | a :: rest -> ordered a && all_ordered rest
let rec (merged_ordered @ total) (a : {a : member list | ordered a}) (b : {b : member list | ordered b}) :
    {u : unit | ordered (merged a b) && (match merged a b, a, b with [], [], [] -> true | r :: _, p :: _, [] -> r === p | r :: _, [], q :: _ -> r === q | r :: _, p :: _, q :: _ -> r === p || r === q | _ -> false)} =
  merged_def a b; ordered_def a; ordered_def b; ordered_def (merged a b); size_def a; size_def b;
  match a, b with
  | p :: later, q :: more -> before_def p q; before_def q p; size_up later; size_up more; if before p q then merged_ordered later b else merged_ordered a more
  | _ -> ()
[@@decreases size a + size b]
let rec (by_two_ordered @ total) (l : {l : member list list | all_ordered l}) : {u : unit | all_ordered (by_two l)} =
  by_two_def l; all_ordered_def l; all_ordered_def (by_two l); match l with [] -> () | a :: later -> all_ordered_def later; (match later with [] -> () | b :: rest -> merged_ordered a b; by_two_ordered rest)
let rec (all_merged_ordered @ total) (l : {l : member list list | all_ordered l}) : {u : unit | ordered (all_merged l)} =
  all_merged_def l; all_ordered_def l; ordered_def []; match l with [] -> () | a :: later -> all_merged_ordered later; merged_ordered a (all_merged later)
let rec (rounds_ordered @ total) (n : t) (l : {l : member list list | all_ordered l}) : {u : unit | ordered (merged_in n l)} =
  merged_in_def n l; if 0Z < n then begin by_two_ordered l; rounds_ordered (n - 1Z) (by_two l) end else all_merged_ordered l
[@@decreases if 0Z < n then n else 0Z]
let rec (single_ordered @ total) (l : member list) : {u : unit | all_ordered (single l)} =
  single_def l; all_ordered_def (single l); match l with [] -> () | m :: rest -> ordered_def [ m ]; ordered_def []; single_ordered rest
let (sorted_ordered @ total) (l : member list) : {u : unit | ordered (sorted l)} = sorted_def l; single_ordered l; rounds_ordered 24Z (single l)

(* {1 One group}  In a sorted list without a group below [g] the members of [g] are at the front. *)

let rec (no_less @ total) (w : {w : what | w === Light || (match w with Has _ | Lower _ -> true | Sum _ | Light -> false)}) (l : member list) : {u : unit | 0Z <= sum_of w l} =
  sum_of_def w l; match l with [] -> () | m :: rest -> gives_def w m; no_less w rest
let rec (later_groups @ total) (g : t) (m : {m : member | g <= m.group}) (l : {l : member list | ordered (m :: l)}) : {u : unit | sum_of (Lower g) l = 0Z} =
  ordered_def (m :: l); sum_of_def (Lower g) l; match l with [] -> () | q :: rest -> before_def m q; gives_def (Lower g) q; later_groups g q rest
(* A group below all others adds nothing. *)
let rec (not_there @ total) (w : {w : what | match w with Sum _ | Has _ -> true | _ -> false}) (g : {g : t | match w with Sum (_, k) | Has (k, _) -> k = g | _ -> true}) (l : {l : member list | sum_of (Lower (g + 1Z)) l = 0Z}) : {u : unit | sum_of w l = 0Z} =
  sum_of_def w l; sum_of_def (Lower (g + 1Z)) l;
  match l with [] -> () | m :: rest -> gives_def w m; gives_def (Lower (g + 1Z)) m; no_less (Lower (g + 1Z)) rest; (match w with Sum (s, k) -> adds_def s k m | _ -> ()); not_there w g rest
let rec (run_is @ total) (g : t) (l : {l : member list | ordered l && sum_of (Lower g) l = 0Z && sum_of Light l = 0Z}) :
    {u : unit | let r = run_of g l in ordered r.front && ordered r.behind && sum_of (Lower (g + 1Z)) r.behind = 0Z && sum_of Light r.front = 0Z && sum_of Light r.behind = 0Z
      && (match r.front, l with [], _ -> true | p :: _, q :: _ -> p === q | _ -> false)} =
  let r = run_of g l in
  run_of_def g l; ordered_def l; ordered_def r.front; ordered_def r.behind; sum_of_def (Lower g) l; sum_of_def Light l; sum_of_def Light r.front; sum_of_def (Lower (g + 1Z)) r.behind;
  match l with
  | [] -> ()
  | m :: rest ->
    gives_def (Lower g) m; gives_def Light m; no_less (Lower g) rest; no_less Light rest;
    if m.group = g then run_is g rest else begin gives_def (Lower (g + 1Z)) m; later_groups (g + 1Z) m rest end
let rec (run_adds @ total) (w : what) (g : t) (l : member list) : {u : unit | let r = run_of g l in sum_of w l = sum_of w r.front + sum_of w r.behind} =
  let r = run_of g l in run_of_def g l; sum_of_def w l; sum_of_def w r.front; sum_of_def w r.behind; match l with [] -> () | m :: rest -> if m.group = g then run_adds w g rest else ()
let rec (one_group @ total) (g : t) (l : member list) (k : {k : t | k <> g}) (w : {w : what | match w with Sum (_, i) | Has (i, _) -> i = k | _ -> false}) : {u : unit | sum_of w (run_of g l).front = 0Z} =
  let r = run_of g l in run_of_def g l; sum_of_def w r.front; match l with [] -> () | m :: rest -> if m.group = g then begin gives_def w m; (match w with Sum (s, i) -> adds_def s i m | _ -> ()); one_group g rest k w end else ()

(* {1 The median} *)

(* The lowest value that reaches half: it is one of the values, it reaches half, and no value that does is lower. *)
let rec (lowest_is @ total) (g : t) (all : member list) (l : member list) : {u : unit | match lowest g all l with Missing -> true | Known v -> 1Z <= sum_of (Has (g, v)) l && is_half g all v} =
  lowest_def g all l;
  match l with
  | [] -> ()
  | m :: rest ->
    lowest_is g all rest;
    (match lowest g all l with Missing -> () | Known v -> let w = Has (g, v) in sum_of_def w l; gives_def w m; no_less w rest)
let rec (lowest_least @ total) (g : t) (all : member list) (l : member list) (w : {w : t | 1Z <= sum_of (Has (g, w)) l && is_half g all w}) : {u : unit | match lowest g all l with Missing -> false | Known v -> v <= w} =
  let h = Has (g, w) in lowest_def g all l; sum_of_def h l;
  match l with [] -> () | m :: rest -> gives_def h m; if 1Z <= sum_of h rest then lowest_least g all rest w else ()

let (weight_adds @ total) (g : t) (w : t) (m : member) : {u : unit | adds Weights g m = (if m.group <> g then 0Z else match m.first with Missing -> 0Z | Known _ -> m.weight)
    && adds (Weights_upto w) g m = (if m.group <> g then 0Z else match m.first with Missing -> 0Z | Known v -> if v <= w then m.weight else 0Z)} = adds_def Weights g m; adds_def (Weights_upto w) g m

(* All members are of the group [g]. *)
let[@def] rec all_in (g : t) (l : member list) : bool = match l with [] -> true | m :: rest -> m.group = g && all_in g rest
let rec (front_in @ total) (g : t) (l : member list) : {u : unit | all_in g (run_of g l).front} = run_of_def g l; all_in_def g (run_of g l).front; match l with [] -> () | _ :: rest -> front_in g rest

(* No value behind a value is lower, so none below it adds a weight. *)
let rec (none_lower @ total) (g : t) (m : {m : member | match m.first with Missing -> false | Known _ -> true}) (l : {l : member list | ordered (m :: l) && all_in g (m :: l)}) (w : {w : t | match m.first with Missing -> true | Known v -> w < v}) :
    {u : unit | total (Weights_upto w) g l = 0Z} =
  ordered_def (m :: l); all_in_def g (m :: l); total_def (Weights_upto w) g l;
  match l with [] -> () | q :: rest -> before_def m q; weight_adds g w q; all_in_def g l; none_lower g q rest w
let rec (upto_up @ total) (g : t) (l : {l : member list | sum_of Light l = 0Z}) (w : t) : {u : unit | 0Z <= total (Weights_upto w) g l && total (Weights_upto w) g l <= total Weights g l} =
  total_def (Weights_upto w) g l; total_def Weights g l; sum_of_def Light l; match l with [] -> () | m :: rest -> gives_def Light m; no_less Light rest; weight_adds g w m; upto_up g rest w

type behind_ = {l : member list | ordered l && sum_of Light l = 0Z}
let rec (middle_is @ total) (g : t) (sum : {s : t | 0Z <= s}) (l : {l : behind_ | all_in g l}) (all : {a : t | a = sum + total Weights g l && (2Z * sum < a || total Weights g l = 0Z)}) :
    {u : unit | match middle all sum l with Missing -> total Weights g l = 0Z | Known v -> 1Z <= sum_of (Has (g, v)) l && all <= 2Z * (sum + total (Weights_upto v) g l)} =
  middle_def all sum l; ordered_def l; all_in_def g l; total_def Weights g l; sum_of_def Light l;
  match l with
  | [] -> ()
  | m :: rest ->
    gives_def Light m; no_less Light rest; upto_up g rest 0Z; weight_adds g 0Z m;
    (match m.first with
     | Missing -> middle_is g sum rest all
     | Known _ -> if all <= 2Z * (sum + m.weight) then () else middle_is g (sum + m.weight) rest all);
    (match middle all sum l with
     | Missing -> ()
     | Known v ->
       let h = Has (g, v) in sum_of_def h l; gives_def h m; no_less h rest; total_def (Weights_upto v) g l; weight_adds g v m; upto_up g rest v;
       match m.first with Known a -> if v < a then none_lower g m rest v else () | Missing -> ())
let rec (middle_least @ total) (g : t) (all : t) (sum : {s : t | 2Z * s < all}) (l : {l : behind_ | all_in g l}) (w : {w : t | match middle all sum l with Missing -> true | Known v -> w < v}) :
    {u : unit | match middle all sum l with Missing -> true | Known _ -> 2Z * (sum + total (Weights_upto w) g l) < all} =
  middle_def all sum l; ordered_def l; all_in_def g l; total_def (Weights_upto w) g l; sum_of_def Light l;
  match l with
  | [] -> ()
  | m :: rest ->
    gives_def Light m; no_less Light rest; weight_adds g w m;
    (match m.first with
     | Missing -> middle_least g all sum rest w
     | Known a ->
       if all <= 2Z * (sum + m.weight) then none_lower g m rest w
       else begin middle_least g all (sum + m.weight) rest w; if a <= w then () else none_lower g m rest w end)

let rec (has_weight @ total) (g : t) (l : {l : member list | sum_of Light l = 0Z}) (v : {v : t | 1Z <= sum_of (Has (g, v)) l}) : {u : unit | 1Z <= total Weights g l} =
  let h = Has (g, v) in sum_of_def h l; total_def Weights g l; sum_of_def Light l;
  match l with [] -> () | m :: rest -> gives_def h m; gives_def Light m; no_less Light rest; weight_adds g v m; upto_up g rest v; if 1Z <= sum_of h rest then has_weight g rest v else ()

(* [all] are all members, [l] is sorted and has those of the groups from [g] on. *)
let[@def] is_rest (all : member list) (g : t) (l : member list) (w : what) : bool = match w with Sum (_, k) | Has (k, _) -> k < g || sum_of w l = sum_of w all | _ -> true

let (median_is @ total) (all : {a : member list | sum_of Light a = 0Z}) (g : t) (l : {l : member list | ordered l && sum_of (Lower g) l = 0Z && sum_of Light l = 0Z})
    (rest : ((w : what) -> {u : unit | is_rest all g l w}) @ total) : {u : unit | middle (total Weights g (run_of g l).front) 0Z (run_of g l).front === lowest g all all} =
  let r = run_of g l in let f = r.front in let h = total Weights g f in
  run_is g l; front_in g l; upto_up g f 0Z; middle_is g 0Z f h; lowest_is g all all;
  let same (w : {w : what | match w with Sum (_, k) | Has (k, _) -> k = g | _ -> false}) : {u : unit | sum_of w f = sum_of w all} = rest w; is_rest_def all g l w; run_adds w g l; not_there w g r.behind in
  same (Sum (Weights, g)); total_is Weights g f; total_is Weights g all;
  let half (v : t) : {u : unit | is_half g all v === (h <= 2Z * total (Weights_upto v) g f)} = same (Sum (Weights_upto v, g)); total_is (Weights_upto v) g f; total_is (Weights_upto v) g all; is_half_def g all v in
  match middle h 0Z f, lowest g all all with
  | Missing, Missing -> ()
  | Known v, Missing -> same (Has (g, v)); half v; lowest_least g all all v
  | Missing, Known v -> has_weight g all v
  | Known v, Known w -> same (Has (g, v)); same (Has (g, w)); half v; half w; lowest_least g all all v; has_weight g f v; if w < v then middle_least g h 0Z f w else ()

(* {1 All groups} *)

let rec (each_is @ total) (figure : figure) (turn : turn) (times : t) (all : {a : member list | sum_of Light a = 0Z}) (g : t) (last : t) (l : {l : member list | ordered l && sum_of (Lower g) l = 0Z && sum_of Light l = 0Z})
    (rest : ((w : what) -> {u : unit | is_rest all g l w}) @ total) : {u : unit | each figure turn times l g last === figures figure turn times all g last} =
  each_def figure turn times l g last; figures_def figure turn times all g last;
  if g <= last then begin
    let r = run_of g l in let f = r.front in
    run_is g l;
    let same (s : sum) : {u : unit | total s g f = total s g all} = let w = Sum (s, g) in rest w; is_rest_def all g l w; run_adds w g l; not_there w g r.behind; total_is s g f; total_is s g all in
    figure_of_run_def figure turn times g f; figure_of_def figure turn times g f; figure_of_def figure turn times g all;
    same Values; same Weights; same Products; same Pairs; same Firsts; same Seconds;
    (match figure with Median -> median_is all g l (fun w -> rest w) | _ -> ());
    let after (w : what) : {u : unit | is_rest all (g + 1Z) r.behind w} =
      rest w; is_rest_def all g l w; is_rest_def all (g + 1Z) r.behind w; run_adds w g l; (match w with Sum (_, k) | Has (k, _) -> if g < k then one_group g l k w else () | _ -> ()) in
    each_is figure turn times all (g + 1Z) last r.behind (fun w -> after w)
  end else ()
[@@decreases if g <= last then last + 1Z - g else 0Z]

let rec (heavy @ total) (l : {l : member list | Question_spec.weights_right l}) : {u : unit | sum_of Light l = 0Z} =
  Question_spec.weights_right_def l; sum_of_def Light l; match l with [] -> () | m :: rest -> gives_def Light m; heavy rest
let rec (none_below @ total) (last : t) (l : {l : member list | Question_spec.groups_right last l}) : {u : unit | sum_of (Lower 1Z) l = 0Z} =
  Question_spec.groups_right_def last l; sum_of_def (Lower 1Z) l; match l with [] -> () | m :: rest -> gives_def (Lower 1Z) m; none_below last rest
let (quick @ total) (figure : figure) (turn : turn) (times : t) (last : t) (l : {l : member list | Question_spec.groups_right last l && Question_spec.weights_right l}) :
    {r : value list | r === figures figure turn times l 1Z last} =
  let s = sorted l in
  ghost_ (heavy l; none_below last l; sorted_ordered l; sorted_adds Light l; sorted_adds (Lower 1Z) l;
    let all (w : what) : {u : unit | is_rest l 1Z s w} = sorted_adds w l; is_rest_def l 1Z s w in each_is figure turn times l 1Z last s (fun w -> all w));
  each figure turn times s 1Z last
