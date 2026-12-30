(* The line between four cells, the days that count and the figures: the definition is right by the second statement, and no other figures are. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec
open Chain_spec
open Between_spec
open Plain_between

let (there @ total) (low : t) (v : t) (high : t) : {u : unit | in_ low v high === not (outside low v high)} = in__def low v high; Common_laws.range_is low v high
let (product @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
let (product_0 @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let (longer @ total) (a : t) (b : {b : t | a < b}) (q : {q : t | 0Z < q}) : {u : unit | a * q + q <= b * q} = let _ : {u : unit | b * q = a * q + (b - a) * q} = () in ()

(* {1 The line between four cells} *)

let (part_is @ total) (c : chain) : {u : unit | let w = cell_weights c in w.Forest_spec.w1 = part_of c false false && w.Forest_spec.w2 = part_of c true false && w.Forest_spec.w3 = part_of c false true && w.Forest_spec.w4 = part_of c true true} =
  cell_weights_def c; Forest_spec.weights_of_def { left = 0Z; right = 1_000_000_000Z; below = 0Z; above = 1_000_000_000Z } c.to_right c.upward;
  part_of_def c false false; part_of_def c true false; part_of_def c false true; part_of_def c true true; side_part_def false c.to_right; side_part_def true c.to_right; side_part_def false c.upward; side_part_def true c.upward
let[@def] placed (c : chain) : bool = 0Z <= c.to_right && c.to_right <= 1_000_000_000Z && 0Z <= c.upward && c.upward <= 1_000_000_000Z
let (parts_up @ total) (c : {c : chain | placed c}) (r : bool) (u : bool) : {x : unit | 0Z <= part_of c r u} =
  placed_def c; part_of_def c r u; side_part_def r c.to_right; side_part_def u c.upward; product_0 (side_part r c.to_right) (side_part u c.upward)
(* One more cell on the line: the numbers of one image are counted once, so the lower number of the sum stays 1. *)
let[@def] adds (k : cell) : t = match k.number with None -> 0Z | Some v -> k.counts * v
let[@def] weighs (k : cell) : t = match k.number with None -> 0Z | Some _ -> k.counts
let[@def] is_gap (k : cell) : bool = k.counts <> 0Z && (match k.number with None -> true | Some _ -> false)
let (cell_is @ total) (c : chain) (v : t option) (y : {y : Forest_spec.line | y.Forest_spec.sum.Forest_spec.low = 1Z}) (counts : t) :
    {u : unit | let k = { counts; number = usable c v } in let z = Forest_spec.with_cell y counts (valid_held c v) in
      z === { Forest_spec.sum = { Forest_spec.top = y.Forest_spec.sum.Forest_spec.top + adds k; low = 1Z }; weight = y.Forest_spec.weight + weighs k; lost = y.Forest_spec.lost || is_gap k }} =
  let k = { counts; number = usable c v } in let h = valid_held c v in valid_held_def c v; usable_def c v; Value_spec.valid_def c.lo c.hi v; Forest_spec.with_number_def { Forest_spec.total = 0Z; count = 0Z } (Value_spec.valid c.lo c.hi v);
  Forest_spec.with_cell_def y counts h; adds_def k; weighs_def k; is_gap_def k
let (value_is @ total) (c : {c : chain | placed c}) (v : four) :
    {u : unit | match Forest_spec.between_four c.leave (cell_weights c) (all_held c v), value_at c v with
      | None, None -> true | Some f, Some g -> f.Forest_spec.top = g.Frac_spec.top && f.Forest_spec.low = g.Frac_spec.low && 0Z < g.Frac_spec.low | _ -> false} =
  let w = cell_weights c in let h = all_held c v in Forest_spec.between_four_def c.leave w h; all_held_def c v; part_is c; parts_up c false false; parts_up c true false; parts_up c false true; parts_up c true true;
  number_of_def v false false; number_of_def v true false; number_of_def v false true; number_of_def v true true;
  let y0 = { Forest_spec.sum = { Forest_spec.top = 0Z; low = 1Z }; weight = 0Z; lost = false } in
  cell_is c v.lower_left y0 w.Forest_spec.w1; let y1 = Forest_spec.with_cell y0 w.Forest_spec.w1 h.Forest_spec.h1 in
  cell_is c v.lower_right y1 w.Forest_spec.w2; let y2 = Forest_spec.with_cell y1 w.Forest_spec.w2 h.Forest_spec.h2 in
  cell_is c v.upper_left y2 w.Forest_spec.w3; let y3 = Forest_spec.with_cell y2 w.Forest_spec.w3 h.Forest_spec.h3 in
  cell_is c v.upper_right y3 w.Forest_spec.w4;
  let k1 = cell_at c v false false in let k2 = cell_at c v true false in let k3 = cell_at c v false true in let k4 = cell_at c v true true in
  cell_at_def c v false false; cell_at_def c v true false; cell_at_def c v false true; cell_at_def c v true true;
  let l3 = [ k4 ] in let l2 = k3 :: l3 in let l1 = k2 :: l2 in let l = k1 :: l1 in cells_def c v; value_at_def c v;
  parts_there_def l; parts_there_def l1; parts_there_def l2; parts_there_def l3; parts_there_def []; drawn_there_def l; drawn_there_def l1; drawn_there_def l2; drawn_there_def l3; drawn_there_def [];
  some_gap_def l; some_gap_def l1; some_gap_def l2; some_gap_def l3; some_gap_def []; adds_def k1; adds_def k2; adds_def k3; adds_def k4; weighs_def k1; weighs_def k2; weighs_def k3; weighs_def k4;
  is_gap_def k1; is_gap_def k2; is_gap_def k3; is_gap_def k4

(* {1 The month} *)

let[@def] good (c : chain) : bool = placed c && not (odd_days c.shots) && 0Z < c.scale.a && 0Z < c.scale.b
let (by_is @ total) (c : chain) (w : Window_spec.window) : {u : unit | Month_laws.same_frame { Month_plain.by_days = c.by_days; start = w.Window_spec.from; stop = w.Window_spec.behind } (by_number c) w} =
  by_number_def c; Month_laws.same_frame_def { Month_plain.by_days = c.by_days; start = w.Window_spec.from; stop = w.Window_spec.behind } (by_number c) w
let rec (words_are @ total) (c : {c : chain | placed c}) (l : shot list) :
    {u : unit | let w = as_words c l in Month_spec.sums_of w === all_marked (all_seen c l) && Month_plain.are_threes w && Month_plain.some_misplaced w === odd_days l} =
  let w = as_words c l in let g = all_seen c l in as_words_def c l; all_seen_def c l; all_marked_def g; Month_spec.sums_of_def w; Month_plain.are_threes_def w; Month_plain.some_misplaced_def w; odd_days_def l;
  match l with [] -> () | s :: r -> words_are c r; value_is c s.stored; (match g with x :: _ -> marked_def x | [] -> ()); as_words_def c r; Month_plain.are_threes_def (as_words c r)
let rec (shares_are @ total) (c : {c : chain | placed c}) (w : Window_spec.window) (l : {l : shot list | not (odd_days l)}) :
    {u : unit | let x = { Month_plain.by_days = c.by_days; start = w.Window_spec.from; stop = w.Window_spec.behind } in shares c w (all_seen c l) === sum_of_all c x l && 0Z < (sum_of_all c x l).Frac_spec.low} =
  let x = { Month_plain.by_days = c.by_days; start = w.Window_spec.from; stop = w.Window_spec.behind } in let g = all_seen c l in all_seen_def c l; shares_def c w g; sum_of_all_def c x l; odd_days_def l;
  match l with
  | [] -> Frac_spec.whole_def 0Z
  | s :: r ->
    shares_are c w r; value_is c s.stored; by_is c w; outside_def 1Z s.span 8Z;
    (match g with
      | y :: _ ->
        marked_def y; Month_laws.weight_is x (by_number c) w (marked y); let days = Month_plain.weight x s.day s.span in let f = sum_of_all c x r in
        (match value_at c s.stored with Some v -> product v.Frac_spec.low s.span; product f.Frac_spec.low (v.Frac_spec.low * s.span); Frac_spec.sum_of_def f { Frac_spec.top = v.Frac_spec.top * days; low = v.Frac_spec.low * s.span } | None -> ())
      | [] -> ())
let (is_known @ total) (v : t option) (w : t) : {u : unit | is v w === (v === Some w)} = is_def v w
let (thrice @ total) (x : t) (y : t) (z : t) : {u : unit | x * y * z = x * (y * z)} = ()
(* What the definition gives for a window is right, and what is right is what it gives. *)
let (window_is @ total) (c : {c : chain | good c}) (from : t) (behind : t) (l : {l : seen list | l === all_seen c c.shots}) (marks : {m : Month_spec.sum list | m === all_marked l}) (r : t option list) (figure : t option) (why : t option) (number : t option) (all : t option) :
    {u : unit | window_right c from behind figure why number all === (figures c l marks (Some from :: Some behind :: r) === figure :: why :: number :: all :: figures c l marks r)} =
  let w = { Window_spec.from; behind } in let x = { Month_plain.by_days = c.by_days; start = from; stop = behind } in let o = as_words c c.shots in good_def c; words_are c c.shots; by_is c w; Month_laws.sums_are x (by_number c) w o; shares_are c w c.shots;
  figures_def c l marks (Some from :: Some behind :: r); window_right_def c from behind figure why number all; let f = Month_spec.found_in (by_number c) w marks in Month_spec.month_reason_def (by_number c) c.least f; by_number_def c; over_days_def c f.Month_spec.number_ f.Month_spec.days;
  let reason = Month_spec.month_reason (by_number c) c.least f in is_known why reason; is_known number f.Month_spec.number_; is_known all f.Month_spec.days;
  if reason <> 0Z then ()
  else begin
    let v = shares c w l in let over = over_days c f.Month_spec.number_ f.Month_spec.days in let u = { v with Frac_spec.low = v.Frac_spec.low * over } in let s = { Frac_spec.a = c.scale.a; b = c.scale.b } in Frac_spec.rounded_def u s;
    let p = v.Frac_spec.top * c.scale.a in let q = v.Frac_spec.low * over * c.scale.b in product v.Frac_spec.low over; product (v.Frac_spec.low * over) c.scale.b; let n = Dividing.rounded u s in Cell_spec.nearest_def p q; is_nearest_def p q n;
    match figure with None -> () | Some g -> is_nearest_def p q g; if g < n then longer g n q else if n < g then longer n g q else () end
let rec (figures_are @ total) (c : {c : chain | good c}) (days : t option list) (l : {l : seen list | l === all_seen c c.shots}) (marks : {m : Month_spec.sum list | m === all_marked l}) : {u : unit | each_right c days (figures c l marks days)} =
  let a = figures c l marks days in figures_def c l marks days; each_right_def c days a;
  match days with Some from :: Some behind :: r -> figures_are c r l marks; (match a with f :: why :: n :: k :: _ -> window_is c from behind l marks r f why n k | _ -> ()) | _ -> ()
let rec (figures_one @ total) (c : {c : chain | good c}) (days : t option list) (l : {l : seen list | l === all_seen c c.shots}) (marks : {m : Month_spec.sum list | m === all_marked l}) (a : {a : t option list | each_right c days a}) :
    {u : unit | a === figures c l marks days} =
  figures_def c l marks days; each_right_def c days a;
  match days with Some from :: Some behind :: r -> (match a with f :: why :: n :: k :: later -> figures_one c r l marks later; window_is c from behind l marks r f why n k | _ -> ()) | _ -> ()

(* {1 Refusals} *)

let rec (days_are @ total) (l : shot list) : {u : unit | Month_spec.sums_fine (all_days l) === not (odd_days l)} =
  let s = all_days l in all_days_def l; Month_spec.sums_fine_def s; odd_days_def l;
  match l with [] -> () | x :: r -> days_are r; all_days_def r; Window_spec.is_day_def x.day; Common_laws.range_is 0Z x.day 84_005Z; Common_laws.range_is 1Z x.span 8Z
let (up_to_is @ total) (v : t option) : {u : unit | Value_spec.is_up_to 1_000_000Z v === not (beyond v)} = Value_spec.is_up_to_def 1_000_000Z v; beyond_def v; match v with None -> () | Some v -> Common_laws.range_is (-1_000_000Z) v 1_000_000Z
let rec (fours_are @ total) (l : shot list) : {u : unit | fours_in l === not (odd_number l)} =
  fours_in_def l; odd_number_def l;
  match l with
  | [] -> ()
  | x :: r ->
    fours_are r; let v = x.stored in four_in_def v; number_of_def v false false; number_of_def v true false; number_of_def v false true; number_of_def v true true;
    up_to_is v.lower_left; up_to_is v.lower_right; up_to_is v.upper_left; up_to_is v.upper_right
let (refusal_is @ total) (c : chain) : {u : unit | refusal c = first_reason (image_checks c)} =
  refusal_def c; image_checks_def c; there 0Z c.to_right 1_000_000_000Z; there 0Z c.upward 1_000_000_000Z; days_are c.shots; fours_are c.shots; limits_in_def c; odd_limits_def c; there (-1_000_000_000Z) c.lo 1_000_000_000Z; there (-1_000_000_000Z) c.hi 1_000_000_000Z;
  there 1Z c.least 366Z; there 1Z c.scale.a 1_000_000_000Z; there 1Z c.scale.b 1_000_000_000Z;
  let l1 = image_checks c in first_reason_def l1; match l1 with
  | _ :: l2 -> first_reason_def l2; (match l2 with
    | _ :: l3 -> first_reason_def l3; (match l3 with
      | _ :: l4 -> first_reason_def l4; (match l4 with _ :: l5 -> first_reason_def l5; (match l5 with _ :: l6 -> first_reason_def l6; (match l6 with _ :: l7 -> first_reason_def l7 | [] -> ()) | [] -> ()) | [] -> ())
      | [] -> ()) | [] -> ()) | [] -> ()
let (good_is @ total) (c : {c : chain | refusal c = 0Z}) : {u : unit | good c} =
  refusal_def c; good_def c; placed_def c; there 0Z c.to_right 1_000_000_000Z; there 0Z c.upward 1_000_000_000Z; outside_def 0Z c.to_right 1_000_000_000Z; outside_def 0Z c.upward 1_000_000_000Z; days_are c.shots;
  there 1Z c.scale.a 1_000_000_000Z; there 1Z c.scale.b 1_000_000_000Z; outside_def 1Z c.scale.a 1_000_000_000Z; outside_def 1Z c.scale.b 1_000_000_000Z
