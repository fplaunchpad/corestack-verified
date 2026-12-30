(* Three laws more for a reader. A scene that is put in at any place adds to a window what it adds alone: itself, whether it has a value, and the value. A window has a
   figure exactly when one of its scenes has a value. And a question whose corners have one number, which stands side x side times in another question, has the same answer. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec
open Reading_laws
open Plain_forest
open Weather_laws
open Plain_scene
open Corner_laws

(* {1 A scene more, and when there is a figure} *)

let[@def] rec with_scene (i : t) (s : scene) (l : scene list) : scene list = match l with [] -> [ s ] | v :: r -> if i <= 0Z then s :: l else v :: with_scene (i - 1Z) s r
let[@def] sums (a : Means_spec.found) (b : Means_spec.found) (o : Means_spec.found) : bool = a.number = b.number + o.number && a.with_value = b.with_value + o.with_value && a.adds = b.adds + o.adds
let rec (scene_adds @ total) (c : chain) (trees : tree list) (w : Window_spec.window) (i : t) (s : scene) (l : scene list) :
    {u : unit | sums (Means_spec.found_in w (Means_spec.all_valued c trees (with_scene i s l))) (Means_spec.found_in w (Means_spec.all_valued c trees l)) (Means_spec.found_in w (Means_spec.all_valued c trees [ s ]))} =
  let v = Means_spec.all_valued c trees in let a = with_scene i s l in with_scene_def i s l; Means_spec.all_valued_def c trees a; Means_spec.all_valued_def c trees l; Means_spec.all_valued_def c trees [ s ]; Means_spec.all_valued_def c trees [];
  Means_spec.found_in_def w (v a); Means_spec.found_in_def w (v l); Means_spec.found_in_def w (v [ s ]); Means_spec.found_in_def w []; sums_def (Means_spec.found_in w (v a)) (Means_spec.found_in w (v l)) (Means_spec.found_in w (v [ s ]));
  match l with
  | [] -> ()
  | _ :: r -> if i <= 0Z then () else begin scene_adds c trees w (i - 1Z) s r; sums_def (Means_spec.found_in w (v (with_scene (i - 1Z) s r))) (Means_spec.found_in w (v r)) (Means_spec.found_in w (v [ s ])) end
let (has_figure @ total) (c : chain) (trees : tree list) (from : t) (behind : t) (later : t option list) :
    {u : unit | let v = Means_spec.all_valued c trees c.scenes in let f = Means_spec.found_in { Window_spec.from; behind } v in
      match Means_spec.figures c (many trees) v (Some from :: Some behind :: later) with n :: _ -> (n === None) === (f.with_value = 0Z) | [] -> false} =
  let v = Means_spec.all_valued c trees c.scenes in let w = { Window_spec.from; behind } in let f = Means_spec.found_in w v in Means_spec.figures_def c (many trees) v (Some from :: Some behind :: later); Means_spec.why_of_def f; Expect_laws.none_adds c trees w c.scenes

(* {1 Copies}  [copied n c] has the first number of each corner n x n times. *)

let[@def] rec times (n : t) (v : four list) : four list list = if n <= 0Z then [] else v :: times (n - 1Z) v
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec with_copies (n : t) (l : weather list) : weather list = match l with [] -> [] | w :: r -> { w with layers = times n (layer_said 0Z w.layers) } :: with_copies n r
let[@def] copied (n : t) (c : chain) : chain = { c with side = n; weathers = with_copies (n * n) c.weathers }
let rec (times_at @ total) (n : {n : t | 0Z <= n}) (v : {v : four list | many v = 17Z}) (j : t) : {u : unit | layers_even (times n v) && many (times n v) = n && (j < 0Z || n <= j || layer_said j (times n v) === v)} =
  let l = times n v in times_def n v; layers_even_def l; many_none l; layer_said_def j l; if n = 0Z then () else begin many_step v (times (n - 1Z) v); times_at (n - 1Z) v (j - 1Z) end
[@@decreases n]
let (first_even @ total) (l : {l : four list list | layers_even l && many l = 1Z}) : {u : unit | many (layer_said 0Z l) = 17Z} = layers_even_def l; many_none l; layer_said_def 0Z l
let rec (days_same @ total) (time : t) (n : {n : t | 0Z <= n}) (j : {j : t | 0Z <= j && j < n}) (k : t) (is_right : bool) (is_upper : bool) (l : {l : weather list | weathers_even 1Z l}) :
    {u : unit | let m = with_copies n l in weathers_even n m && no_weather time m === no_weather time l && known_days time j k is_right is_upper m = known_days time 0Z k is_right is_upper l && total_days time j k is_right is_upper m = total_days time 0Z k is_right is_upper l} =
  let m = with_copies n l in with_copies_def n l; weathers_even_def 1Z l; weathers_even_def n m; no_weather_def time m; no_weather_def time l; known_days_def time j k is_right is_upper m; known_days_def time 0Z k is_right is_upper l; total_days_def time j k is_right is_upper m;
  total_days_def time 0Z k is_right is_upper l;
  match l with
  | [] -> ()
  | w :: r -> first_even w.layers; let v = layer_said 0Z w.layers in times_at n v j; number_said_def j k is_right is_upper { w with layers = times n v }; number_said_def 0Z k is_right is_upper w; days_same time n j k is_right is_upper r
let (next_adds @ total) (n : t) (j : t) (a : t) : {u : unit | (n - j) * a = a + (n - (j + 1Z)) * a} = ()
let rec (members_same @ total) (c : {c : chain | weathers_even 1Z c.weathers}) (side : {side : t | 1Z <= side}) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : {j : t | 0Z <= j && j <= side * side}) :
    {u : unit | let l = members (copied side c) time k is_right is_upper j (side * side) in let a = total_days time 0Z k is_right is_upper c.weathers in let m = known_days time 0Z k is_right is_upper c.weathers in
      Order_laws.all_of m l && Order_laws.added l = (side * side - j) * a && members_known l = (if m = 0Z then 0Z else side * side - j)} =
  let n = side * side in let d = copied side c in copied_def side c; let l = members d time k is_right is_upper j n in members_def d time k is_right is_upper j n; let m = known_days time 0Z k is_right is_upper c.weathers in Order_laws.all_of_def m l; Order_laws.added_def l; members_known_def l;
  if j = n then () else begin days_same time n j k is_right is_upper c.weathers; Order_laws.known_none time 0Z k is_right is_upper c.weathers; next_adds n j (total_days time 0Z k is_right is_upper c.weathers); members_same c side time k is_right is_upper (j + 1Z) end
[@@decreases side * side - j]

(* {1 The same fraction}  Two parts that weigh the same and have the same mean. *)

let[@def] alike (p : part) (q : part) : bool = p.heavy = q.heavy && 0Z <= p.known && 0Z <= q.known && (if p.known = 0Z then q.known = 0Z else q.known <> 0Z) && p.adds * q.known = q.adds * p.known
let[@def] rec all_alike (l : part list) (m : part list) : bool = match l, m with [], [] -> true | p :: r, q :: s -> alike p q && all_alike r s | _ -> false
let (same_mean @ total) (e : t) (m : {m : t | 0Z < m}) (u : t) (n : t) (a : {a : t | e * m = u * (n * a)}) : {ok : unit | e * m = a * (n * u)} = let _ : {ok : unit | u * (n * a) = a * (n * u)} = () in ()
let (corner_same @ total) (c : {c : chain | c.side = 1Z && weathers_even 1Z c.weathers}) (side : {side : t | 1Z <= side}) (time : t) (k : t) (is_right : bool) (is_upper : bool) :
    {u : unit | alike (corner (copied side c) time k is_right is_upper) (corner c time k is_right is_upper)} =
  let n = side * side in let d = copied side c in copied_def side c; let p = corner d time k is_right is_upper in let q = corner c time k is_right is_upper in corner_def d time k is_right is_upper; corner_def c time k is_right is_upper; alike_def p q;
  let a = total_days time 0Z k is_right is_upper c.weathers in let m = known_days time 0Z k is_right is_upper c.weathers in Order_laws.known_none time 0Z k is_right is_upper c.weathers;
  let one = members c time k is_right is_upper 0Z 1Z in members_def c time k is_right is_upper 0Z 1Z; members_def c time k is_right is_upper 1Z 1Z; excess_def 0Z one; excess_def 0Z []; unders_def one; unders_def []; members_known_def one; members_known_def [];
  let _ : {ok : unit | 1Z <= n} = up_product side side in
  members_same c side time k is_right is_upper 0Z; let l = members d time k is_right is_upper 0Z n in let e = excess 0Z l in let u = unders l in
  if m = 0Z then () else begin Order_laws.even_mean m l; Order_laws.unders_up m l; up_product n u; same_mean e m u n a end
let (four_same @ total) (c : {c : chain | c.side = 1Z && weathers_even 1Z c.weathers}) (side : {side : t | 1Z <= side}) (time : t) (k : t) : {u : unit | all_alike (four_corners (copied side c) time k) (four_corners c time k)} =
  let d = copied side c in four_corners_def d time k; four_corners_def c time k; corner_same c side time k false false; corner_same c side time k true false; corner_same c side time k false true; corner_same c side time k true true;
  let p = corner d time k in let q = corner c time k in all_alike_def [ p false false; p true false; p false true; p true true ] [ q false false; q true false; q false true; q true true ]; all_alike_def [ p true false; p false true; p true true ] [ q true false; q false true; q true true ];
  all_alike_def [ p false true; p true true ] [ q false true; q true true ]; all_alike_def [ p true true ] [ q true true ]; all_alike_def [] []
let (four_cross @ total) (x : t) (y : t) (z : t) (v : t) : {ok : unit | (x * y) * (z * v) = (x * z) * (y * v)} = ()
let (one_moved @ total) (x : t) (y : t) (z : t) : {ok : unit | x * y * z = x * (y * z)} = ()
let (two_sums @ total) (x : t) (y : t) (n : t) (p : t) (q : t) (r : {r : t | x * n = p * r && y * n = q * r}) : {ok : unit | (x + y) * n = (p + q) * r} =
  let _ : {ok : unit | (x + y) * n = x * n + y * n} = () in let _ : {ok : unit | (p + q) * r = p * r + q * r} = () in ()
let (moved @ total) (h : t) (c : t) (u : t) (m : t) (v : t) : {ok : unit | (h * c * u) * (m * v) = (h * (u * v)) * (c * m)} =
  four_cross (h * c) u m v; one_moved h c m; one_moved h (c * m) (u * v); one_moved h (u * v) (c * m)
let (taken_in @ total) (a : t) (k : t) (m : t) (limit : t) : {ok : unit | (a - limit * k) * m = a * m - limit * (k * m)} = one_moved limit k m
let (step_same @ total) (h : t) (a : t) (k : t) (u : t) (e : t) (b : t) (m : {m : t | a * m = b * k}) (v : t) (f : {f : t | e * v = f * u}) (limit : t) :
    {ok : unit | (k * e + h * (a - limit * k) * u) * (m * v) = (m * f + h * (b - limit * m) * v) * (k * u)} =
  let c = a - limit * k in let d = b - limit * m in taken_in a k m limit; taken_in b m k limit; let _ : {ok : unit | c * m = d * k} = () in
  moved h c u m v; moved h d v k u; four_cross k e m v; four_cross m f k u; let _ : {ok : unit | (k * e) * (m * v) = (m * f) * (k * u)} = () in
  two_sums (k * e) (h * c * u) (m * v) (m * f) (h * d * v) (k * u)
let (joined @ total) (h : t) (a : t) (k : {k : t | 0Z < k}) (u : {u : t | 0Z < u}) (e : t) (b : t) (m : {m : t | 0Z < m && a * m = b * k}) (v : {v : t | 0Z < v}) (f : {f : t | e * v = f * u}) (limit : t) :
    {ok : unit | (k * e + h * (a - limit * k) * u) * (m * v) = (m * f + h * (b - limit * m) * v) * (k * u) && 0Z < k * u && 0Z < m * v} =
  up_product k u; up_product m v; step_same h a k u e b m v f limit
let rec (excess_same @ total) (limit : t) (l : part list) (m : {m : part list | all_alike l m}) :
    {u : unit | excess limit l * unders m = excess limit m * unders l && 0Z < unders l && 0Z < unders m && some_empty l === some_empty m && all_empty l === all_empty m} =
  all_alike_def l m; excess_def limit l; excess_def limit m; unders_def l; unders_def m; some_empty_def l; some_empty_def m; all_empty_def l; all_empty_def m;
  match l, m with
  | p :: r, q :: s ->
    alike_def p q; excess_same limit r s;
    if p.heavy = 0Z || p.known = 0Z then () else begin let _ : {ok : unit | p.adds * q.known = q.adds * p.known && 0Z < p.known && 0Z < q.known} = () in joined p.heavy p.adds p.known (unders r) (excess limit r) q.adds q.known (unders s) (excess limit s) limit end
  | _ -> ()
let (same_sign @ total) (e : t) (u : {u : t | 0Z < u}) (f : t) (v : {v : t | 0Z < v && e * v = f * u}) : {ok : unit | (0Z < e) === (0Z < f)} =
  if 0Z < e then (up_product e v; if f <= 0Z then Expect_laws.product_up (0Z - f) u else ()) else if 0Z < f then (up_product f u; Expect_laws.product_up (0Z - e) v) else ()

(* {1 The same value} *)

let (above_same @ total) (c : {c : chain | c.side = 1Z && weathers_even 1Z c.weathers}) (side : {side : t | 1Z <= side}) (s : scene) (n : t) (limit : t) : {u : unit | above (copied side c) s n limit === above c s n limit} =
  let d = copied side c in copied_def side c; above_def d s n limit; above_def c s n limit; no_images_def d s; no_images_def c s; seen_at_def d s; seen_at_def c s;
  if 9Z <= n then begin let l = four_corners d s.at (n - 9Z) in let m = four_corners c s.at (n - 9Z) in four_same c side s.at (n - 9Z); excess_same limit l m; same_sign (excess limit l) (unders l) (excess limit m) (unders m) end else ()
let rec (missing_same @ total) (c : {c : chain | c.side = 1Z && weathers_even 1Z c.weathers}) (side : {side : t | 1Z <= side}) (time : t) (n : t) : {u : unit | some_missing (copied side c) time n === some_missing c time n} =
  let d = copied side c in copied_def side c; some_missing_def d time n; some_missing_def c time n;
  if n <= 0Z then () else begin let l = four_corners d time (n - 1Z) in let m = four_corners c time (n - 1Z) in four_same c side time (n - 1Z); excess_same 0Z l m; is_missing_def c.leave l; is_missing_def c.leave m; missing_same c side time (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (fits_same @ total) (c : {c : chain | c.side = 1Z && weathers_even 1Z c.weathers}) (side : {side : t | 1Z <= side}) (s : scene) (l : node list) (n : t) (i : t) : {u : unit | fits_all (copied side c) s l n i === fits_all c s l n i} =
  let d = copied side c in fits_all_def d s l n i; fits_all_def c s l n i;
  if n <= 0Z then () else begin fits_split_def d s l (n - 1Z) i; fits_split_def c s l (n - 1Z) i; (match node_at l (n - 1Z) with Some (Split v) -> above_same c side s v.feature v.limit | _ -> ()); fits_same c side s l (n - 1Z) i end
[@@decreases if n <= 0Z then 0Z else n]
let rec (leaves_same @ total) (c : {c : chain | c.side = 1Z && weathers_even 1Z c.weathers}) (side : {side : t | 1Z <= side}) (s : scene) (l : node list) (n : t) : {u : unit | leaf_adds (copied side c) s l n = leaf_adds c s l n} =
  leaf_adds_def (copied side c) s l n; leaf_adds_def c s l n; if n <= 0Z then () else begin fits_same c side s l (Plain_range.amount_of l) (n - 1Z); leaves_same c side s l (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (trees_same @ total) (c : {c : chain | c.side = 1Z && weathers_even 1Z c.weathers}) (side : {side : t | 1Z <= side}) (s : scene) (l : tree list) : {u : unit | trees_add (copied side c) s l = trees_add c s l} =
  trees_add_def (copied side c) s l; trees_add_def c s l; match l with [] -> () | v :: r -> leaves_same c side s v.nodes (Plain_range.amount_of v.nodes); trees_same c side s r
let (value_same @ total) (c : {c : chain | c.side = 1Z && Scene_laws.is_well c}) (side : {side : t | 1Z <= side}) (trees : {l : tree list | Range_spec.trees_in l}) (s : {s : scene | Feature_laws.is_stored (seen_at c s)}) :
    {u : unit | Scene_spec.value_of (copied side c) trees s === Scene_spec.value_of c trees s} =
  let d = copied side c in copied_def side c; Scene_laws.is_well_def c; Scene_laws.is_well_def d; let _ : {ok : unit | 1Z <= side * side} = up_product side side in days_same s.at (side * side) 0Z 0Z false false c.weathers; seen_at_def d s; seen_at_def c s;
  Scene_laws.value_is c trees s; Scene_laws.value_is d trees s; has_value_def c s; has_value_def d s; missing_same c side s.at 17Z; trees_same c side s trees
let rec (values_same @ total) (c : {c : chain | c.side = 1Z && Scene_laws.is_well c}) (side : {side : t | 1Z <= side}) (trees : {l : tree list | Range_spec.trees_in l}) (l : {l : scene list | Range_spec.scenes_in (Means_spec.pixels_of c l)}) :
    {u : unit | Means_spec.all_valued (copied side c) trees l === Means_spec.all_valued c trees l} =
  Means_spec.all_valued_def (copied side c) trees l; Means_spec.all_valued_def c trees l; Means_spec.pixels_of_def c l; Range_spec.scenes_in_def (Means_spec.pixels_of c l);
  match l with [] -> () | s :: r -> Means_laws.scene_is c s; Feature_laws.is_stored_def (seen_at c s); value_same c side trees s; values_same c side trees r
let rec (figures_same @ total) (c : chain) (side : t) (n : t) (v : Means_spec.valued list) (days : t option list) : {u : unit | Means_spec.figures (copied side c) n v days === Means_spec.figures c n v days} =
  copied_def side c; Means_spec.figures_def c n v days; Means_spec.figures_def (copied side c) n v days; match days with Some _ :: Some _ :: r -> figures_same c side n v r | _ -> ()

(* {1 The same answer}  The copies are in their range when the numbers are, so with 1 to 4 for [side] the whole answer is the same, also when it is refused. *)

let rec (range_same @ total) (n : {n : t | 1Z <= n}) (l : {l : weather list | weathers_even 1Z l}) : {u : unit | let m = with_copies n l in many m = many l && Means_spec.weathers_in m === Means_spec.weathers_in l} =
  let m = with_copies n l in with_copies_def n l; weathers_even_def 1Z l; Means_spec.weathers_in_def m; Means_spec.weathers_in_def l; many_none l;
  let rec (all_in @ total) (n : {n : t | 0Z <= n}) (v : four list) : {u : unit | Means_spec.layers_in (times n v) === (n = 0Z || Range_spec.fours_in v)} = times_def n v; Means_spec.layers_in_def (times n v); if n = 0Z then () else all_in (n - 1Z) v [@@decreases n] in
  match l with
  | [] -> ()
  | w :: r -> many_step w r; many_step { w with layers = times n (layer_said 0Z w.layers) } (with_copies n r); range_same n r; let k = w.layers in layers_even_def k; many_none k; layer_said_def 0Z k; Means_spec.layers_in_def k; all_in n (layer_said 0Z k);
    (match k with [] -> () | a :: b -> many_step a b; many_none b; Means_spec.layers_in_def b)
let rec (timed_same @ total) (n : t) (last : t) (l : weather list) : {u : unit | Means_spec.weathers_timed last (with_copies n l) === Means_spec.weathers_timed last l} =
  with_copies_def n l; Means_spec.weathers_timed_def last l; Means_spec.weathers_timed_def last (with_copies n l); match l with [] -> () | w :: r -> timed_same n w.given_at r
let rec (pixels_same @ total) (c : chain) (side : t) (l : scene list) : {u : unit | Means_spec.pixels_of (copied side c) l === Means_spec.pixels_of c l} =
  copied_def side c; Means_spec.pixels_of_def c l; Means_spec.pixels_of_def (copied side c) l; match l with [] -> () | s :: r -> Scene_spec.pixel_of_def c s; Scene_spec.pixel_of_def (copied side c) s; pixels_same c side r
let (copies @ total) (c : {c : chain | c.side = 1Z && has_room c}) (side : {side : t | 1Z <= side && side <= 4Z}) : {u : unit | has_room (copied side c) && Question_spec.answer (copied side c) === Question_spec.answer c} =
  let d = copied side c in copied_def side c; let n = side * side in let _ : {ok : unit | 1Z <= n} = up_product side side in has_room_def c; has_room_def d; days_same 0Z n 0Z 0Z false false c.weathers; let trees = Sheet_spec.trees_of c.stored in
  Question_spec.answer_def c; Question_spec.answer_def d; Question_spec.window_line_def c; Question_spec.window_line_def d; Means_spec.refusal_def c trees; Means_spec.refusal_def d trees; range_same n c.weathers; timed_same n (-1Z) c.weathers; pixels_same c side c.scenes;
  Range_spec.in__def 1Z c.side 4Z; Range_spec.in__def 1Z side 4Z;
  if Means_spec.refusal c trees <> 0Z then ()
  else begin Means_laws.good_is c trees; Means_laws.is_good_def c trees; values_same c side trees c.scenes; match Window_spec.windows_reply (Question_spec.window_line c) with _ :: _ :: days -> figures_same c side (many trees) (Means_spec.all_valued c trees c.scenes) days | _ -> () end
