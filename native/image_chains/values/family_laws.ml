(* What the figures of a question have to do with those of another one: the order of the images has no effect, a sensor has an effect on its own images alone, and a
   mean lies between its values. *)
open Bigint
open Word_spec
open Frac_spec
open Chain_spec
open Image_spec
open Means_spec
open Plain_image
open Plain_means
open Plain

(* {1 The order of the images}  Images [k] and [k] + 1 change places, counted from 0. Every order comes from any other one by such steps. *)

let[@def] rec turned (k : t) (l : shot list) : shot list = match l with [] -> [] | v :: r -> if 0Z < k then v :: turned (k - 1Z) r else (match r with [] -> l | w :: s -> w :: v :: s)
let[@def] with_shots (c : chain) (l : shot list) : chain = { c with shots = l }
(* All that a figure takes from a list of fractions. *)
let[@def] matching (l : frac list) (m : frac list) : bool @ ghost =
  ghost_ (many l = many m && all_top l = all_top m && all_low l = all_low m && in_order l === in_order m && in_order (sizes l) === in_order (sizes m) && (l === []) === (m === []))
let rec (sizes_up @ total) (l : {l : frac list | Order_laws.all_up l}) : {u : unit | Order_laws.all_up (sizes l)} =
  sizes_def l; Order_laws.all_up_def l; Order_laws.all_up_def (sizes l); match l with [] -> () | v :: r -> sizes_up r; Order_laws.is_up_def v; Order_laws.is_up_def { top = (if v.top < 0Z then 0Z - v.top else v.top); low = v.low }
let rec (sizes_many @ total) (l : frac list) : {u : unit | many (sizes l) = many l} = sizes_def l; many_def l; many_def (sizes l); match l with [] -> () | _ :: r -> sizes_many r
let (one_front @ total) (v : frac option) (l : frac list) (m : {m : frac list | matching l m}) : {u : unit | matching (with_known v l) (with_known v m)} =
  with_known_def v l; with_known_def v m; matching_def l m; matching_def (with_known v l) (with_known v m);
  match v with None -> () | Some v -> let a = v :: l in let b = v :: m in many_def a; many_def b; all_top_def a; all_top_def b; all_low_def a; all_low_def b; in_order_def a; in_order_def b; sizes_def a; sizes_def b; in_order_def (sizes a); in_order_def (sizes b)
let (products @ total) (a : t) (b : t) (x : t) (y : t) (m : t) (n : t) : {u : unit | a * (y * m) + x * (b * m + y * n) = b * (x * m) + y * (a * m + x * n) && x * (y * m) = y * (x * m)} = ()
let[@def] unsigned_ (v : frac) : frac = { top = (if v.top < 0Z then 0Z - v.top else v.top); low = v.low }
let (two_front @ total) (v : {v : frac | Order_laws.is_up v}) (w : {w : frac | Order_laws.is_up w}) (l : {l : frac list | Order_laws.all_up l}) : {u : unit | matching (v :: w :: l) (w :: v :: l)} =
  let a = v :: w :: l in let b = w :: v :: l in let x = w :: l in let y = v :: l in matching_def a b; many_def a; many_def b; many_def x; many_def y; all_top_def a; all_top_def b; all_top_def x; all_top_def y; all_low_def a; all_low_def b; all_low_def x; all_low_def y;
  products v.top w.top v.low w.low (all_low l) (all_top l); in_order_def a; in_order_def b; in_order_def x; in_order_def y; Order_laws.order_told l; Order_laws.put_swap v w (in_order l);
  sizes_def a; sizes_def b; sizes_def x; sizes_def y; let s = sizes l in let p = unsigned_ v in let q = unsigned_ w in unsigned__def v; unsigned__def w; in_order_def (sizes a); in_order_def (sizes b); in_order_def (sizes x); in_order_def (sizes y);
  sizes_up l; Order_laws.order_told s; Order_laws.is_up_def v; Order_laws.is_up_def w; Order_laws.is_up_def p; Order_laws.is_up_def q; Order_laws.put_swap p q (in_order s)
let (itself @ total) (l : frac list) : {u : unit | matching l l} = matching_def l l
let (known_swap @ total) (v : {v : frac option | Image_laws.known_up v}) (w : {w : frac option | Image_laws.known_up w}) (l : {l : frac list | Order_laws.all_up l}) : {u : unit | matching (with_known v (with_known w l)) (with_known w (with_known v l))} =
  Image_laws.known_up_def v; Image_laws.known_up_def w; with_known_def v l; with_known_def w l; with_known_def v (with_known w l); with_known_def w (with_known v l);
  match v, w with Some v, Some w -> two_front v w l | None, None -> itself l | Some v, None -> itself (v :: l) | None, Some w -> itself (w :: l)

let[@def] matched (s : seen list) (r : seen list) : bool @ ghost = ghost_ (many_seen s = many_seen r && matching (all_p s) (all_p r) && matching (all_q s) (all_q r) && matching (all_index s) (all_index r))
let (seen_lists @ total) (v : seen) (s : seen list) : {u : unit | let r = v :: s in many_seen r = 1Z + many_seen s && all_p r === with_known v.p_is (all_p s) && all_q r === with_known v.q_is (all_q s) && all_index r === with_known v.index_is (all_index s)} =
  let r = v :: s in many_seen_def r; all_p_def r; all_q_def r; all_index_def r
let (seen_itself @ total) (s : seen list) : {u : unit | matched s s} = matched_def s s; itself (all_p s); itself (all_q s); itself (all_index s)
let (seen_front @ total) (v : seen) (s : seen list) (r : {r : seen list | matched s r}) : {u : unit | matched (v :: s) (v :: r)} =
  matched_def s r; matched_def (v :: s) (v :: r); seen_lists v s; seen_lists v r; one_front v.p_is (all_p s) (all_p r); one_front v.q_is (all_q s) (all_q r); one_front v.index_is (all_index s) (all_index r)
let[@def] seen_up (v : seen) : bool = Image_laws.known_up v.p_is && Image_laws.known_up v.q_is && Image_laws.known_up v.index_is
let[@def] lists_up (s : seen list) : bool = Order_laws.all_up (all_p s) && Order_laws.all_up (all_q s) && Order_laws.all_up (all_index s)
let (seen_swap @ total) (v : {v : seen | seen_up v}) (w : {w : seen | seen_up w}) (s : {s : seen list | lists_up s}) : {u : unit | matched (v :: w :: s) (w :: v :: s)} =
  seen_up_def v; seen_up_def w; lists_up_def s; matched_def (v :: w :: s) (w :: v :: s); seen_lists v s; seen_lists w s; seen_lists v (w :: s); seen_lists w (v :: s);
  known_swap v.p_is w.p_is (all_p s); known_swap v.q_is w.q_is (all_q s); known_swap v.index_is w.index_is (all_index s)
let rec (turned_seen @ total) (c : {c : chain | Means_laws.good c}) (from : t) (behind : t) (k : t) (l : shot list) :
    {u : unit | let w = { Window_spec.from; behind } in matched (within c.zone w (all_seen c l)) (within c.zone w (all_seen c (turned k l)))} =
  let w = { Window_spec.from; behind } in let m = turned k l in turned_def k l; all_seen_def c l; all_seen_def c m; let a = all_seen c l in let b = all_seen c m in within_def c.zone w a; within_def c.zone w b; seen_itself (within c.zone w a);
  match l with
  | [] -> ()
  | v :: r ->
    if 0Z < k then begin turned_seen c from behind (k - 1Z) r; let x = within c.zone w (all_seen c r) in let y = within c.zone w (all_seen c (turned (k - 1Z) r)) in seen_front (seen_in c v) x y end
    else (match r with
      | [] -> ()
      | u :: s ->
        let x = v :: s in let o = within c.zone w (all_seen c s) in all_seen_def c r; all_seen_def c x; within_def c.zone w (all_seen c r); within_def c.zone w (all_seen c x);
        Means_laws.good_def c; Image_laws.seen_is c v; Image_laws.seen_is c u; seen_up_def (seen_in c v); seen_up_def (seen_in c u); Means_laws.lists_are c from behind s; lists_up_def o; seen_swap (seen_in c v) (seen_in c u) o; seen_itself (seen_in c v :: o); seen_itself (seen_in c u :: o); seen_itself o)

(* {1 The figures} *)

let (mean_same @ total) (l : frac list) (m : {m : frac list | matching l m}) : {u : unit | mean l === mean m && middle l === middle m && two_middle l === two_middle m && many l = many m} =
  matching_def l m; sizes_many l; sizes_many m; mean_def l; mean_def m; Means_laws.added_is (whole 0Z) l; Means_laws.added_is (whole 0Z) m; middle_def l; middle_def m; two_middle_def l; two_middle_def m
let (means_same @ total) (c : chain) (s : seen list) (r : {r : seen list | matched s r}) (rest : t option list) : {u : unit | of_means c s rest === of_means c r rest && of_indices c s rest === of_indices c r rest} =
  matched_def s r; of_means_def c s rest; of_means_def c r rest; of_indices_def c s rest; of_indices_def c r rest; mean_same (all_p s) (all_p r); mean_same (all_q s) (all_q r); mean_same (all_index s) (all_index r)
let (one_chain @ total) (c : chain) (m : shot list) (s : seen list) (rest : t option list) : {u : unit | let d = with_shots c m in of_means d s rest === of_means c s rest && of_indices d s rest === of_indices c s rest} =
  let d = with_shots c m in with_shots_def c m; of_means_def c s rest; of_means_def d s rest; of_indices_def c s rest; of_indices_def d s rest
let rec (figures_same @ total) (c : {c : chain | Means_laws.good c}) (k : t) (days : t option list) : {u : unit | let d = with_shots c (turned k c.shots) in figures c (all_seen c c.shots) days === figures d (all_seen c (turned k c.shots)) days} =
  let m = turned k c.shots in let d = with_shots c m in with_shots_def c m; let a = all_seen c c.shots in let b = all_seen c m in figures_def c a days; figures_def d b days;
  match days with
  | Some from :: Some behind :: r ->
    figures_same c k r; let w = { Window_spec.from; behind } in let s = within c.zone w a in let o = within c.zone w b in let rest = figures c a r in turned_seen c from behind k c.shots; means_same c s o rest; one_chain c m o rest
  | _ -> ()
let rec (seen_same @ total) (c : chain) (m : shot list) (l : shot list) : {u : unit | all_seen (with_shots c m) l === all_seen c l} =
  let d = with_shots c m in with_shots_def c m; all_seen_def c l; all_seen_def d l; match l with [] -> () | s :: r -> seen_same c m r; seen_in_def c s; seen_in_def d s

(* {1 The refusals} *)

let rec (alone_same @ total) (c : chain) (m : shot list) (l : shot list) : {u : unit | is_even (with_shots c m) l === is_even c l} =
  let d = with_shots c m in with_shots_def c m; is_even_def c l; is_even_def d l; match l with [] -> () | _ :: r -> alone_same c m r
let rec (even_same @ total) (c : chain) (m : shot list) (k : t) (l : shot list) : {u : unit | is_even (with_shots c m) (turned k l) === is_even c l} =
  let d = with_shots c m in with_shots_def c m; let o = turned k l in turned_def k l; is_even_def c l; is_even_def d o;
  match l with [] -> () | v :: r -> is_even_def d l; is_even_def d r; is_even_def c r; if 0Z < k then even_same c m (k - 1Z) r else (match r with [] -> () | w :: s -> is_even_def d (v :: s); alone_same c m s)
let rec (shots_same @ total) (n : t) (k : t) (l : shot list) :
    {u : unit | let m = turned k l in many_shots m = many_shots l && all_named n m === all_named n l && times_in m === times_in l && qualities_in m === qualities_in l && values_in m === values_in l} =
  let m = turned k l in turned_def k l; let (open_ @ total) (l : shot list) : {u : unit | match l with [] -> many_shots l = 0Z && all_named n l && times_in l && qualities_in l && values_in l
      | s :: r -> many_shots l = 1Z + many_shots r && all_named n l === (Pixel_spec.in_ 1Z s.made_by n && all_named n r) && times_in l === (Pixel_spec.in_ 0Z s.time 10_000_000_000_000Z && times_in r) && qualities_in l === (numbers_there s.qualities && qualities_in r) && values_in l === (stored_in s.stored_p && stored_in s.stored_q && values_in r)} =
    many_shots_def l; all_named_def n l; times_in_def l; qualities_in_def l; values_in_def l in
  open_ l; open_ m; match l with [] -> () | v :: r -> if 0Z < k then shots_same n (k - 1Z) r else (match r with [] -> () | _ :: s -> open_ r; open_ (v :: s))
(* The answer is the same, refusals included. *)
let (order_free @ total) (c : chain) (k : t) : {u : unit | Question_spec.answer (with_shots c (turned k c.shots)) === Question_spec.answer c} =
  let m = turned k c.shots in let d = with_shots c m in with_shots_def c m; Question_spec.answer_def c; Question_spec.answer_def d; Question_spec.window_line_def c; Question_spec.window_line_def d; even_same c m k c.shots; shots_same (many_sensors c.sensors) k c.shots;
  refusal_def c; refusal_def d; seen_same c m m; match Window_spec.windows_reply (Question_spec.window_line c) with _ :: _ :: days -> if refusal c = 0Z then begin Rule_laws.good_is c; figures_same c k days end else () | _ -> ()

(* {1 One sensor}  Sensor [j] is another one. An image of any other sensor has the same values and the same index. *)

let[@def] rec with_sensor (j : t) (s : sensor) (l : sensor list) : sensor list = match l with [] -> [] | v :: r -> if j = 1Z then s :: r else v :: with_sensor (j - 1Z) s r
let rec (others_stay @ total) (j : t) (s : sensor) (l : sensor list) (k : {k : t | k <> j}) : {u : unit | sensor_at k (with_sensor j s l) === sensor_at k l} =
  with_sensor_def j s l; sensor_at_def k l; sensor_at_def k (with_sensor j s l); match l with [] -> () | _ :: r -> if j = 1Z || k = 1Z then () else others_stay (j - 1Z) s r (k - 1Z)
let (sensor_alone @ total) (c : chain) (j : t) (s : sensor) (v : {v : shot | v.made_by <> j}) : {u : unit | seen_in { c with sensors = with_sensor j s c.sensors } v === seen_in c v} =
  others_stay j s c.sensors v.made_by; seen_in_def c v; seen_in_def { c with sensors = with_sensor j s c.sensors } v

(* {1 A mean}  When all values are from [b] on, their mean is too, and when all are up to [b], it is too. x <= y is x.top y.low <= y.top x.low. *)

let[@def] not_above (x : frac) (y : frac) : bool = x.top * y.low <= y.top * x.low
let[@def] rec all_from (b : frac) (l : frac list) : bool = match l with [] -> true | v :: r -> not_above b v && all_from b r
let[@def] rec all_upto (b : frac) (l : frac list) : bool = match l with [] -> true | v :: r -> not_above v b && all_upto b r
let (scaled @ total) (x : t) (y : {y : t | x <= y}) (d : {d : t | 0Z <= d}) : {u : unit | x * d <= y * d} = let _ : {u : unit | y * d = x * d + (y - x) * d && 0Z <= (y - x) * d} = () in ()
let (one_more_low @ total) (p : t) (q : t) (x : t) (y : t) (m : t) (n : t) (k : t) : {u : unit | p * (y * m * (k + 1Z)) = (p * (m * k)) * y + (p * y) * m && (x * m + y * n) * q = (n * q) * y + (x * q) * m} = ()
let rec (sum_from @ total) (b : frac) (l : {l : frac list | Order_laws.all_up l && all_from b l}) : {u : unit | b.top * (all_low l * Plain_middle.size_of l) <= all_top l * b.low} =
  all_from_def b l; Order_laws.all_up_def l; all_low_def l; all_top_def l; Plain_middle.size_of_def l;
  match l with
  | [] -> ()
  | v :: r ->
    sum_from b r; Order_laws.is_up_def v; not_above_def b v; Means_laws.all_low_up r; let k = Plain_middle.size_of r in let m = all_low r in let n = all_top r in
    one_more_low b.top b.low v.top v.low m n k; scaled (b.top * (m * k)) (n * b.low) v.low; scaled (b.top * v.low) (v.top * b.low) m
let rec (sum_upto @ total) (b : frac) (l : {l : frac list | Order_laws.all_up l && all_upto b l}) : {u : unit | all_top l * b.low <= b.top * (all_low l * Plain_middle.size_of l)} =
  all_upto_def b l; Order_laws.all_up_def l; all_low_def l; all_top_def l; Plain_middle.size_of_def l;
  match l with
  | [] -> ()
  | v :: r ->
    sum_upto b r; Order_laws.is_up_def v; not_above_def v b; Means_laws.all_low_up r; let k = Plain_middle.size_of r in let m = all_low r in let n = all_top r in
    one_more_low b.top b.low v.top v.low m n k; scaled (n * b.low) (b.top * (m * k)) v.low; scaled (v.top * b.low) (b.top * v.low) m
let (mean_between @ total) (l : {l : frac list | Order_laws.all_up l && not (l === [])}) (low : {b : frac | all_from b l}) (high : {b : frac | all_upto b l}) : {u : unit | not_above low (mean l) && not_above (mean l) high} =
  Means_laws.mean_is l; average_def l; sum_from low l; sum_upto high l; not_above_def low (mean l); not_above_def (mean l) high

(* {1 The figure of a mean}  When every index of the images of a window is from [low] to [high], the figure is from the whole number nearest to low a / b to the one nearest to
   high a / b. *)

let (whole_apart @ total) (p : t) (q : {q : t | 0Z < q}) (r : t) (s : {s : t | 0Z < s}) (x : {x : t | is_nearest p q x}) (y : {y : t | is_nearest r s y && p * s <= r * q}) : {u : unit | x <= y} =
  is_nearest_def p q x; is_nearest_def r s y; let _ : {u : unit | 2Z * (x * q) * s <= (2Z * p + q) * s && (2Z * r - s) * q < 2Z * (y * s) * q} = () in Image_laws.product q s;
  if y < x then Image_laws.product_step y x (q * s) else ()
let (scaled_apart @ total) (v : frac) (w : {w : frac | not_above v w}) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | (v.top * a) * (w.low * b) <= (w.top * a) * (v.low * b)} =
  not_above_def v w; Image_laws.product a b; scaled (v.top * w.low) (w.top * v.low) (a * b)
let (lists_known @ total) (c : {c : chain | Means_laws.good c}) (from : t) (behind : t) : {u : unit | Order_laws.all_up (values_of c Of_index from behind c.shots)} = Means_laws.lists_are c from behind c.shots
let (figure_between @ total) (c : {c : chain | Means_laws.good c && c.what === Average}) (from : t) (behind : t) (low : {l : frac | Order_laws.is_up l && all_from l (values_of c Of_index from behind c.shots)}) (high : {h : frac | Order_laws.is_up h && all_upto h (values_of c Of_index from behind c.shots)})
    (r : t) (why : t option) (n : t option) (k : t option) (x : {x : t | rounded_right c low (Some x)}) (y : {y : t | rounded_right c high (Some y)}) : {u : unit | not (indices_right c from behind (Some r) why n k) || (x <= r && r <= y)} =
  let d = values_of c Of_index from behind c.shots in lists_known c from behind; indices_right_def c from behind (Some r) why n k; is_gone_def (Some r);
  if indices_right c from behind (Some r) why n k then begin
    match d with
    | [] -> ()
    | _ ->
      Means_laws.good_def c; mean_between d low high; Means_laws.mean_is d; let v = average d in Order_laws.is_up_def low; Order_laws.is_up_def high; Order_laws.is_up_def v; let a = c.scale.Asked_spec.a in let b = c.scale.Asked_spec.b in
      rounded_right_def c low (Some x); rounded_right_def c high (Some y); rounded_right_def c v (Some r); scaled_apart low v a b; scaled_apart v high a b; Image_laws.product low.low b; Image_laws.product high.low b; Image_laws.product v.low b;
      whole_apart (low.top * a) (low.low * b) (v.top * a) (v.low * b) x r; whole_apart (v.top * a) (v.low * b) (high.top * a) (high.low * b) r y end
  else ()
