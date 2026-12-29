(* The weather of the day at the pixel: both statements say the same. *)
open Bigint
open Word_spec
open Asked_spec
open Forest_spec
open Reading_laws
open Plain_range
open Plain_forest
open Range_laws

(* {1 The day} *)

let (day_is @ total) (time : t) (i : image) : {u : unit | is_of_day time i === in_day time i.taken} = is_of_day_def time i; in_day_def time i.taken; off_def (-43_200_000Z) (i.taken - time) 43_199_999Z
let rec (images_are @ total) (time : t) (l : image list) : {u : unit | has_day time l === (images_in_day time l <> 0Z) && 0Z <= images_in_day time l} =
  has_day_def time l; images_in_day_def time l; match l with [] -> () | i :: r -> day_is time i; images_are time r

(* Quantity [k] of a day, and one of its four cells. *)
let[@def] rec held_at (k : t) (day : held_four list) : held_four = match day with [] -> nothing () | h :: r -> if k <= 0Z then h else held_at (k - 1Z) r
let[@def] cell_held (is_right : bool) (is_upper : bool) (h : held_four) : held = if is_upper then (if is_right then h.h4 else h.h3) else if is_right then h.h2 else h.h1
let[@def] number_or_0 (v : t option) : t = match v with Some v -> v | None -> 0Z
let[@def] one_or_0 (v : t option) : t = match v with Some _ -> 1Z | None -> 0Z
let (counted_is @ total) (h : held) (v : t option) : {u : unit | let g = with_number h v in g.total = h.total + number_or_0 v && g.count = h.count + one_or_0 v} = with_number_def h v; number_or_0_def v; one_or_0_def v
let rec (image_is @ total) (k : t) (is_right : bool) (is_upper : bool) (day : held_four list) (l : {l : four list | many l = many day}) :
    {u : unit | let g = with_image day l in let v = cell_of_four is_right is_upper (quantity k l) in let h = cell_held is_right is_upper (held_at k day) in let a = cell_held is_right is_upper (held_at k g) in
      many g = many day && a.total = h.total + number_or_0 v && a.count = h.count + one_or_0 v} =
  let g = with_image day l in with_image_def day l; held_at_def k day; held_at_def k g; quantity_def k l; many_none day; many_none l; let v = cell_of_four is_right is_upper (quantity k l) in cell_of_four_def is_right is_upper (quantity k l);
  number_or_0_def v; one_or_0_def v; cell_held_def is_right is_upper (held_at k day); cell_held_def is_right is_upper (held_at k g);
  match day, l with
  | h :: d, v :: r ->
    many_step h d; many_step v r; (match g with [] -> () | x :: y -> many_step x y); counted_is h.h1 v.lower_left; counted_is h.h2 v.lower_right; counted_is h.h3 v.upper_left; counted_is h.h4 v.upper_right;
    image_is (k - 1Z) is_right is_upper d r
  | _ -> ()
let rec (day_adds @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : {l : image list | images_even l}) (day : {d : held_four list | many d = 17Z}) :
    {u : unit | let g = day_over time l day in let h = cell_held is_right is_upper (held_at k day) in let a = cell_held is_right is_upper (held_at k g) in
      many g = 17Z && a.total = h.total + total_in time k is_right is_upper l && a.count = h.count + known_in time k is_right is_upper l && 0Z <= known_in time k is_right is_upper l} =
  day_over_def time l day; images_even_def l; total_in_def time k is_right is_upper l; known_in_def time k is_right is_upper l;
  match l with
  | [] -> ()
  | i :: r ->
    day_is time i; image_is k is_right is_upper day i.quantities; let v = cell_of_four is_right is_upper (quantity k i.quantities) in number_or_0_def v; one_or_0_def v;
    day_adds time k is_right is_upper r (if is_of_day time i then with_image day i.quantities else day)
let rec (nothings_are @ total) (n : {n : t | 0Z <= n}) (k : t) : {u : unit | many (nothings n) = n && held_at k (nothings n) === nothing ()} =
  let l = nothings n in nothings_def n; held_at_def k l; many_none l; if n = 0Z then () else begin many_step (nothing ()) (nothings (n - 1Z)); nothings_are (n - 1Z) (k - 1Z) end
[@@decreases n]
let[@def] day_of (q : question) : held_four list = day_over q.time q.images (nothings 17Z)
let (day_of_is @ total) (q : {q : question | is_even q}) (k : t) (is_right : bool) (is_upper : bool) :
    {u : unit | let a = cell_held is_right is_upper (held_at k (day_of q)) in many (day_of q) = 17Z && a.total = total_in q.time k is_right is_upper q.images && a.count = known_in q.time k is_right is_upper q.images && 0Z <= a.count} =
  day_of_def q; is_even_def q; nothings_are 17Z k; day_adds q.time k is_right is_upper q.images (nothings 17Z); nothing_def (); cell_held_def is_right is_upper (nothing ())

(* {1 Between four cells} *)

let[@def] is_part (c : part) : bool = 0Z <= c.heavy && 0Z <= c.known
let[@def] rec are_parts (l : part list) : bool = match l with [] -> true | c :: r -> is_part c && are_parts r
let[@def] rec drawn (y : line) (l : part list) : line = match l with [] -> y | c :: r -> drawn (with_cell y c.heavy { total = c.adds; count = c.known }) r
(* The line so far, above the limit. *)
let[@def] over_limit (limit : t) (y : line) : t = y.sum.top - limit * (y.sum.low * y.weight)
let (product_of_3 @ total) (a : t) (b : t) (c : t) : {ok : unit | (a * b) * c = a * (b * c)} = ()
let (spread @ total) (a : t) (b : t) (c : t) : {ok : unit | a * (b + c) = a * b + a * c} = ()
let (spread_less @ total) (a : t) (b : t) (c : t) : {ok : unit | a * (b - c) = a * b - a * c} = ()
let (swapped @ total) (a : t) (b : t) : {ok : unit | a * b = b * a} = ()
(* The one step, with [k] for what the line is over the limit and [d] for what the cell adds. *)
let (step_short @ total) (k : t) (low : t) (d : t) (n : t) (u : t) (e : t) : {ok : unit | (k * n + low * d) * u + low * n * e = k * (n * u) + low * (n * e + d * u)} =
  spread low (n * e) (d * u); product_of_3 low n e; product_of_3 low d u; product_of_3 k n u; swapped (k * n + low * d) u; spread u (k * n) (low * d); swapped u (k * n); swapped u (low * d)
let (limit_spread @ total) (low : t) (weight : t) (limit : t) (w : t) (n : t) : {ok : unit | limit * (low * n * (weight + w)) = limit * (low * weight) * n + low * (w * (limit * n))} =
  spread (low * n) weight w; spread limit (low * n * weight) (low * n * w);
  product_of_3 low n weight; swapped n weight; product_of_3 low weight n; product_of_3 limit (low * weight) n;
  product_of_3 low n w; swapped n w; product_of_3 low w n; let a = w * n in product_of_3 limit low a; swapped limit low; product_of_3 low limit a; product_of_3 limit w n; swapped limit w; product_of_3 w limit n
let (step_is @ total) (top : t) (low : t) (weight : t) (limit : t) (w : t) (s : t) (n : t) (u : t) (e : t) :
    {ok : unit | (top * n + w * s * low - limit * (low * n * (weight + w))) * u + low * n * e = (top - limit * (low * weight)) * (n * u) + low * (n * e + w * (s - limit * n) * u)} =
  let k = top - limit * (low * weight) in let d = w * (s - limit * n) in step_short k low d n u e; limit_spread low weight limit w n; spread_less w s (limit * n); spread_less low (w * s) (w * (limit * n)); swapped (w * s) low;
  swapped k n; spread_less n top (limit * (low * weight)); swapped n top; swapped n (limit * (low * weight))
let (up_product @ total) (p : {p : t | 0Z < p}) (q : {q : t | 0Z < q}) : {u : unit | 0Z < p * q} = ()
let rec (drawn_is @ total) (limit : t) (y : {y : line | 0Z < y.sum.low && 0Z <= y.weight}) (l : {l : part list | are_parts l}) :
    {u : unit | let z = drawn y l in 0Z < z.sum.low && 0Z <= z.weight && (z.weight = 0Z) === (y.weight = 0Z && all_empty l) && z.lost === (y.lost || some_empty l) && over_limit limit z = over_limit limit y * unders l + y.sum.low * excess limit l} =
  drawn_def y l; are_parts_def l; all_empty_def l; some_empty_def l; unders_def l; excess_def limit l; over_limit_def limit y; over_limit_def limit (drawn y l);
  match l with
  | [] -> ()
  | c :: r ->
    is_part_def c; let h = { total = c.adds; count = c.known } in let x = with_cell y c.heavy h in with_cell_def y c.heavy h; (if c.heavy = 0Z || c.known = 0Z then () else up_product y.sum.low c.known); drawn_is limit x r; over_limit_def limit x;
    if c.heavy = 0Z || c.known = 0Z then () else step_is y.sum.top y.sum.low y.weight limit c.heavy c.adds c.known (unders r) (excess limit r)
let[@def] part_with (w : t) (h : held) : part = { heavy = w; adds = h.total; known = h.count }
let[@def] four_parts (w : weights) (h : held_four) : part list = [ part_with w.w1 h.h1; part_with w.w2 h.h2; part_with w.w3 h.h3; part_with w.w4 h.h4 ]
let[@def] no_line (u : unit) : line = { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false }
let (drawn_step @ total) (y : line) (w : t) (h : held) (r : part list) : {u : unit | drawn y (part_with w h :: r) === drawn (with_cell y w h) r} = drawn_def y (part_with w h :: r); part_with_def w h
let (all_drawn @ total) (w : weights) (h : held_four) : {u : unit | with_cell (with_cell (with_cell (with_cell (no_line ()) w.w1 h.h1) w.w2 h.h2) w.w3 h.h3) w.w4 h.h4 === drawn (no_line ()) (four_parts w h)} =
  four_parts_def w h; let b = part_with w.w2 h.h2 in let c = part_with w.w3 h.h3 in let d = part_with w.w4 h.h4 in let s = no_line () in
  drawn_step s w.w1 h.h1 [ b; c; d ]; let s = with_cell s w.w1 h.h1 in drawn_step s w.w2 h.h2 [ c; d ]; let s = with_cell s w.w2 h.h2 in drawn_step s w.w3 h.h3 [ d ]; let s = with_cell s w.w3 h.h3 in drawn_step s w.w4 h.h4 [];
  let s = with_cell s w.w4 h.h4 in drawn_def s []
(* Some cell has a weight, so when all are empty one with a weight is. *)
let[@def] some_weight (w : weights) : bool = w.w1 <> 0Z || w.w2 <> 0Z || w.w3 <> 0Z || w.w4 <> 0Z
let (empty_ones @ total) (w : {w : weights | some_weight w}) (h : {h : held_four | all_empty (four_parts w h)}) : {u : unit | some_empty (four_parts w h)} =
  some_weight_def w; four_parts_def w h; let a = part_with w.w1 h.h1 in let b = part_with w.w2 h.h2 in let c = part_with w.w3 h.h3 in let d = part_with w.w4 h.h4 in part_with_def w.w1 h.h1; part_with_def w.w2 h.h2; part_with_def w.w3 h.h3; part_with_def w.w4 h.h4;
  all_empty_def [ a; b; c; d ]; all_empty_def [ b; c; d ]; all_empty_def [ c; d ]; all_empty_def [ d ]; some_empty_def [ a; b; c; d ]; some_empty_def [ b; c; d ]; some_empty_def [ c; d ]; some_empty_def [ d ]
let (four_drawn @ total) (leave : bool) (limit : t) (w : {w : weights | some_weight w}) (h : {h : held_four | are_parts (four_parts w h)}) :
    {u : unit | let l = four_parts w h in match between_four leave w h with None -> is_missing leave l | Some f -> not (is_missing leave l) && (f.top <= limit * f.low) === not (0Z < excess limit l)} =
  let l = four_parts w h in let s = no_line () in between_four_def leave w h; is_missing_def leave l; no_line_def (); all_drawn w h; drawn_is limit s l; let z = drawn s l in over_limit_def limit s; over_limit_def limit z;
  (if all_empty l then empty_ones w h else ()); let _ : {u : unit | over_limit limit s * unders l = 0Z} = () in let _ : {u : unit | over_limit limit z = excess limit l} = () in ()

(* The pixel lies in the field of the four centres. *)
let[@def] is_inside (q : question) (p : pixel) : bool = q.place.left <= p.x && p.x <= q.place.right && q.place.below <= p.y && p.y <= q.place.above && q.place.left < q.place.right && q.place.below < q.place.above
let (not_below_0 @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let (weight_there @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b && 0Z < a + b}) (c : {c : t | 0Z <= c}) (d : {d : t | 0Z <= d && 0Z < c + d}) : {u : unit | b * d <> 0Z || a * d <> 0Z || b * c <> 0Z || a * c <> 0Z} =
  if 0Z < a then (if 0Z < c then up_product a c else up_product a d) else if 0Z < c then up_product b c else up_product b d
let (parts_are @ total) (q : {q : question | is_even q}) (p : {p : pixel | is_inside q p}) (k : t) :
    {u : unit | let w = weights_of q.place p.x p.y in let h = held_at k (day_of q) in let l = parts_of q p k in some_weight w && are_parts l && l === four_parts w h} =
  let h = held_at k (day_of q) in let w = weights_of q.place p.x p.y in four_parts_def w h; part_with_def w.w1 h.h1; part_with_def w.w2 h.h2; part_with_def w.w3 h.h3; part_with_def w.w4 h.h4; is_inside_def q p; some_weight_def w;
  weight_there (p.x - q.place.left) (q.place.right - p.x) (p.y - q.place.below) (q.place.above - p.y); weights_of_def q.place p.x p.y; parts_of_def q p k; day_of_is q k false false; day_of_is q k true false; day_of_is q k false true; day_of_is q k true true;
  cell_held_def false false h; cell_held_def true false h; cell_held_def false true h; cell_held_def true true h; part_in_def q p k false false; part_in_def q p k true false; part_in_def q p k false true; part_in_def q p k true true;
  weight_in_def q.place p false false; weight_in_def q.place p true false; weight_in_def q.place p false true; weight_in_def q.place p true true;
  not_below_0 (q.place.above - p.y) (q.place.right - p.x); not_below_0 (q.place.above - p.y) (p.x - q.place.left); not_below_0 (p.y - q.place.below) (q.place.right - p.x); not_below_0 (p.y - q.place.below) (p.x - q.place.left);
  let a = part_in q p k false false in let b = part_in q p k true false in let c = part_in q p k false true in let d = part_in q p k true true in
  are_parts_def [ a; b; c; d ]; are_parts_def [ b; c; d ]; are_parts_def [ c; d ]; are_parts_def [ d ]; are_parts_def []; is_part_def a; is_part_def b; is_part_def c; is_part_def d
let (quantity_is @ total) (q : {q : question | is_even q}) (p : {p : pixel | is_inside q p}) (k : t) (limit : t) :
    {u : unit | let l = parts_of q p k in match between_four q.leave (weights_of q.place p.x p.y) (held_at k (day_of q)) with None -> is_missing q.leave l | Some f -> not (is_missing q.leave l) && (f.top <= limit * f.low) === not (0Z < excess limit l)} =
  parts_are q p k; four_drawn q.leave limit (weights_of q.place p.x p.y) (held_at k (day_of q))

(* {1 All quantities} *)

(* Those from [k] on. *)
let[@def] rec held_from (k : t) (l : held_four list) : held_four list = if k <= 0Z then l else match l with [] -> [] | _ :: r -> held_from (k - 1Z) r
let rec (held_on @ total) (l : held_four list) (k : {k : t | 0Z <= k}) : {u : unit | match held_from k l with [] -> many l <= k | h :: r -> k < many l && held_at k l === h && held_from (k + 1Z) l === r} =
  held_from_def k l; held_from_def (k + 1Z) l; held_at_def k l; many_none l; match l with [] -> () | h :: r -> many_step h r; if k = 0Z then held_from_def 0Z r else held_on r (k - 1Z)
let rec (stays_missing @ total) (q : question) (p : pixel) (k : {k : t | one_missing q p k}) (n : {n : t | k <= n}) : {u : unit | one_missing q p n} = one_missing_def q p n; one_missing_def q p k; if k = n then () else stays_missing q p k (n - 1Z)
[@@decreases n - k]
(* The features of the quantities from [k] on, when the ones in front of them are there. *)
let rec (quantities_are @ total) (q : {q : question | is_even q}) (p : {p : pixel | is_inside q p}) (k : {k : t | 0Z <= k && k <= 17Z && not (one_missing q p k)}) (n : {n : t | 0Z <= n && n < 17Z - k}) (limit : t) :
    {u : unit | match quantities_at q.leave (weights_of q.place p.x p.y) (held_from k (day_of q)) with
      | None -> one_missing q p 17Z
      | Some l -> not (one_missing q p 17Z) && at_most_limit (feature_at n l) limit === not (0Z < excess limit (parts_of q p (k + n)))} =
  let day = day_of q in let l = held_from k day in let w = weights_of q.place p.x p.y in quantities_at_def q.leave w l; held_on day k; day_of_is q k false false; quantity_is q p k limit; one_missing_def q p (k + 1Z);
  match l with
  | [] -> ()
  | h :: r ->
    (match between_four q.leave w h with
      | None -> stays_missing q p (k + 1Z) 17Z
      | Some f ->
        at_most_limit_def (Part f) limit;
        if k = 16Z then begin held_on day 17Z; quantities_at_def q.leave w r; (match r with [] -> feature_at_def n [ Part f ] | _ :: _ -> ()) end
        else begin
          quantities_are q p (k + 1Z) (if n = 0Z then 0Z else n - 1Z) limit;
          match quantities_at q.leave w r with None -> () | Some m -> feature_at_def n (Part f :: m)
        end)
[@@decreases 17Z - k]
let (all_quantities @ total) (q : {q : question | is_even q}) (p : {p : pixel | is_inside q p}) (n : {n : t | 0Z <= n && n < 17Z}) (limit : t) :
    {u : unit | match quantities_at q.leave (weights_of q.place p.x p.y) (day_of q) with None -> one_missing q p 17Z | Some l -> not (one_missing q p 17Z) && at_most_limit (feature_at n l) limit === not (0Z < excess limit (parts_of q p n))} =
  one_missing_def q p 0Z; held_from_def 0Z (day_of q); quantities_are q p 0Z n limit
