(* The place of the pixel, the numbers of a cell, and the quantities at the pixel: both statements say the same. *)
open Bigint
open Asked_spec
open Forest_spec
open Pet_asked
open Day_asked
open Place_spec
open Day_spec
open Plain_range
open Plain_forest
open Day_plain
open Weather_laws

let (product_0 @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let (rest_is @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | 0Z <= a - a / b * b && a - a / b * b < b} = ()

(* {1 The place} *)

let (spot_is @ total) (s : spot) : {u : unit | let p = spot_of s in let q = place_of s in p.across = q.x && p.up = q.y && p.per = q.under} = spot_of_def s; place_of_def s
let (spread_is @ total) (c : day) : {u : unit | let s = spread_at c in s.left = west_cell c && s.upper = north_cell c && s.right = to_right c && s.down = to_down c && s.whole = cell_long c} =
  spread_at_def c; let p = place_of c.spot in spread_of_def (cells_in_degree c) p; spot_is c.spot; cells_in_degree_def c; west_cell_def c; north_cell_def c; to_right_def c; to_down_def c; cell_long_def c; from_west_def c; from_north_def c; halves_def c
let[@def] is_placed (s : spread) : bool = 0Z < s.whole && 0Z <= s.right && s.right < s.whole && 0Z <= s.down && s.down < s.whole
let (placed_is @ total) (c : {c : day | 1Z <= (place_of c.spot).under}) : {u : unit | is_placed (spread_at c)} =
  let p = place_of c.spot in spread_at_def c; spread_of_def (cells_in_degree c) p; is_placed_def (spread_at c); let per = cells_in_degree c in let whole = 2Z * p.under in
  rest_is (2Z * per * (180Z * p.under + p.x) - p.under) whole; rest_is (2Z * per * (90Z * p.under - p.y) - p.under) whole

(* {1 The stored number of a cell} *)

let (there_is @ total) (b : block) (column : t) (row : t) : {u : unit | in_block b column row === has_cell b column row} =
  in_block_def b column row; has_cell_def b column row; off_def b.first_column column (b.first_column + b.width - 1Z); off_def b.first_row row (b.first_row + b.height - 1Z)
(* The cell [column], [row] is [i] places behind [at_column], [at_row]. *)
let[@def] is_onward (b : block) (at_column : t) (at_row : t) (column : t) (row : t) (i : t) : bool = i = (row - at_row) * b.width + (column - at_column) && 0Z <= i
let (first_one @ total) (b : block) (at_column : {a : t | b.first_column <= a && a < b.first_column + b.width}) (at_row : t) (column : {c : t | b.first_column <= c && c < b.first_column + b.width}) (row : t)
    (i : {i : t | is_onward b at_column at_row column row i}) : {u : unit | (i = 0Z) === (at_column = column && at_row = row)} =
  is_onward_def b at_column at_row column row i; let d = row - at_row in let w = b.width in
  if 0Z < d then (product_0 (d - 1Z) w; let _ : {u : unit | d * w = (d - 1Z) * w + w} = () in ()) else if d < 0Z then (product_0 (0Z - 1Z - d) w; let _ : {u : unit | d * w = 0Z - (0Z - 1Z - d) * w - w} = () in ()) else ()
let rec (number_is @ total) (b : block) (l : t option list) (at_column : {a : t | b.first_column <= a && a < b.first_column + b.width}) (at_row : t) (column : {c : t | b.first_column <= c && c < b.first_column + b.width}) (row : t)
    (i : {i : t | is_onward b at_column at_row column row i}) : {u : unit | number_of_cell b l at_column at_row column row === number_in l i} =
  number_of_cell_def b l at_column at_row column row; number_in_def l i; first_one b at_column at_row column row i; is_onward_def b at_column at_row column row i;
  match l with
  | [] -> ()
  | _ :: r ->
    if i = 0Z then ()
    else if at_column + 1Z = b.first_column + b.width then begin
      is_onward_def b b.first_column (at_row + 1Z) column row (i - 1Z); let _ : {u : unit | (row - (at_row + 1Z)) * b.width = (row - at_row) * b.width - b.width} = () in number_is b r b.first_column (at_row + 1Z) column row (i - 1Z) end
    else begin is_onward_def b (at_column + 1Z) at_row column row (i - 1Z); number_is b r (at_column + 1Z) at_row column row (i - 1Z) end
let (cell_stored @ total) (b : block) (l : t option list) (column : t) (row : t) : {u : unit | number_at b l column row === stored_at b l column row} =
  number_at_def b l column row; stored_at_def b l column row; there_is b column row; has_cell_def b column row;
  if has_cell b column row then begin
    let i = (row - b.first_row) * b.width + (column - b.first_column) in product_0 (row - b.first_row) b.width; is_onward_def b b.first_column b.first_row column row i; number_is b l b.first_column b.first_row column row i end
  else ()

(* {1 A cell in one image} *)

let (counted_too @ total) (h : held) (v : t option) (r : t option list) :
    {u : unit | let g = with_number h v in g.total + total_of r = h.total + total_of (v :: r) && g.count + known_of r = h.count + known_of (v :: r)} = with_number_def h v; total_of_def (v :: r); known_of_def (v :: r)
let (known_up @ total) (a : t option) (b : t option) (c : t option) (d : t option) : {u : unit | let l = [ a; b; c; d ] in 0Z <= known_of l && known_of l <= 4Z && (known_of l <> 0Z || total_of l = 0Z)} =
  known_of_def [ a; b; c; d ]; known_of_def [ b; c; d ]; known_of_def [ c; d ]; known_of_def [ d ]; known_of_def []; total_of_def [ a; b; c; d ]; total_of_def [ b; c; d ]; total_of_def [ c; d ]; total_of_def [ d ]; total_of_def []
let (group_is @ total) (b : block) (l : t option list) (column : t) (row : t) :
    {u : unit | let g = group_of b l column row in let m = group_at b l column row in g.total = total_of m && g.count = known_of m && 0Z <= known_of m && known_of m <= 4Z && (known_of m <> 0Z || total_of m = 0Z)} =
  group_of_def b l column row; group_at_def b l column row; none_held_def (); cell_stored b l column row; cell_stored b l (column + 1Z) row; cell_stored b l column (row + 1Z); cell_stored b l (column + 1Z) (row + 1Z);
  let p = stored_at b l column row in let q = stored_at b l (column + 1Z) row in let r = stored_at b l column (row + 1Z) in let s = stored_at b l (column + 1Z) (row + 1Z) in known_up s r q p;
  known_of_def [ s; r; q; p ]; known_of_def [ r; q; p ]; known_of_def [ q; p ]; known_of_def [ p ]; known_of_def []; total_of_def [ s; r; q; p ]; total_of_def [ r; q; p ]; total_of_def [ q; p ]; total_of_def [ p ]; total_of_def [];
  let h0 = none_held () in with_number_def h0 p; let h1 = with_number h0 p in with_number_def h1 q; let h2 = with_number h1 q in with_number_def h2 r; let h3 = with_number h2 r in with_number_def h3 s
(* What a group adds to its cell. *)
let (worth_is @ total) (code : bool) (y : held) (b : block) (l : t option list) (column : t) (row : t) :
    {u : unit | let z = with_group code y (group_of b l column row) in let w = group_worth code (group_at b l column row) in z.total = y.total + w.adds && z.count = y.count + w.shares && 0Z <= w.shares} =
  group_is b l column row; let g = group_of b l column row in let m = group_at b l column row in with_group_def code y g; group_worth_def code m; let n = g.count in share_of_def code n; weight_of_def code n; twelfths_def n;
  if n = 0Z then () else if n = 1Z then () else if n = 2Z then () else if n = 3Z then () else ()
let (cell_is @ total) (c : day) (l : t option list) (column : t) (row : t) :
    {u : unit | let h = number_held c l column row in let w = cell_worth c l column row in h.total = w.adds && h.count = w.shares && 0Z <= w.shares} =
  number_held_def c l column row; cell_worth_def c l column row; none_held_def ();
  if c.degree then begin
    degree_held_def c.code c.block l column row; let b = c.block in let e = c.code in let x = 4Z * column in let y = 4Z * row in
    let h0 = none_held () in worth_is e h0 b l x y; let h1 = with_group e h0 (group_of b l x y) in worth_is e h1 b l (x + 2Z) y; let h2 = with_group e h1 (group_of b l (x + 2Z) y) in worth_is e h2 b l x (y + 2Z);
    let h3 = with_group e h2 (group_of b l x (y + 2Z)) in worth_is e h3 b l (x + 2Z) (y + 2Z);
    let w1 = group_worth e (group_at b l (x + 0Z) (y + 0Z)) in let w2 = group_worth e (group_at b l (x + 2Z) (y + 0Z)) in let w3 = group_worth e (group_at b l (x + 0Z) (y + 2Z)) in let w4 = group_worth e (group_at b l (x + 2Z) (y + 2Z)) in
    both_worth_def [ w4; w3; w2; w1 ]; both_worth_def [ w3; w2; w1 ]; both_worth_def [ w2; w1 ]; both_worth_def [ w1 ]; both_worth_def [] end
  else begin cell_stored c.block l column row; with_number_def (none_held ()) (stored_at c.block l column row) end

(* {1 A cell on the day} *)

let (near_is @ total) (time : t) (taken : t) : {u : unit | is_near time taken === in_day time taken} = is_near_def time taken; in_day_def time taken; off_def (-43_200_000Z) (taken - time) 43_199_999Z
let rec (list_is @ total) (k : t) (l : t option list list) : {u : unit | list_at k l === quantity_of k l} = list_at_def k l; quantity_of_def k l; match l with [] -> () | _ :: r -> if k <= 0Z then () else list_is (k - 1Z) r
let (one_more @ total) (top : t) (low : t) (total : t) (n : t) (adds : t) (shares : t) :
    {u : unit | (top * n + total * low) * shares + adds * (low * n) = top * (n * shares) + (n * adds + total * shares) * low && low * n * shares = low * (n * shares)} = ()
let (up_times @ total) (p : {p : t | 0Z < p}) (q : {q : t | 0Z < q}) : {u : unit | 0Z < p * q} = ()
let rec (sum_is @ total) (c : day) (k : t) (column : t) (row : t) (l : sheets list) (y : sum) :
    {u : unit | let z = sum_over c k column row l y in let a = all_adds c k column row l in let s = all_shares c k column row l in let n = images_with c k column row l in
      z.over.top = y.over.top * s + a * y.over.low && z.over.low = y.over.low * s && z.images = y.images + n && 0Z < s && 0Z <= n} =
  sum_over_def c k column row l y; all_adds_def c k column row l; all_shares_def c k column row l; images_with_def c k column row l;
  match l with
  | [] -> ()
  | i :: r ->
    near_is c.time i.at; list_is k i.stored; worth_in_def c k column row i; let m = list_at k i.stored in cell_is c m column row; let h = number_held c m column row in with_mean_def y h;
    let z = if is_near c.time i.at then with_mean y h else y in sum_is c k column row r z;
    if is_near c.time i.at && h.count <> 0Z then begin let s = all_shares c k column row r in up_times h.count s; one_more y.over.top y.over.low h.total h.count (all_adds c k column row r) s end else ()
let (mean_is @ total) (c : day) (k : t) (column : t) (row : t) :
    {u : unit | let h = mean_held c k column row in h.total = all_adds c k column row c.weather && h.count = all_shares c k column row c.weather * images_with c k column row c.weather && 0Z <= h.count} =
  mean_held_def c k column row; no_sum_def (); sum_is c k column row c.weather (no_sum ()); product_0 (all_shares c k column row c.weather) (images_with c k column row c.weather)
let rec (images_are_near @ total) (c : day) (l : sheets list) : {u : unit | has_image c.time l === some_near c l} = has_image_def c.time l; some_near_def c l; match l with [] -> () | i :: r -> near_is c.time i.at; images_are_near c r

(* {1 Between the four cells} *)

(* The weights of native/stored_forest for the pixel. *)
let[@def] weights_at (c : day) : weights = let s = spread_at c in weights_of (arguments c s).place (pixel_of c s).x (pixel_of c s).y
let (shares_are @ total) (c : {c : day | 1Z <= (place_of c.spot).under}) (k : t) :
    {u : unit | let h = four_held c (spread_at c) k in let l = parts_at c k in some_weight (weights_at c) && are_parts l && l === four_parts (weights_at c) h} =
  let s = spread_at c in let h = four_held c s k in let w = weights_at c in weights_at_def c; arguments_def c s; pixel_of_def c s; spread_is c; placed_is c; is_placed_def s; four_held_def c s k; weights_of_def (arguments c s).place (pixel_of c s).x (pixel_of c s).y;
  four_parts_def w h; part_with_def w.w1 h.h1; part_with_def w.w2 h.h2; part_with_def w.w3 h.h3; part_with_def w.w4 h.h4; some_weight_def w;
  weight_there s.right (s.whole - s.right) (s.whole - s.down) s.down; parts_at_def c k;
  part_at_def c k false true; part_at_def c k true true; part_at_def c k false false; part_at_def c k true false;
  mean_is c k s.left (s.upper + 1Z); mean_is c k (s.left + 1Z) (s.upper + 1Z); mean_is c k s.left s.upper; mean_is c k (s.left + 1Z) s.upper;
  product_0 (s.whole - s.right) s.down; product_0 s.right s.down; product_0 (s.whole - s.right) (s.whole - s.down); product_0 s.right (s.whole - s.down);
  let a = part_at c k false true in let b = part_at c k true true in let d = part_at c k false false in let e = part_at c k true false in
  are_parts_def [ a; b; d; e ]; are_parts_def [ b; d; e ]; are_parts_def [ d; e ]; are_parts_def [ e ]; are_parts_def []; is_part_def a; is_part_def b; is_part_def d; is_part_def e
let (value_is @ total) (c : {c : day | 1Z <= (place_of c.spot).under}) (k : t) (limit : t) :
    {u : unit | let l = parts_at c k in match between_four c.leave (weights_at c) (four_held c (spread_at c) k) with None -> is_missing c.leave l | Some f -> not (is_missing c.leave l) && (f.top <= limit * f.low) === not (0Z < excess limit l)} =
  shares_are c k; four_drawn c.leave limit (weights_at c) (four_held c (spread_at c) k)

(* {1 All quantities} *)

let rec (stays_lost @ total) (c : day) (k : {k : t | one_lost c k}) (n : {n : t | k <= n}) : {u : unit | one_lost c n} = one_lost_def c n; one_lost_def c k; if k = n then () else stays_lost c k (n - 1Z)
[@@decreases n - k]
(* The features of the quantities from [k] on, when the ones in front of them are there. *)
let rec (values_are @ total) (c : {c : day | 1Z <= (place_of c.spot).under}) (k : {k : t | 0Z <= k && k <= 17Z && not (one_lost c k)}) (n : {n : t | 0Z <= n && (n < 17Z - k || k = 17Z)}) (limit : t) :
    {u : unit | match quantities_at c.leave (weights_at c) (quantities_from c (spread_at c) k) with
      | None -> one_lost c 17Z
      | Some l -> not (one_lost c 17Z) && (k = 17Z || at_most_limit (feature_at n l) limit === not (0Z < excess limit (parts_at c (k + n))))} =
  let s = spread_at c in let l = quantities_from c s k in let w = weights_at c in quantities_at_def c.leave w l; quantities_from_def c s k; value_is c k limit; one_lost_def c (k + 1Z);
  match l with
  | [] -> ()
  | h :: r ->
    (match between_four c.leave w h with
      | None -> stays_lost c (k + 1Z) 17Z
      | Some f ->
        at_most_limit_def (Part f) limit; values_are c (k + 1Z) (if n = 0Z then 0Z else n - 1Z) limit;
        (match quantities_at c.leave w r with None -> () | Some m -> feature_at_def n (Part f :: m)))
[@@decreases 17Z - k]
let (all_values @ total) (c : {c : day | 1Z <= (place_of c.spot).under}) (n : {n : t | 0Z <= n && n < 17Z}) (limit : t) :
    {u : unit | match quantities_at c.leave (weights_at c) (quantities_from c (spread_at c) 0Z) with
      | None -> one_lost c 17Z | Some l -> not (one_lost c 17Z) && at_most_limit (feature_at n l) limit === not (0Z < excess limit (parts_at c n))} =
  one_lost_def c 0Z; values_are c 0Z n limit
