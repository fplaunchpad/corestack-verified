(* The place, the four cells, the line between them, the days that count and the figures: the definition is right by the second statement, and no other figures are. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec
open Pet_asked
open Pet_spec
open Line_plain
open Pet_plain
open Bounds_spec

let (there @ total) (low : t) (v : t) (high : t) : {u : unit | in_ low v high === not (outside low v high)} = in__def low v high; Common_laws.range_is low v high
let (product @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
let (product_0 @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let (longer @ total) (a : t) (b : {b : t | a < b}) (q : {q : t | 0Z < q}) : {u : unit | a * q + q <= b * q} = let _ : {u : unit | b * q = a * q + (b - a) * q} = () in ()

(* {1 The place} *)

let (pixel_is @ total) (s : spot) : {u : unit | pixel s === place_of s} = pixel_def s; place_of_def s
let (whole_up @ total) (p : {p : site | 1Z <= p.under}) : {u : unit | 0Z < column_whole p && 0Z < row_whole p} = column_whole_def p; row_whole_def p; unit_60_def (); product (2Z * p.under) (unit_60 ())
let (cosine_rises @ total) (y : t) (under : t) : {u : unit | cosine_low y under <= cosine_high y under} = cosine_low_def y under; cosine_high_def y under; margin_def ()
let (column_rises @ total) (p : site) : {u : unit | column_low p <= column_high p} =
  column_low_def p; column_high_def p; cosine_rises p.y p.under; let a = cosine_low p.y p.under in let b = cosine_high p.y p.under in column_with_def p a; column_with_def p b;
  if 0Z <= p.x then (product_0 p.x (b - a); let _ : {u : unit | p.x * b = p.x * a + p.x * (b - a)} = () in ()) else (product_0 (0Z - p.x) (b - a); let _ : {u : unit | p.x * a = p.x * b + (0Z - p.x) * (b - a)} = () in ())
(* The rest of a division, as it is written in bounds_spec.ml. *)
let (rest_is @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | 0Z <= a - a / b * b && a - a / b * b < b} = ()
let[@def] is_placed (p : site) : bool =
  0Z < column_whole p && 0Z < row_whole p && 0Z <= right_low p && right_low p <= right_high p && right_high p < column_whole p && 0Z <= down_part p && down_part p < row_whole p && (right_low p <> 0Z || right_high p = 0Z)
let (placed_is @ total) (p : {p : site | 1Z <= p.under && not (is_open p)}) : {u : unit | is_placed p} =
  whole_up p; column_rises p; is_placed_def p; is_open_def p; left_column_def p; right_low_def p; right_high_def p; upper_row_def p; down_part_def p; rest_is (column_low p) (column_whole p); rest_is (row_part p) (row_whole p);
  let k = left_column p in let w = column_whole p in let _ : {u : unit | (k + 1Z) * w = k * w + w} = () in ()

(* {1 The cells} *)

let (there_is @ total) (b : block) (column : t) (row : t) : {u : unit | is_there b column row === has_cell b column row} =
  is_there_def b column row; has_cell_def b column row; outside_def b.first_column column (b.first_column + b.width - 1Z); outside_def b.first_row row (b.first_row + b.height - 1Z)
(* The cell [column], [row] is [i] places behind [at_column], [at_row]. *)
let[@def] is_behind (b : block) (at_column : t) (at_row : t) (column : t) (row : t) (i : t) : bool = i = (row - at_row) * b.width + (column - at_column) && 0Z <= i
let (first_one @ total) (b : block) (at_column : {a : t | b.first_column <= a && a < b.first_column + b.width}) (at_row : t) (column : {c : t | b.first_column <= c && c < b.first_column + b.width}) (row : t)
    (i : {i : t | is_behind b at_column at_row column row i}) : {u : unit | (i = 0Z) === (at_column = column && at_row = row)} =
  is_behind_def b at_column at_row column row i; let d = row - at_row in let w = b.width in
  if 0Z < d then (product_0 (d - 1Z) w; let _ : {u : unit | d * w = (d - 1Z) * w + w} = () in ()) else if d < 0Z then (product_0 (0Z - 1Z - d) w; let _ : {u : unit | d * w = 0Z - (0Z - 1Z - d) * w - w} = () in ()) else ()
let rec (number_is @ total) (b : block) (l : t option list) (at_column : {a : t | b.first_column <= a && a < b.first_column + b.width}) (at_row : t) (column : {c : t | b.first_column <= c && c < b.first_column + b.width}) (row : t)
    (i : {i : t | is_behind b at_column at_row column row i}) : {u : unit | number_of b l at_column at_row column row === number_in l i} =
  number_of_def b l at_column at_row column row; number_in_def l i; first_one b at_column at_row column row i; is_behind_def b at_column at_row column row i;
  match l with
  | [] -> ()
  | _ :: r ->
    if i = 0Z then ()
    else if at_column + 1Z = b.first_column + b.width then begin
      is_behind_def b b.first_column (at_row + 1Z) column row (i - 1Z); let _ : {u : unit | (row - (at_row + 1Z)) * b.width = (row - at_row) * b.width - b.width} = () in number_is b r b.first_column (at_row + 1Z) column row (i - 1Z) end
    else begin is_behind_def b (at_column + 1Z) at_row column row (i - 1Z); number_is b r (at_column + 1Z) at_row column row (i - 1Z) end
let (valid_is @ total) (c : pet) (l : t option list) (column : t) (row : t) : {u : unit | valid_at c l column row === Value_spec.valid c.lo c.hi (stored_at c.block l column row)} =
  let b = c.block in valid_at_def c l column row; stored_at_def b l column row; there_is b column row; has_cell_def b column row; let v = stored_at b l column row in Value_spec.valid_def c.lo c.hi v;
  if has_cell b column row then begin
    let i = (row - b.first_row) * b.width + (column - b.first_column) in product_0 (row - b.first_row) b.width; is_behind_def b b.first_column b.first_row column row i; number_is b l b.first_column b.first_row column row i;
    match v with None -> () | Some v -> outside_def c.lo v c.hi end
  else ()

(* {1 The line between four cells} *)

let (parts_are @ total) (p : site) (right : t) :
    {u : unit | let w = cell_weights p right in let r = column_whole p - right in let d = down_part p in let t = row_whole p - d in
      w.Forest_spec.w1 = r * d && w.Forest_spec.w2 = right * d && w.Forest_spec.w3 = r * t && w.Forest_spec.w4 = right * t} =
  cell_weights_def p right; Forest_spec.weights_of_def { left = 0Z; right = column_whole p; below = 0Z; above = row_whole p } right (row_whole p - down_part p)
(* One more cell on the line: the numbers of one image are counted once, so the lower number of the sum stays 1. *)
let[@def] adds (k : cell) : t = match k.number with None -> 0Z | Some v -> k.counts * v
let[@def] weighs (k : cell) : t = match k.number with None -> 0Z | Some _ -> k.counts
let[@def] is_gap (k : cell) : bool = k.counts <> 0Z && (match k.number with None -> true | Some _ -> false)
let (cell_is @ total) (c : pet) (v : t option) (y : {y : Forest_spec.line | y.Forest_spec.sum.Forest_spec.low = 1Z}) (counts : t) :
    {u : unit | let k = { counts; number = Value_spec.valid c.lo c.hi v } in let z = Forest_spec.with_cell y counts (valid_held c v) in
      z === { Forest_spec.sum = { Forest_spec.top = y.Forest_spec.sum.Forest_spec.top + adds k; low = 1Z }; weight = y.Forest_spec.weight + weighs k; lost = y.Forest_spec.lost || is_gap k }} =
  let k = { counts; number = Value_spec.valid c.lo c.hi v } in let h = valid_held c v in valid_held_def c v; Forest_spec.with_number_def { Forest_spec.total = 0Z; count = 0Z } (Value_spec.valid c.lo c.hi v);
  Forest_spec.with_cell_def y counts h; adds_def k; weighs_def k; is_gap_def k
let[@def] way_of (p : site) (right : t) : way = { right; whole = column_whole p; down = down_part p; tall = row_whole p }
(* [s] has the valid ones of the four numbers [v]. *)
let[@def] is_share (c : pet) (v : four) (s : share) : bool @ ghost =
  ghost_ (s.lower_left === Value_spec.valid c.lo c.hi v.lower_left && s.lower_right === Value_spec.valid c.lo c.hi v.lower_right && s.upper_left === Value_spec.valid c.lo c.hi v.upper_left && s.upper_right === Value_spec.valid c.lo c.hi v.upper_right)
let (line_is @ total) (c : pet) (p : site) (right : {r : t | 0Z < column_whole p && 0Z < row_whole p && 0Z <= r && r < column_whole p && 0Z <= down_part p && down_part p < row_whole p}) (leave : bool) (v : four) (s : {s : share | is_share c v s}) :
    {u : unit | let w = way_of p right in let l = cells w s in let r = Forest_spec.between_four leave (cell_weights p right) (all_held c v) in
      0Z <= counted l && (some_gap l || 0Z < counted l) && (match r with None -> not (has_value leave w s) | Some f -> has_value leave w s && f.Forest_spec.top = drawn l && f.Forest_spec.low = counted l)} =
  let w = cell_weights p right in let h = all_held c v in let y = way_of p right in Forest_spec.between_four_def leave w h; all_held_def c v; parts_are p right; way_of_def p right; is_share_def c v s;
  let r = column_whole p - right in let d = down_part p in let u = row_whole p - d in product_0 r d; product_0 right d; product r u; product_0 right u;
  let y0 = { Forest_spec.sum = { Forest_spec.top = 0Z; low = 1Z }; weight = 0Z; lost = false } in
  cell_is c v.lower_left y0 w.Forest_spec.w1; let y1 = Forest_spec.with_cell y0 w.Forest_spec.w1 h.Forest_spec.h1 in
  cell_is c v.lower_right y1 w.Forest_spec.w2; let y2 = Forest_spec.with_cell y1 w.Forest_spec.w2 h.Forest_spec.h2 in
  cell_is c v.upper_left y2 w.Forest_spec.w3; let y3 = Forest_spec.with_cell y2 w.Forest_spec.w3 h.Forest_spec.h3 in
  cell_is c v.upper_right y3 w.Forest_spec.w4;
  let k1 = { counts = r * d; number = s.lower_left } in let k2 = { counts = right * d; number = s.lower_right } in let k3 = { counts = r * u; number = s.upper_left } in let k4 = { counts = right * u; number = s.upper_right } in
  let l3 = [ k4 ] in let l2 = k3 :: l3 in let l1 = k2 :: l2 in let l = k1 :: l1 in cells_def y s; has_value_def leave y s;
  counted_def l; counted_def l1; counted_def l2; counted_def l3; counted_def []; drawn_def l; drawn_def l1; drawn_def l2; drawn_def l3; drawn_def [];
  some_gap_def l; some_gap_def l1; some_gap_def l2; some_gap_def l3; some_gap_def []; adds_def k1; adds_def k2; adds_def k3; adds_def k4; weighs_def k1; weighs_def k2; weighs_def k3; weighs_def k4;
  is_gap_def k1; is_gap_def k2; is_gap_def k3; is_gap_def k4
(* Both bounds need the same cells, so an image has a gap for both or for none, and no valid number for both or for none. *)
let (gaps_same @ total) (p : {p : site | is_placed p}) (s : share) :
    {u : unit | let a = cells (way_of p (right_low p)) s in let b = cells (way_of p (right_high p)) s in some_gap a === some_gap b && (counted a = 0Z) === (counted b = 0Z)} =
  is_placed_def p; let w = column_whole p in let d = down_part p in let u = row_whole p - d in
  let one (right : {r : t | 0Z <= r && r < w}) : {x : unit | let l = cells (way_of p right) s in let r = w - right in
      some_gap l === ((r * d <> 0Z && s.lower_left === None) || (right * d <> 0Z && s.lower_right === None) || (r * u <> 0Z && s.upper_left === None) || (right * u <> 0Z && s.upper_right === None))
      && (counted l = 0Z) === ((r * d = 0Z || s.lower_left === None) && (right * d = 0Z || s.lower_right === None) && (r * u = 0Z || s.upper_left === None) && (right * u = 0Z || s.upper_right === None))} =
    let y = way_of p right in way_of_def p right; cells_def y s; let r = w - right in product_0 r d; product_0 right d; product_0 r u; product_0 right u;
    let k1 = { counts = r * d; number = s.lower_left } in let k2 = { counts = right * d; number = s.lower_right } in let k3 = { counts = r * u; number = s.upper_left } in let k4 = { counts = right * u; number = s.upper_right } in
    let l3 = [ k4 ] in let l2 = k3 :: l3 in let l1 = k2 :: l2 in some_gap_def (k1 :: l1); some_gap_def l1; some_gap_def l2; some_gap_def l3; some_gap_def [];
    counted_def (k1 :: l1); counted_def l1; counted_def l2; counted_def l3; counted_def [] in
  let a = right_low p in let b = right_high p in one a; one b;
  product (w - a) u; product (w - b) u; (if d = 0Z then () else (product (w - a) d; product (w - b) d; if a = 0Z then () else (product a d; product b d))); if a = 0Z then () else (product a u; product b u)
let (ways_are @ total) (p : site) : {u : unit | low_way p === way_of p (right_low p) && high_way p === way_of p (right_high p)} =
  low_way_def p; high_way_def p; way_with_def p (right_low p); way_with_def p (right_high p); way_of_def p (right_low p); way_of_def p (right_high p)
let[@def] same (f : Frac_spec.frac) (r : ratio) : bool = f.Frac_spec.top = r.top && f.Frac_spec.low = r.low
let (value_is @ total) (c : pet) (p : {p : site | is_placed p}) (v : four) (s : {s : share | is_share c v s}) :
    {u : unit | let a = low_way p in let b = high_way p in is_whole a s === is_whole b s && 0Z <= (value_at a s).low && 0Z <= (value_at b s).low &&
      (match value_of c (cell_weights p (right_low p)) (cell_weights p (right_high p)) v with
        | None -> not (has_value c.leave a s) && not (is_whole a s)
        | Some y -> has_value c.leave a s && 0Z < (value_at a s).low && 0Z < (value_at b s).low && y.whole === is_whole a s
          && (if y.whole then same y.two.small (value_at a s) && same y.two.large (value_at b s) else same y.two.small (smaller (value_at a s) (value_at b s)) && same y.two.large (larger (value_at a s) (value_at b s))))} =
  is_placed_def p; ways_are p; let i = right_low p in let j = right_high p in let w = cell_weights p i in let z = cell_weights p j in let a = low_way p in let b = high_way p in value_of_def c w z v;
  line_is c p i c.leave v s; line_is c p j c.leave v s; line_is c p i false v s; gaps_same p s; is_whole_def a s; is_whole_def b s; has_value_def c.leave a s; has_value_def c.leave b s; has_value_def false a s; value_at_def a s; value_at_def b s;
  let h = all_held c v in
  match Forest_spec.between_four c.leave w h, Forest_spec.between_four c.leave z h with
  | Some f, Some g ->
    frac_of_def f; frac_of_def g; let t = { small = frac_of f; large = frac_of g } in in_order_def t; let m = value_at a s in let n = value_at b s in smaller_def m n; larger_def m n; at_most_def m n;
    same_def (frac_of f) m; same_def (frac_of g) n; same_def (frac_of f) (smaller m n); same_def (frac_of g) (smaller m n); same_def (frac_of f) (larger m n); same_def (frac_of g) (larger m n)
  | _ -> ()

(* {1 The month} *)

let[@def] good (c : pet) : bool =
  let p = place_of c.spot in 1Z <= p.under && not (is_open p) && not (odd_days c.shots) && 0Z < c.scale.a && 0Z < c.scale.b
let[@def] frame_of (c : pet) (w : Window_spec.window) : Month_plain.frame = { Month_plain.by_days = c.by_days; start = w.Window_spec.from; stop = w.Window_spec.behind }
let (by_is @ total) (c : pet) (w : Window_spec.window) : {u : unit | Month_laws.same_frame (frame_of c w) (by_number c) w} = by_number_def c; frame_of_def c w; Month_laws.same_frame_def (frame_of c w) (by_number c) w
let (share_is @ total) (c : pet) (p : site) (s : shot) (days : t) : {u : unit | is_share c (four_of c p s.stored) (share_of c p s days)} =
  let k = left_column p in let r = upper_row p in let v = four_of c p s.stored in four_of_def c p s.stored; share_of_def c p s days; is_share_def c v (share_of c p s days);
  valid_is c s.stored k (r + 1Z); valid_is c s.stored (k + 1Z) (r + 1Z); valid_is c s.stored k r; valid_is c s.stored (k + 1Z) r
let rec (words_are @ total) (c : pet) (p : {p : site | is_placed p}) (l : shot list) :
    {u : unit | let w = as_words c p l in Month_spec.sums_of w === all_marked (seen_of c p l) && Month_plain.are_threes w && Month_plain.some_misplaced w === odd_days l} =
  let w = as_words c p l in let g = seen_of c p l in seen_of_def c p l; as_words_def c p l; all_seen_def c p (cell_weights p (right_low p)) (cell_weights p (right_high p)) l; all_marked_def g; Month_spec.sums_of_def w; Month_plain.are_threes_def w; Month_plain.some_misplaced_def w; odd_days_def l;
  match l with
  | [] -> ()
  | s :: r ->
    words_are c p r; seen_of_def c p r; share_is c p s 0Z; value_is c p (four_of c p s.stored) (share_of c p s 0Z); (match g with x :: _ -> marked_def x | [] -> ()); as_words_def c p r; Month_plain.are_threes_def (as_words c p r)
let (three_ways @ total) (a : t) (b : t) (c : t) : {u : unit | a * b * c = a * (b * c) && a * b * c = b * a * c} = ()
(* What an image adds, in the words of both statements. *)
let (added_is @ total) (f : Frac_spec.frac) (r : {r : ratio | same f r}) (v : Frac_spec.frac) (x : {x : ratio | same v x}) (s : share) :
    {u : unit | same (Frac_spec.sum_of f { Frac_spec.top = v.Frac_spec.top * s.days; low = v.Frac_spec.low * s.span }) (plus r x s)} =
  let y = { Frac_spec.top = v.Frac_spec.top * s.days; low = v.Frac_spec.low * s.span } in same_def f r; same_def v x; Frac_spec.sum_of_def f y; plus_def r x s; same_def (Frac_spec.sum_of f y) (plus r x s)
let (added_up @ total) (r : {r : ratio | 0Z < r.low}) (x : {x : ratio | 0Z < x.low}) (s : {s : share | 0Z < s.span}) : {u : unit | 0Z < (plus r x s).low} = plus_def r x s; product x.low s.span; product r.low (x.low * s.span)
let (one_of @ total) (r : ratio) (x : ratio) : {u : unit | (smaller r x === r || smaller r x === x) && (larger r x === r || larger r x === x)} = smaller_def r x; larger_def r x
let[@def] all_same (y : two) (z : two) (leave : bool) (a : way) (b : way) (l : share list) : bool =
  let i = whole_sum a l in let j = whole_sum b l in let m = small_sum leave a b l in let n = large_sum leave a b l in
  same y.small i && same y.large j && same z.small m && same z.large n && 0Z < i.low && 0Z < j.low && 0Z < m.low && 0Z < n.low
let rec (shares_are @ total) (c : pet) (p : {p : site | is_placed p}) (w : Window_spec.window) (l : {l : shot list | not (odd_days l)}) :
    {u : unit | all_same (shares c w true (seen_of c p l)) (shares c w false (seen_of c p l)) c.leave (low_way p) (high_way p) (counting c p (frame_of c w) l)} =
  let x = frame_of c w in let g = seen_of c p l in let a = low_way p in let b = high_way p in let k = counting c p x l in let y = shares c w true g in let z = shares c w false g in
  seen_of_def c p l; all_seen_def c p (cell_weights p (right_low p)) (cell_weights p (right_high p)) l; shares_def c w true g; shares_def c w false g; counting_def c p x l; odd_days_def l; all_same_def y z c.leave a b k;
  whole_sum_def a k; whole_sum_def b k; small_sum_def c.leave a b k; large_sum_def c.leave a b k; same_def y.small (whole_sum a k); same_def y.large (whole_sum b k); same_def z.small (small_sum c.leave a b k); same_def z.large (large_sum c.leave a b k);
  match l with
  | [] -> Frac_spec.whole_def 0Z
  | s :: r ->
    shares_are c p w r; seen_of_def c p r; by_is c w; outside_def 1Z s.span 8Z; let o = seen_of c p r in let q = counting c p x r in let f = shares c w true o in let h = shares c w false o in all_same_def f h c.leave a b q;
    (match g with
      | e :: _ ->
        marked_def e; Month_laws.weight_is x (by_number c) w (marked e); frame_of_def c w; let days = Month_plain.weight x s.day s.span in
        if days = 0Z then ()
        else begin
          let v = share_of c p s days in share_of_def c p s days; share_is c p s days; value_is c p (four_of c p s.stored) v; has_part_def c.leave a v; let m = value_at a v in let n = value_at b v in one_of m n;
          match e.value with
          | None -> ()
          | Some i ->
            if i.whole then begin
              added_is f.small (whole_sum a q) i.two.small m v; added_is f.large (whole_sum b q) i.two.large n v; added_up (whole_sum a q) m v; added_up (whole_sum b q) n v end
            else begin
              added_is h.small (small_sum c.leave a b q) i.two.small (smaller m n) v; added_is h.large (large_sum c.leave a b q) i.two.large (larger m n) v; added_up (small_sum c.leave a b q) (smaller m n) v; added_up (large_sum c.leave a b q) (larger m n) v end end
      | [] -> ())
(* The two sums of a window. *)
let (sums_are @ total) (c : pet) (p : {p : site | is_placed p}) (w : Window_spec.window) (l : {l : shot list | not (odd_days l)}) :
    {u : unit | let v = both_shares c w (seen_of c p l) in let k = counting c p (frame_of c w) l in let f = least_sum c.leave (low_way p) (high_way p) k in let h = most_sum c.leave (low_way p) (high_way p) k in
      same v.small f && same v.large h && 0Z < f.low && 0Z < h.low} =
  let g = seen_of c p l in let k = counting c p (frame_of c w) l in let a = low_way p in let b = high_way p in shares_are c p w l; both_shares_def c w g; let y = shares c w true g in let z = shares c w false g in all_same_def y z c.leave a b k;
  least_sum_def c.leave a b k; most_sum_def c.leave a b k; let i = whole_sum a k in let j = whole_sum b k in let m = small_sum c.leave a b k in let n = large_sum c.leave a b k in in_order_def y; smaller_def i j; larger_def i j; at_most_def i j; let v = in_order y in
  same_def y.small i; same_def y.large j; same_def z.small m; same_def z.large n; both_def (smaller i j) m; both_def (larger i j) n; Frac_spec.sum_of_def v.small z.small; Frac_spec.sum_of_def v.large z.large; product (smaller i j).low m.low; product (larger i j).low n.low;
  same_def (Frac_spec.sum_of v.small z.small) (both (smaller i j) m); same_def (Frac_spec.sum_of v.large z.large) (both (larger i j) n)

(* {1 The figures} *)

let (is_known @ total) (v : t option) (w : t) : {u : unit | is v w === (v === Some w)} = is_def v w
let (gone_is @ total) (v : t option) : {u : unit | is_gone v === (v === None)} = is_gone_def v
let (nearest_is @ total) (p : t) (q : t) (r : {r : t | r = q}) : {u : unit | Cell_spec.nearest p r = (2Z * p + q) / (2Z * q)} = Cell_spec.nearest_def p r
let (rounded_is @ total) (c : {c : pet | 0Z < c.scale.b}) (v : Frac_spec.frac) (f : {f : ratio | same v f && 0Z < f.low}) (over : {o : t | 0Z < o}) :
    {u : unit | let p = f.top * c.scale.a in let q = f.low * (over * c.scale.b) in 0Z < q && Pet_spec.rounded c v over = figure_from f over c.scale.a c.scale.b && Pet_spec.rounded c v over = (2Z * p + q) / (2Z * q)} =
  same_def v f; Pet_spec.rounded_def c v over; let u = { v with Frac_spec.low = v.Frac_spec.low * over } in let s = { Frac_spec.a = c.scale.a; b = c.scale.b } in Frac_spec.rounded_def u s; figure_from_def f over c.scale.a c.scale.b;
  let p = f.top * c.scale.a in let q = f.low * (over * c.scale.b) in let o = f.low * over * c.scale.b in three_ways f.low over c.scale.b; product over c.scale.b; product f.low (over * c.scale.b); let n = Dividing.rounded u s in nearest_is p q o; let _ : {u : unit | n = Pet_spec.rounded c v over} = () in ()
let (nearest_one @ total) (p : t) (q : {q : t | 0Z < q}) (g : t) : {u : unit | nearest_to p q g === (g = (2Z * p + q) / (2Z * q))} =
  let n = (2Z * p + q) / (2Z * q) in let _ : {u : unit | n * (2Z * q) <= 2Z * p + q && 2Z * p + q < n * (2Z * q) + 2Z * q} = () in let _ : {u : unit | n * (2Z * q) = 2Z * (n * q)} = () in
  nearest_to_def p q g; if g < n then longer g n q else if n < g then longer n g q else ()
(* What the definition gives for a window is right, and what is right is what it gives. *)
let (window_is @ total) (c : {c : pet | good c}) (p : {p : site | p === place_of c.spot}) (from : t) (behind : t) (l : {l : seen list | l === seen_of c p c.shots}) (marks : {m : Month_spec.sum list | m === all_marked l}) (r : t option list)
    (figure : t option) (why : t option) (number : t option) (all : t option) :
    {u : unit | window_right c p from behind figure why number all === (figures c l marks (Some from :: Some behind :: r) === figure :: why :: number :: all :: figures c l marks r)} =
  good_def c; placed_is p; let w = { Window_spec.from; behind } in let x = frame_of c w in let o = as_words c p c.shots in frame_of_def c w; words_are c p c.shots; by_is c w; Month_laws.sums_are x (by_number c) w o; sums_are c p w c.shots;
  figures_def c l marks (Some from :: Some behind :: r); window_right_def c p from behind figure why number all; let f = Month_spec.found_in (by_number c) w marks in Month_spec.month_reason_def (by_number c) c.least f; by_number_def c; over_days_def c f.Month_spec.number_ f.Month_spec.days;
  let reason = Month_spec.month_reason (by_number c) c.least f in is_known why reason; is_known number f.Month_spec.number_; is_known all f.Month_spec.days; gone_is figure; is_known why 0Z; is_known why 5Z;
  if reason <> 0Z then ()
  else begin
    let v = both_shares c w l in let k = counting c p x c.shots in let a = low_way p in let b = high_way p in let y = least_sum c.leave a b k in let z = most_sum c.leave a b k in let over = over_days c f.Month_spec.number_ f.Month_spec.days in
    rounded_is c v.small y over; rounded_is c v.large z over; is_split_def c.leave a b k over c.scale.a c.scale.b;
    match figure with
    | None -> ()
    | Some g ->
      gives_both_def c.leave a b k over c.scale.a c.scale.b g; nearest_one (y.top * c.scale.a) (y.low * (over * c.scale.b)) g; nearest_one (z.top * c.scale.a) (z.low * (over * c.scale.b)) g end
let rec (figures_are @ total) (c : {c : pet | good c}) (p : {p : site | p === place_of c.spot}) (days : t option list) (l : {l : seen list | l === seen_of c p c.shots}) (marks : {m : Month_spec.sum list | m === all_marked l}) : {u : unit | each_right c p days (figures c l marks days)} =
  let a = figures c l marks days in figures_def c l marks days; each_right_def c p days a;
  match days with Some from :: Some behind :: r -> figures_are c p r l marks; (match a with f :: why :: n :: k :: _ -> window_is c p from behind l marks r f why n k | _ -> ()) | _ -> ()
let rec (figures_one @ total) (c : {c : pet | good c}) (p : {p : site | p === place_of c.spot}) (days : t option list) (l : {l : seen list | l === seen_of c p c.shots}) (marks : {m : Month_spec.sum list | m === all_marked l}) (a : {a : t option list | each_right c p days a}) :
    {u : unit | a === figures c l marks days} =
  figures_def c l marks days; each_right_def c p days a;
  match days with Some from :: Some behind :: r -> (match a with f :: why :: n :: k :: later -> figures_one c p r l marks later; window_is c p from behind l marks r f why n k | _ -> ()) | _ -> ()
let rec (open_is @ total) (days : t option list) (a : t option list) : {u : unit | each_open days a === (a === none_decided days)} =
  none_decided_def days; each_open_def days a;
  match days with Some _ :: Some _ :: r -> (match a with f :: why :: n :: k :: later -> open_is r later; gone_is f; is_known why 5Z; gone_is n; gone_is k | _ -> ()) | _ -> ()

(* {1 Refusals} *)

let rec (days_are @ total) (l : shot list) : {u : unit | Month_spec.sums_fine (all_days l) === not (odd_days l)} =
  let s = all_days l in all_days_def l; Month_spec.sums_fine_def s; odd_days_def l;
  match l with [] -> () | x :: r -> days_are r; all_days_def r; Window_spec.is_day_def x.day; Common_laws.range_is 0Z x.day 84_005Z; Common_laws.range_is 1Z x.span 8Z
let rec (all_are @ total) (l : t option list) : {u : unit | all_up_to l === not (beyond l)} =
  all_up_to_def l; beyond_def l; match l with [] -> () | v :: r -> all_are r; Value_spec.is_up_to_def 1_000_000Z v; (match v with None -> () | Some v -> Common_laws.range_is (-1_000_000Z) v 1_000_000Z)
let rec (values_are @ total) (l : shot list) : {u : unit | values_in l === not (odd_number l)} = values_in_def l; odd_number_def l; match l with [] -> () | x :: r -> values_are r; all_are x.stored
let (spot_is @ total) (s : spot) : {u : unit | spot_in_range s === not (bad_spot s) && (not (spot_in_range s) || 1Z <= (place_of s).under)} =
  let p = place_of s in spot_in_range_def s; bad_spot_def s; pixel_is s; place_of_def s; beside_def (-180Z) p.x 180Z p.under; beside_def (-60Z) p.y 60Z p.under; there (0Z - 180Z * p.under) p.x (180Z * p.under); there (0Z - 60Z * p.under) p.y (60Z * p.under);
  outside_def (0Z - 180Z * p.under) p.x (180Z * p.under); outside_def (0Z - 60Z * p.under) p.y (60Z * p.under); let e = 1_000_000_000_000_000_000Z in
  match s with
  | Point (_, _, under) -> is_long_def under; there 1Z under e; outside_def 1Z under e
  | Grid (_, _, size, under, column, row) -> is_long_def size; is_long_def under; there 1Z size e; there 1Z under e; outside_def 1Z under e; there 0Z column 10_000_000Z; there 0Z row 10_000_000Z
let (block_is @ total) (b : block) : {u : unit | block_in_grid b === not (bad_block b)} =
  block_in_grid_def b; bad_block_def b; there 1Z b.width 400Z; there 1Z b.height 400Z; outside_def 0Z b.first_column (86_400Z - b.width); outside_def 0Z b.first_row (43_200Z - b.height)
let (all_there @ total) (b : block) (p : {p : site | is_placed p}) : {u : unit | has_all b p === not (lacks_cell b p)} =
  has_all_def b p; lacks_cell_def b p; is_placed_def p; let k = left_column p in let r = upper_row p in there_is b k r; there_is b (k + 1Z) r; there_is b k (r + 1Z); there_is b (k + 1Z) (r + 1Z)
let (refusal_is @ total) (c : pet) : {u : unit | refusal c = first_reason (pet_checks c)} =
  refusal_def c; pet_checks_def c; pixel_is c.spot; spot_is c.spot; block_is c.block; days_are c.shots; values_are c.shots; limits_in_def c; odd_limits_def c; there (-1_000_000_000Z) c.lo 1_000_000_000Z; there (-1_000_000_000Z) c.hi 1_000_000_000Z;
  there 1Z c.least 366Z; there 1Z c.scale.a 1_000_000_000Z; there 1Z c.scale.b 1_000_000_000Z; let p = place_of c.spot in (if spot_in_range c.spot && not (is_open p) then (placed_is p; all_there c.block p) else ());
  let l1 = pet_checks c in first_reason_def l1; match l1 with
  | _ :: l2 -> first_reason_def l2; (match l2 with
    | _ :: l3 -> first_reason_def l3; (match l3 with
      | _ :: l4 -> first_reason_def l4; (match l4 with
        | _ :: l5 -> first_reason_def l5; (match l5 with _ :: l6 -> first_reason_def l6; (match l6 with _ :: l7 -> first_reason_def l7; (match l7 with _ :: l8 -> first_reason_def l8; (match l8 with _ :: l9 -> first_reason_def l9 | [] -> ()) | [] -> ()) | [] -> ()) | [] -> ())
        | [] -> ()) | [] -> ()) | [] -> ()) | [] -> ()
let (good_is @ total) (c : {c : pet | refusal c = 0Z && not (is_open (place_of c.spot))}) : {u : unit | good c} =
  refusal_def c; good_def c; spot_is c.spot; days_are c.shots; there 1Z c.scale.a 1_000_000_000Z; there 1Z c.scale.b 1_000_000_000Z; outside_def 1Z c.scale.a 1_000_000_000Z; outside_def 1Z c.scale.b 1_000_000_000Z

(* {1 The answer} *)

let (told_right @ total) (c : {c : pet | refusal c = 0Z}) (days : t option list) : {u : unit | month_right c days (month_told c days)} =
  let p = place_of c.spot in let a = month_told c days in month_told_def c days; month_right_def c days a; pixel_is c.spot; is_known (Some (upper_row p)) (upper_row p); is_known (Some (left_column p)) (left_column p); gone_is None;
  if is_open p then open_is days (none_decided days) else begin good_is c; seen_of_def c p c.shots; let l = seen_of c p c.shots in figures_are c p days l (all_marked l) end
let (told_one @ total) (c : {c : pet | refusal c = 0Z}) (days : t option list) (a : {a : t option list | month_right c days a}) : {u : unit | a === month_told c days} =
  let p = place_of c.spot in month_told_def c days; month_right_def c days a; pixel_is c.spot;
  match a with
  | k :: r :: later ->
    is_known r (upper_row p); is_known k (left_column p); gone_is k; if is_open p then open_is days later else begin good_is c; seen_of_def c p c.shots; let l = seen_of c p c.shots in figures_one c p days l (all_marked l) later end
  | _ -> ()
