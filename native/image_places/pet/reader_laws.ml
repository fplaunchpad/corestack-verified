(* Laws for a reader, about the definition itself and for lists of any length: which stored number is that of a cell, which numbers matter, when a figure is there and when not, what one
   more image adds, and how large a figure can be. *)
open Bigint
open Word_spec
open Asked_spec
open Pet_asked
open Pet_spec
open Bounds_spec

(* {1 The stored numbers} *)

let[@def] rec before (l : t option list) (v : t option) (r : t option list) : t option list = match l with [] -> v :: r | w :: l -> w :: before l v r
let rec (number_behind @ total) (l : t option list) (v : t option) (r : t option list) : {u : unit | number_in (before l v r) (many_values l) === v && 0Z <= many_values l} =
  before_def l v r; many_values_def l; number_in_def (before l v r) (many_values l); match l with [] -> () | _ :: l -> number_behind l v r; Pet_format.values_up l
(* The number of a cell stands behind those of all rows above it and those to its west in its row. *)
let (stored_is @ total) (b : block) (column : t) (row : t) (l : {l : t option list | b.first_column <= column && column < b.first_column + b.width && b.first_row <= row && row < b.first_row + b.height
    && many_values l = (row - b.first_row) * b.width + (column - b.first_column)}) (v : t option) (r : t option list) : {u : unit | stored_at b (before l v r) column row === v} =
  number_behind l v r; stored_at_def b (before l v r) column row; has_cell_def b column row

(* {1 Which numbers matter} *)

let[@def] is_good (c : pet) (v : t option) : bool = match v with None -> false | Some v -> c.lo <= v && v <= c.hi
(* The right cells count when the pixel is to the right of the left centres, and the lower ones when it is below the upper centres. *)
let[@def] on_right (p : site) : bool = right_high p <> 0Z
let[@def] on_down (p : site) : bool = down_part p <> 0Z
let[@def] good_at (c : pet) (l : t option list) (column : t) (row : t) : bool = is_good c (stored_at c.block l column row)
(* With `leave` one of the cells that count is enough for a value, and else each of them has to have a valid number. *)
let[@def] is_enough (c : pet) (p : site) (l : t option list) : bool =
  let k = left_column p in let r = upper_row p in let right = on_right p in let down = on_down p in
  if c.leave then good_at c l k r || (right && good_at c l (k + 1Z) r) || (down && good_at c l k (r + 1Z)) || (right && down && good_at c l (k + 1Z) (r + 1Z))
  else good_at c l k r && (not right || good_at c l (k + 1Z) r) && (not down || good_at c l k (r + 1Z)) && (not right || not down || good_at c l (k + 1Z) (r + 1Z))
let[@def] value_in (c : pet) (p : site) (l : t option list) : value option = value_of c (cell_weights p (right_low p)) (cell_weights p (right_high p)) (four_of c p l)
let (good_is @ total) (c : pet) (v : t option) : {u : unit | is_good c v === not (Value_spec.valid c.lo c.hi v === None)} = is_good_def c v; Value_spec.valid_def c.lo c.hi v
let (value_when @ total) (c : pet) (p : {p : site | 1Z <= p.under && not (is_open p)}) (l : t option list) : {u : unit | (value_in c p l === None) === not (is_enough c p l)} =
  Pet_laws.placed_is p; Pet_laws.is_placed_def p; value_in_def c p l; is_enough_def c p l; on_right_def p; on_down_def p; let k = left_column p in let o = upper_row p in good_at_def c l k o; good_at_def c l (k + 1Z) o; good_at_def c l k (o + 1Z); good_at_def c l (k + 1Z) (o + 1Z); let v = four_of c p l in four_of_def c p l; good_is c v.lower_left; good_is c v.lower_right; good_is c v.upper_left; good_is c v.upper_right;
  let s = { Line_plain.lower_left = Value_spec.valid c.lo c.hi v.lower_left; lower_right = Value_spec.valid c.lo c.hi v.lower_right; upper_left = Value_spec.valid c.lo c.hi v.upper_left; upper_right = Value_spec.valid c.lo c.hi v.upper_right; days = 0Z; span = 1Z } in Pet_laws.is_share_def c v s;
  Pet_laws.value_is c p v s; Pet_laws.ways_are p; let right = right_low p in let w = Pet_laws.way_of p right in Pet_laws.way_of_def p right; Line_plain.has_value_def c.leave w s; Line_plain.cells_def w s;
  let r = column_whole p - right in let d = down_part p in let u = row_whole p - d in let e = right * d in let f = right * u in let g = r * d in let h = r * u in Pet_laws.product r u; (if right = 0Z then () else (Pet_laws.product right u; if d = 0Z then () else Pet_laws.product right d)); (if d = 0Z then () else Pet_laws.product r d);
  let k4 = { Line_plain.counts = f; number = s.upper_right } in let k3 = { Line_plain.counts = h; number = s.upper_left } in let k2 = { Line_plain.counts = e; number = s.lower_right } in let k1 = { Line_plain.counts = g; number = s.lower_left } in
  let l3 = [ k4 ] in let l2 = k3 :: l3 in let l1 = k2 :: l2 in let l0 = k1 :: l1 in Line_plain.counted_def l0; Line_plain.counted_def l1; Line_plain.counted_def l2; Line_plain.counted_def l3; Line_plain.counted_def [];
  Line_plain.some_gap_def l0; Line_plain.some_gap_def l1; Line_plain.some_gap_def l2; Line_plain.some_gap_def l3; Line_plain.some_gap_def []

(* Two numbers of a cell are the same for a question when both are the same valid number, or when neither is valid. *)
let[@def] is_alike (c : pet) (v : t option) (w : t option) : bool @ ghost = ghost_ (if is_good c v then v === w else not (is_good c w))
let[@def] alike_at (c : pet) (s : shot) (z : shot) (column : t) (row : t) : bool @ ghost = ghost_ (is_alike c (stored_at c.block s.stored column row) (stored_at c.block z.stored column row))
(* Two lists of images with the same days, and with numbers that are alike in the cells that count. All other cells can have any numbers. *)
let[@def] rec same_cells (c : pet) (p : site) (l : shot list) (m : shot list) : bool @ ghost =
  ghost_ (match l, m with
    | [], [] -> true
    | s :: l, z :: m ->
      let k = left_column p in let r = upper_row p in
      s.day = z.day && s.span = z.span && alike_at c s z k r && (not (on_right p) || alike_at c s z (k + 1Z) r) && (not (on_down p) || alike_at c s z k (r + 1Z)) && (not (on_right p) || not (on_down p) || alike_at c s z (k + 1Z) (r + 1Z)) && same_cells c p l m
    | _ -> false)
let (held_same @ total) (c : pet) (v : t option) (w : {w : t option | is_alike c v w}) : {u : unit | valid_held c v === valid_held c w} =
  is_alike_def c v w; is_good_def c v; is_good_def c w; valid_held_def c v; valid_held_def c w; Value_spec.valid_def c.lo c.hi v; Value_spec.valid_def c.lo c.hi w
let (line_same @ total) (leave : bool) (w : Forest_spec.weights) (g : Forest_spec.held_four)
    (h : {h : Forest_spec.held_four | (w.Forest_spec.w1 = 0Z || g.Forest_spec.h1 === h.Forest_spec.h1) && (w.Forest_spec.w2 = 0Z || g.Forest_spec.h2 === h.Forest_spec.h2) && (w.Forest_spec.w3 = 0Z || g.Forest_spec.h3 === h.Forest_spec.h3)
      && (w.Forest_spec.w4 = 0Z || g.Forest_spec.h4 === h.Forest_spec.h4)}) : {u : unit | Forest_spec.between_four leave w g === Forest_spec.between_four leave w h} =
  Forest_spec.between_four_def leave w g; Forest_spec.between_four_def leave w h; let y0 = { Forest_spec.sum = { Forest_spec.top = 0Z; low = 1Z }; weight = 0Z; lost = false } in
  Forest_spec.with_cell_def y0 w.Forest_spec.w1 g.Forest_spec.h1; Forest_spec.with_cell_def y0 w.Forest_spec.w1 h.Forest_spec.h1; let y1 = Forest_spec.with_cell y0 w.Forest_spec.w1 g.Forest_spec.h1 in
  Forest_spec.with_cell_def y1 w.Forest_spec.w2 g.Forest_spec.h2; Forest_spec.with_cell_def y1 w.Forest_spec.w2 h.Forest_spec.h2; let y2 = Forest_spec.with_cell y1 w.Forest_spec.w2 g.Forest_spec.h2 in
  Forest_spec.with_cell_def y2 w.Forest_spec.w3 g.Forest_spec.h3; Forest_spec.with_cell_def y2 w.Forest_spec.w3 h.Forest_spec.h3; let y3 = Forest_spec.with_cell y2 w.Forest_spec.w3 g.Forest_spec.h3 in
  Forest_spec.with_cell_def y3 w.Forest_spec.w4 g.Forest_spec.h4; Forest_spec.with_cell_def y3 w.Forest_spec.w4 h.Forest_spec.h4
let[@def] is_steady (p : site) : bool = 1Z <= p.under && not (is_open p)
let rec (seen_same @ total) (c : pet) (p : {p : site | is_steady p}) (l : shot list) (m : {m : shot list | same_cells c p l m}) : {u : unit | seen_of c p l === seen_of c p m} =
  is_steady_def p; Pet_laws.placed_is p; Pet_laws.is_placed_def p; same_cells_def c p l m; let w = cell_weights p (right_low p) in let z = cell_weights p (right_high p) in seen_of_def c p l; seen_of_def c p m; all_seen_def c p w z l; all_seen_def c p w z m;
  match l, m with
  | s :: l, t :: m ->
    seen_same c p l m; seen_of_def c p l; seen_of_def c p m; let v = four_of c p s.stored in let x = four_of c p t.stored in four_of_def c p s.stored; four_of_def c p t.stored; value_of_def c w z v; value_of_def c w z x; all_held_def c v; all_held_def c x;
    let k = left_column p in let r = upper_row p in alike_at_def c s t k r; alike_at_def c s t (k + 1Z) r; alike_at_def c s t k (r + 1Z); alike_at_def c s t (k + 1Z) (r + 1Z); on_right_def p; on_down_def p;
    Pet_laws.parts_are p (right_low p); Pet_laws.parts_are p (right_high p); let g = all_held c v in let h = all_held c x in
    held_same c v.upper_left x.upper_left; (if on_right p then held_same c v.upper_right x.upper_right else ()); (if on_down p then held_same c v.lower_left x.lower_left else ()); (if on_right p && on_down p then held_same c v.lower_right x.lower_right else ());
    line_same c.leave w g h; line_same c.leave z g h; line_same false w g h
  | _ -> ()
(* [m] in the place of the images of [c]. *)
let[@def] with_shots (c : pet) (m : shot list) : pet = { c with shots = m }
let rec (seen_with @ total) (c : pet) (m : shot list) (p : site) (w : Forest_spec.weights) (z : Forest_spec.weights) (l : shot list) : {u : unit | all_seen (with_shots c m) p w z l === all_seen c p w z l} =
  let d = with_shots c m in with_shots_def c m; all_seen_def c p w z l; all_seen_def d p w z l;
  match l with
  | [] -> ()
  | s :: r ->
    seen_with c m p w z r; four_of_def c p s.stored; four_of_def d p s.stored; let v = four_of c p s.stored in value_of_def c w z v; value_of_def d w z v; all_held_def c v; all_held_def d v;
    valid_held_def c v.lower_left; valid_held_def c v.lower_right; valid_held_def c v.upper_left; valid_held_def c v.upper_right; valid_held_def d v.lower_left; valid_held_def d v.lower_right; valid_held_def d v.upper_left; valid_held_def d v.upper_right
let rec (shares_with @ total) (c : pet) (m : shot list) (w : Window_spec.window) (whole : bool) (l : seen list) : {u : unit | shares (with_shots c m) w whole l === shares c w whole l} =
  let d = with_shots c m in with_shots_def c m; shares_def c w whole l; shares_def d w whole l; by_number_def c; by_number_def d; match l with [] -> () | _ :: r -> shares_with c m w whole r
let rec (figures_with @ total) (c : pet) (m : shot list) (l : seen list) (marks : Month_spec.sum list) (days : t option list) : {u : unit | figures (with_shots c m) l marks days === figures c l marks days} =
  let d = with_shots c m in with_shots_def c m; figures_def c l marks days; figures_def d l marks days; by_number_def c; by_number_def d;
  match days with
  | Some from :: Some behind :: r ->
    figures_with c m l marks r; let w = { Window_spec.from; behind } in let f = Month_spec.found_in (by_number c) w marks in let n = f.Month_spec.number_ in let k = f.Month_spec.days in both_shares_def c w l; both_shares_def d w l; shares_with c m w true l; shares_with c m w false l;
    over_days_def c n k; over_days_def d n k; let v = both_shares c w l in let o = over_days c n k in rounded_def c v.small o; rounded_def d v.small o; rounded_def c v.large o; rounded_def d v.large o
  | _ -> ()
(* The answer is the same for two lists of images whose numbers are alike in the cells that count. So nothing else in the block matters, and an invalid number is a missing one. *)
let (cells_matter @ total) (c : {c : pet | is_steady (place_of c.spot)}) (m : {m : shot list | same_cells c (place_of c.spot) c.shots m}) (days : t option list) : {u : unit | month_told (with_shots c m) days === month_told c days} =
  let p = place_of c.spot in let d = with_shots c m in with_shots_def c m; is_steady_def p; month_told_def c days; month_told_def d days; let w = cell_weights p (right_low p) in let z = cell_weights p (right_high p) in
  seen_same c p c.shots m; seen_of_def c p c.shots; seen_of_def c p m; seen_of_def d p m; seen_with c m p w z m; let l = all_seen c p w z c.shots in figures_with c m l (all_marked l) days

(* {1 One image more} *)

let[@def] rec put_shot (i : t) (s : shot) (l : shot list) : shot list = match l with [] -> [ s ] | v :: r -> if i <= 0Z then s :: l else v :: put_shot (i - 1Z) s r
let[@def] added (a : Month_spec.found) (b : Month_spec.found) (o : Month_spec.found) : bool =
  a.Month_spec.belong = b.Month_spec.belong + o.Month_spec.belong && a.Month_spec.number_ = b.Month_spec.number_ + o.Month_spec.number_ && a.Month_spec.days = b.Month_spec.days + o.Month_spec.days
let[@def] sum_two (a : two) (b : two) : two = { small = Frac_spec.sum_of a.small b.small; large = Frac_spec.sum_of a.large b.large }
let (sum_swaps @ total) (a : Frac_spec.frac) (b : Frac_spec.frac) (c : Frac_spec.frac) :
    {u : unit | Frac_spec.sum_of (Frac_spec.sum_of a b) c === Frac_spec.sum_of (Frac_spec.sum_of a c) b && Frac_spec.sum_of a (Frac_spec.whole 0Z) === a && Frac_spec.sum_of (Frac_spec.whole 0Z) a === a} =
  let ab = Frac_spec.sum_of a b in let ac = Frac_spec.sum_of a c in Frac_spec.sum_of_def a b; Frac_spec.sum_of_def a c; Frac_spec.sum_of_def ab c; Frac_spec.sum_of_def ac b; Frac_spec.whole_def 0Z; let o = Frac_spec.whole 0Z in Frac_spec.sum_of_def a o; Frac_spec.sum_of_def o a
(* What the images of [l] give a window: how many meet it, how many of these have a value and their days, and the sums for the bounds of the column. *)
let[@def] found_of (c : pet) (p : site) (w : Window_spec.window) (l : shot list) : Month_spec.found = Month_spec.found_in (by_number c) w (all_marked (seen_of c p l))
let[@def] sums_of (c : pet) (p : site) (w : Window_spec.window) (whole : bool) (l : shot list) : two = shares c w whole (seen_of c p l)
let (shot_first @ total) (c : pet) (p : site) (w : Window_spec.window) (whole : bool) (s : shot) (l : shot list) :
    {u : unit | added (found_of c p w (s :: l)) (found_of c p w l) (found_of c p w [ s ]) && sums_of c p w whole (s :: l) === sum_two (sums_of c p w whole l) (sums_of c p w whole [ s ])} =
  let a = s :: l in let o = [ s ] in let y = cell_weights p (right_low p) in let z = cell_weights p (right_high p) in found_of_def c p w a; found_of_def c p w l; found_of_def c p w o; sums_of_def c p w whole a; sums_of_def c p w whole l; sums_of_def c p w whole o;
  seen_of_def c p a; seen_of_def c p l; seen_of_def c p o; seen_of_def c p []; all_seen_def c p y z a; all_seen_def c p y z o; all_seen_def c p y z []; let g = seen_of c p l in let h = seen_of c p a in let k = seen_of c p o in
  all_marked_def h; all_marked_def k; all_marked_def []; let by = by_number c in Month_spec.found_in_def by w (all_marked h); Month_spec.found_in_def by w (all_marked k); Month_spec.found_in_def by w [];
  added_def (found_of c p w a) (found_of c p w l) (found_of c p w o); shares_def c w whole h; shares_def c w whole k; shares_def c w whole []; let f = shares c w whole g in sum_two_def f (shares c w whole k);
  match k with
  | x :: _ ->
    marked_def x; sum_swaps f.small f.small f.small; sum_swaps f.large f.large f.large; let days = Month_spec.days_counted by w (marked x) in
    (match x.value with
      | Some v ->
        let i = { Frac_spec.top = v.two.small.Frac_spec.top * days; low = v.two.small.Frac_spec.low * x.long } in let j = { Frac_spec.top = v.two.large.Frac_spec.top * days; low = v.two.large.Frac_spec.low * x.long } in sum_swaps i i i; sum_swaps j j j
      | None -> ())
  | [] -> ()
(* An image that is put in at any place adds what it adds alone. *)
let rec (shot_adds @ total) (c : pet) (p : site) (w : Window_spec.window) (whole : bool) (i : t) (s : shot) (l : shot list) :
    {u : unit | added (found_of c p w (put_shot i s l)) (found_of c p w l) (found_of c p w [ s ]) && sums_of c p w whole (put_shot i s l) === sum_two (sums_of c p w whole l) (sums_of c p w whole [ s ])} =
  put_shot_def i s l; shot_first c p w whole s l;
  match l with
  | [] -> ()
  | v :: r ->
    if i <= 0Z then ()
    else begin
      let q = put_shot (i - 1Z) s r in shot_adds c p w whole (i - 1Z) s r; shot_first c p w whole v r; shot_first c p w whole v q;
      added_def (found_of c p w (v :: q)) (found_of c p w q) (found_of c p w [ v ]); added_def (found_of c p w q) (found_of c p w r) (found_of c p w [ s ]); added_def (found_of c p w l) (found_of c p w r) (found_of c p w [ v ]); added_def (found_of c p w (v :: q)) (found_of c p w l) (found_of c p w [ s ]);
      sum_two_def (sums_of c p w whole q) (sums_of c p w whole [ v ]); sum_two_def (sums_of c p w whole r) (sums_of c p w whole [ s ]); sum_two_def (sums_of c p w whole r) (sums_of c p w whole [ v ]); sum_two_def (sums_of c p w whole l) (sums_of c p w whole [ s ]); let a = sums_of c p w whole r in let b = sums_of c p w whole [ s ] in let d = sums_of c p w whole [ v ] in sum_swaps a.small b.small d.small; sum_swaps a.large b.large d.large end
(* An image without days that count for a window adds nothing to it. *)
let (none_added @ total) (c : pet) (p : site) (w : Window_spec.window) (whole : bool) (s : {s : shot | Month_spec.days_counted (by_number c) w { Month_spec.first_ = s.day; value_ = None; span = s.span } = 0Z}) :
    {u : unit | found_of c p w [ s ] === found_of c p w [] && sums_of c p w whole [ s ] === sums_of c p w whole []} =
  let o = [ s ] in let y = cell_weights p (right_low p) in let z = cell_weights p (right_high p) in found_of_def c p w o; found_of_def c p w []; sums_of_def c p w whole o; sums_of_def c p w whole []; seen_of_def c p o; seen_of_def c p []; all_seen_def c p y z o; all_seen_def c p y z [];
  let k = seen_of c p o in all_marked_def k; all_marked_def []; let by = by_number c in Month_spec.found_in_def by w (all_marked k); shares_def c w whole k;
  match k with x :: _ -> marked_def x; let m = { Month_spec.first_ = s.day; value_ = None; span = s.span } in Month_spec.days_counted_def by w m; Month_spec.days_counted_def by w (marked x); Month_spec.shared_days_def w m; Month_spec.shared_days_def w (marked x) | [] -> ()

(* {1 When a figure is there} *)

(* The column is not decided when its bounds are apart and a whole number lies between them or on one. Then each window has no number and reason 5. *)
let (column_open @ total) (p : {p : site | 1Z <= p.under}) (n : {n : t | column_low p < column_high p && column_low p <= n * column_whole p && n * column_whole p <= column_high p}) : {u : unit | is_open p} =
  Pet_laws.whole_up p; is_open_def p; left_column_def p; let w = column_whole p in let k = left_column p in Pet_laws.rest_is (column_low p) w; let _ : {u : unit | (k + 1Z) * w = k * w + w} = () in
  if n < k then Pet_laws.longer n k w else if k + 1Z < n then Pet_laws.longer (k + 1Z) n w else ()
let (column_closed @ total) (p : {p : site | 1Z <= p.under && is_open p}) : {n : t | column_low p < column_high p && column_low p <= n * column_whole p && n * column_whole p <= column_high p} =
  Pet_laws.whole_up p; is_open_def p; left_column_def p; let w = column_whole p in let k = left_column p in Pet_laws.rest_is (column_low p) w; let _ : {u : unit | (k + 1Z) * w = k * w + w} = () in if k * w = column_low p then k else k + 1Z
(* The first window: 1 when no image meets it, 2 when none of those has a value, 3 when their days are too few. Else the two sums are rounded, and there is a figure when both give the same. *)
let (window_told @ total) (c : {c : pet | not (is_open (place_of c.spot))}) (from : t) (behind : t) (later : t option list) :
    {u : unit | let p = place_of c.spot in let w = { Window_spec.from; behind } in let f = found_of c p w c.shots in
      match month_told c (Some from :: Some behind :: later) with
      | column :: row :: figure :: why :: number :: days :: _ ->
        column === Some (left_column p) && row === Some (upper_row p) && number === Some f.Month_spec.number_ && days === Some f.Month_spec.days
        && (if f.Month_spec.belong = 0Z then figure === None && why === Some 1Z
            else if f.Month_spec.number_ = 0Z then figure === None && why === Some 2Z
            else if c.by_days && f.Month_spec.days < c.least then figure === None && why === Some 3Z
            else (let v = both_shares c w (seen_of c p c.shots) in let over = over_days c f.Month_spec.number_ f.Month_spec.days in let a = rounded c v.small over in let b = rounded c v.large over in
              if a = b then figure === Some a && why === Some 0Z else figure === None && why === Some 5Z))
      | _ -> false} =
  let p = place_of c.spot in let days = Some from :: Some behind :: later in let w = { Window_spec.from; behind } in month_told_def c days; found_of_def c p w c.shots; seen_of_def c p c.shots; let l = seen_of c p c.shots in figures_def c l (all_marked l) days;
  Month_spec.month_reason_def (by_number c) c.least (found_of c p w c.shots); by_number_def c

(* {1 How large a figure can be} *)

(* [f] is at most [m] for each of [n] images, and at least [k] for each of them. *)
let[@def] is_within (k : t) (m : t) (n : t) (f : Frac_spec.frac) : bool = 0Z < f.Frac_spec.low && k * n * f.Frac_spec.low <= f.Frac_spec.top && f.Frac_spec.top <= m * n * f.Frac_spec.low
let (scaled_up @ total) (a : t) (b : {b : t | a <= b}) (q : {q : t | 0Z <= q}) : {u : unit | a * q <= b * q} = Pet_laws.product_0 (b - a) q; let _ : {u : unit | b * q = a * q + (b - a) * q} = () in ()
let (within_sum @ total) (k : t) (m : t) (i : t) (j : t) (f : {f : Frac_spec.frac | is_within k m i f}) (g : {g : Frac_spec.frac | is_within k m j g}) : {u : unit | is_within k m (i + j) (Frac_spec.sum_of f g)} =
  is_within_def k m i f; is_within_def k m j g; let s = Frac_spec.sum_of f g in Frac_spec.sum_of_def f g; is_within_def k m (i + j) s; let a = f.Frac_spec.low in let b = g.Frac_spec.low in Pet_laws.product a b;
  scaled_up (k * i * a) f.Frac_spec.top b; scaled_up f.Frac_spec.top (m * i * a) b; scaled_up (k * j * b) g.Frac_spec.top a; scaled_up g.Frac_spec.top (m * j * b) a;
  let one (n : t) : {u : unit | n * (i + j) * (a * b) = n * i * a * b + n * j * b * a} = () in one k; one m
let[@def] cell_within (c : pet) (k : Line_plain.cell) : bool = 0Z <= k.Line_plain.counts && (match k.Line_plain.number with None -> true | Some v -> c.lo <= v && v <= c.hi)
let[@def] rec all_within (c : pet) (l : Line_plain.cell list) : bool = match l with [] -> true | k :: r -> cell_within c k && all_within c r
let rec (drawn_within @ total) (c : pet) (l : {l : Line_plain.cell list | all_within c l}) : {u : unit | c.lo * Line_plain.counted l <= Line_plain.drawn l && Line_plain.drawn l <= c.hi * Line_plain.counted l && 0Z <= Line_plain.counted l} =
  all_within_def c l; Line_plain.counted_def l; Line_plain.drawn_def l;
  match l with
  | [] -> ()
  | k :: r ->
    drawn_within c r; cell_within_def c k; let n = Line_plain.counted r in let q = k.Line_plain.counts in
    (match k.Line_plain.number with None -> () | Some v -> scaled_up c.lo v q; scaled_up v c.hi q; let _ : {u : unit | c.lo * (n + q) = c.lo * n + c.lo * q && c.hi * (n + q) = c.hi * n + c.hi * q && q * v = v * q} = () in ())
let (valid_within @ total) (c : pet) (v : t option) (counts : {q : t | 0Z <= q}) : {u : unit | cell_within c { Line_plain.counts; number = Value_spec.valid c.lo c.hi v }} =
  cell_within_def c { Line_plain.counts; number = Value_spec.valid c.lo c.hi v }; Value_spec.valid_def c.lo c.hi v
let (value_within @ total) (c : pet) (p : {p : site | Pet_laws.is_placed p}) (l : t option list) : {u : unit | match value_in c p l with None -> true | Some v -> is_within c.lo c.hi 1Z v.two.small && is_within c.lo c.hi 1Z v.two.large} =
  Pet_laws.is_placed_def p; value_in_def c p l; let v = four_of c p l in
  let s = { Line_plain.lower_left = Value_spec.valid c.lo c.hi v.lower_left; lower_right = Value_spec.valid c.lo c.hi v.lower_right; upper_left = Value_spec.valid c.lo c.hi v.upper_left; upper_right = Value_spec.valid c.lo c.hi v.upper_right; days = 0Z; span = 1Z } in
  Pet_laws.is_share_def c v s; Pet_laws.value_is c p v s; Pet_laws.ways_are p; let i = right_low p in let j = right_high p in let a = Pet_laws.way_of p i in let b = Pet_laws.way_of p j in let m = Line_plain.value_at a s in let n = Line_plain.value_at b s in Pet_laws.one_of m n;
  let one (right : {r : t | 0Z <= r && r < column_whole p}) : {u : unit | let x = Line_plain.value_at (Pet_laws.way_of p right) s in c.lo * x.Line_plain.low <= x.Line_plain.top && x.Line_plain.top <= c.hi * x.Line_plain.low} =
    let w = Pet_laws.way_of p right in Pet_laws.way_of_def p right; Line_plain.value_at_def w s; Line_plain.cells_def w s; let r = column_whole p - right in let d = down_part p in let u = row_whole p - d in Pet_laws.product_0 r d; Pet_laws.product_0 right d; Pet_laws.product_0 r u; Pet_laws.product_0 right u;
    valid_within c v.lower_left (r * d); valid_within c v.lower_right (right * d); valid_within c v.upper_left (r * u); valid_within c v.upper_right (right * u);
    let l3 = [ { Line_plain.counts = right * u; number = s.Line_plain.upper_right } ] in let l2 = { Line_plain.counts = r * u; number = s.Line_plain.upper_left } :: l3 in let l1 = { Line_plain.counts = right * d; number = s.Line_plain.lower_right } :: l2 in
    all_within_def c (Line_plain.cells w s); all_within_def c l1; all_within_def c l2; all_within_def c l3; all_within_def c []; drawn_within c (Line_plain.cells w s) in
  one i; one j;
  match value_in c p l with
  | None -> ()
  | Some y ->
    is_within_def c.lo c.hi 1Z y.two.small; is_within_def c.lo c.hi 1Z y.two.large; Pet_laws.same_def y.two.small m; Pet_laws.same_def y.two.large n; Pet_laws.same_def y.two.small (Line_plain.smaller m n); Pet_laws.same_def y.two.large (Line_plain.larger m n)
let[@def] all_of_two (k : t) (m : t) (n : t) (v : two) : bool = is_within k m n v.small && is_within k m n v.large
(* By `start` an image counts with all its days, so it adds its value. *)
let (all_days_in @ total) (k : t) (m : t) (f : {f : Frac_spec.frac | is_within k m 1Z f}) (s : {s : t | 0Z < s}) : {u : unit | is_within k m 1Z { Frac_spec.top = f.Frac_spec.top * s; low = f.Frac_spec.low * s }} =
  let g = { Frac_spec.top = f.Frac_spec.top * s; low = f.Frac_spec.low * s } in is_within_def k m 1Z f; is_within_def k m 1Z g; let a = f.Frac_spec.low in Pet_laws.product a s; scaled_up (k * 1Z * a) f.Frac_spec.top s; scaled_up f.Frac_spec.top (m * 1Z * a) s;
  let one (n : t) : {u : unit | n * 1Z * (a * s) = n * 1Z * a * s} = () in one k; one m
let[@def] rec whole_many (c : pet) (w : Window_spec.window) (whole : bool) (l : seen list) : t =
  match l with [] -> 0Z | s :: r -> whole_many c w whole r + (match s.value with None -> 0Z | Some v -> if Month_spec.days_counted (by_number c) w (marked s) = 0Z || (if whole then not v.whole else v.whole) then 0Z else 1Z)
let rec (shares_within @ total) (c : {c : pet | not c.by_days}) (p : {p : site | Pet_laws.is_placed p}) (w : Window_spec.window) (whole : bool) (l : {l : shot list | not (Pet_plain.odd_days l)}) :
    {u : unit | let g = seen_of c p l in all_of_two c.lo c.hi (whole_many c w whole g) (shares c w whole g) && whole_many c w true g + whole_many c w false g = (Month_spec.found_in (by_number c) w (all_marked g)).Month_spec.number_} =
  let y = cell_weights p (right_low p) in let z = cell_weights p (right_high p) in let g = seen_of c p l in seen_of_def c p l; all_seen_def c p y z l; shares_def c w whole g; whole_many_def c w true g; whole_many_def c w false g; all_marked_def g; Month_spec.found_in_def (by_number c) w (all_marked g);
  all_of_two_def c.lo c.hi (whole_many c w whole g) (shares c w whole g); Pet_plain.odd_days_def l; by_number_def c;
  match l with
  | [] -> let o = Frac_spec.whole 0Z in Frac_spec.whole_def 0Z; is_within_def c.lo c.hi 0Z o
  | s :: r ->
    shares_within c p w whole r; seen_of_def c p r; let h = seen_of c p r in let f = shares c w whole h in let n = whole_many c w whole h in all_of_two_def c.lo c.hi n f; Plain.outside_def 1Z s.span 8Z; value_within c p s.stored; value_in_def c p s.stored;
    (match g with
      | x :: _ ->
        marked_def x; Month_spec.days_counted_def 0Z w (marked x);
        (match x.value with
          | None -> ()
          | Some v ->
            let a = v.two.small in let b = v.two.large in all_days_in c.lo c.hi a s.span; all_days_in c.lo c.hi b s.span;
            within_sum c.lo c.hi n 1Z f.small { Frac_spec.top = a.Frac_spec.top * s.span; low = a.Frac_spec.low * s.span }; within_sum c.lo c.hi n 1Z f.large { Frac_spec.top = b.Frac_spec.top * s.span; low = b.Frac_spec.low * s.span })
      | [] -> ())
(* A larger fraction has no smaller nearest number. *)
let (nearest_rises @ total) (p : t) (q : {q : t | 0Z < q}) (r : t) (s : {s : t | 0Z < s && p * s <= r * q}) : {u : unit | Cell_spec.nearest p q <= Cell_spec.nearest r s} =
  Cell_spec.nearest_def p q; Cell_spec.nearest_def r s; let n = Cell_spec.nearest p q in let m = Cell_spec.nearest r s in let _ : {u : unit | n * (2Z * q) <= 2Z * p + q && 2Z * r + s < m * (2Z * s) + 2Z * s} = () in
  let k = 2Z * n - 1Z in let _ : {u : unit | k * q <= 2Z * p} = () in scaled_up (k * q) (2Z * p) s; let _ : {u : unit | k * q * s = k * s * q && 2Z * p * s = 2Z * (p * s) && 2Z * (r * q) = 2Z * r * q} = () in
  if k * s <= 2Z * r then (if m < n then (Pet_laws.longer m n (2Z * s); ()) else ()) else (let _ : {u : unit | 0Z < (k * s - 2Z * r) * q && (k * s - 2Z * r) * q = k * s * q - 2Z * r * q} = (Pet_laws.product (k * s - 2Z * r) q; ()) in ())
let (mean_within @ total) (c : {c : pet | 0Z < c.scale.a && 0Z < c.scale.b}) (k : t) (m : t) (n : {n : t | 0Z < n}) (f : {f : Frac_spec.frac | is_within k m n f}) :
    {u : unit | let g = rounded c f (8Z * n) in Cell_spec.nearest (k * c.scale.a) (8Z * c.scale.b) <= g && g <= Cell_spec.nearest (m * c.scale.a) (8Z * c.scale.b)} =
  is_within_def k m n f; let a = c.scale.a in let b = c.scale.b in let o = 8Z * n in rounded_def c f o; let u = { f with Frac_spec.low = f.Frac_spec.low * o } in let s = { Frac_spec.a = a; b } in Frac_spec.rounded_def u s; let g = Dividing.rounded u s in
  let low = f.Frac_spec.low in let p = f.Frac_spec.top * a in let q = low * o * b in Pet_laws.product low o; Pet_laws.product (low * o) b; Pet_laws.product a b; let e = 8Z * (a * b) in scaled_up (k * n * low) f.Frac_spec.top e; scaled_up f.Frac_spec.top (m * n * low) e;
  let one (x : t) : {u : unit | x * n * low * e = x * a * q} = () in one k; one m; let _ : {u : unit | f.Frac_spec.top * e = p * (8Z * b)} = () in
  let two (x : t) : {u : unit | x * a * (low * o * b) = x * a * q} = () in two k; two m; nearest_rises p q (m * a) (8Z * b); nearest_rises (k * a) (8Z * b) p q; let _ : {u : unit | g = Pet_spec.rounded c f o} = () in ()
let rec (found_up @ total) (c : pet) (w : Window_spec.window) (l : seen list) : {u : unit | 0Z <= (Month_spec.found_in (by_number c) w (all_marked l)).Month_spec.number_} =
  all_marked_def l; Month_spec.found_in_def (by_number c) w (all_marked l); match l with [] -> () | _ :: r -> found_up c w r
(* With [start] and [mean], each figure is from the scaled daily [lo] to the scaled daily [hi]. A question whose [lo] and [hi] are the smallest and the largest of its valid numbers has the
   same answer, by cells_matter, so the figure is between those too. *)
let (figure_between @ total) (c : {c : pet | not c.by_days && c.of_mean && refusal c = 0Z}) (from : t) (behind : t) (later : t option list) :
    {u : unit | match month_told c (Some from :: Some behind :: later) with
      | _ :: _ :: Some g :: _ -> Cell_spec.nearest (c.lo * c.scale.a) (8Z * c.scale.b) <= g && g <= Cell_spec.nearest (c.hi * c.scale.a) (8Z * c.scale.b)
      | _ -> true} =
  let p = place_of c.spot in
  if is_open p then begin month_told_def c (Some from :: Some behind :: later); none_decided_def (Some from :: Some behind :: later) end
  else begin
    Pet_laws.good_is c; Pet_laws.good_def c; Pet_laws.placed_is p; window_told c from behind later; let w = { Window_spec.from; behind } in let l = seen_of c p c.shots in shares_within c p w true c.shots; shares_within c p w false c.shots; found_of_def c p w c.shots;
    let i = whole_many c w true l in let j = whole_many c w false l in let x = shares c w true l in let y = shares c w false l in all_of_two_def c.lo c.hi i x; all_of_two_def c.lo c.hi j y; both_shares_def c w l; in_order_def x; let v = in_order x in
    within_sum c.lo c.hi i j v.small y.small; within_sum c.lo c.hi i j v.large y.large; let n = (found_of c p w c.shots).Month_spec.number_ in over_days_def c n (found_of c p w c.shots).Month_spec.days; found_up c w l;
    if 0Z < n then mean_within c c.lo c.hi n (both_shares c w l).small else () end
(* The windows do not matter to each other: each has the four values that it has alone. *)
let (windows_apart @ total) (c : pet) (from : t) (behind : t) (later : t option list) :
    {u : unit | match month_told c (Some from :: Some behind :: later), month_told c [ Some from; Some behind ], month_told c later with
      | k :: r :: f :: w :: n :: d :: rest, l, m :: s :: last -> l === [ k; r; f; w; n; d ] && m === k && s === r && rest === last | _ -> false} =
  let p = place_of c.spot in let days = Some from :: Some behind :: later in let one = [ Some from; Some behind ] in month_told_def c days; month_told_def c one; month_told_def c later;
  if is_open p then begin none_decided_def days; none_decided_def one; none_decided_def [] end
  else begin let l = seen_of c p c.shots in let m = all_marked l in figures_def c l m days; figures_def c l m one; figures_def c l m [] end

(* {1 The value of an image} *)

(* The stored number of a cell when it is from [lo] to [hi]. *)
let[@def] held (c : pet) (l : t option list) (column : t) (row : t) : t option =
  match stored_at c.block l column row with None -> None | Some v -> if c.lo <= v && v <= c.hi then Some v else None
let[@def] part (v : t option) (q : t) : t = match v with None -> 0Z | Some _ -> q
let[@def] drawn (v : t option) (q : t) : t = match v with None -> 0Z | Some v -> q * v
(* The pixel is [right] of [column_whole] to the right of the left centres, and [down_part] of [row_whole] below the upper ones. Each cell has the area on the other side of the pixel. *)
let[@def] line_low (c : pet) (p : site) (l : t option list) (right : t) : t =
  let k = left_column p in let r = upper_row p in let left = column_whole p - right in let down = down_part p in let up = row_whole p - down in
  part (held c l k (r + 1Z)) (left * down) + part (held c l (k + 1Z) (r + 1Z)) (right * down) + part (held c l k r) (left * up) + part (held c l (k + 1Z) r) (right * up)
let[@def] line_top (c : pet) (p : site) (l : t option list) (right : t) : t =
  let k = left_column p in let r = upper_row p in let left = column_whole p - right in let down = down_part p in let up = row_whole p - down in
  drawn (held c l k (r + 1Z)) (left * down) + drawn (held c l (k + 1Z) (r + 1Z)) (right * down) + drawn (held c l k r) (left * up) + drawn (held c l (k + 1Z) r) (right * up)
let[@def] is_line (c : pet) (p : site) (l : t option list) (right : t) (f : Frac_spec.frac) : bool = f.Frac_spec.top = line_top c p l right && f.Frac_spec.low = line_low c p l right
let (held_is @ total) (c : pet) (l : t option list) (column : t) (row : t) : {u : unit | held c l column row === Value_spec.valid c.lo c.hi (stored_at c.block l column row)} =
  held_def c l column row; Value_spec.valid_def c.lo c.hi (stored_at c.block l column row)
(* An image with all its cells has the sum of part times number over the sum of the parts, at the lower bound of the column and at the upper one. An image with a gap has the same two values over the
   cells that are there, the smaller one first. *)
let (value_on_line @ total) (c : pet) (p : {p : site | 1Z <= p.under && not (is_open p)}) (l : t option list) :
    {u : unit | match value_in c p l with
      | None -> true
      | Some v ->
        let a = right_low p in let b = right_high p in
        (is_line c p l a v.two.small && is_line c p l b v.two.large) || (not v.whole && is_line c p l b v.two.small && is_line c p l a v.two.large && v.two.small.Frac_spec.top * v.two.large.Frac_spec.low <= v.two.large.Frac_spec.top * v.two.small.Frac_spec.low)} =
  Pet_laws.placed_is p; value_in_def c p l; let v = four_of c p l in four_of_def c p l; let k = left_column p in let r = upper_row p in held_is c l k (r + 1Z); held_is c l (k + 1Z) (r + 1Z); held_is c l k r; held_is c l (k + 1Z) r;
  let s = { Line_plain.lower_left = held c l k (r + 1Z); lower_right = held c l (k + 1Z) (r + 1Z); upper_left = held c l k r; upper_right = held c l (k + 1Z) r; days = 0Z; span = 1Z } in
  Pet_laws.is_share_def c v s; Pet_laws.value_is c p v s; Pet_laws.ways_are p;
  let one (right : t) (f : Frac_spec.frac) : {u : unit | Pet_laws.same f (Line_plain.value_at (Pet_laws.way_of p right) s) === is_line c p l right f} =
    let w = Pet_laws.way_of p right in Pet_laws.way_of_def p right; Line_plain.value_at_def w s; Line_plain.cells_def w s; Pet_laws.same_def f (Line_plain.value_at w s); is_line_def c p l right f; line_low_def c p l right; line_top_def c p l right;
    let left = column_whole p - right in let down = down_part p in let up = row_whole p - down in
    let k4 = { Line_plain.counts = right * up; number = s.Line_plain.upper_right } in let k3 = { Line_plain.counts = left * up; number = s.Line_plain.upper_left } in
    let k2 = { Line_plain.counts = right * down; number = s.Line_plain.lower_right } in let k1 = { Line_plain.counts = left * down; number = s.Line_plain.lower_left } in
    let l3 = [ k4 ] in let l2 = k3 :: l3 in let l1 = k2 :: l2 in let l0 = k1 :: l1 in
    Line_plain.counted_def l0; Line_plain.counted_def l1; Line_plain.counted_def l2; Line_plain.counted_def l3; Line_plain.counted_def []; Line_plain.drawn_def l0; Line_plain.drawn_def l1; Line_plain.drawn_def l2; Line_plain.drawn_def l3; Line_plain.drawn_def [];
    part_def s.Line_plain.lower_left (left * down); part_def s.Line_plain.lower_right (right * down); part_def s.Line_plain.upper_left (left * up); part_def s.Line_plain.upper_right (right * up);
    drawn_def s.Line_plain.lower_left (left * down); drawn_def s.Line_plain.lower_right (right * down); drawn_def s.Line_plain.upper_left (left * up); drawn_def s.Line_plain.upper_right (right * up) in
  match value_in c p l with
  | None -> ()
  | Some y ->
    let a = right_low p in let b = right_high p in let m = Line_plain.value_at (Pet_laws.way_of p a) s in let n = Line_plain.value_at (Pet_laws.way_of p b) s in
    one a y.two.small; one b y.two.large; one b y.two.small; one a y.two.large; Line_plain.smaller_def m n; Line_plain.larger_def m n; Line_plain.at_most_def m n;
    Pet_laws.same_def y.two.small m; Pet_laws.same_def y.two.large n; Pet_laws.same_def y.two.small n; Pet_laws.same_def y.two.large m; Pet_laws.same_def y.two.small (Line_plain.smaller m n); Pet_laws.same_def y.two.large (Line_plain.larger m n)

(* {1 What an image adds} *)

(* An image alone adds its value times the days that count, over the days that it has, at both bounds. With shot_adds the sums of a window are those of its images. *)
let (alone_adds @ total) (c : pet) (p : site) (w : Window_spec.window) (whole : bool) (s : shot) :
    {u : unit | let days = Month_spec.days_counted (by_number c) w { Month_spec.first_ = s.day; value_ = None; span = s.span } in
      sums_of c p w whole [ s ] ===
        (match value_in c p s.stored with
          | Some v when days <> 0Z && v.whole === whole -> { small = { Frac_spec.top = v.two.small.Frac_spec.top * days; low = v.two.small.Frac_spec.low * s.span }; large = { Frac_spec.top = v.two.large.Frac_spec.top * days; low = v.two.large.Frac_spec.low * s.span } }
          | _ -> { small = { Frac_spec.top = 0Z; low = 1Z }; large = { Frac_spec.top = 0Z; low = 1Z } })} =
  let o = [ s ] in let y = cell_weights p (right_low p) in let z = cell_weights p (right_high p) in sums_of_def c p w whole o; value_in_def c p s.stored; seen_of_def c p o; all_seen_def c p y z o; all_seen_def c p y z [];
  let k = seen_of c p o in shares_def c w whole k; shares_def c w whole []; Frac_spec.whole_def 0Z; let zero = Frac_spec.whole 0Z in let by = by_number c in let m = { Month_spec.first_ = s.day; value_ = None; span = s.span } in
  match k with
  | x :: _ ->
    marked_def x; Month_spec.days_counted_def by w m; Month_spec.days_counted_def by w (marked x); Month_spec.shared_days_def w m; Month_spec.shared_days_def w (marked x); let days = Month_spec.days_counted by w m in
    (match x.value with
      | Some v ->
        Frac_spec.sum_of_def zero { Frac_spec.top = v.two.small.Frac_spec.top * days; low = v.two.small.Frac_spec.low * x.long }; Frac_spec.sum_of_def zero { Frac_spec.top = v.two.large.Frac_spec.top * days; low = v.two.large.Frac_spec.low * x.long }
      | None -> ())
  | [] -> ()

(* {1 What is asked of a question} *)

(* A question that is not refused, with a decided column, has each cell that counts in its block. So [stored_at] is None for such a cell only where the block has the mark. *)
let (cells_there @ total) (c : {c : pet | refusal c = 0Z && not (is_open (place_of c.spot))}) :
    {u : unit | let p = place_of c.spot in let b = c.block in let k = left_column p in let r = upper_row p in
      has_cell b k r && (right_high p = 0Z || has_cell b (k + 1Z) r) && (down_part p = 0Z || has_cell b k (r + 1Z)) && (right_high p = 0Z || down_part p = 0Z || has_cell b (k + 1Z) (r + 1Z))} =
  refusal_def c; has_all_def c.block (place_of c.spot)
(* Such a question is one that figure_right, figure_open and value_right in lean speak of: the place is [good] there, and the images, the divisor and the scale are [sound]. *)
let[@def] rec are_sound (l : Line_plain.share list) : bool = match l with [] -> true | s :: r -> 0Z <= s.Line_plain.days && 1Z <= s.Line_plain.span && are_sound r
let rec (counting_sound @ total) (c : pet) (p : site) (x : Month_plain.frame) (l : {l : shot list | not (Pet_plain.odd_days l)}) : {u : unit | are_sound (Pet_plain.counting c p x l)} =
  let k = Pet_plain.counting c p x l in Pet_plain.counting_def c p x l; are_sound_def k; Pet_plain.odd_days_def l;
  match l with [] -> () | s :: r -> counting_sound c p x r; are_sound_def (Pet_plain.counting c p x r); Plain.outside_def 1Z s.span 8Z; Pet_plain.share_of_def c p s (Month_plain.weight x s.day s.span)
let (lean_speaks @ total) (c : {c : pet | refusal c = 0Z && not (is_open (place_of c.spot))}) (x : Month_plain.frame) :
    {u : unit | let p = Pet_plain.pixel c.spot in p === place_of c.spot && 1Z <= p.under && 0Z - 180Z * p.under <= p.x && p.x <= 180Z * p.under && 0Z - 60Z * p.under <= p.y && p.y <= 60Z * p.under
      && are_sound (Pet_plain.counting c p x c.shots) && 1Z <= c.scale.a && 1Z <= c.scale.b && 1Z <= c.least} =
  refusal_def c; let p = place_of c.spot in Pet_laws.pixel_is c.spot; Pet_laws.spot_is c.spot; spot_in_range_def c.spot; Pet_laws.good_is c; Pet_laws.good_def c; counting_sound c p x c.shots; Pet_laws.there 1Z c.least 366Z; Plain.outside_def 1Z c.least 366Z;
  Pet_laws.there (0Z - 180Z * p.under) p.x (180Z * p.under); Pet_laws.there (0Z - 60Z * p.under) p.y (60Z * p.under); Plain.outside_def (0Z - 180Z * p.under) p.x (180Z * p.under); Plain.outside_def (0Z - 60Z * p.under) p.y (60Z * p.under)
(* A pixel of a grid is midway between its two sides, west and east, and between north and south: over twice [under], the place is the sum of the two sides. *)
let (centre_between @ total) (west : t) (north : t) (size : t) (under : t) (column : t) (row : t) :
    {u : unit | let p = place_of (Grid (west, north, size, under, column, row)) in
      p.under = 2Z * under && p.x = (west + column * size) + (west + (column + 1Z) * size) && p.y = (north - row * size) + (north - (row + 1Z) * size)} = place_of_def (Grid (west, north, size, under, column, row))

(* {1 A figure} *)

let[@def] smaller (f : Frac_spec.frac) (g : Frac_spec.frac) : Frac_spec.frac = if f.Frac_spec.top * g.Frac_spec.low <= g.Frac_spec.top * f.Frac_spec.low then f else g
let[@def] larger (f : Frac_spec.frac) (g : Frac_spec.frac) : Frac_spec.frac = if f.Frac_spec.top * g.Frac_spec.low <= g.Frac_spec.top * f.Frac_spec.low then g else f
(* The nearest whole number to f * a / (over * b). *)
let[@def] is_nearest (g : t) (f : Frac_spec.frac) (over : t) (s : Asked_spec.scale) : bool = g = Cell_spec.nearest (f.Frac_spec.top * s.Asked_spec.a) (f.Frac_spec.low * over * s.Asked_spec.b)
(* A figure is the nearest number to the smaller sum of the images with all their cells and that of those with a gap, over 1, all days that count or 8 days for each image, and scaled. It is the
   nearest number to the two larger ones too. *)
let (figure_told @ total) (c : {c : pet | not (Bounds_spec.is_open (Pet_spec.place_of c.spot))}) (from : t) (behind : t) (later : t option list) :
    {u : unit | let p = Pet_spec.place_of c.spot in let w = { Window_spec.from; behind } in let f = found_of c p w c.shots in
      let x = sums_of c p w true c.shots in let y = sums_of c p w false c.shots in
      let over = if not c.of_mean then 1Z else if c.by_days then f.Month_spec.days else 8Z * f.Month_spec.number_ in
      match Pet_spec.month_told c (Some from :: Some behind :: later) with
      | _ :: _ :: Some g :: _ ->
        is_nearest g (Frac_spec.sum_of (smaller x.Pet_spec.small x.Pet_spec.large) y.Pet_spec.small) over c.scale && is_nearest g (Frac_spec.sum_of (larger x.Pet_spec.small x.Pet_spec.large) y.Pet_spec.large) over c.scale
      | _ -> true} =
  let p = Pet_spec.place_of c.spot in let w = { Window_spec.from; behind } in let f = found_of c p w c.shots in let l = Pet_spec.seen_of c p c.shots in window_told c from behind later;
  sums_of_def c p w true c.shots; sums_of_def c p w false c.shots; let x = Pet_spec.shares c w true l in Pet_spec.both_shares_def c w l; Pet_spec.in_order_def x;
  smaller_def x.Pet_spec.small x.Pet_spec.large; larger_def x.Pet_spec.small x.Pet_spec.large; let v = Pet_spec.both_shares c w l in let n = f.Month_spec.number_ in let d = f.Month_spec.days in Pet_spec.over_days_def c n d; let over = Pet_spec.over_days c n d in
  let one (u : Frac_spec.frac) : {ok : unit | is_nearest (Pet_spec.rounded c u over) u over c.scale} =
    let r = Pet_spec.rounded c u over in is_nearest_def r u over c.scale; Pet_spec.rounded_def c u over; let q = { u with Frac_spec.low = u.Frac_spec.low * over } in let k = { Frac_spec.a = c.scale.Asked_spec.a; b = c.scale.Asked_spec.b } in Frac_spec.rounded_def q k; let g = Dividing.rounded q k in let _ : {ok : unit | r = g} = () in () in
  one v.Pet_spec.small; one v.Pet_spec.large
