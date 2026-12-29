(* The order of the images, of the images of MODIS and of the pairs changes no answer. [m] has the things of [l] in another order when it is empty with [l], and else has the
   first of [l], and without it has the others of [l] in some order. *)
open Bigint
open Frac_spec
open Line_spec
open Asked_spec
open Series_spec
open Cells_spec
open Fits_spec
open Order_laws

(* {1 Lists of fractions in order} *)

let (sorted_median @ total) (l : {l : frac list | all_up l}) (m : {m : frac list | all_up m && in_order l === in_order m}) : {u : unit | middle l === middle m && many l = many m && middle_or_none l === middle_or_none m && (l === []) === (m === [])} =
  order_told l; order_told m; middle_def l; middle_def m; middle_or_none_def l; middle_or_none_def m; many_up l; many_up m
let (put_first @ total) (v : frac) (l : frac list) : {u : unit | in_order (v :: l) === put_in v (in_order l)} = in_order_def (v :: l)

(* {1 Images} *)

let[@def] rec has_shot (s : shot) (m : shot list) : bool @ ghost = ghost_ (match m with [] -> false | v :: r -> v === s || has_shot s r)
let[@def] rec less_shot (s : shot) (m : shot list) : shot list @ ghost = ghost_ (match m with [] -> [] | v :: r -> if v === s then r else v :: less_shot s r)
let[@def] rec shots_order (l : shot list) (m : shot list) : bool @ ghost = ghost_ (match l with [] -> m === [] | s :: r -> has_shot s m && shots_order r (less_shot s m))
let[@def] own_order (w : Window_spec.window) (zeroed : bool) (l : shot list) : frac list = in_order (own_in w zeroed l)
let (own_first @ total) (w : Window_spec.window) (zeroed : bool) (s : shot) (r : shot list) :
    {u : unit | own_order w zeroed (s :: r) === (match shot_value zeroed s with Some v -> if Window_spec.is_in 0Z w s.time then put_in v (own_order w zeroed r) else own_order w zeroed r | None -> own_order w zeroed r) && all_up (own_order w zeroed r)
      && (match shot_value zeroed s with Some v -> is_up v | None -> true)} =
  own_order_def w zeroed (s :: r); own_order_def w zeroed r; own_in_def w zeroed (s :: r); Up_laws.own_up w zeroed r; order_told (own_in w zeroed r); shot_value_def zeroed s; whole_def 0Z;
  match shot_value zeroed s with Some v -> put_first v (own_in w zeroed r); is_up_def v | None -> ()
let rec (own_moved @ total) (w : Window_spec.window) (zeroed : bool) (s : shot) (m : {m : shot list | has_shot s m}) : {u : unit | own_order w zeroed m === own_order w zeroed (s :: less_shot s m)} =
  ghost_ (has_shot_def s m; less_shot_def s m;
  match m with [] -> () | v :: r -> if v === s then () else begin
    own_moved w zeroed s r; let k = less_shot s r in own_first w zeroed v r; own_first w zeroed s (v :: k); own_first w zeroed v k; own_first w zeroed s k; own_first w zeroed v (s :: k);
    match shot_value zeroed s, shot_value zeroed v with Some a, Some b -> put_swap a b (own_order w zeroed k) | _ -> () end); ()
let rec (own_any @ total) (w : Window_spec.window) (zeroed : bool) (l : shot list) (m : {m : shot list | shots_order l m}) : {u : unit | own_order w zeroed l === own_order w zeroed m} =
  ghost_ (shots_order_def l m; match l with [] -> () | s :: r -> own_moved w zeroed s m; let k = less_shot s m in own_any w zeroed r k; own_first w zeroed s r; own_first w zeroed s k); ()
let rec (shot_ranges @ total) (s : shot) (m : {m : shot list | has_shot s m}) : {u : unit | let k = less_shot s m in many_shots m = 1Z + many_shots k && shot_times_in m === (in_ 0Z s.time 10_000_000_000_000Z && shot_times_in k) && bands_in m === (is_band s.near && is_band s.red && bands_in k)} =
  ghost_ (has_shot_def s m; less_shot_def s m; let k = less_shot s m in many_shots_def m; shot_times_in_def m; bands_in_def m; many_shots_def k; shot_times_in_def k; bands_in_def k;
  match m with [] -> () | v :: r -> if v === s then () else shot_ranges s r); ()
let rec (shots_any @ total) (l : shot list) (m : {m : shot list | shots_order l m}) : {u : unit | many_shots l = many_shots m && shot_times_in l === shot_times_in m && bands_in l === bands_in m} =
  ghost_ (shots_order_def l m; many_shots_def l; shot_times_in_def l; bands_in_def l; match l with [] -> () | s :: r -> shot_ranges s m; shots_any r (less_shot s m)); ()

(* {1 Images of MODIS} *)

let[@def] rec has_seen (s : seen) (m : seen list) : bool @ ghost = ghost_ (match m with [] -> false | v :: r -> v === s || has_seen s r)
let[@def] rec less_seen (s : seen) (m : seen list) : seen list @ ghost = ghost_ (match m with [] -> [] | v :: r -> if v === s then r else v :: less_seen s r)
let[@def] rec seens_order (l : seen list) (m : seen list) : bool @ ghost = ghost_ (match l with [] -> m === [] | s :: r -> has_seen s m && seens_order r (less_seen s m))
(* The values, or with [q] the qualities. *)
let[@def] part_of (q : bool) (s : seen) : frac option = match (if q then s.quality else s.green) with Some v -> Some (whole v) | None -> None
let[@def] seen_order (w : Window_spec.window) (q : bool) (l : seen list) : frac list = in_order (if q then qualities_in w l else greens_in w l)
let (seen_first @ total) (w : Window_spec.window) (q : bool) (s : seen) (r : seen list) :
    {u : unit | seen_order w q (s :: r) === (match part_of q s with Some v -> if Window_spec.is_in 0Z w s.taken then put_in v (seen_order w q r) else seen_order w q r | None -> seen_order w q r) && all_up (seen_order w q r)
      && (match part_of q s with Some v -> is_up v | None -> true)} =
  let l = if q then qualities_in w r else greens_in w r in seen_order_def w q (s :: r); seen_order_def w q r; qualities_in_def w (s :: r); greens_in_def w (s :: r); Up_laws.greens_up w r; Up_laws.qualities_up w r; order_told l; part_of_def q s;
  (match (if q then s.quality else s.green) with Some v -> whole_def v | None -> ()); match part_of q s with Some v -> put_first v l; is_up_def v | None -> ()
let rec (seen_moved @ total) (w : Window_spec.window) (q : bool) (s : seen) (m : {m : seen list | has_seen s m}) : {u : unit | seen_order w q m === seen_order w q (s :: less_seen s m)} =
  ghost_ (has_seen_def s m; less_seen_def s m;
  match m with [] -> () | v :: r -> if v === s then () else begin
    seen_moved w q s r; let k = less_seen s r in seen_first w q v r; seen_first w q s (v :: k); seen_first w q v k; seen_first w q s k; seen_first w q v (s :: k);
    match part_of q s, part_of q v with Some a, Some b -> put_swap a b (seen_order w q k) | _ -> () end); ()
let rec (seen_any @ total) (w : Window_spec.window) (q : bool) (l : seen list) (m : {m : seen list | seens_order l m}) : {u : unit | seen_order w q l === seen_order w q m} =
  ghost_ (seens_order_def l m; match l with [] -> () | s :: r -> seen_moved w q s m; let k = less_seen s m in seen_any w q r k; seen_first w q s r; seen_first w q s k); ()
let rec (seen_ranges @ total) (s : seen) (m : {m : seen list | has_seen s m}) : {u : unit | let k = less_seen s m in many_seens m = 1Z + many_seens k && seen_times_in m === (in_ 0Z s.taken 10_000_000_000_000Z && seen_times_in k)
    && greens_in_range m === (in_or_missing (-1_000_000_000Z) s.green 1_000_000_000Z && greens_in_range k) && qualities_in_range m === (in_or_missing 0Z s.quality 3Z && qualities_in_range k)} =
  ghost_ (has_seen_def s m; less_seen_def s m; let k = less_seen s m in many_seens_def m; seen_times_in_def m; greens_in_range_def m; qualities_in_range_def m; many_seens_def k; seen_times_in_def k; greens_in_range_def k; qualities_in_range_def k;
  match m with [] -> () | v :: r -> if v === s then () else seen_ranges s r); ()
let rec (seens_any @ total) (l : seen list) (m : {m : seen list | seens_order l m}) : {u : unit | many_seens l = many_seens m && seen_times_in l === seen_times_in m && greens_in_range l === greens_in_range m && qualities_in_range l === qualities_in_range m} =
  ghost_ (seens_order_def l m; many_seens_def l; seen_times_in_def l; greens_in_range_def l; qualities_in_range_def l; match l with [] -> () | s :: r -> seen_ranges s m; seens_any r (less_seen s m)); ()

(* {1 The answer of a series} *)

let (date_any @ total) (q : series) (shots : {l : shot list | shots_order q.shots l}) (seens : {l : seen list | seens_order q.seens l}) (d : t) : {u : unit | date_of q d === date_of { q with shots; seens } d} =
  let p = { q with shots; seens } in let v = own_window q d in let w = seen_window q d in date_of_def q d; date_of_def p d; own_window_def q d; own_window_def p d; seen_window_def q d; seen_window_def p d;
  own_any v q.zeroed q.shots shots; own_order_def v q.zeroed q.shots; own_order_def v q.zeroed shots; Up_laws.own_up v q.zeroed q.shots; Up_laws.own_up v q.zeroed shots; sorted_median (own_in v q.zeroed q.shots) (own_in v q.zeroed shots);
  seen_any w false q.seens seens; seen_order_def w false q.seens; seen_order_def w false seens; Up_laws.greens_up w q.seens; Up_laws.greens_up w seens; sorted_median (greens_in w q.seens) (greens_in w seens);
  seen_any w true q.seens seens; seen_order_def w true q.seens; seen_order_def w true seens; Up_laws.qualities_up w q.seens; Up_laws.qualities_up w seens; let g = qualities_in w q.seens in let h = qualities_in w seens in sorted_median g h; quality_of_def q.worst g; quality_of_def q.worst h
let rec (dates_any @ total) (q : series) (shots : {l : shot list | shots_order q.shots l}) (seens : {l : seen list | seens_order q.seens l}) (d : t) : {u : unit | dates_from q d === dates_from { q with shots; seens } d} =
  dates_from_def q d; dates_from_def { q with shots; seens } d; if q.last < d || q.step <= 0Z then () else begin date_any q shots seens d; dates_any q shots seens (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (figures_same @ total) (q : series) (p : {p : series | p.series_scale === q.series_scale && p.least = q.least}) (s : sums) (l : date list) : {u : unit | dates_figures q s l === dates_figures p s l} =
  dates_figures_def q s l; dates_figures_def p s l; match l with [] -> () | e :: r -> date_figures_def q s e; date_figures_def p s e; figures_same q p s r
(* Whatever is asked, and also when it is refused. *)
let (series_any_order @ total) (q : series) (shots : {l : shot list | shots_order q.shots l}) (seens : {l : seen list | seens_order q.seens l}) : {u : unit | answer (Series q) === answer (Series { q with shots; seens })} =
  let p = { q with shots; seens } in answer_def (Series q); answer_def (Series p); refusal_of_def (Series q); refusal_of_def (Series p); shots_any q.shots shots; seens_any q.seens seens;
  series_refusal_def q (many_shots q.shots) (many_seens q.seens); series_refusal_def p (many_shots shots) (many_seens seens); figures_def (Series q); figures_def (Series p); dates_any q shots seens q.first;
  let l = dates_from q q.first in series_figures_def q l; series_figures_def p l; figures_same q p (sums_of (pairs_of q.fit_to l)) l

(* {1 The pairs of two columns} *)

let[@def] rec has_cell (s : cell) (m : cell list) : bool @ ghost = ghost_ (match m with [] -> false | v :: r -> v === s || has_cell s r)
let[@def] rec less_cell (s : cell) (m : cell list) : cell list @ ghost = ghost_ (match m with [] -> [] | v :: r -> if v === s then r else v :: less_cell s r)
let[@def] rec cells_order (l : cell list) (m : cell list) : bool @ ghost = ghost_ (match l with [] -> m === [] | s :: r -> has_cell s m && cells_order r (less_cell s m))
(* Two pairs can be counted in either order. *)
let (four_apart @ total) (u_ : t) (a : t) (xs : t) (v : t) (b : t) (ys : t) : {u : unit | (u_ * (a * xs)) * (v * (b * ys)) = a * b * ((u_ * xs) * (v * ys))} = Products.put_first u_ a xs; Products.put_first v b ys; Products.pairs_cross a (u_ * xs) b (v * ys)
let (added @ total) (g : t) (h : t) (p : t) (s : t) : {u : unit | g * (p + h * s) = g * p + g * h * s} = Products.times_sum p (h * s) g; Products.brackets g h s
let (both_added @ total) (g : t) (h : t) (p : t) (q : t) (s : t) (i : {i : t | i = h * q}) (j : {j : t | j = g * p}) (v : {v : t | v = p + h * s}) (w : {w : t | w = q + g * s}) (l : {l : t | l = i + g * v}) (r : {r : t | r = j + h * w}) : {u : unit | l = r} = added g h p s; added h g q s
(* The sums of products of x and y, with c, d the lower numbers of the first pair and a, b those of the second. *)
let (products_meet @ total) (c : t) (d : t) (a : t) (b : t) (u_ : t) (v : t) (w : t) (z : t) (s : t) (xs : t) (ys : t) (xq : {x : t | x = a * xs}) (yq : {y : t | y = b * ys}) (sq : {r : t | r = (w * xs) * (z * ys) + a * b * s})
    (xp : {x : t | x = c * xs}) (yp : {y : t | y = d * ys}) (sp : {r : t | r = (u_ * xs) * (v * ys) + c * d * s}) (l : {l : t | l = (u_ * xq) * (v * yq) + c * d * sq}) (r : {r : t | r = (w * xp) * (z * yp) + a * b * sp}) : {u : unit | l = r} =
  four_apart u_ a xs v b ys; four_apart w c xs z d ys; both_added (c * d) (a * b) ((w * xs) * (z * ys)) ((u_ * xs) * (v * ys)) s ((u_ * xq) * (v * yq)) ((w * xp) * (z * yp)) sq sp l r
let (sums_meet @ total) (c : t) (a : t) (u_ : t) (w : t) (s : t) (xs : t) (xq : {x : t | x = a * xs}) (sq : {r : t | r = w * xs + a * s}) (xp : {x : t | x = c * xs}) (sp : {r : t | r = u_ * xs + c * s})
    (l : {l : t | l = u_ * xq + c * sq}) (r : {r : t | r = w * xp + a * sp}) (m : {m : t | m = c * xq}) (n : {n : t | n = a * xp}) : {u : unit | l = r && m = n} =
  let open_ (x : t) (y : t) (z : t) (v : {v : t | v = y * z}) : {u : unit | x * v = y * (x * z)} = (Products.times_same v (y * z) x; Products.put_first x y z) in
  open_ u_ a xs xq; open_ w c xs xp; open_ c a xs xq; both_added c a (w * xs) (u_ * xs) s (u_ * xq) (w * xp) sq sp l r
let (sums_swap @ total) (p : pair) (q : pair) (s : sums) : {u : unit | with_pair p (with_pair q s) === with_pair q (with_pair p s)} =
  let f = with_pair q s in let g = with_pair p s in let h = with_pair p f in let k = with_pair q g in with_pair_def q s; with_pair_def p s; with_pair_def p f; with_pair_def q g; let c = p.x.low in let d = p.y.low in let a = q.x.low in let b = q.y.low in
  let x = p.x.top in let y = p.y.top in let v = q.x.top in let w = q.y.top in
  products_meet c c a a x x v v s.sxx s.x_low s.x_low f.x_low f.x_low f.sxx g.x_low g.x_low g.sxx h.sxx k.sxx; products_meet c d a b x y v w s.sxy s.x_low s.y_low f.x_low f.y_low f.sxy g.x_low g.y_low g.sxy h.sxy k.sxy;
  products_meet d d b b y y w w s.syy s.y_low s.y_low f.y_low f.y_low f.syy g.y_low g.y_low g.syy h.syy k.syy;
  sums_meet c a x v s.sx s.x_low f.x_low f.sx g.x_low g.sx h.sx k.sx h.x_low k.x_low; sums_meet d b y w s.sy s.y_low f.y_low f.sy g.y_low g.sy h.sy k.sy h.y_low k.y_low
let[@def] pair_in (c : cell) : pair = { x = whole c.actual; y = whole c.predicted }
let[@def] cell_sums (l : cell list) : sums = sums_of (pairs_in l)
let (cell_sums_first @ total) (c : cell) (r : cell list) : {u : unit | cell_sums (c :: r) === with_pair (pair_in c) (cell_sums r)} = cell_sums_def (c :: r); cell_sums_def r; pairs_in_def (c :: r); pair_in_def c; sums_of_def (pairs_in (c :: r))
let rec (sums_moved @ total) (s : cell) (m : {m : cell list | has_cell s m}) : {u : unit | cell_sums m === cell_sums (s :: less_cell s m)} =
  ghost_ (has_cell_def s m; less_cell_def s m;
  match m with [] -> () | v :: r -> if v === s then () else begin
    sums_moved s r; let k = less_cell s r in cell_sums_first v r; cell_sums_first s (v :: k); cell_sums_first v k; cell_sums_first s k; sums_swap (pair_in s) (pair_in v) (cell_sums k) end); ()
let rec (sums_any @ total) (l : cell list) (m : {m : cell list | cells_order l m}) : {u : unit | cell_sums l === cell_sums m} =
  ghost_ (cells_order_def l m; match l with [] -> () | s :: r -> let k = less_cell s m in sums_moved s m; sums_any r k; cell_sums_first s r; cell_sums_first s k); ()
(* The three columns whose median is taken: 0 the errors, 1 all x and 2 all y. *)
let[@def] entry (kind : t) (c : cell) : frac = if kind = 0Z then whole (if c.actual - c.predicted < 0Z then 0Z - (c.actual - c.predicted) else c.actual - c.predicted) else if kind = 1Z then whole c.actual else whole c.predicted
let[@def] column (kind : t) (l : cell list) : frac list = if kind = 0Z then errors l else if kind = 1Z then all_x l else all_y l
let (column_first @ total) (kind : t) (c : cell) (r : cell list) : {u : unit | in_order (column kind (c :: r)) === put_in (entry kind c) (in_order (column kind r)) && all_up (in_order (column kind r)) && is_up (entry kind c) && all_up (column kind r)} =
  let l = c :: r in column_def kind l; column_def kind r; entry_def kind c; errors_def l; all_x_def l; all_y_def l; Up_laws.cells_up r; order_told (column kind r); put_first (entry kind c) (column kind r); let v = entry kind c in is_up_def v;
  whole_def (if c.actual - c.predicted < 0Z then 0Z - (c.actual - c.predicted) else c.actual - c.predicted); whole_def c.actual; whole_def c.predicted
let rec (column_moved @ total) (kind : t) (s : cell) (m : {m : cell list | has_cell s m}) : {u : unit | in_order (column kind m) === in_order (column kind (s :: less_cell s m))} =
  ghost_ (has_cell_def s m; less_cell_def s m;
  match m with [] -> () | v :: r -> if v === s then () else begin
    column_moved kind s r; let k = less_cell s r in column_first kind v r; column_first kind s (v :: k); column_first kind v k; column_first kind s k; column_first kind v (s :: k); put_swap (entry kind s) (entry kind v) (in_order (column kind k)) end); ()
let rec (column_any @ total) (kind : t) (l : cell list) (m : {m : cell list | cells_order l m}) : {u : unit | in_order (column kind l) === in_order (column kind m)} =
  ghost_ (cells_order_def l m; match l with [] -> () | s :: r -> let k = less_cell s m in column_moved kind s m; column_any kind r k; column_first kind s r; column_first kind s k); ()
(* The slopes of one cell with all of [r], and of all two in [l], counted as in cells_laws.ml. *)
let[@def] beside (y : frac) (kind : t) (c : cell) (r : cell list) : t = Cells_laws.out_of y kind c r + Cells_laws.into y kind r c
let[@def] one_slope (y : frac) (kind : t) (c : cell) (d : cell) : t = if c.actual < d.actual then Cells_laws.counts y kind (Cells_laws.rising_slope c d) else if d.actual < c.actual then Cells_laws.counts y kind (Cells_laws.rising_slope d c) else 0Z
let[@def] slope_count (y : frac) (kind : t) (l : cell list) : t = Cells_laws.total y kind (slopes_in l [])
let (beside_first @ total) (y : frac) (kind : t) (c : cell) (d : cell) (r : cell list) : {u : unit | beside y kind c (d :: r) = one_slope y kind c d + beside y kind c r && one_slope y kind c d = one_slope y kind d c} =
  beside_def y kind c (d :: r); beside_def y kind c r; one_slope_def y kind c d; one_slope_def y kind d c; Cells_laws.out_of_def y kind c (d :: r); Cells_laws.into_def y kind (d :: r) c
let (slope_first @ total) (y : frac) (kind : t) (c : cell) (r : cell list) : {u : unit | slope_count y kind (c :: r) = beside y kind c r + slope_count y kind r} =
  let l = c :: r in slope_count_def y kind l; slope_count_def y kind r; beside_def y kind c r; slopes_in_def l []; let a = slopes_with c r [] in Cells_laws.slopes_with_is y kind c r []; Cells_laws.slopes_in_is y kind r a; Cells_laws.slopes_in_is y kind r []; Cells_laws.total_def y kind []
let rec (beside_moved @ total) (y : frac) (kind : t) (c : cell) (s : cell) (m : {m : cell list | has_cell s m}) : {u : unit | beside y kind c m = one_slope y kind c s + beside y kind c (less_cell s m)} =
  ghost_ (has_cell_def s m; less_cell_def s m; match m with [] -> () | v :: r -> beside_first y kind c v r; if v === s then () else begin beside_moved y kind c s r; beside_first y kind c v (less_cell s r) end); ()
let rec (slopes_moved @ total) (y : frac) (kind : t) (s : cell) (m : {m : cell list | has_cell s m}) : {u : unit | slope_count y kind m = slope_count y kind (s :: less_cell s m)} =
  ghost_ (has_cell_def s m; less_cell_def s m;
  match m with [] -> () | v :: r -> if v === s then () else begin
    let k = less_cell s r in slopes_moved y kind s r; slope_first y kind v r; slope_first y kind s k; slope_first y kind s (v :: k); slope_first y kind v k; beside_moved y kind v s r; beside_first y kind s v k end); ()
let rec (beside_any @ total) (y : frac) (kind : t) (c : cell) (l : cell list) (m : {m : cell list | cells_order l m}) : {u : unit | beside y kind c l = beside y kind c m} =
  ghost_ (cells_order_def l m; match l with [] -> () | s :: r -> beside_moved y kind c s m; beside_any y kind c r (less_cell s m); beside_first y kind c s r); ()
let rec (slopes_any @ total) (y : frac) (kind : t) (l : cell list) (m : {m : cell list | cells_order l m}) : {u : unit | slope_count y kind l = slope_count y kind m} =
  ghost_ (cells_order_def l m; match l with [] -> () | s :: r -> let k = less_cell s m in slopes_moved y kind s m; slopes_any y kind r k; beside_any y kind s r k; slope_first y kind s r; slope_first y kind s k); ()
let (middle_slope_any @ total) (l : cell list) (m : {m : cell list | cells_order l m}) : {u : unit | middle (slopes_in l []) === middle (slopes_in m [])} =
  ghost_ (let a = slopes_in l [] in let b = slopes_in m [] in all_up_def []; Up_laws.slopes_up l []; Up_laws.slopes_up m []; many_up a; many_up b; let y = whole 0Z in slope_count_def y 0Z l; slope_count_def y 0Z m; slopes_any y 0Z l m;
  Cells_laws.totals_are y a; Cells_laws.totals_are y b;
  match a with [] -> () | _ :: _ -> Middle_laws.middle_same a b (fun y -> Cells_laws.totals_are y a; Cells_laws.totals_are y b; slope_count_def y 1Z l; slope_count_def y 1Z m; slope_count_def y 2Z l; slope_count_def y 2Z m; slopes_any y 1Z l m; slopes_any y 2Z l m)); ()
let rec (cell_ranges @ total) (s : cell) (m : {m : cell list | has_cell s m}) : {u : unit | let k = less_cell s m in many_cells m = 1Z + many_cells k
    && cells_in m === (in_ (-1_000_000_000_000_000Z) s.actual 1_000_000_000_000_000Z && in_ (-1_000_000_000_000_000Z) s.predicted 1_000_000_000_000_000Z && cells_in k)} =
  ghost_ (has_cell_def s m; less_cell_def s m; let k = less_cell s m in many_cells_def m; cells_in_def m; many_cells_def k; cells_in_def k; match m with [] -> () | v :: r -> if v === s then () else cell_ranges s r); ()
let rec (cells_any @ total) (l : cell list) (m : {m : cell list | cells_order l m}) : {u : unit | many_cells l = many_cells m && cells_in l === cells_in m} =
  ghost_ (cells_order_def l m; many_cells_def l; cells_in_def l; match l with [] -> () | s :: r -> cell_ranges s m; cells_any r (less_cell s m)); ()
let (column_median @ total) (kind : t) (l : cell list) (m : {m : cell list | cells_order l m}) : {u : unit | middle (column kind l) === middle (column kind m)} =
  column_any kind l m; column_def kind l; column_def kind m; Up_laws.cells_up l; Up_laws.cells_up m; sorted_median (column kind l) (column kind m)
let (cells_any_order @ total) (q : cells) (pairs : {l : cell list | cells_order q.pairs l}) : {u : unit | answer (Cells q) === answer (Cells { q with pairs })} =
  let l = q.pairs in let p = { q with pairs } in answer_def (Cells q); answer_def (Cells p); refusal_of_def (Cells q); refusal_of_def (Cells p); cells_any l pairs; cells_refusal_def q (many_cells l); cells_refusal_def p (many_cells pairs); figures_def (Cells q); figures_def (Cells p);
  cells_figures_def q; cells_figures_def p; sums_any l pairs; cell_sums_def l; cell_sums_def pairs; middle_slope_any l pairs; column_median 0Z l pairs; column_median 1Z l pairs; column_median 2Z l pairs;
  column_def 0Z l; column_def 1Z l; column_def 2Z l; column_def 0Z pairs; column_def 1Z pairs; column_def 2Z pairs
