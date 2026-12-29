(* A filled series: the answer of series_spec.ml is right by plain_series.ml, and no other is. *)
open Bigint
open Frac_spec
open Line_spec
open Asked_spec
open Series_spec
open Plain
open Common_plain
open Plain_middle
open Plain_line
open Plain_series
open Near_laws
open Products

(* {1 The values of a date} *)

let rec (own_is @ total) (w : Window_spec.window) (zeroed : bool) (l : shot list) : {u : unit | own_in w zeroed l === indices w.Window_spec.from w.Window_spec.behind zeroed l} =
  own_in_def w zeroed l; indices_def w.Window_spec.from w.Window_spec.behind zeroed l;
  match l with [] -> () | s :: r -> own_is w zeroed r; Common_laws.in_is 0Z w s.time; no_index_def zeroed s; index_of_def s; shot_value_def zeroed s; whole_def 0Z
let rec (greens_are @ total) (w : Window_spec.window) (l : seen list) : {u : unit | greens_in w l === greens w.Window_spec.from w.Window_spec.behind l} =
  greens_in_def w l; greens_def w.Window_spec.from w.Window_spec.behind l; match l with [] -> () | s :: r -> greens_are w r; Common_laws.in_is 0Z w s.taken; (match s.green with Some v -> whole_def v | None -> ())
let rec (qualities_are @ total) (w : Window_spec.window) (l : seen list) : {u : unit | qualities_in w l === grades w.Window_spec.from w.Window_spec.behind l} =
  qualities_in_def w l; grades_def w.Window_spec.from w.Window_spec.behind l; match l with [] -> () | s :: r -> qualities_are w r; Common_laws.in_is 0Z w s.taken; (match s.quality with Some v -> whole_def v | None -> ())
let (middle_told @ total) (l : {l : frac list | Order_laws.all_up l}) : {u : unit | match middle_or_none l with None -> none_in l | Some v -> not (none_in l) && v === centre l && 0Z < v.low} =
  middle_or_none_def l; none_in_def l; match l with [] -> () | _ :: _ -> Middle_laws.centre_is l; Up_laws.middle_up l; Order_laws.is_up_def (middle l)
let (highest_told @ total) (l : {l : frac list | Order_laws.all_up l && not (none_in l)}) : {u : unit | highest_in (in_order l) (many l) === at_place l (size_of l) l && 0Z < (at_place l (size_of l) l).low} =
  none_in_def l; let k = many l in highest_in_def (in_order l) k; Order_laws.many_up l; Middle_laws.counts_are (whole 0Z) l; Middle_laws.at_place_is l k; Order_laws.place_is_rank l k; Order_laws.is_up_def (number (in_order l) k)
(* What both statements say of date [d]. *)
let (date_is @ total) (q : series) (d : t) : {u : unit | let e = date_of q d in let own = own_values q d in let seen = seen_values q d in
    (match e.own with None -> none_in own | Some v -> not (none_in own) && v === centre own && 0Z < v.low) && e.count = size_of own
    && (match e.seen with None -> none_in seen | Some v -> not (none_in seen) && v === centre seen && 0Z < v.low) && e.grade === grade_at q d && 0Z < e.grade.low} =
  let v = own_window q d in let w = seen_window q d in date_of_def q d; own_window_def q d; seen_window_def q d; own_values_def q d; seen_values_def q d; grade_at_def q d;
  own_is v q.zeroed q.shots; greens_are w q.seens; qualities_are w q.seens; Up_laws.own_up v q.zeroed q.shots; Up_laws.greens_up w q.seens; Up_laws.qualities_up w q.seens;
  let l = own_in v q.zeroed q.shots in middle_told l; Middle_laws.counts_are (whole 0Z) l; middle_told (greens_in w q.seens);
  let g = qualities_in w q.seens in quality_of_def q.worst g; whole_def 3Z; none_in_def g; middle_told g; middle_or_none_def g; (match g with [] -> () | _ :: _ -> highest_told g)

(* {1 The line} *)

let rec (pairs_are @ total) (q : series) (d : t) : {u : unit | pairs_of q.fit_to (dates_from q d) === used q d && Least_laws.proper (used q d)} =
  let l = dates_from q d in dates_from_def q d; used_def q d; pairs_of_def q.fit_to l; Least_laws.proper_def (used q d);
  if q.last < d || q.step <= 0Z then () else begin pairs_are q (d + q.step); date_is q d; let e = date_of q d in pair_of_def q.fit_to e; is_pair_def q d; Least_laws.proper_def (used q (d + q.step)) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
(* The line of both statements, and why there is none. *)
let[@def] is_fit (s : sums) (f : fit) : bool @ ghost = ghost_ (
  f.k = s.n && f.xs = s.x_low && f.ys = s.y_low && f.mean_x = s.sx && f.mean_y = s.sy && f.wide = s.n * e_of s && f.high = s.n * f_of s && f.joint = s.n * c_of s
  && 0Z <= s.n && 0Z <= e_of s && 0Z <= f_of s && (e_of s = 0Z || 0Z < s.n) && (f_of s = 0Z || 0Z < s.n) && 0Z < s.x_low && 0Z < s.y_low)
let (fit_told @ total) (l : {l : pair list | Least_laws.proper l}) (least : t) : {u : unit | is_fit (sums_of l) (fit_of l) && because least (sums_of l) = no_line (fit_of l) least} =
  let s = sums_of l in let f = fit_of l in is_fit_def s f; Line_laws.fit_is l; Least_laws.e_up l; Least_laws.pairs_up l; Line_laws.sums_are l; Least_laws.units_up l; because_def least s; no_line_def f least;
  if e_of s = 0Z then () else Quotient_laws.product_up s.n (e_of s)
let (slopes_meet @ total) (n : t) (c : t) (e : t) (xs : t) (ys : t) : {u : unit | c * xs * (n * e * ys) = n * c * xs * (e * ys)} = brackets n e ys; put_first (c * xs) n (e * ys); brackets n (c * xs) (e * ys); brackets n c xs
let (slope_told @ total) (s : sums) (f : {f : fit | is_fit s f && f.wide <> 0Z}) : {u : unit | let v = slope s in let x = steepness f in 0Z < v.low && 0Z < x.low && v.top * x.low = x.top * v.low} =
  is_fit_def s f; slope_def s; steepness_def f; Quotient_laws.product_up (e_of s) s.y_low; Quotient_laws.product_up s.n (e_of s); Quotient_laws.product_up f.wide f.ys;
  slopes_meet s.n (c_of s) (e_of s) s.x_low s.y_low
(* The offset and the way along the line: both forms of the height at [x] are one value. *)
let (shared @ total) (g : t) (p : t) (q : t) : {u : unit | g * (p + q) = g * p + g * q} = times_sum p q g
let (first_part @ total) (n : t) (c : t) (g : t) (xs : t) (xt : t) : {u : unit | (c * xs * xt) * (n * g) = g * (c * (n * xs * xt))} = brackets n xs xt; put_first c n (xs * xt); brackets c xs xt; put_first (c * xs * xt) n g; brackets n (c * xs * xt) g
let (last_part @ total) (c : t) (e : t) (g : t) (sx : t) (sy : t) (xl : t) : {u : unit | (sy * e - c * sx) * (g * xl) = g * (sy * e * xl - c * sx * xl)} = put_first (sy * e - c * sx) g xl; times_less (sy * e) (c * sx) xl
let (first_form @ total) (n : t) (c : t) (e : t) (sx : t) (sy : t) (xs : t) (ys : t) (xt : t) (xl : t) : {u : unit |
    (c * xs * xt) * (n * (e * ys)) + (sy * e - c * sx) * (e * ys * xl) = e * ys * (c * (n * xs * xt) + (sy * e * xl - c * sx * xl))} =
  first_part n c (e * ys) xs xt; last_part c e (e * ys) sx sy xl; shared (e * ys) (c * (n * xs * xt)) (sy * e * xl - c * sx * xl)
let (second_form @ total) (n : t) (c : t) (e : t) (sx : t) (sy : t) (xs : t) (xt : t) (xl : t) : {u : unit |
    sy * (n * e) * xl + n * c * (n * xs * xt - sx * xl) = n * (c * (n * xs * xt) + (sy * e * xl - c * sx * xl))} =
  times_less (n * xs * xt) (sx * xl) (n * c); brackets n c (n * xs * xt); brackets c sx xl; brackets n c (sx * xl); put_first sy n e; brackets n (sy * e) xl; times_less (sy * e * xl) (c * sx * xl) n;
  shared n (c * (n * xs * xt)) (sy * e * xl - c * sx * xl)
let (forms_meet @ total) (n : t) (e : t) (ys : t) (xl : t) (m : t) (w : {w : t | w = n * e}) (d : {d : t | d = n * ys * w * xl}) (v : {v : t | v = e * ys * xl * (n * (e * ys))}) : {u : unit | e * ys * m * d = n * m * v} =
  let g = e * ys in let k = g * xl in times_same w (n * e) (n * ys); pairs_cross n ys n e; times_same (n * ys * w) (n * n * g) xl; brackets (n * n) g xl; times_same d (n * n * k) (g * m); times_same v (n * g * k) (n * m);
  pairs_cross g m (n * n) k; pairs_cross n m (n * g) k; brackets n n g; times_same (n * (n * g)) (n * n * g) (m * k)
let (put_for @ total) (p : t) (q : t) (d : t) (v : {v : t | p * d = q * v}) (a : {a : t | a = p}) (b : {b : t | b = q}) : {u : unit | a * d = b * v} = times_same a p d; times_same b q v
let (heights_meet @ total) (n : t) (c : t) (e : t) (sx : t) (sy : t) (xs : t) (ys : t) (xt : t) (xl : t) (w : {w : t | w = n * e}) (j : {j : t | j = n * c})
    (vt : {vt : t | vt = (c * xs * xt) * (n * (e * ys)) + (sy * e - c * sx) * (e * ys * xl)}) (vl : {vl : t | vl = e * ys * xl * (n * (e * ys))})
    (yt : {yt : t | yt = sy * w * xl + j * (n * xs * xt - sx * xl)}) (yl : {yl : t | yl = n * ys * w * xl}) : {u : unit | vt * yl = yt * vl} =
  first_form n c e sx sy xs ys xt xl; second_form n c e sx sy xs xt xl; times_same w (n * e) sy; times_same (sy * w) (sy * (n * e)) xl; times_same j (n * c) (n * xs * xt - sx * xl); let m = c * (n * xs * xt) + (sy * e * xl - c * sx * xl) in forms_meet n e ys xl m w yl vl; put_for (e * ys * m) (n * m) yl vl vt yt
let (height_told @ total) (s : sums) (f : {f : fit | is_fit s f && f.wide <> 0Z}) (x : {x : frac | 0Z < x.low}) : {u : unit | let v = on_line s x in let y = height f x in 0Z < v.low && 0Z < y.low && v.top * y.low = y.top * v.low} =
  is_fit_def s f; let n = s.n in let e = e_of s in slope_def s; offset_def s; on_line_def s x; let p = product_of (slope s) x in product_of_def (slope s) x; sum_of_def p (offset s); height_def f x;
  Quotient_laws.product_up e s.y_low; Quotient_laws.product_up (e * s.y_low) x.low; Quotient_laws.product_up n (e * s.y_low); Quotient_laws.product_up p.low (offset s).low;
  Quotient_laws.product_up n s.y_low; Quotient_laws.product_up (n * s.y_low) f.wide; Quotient_laws.product_up (n * s.y_low * f.wide) x.low; 
  let v = on_line s x in let y = height f x in heights_meet n (c_of s) e s.sx s.sy s.x_low s.y_low x.top x.low f.wide f.joint v.top v.low y.top y.low
let (offsets_meet @ total) (n : t) (c : t) (e : t) (sx : t) (sy : t) : {u : unit | sy * (n * e) + n * c * (0Z - sx) = n * (sy * e - c * sx)} = put_first sy n e; brackets n c sx; times_less (sy * e) (c * sx) n; times_less 0Z sx (n * c)
let (offset_lows @ total) (n : t) (e : t) (ys : t) (z : t) : {u : unit | z * (n * ys * (n * e)) = n * z * (n * (e * ys))} = pairs_cross n ys n e; brackets n n (e * ys); put_first z n (n * (e * ys)); brackets n z (n * (e * ys))
let (offset_told @ total) (s : sums) (f : {f : fit | is_fit s f && f.wide <> 0Z}) : {u : unit | let v = offset s in let y = height f { top = 0Z; low = 1Z } in 0Z < v.low && 0Z < y.low && v.top * y.low = y.top * v.low} =
  is_fit_def s f; let n = s.n in let e = e_of s in offset_def s; height_def f { top = 0Z; low = 1Z }; Quotient_laws.product_up e s.y_low; Quotient_laws.product_up n (e * s.y_low); Quotient_laws.product_up n s.y_low; Quotient_laws.product_up (n * s.y_low) f.wide;
  offsets_meet n (c_of s) e s.sx s.sy; offset_lows n e s.y_low (s.sy * e - c_of s * s.sx)
let (square_told @ total) (s : sums) (f : {f : fit | is_fit s f && f.wide <> 0Z && f.high <> 0Z}) : {u : unit | let v = square s in let x = closeness f in 0Z < v.low && 0Z < x.low && v.top * x.low = x.top * v.low} =
  is_fit_def s f; let n = s.n in let e = e_of s in let h = f_of s in square_def s; closeness_def f; Quotient_laws.product_up e h; Quotient_laws.product_up n e; Quotient_laws.product_up n h; Quotient_laws.product_up f.wide f.high;
  let c = c_of s in pairs_cross n e n h; pairs_cross n c n c; put_first (c * c) (n * n) (e * h); brackets (n * n) (c * c) (e * h)

(* {1 The answer is right} *)

let (mark_is @ total) (g : {g : frac | 0Z < g.low}) : {u : unit | mark g = mark_for g} = mark_def g; mark_for_def g
let (four_are @ total) (a : t option) (b : t option) (c : t option) (d : t option) (l : t option list) : {u : unit | four [ a; b; c; d ] l === a :: b :: c :: d :: l} =
  four_def [ a; b; c; d ] l; four_def [ b; c; d ] l; four_def [ c; d ] l; four_def [ d ] l; four_def [] l
(* What a series that is not refused has. *)
let (date_told @ total) (q : {q : series | 0Z < q.series_scale.b}) (s : sums) (f : {f : fit | is_fit s f && because q.least s = no_line f q.least}) (d : t) :
    {u : unit | match date_figures q s (date_of q d) with [ v; way; mark; count ] -> says_date q f d v way mark count | _ -> false} =
  let e = date_of q d in date_is q d; date_figures_def q s e; no_line_def f q.least;
  match date_figures q s e with
  | [ v; way; m; count ] ->
    says_date_def q f d v way m count; is_that way 0Z; is_that way 1Z; is_that way 2Z; is_that way 3Z; is_that m 10Z; is_that count 0Z; gone_is v; gone_is m; is_that count (size_of (own_values q d)); is_that m (mark_for (grade_at q d));
    (match e.own with
      | Some x -> near_told x x q.series_scale
      | None -> (match e.seen with None -> () | Some x -> if because q.least s <> 0Z then () else begin height_told s f x; mark_is e.grade; near_told (on_line s x) (height f x) q.series_scale end))
  | _ -> ()
let rec (dates_told @ total) (q : {q : series | 0Z < q.series_scale.b}) (s : sums) (f : {f : fit | is_fit s f && because q.least s = no_line f q.least}) (d : t) : {u : unit | says_dates q f d (dates_figures q s (dates_from q d))} =
  let l = dates_from q d in let a = dates_figures q s l in dates_from_def q d; dates_figures_def q s l; says_dates_def q f d a;
  if q.last < d || q.step <= 0Z then () else begin
    dates_told q s f (d + q.step); date_told q s f d; date_figures_def q s (date_of q d);
    match date_figures q s (date_of q d) with [ v; way; m; count ] -> four_are v way m count (dates_figures q s (dates_from q (d + q.step))) | _ -> () end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (sign_is @ total) (s : sums) (f : {f : fit | is_fit s f && f.wide <> 0Z}) : {u : unit | sign_of (c_of s) = (if 0Z < f.joint then 1Z else if f.joint < 0Z then -1Z else 0Z)} =
  is_fit_def s f; let c = c_of s in sign_of_def c; if 0Z < c then Quotient_laws.product_up s.n c else if c < 0Z then begin Quotient_laws.product_up s.n (0Z - c); let _ : {u : unit | s.n * (0Z - c) = 0Z - s.n * c} = () in () end else ()
let (series_told @ total) (q : {q : series | 0Z < q.series_scale.b}) : {u : unit | says_series q (Some 0Z :: series_figures q (dates_from q q.first))} =
  let l = dates_from q q.first in let s = sums_of (pairs_of q.fit_to l) in let f = fit_of (used q q.first) in pairs_are q q.first; fit_told (used q q.first) q.least; is_fit_def s f; no_line_def f q.least;
  let a = series_figures q l in series_figures_def q l; says_series_def q (Some 0Z :: a); line_figures_def q.least s; let rest = dates_figures q s l in dates_told q s f q.first;
  match line_figures q.least s with
  | [ n; why; sign; sq ] ->
    four_are n why sign sq rest; is_that n f.k; is_that why (no_line f q.least); gone_is sign; gone_is sq;
    if no_line f q.least <> 0Z then () else begin
      sign_is s f; is_that sign (sign_of (c_of s)); (if f_of s = 0Z then () else begin Quotient_laws.product_up s.n (f_of s); square_told s f; near_told (square s) (closeness f) { a = 1_000_000Z; b = 1Z } end) end
  | _ -> ()

(* {1 No other answer} *)

let (that_one @ total) (w : t) (v : {v : t option | is_ v w}) (x : {x : t option | is_ x w}) : {u : unit | v === x} = is_that v w; is_that x w
let (date_one @ total) (q : {q : series | 0Z < q.series_scale.b}) (s : sums) (f : {f : fit | is_fit s f && because q.least s = no_line f q.least}) (d : t) (v : t option) (way : t option) (m : t option) (count : {c : t option | says_date q f d v way m c})
    (v' : t option) (way' : t option) (m' : t option) (count' : {c : t option | says_date q f d v' way' m' c}) : {u : unit | v === v' && way === way' && m === m' && count === count'} =
  date_is q d; says_date_def q f d v way m count; says_date_def q f d v' way' m' count'; no_line_def f q.least; gone_is v; gone_is v'; gone_is m; gone_is m';
  if not (none_in (own_values q d)) then begin near_one (centre (own_values q d)) q.series_scale v v'; that_one 0Z way way'; that_one 10Z m m'; that_one (size_of (own_values q d)) count count' end
  else begin
    that_one 0Z count count';
    if none_in (seen_values q d) then that_one 2Z way way' else if no_line f q.least <> 0Z then that_one 3Z way way'
    else begin let x = centre (seen_values q d) in height_told s f x; near_one (height f x) q.series_scale v v'; that_one 1Z way way'; that_one (mark_for (grade_at q d)) m m' end end
let rec (dates_one @ total) (q : {q : series | 0Z < q.series_scale.b}) (s : sums) (f : {f : fit | is_fit s f && because q.least s = no_line f q.least}) (d : t) (a : {a : t option list | says_dates q f d a})
    (b : {b : t option list | says_dates q f d b}) : {u : unit | a === b} =
  says_dates_def q f d a; says_dates_def q f d b;
  if q.step <= 0Z || q.last < d then () else match a, b with v :: w :: m :: c :: r, v' :: w' :: m' :: c' :: r' -> date_one q s f d v w m c v' w' m' c'; dates_one q s f (d + q.step) r r' | _ -> ()
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (series_one @ total) (q : {q : series | 0Z < q.series_scale.b}) (a : {a : t option list | gives a 0Z 0Z && says_series q a}) (b : {b : t option list | gives b 0Z 0Z && says_series q b}) : {u : unit | a === b} =
  let s = sums_of (used q q.first) in let f = fit_of (used q q.first) in pairs_are q q.first; fit_told (used q q.first) q.least; is_fit_def s f; no_line_def f q.least;
  says_series_def q a; says_series_def q b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z;
  match a, b with
  | _ :: n :: why :: sign :: sq :: r, _ :: n' :: why' :: sign' :: sq' :: r' ->
    that_one f.k n n'; that_one (no_line f q.least) why why'; gone_is sign; gone_is sign'; gone_is sq; gone_is sq'; dates_one q s f q.first r r';
    if no_line f q.least <> 0Z then () else begin
      that_one (if 0Z < f.joint then 1Z else if f.joint < 0Z then -1Z else 0Z) sign sign'; if f.high = 0Z then () else begin square_told s f; near_one (closeness f) { a = 1_000_000Z; b = 1Z } sq sq' end end
  | _ -> ()
