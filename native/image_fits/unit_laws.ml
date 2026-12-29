(* The unit of MODIS changes no answer: with all its values times [k], for a whole [k] above 0, each date gets the same value, way, mark and number, and the series the same four. *)
open Bigint
open Frac_spec
open Line_spec
open Asked_spec
open Series_spec
open Order_laws
open Products

(* {1 Fractions times k} *)

let[@def] grown (k : t) (x : frac) : frac = { top = k * x.top; low = x.low }
let[@def] rec all_grown (k : t) (l : frac list) : frac list = match l with [] -> [] | v :: r -> grown k v :: all_grown k r
let (order_same @ total) (k : {k : t | 0Z < k}) (x : frac) (y : frac) : {u : unit | before (grown k x) (grown k y) === before x y} =
  grown_def k x; grown_def k y; before_def x y; before_def (grown k x) (grown k y); let u_ = x.top * y.low in let v = y.top * x.low in brackets k x.top y.low; brackets k y.top x.low;
  Quotient_laws.order_kept u_ v k; Quotient_laws.order_kept v u_ k
let rec (put_grown @ total) (k : {k : t | 0Z < k}) (v : frac) (l : frac list) : {u : unit | put_in (grown k v) (all_grown k l) === all_grown k (put_in v l)} =
  put_in_def v l; all_grown_def k l; put_in_def (grown k v) (all_grown k l); all_grown_def k (put_in v l); all_grown_def k []; match l with [] -> () | w :: r -> order_same k w v; put_grown k v r; all_grown_def k (v :: l)
let rec (order_grown @ total) (k : {k : t | 0Z < k}) (l : frac list) : {u : unit | in_order (all_grown k l) === all_grown k (in_order l) && many (all_grown k l) = many l} =
  in_order_def l; all_grown_def k l; in_order_def (all_grown k l); all_grown_def k []; many_def l; many_def (all_grown k l); match l with [] -> () | v :: r -> order_grown k r; put_grown k v (in_order r)
let rec (number_grown @ total) (k : t) (l : frac list) (j : t) : {u : unit | number (all_grown k l) j === grown k (number l j)} = number_def l j; all_grown_def k l; number_def (all_grown k l) j; grown_def k { top = 0Z; low = 1Z }; match l with [] -> () | _ :: r -> number_grown k r (j - 1Z)
let (one_factor @ total) (k : t) (a : t) (b : t) (c : t) (d : t) : {u : unit | k * a * b + k * c * d = k * (a * b + c * d)} = brackets k a b; brackets k c d; times_sum (a * b) (c * d) k
let (tops_grown @ total) (k : t) (a : t) (b : t) (c : t) (d : t) (a' : {v : t | v = k * a}) (b' : {v : t | v = b}) (c' : {v : t | v = k * c}) (d' : {v : t | v = d}) : {u : unit | a' * b' + c' * d' = k * (a * b + c * d)} =
  one_factor k a b c d; both_same a' (k * a) b' b; both_same c' (k * c) d' d
let (mean_grown @ total) (k : t) (x : frac) (y : frac) : {u : unit | mean_of (grown k x) (grown k y) === grown k (mean_of x y)} =
  mean_of_def x y; mean_of_def (grown k x) (grown k y); grown_def k x; grown_def k y; grown_def k (mean_of x y); 
  let v = grown k x in let w = grown k y in tops_grown k x.top y.low y.top x.low v.top w.low w.top v.low; both_same v.low x.low w.low y.low
let (middle_grown @ total) (k : {k : t | 0Z < k}) (l : frac list) : {u : unit | middle (all_grown k l) === grown k (middle l)} =
  let m = all_grown k l in let n = many l in let s = in_order l in order_grown k l; middle_def l; middle_def m; middle_in_def s n; middle_in_def (all_grown k s) n; let h = n / 2Z in number_grown k s h; number_grown k s (h + 1Z);
  mean_grown k (number s h) (number s (h + 1Z))

(* {1 The images of MODIS} *)

let[@def] times_k (k : t) (v : t option) : t option = match v with None -> None | Some v -> Some (k * v)
let[@def] rec all_times (k : t) (l : seen list) : seen list = match l with [] -> [] | s :: r -> { s with green = times_k k s.green } :: all_times k r
let[@def] grown_or_none (k : t) (v : frac option) : frac option = match v with None -> None | Some v -> Some (grown k v)
let rec (greens_grown @ total) (k : t) (w : Window_spec.window) (l : seen list) : {u : unit | greens_in w (all_times k l) === all_grown k (greens_in w l) && qualities_in w (all_times k l) === qualities_in w l} =
  let m = all_times k l in all_times_def k l; greens_in_def w l; greens_in_def w m; qualities_in_def w l; qualities_in_def w m; all_grown_def k []; all_grown_def k (greens_in w l);
  match l with [] -> () | s :: r -> greens_grown k w r; times_k_def k s.green; (match s.green with Some v -> whole_def v; whole_def (k * v); grown_def k (whole v) | None -> ())
let (none_grown @ total) (k : {k : t | 0Z < k}) (l : frac list) : {u : unit | middle_or_none (all_grown k l) === grown_or_none k (middle_or_none l)} =
  all_grown_def k l; middle_or_none_def l; middle_or_none_def (all_grown k l); grown_or_none_def k (middle_or_none l); match l with [] -> () | _ :: _ -> middle_grown k l
let[@def] date_grown (k : t) (e : date) : date = { e with seen = grown_or_none k e.seen }
let[@def] rec dates_grown (k : t) (l : date list) : date list = match l with [] -> [] | e :: r -> date_grown k e :: dates_grown k r
let rec (dates_are @ total) (k : {k : t | 0Z < k}) (q : series) (d : t) : {u : unit | dates_from { q with seens = all_times k q.seens } d === dates_grown k (dates_from q d)} =
  let p = { q with seens = all_times k q.seens } in dates_from_def q d; dates_from_def p d; dates_grown_def k (dates_from q d);
  if q.last < d || q.step <= 0Z then () else begin
    dates_are k q (d + q.step); date_of_def q d; date_of_def p d; own_window_def q d; own_window_def p d; seen_window_def q d; seen_window_def p d; let w = seen_window q d in greens_grown k w q.seens; none_grown k (greens_in w q.seens); date_grown_def k (date_of q d) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]

(* {1 The line} *)

let[@def] rec pairs_grown (k : t) (l : pair list) : pair list = match l with [] -> [] | p :: r -> { x = grown k p.x; y = p.y } :: pairs_grown k r
let rec (pairs_are @ total) (k : t) (fit_to : t) (l : date list) : {u : unit | pairs_of fit_to (dates_grown k l) === pairs_grown k (pairs_of fit_to l)} =
  dates_grown_def k l; pairs_of_def fit_to l; pairs_of_def fit_to (dates_grown k l); pairs_grown_def k []; pairs_grown_def k (pairs_of fit_to l);
  match l with [] -> () | e :: r -> pairs_are k fit_to r; date_grown_def k e; grown_or_none_def k e.seen; pair_of_def fit_to e; pair_of_def fit_to (date_grown k e)
let (one_grown @ total) (k : t) (c : t) (xt : t) (yt : t) (xs : t) (ys : t) (s : t) (d : t) (r : {r : t | r = k * s}) (a : {a : t | a = (k * xt * xs) * (yt * ys) + c * d * r}) (b : {b : t | b = (xt * xs) * (yt * ys) + c * d * s}) : {u : unit | a = k * b} =
  brackets k xt xs; brackets k (xt * xs) (yt * ys); put_first (c * d) k s; times_same r (k * s) (c * d); times_sum ((xt * xs) * (yt * ys)) (c * d * s) k
let (sum_grown @ total) (k : t) (c : t) (xt : t) (xs : t) (s : t) (r : {r : t | r = k * s}) (a : {a : t | a = k * xt * xs + c * r}) (b : {b : t | b = xt * xs + c * s}) : {u : unit | a = k * b} = brackets k xt xs; put_first c k s; times_same r (k * s) c; times_sum (xt * xs) (c * s) k
let (two_grown @ total) (k : t) (c : t) (xt : t) (xs : t) (s : t) (r : {r : t | r = k * k * s}) (a : {a : t | a = (k * xt * xs) * (k * xt * xs) + c * c * r}) (b : {b : t | b = (xt * xs) * (xt * xs) + c * c * s}) : {u : unit | a = k * k * b} =
  let x = xt * xs in brackets k xt xs; pairs_cross k x k x; put_first (c * c) (k * k) s; times_same r (k * k * s) (c * c); times_sum (x * x) (c * c * s) (k * k)
(* One more pair in front: what the unit of x leaves as it is, and what it changes. *)
let (more_same @ total) (k : t) (p : pair) (s : sums) (g : {g : sums | g.n = s.n && g.x_low = s.x_low && g.y_low = s.y_low && g.sy = s.sy && g.syy = s.syy}) : {u : unit | let q = with_pair p s in let r = with_pair { x = grown k p.x; y = p.y } g in
    r.n = q.n && r.x_low = q.x_low && r.y_low = q.y_low && r.sy = q.sy && r.syy = q.syy} =
  let v = { x = grown k p.x; y = p.y } in with_pair_def p s; with_pair_def v g; grown_def k p.x; let d = p.y.low in let y = p.y.top * s.y_low in
  times_same g.x_low s.x_low p.x.low; times_same g.y_low s.y_low d; times_same g.y_low s.y_low p.y.top; times_same g.sy s.sy d; times_same g.syy s.syy (d * d); both_same (p.y.top * g.y_low) y (p.y.top * g.y_low) y
let (more_grown @ total) (k : t) (p : pair) (s : sums) (g : {g : sums | g.x_low = s.x_low && g.y_low = s.y_low && g.sx = k * s.sx && g.sxx = k * k * s.sxx && g.sxy = k * s.sxy}) : {u : unit | let q = with_pair p s in let r = with_pair { x = grown k p.x; y = p.y } g in
    r.sx = k * q.sx && r.sxx = k * k * q.sxx && r.sxy = k * q.sxy} =
  let v = { x = grown k p.x; y = p.y } in let sq = with_pair p s in let gq = with_pair v g in with_pair_def p s; with_pair_def v g; grown_def k p.x;
  let x = k * p.x.top * s.x_low in let gx = v.x.top * g.x_low in both_same v.x.top (k * p.x.top) g.x_low s.x_low; both_same g.y_low s.y_low p.y.top p.y.top; both_same gx x gx x; both_same gx x (p.y.top * g.y_low) (p.y.top * s.y_low);
  let c = p.x.low in both_same v.x.low c g.sx g.sx; both_same v.x.low c v.y.low p.y.low; both_same v.x.low c v.x.low c; times_same (v.x.low * v.y.low) (c * p.y.low) g.sxy; times_same (v.x.low * v.x.low) (c * c) g.sxx;
  one_grown k p.x.low p.x.top p.y.top s.x_low s.y_low s.sxy p.y.low g.sxy gq.sxy sq.sxy; sum_grown k p.x.low p.x.top s.x_low s.sx g.sx gq.sx sq.sx; two_grown k p.x.low p.x.top s.x_low s.sxx g.sxx gq.sxx sq.sxx
let rec (sums_grown @ total) (k : t) (l : pair list) : {u : unit | let s = sums_of l in let r = sums_of (pairs_grown k l) in
    r.n = s.n && r.x_low = s.x_low && r.y_low = s.y_low && r.sx = k * s.sx && r.sy = s.sy && r.sxx = k * k * s.sxx && r.sxy = k * s.sxy && r.syy = s.syy} =
  pairs_grown_def k l; sums_of_def l; sums_of_def (pairs_grown k l);
  match l with
  | [] -> no_sums_def (); times_none k 0Z; times_none (k * k) 0Z
  | p :: r -> sums_grown k r; let s = sums_of r in let g = sums_of (pairs_grown k r) in more_same k p s g; more_grown k p s g
let[@def] is_grown (k : t) (s : sums) (r : sums) : bool @ ghost = ghost_ (r.n = s.n && r.x_low = s.x_low && r.y_low = s.y_low && r.sx = k * s.sx && r.sy = s.sy && e_of r = k * k * e_of s && c_of r = k * c_of s && f_of r = f_of s)
let (line_grown @ total) (k : t) (l : pair list) : {u : unit | is_grown k (sums_of l) (sums_of (pairs_grown k l))} =
  let s = sums_of l in let r = sums_of (pairs_grown k l) in sums_grown k l; is_grown_def k s r; e_of_def s; e_of_def r; c_of_def s; c_of_def r; f_of_def s; f_of_def r;
  put_first s.n (k * k) s.sxx; pairs_cross k s.sx k s.sx; put_first s.n k s.sxy; brackets k s.sx s.sy; times_less (s.n * s.sxx) (s.sx * s.sx) (k * k); times_less (s.n * s.sxy) (s.sx * s.sy) k

(* {1 The answer} *)

let (rounded_same @ total) (v : {v : frac | 0Z < v.low}) (w : {w : frac | 0Z < w.low && v.top * w.low = w.top * v.low}) (s : {s : scale | 0Z < s.b}) : {u : unit | rounded v s = rounded w s} =
  Near_laws.near_told v w s; Near_laws.near_told w w s; Near_laws.near_one w s (Some (rounded v s)) (Some (rounded w s))
let (factor_out @ total) (g : t) (x : t) (y : t) : {u : unit | (g * x) * y = x * (g * y)} = put_first x g y; brackets g x y
let (both_scaled @ total) (g : t) (x : t) (y : t) (v : {v : t | v = g * x}) (w : {w : t | w = g * y}) : {u : unit | v * w = g * g * (x * y)} = both_same v (g * x) w (g * y); pairs_cross g x g y
let (fourth @ total) (k : t) (c : t) (xs : t) (xt : t) (n : t) (e : t) (ys : t) (z : t) (xl : t) (st : {st : t | st = k * c * xs}) (sl : {sl : t | sl = k * k * e * ys}) (ot : {ot : t | ot = k * k * z}) (ol : {ol : t | ol = n * (k * k * e * ys)}) : {u : unit | let g = k * k * (k * k) in
    st * (k * xt) * ol + ot * (sl * xl) = g * ((c * xs * xt) * (n * (e * ys)) + z * (e * ys * xl)) && sl * xl * ol = g * (e * ys * xl * (n * (e * ys)))} =
  let g = k * k in let p = c * xs * xt in let h = e * ys in
  brackets k c xs; times_same st (k * (c * xs)) (k * xt); pairs_cross k (c * xs) k xt; brackets g e ys; put_first n g h; times_same (g * e * ys) (g * h) n; times_same sl (g * h) xl; brackets g h xl;
  both_scaled g p (n * h) (st * (k * xt)) ol; both_scaled g z (h * xl) ot (sl * xl); both_scaled g (h * xl) (n * h) (sl * xl) ol; times_sum (p * (n * h)) (z * (h * xl)) (g * g)
(* The parts of the value on the line, without the fractions between. *)
let (on_line_parts @ total) (s : sums) (x : frac) : {u : unit | let v = on_line s x in v.top = (c_of s * s.x_low * x.top) * (s.n * (e_of s * s.y_low)) + (s.sy * e_of s - c_of s * s.sx) * (e_of s * s.y_low * x.low) && v.low = e_of s * s.y_low * x.low * (s.n * (e_of s * s.y_low))} =
  let a = slope s in let b = offset s in let p = product_of a x in slope_def s; offset_def s; product_of_def a x; times_same a.top (c_of s * s.x_low) x.top; times_same a.low (e_of s * s.y_low) x.low;
  on_line_def s x; sum_of_def p b; both_same p.top (c_of s * s.x_low * x.top) b.low (s.n * (e_of s * s.y_low)); both_same b.top (s.sy * e_of s - c_of s * s.sx) p.low (e_of s * s.y_low * x.low);
  both_same p.low (e_of s * s.y_low * x.low) b.low (s.n * (e_of s * s.y_low))
let (top_scaled @ total) (k : t) (e : t) (c : t) (sx : t) (sy : t) (e' : {v : t | v = k * k * e}) (c' : {v : t | v = k * c}) (sx' : {v : t | v = k * sx}) (sy' : {v : t | v = sy}) : {u : unit | sy' * e' - c' * sx' = k * k * (sy * e - c * sx)} =
  both_same sy' sy e' (k * k * e); put_first sy (k * k) e; both_scaled k c sx c' sx'; times_less (sy * e) (c * sx) (k * k)
let (filled_same @ total) (k : {k : t | 0Z < k}) (s : {s : sums | 0Z < s.n && 0Z < e_of s && 0Z < s.y_low}) (r : {r : sums | is_grown k s r}) (x : {x : frac | 0Z < x.low}) (z : {z : scale | 0Z < z.b}) : {u : unit | rounded (on_line r (grown k x)) z = rounded (on_line s x) z} =
  is_grown_def k s r; let y = grown k x in grown_def k x; let e = e_of s in let c = c_of s in let zt = s.sy * e - c * s.sx in
  top_scaled k e c s.sx s.sy (e_of r) (c_of r) r.sx r.sy; on_line_parts s x; on_line_parts r y; let v = on_line s x in let w = on_line r y in
  let st = c_of r * r.x_low in let sl = e_of r * r.y_low in let ot = r.sy * e_of r - c_of r * r.sx in let ol = r.n * (e_of r * r.y_low) in
  fourth k c s.x_low x.top s.n e s.y_low zt x.low st sl ot ol; let g = k * k * (k * k) in let _ : {u : unit | w.top = g * v.top && w.low = g * v.low} = () in
  Quotient_laws.product_up k k; Quotient_laws.product_up (k * k) (k * k); Quotient_laws.product_up e s.y_low; Quotient_laws.product_up (e * s.y_low) x.low; Quotient_laws.product_up s.n (e * s.y_low); Quotient_laws.product_up (e * s.y_low * x.low) (s.n * (e * s.y_low));
  Quotient_laws.product_up g v.low; factor_out g v.top v.low; rounded_same w v z
let (square_same @ total) (k : {k : t | 0Z < k}) (s : {s : sums | 0Z < e_of s && 0Z < f_of s}) (r : {r : sums | is_grown k s r}) (z : {z : scale | 0Z < z.b}) : {u : unit | rounded (square r) z = rounded (square s) z} =
  is_grown_def k s r; square_def s; square_def r; let c = ghost_ (c_of s) in let e = e_of s in let f = f_of s in Quotient_laws.product_up k k; Quotient_laws.product_up e f; let v = square s in let w = square r in
  let _ : {u : unit | (k * c) * (k * c) = k * k * (c * c) && k * k * e * f = k * k * (e * f)} = () in Quotient_laws.product_up (k * k) v.low; factor_out (k * k) v.top v.low; rounded_same w v z
let (signs_kept @ total) (k : {k : t | 0Z < k}) (s : sums) (r : {r : sums | is_grown k s r}) (least : t) : {u : unit | because least r = because least s && sign_of (c_of r) = sign_of (c_of s)} =
  is_grown_def k s r; because_def least s; because_def least r; sign_of_def (c_of s); sign_of_def (c_of r); Quotient_laws.product_up k k; let e = e_of s in let c = c_of s in
  (if 0Z < e then Quotient_laws.product_up (k * k) e else if e < 0Z then begin Quotient_laws.product_up (k * k) (0Z - e); let _ : {u : unit | k * k * (0Z - e) = 0Z - k * k * e} = () in () end else ());
  if 0Z < c then Quotient_laws.product_up k c else if c < 0Z then begin Quotient_laws.product_up k (0Z - c); let _ : {u : unit | k * (0Z - c) = 0Z - k * c} = () in () end else ()
let[@def] rec seen_up (l : date list) : bool = match l with [] -> true | e :: r -> (match e.seen with Some x -> 0Z < x.low | None -> true) && seen_up r
let rec (dates_up @ total) (q : series) (d : t) : {u : unit | seen_up (dates_from q d)} =
  dates_from_def q d; seen_up_def (dates_from q d); if q.last < d || q.step <= 0Z then () else begin dates_up q (d + q.step); Series_laws.date_is q d end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (figures_grown @ total) (k : {k : t | 0Z < k}) (q : {q : series | 0Z < q.series_scale.b}) (p : {p : series | p.series_scale === q.series_scale && p.least = q.least})
    (s : {s : sums | 0Z < s.y_low && 0Z <= e_of s && (e_of s = 0Z || 0Z < s.n)}) (r : {r : sums | is_grown k s r}) (l : {l : date list | seen_up l}) : {u : unit | dates_figures p r (dates_grown k l) === dates_figures q s l} =
  dates_figures_def q s l; dates_grown_def k l; dates_figures_def p r (dates_grown k l); seen_up_def l;
  match l with
  | [] -> ()
  | e :: rest ->
    figures_grown k q p s r rest; let g = date_grown k e in date_grown_def k e; grown_or_none_def k e.seen; date_figures_def q s e; date_figures_def p r g; signs_kept k s r q.least; because_def q.least s;
    (match e.own, e.seen with None, Some x -> if because q.least s <> 0Z then () else filled_same k s r x q.series_scale | _ -> ())
let (series_any_unit @ total) (k : {k : t | 0Z < k}) (q : {q : series | Fits_spec.refusal_of (Series q) = 0Z && Fits_spec.refusal_of (Series { q with seens = all_times k q.seens }) = 0Z}) :
    {u : unit | Fits_spec.answer (Series { q with seens = all_times k q.seens }) === Fits_spec.answer (Series q)} =
  let p = { q with seens = all_times k q.seens } in Fits_spec.answer_def (Series q); Fits_spec.answer_def (Series p); Fits_spec.figures_def (Series q); Fits_spec.figures_def (Series p); Answer_laws.series_refused q;
  let l = dates_from q q.first in let m = dates_from p q.first in dates_are k q q.first; series_figures_def q l; series_figures_def p m; let v = pairs_of q.fit_to l in pairs_are k q.fit_to l; line_grown k v; let s = sums_of v in let r = sums_of (pairs_of p.fit_to m) in
  Series_laws.pairs_are q q.first; Series_laws.fit_told v q.least; Series_laws.is_fit_def s (Plain_line.fit_of v); dates_up q q.first; figures_grown k q p s r l; signs_kept k s r q.least; line_figures_def q.least s; line_figures_def p.least r; is_grown_def k s r; because_def q.least s;
  if because q.least s <> 0Z || f_of s = 0Z then () else square_same k s r { a = 1_000_000Z; b = 1Z }
