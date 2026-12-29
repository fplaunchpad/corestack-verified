(* What section 2 of rule_6.md says of its line, for pairs of fractions: it has the least sum of squares, no other line has it, the square lies from 0 to 1, and E is 0 only
   when all x are equal. *)
open Bigint
open Frac_spec
open Line_spec
open Plain_line
open Line_laws
open Least_laws
open Products

let[@def] same (v : frac) (w : frac) : bool = v.top * w.low = w.top * v.low
let[@def] less (v : frac) (w : frac) : bool = v.top * w.low < w.top * v.low
let (over @ total) (g : {g : t | 0Z < g}) (x : t) (y : {y : t | g * x = g * y}) : {u : unit | x = y} = (times_less x y g)
let rec (squares_low @ total) (a : {a : frac | 0Z < a.low}) (b : {b : frac | 0Z < b.low}) (l : {l : pair list | proper l}) : {u : unit | 0Z < (sum_of_squares a b l).low} =
  sum_of_squares_def a b l; proper_def l;
  match l with
  | [] -> whole_def 0Z
  | p :: r -> squares_low a b r; let m = miss a b p in miss_def a b p; let q = product_of a p.x in product_of_def a p.x; sum_of_def q b; let v = sum_of q b in turned_sign_def v; sum_of_def p.y (turned_sign v);
    product_of_def m m; let s = sum_of_squares a b r in sum_of_def (product_of m m) s; up_times a.low p.x.low; up_times q.low b.low; up_times p.y.low v.low; up_times m.low m.low; up_times (m.low * m.low) s.low
let (drawn @ total) (a : t) (w : t) (x : t) (l : t) : {u : unit | (a * w) * (a * w) * (x * l) = x * (a * a) * (w * w * l)} = pairs_cross a w a w; pairs_cross (a * a) (w * w) x l
let (compared @ total) (w0 : {w0 : t | 0Z < w0}) (w : {w : t | 0Z < w}) (y : {y : t | 0Z < y}) (q0 : t) (q : {q : t | w * w * q0 <= w0 * w0 * q}) (l0 : {l0 : t | 0Z < l0}) (l : {l : t | 0Z < l})
    (t0 : {t0 : t | t0 * ((w0 * y) * (w0 * y)) = q0 * l0}) (t_ : {t_ : t | t_ * ((w * y) * (w * y)) = q * l}) : {u : unit | t0 * l <= t_ * l0 && (t0 * l < t_ * l0 || w * w * q0 = w0 * w0 * q)} =
  let g = (w0 * w * y) * (w0 * w * y) in up_times w0 w; up_times (w0 * w) y; up_times (w0 * w * y) (w0 * w * y); up_times l0 l;
  last_two w0 w y; brackets w0 w y; drawn (w0 * y) w t0 l; pairs_cross q0 l0 (w * w) l; times_same (t0 * ((w0 * y) * (w0 * y))) (q0 * l0) (w * w * l);
  drawn (w * y) w0 t_ l0; pairs_cross q l (w0 * w0) l0; times_same (t_ * ((w * y) * (w * y))) (q * l) (w0 * w0 * l0);
  up_times (l0 * l) (w0 * w0 * q - w * w * q0); less_in (l0 * l) (w0 * w0 * q) (w * w * q0); cancel g (t0 * l) (t_ * l0)
let (three_ways @ total) (k : t) (e : t) (c : t) (n : t) (sx : t) (sy : t) (u0 : {v : t | v = k * c}) (w0 : {v : t | v = k * e}) (v0 : {v : t | n * v = k * (sy * e - c * sx)}) : {u : unit | u0 * e = w0 * c && w0 * sy - u0 * sx - n * v0 = 0Z} =
  less_in k (sy * e) (c * sx); last_two k c e; brackets k e sy; brackets k c sx; times_same u0 (k * c) e; times_same w0 (k * e) c; times_same w0 (k * e) sy; times_same u0 (k * c) sx
let (one_scale @ total) (c : t) (x : t) (y : t) (b : t) : {u : unit | c * x * b * y = b * (x * y) * c} = last_two (c * x) b y; brackets c x y; brackets c (x * y) b
let (one_offset @ total) (n : t) (m : t) (g : t) (h : t) : {u : unit | n * (m * g * h) = n * g * h * m} = brackets n (m * g) h; put_first n m g; brackets m (n * g) h
let (through @ total) (e : t) (c : t) (n : t) (sx : t) (sy : t) (xs : t) (ys : t) : {u : unit |
    let bl = n * (e * ys) in let u0 = c * xs * bl * ys in let w0 = e * ys * bl * xs in let v0 = (sy * e - c * sx) * (e * ys) * (xs * ys) in u0 * e = w0 * c && w0 * sy - u0 * sx - n * v0 = 0Z} =
  let k = n * (e * ys) * (xs * ys) in let m = sy * e - c * sx in one_offset n m (e * ys) (xs * ys); one_scale c xs ys (n * (e * ys)); one_scale e ys xs (n * (e * ys));
  three_ways k e c n sx sy (c * xs * (n * (e * ys)) * ys) (e * ys * (n * (e * ys)) * xs) (m * (e * ys) * (xs * ys))
let (same_slope @ total) (at_ : t) (al : t) (bl : {bl : t | 0Z < bl}) (xs : t) (ys : t) (e : t) (c : {c : t | at_ * bl * ys * e = al * bl * xs * c}) : {u : unit | at_ * (e * ys) = c * xs * al} =
  brackets (at_ * bl) ys e; brackets bl at_ (e * ys); brackets (al * bl) xs c; brackets bl al (c * xs); over bl (at_ * (e * ys)) (c * xs * al)
let (no_miss @ total) (e : t) (w : t) (sy : t) (u_ : t) (sx : t) (n : t) (v : t) : {u : unit | e * (w * sy - u_ * sx - n * v) = w * (sy * e) - (u_ * e) * sx - e * n * v} =
  times_less (w * sy - u_ * sx) (n * v) e; times_less (w * sy) (u_ * sx) e; brackets w sy e; last_two u_ sx e; brackets e n v
let (scaled @ total) (e : t) (n : t) (al : t) (bt : t) (xs : t) (ys : t) : {u : unit | e * n * (bt * al * (xs * ys)) = al * xs * (bt * (n * (e * ys)))} =
  let k = e * n in pairs_cross bt al ys xs; times_same (bt * al * (xs * ys)) (al * xs * (bt * ys)) k; put_first k (al * xs) (bt * ys); put_first k bt ys; brackets n e ys; times_same (n * (e * ys)) (k * ys) bt; times_same (k * (bt * ys)) (bt * (n * (e * ys))) (al * xs)
let (same_offset @ total) (al : {al : t | 0Z < al}) (bt : t) (bl : t) (xs : {xs : t | 0Z < xs}) (ys : t) (e : t) (c : t) (n : t) (sx : t) (sy : t) (u_ : t) (w : {w : t | w = al * bl * xs && u_ * e = w * c})
    (v : {v : t | v = bt * al * (xs * ys) && w * sy - u_ * sx - n * v = 0Z}) : {u : unit | bt * (n * (e * ys)) = (sy * e - c * sx) * bl} =
  no_miss e w sy u_ sx n v; times_same (w * sy - u_ * sx - n * v) 0Z e; brackets w c sx; times_same (u_ * e) (w * c) sx; times_less (sy * e) (c * sx) w; let z = sy * e - c * sx in last_two al bl xs; brackets (al * xs) bl z; times_same w (al * bl * xs) z;
  scaled e n al bt xs ys; times_same v (bt * al * (xs * ys)) (e * n);
  up_times al xs; over (al * xs) (bt * (n * (e * ys))) ((sy * e - c * sx) * bl)
(* {1 The least sum of squares}  For every slope [a] and every offset [b]. *)
let (least @ total) (l : {l : pair list | proper l && e_of (sums_of l) <> 0Z}) (a : {a : frac | 0Z < a.low}) (b : {b : frac | 0Z < b.low}) : {u : unit | let s = sums_of l in
    let best = sum_of_squares (slope s) (offset s) l in let other = sum_of_squares a b l in 0Z < (slope s).low && 0Z < (offset s).low && 0Z < best.low && 0Z < other.low
      && (less best other || (same best other && same a (slope s) && same b (offset s)))} =
  let s = sums_of l in let a0 = slope s in let b0 = offset s in let e = e_of s in let c = c_of s in let xs = s.x_low in let ys = s.y_low in
  e_up l; sums_are l; units_up l; slope_def s; offset_def s; up_times e ys; up_times s.n (e * ys);
  let best = sum_of_squares a0 b0 l in let other = sum_of_squares a b l in squares_low a0 b0 l; squares_low a b l; worth_is a0 b0 l; worth_is a b l;
  let m0 = in_units a0 b0 xs ys in let m = in_units a b xs ys in in_units_def a0 b0 xs ys; in_units_def a b xs ys;
  up_times a0.low b0.low; up_times (a0.low * b0.low) xs; up_times a.low b.low; up_times (a.low * b.low) xs; through e c s.n s.sx s.sy xs ys;
  least_points l m0.u_ m0.v m0.w m.u_ m.v m.w; let p = points l in compared m0.w m.w ys (missed p m0.u_ m0.v m0.w) (missed p m.u_ m.v m.w) best.low other.low best.top other.top;
  less_def best other; same_def best other; same_def a a0; same_def b b0;
  if best.top * other.low < other.top * best.low then () else begin same_slope a.top a.low b.low xs ys e c; same_offset a.low b.top b.low xs ys e c s.n s.sx s.sy m.u_ m.w m.v end
(* {1 The square lies from 0 to 1}  Where there is one. *)
let (square_in @ total) (l : {l : pair list | e_of (sums_of l) <> 0Z}) : {u : unit | let s = sums_of l in 0Z <= (square s).top && (square s).top <= (square s).low} =
  let s = sums_of l in let e = e_of s in let c = c_of s in let f = f_of s in let p = points l in square_def s; square_up c; e_up l; up_times e f;
  sums_are l; missed_parts l (s.n * c) (e * s.sy - c * s.sx) (s.n * e); missed_up p (s.n * c) (e * s.sy - c * s.sx) (s.n * e);
  let w = s.n * e in let g = e * f - c * c in let _ : {u : unit | w * s.sy - s.n * c * s.sx - s.n * (e * s.sy - c * s.sx) = 0Z && s.n * c * e - w * c = 0Z} = () in
  up_times s.n e; up_times (s.n * e) (missed p (s.n * c) (e * s.sy - c * s.sx) (s.n * e)); up_times w w;
  if g < 0Z then (let _ : {u : unit | w * w * g = 0Z - w * w * (0Z - g)} = () in up_times (w * w) (0Z - g)) else ()
(* {1 E is 0 only when all x are equal} *)
let[@def] rec all_x_are (v : frac) (l : pair list) : bool = match l with [] -> true | p :: r -> same p.x v && all_x_are v r
let[@def] rec at_the_mean (l : point list) (k : t) (a : t) : bool = match l with [] -> true | p :: r -> k * p.px = a && at_the_mean r k a
let rec (no_spread @ total) (l : point list) (k : t) (a : t) : {u : unit | (spread_x l k a = 0Z) === at_the_mean l k a} =
  spread_x_def l k a; at_the_mean_def l k a; match l with [] -> () | p :: r -> no_spread r k a; spread_up r k a a; square_up (k * p.px - a)
let rec (mean_wider @ total) (c : {c : t | 0Z < c}) (d : t) (l : point list) (k : t) (a : t) : {u : unit | at_the_mean (widened c d l) k (c * a) === at_the_mean l k a} =
  let m = widened c d l in widened_def c d l; at_the_mean_def l k a; at_the_mean_def m k (c * a);
  match l with [] -> () | p :: r -> mean_wider c d r k a; let _ : {u : unit | k * (c * p.px) - c * a = c * (k * p.px - a)} = () in up_times c (if k * p.px - a < 0Z then a - k * p.px else k * p.px - a)
(* All x are equal to [v]: v.low times each whole x is v.top times the unit. *)
let rec (x_at_mean @ total) (v : frac) (l : {l : pair list | proper l}) : {u : unit | at_the_mean (points l) v.low (v.top * x_unit l) === all_x_are v l} =
  proper_def l; all_x_are_def v l; points_def l; x_unit_def l; at_the_mean_def (points l) v.low (v.top * x_unit l);
  match l with [] -> () | p :: r -> units_up r; x_at_mean v r; let c = p.x.low in mean_wider c p.y.low (points r) v.low (v.top * x_unit r); same_def p.x v; let xs = x_unit r in
    let _ : {u : unit | v.top * (xs * c) = c * (v.top * xs) && v.low * (p.x.top * xs) = xs * (p.x.top * v.low) && v.top * (xs * c) = xs * (v.top * c)} = () in
    if p.x.top * v.low = v.top * c then () else begin if v.low * (p.x.top * xs) = v.top * (xs * c) then over xs (p.x.top * v.low) (v.top * c) else () end
let rec (total_at_mean @ total) (l : point list) (k : t) (a : {a : t | at_the_mean l k a}) : {u : unit | k * total_x l = how_many l * a} = at_the_mean_def l k a; total_x_def l; how_many_def l; match l with [] -> () | _ :: r -> total_at_mean r k a
let rec (mean_times @ total) (l : point list) (k : {k : t | 0Z < k}) (a : t) (n : {n : t | 0Z < n}) (b : {b : t | n * a = k * b}) : {u : unit | at_the_mean l k a === at_the_mean l n b} =
  at_the_mean_def l k a; at_the_mean_def l n b;
  match l with [] -> () | p :: r -> mean_times r k a n b; let _ : {u : unit | n * (k * p.px) = k * (n * p.px)} = () in if k * p.px = a then over k (n * p.px) b else if n * p.px = b then over n (k * p.px) a else ()
(* When all x have one value, E is 0. *)
let (equal_no_line @ total) (l : {l : pair list | proper l}) (v : {v : frac | 0Z < v.low && all_x_are v l}) : {u : unit | e_of (sums_of l) = 0Z} =
  let s = sums_of l in let p = points l in let n = how_many p in fit_is l; fit_of_def l; sums_are l; e_up l; pairs_up l; e_of_def s;
  if s.n = 0Z then (sums_of_def l; no_sums_def ()) else begin let a = v.top * x_unit l in x_at_mean v l; total_at_mean p v.low a; mean_times p v.low a n (total_x p); no_spread p n (total_x p); divided_up s.n (e_of s) end
(* When E is 0, all x have the value of the first one. *)
let (no_line_equal @ total) (q : pair) (r : {r : pair list | proper (q :: r) && e_of (sums_of (q :: r)) = 0Z}) : {u : unit | all_x_are q.x (q :: r)} =
  let l = q :: r in let p = points l in let n = how_many p in fit_is l; fit_of_def l; sums_are l; pairs_up l; no_spread p n (total_x p); points_def l; at_the_mean_def p n (total_x p); proper_def l; units_up r;
  let v = q.x in let a = v.top * x_unit l in x_unit_def l; let _ : {u : unit | let xs = x_unit r in n * (v.top * (xs * v.low)) = v.low * (n * (v.top * xs))} = () in
  mean_times p v.low a n (total_x p); x_at_mean v l
