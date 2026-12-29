(* The line of line_spec.ml has the least sum of squares among all lines, and no other line has that sum. *)
open Bigint
open Frac_spec
open Line_spec
open Plain_line
open Line_laws
open Products

(* {1 The points}  The line w y = u x + v misses a point by (w y - u x - v) / w. *)

let[@def] gap (p : point) (u_ : t) (v : t) (w : t) : t = w * p.py - u_ * p.px - v
let[@def] rec missed (l : point list) (u_ : t) (v : t) (w : t) : t = match l with [] -> 0Z | p :: r -> gap p u_ v w * gap p u_ v w + missed r u_ v w
let (three_squared @ total) (a : t) (b : t) (v : t) : {u : unit | (a - b - v) * (a - b - v) = a * a + b * b + v * v - 2Z * (a * b) - 2Z * (a * v) + 2Z * (b * v)} =
  less_less (a - b) v (a - b) v; less_less a b a b; times_less a b v
let (two_products @ total) (a : t) (x : t) (b : t) (y : t) : {u : unit | (a * x) * (b * y) = a * b * (y * x)} = pairs_cross a x b y
let (in_brackets @ total) (g : t) (x : t) (y : t) : {u : unit | g * (x + y) = g * x + g * y} = times_sum x y g
(* The sum of the squares of w y - u x - v over [n] points, by the sums over them. *)
let[@def] by_sums (u_ : t) (v : t) (w : t) (yy : t) (xy : t) (sy : t) (xx : t) (sx : t) (n : t) : t = w * w * yy - 2Z * (w * u_) * xy - 2Z * (w * v) * sy + u_ * u_ * xx + 2Z * (u_ * v) * sx + n * (v * v)
let (one_miss @ total) (u_ : t) (v : t) (w : t) (x : t) (y : t) (yy : t) (xy : t) (sy : t) (xx : t) (sx : t) (n : t) (g : {g : t | g = w * y - u_ * x - v}) : {u : unit |
    g * g + by_sums u_ v w yy xy sy xx sx n = by_sums u_ v w (y * y + yy) (x * y + xy) (sy + y) (x * x + xx) (sx + x) (n + 1Z)} =
  by_sums_def u_ v w yy xy sy xx sx n; by_sums_def u_ v w (y * y + yy) (x * y + xy) (sy + y) (x * x + xx) (sx + x) (n + 1Z);
  let a = w * y in let b = u_ * x in three_squared a b v; two_products w y w y; two_products w y u_ x; two_products u_ x u_ x; last_two w y v; last_two u_ x v;
  in_brackets (w * w) (y * y) yy; in_brackets (2Z * (w * u_)) (x * y) xy; in_brackets (2Z * (w * v)) sy y; in_brackets (u_ * u_) (x * x) xx; in_brackets (2Z * (u_ * v)) sx x; in_brackets (v * v) n 1Z
let rec (missed_is @ total) (l : point list) (u_ : t) (v : t) (w : t) : {u : unit | missed l u_ v w = by_sums u_ v w (squares_y l) (products_xy l) (total_y l) (squares_x l) (total_x l) (how_many l)} =
  missed_def l u_ v w; squares_y_def l; products_xy_def l; total_y_def l; squares_x_def l; total_x_def l; how_many_def l;
  match l with
  | [] -> by_sums_def u_ v w 0Z 0Z 0Z 0Z 0Z 0Z
  | p :: r -> missed_is r u_ v w; gap_def p u_ v w; one_miss u_ v w p.px p.py (squares_y r) (products_xy r) (total_y r) (squares_x r) (total_x r) (how_many r) (gap p u_ v w)
let (six_terms @ total) (n : t) (a : t) (b : t) (c : t) (d : t) (e : t) (f : t) (l : {l : t | l = a - 2Z * b - 2Z * c + d + 2Z * e + f}) : {u : unit | n * l = n * a - 2Z * (n * b) - 2Z * (n * c) + n * d + 2Z * (n * e) + n * f} =
  times_sum (a - 2Z * b - 2Z * c + d + 2Z * e) f n; times_sum (a - 2Z * b - 2Z * c + d) (2Z * e) n; times_sum (a - 2Z * b - 2Z * c) d n; times_less (a - 2Z * b) (2Z * c) n; times_less a (2Z * b) n
let (less_in @ total) (g : t) (x : t) (y : t) : {u : unit | g * (x - y) = g * x - g * y} = times_less x y g
let (link_whole @ total) (a : t) (b : t) (c : t) (d : t) (e : t) (f : t) (g : t) (h : t) (i : t) (l : {l : t | l = a - 2Z * b - 2Z * c + d + 2Z * e + f}) (r : {r : t | r = g + h + f - 2Z * i - 2Z * c + 2Z * e}) (k : {k : t | k = a - g - 2Z * b + 2Z * i + d - h}) : {u : unit | l = r + k} = ()
let (once_out @ total) (x : t) (n : t) (v : t) (c : {c : t | c = v * x}) : {u : unit | x * (n * v) = n * c} = put_first x n v; times_same c (v * x) n
let (square_apart @ total) (x : t) (y : t) (n : t) (v : t) (b : {b : t | b = y * x}) (c : {c : t | c = v * x}) (e : {e : t | e = v * y}) : {u : unit | (x - y - n * v) * (x - y - n * v) = x * x + y * y + n * (n * (v * v)) - 2Z * b - 2Z * (n * c) + 2Z * (n * e)} =
  let z = n * v in three_squared x y z; once_out x n v c; once_out y n v e; pairs_cross n v n v; brackets n n (v * v)
let (kept_apart @ total) (a : t) (b : t) (d : t) (n : t) (x : t) (y : t) (z : t) (g : t) (i : t) (h : t) : {u : unit | a * (n * x - g) - 2Z * b * (n * y - i) + d * (n * z - h) = n * (a * x) - a * g - 2Z * (n * (b * y)) + 2Z * (b * i) + n * (d * z) - d * h} =
  less_in a (n * x) g; less_in b (n * y) i; less_in d (n * z) h; put_first a n x; put_first b n y; put_first d n z;
  let _ : {u : unit | 2Z * b * (n * y - i) = 2Z * (b * (n * y - i))} = () in ()
let (whole_apart @ total) (n : t) (u_ : t) (v : t) (w : t) (sx : t) (sy : t) (xx : t) (xy : t) (yy : t) : {u : unit | n * (w * w * yy - 2Z * (w * u_) * xy - 2Z * (w * v) * sy + u_ * u_ * xx + 2Z * (u_ * v) * sx + n * (v * v))
      = n * (w * w * yy) - 2Z * (n * (w * u_ * xy)) - 2Z * (n * (w * v * sy)) + n * (u_ * u_ * xx) + 2Z * (n * (u_ * v * sx)) + n * (n * (v * v))} =
  brackets 2Z (w * u_) xy; brackets 2Z (w * v) sy; brackets 2Z (u_ * v) sx;
  six_terms n (w * w * yy) (w * u_ * xy) (w * v * sy) (u_ * u_ * xx) (u_ * v * sx) (n * (v * v)) (w * w * yy - 2Z * (w * u_) * xy - 2Z * (w * v) * sy + u_ * u_ * xx + 2Z * (u_ * v) * sx + n * (v * v))
let (whole_square @ total) (n : t) (u_ : t) (v : t) (w : t) (sx : t) (sy : t) (xx : t) (xy : t) (yy : t) : {u : unit |
    let r = w * sy - u_ * sx - n * v in
    n * (w * w * yy - 2Z * (w * u_) * xy - 2Z * (w * v) * sy + u_ * u_ * xx + 2Z * (u_ * v) * sx + n * (v * v))
      = r * r + (w * w * (n * yy - sy * sy) - 2Z * (w * u_) * (n * xy - sx * sy) + u_ * u_ * (n * xx - sx * sx))} =
  whole_apart n u_ v w sx sy xx xy yy; square_apart (w * sy) (u_ * sx) n v (w * u_ * (sx * sy)) (w * v * sy) (u_ * v * sx); kept_apart (w * w) (w * u_) (u_ * u_) n yy xy xx (sy * sy) (sx * sy) (sx * sx);
  two_products w sy w sy; two_products u_ sx u_ sx;
  link_whole (n * (w * w * yy)) (n * (w * u_ * xy)) (n * (w * v * sy)) (n * (u_ * u_ * xx)) (n * (u_ * v * sx)) (n * (n * (v * v))) (w * w * (sy * sy)) (u_ * u_ * (sx * sx)) (w * u_ * (sx * sy))
    (n * (w * w * yy - 2Z * (w * u_) * xy - 2Z * (w * v) * sy + u_ * u_ * xx + 2Z * (u_ * v) * sx + n * (v * v))) (let r = w * sy - u_ * sx - n * v in r * r) (w * w * (n * yy - sy * sy) - 2Z * (w * u_) * (n * xy - sx * sy) + u_ * u_ * (n * xx - sx * sx))
let (first_part @ total) (e : t) (c : t) (f : t) (u_ : t) (w : t) : {u : unit | e * (w * w * f - 2Z * (w * u_) * c + u_ * u_ * e) = w * w * e * f - 2Z * (w * u_ * e * c) + u_ * u_ * e * e} =
  times_sum (w * w * f - 2Z * (w * u_) * c) (u_ * u_ * e) e; times_less (w * w * f) (2Z * (w * u_) * c) e; last_two (w * w) f e; last_two (w * u_) c e
let (second_part @ total) (e : t) (c : t) (u_ : t) (w : t) : {u : unit | (u_ * e - w * c) * (u_ * e - w * c) = u_ * u_ * e * e - 2Z * (w * u_ * e * c) + w * w * c * c} =
  less_less (u_ * e) (w * c) (u_ * e) (w * c); pairs_cross u_ e u_ e; brackets (u_ * u_) e e; pairs_cross w c u_ e; brackets (w * u_) e c; pairs_cross w c w c; brackets (w * w) c c
let (third_part @ total) (e : t) (c : t) (f : t) (w : t) : {u : unit | w * w * (e * f - c * c) = w * w * e * f - w * w * c * c} = times_less (e * f) (c * c) (w * w); brackets (w * w) e f; brackets (w * w) c c
let (link @ total) (x : t) (y : t) (z : t) (k : t) (a : {a : t | a = x - 2Z * y + z}) (b : {b : t | b = z - 2Z * y + k}) (c : {c : t | c = x - k}) : {u : unit | a = b + c} = ()
let (whole_square_2 @ total) (e : t) (c : t) (f : t) (u_ : t) (w : t) : {u : unit | e * (w * w * f - 2Z * (w * u_) * c + u_ * u_ * e) = (u_ * e - w * c) * (u_ * e - w * c) + w * w * (e * f - c * c)} =
  first_part e c f u_ w; second_part e c u_ w; third_part e c f w;
  link (w * w * e * f) (w * u_ * e * c) (u_ * u_ * e * e) (w * w * c * c) (e * (w * w * f - 2Z * (w * u_) * c + u_ * u_ * e)) ((u_ * e - w * c) * (u_ * e - w * c)) (w * w * (e * f - c * c))
let (spread_out @ total) (e : t) (n : t) (q : t) (r : t) (z : {z : t | n * q = r * r + z}) : {u : unit | n * e * q = e * (r * r) + e * z} = (brackets e n q; times_sum (r * r) z e)
(* n E times the sum of squares is a sum of two squares and of what no line can take away. *)
let (missed_parts @ total) (l : pair list) (u_ : t) (v : t) (w : t) : {u : unit |
    let s = sums_of l in let e = e_of s in let c = c_of s in let f = f_of s in let r = w * s.sy - u_ * s.sx - s.n * v in
    s.n * e * missed (points l) u_ v w = e * (r * r) + ((u_ * e - w * c) * (u_ * e - w * c) + w * w * (e * f - c * c))} =
  let s = sums_of l in let e = e_of s in let c = c_of s in let f = f_of s in let r = w * s.sy - u_ * s.sx - s.n * v in e_of_def s; c_of_def s; f_of_def s;
  times_same f (s.n * s.syy - s.sy * s.sy) (w * w); times_same c (s.n * s.sxy - s.sx * s.sy) (2Z * (w * u_)); times_same e (s.n * s.sxx - s.sx * s.sx) (u_ * u_);
  whole_square s.n u_ v w s.sx s.sy s.sxx s.sxy s.syy; whole_square_2 e c f u_ w; sums_are l; missed_is (points l) u_ v w; by_sums_def u_ v w s.syy s.sxy s.sy s.sxx s.sx s.n;
  spread_out e s.n (missed (points l) u_ v w) r (w * w * f - 2Z * (w * u_) * c + u_ * u_ * e)
let rec (missed_up @ total) (l : point list) (u_ : t) (v : t) (w : t) : {u : unit | 0Z <= missed l u_ v w} = missed_def l u_ v w; match l with [] -> () | p :: r -> missed_up r u_ v w; square_up (gap p u_ v w)
let (pairs_up @ total) (l : pair list) : {u : unit | let s = sums_of l in 0Z <= s.n && (s.n = 0Z) === (l === [])} = sums_are l; how_many_up (points l); points_def l; match l with [] -> () | _ -> ()
(* E is never below 0, and not 0 only with some pair. *)
let (e_up @ total) (l : pair list) : {u : unit | let s = sums_of l in 0Z <= e_of s && 0Z <= f_of s && (e_of s = 0Z || 0Z < s.n) && (f_of s = 0Z || 0Z < s.n)} =
  let s = sums_of l in let p = points l in pairs_up l; fit_is l; fit_of_def l; spread_up p (how_many p) (total_x p) (total_y p); e_of_def s; f_of_def s;
  match l with [] -> sums_of_def l; no_sums_def () | _ :: _ -> divided_up s.n (e_of s); divided_up s.n (f_of s)
let (cancel @ total) (k : {k : t | 0Z < k}) (x : t) (y : {y : t | k * x <= k * y}) : {u : unit | x <= y && (x = y) === (k * x = k * y)} = (times_less y x k)
let (up_times @ total) (x : {x : t | 0Z <= x}) (y : {y : t | 0Z <= y}) : {u : unit | 0Z <= x * y && (x * y = 0Z) === (x = 0Z || y = 0Z)} = ()
let (turn @ total) (k : t) (a : t) (b : t) (q : t) : {u : unit | k * (a * a * q) = a * a * (k * q)} = put_first k (a * a) q
let (add_times @ total) (a : t) (x : t) (y : t) (g : t) (b : t) : {u : unit | a * a * (x + (y + b * b * g)) = a * a * x + a * a * y + a * a * (b * b * g) && a * a * (b * b * g) = b * b * (a * a * g)} =
  times_sum x (y + b * b * g) (a * a); times_sum y (b * b * g) (a * a); put_first (a * a) (b * b) g
(* A line through the means with the slope C / E misses least. *)
let (least_points @ total) (l : {l : pair list | 0Z < e_of (sums_of l)}) (u0 : t) (v0 : t)
    (w0 : {w0 : t | 0Z < w0 && (let s = sums_of l in u0 * e_of s = w0 * c_of s && w0 * s.sy - u0 * s.sx - s.n * v0 = 0Z)}) (u_ : t) (v : t) (w : {w : t | 0Z < w}) :
    {u : unit | let p = points l in let s = sums_of l in w * w * missed p u0 v0 w0 <= w0 * w0 * missed p u_ v w
      && (w * w * missed p u0 v0 w0 < w0 * w0 * missed p u_ v w || (u_ * e_of s = w * c_of s && w * s.sy - u_ * s.sx - s.n * v = 0Z))} =
  let s = sums_of l in let p = points l in let e = e_of s in let c = c_of s in let g = e * f_of s - c * c in e_up l; missed_parts l u0 v0 w0; missed_parts l u_ v w;
  let q0 = missed p u0 v0 w0 in let q = missed p u_ v w in let r = w * s.sy - u_ * s.sx - s.n * v in let d = u_ * e - w * c in let k = s.n * e in
  let _ : {u : unit | k * q0 = w0 * w0 * g} = () in let _ : {u : unit | k * q = e * (r * r) + (d * d + w * w * g)} = () in
  square_up r; square_up d; square_up w0; up_times e (r * r); up_times (w0 * w0) (e * (r * r)); up_times (w0 * w0) (d * d); up_times s.n e;
  add_times w0 (e * (r * r)) (d * d) g w; turn k w w0 q0; turn k w0 w q;
  let _ : {u : unit | k * (w0 * w0 * q) - k * (w * w * q0) = w0 * w0 * (e * (r * r)) + w0 * w0 * (d * d)} = () in cancel k (w * w * q0) (w0 * w0 * q)

(* {1 The pairs}  The sum of (y - a x - b)^2 in fractions. *)

let[@def] turned_sign (x : frac) : frac = { top = 0Z - x.top; low = x.low }
let[@def] miss (a : frac) (b : frac) (p : pair) : frac = sum_of p.y (turned_sign (sum_of (product_of a p.x) b))
let[@def] rec sum_of_squares (a : frac) (b : frac) (l : pair list) : frac = match l with [] -> whole 0Z | p :: r -> let m = miss a b p in sum_of (product_of m m) (sum_of_squares a b r)
let[@def] rec proper (l : pair list) : bool = match l with [] -> true | p :: r -> 0Z < p.x.low && 0Z < p.y.low && proper r
let rec (units_up @ total) (l : {l : pair list | proper l}) : {u : unit | 0Z < x_unit l && 0Z < y_unit l} = proper_def l; x_unit_def l; y_unit_def l; match l with [] -> () | p :: r -> units_up r; up_times (x_unit r) p.x.low; up_times (y_unit r) p.y.low
(* The line with the slope [a] and the offset [b], for the points in whole units. *)
type whole_line = { u_ : t; v : t; w : t }
let[@def] in_units (a : frac) (b : frac) (xs : t) (ys : t) : whole_line = { u_ = a.top * b.low * ys; v = b.top * a.low * (xs * ys); w = a.low * b.low * xs }
let (stretch @ total) (x : t) (c : t) (d : t) : {u : unit | x * c * d = c * d * x} = brackets x c d
let (units_wider @ total) (a : frac) (b : frac) (xs : t) (ys : t) (c : t) (d : t) : {u : unit | let m = in_units a b xs ys in let n = in_units a b (xs * c) (ys * d) in
    n.w * d = c * d * m.w && n.u_ * c = c * d * m.u_ && n.v = c * d * m.v} =
  in_units_def a b xs ys; in_units_def a b (xs * c) (ys * d); last_two (a.low * b.low) xs c; stretch (a.low * b.low * xs) c d; stretch (a.top * b.low * ys) d c; let g = b.top * a.low in pairs_cross xs c ys d; put_first g (xs * ys) (c * d); put_first (c * d) g (xs * ys)
let (stretched @ total) (g : t) (c : t) (d : t) (m : whole_line) (n : {n : whole_line | n.w * d = g * m.w && n.u_ * c = g * m.u_ && n.v = g * m.v}) (p : point) : {u : unit |
    gap { px = c * p.px; py = d * p.py } n.u_ n.v n.w = g * gap p m.u_ m.v m.w} =
  let x = p.px in let y = p.py in gap_def p m.u_ m.v m.w; gap_def { px = c * x; py = d * y } n.u_ n.v n.w;
  brackets n.w d y; brackets n.u_ c x; times_same (n.w * d) (g * m.w) y; times_same (n.u_ * c) (g * m.u_) x; brackets g m.w y; brackets g m.u_ x; times_less (m.w * y) (m.u_ * x) g; times_less (m.w * y - m.u_ * x) m.v g
let (square_of @ total) (g : t) (z : t) (q : t) (y : {y : t | y = g * z}) (s : {s : t | s = g * g * q}) : {u : unit | y * y + s = g * g * (z * z + q)} = both_same y (g * z) y (g * z); pairs_cross g z g z; times_sum (z * z) q (g * g)
let rec (missed_wider @ total) (g : t) (c : t) (d : t) (m : whole_line) (n : {n : whole_line | n.w * d = g * m.w && n.u_ * c = g * m.u_ && n.v = g * m.v}) (l : point list) :
    {u : unit | missed (widened c d l) n.u_ n.v n.w = g * g * missed l m.u_ m.v m.w} =
  widened_def c d l; missed_def l m.u_ m.v m.w; missed_def (widened c d l) n.u_ n.v n.w;
  match l with [] -> () | p :: r -> missed_wider g c d m n r; stretched g c d m n p;
    square_of g (gap p m.u_ m.v m.w) (missed r m.u_ m.v m.w) (gap { px = c * p.px; py = d * p.py } n.u_ n.v n.w) (missed (widened c d r) n.u_ n.v n.w)
let (three_less @ total) (k : t) (a : t) (b : t) (c : t) (p : {p : t | p = k * a}) (q : {q : t | q = k * b}) (r : {r : t | r = k * c}) (g : {g : t | g = p - q - r}) (m : {m : t | m = a - b - c}) : {u : unit | g = k * m} = times_same m (a - b - c) k; times_less (a - b) c k; times_less a b k
let (four_moved @ total) (g : t) (a : t) (b : t) (c : t) (d : t) : {u : unit | g * (a * b) * (c * d) = a * d * (c * (g * b))} = put_first g a b; pairs_cross a (g * b) d c
let (first_moved @ total) (al : t) (bl : t) (xs : t) (xl : t) (ys : t) (yt : t) : {u : unit | al * bl * (xs * xl) * (yt * ys) = xs * ys * (yt * (al * xl * bl))} = four_moved (al * bl) xs xl yt ys; last_two al bl xl
let (second_moved @ total) (at_ : t) (bl : t) (ys : t) (yl : t) (xt : t) (xs : t) : {u : unit | at_ * bl * (ys * yl) * (xt * xs) = xs * ys * ((at_ * xt * bl) * yl)} =
  four_moved (at_ * bl) ys yl xt xs; brackets xt (at_ * bl) yl; last_two at_ bl xt
let (third_moved @ total) (bt : t) (al : t) (xs : t) (xl : t) (ys : t) (yl : t) : {u : unit | bt * al * (xs * xl * (ys * yl)) = xs * ys * ((bt * (al * xl)) * yl)} =
  pairs_cross xs xl ys yl; put_first (bt * al) (xs * ys) (xl * yl); brackets (bt * al) xl yl; brackets bt al xl
let (low_moved @ total) (al : t) (bl : t) (xl : t) (yl : t) : {u : unit | yl * (al * xl * bl) = xl * yl * (al * bl)} = last_two al bl xl; times_same (al * xl * bl) (al * bl * xl) yl; put_first yl (al * bl) xl
let (miss_is @ total) (a : frac) (b : frac) (p : pair) (xs : t) (ys : t) : {u : unit | let m = miss a b p in let n = in_units a b (xs * p.x.low) (ys * p.y.low) in
    gap { px = p.x.top * xs; py = p.y.top * ys } n.u_ n.v n.w = xs * ys * m.top && n.w * (ys * p.y.low) = xs * ys * m.low && m.low = p.x.low * p.y.low * (a.low * b.low)} =
  miss_def a b p; (let n = in_units a b (xs * p.x.low) (ys * p.y.low) in gap_def { px = p.x.top * xs; py = p.y.top * ys } n.u_ n.v n.w); let q = product_of a p.x in product_of_def a p.x; sum_of_def q b; let r = sum_of q b in turned_sign_def r; sum_of_def p.y (turned_sign r); in_units_def a b (xs * p.x.low) (ys * p.y.low);
  let al = a.low in let bl = b.low in let at_ = a.top in let bt = b.top in let xl = p.x.low in let yl = p.y.low in let xt = p.x.top in let yt = p.y.top in
  let m = miss a b p in let n = in_units a b (xs * xl) (ys * yl) in times_same n.w (al * bl * (xs * xl)) (yt * ys); times_same n.w (al * bl * (xs * xl)) (ys * yl); times_same n.u_ (at_ * bl * (ys * yl)) (xt * xs);
  times_same m.low (yl * (al * xl * bl)) (xs * ys); low_moved al bl xl yl; first_moved al bl xs xl ys yt; second_moved at_ bl ys yl xt xs; third_moved bt al xs xl ys yl; first_moved al bl xs xl ys yl;
  let n = in_units a b (xs * xl) (ys * yl) in
  three_less (xs * ys) (yt * (al * xl * bl)) ((at_ * xt * bl) * yl) ((bt * (al * xl)) * yl) (n.w * (yt * ys)) (n.u_ * (xt * xs)) n.v (gap { px = xt * xs; py = yt * ys } n.u_ n.v n.w) (miss a b p).top
let (pulled @ total) (s : t) (a : t) (b : t) (c : t) : {u : unit | s * (a * b) * c = a * (s * (b * c))} = put_first s a b; brackets a (s * b) c; brackets s b c
let (four_products @ total) (s : t) (g : t) (h : t) (k : t) (q : t) (l : {l : t | s * ((h * k) * (h * k)) = q * l}) (m : {m : t | m = g * h}) : {u : unit | s * (m * m) * (k * k) = g * g * q * l} =
  both_same m (g * h) m (g * h); pairs_cross g h g h; pairs_cross h k h k; pulled s (g * g) (h * h) (k * k); brackets (g * g) q l
let (left_form @ total) (a : t) (s : t) (z : t) (k : t) (m : {m : t | m * m = z}) : {u : unit | (a + s * z) * ((k * m) * (k * m)) = (a * (k * k) + s * z * (k * k)) * z} =
  pairs_cross k m k m; times_same (m * m) z (k * k); brackets (a + s * z) (k * k) z; times_sum a (s * z) (k * k)
let (right_form @ total) (k : t) (m : t) (b : t) (z : t) (l : t) : {u : unit | ((k * m) * (k * m) + b) * (z * l) = (m * m * l * (k * k) + b * l) * z} =
  pairs_cross k m k m; times_same ((k * m) * (k * m) + b) (k * k * (m * m) + b) (z * l); times_sum (k * k * (m * m)) b (z * l); pairs_cross (k * k) (m * m) z l; last_two (k * k) z (m * m * l); brackets b l z; times_sum (m * m * l * (k * k)) (b * l) z
let (one_worth @ total) (k : t) (g : t) (h : t) (mt : t) (ml : {ml : t | ml = g * h}) (st : t) (sl : t) (q : {q : t | st * ((h * k) * (h * k)) = q * sl}) : {u : unit |
    (mt * mt * sl + st * (ml * ml)) * ((k * ml) * (k * ml)) = ((k * mt) * (k * mt) + g * g * q) * (ml * ml * sl)} =
  four_products st g h k q sl ml; left_form (mt * mt * sl) st (ml * ml) k ml; right_form k mt (g * g * q) (ml * ml) sl;
  let a = mt * mt * sl * (k * k) in times_same (a + st * (ml * ml) * (k * k)) (a + g * g * q * sl) (ml * ml)
let (worths_meet @ total) (k : t) (g : t) (h : t) (mt : t) (ml : {ml : t | ml = g * h}) (st : t) (sl : t) (q : {q : t | st * ((h * k) * (h * k)) = q * sl}) (above : {v : t | v = mt * mt * sl + st * (ml * ml)}) (below : {v : t | v = ml * ml * sl})
    (wide : {v : t | v = k * ml}) (far : {v : t | v = k * mt}) (others : {v : t | v = g * g * q}) (all : {v : t | v = far * far + others}) : {u : unit | above * (wide * wide) = all * below} =
  one_worth k g h mt ml st sl q; both_same wide (k * ml) wide (k * ml); both_same far (k * mt) far (k * mt); both_same above (mt * mt * sl + st * (ml * ml)) (wide * wide) ((k * ml) * (k * ml)); both_same all ((k * mt) * (k * mt) + g * g * q) below (ml * ml * sl)
(* The sum in fractions is the sum over the points, divided by the square of w times the unit of y. *)
let rec (worth_is @ total) (a : frac) (b : frac) (l : pair list) : {u : unit | let s = sum_of_squares a b l in let ys = y_unit l in let m = in_units a b (x_unit l) ys in
    s.top * ((m.w * ys) * (m.w * ys)) = missed (points l) m.u_ m.v m.w * s.low} =
  sum_of_squares_def a b l; x_unit_def l; y_unit_def l; points_def l; let m = in_units a b (x_unit l) (y_unit l) in missed_def (points l) m.u_ m.v m.w;
  match l with
  | [] -> whole_def 0Z; let k = m.w * y_unit l in times_none (k * k) (sum_of_squares a b l).top; times_none 1Z (missed (points l) m.u_ m.v m.w)
  | p :: r ->
    worth_is a b r; let xs = x_unit r in let ys = y_unit r in let c = p.x.low in let d = p.y.low in miss_is a b p xs ys; units_wider a b xs ys c d; missed_wider (c * d) c d (in_units a b xs ys) m (points r); in_units_def a b xs ys;
    let f = miss a b p in let s = sum_of_squares a b r in product_of_def f f; sum_of_def (product_of f f) s; let n = in_units a b xs ys in let h = a.low * b.low in let k = xs * ys in
    let _ : {u : unit | n.w * ys = h * k} = () in 
    let all = sum_of_squares a b l in let rest = widened c d (points r) in
    worths_meet k (c * d) h f.top f.low s.top s.low (missed (points r) n.u_ n.v n.w) all.top all.low (m.w * y_unit l) (gap { px = p.x.top * xs; py = p.y.top * ys } m.u_ m.v m.w) (missed rest m.u_ m.v m.w) (missed (points l) m.u_ m.v m.w)
