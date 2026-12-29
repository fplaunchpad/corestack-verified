(* The line of section 2 of rule_6.md: both statements give the same one, and it is the one with the least sum of squares. *)
open Bigint
open Frac_spec
open Line_spec
open Plain_line
open Products

(* {1 Sums over points} *)

let[@def] rec squares_x (l : point list) : t = match l with [] -> 0Z | p :: r -> p.px * p.px + squares_x r
let[@def] rec squares_y (l : point list) : t = match l with [] -> 0Z | p :: r -> p.py * p.py + squares_y r
let[@def] rec products_xy (l : point list) : t = match l with [] -> 0Z | p :: r -> p.px * p.py + products_xy r
let (wider_product @ total) (c : t) (d : t) (x : t) (y : t) (s : t) (r : {r : t | r = c * d * s}) (px : {v : t | v = c * x}) (py : {v : t | v = d * y}) : {u : unit | px * py + r = c * d * (x * y + s)} =
  both_same px (c * x) py (d * y); pairs_cross c x d y; times_sum (x * y) s (c * d)
let (wider_total @ total) (c : t) (x : t) (w : t) (r : {r : t | r = c * w}) : {u : unit | c * x + r = c * (x + w)} = times_sum x w c
let (widened_none @ total) (c : t) (d : t) : {u : unit | let l = [] in let m = widened c d l in
    how_many m = how_many l && total_x m = c * total_x l && total_y m = d * total_y l && squares_x m = c * c * squares_x l && squares_y m = d * d * squares_y l && products_xy m = c * d * products_xy l} =
  widened_def c d []; how_many_def []; total_x_def []; total_y_def []; squares_x_def []; squares_y_def []; products_xy_def []; times_none c 0Z; times_none d 0Z; times_none (c * c) 0Z; times_none (d * d) 0Z; times_none (c * d) 0Z
let rec (widened_sums @ total) (c : t) (d : t) (l : point list) :
    {u : unit | let m = widened c d l in how_many m = how_many l && total_x m = c * total_x l && total_y m = d * total_y l && squares_x m = c * c * squares_x l && squares_y m = d * d * squares_y l && products_xy m = c * d * products_xy l} =
  let m = widened c d l in widened_def c d l; how_many_def l; how_many_def m; total_x_def l; total_x_def m; total_y_def l; total_y_def m; squares_x_def l; squares_x_def m; squares_y_def l; squares_y_def m; products_xy_def l; products_xy_def m;
  match l with
  | [] -> widened_none c d
  | p :: r -> widened_sums c d r; let v = widened c d r in let x = c * p.px in let y = d * p.py in wider_total c p.px (total_x r) (total_x v); wider_total d p.py (total_y r) (total_y v);
    wider_product c c p.px p.px (squares_x r) (squares_x v) x x; wider_product d d p.py p.py (squares_y r) (squares_y v) y y; wider_product c d p.px p.py (products_xy r) (products_xy v) x y
let rec (sums_are @ total) (l : pair list) :
    {u : unit | let s = sums_of l in let p = points l in s.n = how_many p && s.x_low = x_unit l && s.y_low = y_unit l && s.sx = total_x p && s.sy = total_y p && s.sxx = squares_x p && s.syy = squares_y p && s.sxy = products_xy p} =
  sums_of_def l; let p = points l in points_def l; x_unit_def l; y_unit_def l; how_many_def p; total_x_def p; total_y_def p; squares_x_def p; squares_y_def p; products_xy_def p;
  match l with [] -> no_sums_def () | q :: r -> sums_are r; with_pair_def q (sums_of r); widened_sums q.x.low q.y.low (points r)
let (far @ total) (k : t) (a : t) (b : t) (x : t) (y : t) : {u : unit | (k * x - a) * (k * y - b) = k * k * (x * y) - k * b * x - k * a * y + a * b} =
  less_less (k * x) a (k * y) b; pairs_cross k x k y; last_two k x b; put_first a k y; brackets k a y
let (grouped @ total) (k : t) (a : t) (b : t) (n : t) (s : t) (x : t) (y : t) (tx : t) (ty : t) (z : t) : {u : unit |
    (k * k * s - k * b * tx - k * a * ty + n * (a * b)) + (k * k * z - k * b * x - k * a * y + a * b) = k * k * (z + s) - k * b * (x + tx) - k * a * (y + ty) + (n + 1Z) * (a * b)} =
  times_sum z s (k * k); times_sum x tx (k * b); times_sum y ty (k * a); times_sum n 1Z (a * b)
(* The sum over the other points is [r], and that over all of them is [w]. *)
let (one_spread @ total) (k : t) (a : t) (b : t) (n : t) (s : t) (x : t) (y : t) (tx : t) (ty : t) (z : {z : t | z = x * y}) (r : {r : t | r = k * k * s - k * b * tx - k * a * ty + n * (a * b)}) (w : {w : t | w = (k * x - a) * (k * y - b) + r}) :
    {u : unit | w = k * k * (z + s) - k * b * (x + tx) - k * a * (y + ty) + (n + 1Z) * (a * b)} = far k a b x y; times_same z (x * y) (k * k); grouped k a b n s x y tx ty z
let (empty_spread @ total) (k : t) (a : t) (b : t) (n : {n : t | n = 0Z}) (s : {s : t | s = 0Z}) (tx : {x : t | x = 0Z}) (ty : {y : t | y = 0Z}) : {u : unit | k * k * s - k * b * tx - k * a * ty + n * (a * b) = 0Z} =
  times_same s 0Z (k * k); times_same tx 0Z (k * b); times_same ty 0Z (k * a); times_same n 0Z (a * b)
let rec (spreads @ total) (l : point list) (k : t) (a : t) (b : t) :
    {u : unit | let n = how_many l in spread_x l k a = k * k * squares_x l - k * a * total_x l - k * a * total_x l + n * (a * a) && spread_y l k b = k * k * squares_y l - k * b * total_y l - k * b * total_y l + n * (b * b)
      && spread_both l k a b = k * k * products_xy l - k * b * total_x l - k * a * total_y l + n * (a * b)} =
  how_many_def l; spread_x_def l k a; spread_y_def l k b; spread_both_def l k a b; squares_x_def l; squares_y_def l; products_xy_def l; total_x_def l; total_y_def l;
  match l with
  | [] -> let n = how_many l in let tx = total_x l in let ty = total_y l in empty_spread k a a n (squares_x l) tx tx; empty_spread k b b n (squares_y l) ty ty; empty_spread k a b n (products_xy l) tx ty
  | p :: r -> spreads r k a b; let n = how_many r in one_spread k a a n (squares_x r) p.px p.px (total_x r) (total_x r) (p.px * p.px) (spread_x r k a) (spread_x l k a);
    one_spread k b b n (squares_y r) p.py p.py (total_y r) (total_y r) (p.py * p.py) (spread_y r k b) (spread_y l k b); one_spread k a b n (products_xy r) p.px p.py (total_x r) (total_y r) (p.px * p.py) (spread_both r k a b) (spread_both l k a b)
let (k_times @ total) (k : t) (a : t) (b : t) (s : t) : {u : unit | k * k * s - k * b * a - k * a * b + k * (a * b) = k * (k * s - a * b)} =
  times_less (k * s) (a * b) k; brackets k k s; brackets k a b; last_two k b a
(* The spreads of the second statement are n times E, F and C. *)
let (fit_is @ total) (l : pair list) :
    {u : unit | let s = sums_of l in let f = fit_of l in f.k = s.n && f.xs = s.x_low && f.ys = s.y_low && f.mean_x = s.sx && f.mean_y = s.sy && f.wide = s.n * e_of s && f.high = s.n * f_of s && f.joint = s.n * c_of s} =
  let s = sums_of l in let p = points l in sums_are l; fit_of_def l; e_of_def s; f_of_def s; c_of_def s; spreads p s.n s.sx s.sy; k_times s.n s.sx s.sx s.sxx; k_times s.n s.sy s.sy s.syy; k_times s.n s.sx s.sy s.sxy
let rec (how_many_up @ total) (l : point list) : {u : unit | 0Z <= how_many l && (how_many l = 0Z) === (l === [])} = how_many_def l; match l with [] -> () | _ :: r -> how_many_up r
let (square_up @ total) (x : t) : {u : unit | 0Z <= x * x && (x = 0Z || 0Z < x * x)} = ()
let rec (spread_up @ total) (l : point list) (k : t) (a : t) (b : t) : {u : unit | 0Z <= spread_x l k a && 0Z <= spread_y l k b} =
  spread_x_def l k a; spread_y_def l k b; match l with [] -> () | p :: r -> spread_up r k a b; square_up (k * p.px - a); square_up (k * p.py - b)
let (divided_up @ total) (n : {n : t | 0Z < n}) (e : {e : t | 0Z <= n * e}) : {u : unit | 0Z <= e && (e = 0Z) === (n * e = 0Z)} = ()
