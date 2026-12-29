(* The polynomial of curve_spec.ml has the least sum of squares among all of its degree, and no other has it. The polynomials here are p / u and q / w: lists of coefficients
   over a number above 0. *)
open Bigint
open Curve_spec
open Curve_laws
open Plain_curve

(* {1 Weights} *)

let rec (value_is @ total) (p : t list) (i : t) (k : {k : t | 0Z <= k}) : {u : unit | poly p i k = power i k * at p i} =
  poly_def p i k; at_def p i; match p with [] -> () | c :: r -> value_is r i (k + 1Z); power_def i (k + 1Z); let _ : {u : unit | power i k * i * at r i + c * power i k = power i k * (c + i * at r i)} = () in ()
let (value_at @ total) (p : t list) (i : t) : {u : unit | poly p i 0Z = at p i} = value_is p i 0Z; power_def i 0Z
(* What is left of the rings, times the values of [q] times i^k. *)
let[@def] rec left_with (rings : t list) (p : t list) (under : t) (q : t list) (k : t) (i : t) : t = match rings with [] -> 0Z | v :: r -> left_with r p under q k (i + 1Z) + (under * v - poly p i 0Z) * poly q i k
let rec (left_none @ total) (rings : t list) (p : t list) (under : t) (k : t) (i : t) : {u : unit | left_with rings p under [] k i = 0Z} = left_with_def rings p under [] k i; poly_def [] i k; match rings with [] -> () | _ :: r -> left_none r p under k (i + 1Z)
let (weights @ total) (g : t) (c : t) (x : t) (y : t) : {u : unit | g * (y + c * x) = g * y + c * (g * x)} = ()
let rec (left_split @ total) (rings : t list) (p : t list) (under : t) (c : t) (q : t list) (k : t) (i : t) : {u : unit | left_with rings p under (c :: q) k i = left_with rings p under q (k + 1Z) i + c * left_over rings p under k i} =
  left_with_def rings p under (c :: q) k i; left_with_def rings p under q (k + 1Z) i; left_over_def rings p under k i; poly_def (c :: q) i k;
  match rings with [] -> () | v :: r -> left_split r p under c q k (i + 1Z); weights (under * v - poly p i 0Z) c (power i k) (poly q i (k + 1Z)); let _ : {u : unit | let a = left_over r p under k (i + 1Z) in let b = (under * v - poly p i 0Z) * power i k in c * (a + b) = c * a + c * b} = () in ()
let rec (none_at @ total) (rings : t list) (p : t list) (under : t) (g : {g : t | none_left rings p under g}) (k : {k : t | 0Z <= k && k <= g}) : {u : unit | left_over rings p under k 0Z = 0Z} =
  none_left_def rings p under g; if k = g then () else none_at rings p under (g - 1Z) k
[@@decreases if g < 0Z then 0Z else g + 1Z]
(* When nothing is left with 1, i, ... i^g, nothing is left with any polynomial of degree at most g. *)
let rec (none_with @ total) (rings : t list) (p : t list) (under : t) (g : {g : t | none_left rings p under g}) (q : t list) (k : {k : t | 0Z <= k && k + long q <= g + 1Z}) : {u : unit | left_with rings p under q k 0Z = 0Z} =
  long_def q; match q with [] -> left_none rings p under k 0Z | c :: r -> long_up r; left_split rings p under c r k 0Z; none_with rings p under g r (k + 1Z); none_at rings p under g k
let rec (left_is @ total) (rings : t list) (p : t list) (under : t) (q : t list) (i : t) : {u : unit | left_with rings p under q 0Z i = under * along rings q i - products p q i (i + long rings)} =
  let n = i + long rings in left_with_def rings p under q 0Z i; along_def rings q i; long_def rings; long_up rings; products_def p q i n; value_at p i; value_at q i;
  match rings with [] -> () | v :: r -> long_up r; left_is r p under q (i + 1Z); let _ : {u : unit | let a = at p i in let b = at q i in let l = along r q (i + 1Z) in (under * v - a) * b = under * (v * b) - a * b && under * (v * b + l) = under * (v * b) + under * l} = () in ()
let rec (no_more_is @ total) (p : t list) (m : {m : t | 0Z <= m}) : {u : unit | no_more_than p m === (long p <= m)} = no_more_than_def p m; long_def p; match p with [] -> () | _ :: r -> long_up r; if m = 0Z then () else no_more_is r (m - 1Z)
let (best_with @ total) (rings : t list) (g : {g : t | 0Z <= g}) (p : t list) (under : {v : t | is_best rings g p v}) (q : {q : t list | long q <= g + 1Z}) : {u : unit | under * along rings q 0Z = products p q 0Z (long rings) && long p <= g + 1Z && 0Z < under} =
  is_best_def rings g p under; none_with rings p under g q 0Z; left_is rings p under q 0Z; no_more_is p (g + 1Z)

let (best_long @ total) (rings : t list) (g : {g : t | 0Z <= g}) (p : t list) (under : {v : t | is_best rings g p v}) : {u : unit | long p <= g + 1Z && 0Z < under} = is_best_def rings g p under; no_more_is p (g + 1Z)

(* {1 The polynomial of the definition is such a one} *)

let[@def] rec power_of (k : t) : t list = if k <= 0Z then [ 1Z ] else 0Z :: power_of (k - 1Z)
[@@decreases if k <= 0Z then 0Z else k]
let rec (power_at @ total) (k : {k : t | 0Z <= k}) (i : t) : {u : unit | at (power_of k) i = power i k && long (power_of k) = k + 1Z} =
  power_of_def k; let p = power_of k in at_def p i; long_def p; power_def i k; at_def [] i; long_def []; if k = 0Z then () else power_at (k - 1Z) i
[@@decreases k]
let rec (over_is @ total) (rings : t list) (p : t list) (under : t) (k : {k : t | 0Z <= k}) (i : t) : {u : unit | left_over rings p under k i = left_with rings p under (power_of k) 0Z i} =
  left_over_def rings p under k i; left_with_def rings p under (power_of k) 0Z i; power_at k i; value_at (power_of k) i; match rings with [] -> () | _ :: r -> over_is r p under k (i + 1Z)
let rec (stage_leaves_none @ total) (rings : t list) (k : {k : t | 0Z <= k && k < long rings}) (g : {g : t | g <= k}) : {u : unit | let s = stage rings (long rings) k in none_left rings s.best s.under g} =
  let s = stage rings (long rings) k in none_left_def rings s.best s.under g;
  if g < 0Z then () else begin stage_leaves_none rings k (g - 1Z); over_is rings s.best s.under g 0Z; left_is rings s.best s.under (power_of g) 0Z; power_at g 0Z; nothing_more rings k (power_of g) end
[@@decreases if g < 0Z then 0Z else g + 1Z]
let (stage_is_best @ total) (rings : t list) (g : {g : t | 0Z <= g && g < long rings}) : {u : unit | let s = stage rings (long rings) g in is_best rings g s.best s.under} =
  let s = stage rings (long rings) g in is_best_def rings g s.best s.under; stage_told rings (long rings) g; is_stage_def s (long rings) g; no_more_is s.best (g + 1Z); stage_leaves_none rings g g

(* {1 The least sum of squares}  The sum of (u ring - p(i))^2, which is u^2 times that of (ring - p(i) / u)^2. *)

let[@def] rec misfit (rings : t list) (p : t list) (u_ : t) (i : t) : t = match rings with [] -> 0Z | v :: r -> let e = u_ * v - at p i in e * e + misfit r p u_ (i + 1Z)
(* w p - u q, which is 0 at each place where p / u and q / w agree. *)
let[@def] between (p : t list) (u_ : t) (q : t list) (w : t) : t list = added (times w p) (times (0Z - u_) q)
let (between_at @ total) (p : t list) (u_ : t) (q : t list) (w : t) (i : t) : {u : unit | at (between p u_ q w) i = w * at p i - u_ * at q i && (long (between p u_ q w) = long p || long (between p u_ q w) = long q)} =
  between_def p u_ q w; at_added (times w p) (times (0Z - u_) q) i; at_times w p i; at_times (0Z - u_) q i; long_times w p; long_times (0Z - u_) q; long_added (times w p) (times (0Z - u_) q)
let (square_of_two @ total) (w : t) (e : t) (d : t) : {u : unit | (w * e + d) * (w * e + d) = w * w * (e * e) + 2Z * w * (e * d) + d * d} =
  let x = w * e in Products.times_sum x d (x + d); Products.times_sum x d x; Products.times_sum x d d; Products.pairs_cross w e w e; Products.brackets w e d
let (one_ring @ total) (v : t) (u_ : t) (w : t) (a : t) (b : t) : {u : unit | let e = u_ * v - a in let f = w * v - b in let d = w * a - u_ * b in u_ * u_ * (f * f) = w * w * (e * e) + 2Z * w * (e * d) + d * d} =
  let e = u_ * v - a in let f = w * v - b in let d = w * a - u_ * b in Products.times_less (w * v) b u_; Products.times_less (u_ * v) a w; Products.put_first u_ w v; Products.pairs_cross u_ f u_ f;
  square_of_two w e d; Products.both_same (u_ * f) (w * e + d) (u_ * f) (w * e + d)
let (gathered @ total) (g : t) (x : t) (y : t) : {u : unit | g * (x + y) = g * x + g * y} = Products.times_sum x y g
let (one_more_ring @ total) (u_ : t) (w : t) (f : t) (g : t) (h : t) (a : t) (b : t) (c : t) (d : t) (first : {v : t | u_ * u_ * f = w * w * g + 2Z * w * h + d}) (p : {p : t | u_ * u_ * a = w * w * b + 2Z * w * c + p})
    (x : {x : t | x = f + a}) (y : {y : t | y = g + b}) (z : {z : t | z = c + h}) (s : {s : t | s = d + p}) : {u : unit | u_ * u_ * x = w * w * y + 2Z * w * z + s} =
  gathered (u_ * u_) f a; gathered (w * w) g b; gathered (2Z * w) c h; Products.times_same x (f + a) (u_ * u_); Products.times_same y (g + b) (w * w); Products.times_same z (c + h) (2Z * w)
let rec (misfits @ total) (rings : t list) (p : t list) (u_ : t) (q : t list) (w : t) (i : t) : {u : unit | let d = between p u_ q w in
    u_ * u_ * misfit rings q w i = w * w * misfit rings p u_ i + 2Z * w * left_with rings p u_ d 0Z i + products d d i (i + long rings)} =
  let d = between p u_ q w in misfit_def rings q w i; misfit_def rings p u_ i; left_with_def rings p u_ d 0Z i; long_def rings; long_up rings; products_def d d i (i + long rings);
  match rings with
  | [] -> ()
  | v :: r -> long_up r; misfits r p u_ q w (i + 1Z); between_at p u_ q w i; value_at p i; value_at d i; let a = at p i in let b = at q i in let e = u_ * v - a in let f = w * v - b in let g = w * a - u_ * b in
    one_ring v u_ w a b; power_def i 0Z; Products.times_same (poly p i 0Z) a 1Z; Products.both_same (u_ * v - poly p i 0Z) e (poly d i 0Z) g; Products.both_same (at d i) g (at d i) g;
    one_more_ring u_ w (f * f) (e * e) (e * g) (misfit r q w (i + 1Z)) (misfit r p u_ (i + 1Z)) (left_with r p u_ d 0Z (i + 1Z)) (g * g) 0Z (products d d (i + 1Z) (i + 1Z + long r)) (misfit rings q w i) (misfit rings p u_ i) (left_with rings p u_ d 0Z i) (products d d i (i + long rings))
let rec (all_0 @ total) (d : t list) (i : t) (n : {n : t | products d d i n = 0Z}) (k : {k : t | i <= k && k < n}) : {u : unit | at d k = 0Z} =
  products_def d d i n; squares_up d (i + 1Z) n; square_up (at d i); if k = i then () else all_0 d (i + 1Z) n k
[@@decreases if n <= i then 0Z else n - i]
(* For every polynomial q / w of degree at most g: its sum of squares is not smaller, and when it is as small the two agree at every place. *)
let (least_misfit @ total) (rings : t list) (g : {g : t | 0Z <= g}) (p : t list) (u_ : {v : t | is_best rings g p v}) (q : {q : t list | long q <= g + 1Z}) (w : {w : t | 0Z < w}) (j : {j : t | 0Z <= j && j < long rings}) :
    {u : unit | w * w * misfit rings p u_ 0Z <= u_ * u_ * misfit rings q w 0Z && (w * w * misfit rings p u_ 0Z < u_ * u_ * misfit rings q w 0Z || w * at p j = u_ * at q j)} =
  let d = between p u_ q w in best_long rings g p u_; between_at p u_ q w j; best_with rings g p u_ d; left_is rings p u_ d 0Z; misfits rings p u_ q w 0Z; squares_up d 0Z (long rings);
  if products d d 0Z (long rings) = 0Z then all_0 d 0Z (long rings) j else ()
(* Two such polynomials are one. *)
let (best_alone @ total) (rings : t list) (g : {g : t | 0Z <= g}) (p : t list) (u_ : {v : t | is_best rings g p v}) (q : t list) (w : {w : t | is_best rings g q w}) (j : {j : t | 0Z <= j && j < long rings}) : {u : unit | w * at p j = u_ * at q j} =
  best_long rings g q w; best_long rings g p u_; least_misfit rings g p u_ q w j; least_misfit rings g q w p u_ j

(* {1 A profile that is itself such a polynomial}  Nothing is changed. *)

let[@def] rec follows (rings : t list) (q : t list) (w : t) (i : t) : bool = match rings with [] -> true | v :: r -> w * v = at q i && follows r q w (i + 1Z)
let rec (no_misfit @ total) (rings : t list) (q : t list) (w : t) (i : {i : t | follows rings q w i}) : {u : unit | misfit rings q w i = 0Z} = follows_def rings q w i; misfit_def rings q w i; match rings with [] -> () | _ :: r -> no_misfit r q w (i + 1Z)
let rec (misfit_up @ total) (rings : t list) (p : t list) (u_ : t) (i : t) : {u : unit | 0Z <= misfit rings p u_ i} = misfit_def rings p u_ i; match rings with [] -> () | v :: r -> square_up (u_ * v - at p i); misfit_up r p u_ (i + 1Z)
let rec (fits_all @ total) (rings : t list) (p : t list) (u_ : t) (i : {i : t | misfit rings p u_ i = 0Z}) : {u : unit | follows rings p u_ i} =
  follows_def rings p u_ i; misfit_def rings p u_ i; match rings with [] -> () | v :: r -> square_up (u_ * v - at p i); misfit_up r p u_ (i + 1Z); fits_all r p u_ (i + 1Z)
let (unchanged @ total) (rings : {l : t list | match l with [] -> false | _ -> true}) (g : {g : t | 0Z <= g}) (p : t list) (u_ : {v : t | is_best rings g p v}) (q : {q : t list | long q <= g + 1Z}) (w : {w : t | 0Z < w && follows rings q w 0Z}) : {u : unit | follows rings p u_ 0Z} =
  long_def rings; (match rings with [] -> () | _ :: r -> long_up r); least_misfit rings g p u_ q w 0Z; no_misfit rings q w 0Z; misfit_up rings p u_ 0Z; let m = misfit rings p u_ 0Z in
  product_up w w; (if m = 0Z then () else product_up (w * w) m); fits_all rings p u_ 0Z

(* {1 The same number added to all rings} *)

let[@def] rec raised (rings : t list) (c : t) : t list = match rings with [] -> [] | v :: r -> v + c :: raised r c
let rec (raised_long @ total) (rings : t list) (c : t) : {u : unit | long (raised rings c) = long rings} = raised_def rings c; long_def rings; long_def (raised rings c); match rings with [] -> () | _ :: r -> raised_long r c
let rec (raised_over @ total) (rings : t list) (c : t) (p : t list) (u_ : t) (k : t) (i : t) : {u : unit | left_over (raised rings c) (added [ c * u_ ] p) u_ k i = left_over rings p u_ k i} =
  let q = added [ c * u_ ] p in raised_def rings c; left_over_def rings p u_ k i; left_over_def (raised rings c) q u_ k i;
  match rings with
  | [] -> ()
  | v :: r -> raised_over r c p u_ k (i + 1Z); value_at p i; value_at q i; at_added [ c * u_ ] p i; at_def [ c * u_ ] i; at_def [] i; let _ : {u : unit | u_ * (v + c) - (c * u_ + at p i) = u_ * v - at p i} = () in ()
let rec (raised_none @ total) (rings : t list) (c : t) (p : t list) (u_ : t) (g : {g : t | none_left rings p u_ g}) : {u : unit | none_left (raised rings c) (added [ c * u_ ] p) u_ g} =
  none_left_def rings p u_ g; none_left_def (raised rings c) (added [ c * u_ ] p) u_ g; if g < 0Z then () else begin raised_over rings c p u_ g 0Z; raised_none rings c p u_ (g - 1Z) end
[@@decreases if g < 0Z then 0Z else g + 1Z]
let (raised_best @ total) (rings : t list) (c : t) (g : {g : t | 0Z <= g}) (p : t list) (u_ : {v : t | is_best rings g p v}) : {u : unit | is_best (raised rings c) g (added [ c * u_ ] p) u_} =
  let q = added [ c * u_ ] p in is_best_def rings g p u_; is_best_def (raised rings c) g q u_; no_more_is p (g + 1Z); no_more_is q (g + 1Z); long_added [ c * u_ ] p; long_def [ c * u_ ]; long_def []; long_up p; raised_none rings c p u_ g
(* The lower number does not depend on the rings. *)
let rec (same_under @ total) (rings : t list) (other : t list) (n : t) (k : t) : {u : unit | let s = stage rings n k in let r = stage other n k in s.now === r.now && s.now_size = r.now_size && s.was === r.was && s.was_size = r.was_size && s.under = r.under} =
  stage_def rings n k; stage_def other n k;
  if k <= 0Z then begin first_stage_def rings n; first_stage_def other n end else begin same_under rings other n (k - 1Z); following_def (stage rings n (k - 1Z)) n; following_def (stage other n (k - 1Z)) n end
[@@decreases if k <= 0Z then 0Z else k]
let (over_that @ total) (g : {g : t | 0Z < g}) (x : t) (y : {y : t | g * x = g * y}) : {u : unit | x = y} = (let _ : {u : unit | g * (x - y) = g * x - g * y} = () in ())
let (raised_at @ total) (rings : t list) (c : t) (g : {g : t | 0Z <= g && g < long rings}) (j : {j : t | 0Z <= j && j < long rings}) : {u : unit | let n = long rings in let s = stage rings n g in let r = stage (raised rings c) n g in
    r.under = s.under && 0Z < s.under && at r.best j = at s.best j + c * s.under} =
  let n = long rings in let s = stage rings n g in let r = stage (raised rings c) n g in raised_long rings c; stage_is_best rings g; stage_is_best (raised rings c) g; same_under rings (raised rings c) n g;
  raised_best rings c g s.best s.under; let q = added [ c * s.under ] s.best in best_alone (raised rings c) g r.best r.under q s.under j; best_long rings g s.best s.under; at_added [ c * s.under ] s.best j; at_def [ c * s.under ] j; at_def [] j;
  over_that s.under (at r.best j) (at q j)
