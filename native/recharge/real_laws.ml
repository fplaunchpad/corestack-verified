(* The fractions of fraction_spec.ml are exact: each is a real number, and sums, differences and comparisons are those of the numbers. The real
   numbers are those of the solver and are there in proofs only. *)
open Bigint
open Fraction_spec
module R = Vox_real

let[@def transparent] real (n : t) : R.t @ ghost = ghost_ (R.of_bigint n)
let (times_is @ total) (a : t) (b : t) : {u : unit | real (a * b) === R.mul (real a) (real b)} @ ghost = ghost_ ()
(* The number n / d. *)
let[@def] value (f : fraction) : R.t @ ghost = ghost_ (R.div (real f.n) (real f.d))
let (value_is @ total) (f : fraction) : {u : unit | R.mul (value f) (real f.d) === real f.n && R.lt (real 0Z) (real f.d)} @ ghost = ghost_ (value_def f)
(* A number is known by what it gives times a number above 0. *)
let (by_times @ total) (x : R.t) (y : R.t) (d : {d : R.t | R.lt (real 0Z) d && R.mul x d === R.mul y d}) : {u : unit | x === y} @ ghost = ghost_ ()
let (less_times @ total) (x : R.t) (y : R.t) (d : {d : R.t | R.lt (real 0Z) d}) : {u : unit | R.lt x y === R.lt (R.mul x d) (R.mul y d)} @ ghost = ghost_ ()
let (above_times @ total) (d : {d : R.t | R.lt (real 0Z) d}) (e : {e : R.t | R.lt (real 0Z) e}) : {u : unit | R.lt (real 0Z) (R.mul d e)} @ ghost = ghost_ ()

let (less_is @ total) (a : fraction) (b : fraction) : {u : unit | less a b === R.lt (value a) (value b)} @ ghost = ghost_ (
  less_def a b; value_is a; value_is b; let x = value a in let y = value b in let d = real a.d in let e = real b.d in
  let g : t = a.d in let h : t = b.d in
  above_times d e; less_times x y (R.mul d e);
  times_is a.n h; times_is b.n g;
  let _ : {u : unit | R.mul x (R.mul d e) === R.mul (R.mul x d) e && R.mul y (R.mul d e) === R.mul (R.mul y e) d} = () in ())
let (plus_is @ total) (a : fraction) (b : fraction) : {u : unit | value (plus a b) === R.add (value a) (value b)} @ ghost = ghost_ (
  let c = plus a b in plus_def a b; times_def a.d b.d; value_is a; value_is b; value_is c; let x = value a in let y = value b in let d = real a.d in let e = real b.d in
  let g : t = a.d in let h : t = b.d in times_is a.n h; times_is b.n g; times_is g h; above_times d e;
  let _ : {u : unit | R.mul (R.add x y) (R.mul d e) === R.add (R.mul (R.mul x d) e) (R.mul (R.mul y e) d)} = () in by_times (value c) (R.add x y) (R.mul d e))
let (minus_is @ total) (a : fraction) (b : fraction) : {u : unit | value (minus a b) === R.sub (value a) (value b)} @ ghost = ghost_ (
  let c = minus a b in minus_def a b; times_def a.d b.d; value_is a; value_is b; value_is c; let x = value a in let y = value b in let d = real a.d in let e = real b.d in
  let g : t = a.d in let h : t = b.d in times_is a.n h; times_is b.n g; times_is g h; above_times d e;
  let _ : {u : unit | R.mul (R.sub x y) (R.mul d e) === R.sub (R.mul (R.mul x d) e) (R.mul (R.mul y e) d)} = () in by_times (value c) (R.sub x y) (R.mul d e))
let (middle_is @ total) (a : fraction) (b : fraction) : {u : unit | R.mul (real 2Z) (value (middle a b)) === R.add (value a) (value b)} @ ghost = ghost_ (
  let c = middle a b in let p = plus a b in middle_def a b; plus_def a b; times_def a.d b.d; times_def 2Z (times a.d b.d); plus_is a b; value_is c; value_is p;
  let g : t = c.d in let h : t = p.d in let _ : {u : unit | g = 2Z * h && c.n = p.n} = () in times_is 2Z h; by_times (R.mul (real 2Z) (value c)) (value p) (real h))
let (whole_is @ total) (n : t) : {u : unit | value (whole n) === real n} @ ghost = ghost_ (whole_def n; value_is (whole n))
let (scaled_is @ total) (k : t) (a : fraction) : {u : unit | value (scaled k a) === R.mul (real k) (value a)} @ ghost = ghost_ (
  scaled_def k a; value_is a; value_is (scaled k a); times_is k a.n; by_times (value (scaled k a)) (R.mul (real k) (value a)) (real a.d))
let (over_is @ total) (a : fraction) (k : above) : {u : unit | R.mul (value (over a k)) (real k) === value a} @ ghost = ghost_ (
  let c = over a k in over_def a k; times_def a.d k; value_is a; value_is c; let d : t = a.d in let e : t = k in times_is d e; by_times (R.mul (value c) (real k)) (value a) (real d))

(* The nearest whole number: it is at most v + 1/2, and the next one is above that. So a half goes up. *)
let[@def] is_nearest (v : t) (x : R.t) : bool @ ghost = ghost_ (R.le (real (2Z * v - 1Z)) (R.mul (real 2Z) x) && R.lt (R.mul (real 2Z) x) (real (2Z * v + 1Z)))
let (nearest_is @ total) (a : fraction) : {u : unit | is_nearest (nearest a) (value a)} @ ghost = ghost_ (
  let v = nearest a in let d : t = a.d in nearest_def a; is_nearest_def v (value a); value_is a;
  let e = 2Z * d in let q = (2Z * a.n + d) / e in let _ : {u : unit | q * e <= 2Z * a.n + d && 2Z * a.n + d < q * e + e && q = v} = () in
  let _ : {u : unit | q * e = 2Z * v * d} = () in
  let _ : {u : unit | (2Z * v - 1Z) * d <= 2Z * a.n && 2Z * a.n < (2Z * v + 1Z) * d} = () in
  let x = value a in times_is (2Z * v - 1Z) d; times_is (2Z * v + 1Z) d; times_is 2Z a.n;
  let _ : {u : unit | R.mul (R.mul (real 2Z) x) (real d) === real (2Z * a.n)} = () in
  less_times (R.mul (real 2Z) x) (real (2Z * v + 1Z)) (real d); less_times (R.mul (real 2Z) x) (real (2Z * v - 1Z)) (real d))
let (one_nearest @ total) (x : R.t) (v : {v : t | is_nearest v x}) (w : {w : t | is_nearest w x}) : {u : unit | v = w} @ ghost = ghost_ (is_nearest_def v x; is_nearest_def w x)
