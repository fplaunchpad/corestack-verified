(* When a whole number is reached by the value of a gap, without a root. Both statements use this file. What it says about the real roots is proved in lean/,
   about these texts.

   A quarter that is not empty has a squared distance [n], and its value is [t] / [m]. An empty one has 0 for [t] and [m], and 1 for [n]. *)
open Bigint

let[@def] sign (x : t) : t = if 0Z < x then 1Z else if x < 0Z then 0Z - 1Z else 0Z
(* The sign of p √m + q √n: that of s(p) p^2 m + s(q) q^2 n. *)
let[@def] sign_two (p : t) (m : t) (q : t) (n : t) : t = sign (sign p * (p * p * m) + sign q * (q * q * n))
(* The sign of x + y, of which only the signs [s] and [u] are known, and that of x^2 - y^2, which is [d]. *)
let[@def] joined (s : t) (u : t) (d : t) : t = if 0Z <= s * u then sign (s + u) else s * d
(* The sign of p + q √m + r √n: p is compared with the other two. *)
let[@def] sign_three (p : t) (q : t) (m : t) (r : t) (n : t) : t =
  joined (sign p) (sign_two q m r n) (sign_two (p * p - q * q * m - r * r * n) 1Z (0Z - 2Z * (q * r)) (m * n))
(* The sign of p √k + q √l + r √m + s √n: the first two are compared with the last two. *)
let[@def] sign_four (p : t) (k : t) (q : t) (l : t) (r : t) (m : t) (s : t) (n : t) : t =
  joined (sign_two p k q l) (sign_two r m s n) (sign_three (p * p * k + q * q * l - r * r * m - s * s * n) (2Z * (p * q)) (k * l) (0Z - 2Z * (r * s)) (m * n))

(* c = 2 a v - (2 k - 1) b for the value v = t / m, times m. *)
let[@def] lead (a : t) (b : t) (k : t) (t_ : t) (m : t) : t = 2Z * (a * t_) - (2Z * k - 1Z) * (b * m)
(* What makes c / n whole, and 1 for an empty quarter. *)
let[@def] under (m : t) (n : t) : t = if m = 0Z then 1Z else m * n
(* The sum of c / √n over the quarters is not below 0. As 1 / √n is √n / n, it has the sign of the sum of c / n √n, times one common number. *)
let[@def] reaches (a : t) (b : t) (k : t) (t1 : t) (m1 : t) (n1 : t) (t2 : t) (m2 : t) (n2 : t) (t3 : t) (m3 : t) (n3 : t) (t4 : t) (m4 : t) (n4 : t) : bool =
  0Z <= sign_four (lead a b k t1 m1 * (under m2 n2 * under m3 n3 * under m4 n4)) n1 (lead a b k t2 m2 * (under m1 n1 * under m3 n3 * under m4 n4)) n2
    (lead a b k t3 m3 * (under m1 n1 * under m2 n2 * under m4 n4)) n3 (lead a b k t4 m4 * (under m1 n1 * under m2 n2 * under m3 n3)) n4
(* The largest whole number that is reached. *)
let[@def] is_largest (a : t) (b : t) (k : t) (t1 : t) (m1 : t) (n1 : t) (t2 : t) (m2 : t) (n2 : t) (t3 : t) (m3 : t) (n3 : t) (t4 : t) (m4 : t) (n4 : t) : bool =
  reaches a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 && not (reaches a b (k + 1Z) t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4)

(* A quarter: a distance of at least 1, and no value, with 0 for [t_] and [m], or the value [t_] / [m]. *)
let[@def] is_quarter (t_ : t) (m : t) (n : t) : bool = 1Z <= n && ((m = 0Z && t_ = 0Z) || 1Z <= m)
(* If [h] is reached and [k] is not above it, [k] is reached. *)
let[@def] falls_at (a : t) (b : t) (k : t) (t1 : t) (m1 : t) (n1 : t) (t2 : t) (m2 : t) (n2 : t) (t3 : t) (m3 : t) (n3 : t) (t4 : t) (m4 : t) (n4 : t) (h : t) : bool =
  not (1Z <= a && 1Z <= b && (is_quarter t1 m1 n1 && is_quarter t2 m2 n2 && is_quarter t3 m3 n3 && is_quarter t4 m4 n4) && k <= h && reaches a b h t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4) || reaches a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4
(* This holds for all whole numbers: Lean proves it, and rule_laws.ml takes it as a premise, a total function of this type. *)
type falls = (a : t) -> (b : t) -> (k : t) -> (t1 : t) -> (m1 : t) -> (n1 : t) -> (t2 : t) -> (m2 : t) -> (n2 : t) -> (t3 : t) -> (m3 : t) -> (n3 : t) -> (t4 : t) -> (m4 : t) -> (n4 : t) -> (h : t) -> {u : unit | falls_at a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h}
