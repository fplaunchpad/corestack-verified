(* The search for the value of a gap ends at the largest number that is reached, whatever the first guess is. *)
open Bigint
open Root_plain
open Gaps_spec

(* {1 Signs}  When no term is below 0 the sum is not, and when none is above 0 and one is below, the sum is below 0. *)

let (sign_is @ total) (x : t) : {u : unit | (0Z < x) === (sign x = 1Z) && (x < 0Z) === (sign x = -1Z) && (x = 0Z) === (sign x = 0Z)} = sign_def x
let (term @ total) (p : t) (m : {m : t | 1Z <= m}) : {u : unit | let v = sign p * (p * p * m) in (0Z < p) === (0Z < v) && (p < 0Z) === (v < 0Z)} =
  sign_is p; if p = 0Z then () else begin let _ : {u : unit | 1Z <= p * p} = () in let _ : {u : unit | 1Z <= p * p * m} = () in () end
let (two_up @ total) (p : {p : t | 0Z <= p}) (m : {m : t | 1Z <= m}) (q : {q : t | 0Z <= q}) (n : {n : t | 1Z <= n}) : {u : unit | 0Z <= sign_two p m q n} =
  sign_two_def p m q n; term p m; term q n; sign_is (sign p * (p * p * m) + sign q * (q * q * n))
let (two_down @ total) (p : {p : t | p <= 0Z}) (m : {m : t | 1Z <= m}) (q : {q : t | q <= 0Z}) (n : {n : t | 1Z <= n}) : {u : unit | sign_two p m q n = (if p = 0Z && q = 0Z then 0Z else -1Z)} =
  sign_two_def p m q n; term p m; term q n; sign_is (sign p * (p * p * m) + sign q * (q * q * n))
let (joined_up @ total) (s : {s : t | 0Z <= s}) (u : {u : t | 0Z <= u}) (d : t) : {u' : unit | 0Z <= joined s u d} = joined_def s u d; sign_is (s + u); let _ : {u' : unit | 0Z <= s * u} = () in ()
let (joined_down @ total) (s : {s : t | s <= 0Z}) (u : {u : t | u <= 0Z && s + u < 0Z}) (d : t) : {u' : unit | joined s u d < 0Z} = joined_def s u d; sign_is (s + u); let _ : {u' : unit | 0Z <= s * u} = () in ()
let (four_up @ total) (p : {p : t | 0Z <= p}) (k : {k : t | 1Z <= k}) (q : {q : t | 0Z <= q}) (l : {l : t | 1Z <= l}) (r : {r : t | 0Z <= r}) (m : {m : t | 1Z <= m}) (s : {s : t | 0Z <= s}) (n : {n : t | 1Z <= n}) : {u : unit | 0Z <= sign_four p k q l r m s n} =
  sign_four_def p k q l r m s n; two_up p k q l; two_up r m s n; joined_up (sign_two p k q l) (sign_two r m s n) (sign_three (p * p * k + q * q * l - r * r * m - s * s * n) (2Z * (p * q)) (k * l) (0Z - 2Z * (r * s)) (m * n))
let (four_down @ total) (p : {p : t | p <= 0Z}) (k : {k : t | 1Z <= k}) (q : {q : t | q <= 0Z}) (l : {l : t | 1Z <= l}) (r : {r : t | r <= 0Z}) (m : {m : t | 1Z <= m}) (s : {s : t | s <= 0Z && p + q + r + s < 0Z}) (n : {n : t | 1Z <= n}) : {u : unit | sign_four p k q l r m s n < 0Z} =
  sign_four_def p k q l r m s n; two_down p k q l; two_down r m s n; joined_down (sign_two p k q l) (sign_two r m s n) (sign_three (p * p * k + q * q * l - r * r * m - s * s * n) (2Z * (p * q)) (k * l) (0Z - 2Z * (r * s)) (m * n))

(* {1 The two ends of the search} *)

(* A quarter as [nearest_in] gives it. *)
let[@def] is_part (p : best) : bool = 1Z <= p.n && ((p.many = 0Z && p.top = 0Z) || 1Z <= p.many)
let[@def] are_parts (f : four) : bool = is_part f.p1 && is_part f.p2 && is_part f.p3 && is_part f.p4
let (under_up @ total) (p : {p : best | is_part p}) : {u : unit | 1Z <= under p.many p.n} = is_part_def p; under_def p.many p.n; if p.many = 0Z then () else (let _ : {u : unit | 1Z <= p.many * p.n} = () in ())
let (three_up @ total) (x : {x : t | 1Z <= x}) (y : {y : t | 1Z <= y}) (z : {z : t | 1Z <= z}) : {u : unit | 1Z <= x * y * z} = let _ : {u : unit | 1Z <= x * y} = () in ()
let (times_up @ total) (c : t) (w : {w : t | 1Z <= w}) : {u : unit | (0Z <= c) === (0Z <= c * w) && (c < 0Z) === (c * w < 0Z) && (c = 0Z) === (c * w = 0Z)} =
  if 0Z < c then (let _ : {u : unit | 1Z <= c * w} = () in ()) else if c < 0Z then (let _ : {u : unit | c * w <= -1Z} = () in ()) else ()
(* For [m] with a |t| < m the number c is not below 0 at - m, and at m it is below 0 but for an empty quarter. *)
let (lead_ends @ total) (a : {a : t | 1Z <= a}) (b : {b : t | 1Z <= b}) (p : {p : best | is_part p}) (m : {m : t | 1Z <= m && a * p.top < m && 0Z - m < a * p.top}) :
    {u : unit | 0Z <= lead a b (0Z - m) p.top p.many && (if p.many = 0Z then lead a b m p.top p.many = 0Z else lead a b m p.top p.many < 0Z)} =
  is_part_def p; lead_def a b (0Z - m) p.top p.many; lead_def a b m p.top p.many; let e = ghost_ (b * p.many) in
  if p.many = 0Z then () else begin let _ : {u : unit | 1Z <= e} = () in let _ : {u : unit | 2Z * m - 1Z <= (2Z * m - 1Z) * e} = () in let _ : {u : unit | 2Z * m + 1Z <= (2Z * m + 1Z) * e} = () in () end
let (within @ total) (a : {a : t | 1Z <= a}) (v : t) (all : {s : t | size_of v <= s}) : {u : unit | a * v < a * all + 1Z && 0Z - (a * all + 1Z) < a * v} =
  size_of_def v; let _ : {u : unit | 0Z <= a * (all - v) && 0Z <= a * (all + v)} = () in ()
let (ends @ total) (a : {a : t | 1Z <= a}) (b : {b : t | 1Z <= b}) (f : {f : four | are_parts f && not (all_empty f)}) : {u : unit | let m = widest a f in 1Z <= m && reached a b f (0Z - m) && not (reached a b f m)} =
  are_parts_def f; all_empty_def f; let m = widest a f in widest_def a f; reached_def a b f m; reached_def a b f (0Z - m); let p1 = f.p1 in let p2 = f.p2 in let p3 = f.p3 in let p4 = f.p4 in
  size_of_def p1.top; size_of_def p2.top; size_of_def p3.top; size_of_def p4.top; let all = size_of p1.top + size_of p2.top + size_of p3.top + size_of p4.top in
  let _ : {u : unit | 0Z <= a * all} = () in within a p1.top all; within a p2.top all; within a p3.top all; within a p4.top all; lead_ends a b p1 m; lead_ends a b p2 m; lead_ends a b p3 m; lead_ends a b p4 m;
  let u1 = under p1.many p1.n in let u2 = under p2.many p2.n in let u3 = under p3.many p3.n in let u4 = under p4.many p4.n in under_up p1; under_up p2; under_up p3; under_up p4;
  three_up u2 u3 u4; three_up u1 u3 u4; three_up u1 u2 u4; three_up u1 u2 u3; is_part_def p1; is_part_def p2; is_part_def p3; is_part_def p4; let k = 0Z - m in
  reaches_def a b m p1.top p1.many p1.n p2.top p2.many p2.n p3.top p3.many p3.n p4.top p4.many p4.n; reaches_def a b k p1.top p1.many p1.n p2.top p2.many p2.n p3.top p3.many p3.n p4.top p4.many p4.n;
  let c1 = lead a b k p1.top p1.many in let c2 = lead a b k p2.top p2.many in let c3 = lead a b k p3.top p3.many in let c4 = lead a b k p4.top p4.many in
  times_up c1 (u2 * u3 * u4); times_up c2 (u1 * u3 * u4); times_up c3 (u1 * u2 * u4); times_up c4 (u1 * u2 * u3); four_up (c1 * (u2 * u3 * u4)) p1.n (c2 * (u1 * u3 * u4)) p2.n (c3 * (u1 * u2 * u4)) p3.n (c4 * (u1 * u2 * u3)) p4.n;
  let c1 = lead a b m p1.top p1.many in let c2 = lead a b m p2.top p2.many in let c3 = lead a b m p3.top p3.many in let c4 = lead a b m p4.top p4.many in
  times_up c1 (u2 * u3 * u4); times_up c2 (u1 * u3 * u4); times_up c3 (u1 * u2 * u4); times_up c4 (u1 * u2 * u3); four_down (c1 * (u2 * u3 * u4)) p1.n (c2 * (u1 * u3 * u4)) p2.n (c3 * (u1 * u2 * u4)) p3.n (c4 * (u1 * u2 * u3)) p4.n

(* {1 The search} *)

let rec (sought @ total) (a : t) (b : t) (f : four) (lo : t) (hi : {hi : t | lo < hi && reached a b f lo && not (reached a b f hi)}) (guess : t) (step : t) :
    {u : unit | let k = seek a b f lo hi guess step in reached a b f k && not (reached a b f (k + 1Z))} =
  seek_def a b f lo hi guess step;
  if hi <= lo + 1Z then ()
  else begin
    let k = if lo < guess && guess < hi then guess else (lo + hi) / 2Z in let _ : {u : unit | lo < k && k < hi} = () in
    if reached a b f k then sought a b f k hi (k + step) (2Z * step) else sought a b f lo k (k - step) (2Z * step)
  end
[@@decreases if hi <= lo then 0Z else hi - lo]
let (filled_right @ total) (a : {a : t | 1Z <= a}) (b : {b : t | 1Z <= b}) (f : {f : four | are_parts f && not (all_empty f)}) :
    {u : unit | is_largest a b (filled a b f) f.p1.top f.p1.many f.p1.n f.p2.top f.p2.many f.p2.n f.p3.top f.p3.many f.p3.n f.p4.top f.p4.many f.p4.n} =
  let k = filled a b f in filled_def a b f; let m = widest a f in ends a b f; sought a b f (0Z - m) m (about a b f (1_000_000_000Z * b < m)) 1Z; reached_def a b f k; reached_def a b f (k + 1Z);
  is_largest_def a b k f.p1.top f.p1.many f.p1.n f.p2.top f.p2.many f.p2.n f.p3.top f.p3.many f.p3.n f.p4.top f.p4.many f.p4.n
