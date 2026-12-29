(* Section 2 quickly. The areas of the cells are added in whole parts of a small unit, 4,294,967,296 to the square unit, once with each part rounded down and once rounded up. When both
   sums give the same number of square centimetres, this is the answer, and else the fractions are added exactly. *)
open Bigint
open Shape_spec
open Cell_spec
open Point_laws
open Map_spec
open Good_laws

type sums = { low_ : t; high_ : t }
let[@def transparent] holds_sum (f : fraction) (s : sums) (u : t) : bool = 0Z < f.d && s.low_ * f.d <= u * f.n && u * f.n <= s.high_ * f.d
(* p / q <= r / s, for the lower and the upper sum of two fractions. *)
let (sum_up @ total) (a : fraction) (b : {b : fraction | 0Z < a.d && 0Z < b.d}) (u : t) (p : {p : t | p * a.d <= u * a.n}) (q : {q : t | q * b.d <= u * b.n}) : {u_ : unit | (p + q) * (a.d * b.d) <= u * (a.n * b.d + b.n * a.d)} =
  scaled b.d (p * a.d) (u * a.n); scaled a.d (q * b.d) (u * b.n);
  let _ : {u_ : unit | (p + q) * (a.d * b.d) = b.d * (p * a.d) + a.d * (q * b.d) && u * (a.n * b.d + b.n * a.d) = b.d * (u * a.n) + a.d * (u * b.n)} = () in ()
let (added @ total) (a : fraction @ ghost) (s : {s : sums | holds_sum a s 4_294_967_296Z}) (b : fraction @ ghost) (r : {r : sums | holds_sum b r 4_294_967_296Z}) : {t_ : sums | holds_sum (plus a b) t_ 4_294_967_296Z && t_ === { low_ = s.low_ + r.low_; high_ = s.high_ + r.high_ }} =
  let z = { low_ = s.low_ + r.low_; high_ = s.high_ + r.high_ } in
  ghost_ (plus_def a b; product a.d b.d;
    if a.n = 0Z then begin product s.low_ a.d; product s.high_ a.d; product r.low_ b.d; scaled b.d z.low_ r.low_; scaled b.d r.high_ z.high_ end
    else if b.n = 0Z then begin product r.low_ b.d; product r.high_ b.d; scaled a.d z.low_ s.low_; scaled a.d s.high_ z.high_ end
    else begin
      sum_up a b 4_294_967_296Z s.low_ r.low_; let c = { n = 0Z - a.n; d = a.d } in let e = { n = 0Z - b.n; d = b.d } in sum_up c e 4_294_967_296Z (0Z - s.high_) (0Z - r.high_);
      let _ : {u : unit | (0Z - s.high_ + (0Z - r.high_)) * (a.d * b.d) = 0Z - z.high_ * (a.d * b.d) && 4_294_967_296Z * (c.n * b.d + e.n * a.d) = 0Z - 4_294_967_296Z * (a.n * b.d + b.n * a.d)} = () in () end);
  z
let (one_sum @ total) (f : {f : fraction | 0Z < f.d}) : {s : sums | holds_sum f s 4_294_967_296Z} =
  let v = 4_294_967_296Z * f.n in let q = v / f.d in if v mod f.d = 0Z then { low_ = q; high_ = q } else { low_ = q; high_ = q + 1Z }
let rec (sums_of @ total) (fill : fill) (but : fill option) (l : {l : cell list | all_good l}) : {s : sums | holds_sum (area_sum fill but l) s 4_294_967_296Z} =
  ghost_ (area_sum_def fill but l; all_good_def l; none_yet_def ());
  match l with
  | [] -> { low_ = 0Z; high_ = 0Z }
  | c :: rest -> let s = sums_of fill but rest in if chosen fill but c then begin ghost_ (area_up c); let f = cell_area c in let r = one_sum f in added (ghost_ f) r (ghost_ (area_sum fill but rest)) s end else s

(* {1 Rounding} *)

(* The nearest number of square centimetres of [v] of [d] parts of a square unit. *)
let[@def transparent] nearest_cm2 (kk : t) (v : t) (d : t) : t = (2Z * (kk * v) + 100_000_000_000_000_000_000_000_000_000_000Z * d) / (2Z * (100_000_000_000_000_000_000_000_000_000_000Z * d))
let (floors @ total) (p : t) (q : {q : t | 0Z < q}) (r : t) (s : {s : t | 0Z < s && p * s <= r * q}) : {u : unit | p / q <= r / s} =
  let a = p / q in let b = r / s in
  let _ : {u : unit | a * q <= p && r < (b + 1Z) * s} = () in
  scaled s (a * q) p; scaled q r ((b + 1Z) * s); product q s;
  let _ : {u : unit | s * (a * q) = (q * s) * a && q * ((b + 1Z) * s) = (q * s) * (b + 1Z)} = () in scaled (q * s) a (b + 1Z)
let (floors_up @ total) (kk : {k : t | 0Z <= k}) (v : t) (d : {d : t | 0Z < d}) (w : t) (e : {e : t | 0Z < e && v * e <= w * d}) : {u : unit | nearest_cm2 kk v d <= nearest_cm2 kk w e} =
  let p = 2Z * (kk * v) + 100_000_000_000_000_000_000_000_000_000_000Z * d in let q = 2Z * (100_000_000_000_000_000_000_000_000_000_000Z * d) in let r = 2Z * (kk * w) + 100_000_000_000_000_000_000_000_000_000_000Z * e in let s = 2Z * (100_000_000_000_000_000_000_000_000_000_000Z * e) in
  Distance_laws.not_below kk (w * d - v * e);
  let _ : {u : unit | p * s = (4Z * 100_000_000_000_000_000_000_000_000_000_000Z) * (kk * (v * e)) + (2Z * 100_000_000_000_000_000_000_000_000_000_000Z * 100_000_000_000_000_000_000_000_000_000_000Z) * (d * e)} = () in
  let _ : {u : unit | r * q = (4Z * 100_000_000_000_000_000_000_000_000_000_000Z) * (kk * (w * d)) + (2Z * 100_000_000_000_000_000_000_000_000_000_000Z * 100_000_000_000_000_000_000_000_000_000_000Z) * (d * e)} = () in
  let _ : {u : unit | kk * (w * d - v * e) = kk * (w * d) - kk * (v * e)} = () in
  floors p q r s
let (is_cm2 @ total) (kx : t) (ky : t) (f : fraction) : {u : unit | in_cm2 kx ky f = nearest_cm2 (kx * ky) f.n f.d} = in_cm2_def kx ky f
let (quick_cm2 @ total) (fill : fill) (but : fill option) (kx : t) (ky : {k : t | 0Z <= kx * k}) (l : {l : cell list | all_good l}) : {r : t | r = in_cm2 kx ky (area_sum fill but l)} =
  let s = sums_of fill but l in let kk = kx * ky in let low = nearest_cm2 kk s.low_ 4_294_967_296Z in let high = nearest_cm2 kk s.high_ 4_294_967_296Z in
  if low = high then begin ghost_ (let f = area_sum fill but l in is_cm2 kx ky f; floors_up kk s.low_ 4_294_967_296Z f.n f.d; floors_up kk f.n f.d s.high_ 4_294_967_296Z); low end
  else in_cm2 kx ky (area_sum fill but l)
let (quick_repaired @ total) (fill : fill) (kx : t) (ky : {k : t | 0Z <= kx * k}) (o : outline) (l : corner list) : {r : t list | r === repaired fill kx ky o l} =
  let c = cells_of o in
  ghost_ (Area_laws.cells_good o; repaired_def fill kx ky o l; area_of_def fill None kx ky o; area_of_def Odd (Some fill) kx ky o; area_of_def fill (Some Odd) kx ky o);
  let area = quick_cm2 fill None kx ky c in let lost = quick_cm2 Odd (Some fill) kx ky c in let more = quick_cm2 fill (Some Odd) kx ky c in
  area :: lost :: more :: bit (all_alike c) :: points_in fill o l
