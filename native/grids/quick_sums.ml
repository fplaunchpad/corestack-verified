(* Section 2: sums of areas between two whole numbers of a small unit, of which 18,446,744,073,709,551,616 make a square unit. Where both ends round to the same
   number, this is the answer, and else the fractions are used. By the same plan as quick_area.ml of native/shapes. *)
open Bigint
open Basic_spec
open Cell_spec
open Point_laws

type sums = { low_ : t; high_ : t }
let[@def transparent] fine (u : unit) : t = 18_446_744_073_709_551_616Z
let[@def transparent] holds_sum (f : fraction) (s : sums) (u : t) : bool = 0Z < f.d && s.low_ * f.d <= u * f.n && u * f.n <= s.high_ * f.d
let (sum_up @ total) (a : fraction) (b : {b : fraction | 0Z < a.d && 0Z < b.d}) (u : t) (p : {p : t | p * a.d <= u * a.n}) (q : {q : t | q * b.d <= u * b.n}) : {u_ : unit | (p + q) * (a.d * b.d) <= u * (a.n * b.d + b.n * a.d)} =
  scaled b.d (p * a.d) (u * a.n); scaled a.d (q * b.d) (u * b.n);
  let _ : {u_ : unit | (p + q) * (a.d * b.d) = b.d * (p * a.d) + a.d * (q * b.d) && u * (a.n * b.d + b.n * a.d) = b.d * (u * a.n) + a.d * (u * b.n)} = () in ()
let (added @ total) (a : fraction @ ghost) (s : {s : sums | holds_sum a s 18_446_744_073_709_551_616Z}) (b : fraction @ ghost) (r : {r : sums | holds_sum b r 18_446_744_073_709_551_616Z}) :
    {t_ : sums | holds_sum (plus a b) t_ 18_446_744_073_709_551_616Z && t_ === { low_ = s.low_ + r.low_; high_ = s.high_ + r.high_ }} =
  let z = { low_ = s.low_ + r.low_; high_ = s.high_ + r.high_ } in
  ghost_ (plus_def a b; product a.d b.d;
    if a.n = 0Z then begin product s.low_ a.d; product s.high_ a.d; product r.low_ b.d; scaled b.d z.low_ r.low_; scaled b.d r.high_ z.high_ end
    else if b.n = 0Z then begin product r.low_ b.d; product r.high_ b.d; scaled a.d z.low_ s.low_; scaled a.d s.high_ z.high_ end
    else begin
      sum_up a b 18_446_744_073_709_551_616Z s.low_ r.low_; let c = { n = 0Z - a.n; d = a.d } in let e = { n = 0Z - b.n; d = b.d } in sum_up c e 18_446_744_073_709_551_616Z (0Z - s.high_) (0Z - r.high_);
      let _ : {u : unit | (0Z - s.high_ + (0Z - r.high_)) * (a.d * b.d) = 0Z - z.high_ * (a.d * b.d) && 18_446_744_073_709_551_616Z * (c.n * b.d + e.n * a.d) = 0Z - 18_446_744_073_709_551_616Z * (a.n * b.d + b.n * a.d)} = () in () end);
  z
let (one_sum @ total) (f : {f : fraction | 0Z < f.d}) : {s : sums | holds_sum f s 18_446_744_073_709_551_616Z} =
  let v = 18_446_744_073_709_551_616Z * f.n in let q = v / f.d in if v mod f.d = 0Z then { low_ = q; high_ = q } else { low_ = q; high_ = q + 1Z }
let (no_sum @ total) (u : unit) : {s : sums | holds_sum (nothing ()) s 18_446_744_073_709_551_616Z} = ghost_ (nothing_def ()); { low_ = 0Z; high_ = 0Z }
let rec (sums_of @ total) (l : {l : cell list | Good_laws.all_good l}) : {s : sums | holds_sum (both_sum l) s 18_446_744_073_709_551_616Z} =
  ghost_ (both_sum_def l; Good_laws.all_good_def l);
  match l with
  | [] -> no_sum ()
  | c :: rest -> let s = sums_of rest in if in_both c then begin ghost_ (Good_laws.area_up c); let f = cell_area c in let r = one_sum f in added (ghost_ f) r (ghost_ (both_sum rest)) s end else s

(* {1 Rounding} *)

let (floors @ total) (p : t) (q : {q : t | 0Z < q}) (r : t) (s : {s : t | 0Z < s && p * s <= r * q}) : {u : unit | p / q <= r / s} =
  let a = p / q in let b = r / s in
  let _ : {u : unit | a * q <= p && r < (b + 1Z) * s} = () in
  scaled s (a * q) p; scaled q r ((b + 1Z) * s); product q s;
  let _ : {u : unit | s * (a * q) = (q * s) * a && q * ((b + 1Z) * s) = (q * s) * (b + 1Z)} = () in scaled (q * s) a (b + 1Z)
let (nearest_up @ total) (p : t) (q : {q : t | 0Z < q}) (r : t) (s : {s : t | 0Z < s && p * s <= r * q}) : {u : unit | nearest p q <= nearest r s} =
  nearest_def p q; nearest_def r s; let _ : {u : unit | (2Z * p + q) * (2Z * s) = 4Z * (p * s) + 2Z * (q * s) && (2Z * r + s) * (2Z * q) = 4Z * (r * q) + 2Z * (q * s)} = () in floors (2Z * p + q) (2Z * q) (2Z * r + s) (2Z * s)
