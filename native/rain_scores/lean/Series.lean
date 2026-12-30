import Rain
import Edge

/-! ln G in whole numbers: the logarithm of the exact quotient, the rounding of the series and of the exponent. -/
namespace Rain
open Real Set MeasureTheory ProbabilityTheory
open Spei (U W)
open Spei.Vox (one36 one60 series ln_long ln_up ln_of far_top far_low many_terms exponent_for ln_gamma)

/-! ### Over the real numbers -/
lemma part_exp {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (n : ℕ) : part a y 0 n ≤ exp y := by
  have k : ∀ n j, part a y j n ≤ Spei.nest y (fun j => j + 1) j n := by
    intro n; induction n with
    | zero => intro j; simp [part, Spei.nest]
    | succ n ih =>
      intro j; rw [part, Spei.nest]
      have := ih (j + 1); have p := part_ge ha hy n (j + 1)
      have c : y / (a + ((j + 1 : ℕ) : ℝ)) ≤ y / ((j + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left hy (by positivity) (by linarith)
      have c0 : 0 ≤ y / ((j + 1 : ℕ) : ℝ) := by positivity
      have := mul_le_mul c this (by linarith) c0
      linarith
  have e := Spei.nest_expo y n 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add] at e
  exact (k n 0).trans (e ▸ Real.sum_le_exp_of_nonneg hy (n + 1))

lemma e33 : exp (-33) ≤ 47 / 10 ^ 16 := by
  rw [exp_neg, show (47:ℝ) / 10 ^ 16 = (10 ^ 16 / 47)⁻¹ by norm_num]; refine inv_anti₀ (by positivity) ?_
  have e : exp 33 = exp 1 ^ 33 := by rw [← exp_nat_mul]; norm_num
  rw [e]; calc (10:ℝ) ^ 16 / 47 ≤ 2.71828 ^ 33 := by norm_num
    _ ≤ _ := by gcongr; have := exp_one_gt_d9; linarith

/-- Beyond the split point ln G is 0 but for 5 / 10^15. -/
lemma ln_far {a y : ℝ} (ha : 0 < a) (h : 7 / 5 * a + 66 ≤ y) : 0 < P a y ∧ -(5 / 10 ^ 15) ≤ log (P a y) ∧ log (P a y) ≤ 0 := by
  have t := split_far ha h
  have s := e33
  have u : P a y ≤ 1 := cdf_le_one _ _
  have p : 0 < P a y := by linarith [show (47:ℝ) / 10 ^ 16 ≤ 1 / 2 by norm_num]
  refine ⟨p, ?_, log_nonpos p.le u⟩
  have k := one_sub_inv_le_log_of_pos p
  have : (P a y)⁻¹ ≤ 1 + 5 / 10 ^ 15 := by
    rw [inv_le_comm₀ p (by positivity)]
    calc (1 + 5 / 10 ^ 15 : ℝ)⁻¹ ≤ 1 - 47 / 10 ^ 16 := by norm_num
      _ ≤ _ := by linarith
  linarith

/-- The series for a shape a little below. -/
lemma ln_series {a s r : ℝ} {n : ℕ} (ha : 0 < a) (h1 : a ≤ s) (h2 : s ≤ a * (1 + 1 / 10 ^ 24)) (hr : 0 ≤ r) (hn : 2 * (r * s) ≤ n) (n6 : n + 60 ≤ 10 ^ 6) :
    0 ≤ log (T s (r * s) 0) - log (part a (r * a) 0 (n + 60)) ∧ log (T s (r * s) 0) - log (part a (r * a) 0 (n + 60)) ≤ 2 / 10 ^ 18 := by
  have s0 : 0 < s := by linarith
  have rs : 0 ≤ r * s := by positivity
  have p := part_ge ha (mul_nonneg hr ha.le) (n + 60) 0
  have p' := part_ge s0 rs (n + 60) 0
  obtain ⟨k1, k2⟩ := part_shape ha h1 hr (n + 60) 0
  have t1 := part_le s0 rs (n + 60) 0
  have t2 := T_le s0 rs 60 n 0 (by push_cast; linarith)
  have q : 0 < s / a := by positivity
  constructor
  · exact sub_nonneg.mpr (log_le_log (by linarith) (k1.trans t1))
  · have l1 := log_le_log (by linarith : 0 < T s (r * s) 0) t2
    have l2 := log_le_log (by linarith : 0 < part s (r * s) 0 (n + 60)) k2
    rw [log_mul (by linarith) (by positivity)] at l1
    rw [log_mul (by positivity) (by linarith), log_pow] at l2
    have l3 := log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / 2 ^ 60 by positivity)
    have l4 := log_le_sub_one_of_pos q
    have l5 : s / a - 1 ≤ 1 / 10 ^ 24 := by rw [div_sub_one ha.ne', div_le_iff₀ ha]; linarith
    have l6 : ((n + 60 : ℕ) : ℝ) ≤ 10 ^ 6 := by exact_mod_cast n6
    have l7 : ((n + 60 : ℕ) : ℝ) * log (s / a) ≤ 10 ^ 6 * (1 / 10 ^ 24) := mul_le_mul l6 (by linarith) (log_nonneg ((one_le_div ha).mpr h1)) (by positivity)
    have l8 : (1:ℝ) / 2 ^ 60 ≤ 9 / 10 ^ 19 := by norm_num
    have l9 : (10:ℝ) ^ 6 * (1 / 10 ^ 24) + 9 / 10 ^ 19 ≤ 2 / 10 ^ 18 := by norm_num
    linarith

/-- ln G for the shape s, from a shape a that is a little below. -/
theorem ln_near {a s r w : ℝ} {n m : ℕ} (ha : 1 / 30 ≤ a) (h1 : a ≤ s) (h2 : s ≤ a * (1 + 1 / 10 ^ 24)) (h3 : s ≤ 10100) (hr : 0 < r) (hw : w = 7 / 5 + 66 / a)
    (hl : |log (r / w) + (w - r)| ≤ 3000) (hn : 2 * (r * s) ≤ n) (hm : 2 * (w * s) ≤ m) (n6 : n + 60 ≤ 10 ^ 6) (m6 : m + 60 ≤ 10 ^ 6) :
    0 < P s (r * s) ∧ |a * (log (r / w) + (w - r)) + (log (part a (r * a) 0 (n + 60)) - log (part a (w * a) 0 (m + 60))) - log (P s (r * s))| ≤ 51 / 10 ^ 16 := by
  have a0 : 0 < a := by linarith
  have s0 : 0 < s := by linarith
  have w0 : 0 < w := by rw [hw]; positivity
  have far : 7 / 5 * s + 66 ≤ w * s := by
    have k2 : 66 ≤ 66 / a * s := by rw [div_mul_eq_mul_div, le_div_iff₀ a0]; linarith
    rw [hw]; linarith
  obtain ⟨p, f1, f2⟩ := ln_far s0 far
  have q := P_quotient s0 (mul_pos hr s0) (mul_pos w0 s0)
  rw [mul_div_mul_right r w s0.ne', show s * log (r / w) + (w * s - r * s) = s * (log (r / w) + (w - r)) by ring] at q
  have t1 := T_ge s0 (mul_pos hr s0).le 0
  have t2 := T_ge s0 (mul_pos w0 s0).le 0
  have tp : 0 < T s (r * s) 0 / T s (w * s) 0 := div_pos (by linarith) (by linarith)
  refine ⟨by rw [q]; positivity, ?_⟩
  rw [q, log_mul (by positivity) p.ne', log_mul (exp_pos _).ne' tp.ne', log_exp, log_div (x := T s (r * s) 0) (by linarith) (by linarith)]
  have x := ln_series a0 h1 h2 hr.le hn n6
  have z := ln_series a0 h1 h2 w0.le hm m6
  have e1 : |(s - a) * (log (r / w) + (w - r))| ≤ 10100 / 10 ^ 24 * 3000 := by
    rw [abs_mul]; refine mul_le_mul ?_ hl (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by linarith)]; nlinarith
  have e2 := abs_le.mp e1
  have c : (10100:ℝ) / 10 ^ 24 * 3000 + 2 / 10 ^ 18 + 2 / 10 ^ 18 + 5 / 10 ^ 15 ≤ 51 / 10 ^ 16 := by norm_num
  have e3 : s * (log (r / w) + (w - r)) = a * (log (r / w) + (w - r)) + (s - a) * (log (r / w) + (w - r)) := by ring
  rw [e3, abs_le]; constructor <;> linarith [x.1, x.2, z.1, z.2, e2.1, e2.2]

/-! ### In whole numbers -/
lemma W_one : ((one36 : ℤ) : ℝ) = W := Spei.one_real
lemma one36_pos : 0 < one36 := Spei.one_pos

lemma series_zero (p q a j : ℤ) : series p q a j 0 = one60 := by rw [series]; simp
lemma series_succ (p q a j : ℤ) (n : ℕ) : series p q a j ((n + 1 : ℕ) : ℤ) = one60 + p * a * series p q a (j + 1) n / (q * (a + one36 * j)) := by
  rw [series, dif_neg (by push_cast; omega)]; congr 4; push_cast; ring
theorem series_near (p q a : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (ha : 0 < a) (n : ℕ) : ∀ j : ℕ, let t := part (a / W) ((p : ℝ) / q * (a / W)) j n
    (series p q a (j + 1) n : ℝ) ≤ t * U ∧ t * U ≤ series p q a (j + 1) n + t := by
  have hW := Spei.W_pos
  have q' : (0:ℝ) < q := by exact_mod_cast hq
  have a' : (0:ℝ) < a := by exact_mod_cast ha
  have p' : (0:ℝ) ≤ p := by exact_mod_cast hp
  induction n with
  | zero => intro j; simp [series_zero, part, Spei.two_real]
  | succ n ih =>
    intro j
    obtain ⟨i1, i2⟩ := ih (j + 1)
    have d0 : 0 < q * (a + one36 * ((j : ℤ) + 1)) := by have := one36_pos; positivity
    have d1 : (0:ℝ) < ((q * (a + one36 * ((j : ℤ) + 1)) : ℤ) : ℝ) := by exact_mod_cast d0
    simp only [part]; rw [series_succ]
    have co : (p : ℝ) / q * (a / W) / (a / W + ((j + 1 : ℕ) : ℝ)) = (p * a : ℤ) / ((q * (a + one36 * ((j : ℤ) + 1)) : ℤ) : ℝ) := by
      push_cast; rw [W_one]; field_simp
    rw [co]
    have pa : 0 ≤ p * a := by positivity
    have pa' : (0:ℝ) ≤ ((p * a : ℤ) : ℝ) := by exact_mod_cast pa
    generalize p * a = c at *
    generalize q * (a + one36 * ((j : ℤ) + 1)) = d at *
    push_cast at i1 i2 ⊢
    rw [Spei.two_real]
    generalize part (a / W) ((p : ℝ) / q * (a / W)) (j + 1) n = t at *
    generalize series p q a ((j : ℤ) + 1 + 1) n = o at *
    have f1 : ((c * o / d : ℤ) : ℝ) ≤ (c : ℝ) * o / d := by have := Spei.div_le (c * o) d d0; push_cast at this; exact this
    have f2 : (c : ℝ) * o / d < ((c * o / d : ℤ) : ℝ) + 1 := by have := Spei.lt_div (c * o) d d0; push_cast at this; exact this
    have c0 : (0:ℝ) ≤ c / d := by positivity
    have g1 := mul_le_mul_of_nonneg_left i1 c0
    have g2 := mul_le_mul_of_nonneg_left i2 c0
    have e : (c : ℝ) * o / d = c / d * o := by ring
    rw [e] at f1 f2
    constructor <;> nlinarith
/-- The logarithm of the sum that is worked out. -/
lemma ln_rounded {S t : ℝ} (t1 : 1 ≤ t) (h1 : S ≤ t * U) (h2 : t * U ≤ S + t) : 0 < S ∧ |log S - (log t + log U)| ≤ 1 / 10 ^ 50 := by
  have hU := Spei.U_pos
  have t0 : 0 < t := by linarith
  have k : t * U * (1 - 1 / U) ≤ S := by
    have : t * U * (1 - 1 / U) = t * U - t := by field_simp
    linarith
  have u : 1 / U ≤ 1 / 10 ^ 55 := by unfold U; norm_num
  have v : (0:ℝ) < 1 - 1 / U := by linarith [show (1:ℝ) / 10 ^ 55 ≤ 1 / 2 by norm_num]
  have S0 : 0 < S := lt_of_lt_of_le (by positivity) k
  refine ⟨S0, ?_⟩
  have l1 := log_le_log S0 h1
  have l2 := log_le_log (by positivity) k
  rw [log_mul (by positivity) v.ne'] at l2
  rw [log_mul t0.ne' hU.ne'] at l1 l2
  have l3 := one_sub_inv_le_log_of_pos v
  have l4 : (1 - 1 / U)⁻¹ ≤ 1 + 1 / 10 ^ 50 := by
    rw [inv_le_comm₀ v (by positivity)]
    calc (1 + 1 / 10 ^ 50 : ℝ)⁻¹ ≤ 1 - 1 / 10 ^ 55 := by norm_num
      _ ≤ _ := by linarith
  rw [abs_le]; constructor <;> linarith [show (0:ℝ) ≤ 1 / 10 ^ 50 by positivity]

/-- The long logarithm takes numbers up to 2^30000 apart. -/
theorem ln_long_near (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (h : p < 2 ^ (30000 + 1) * q) (h2 : q < 2 ^ (30000 + 1) * p) :
    |(ln_long p q : ℝ) / W - log ((p : ℝ) / q)| ≤ 1 / 10 ^ 29 := by
  have hW := Spei.W_pos
  have k : |(ln_long p q : ℝ) - log ((p : ℝ) / q) * W| ≤ 25 + 40 * ((30000 : ℕ) : ℝ) := by
    unfold ln_long; split_ifs with s
    · exact_mod_cast Spei.ln_up_near 30000 p q hq s h
    · have := Spei.ln_up_near 30000 q p hp (by omega) h2
      have e : log ((p : ℝ) / q) = - log ((q : ℝ) / p) := by rw [← log_inv, inv_div]
      rw [e]; push_cast at this ⊢; rw [abs_le] at *; constructor <;> linarith [this.1, this.2]
  have e : (ln_long p q : ℝ) / W - log ((p : ℝ) / q) = ((ln_long p q : ℝ) - log ((p : ℝ) / q) * W) / W := by field_simp
  rw [e, abs_div, abs_of_pos hW, div_le_iff₀ hW]; refine k.trans ?_; unfold W; norm_num
theorem ln_of_near' (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (h : p < 2 ^ 161 * q) (h2 : q < 2 ^ 161 * p) :
    |(ln_of p q : ℝ) / W - log ((p : ℝ) / q)| ≤ 65 / 10 ^ 34 := by
  have hW := Spei.W_pos
  have k := Spei.ln_of_near p q hp hq h h2
  have e : (ln_of p q : ℝ) / W - log ((p : ℝ) / q) = ((ln_of p q : ℝ) - log ((p : ℝ) / q) * W) / W := by field_simp
  rw [e, abs_div, abs_of_pos hW, div_le_iff₀ hW]; refine k.trans ?_; unfold W; norm_num

/-- The count of terms goes far enough. -/
lemma terms_enough (p q a : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (ha : 0 < a) (big : (p : ℝ) / q * (a / W) ≤ 15000) :
    ∃ n : ℕ, many_terms p q a = ((n + 60 : ℕ) : ℤ) ∧ n + 60 ≤ 10 ^ 6 ∧ ∀ s : ℝ, s ≤ a / W * (1 + 1 / 10 ^ 24) → 2 * ((p : ℝ) / q * s) ≤ n := by
  have hW := Spei.W_pos
  have q' : (0:ℝ) < q := by exact_mod_cast hq
  have p' : (0:ℝ) ≤ p := by exact_mod_cast hp
  have d0 : 0 < q * one36 := mul_pos hq one36_pos
  have z : 0 ≤ 2 * (p * a) / (q * one36) := by positivity
  have f1 := Spei.div_le (2 * (p * a)) (q * one36) d0
  have f2 := Spei.lt_div (2 * (p * a)) (q * one36) d0
  have e : ((2 * (p * a) : ℤ) : ℝ) / ((q * one36 : ℤ) : ℝ) = 2 * ((p : ℝ) / q * (a / W)) := by push_cast; rw [W_one]; field_simp
  rw [e] at f1 f2
  refine ⟨(2 * (p * a) / (q * one36)).toNat + 2, ?_, ?_, ?_⟩
  · unfold many_terms; omega
  · have : ((2 * (p * a) / (q * one36) : ℤ) : ℝ) ≤ (30000 : ℤ) := by push_cast; linarith
    have := Int.cast_le.mp this
    omega
  · intro s hs
    have c : (((2 * (p * a) / (q * one36)).toNat : ℕ) : ℝ) = ((2 * (p * a) / (q * one36) : ℤ) : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg z)
    push_cast at c ⊢; rw [c]
    have k : (p : ℝ) / q * s ≤ (p : ℝ) / q * (a / W * (1 + 1 / 10 ^ 24)) := mul_le_mul_of_nonneg_left hs (by positivity)
    have k2 : (p : ℝ) / q * (a / W * (1 + 1 / 10 ^ 24)) = (p : ℝ) / q * (a / W) + (p : ℝ) / q * (a / W) * (1 / 10 ^ 24) := by ring
    have k3 : (p : ℝ) / q * (a / W) * (1 / 10 ^ 24) ≤ 15000 * (1 / 10 ^ 24) := mul_le_mul_of_nonneg_right big (by positivity)
    linarith [show (15000:ℝ) * (1 / 10 ^ 24) ≤ 1 / 2 by norm_num]
end Rain
