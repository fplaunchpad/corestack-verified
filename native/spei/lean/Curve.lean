import Edge

/-! The number E of a sum: how far `exponent` is from (ln (pi t / sin (pi t)) + ln r) / t. -/
namespace Spei
open Vox

/-! ### The numbers of the rule -/
noncomputable def tR (m l2 l3 : ℤ) : ℝ := (l3 : ℝ) / (((m : ℝ) - 2) * l2)
noncomputable def yR (m s b0 l2 : ℤ) : ℝ := ((m : ℝ) * s - b0) * (m - 1) / l2
noncomputable def E (t y : ℝ) : ℝ := if t = 0 then y else (Real.log (Real.pi * t / Real.sin (Real.pi * t)) + Real.log (1 + t * y)) / t

theorem size_real (v : ℤ) : ((size_of v : ℤ) : ℝ) = |(v : ℝ)| := by
  unfold size_of; split_ifs with s
  · rw [abs_of_neg (by exact_mod_cast s)]; push_cast; ring
  · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 s)]
theorem div_near' (x y : ℤ) (h : y ≠ 0) : |((x / y : ℤ) : ℝ) - (x : ℝ) / y| ≤ 1 := by
  rcases lt_or_gt_of_ne h with n | p
  · have a := div_near x (-y) (by omega)
    rw [Int.ediv_neg] at a; push_cast at a; rw [div_neg] at a
    rw [abs_le] at *; constructor <;> linarith [a.1, a.2]
  · exact div_near x y p

/-! ### pi t / sin (pi t) -/
/-- sin (pi v) / (pi v) -/
noncomputable def sinc (v : ℝ) : ℝ := Real.sin (Real.pi * v) / (Real.pi * v)
theorem sinc_low (v : ℝ) (h : 0 < v) (h1 : v ≤ 1 / 2) : 1 / 2 ≤ sinc v := by
  have p := Real.pi_pos
  have a := Real.mul_le_sin (x := Real.pi * v) (by positivity) (by nlinarith)
  unfold sinc; rw [le_div_iff₀ (by positivity)]
  have b : 2 / Real.pi * (Real.pi * v) = 2 * v := by field_simp
  have := Real.pi_le_four; rw [b] at a; nlinarith
theorem sinc_even (t : ℝ) : Real.pi * t / Real.sin (Real.pi * t) = Real.pi * |t| / Real.sin (Real.pi * |t|) := by
  rcases abs_choice t with h | h <;> rw [h]
  rw [mul_neg, Real.sin_neg, neg_div_neg_eq]
/-- `v` is u = |t|, or 1 - u. -/
theorem sinc_fold (u : ℝ) (h0 : 0 < u) (h1 : u < 1) :
    Real.pi * u / Real.sin (Real.pi * u) = 1 / sinc u ∧ Real.pi * u / Real.sin (Real.pi * u) = u / (1 - u) / sinc (1 - u) := by
  have p := Real.pi_pos
  constructor
  · unfold sinc; rw [one_div_div]
  · unfold sinc; have : Real.sin (Real.pi * (1 - u)) = Real.sin (Real.pi * u) := by rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [this]; have : 1 - u ≠ 0 := by linarith
    rw [div_div_eq_mul_div]; congr 1; field_simp

/-- The parts of the logarithm: the sine for v = a / under, and the quotient f1 / f2, whose product is pi t / sin (pi t). -/
theorem parts (m l2 l3 : ℤ) (hm : 3 ≤ m) (h2 : 0 < l2) (h3 : l3 ≠ 0) (h : size_of l3 < under m l2) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 / 2 ∧ |(sine_for m l2 l3 : ℝ) - sinc v * W| ≤ 4 ∧ 0 < fold_top m l2 l3 ∧ 0 < fold_low m l2 l3 ∧
      Real.pi * tR m l2 l3 / Real.sin (Real.pi * tR m l2 l3) = (fold_top m l2 l3 : ℝ) / fold_low m l2 l3 / sinc v ∧
      fold_low m l2 l3 ≤ fold_top m l2 l3 ∧ fold_top m l2 l3 ≤ under m l2 := by
  have u0 : 0 < under m l2 := by unfold under; exact mul_pos (by omega) h2
  have a0 : 0 < size_of l3 := by unfold size_of; split_ifs <;> omega
  have u' : (0 : ℝ) < under m l2 := by exact_mod_cast u0
  have a' : (0 : ℝ) < size_of l3 := by exact_mod_cast a0
  have h' : (size_of l3 : ℝ) < under m l2 := by exact_mod_cast h
  have te : |tR m l2 l3| = (size_of l3 : ℝ) / under m l2 := by
    rw [size_real]; unfold tR; rw [abs_div]; have : (((m : ℝ) - 2) * l2) = (under m l2 : ℝ) := by unfold under; push_cast; ring
    rw [this, abs_of_pos u']
  rw [sinc_even, te]
  have w0 : 0 < (size_of l3 : ℝ) / under m l2 := div_pos a' u'
  have w1 : (size_of l3 : ℝ) / under m l2 < 1 := by rw [div_lt_one u']; exact h'
  obtain ⟨f, g⟩ := sinc_fold _ w0 w1
  have back : 1 - (size_of l3 : ℝ) / under m l2 = ((under m l2 - size_of l3 : ℤ) : ℝ) / under m l2 := by push_cast; field_simp
  unfold sine_for fold_top fold_low; split_ifs with s
  · have s' : 2 * (size_of l3 : ℝ) ≤ under m l2 := by exact_mod_cast s
    refine ⟨_, w0, by rw [div_le_iff₀ u']; linarith, sine_of_near _ _ a0 s, by norm_num, by norm_num, ?_, le_refl _, by omega⟩
    rw [f]; push_cast; rw [div_one]
  · have s' : (under m l2 : ℝ) < 2 * size_of l3 := by exact_mod_cast not_le.1 s
    refine ⟨1 - (size_of l3 : ℝ) / under m l2, by linarith, ?_, ?_, a0, by omega, ?_, by omega, h.le⟩
    · rw [back, div_le_iff₀ u']; push_cast; linarith
    · rw [back]; exact sine_of_near _ _ (by omega) (by omega)
    · rw [g]; congr 1; rw [back, div_div_div_cancel_right₀ u'.ne']
theorem r_real (m s b0 l2 l3 : ℤ) (hm : 3 ≤ m) (h2 : 0 < l2) : (r_top m s b0 l2 l3 : ℝ) / r_low m l2 = 1 + tR m l2 l3 * yR m s b0 l2 ∧ 0 < r_low m l2 := by
  have a : (0 : ℝ) < l2 := by exact_mod_cast h2
  have b : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  constructor
  · unfold r_top r_low under ahead tR yR; push_cast; field_simp
  · unfold r_low under; exact mul_pos (mul_pos (by omega) h2) h2

/-- What the ranges of the rule give. -/
structure Good (m s b0 l2 l3 : ℤ) : Prop where
  many : 3 ≤ m
  apart : 0 < l2
  apart_most : l2 ≤ 10 ^ 15
  under_most : under m l2 ≤ 10 ^ 17
  curve : size_of l3 < under m l2
  ahead_most : size_of (ahead m s b0) ≤ 10 ^ 16
theorem exponent_near (m s b0 l2 l3 : ℤ) (g : Good m s b0 l2 l3) (hr : 0 < r_top m s b0 l2 l3) :
    |(exponent m s b0 l2 l3 (sine_for m l2 l3) : ℝ) / W - E (tR m l2 l3) (yR m s b0 l2)| ≤ 65 / 10 ^ 17 := by
  obtain ⟨hm, h2, h2', hu, h3, ha⟩ := g
  have hW := W_pos
  have a2 : (0 : ℝ) < l2 := by exact_mod_cast h2
  have m2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  unfold exponent E; split_ifs with z zt zt
  · -- t = 0
    have a := div_near (ahead m s b0 * one36) l2 h2
    have e : ((ahead m s b0 * one36 : ℤ) : ℝ) / l2 = yR m s b0 l2 * W := by unfold yR ahead; push_cast; rw [one_real]; field_simp
    rw [e] at a
    have b : ((ahead m s b0 * one36 / l2 : ℤ) : ℝ) / W - yR m s b0 l2 = (((ahead m s b0 * one36 / l2 : ℤ) : ℝ) - yR m s b0 l2 * W) / W := by field_simp
    rw [b, abs_div, abs_of_pos hW, div_le_iff₀ hW]; refine a.trans ?_; unfold W; norm_num
  · exact absurd (by unfold tR; rw [z]; simp) zt
  · exfalso; unfold tR at zt; rw [div_eq_zero_iff] at zt; rcases zt with zt | zt
    · exact z (by exact_mod_cast zt)
    · exact (mul_pos m2 a2).ne' zt
  · obtain ⟨v, v0, v1, hs, ft0, fl0, pt, fle, ftu⟩ := parts m l2 l3 hm h2 z h3
    obtain ⟨rr, rl0⟩ := r_real m s b0 l2 l3 hm h2
    have sl := sinc_low v v0 v1
    have sh : sinc v ≤ 1 := by
      unfold sinc; have : 0 < Real.pi * v := mul_pos Real.pi_pos v0
      rw [div_le_one this]; exact Real.sin_le this.le
    have W100 : (100 : ℝ) ≤ W := by unfold W; norm_num
    have hs' := abs_le.1 hs
    have S1 : W / 4 ≤ (sine_for m l2 l3 : ℝ) := by nlinarith [hs'.1]
    have S2 : (sine_for m l2 l3 : ℝ) ≤ 2 * W := by nlinarith [hs'.2]
    have S1i : one36 ≤ 4 * sine_for m l2 l3 := by have : ((one36 : ℤ) : ℝ) ≤ ((4 * sine_for m l2 l3 : ℤ) : ℝ) := by { push_cast; rw [one_real]; linarith }
                                                  exact_mod_cast this
    have S2i : sine_for m l2 l3 ≤ 2 * one36 := by have : ((sine_for m l2 l3 : ℤ) : ℝ) ≤ ((2 * one36 : ℤ) : ℝ) := by { push_cast; rw [one_real]; linarith }
                                                  exact_mod_cast this
    have op := one_pos
    set S := sine_for m l2 l3 with hS
    have S0 : 0 < S := by omega
    have S0' : (0 : ℝ) < S := by exact_mod_cast S0
    -- the quotient is not too large for the halvings
    have rt : r_top m s b0 l2 l3 ≤ (10 ^ 16 + 1) * r_low m l2 := by
      have x : l3 * ahead m s b0 ≤ size_of l3 * size_of (ahead m s b0) := by unfold size_of; split_ifs <;> nlinarith
      have u0 : 0 < under m l2 := by unfold under; exact mul_pos (by omega) h2
      have y : size_of l3 * size_of (ahead m s b0) ≤ under m l2 * 10 ^ 16 := mul_le_mul h3.le ha (by unfold size_of; split_ifs <;> omega) u0.le
      have w : under m l2 * 1 ≤ under m l2 * l2 := mul_le_mul_of_nonneg_left (by omega) u0.le
      unfold r_top; unfold r_low; linarith
    have rl1 : r_low m l2 ≤ 10 ^ 32 := by
      unfold r_low; have := mul_le_mul hu h2' h2.le (by norm_num : (0 : ℤ) ≤ 10 ^ 17); linarith
    set P := r_top m s b0 l2 l3 * fold_top m l2 l3 * one36 with hP
    set Q := r_low m l2 * fold_low m l2 l3 * S with hQ
    have P0 : 0 < P := mul_pos (mul_pos hr ft0) op
    have Q0 : 0 < Q := mul_pos (mul_pos rl0 fl0) S0
    have PQ : P < 2 ^ 161 * Q := by
      have x1 : r_top m s b0 l2 l3 * fold_top m l2 l3 ≤ (10 ^ 16 + 1) * r_low m l2 * 10 ^ 17 := mul_le_mul rt (ftu.trans hu) ft0.le (by positivity)
      have x2 : P ≤ (10 ^ 16 + 1) * r_low m l2 * 10 ^ 17 * (4 * S) := mul_le_mul x1 S1i op.le (by positivity)
      have x3 : r_low m l2 * 1 * S ≤ Q := by rw [hQ]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fl0 rl0.le) S0.le
      have x4 : (10 ^ 16 + 1) * r_low m l2 * 10 ^ 17 * (4 * S) = (10 ^ 16 + 1) * 10 ^ 17 * 4 * (r_low m l2 * 1 * S) := by ring
      rw [x4] at x2
      have x5 : (10 ^ 16 + 1) * 10 ^ 17 * 4 * (r_low m l2 * 1 * S) ≤ (10 ^ 16 + 1) * 10 ^ 17 * 4 * Q := mul_le_mul_of_nonneg_left x3 (by norm_num)
      have x6 : ((10 ^ 16 + 1) * 10 ^ 17 * 4 : ℤ) < 2 ^ 161 := by norm_num
      have x7 := mul_lt_mul_of_pos_right x6 Q0
      omega
    have QP : Q < 2 ^ 161 * P := by
      have x1 : r_low m l2 * fold_low m l2 l3 ≤ 10 ^ 32 * fold_top m l2 l3 := mul_le_mul rl1 fle fl0.le (by norm_num)
      have x2 : Q ≤ 10 ^ 32 * fold_top m l2 l3 * (2 * one36) := mul_le_mul x1 S2i S0.le (by positivity)
      have x3 : 1 * fold_top m l2 l3 * one36 ≤ P := by rw [hP]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr ft0.le) op.le
      have x4 : 10 ^ 32 * fold_top m l2 l3 * (2 * one36) = 10 ^ 32 * 2 * (1 * fold_top m l2 l3 * one36) := by ring
      rw [x4] at x2
      have x5 : 10 ^ 32 * 2 * (1 * fold_top m l2 l3 * one36) ≤ 10 ^ 32 * 2 * P := mul_le_mul_of_nonneg_left x3 (by norm_num)
      have x6 : (10 ^ 32 * 2 : ℤ) < 2 ^ 161 := by norm_num
      have x7 := mul_lt_mul_of_pos_right x6 P0
      omega
    have n1 := ln_of_near P Q P0 Q0 PQ QP
    have hr' : (0 : ℝ) < r_top m s b0 l2 l3 := by exact_mod_cast hr
    have rl' : (0 : ℝ) < r_low m l2 := by exact_mod_cast rl0
    have ft' : (0 : ℝ) < fold_top m l2 l3 := by exact_mod_cast ft0
    have fl' : (0 : ℝ) < fold_low m l2 l3 := by exact_mod_cast fl0
    have sp : 0 < sinc v := by linarith
    have rp : 0 < 1 + tR m l2 l3 * yR m s b0 l2 := by rw [← rr]; positivity
    -- the logarithm of the rule and that of the program
    set K := Real.log (Real.pi * tR m l2 l3 / Real.sin (Real.pi * tR m l2 l3)) + Real.log (1 + tR m l2 l3 * yR m s b0 l2) with hK
    have Ke : Real.log ((P : ℝ) / Q) = K + (Real.log (sinc v * W) - Real.log S) := by
      rw [hK, pt, ← rr, ← Real.log_mul (by positivity) (by positivity), ← Real.log_div (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
      congr 1; rw [hP, hQ]; push_cast; rw [one_real]; field_simp
    obtain ⟨-, n2⟩ := log_close (sinc v * W) S 4 (W / 2) (by linarith) (by nlinarith) (by norm_num) (by linarith) hs
    have n3 : 2 * 4 / (W / 2) * W = 16 := by field_simp; norm_num
    have n4 : |(ln_of P Q : ℝ) - K * W| ≤ 6441 := by
      rw [Ke] at n1; have x := mul_le_mul_of_nonneg_right n2 hW.le; rw [n3, ← abs_of_pos hW, ← abs_mul, abs_of_pos hW] at x
      have : (ln_of P Q : ℝ) - K * W = ((ln_of P Q : ℝ) - (K + (Real.log (sinc v * W) - Real.log S)) * W) - (Real.log S - Real.log (sinc v * W)) * W := by ring
      rw [this]; exact (abs_sub _ _).trans (by linarith)
    have d := div_near' (ln_of P Q * under m l2) l3 z
    have l3' : (l3 : ℝ) ≠ 0 := by exact_mod_cast z
    have u0' : (0 : ℝ) < under m l2 := by unfold under; push_cast; exact mul_pos m2 a2
    have te : tR m l2 l3 = (l3 : ℝ) / under m l2 := by unfold tR under; push_cast; rfl
    have l31 : 1 ≤ |(l3 : ℝ)| := by have := Int.one_le_abs z; exact_mod_cast this
    have n5 : |((ln_of P Q * under m l2 : ℤ) : ℝ) / l3 - K / tR m l2 l3 * W| ≤ 6441 * 10 ^ 17 := by
      have : ((ln_of P Q * under m l2 : ℤ) : ℝ) / l3 - K / tR m l2 l3 * W = ((ln_of P Q : ℝ) - K * W) * under m l2 / l3 := by rw [te]; push_cast; field_simp
      rw [this, abs_div, abs_mul, abs_of_pos u0', div_le_iff₀ (by linarith)]
      have x : |(ln_of P Q : ℝ) - K * W| * under m l2 ≤ 6441 * 10 ^ 17 := mul_le_mul n4 (by exact_mod_cast hu) u0'.le (by norm_num)
      nlinarith
    have w : 1 + 6441 * 10 ^ 17 ≤ 65 / 10 ^ 17 * W := by unfold W; norm_num
    have f : ((ln_of P Q * under m l2 / l3 : ℤ) : ℝ) / W - K / tR m l2 l3 = (((ln_of P Q * under m l2 / l3 : ℤ) : ℝ) - K / tR m l2 l3 * W) / W := by field_simp
    rw [f, abs_div, abs_of_pos hW, div_le_iff₀ hW]
    rw [abs_le] at *; constructor <;> linarith [d.1, d.2, n5.1, n5.2]
end Spei
