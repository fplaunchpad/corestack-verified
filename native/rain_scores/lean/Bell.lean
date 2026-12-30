import Edge
import Rain
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The normal distribution at a fraction, from the two whole-number sums of native/spei/curve_spec.ml, up to 6 on both sides, and what is left beyond 6. -/
namespace Rain
open Real Set MeasureTheory
open Spei (U W bell N h expo)
open Spei.Vox (half_a half_b half_root exp_parts step_parts one60)

/-- Of two numbers near G e and h, the quotient. -/
lemma quotient_near {u g G k d : ℝ} (hk : 6 / 5 ≤ k) (hG : |G| ≤ k) (d0 : d ≤ 1 / 10) (hu : |u - k| ≤ d) (hg : |g - G| ≤ d) : |g / u - G / k| ≤ 2 * d := by
  have hu' := abs_le.mp hu
  have u1 : 1 ≤ u := by linarith
  have k0 : 0 < k := by linarith
  have e : g / u - G / k = ((g - G) + G / k * (k - u)) / u := by field_simp; ring
  have q : |G / k| ≤ 1 := by rw [abs_div, abs_of_pos k0]; exact (div_le_one k0).mpr hG
  rw [e, abs_div, abs_of_pos (by linarith : 0 < u), div_le_iff₀ (by linarith)]
  have a := abs_add_le (g - G) (G / k * (k - u))
  rw [abs_mul, abs_sub_comm k u] at a
  have b : |G / k| * |u - k| ≤ 1 * d := mul_le_mul q hu (abs_nonneg _) zero_le_one
  have d1 : 0 ≤ d := (abs_nonneg _).trans hu
  nlinarith

lemma few : ((6:ℝ) ^ 2 / 2) ^ (90 + 1) / ((90 + 1).factorial : ℝ) ≤ 1 / 10 ^ 20 := by norm_num [Nat.factorial]
lemma h_low : 6 / 5 ≤ h := by unfold h; refine Real.le_sqrt_of_sq_le ?_; have := Real.pi_gt_three; linarith

theorem normal_pos (top low : ℤ) (ht : 0 < top) (hl : 0 < low) (h6 : top ≤ 6 * low) :
    0 < half_a top low ∧ (half_a top low : ℝ) ≤ low * 10 ^ 142 ∧ |((half_a top low + half_b top low : ℤ) : ℝ) / (2 * half_a top low) - N ((top : ℝ) / low)| ≤ 1 / 10 ^ 16 := by
  have t' : (0:ℝ) < top := by exact_mod_cast ht
  have l' : (0:ℝ) < low := by exact_mod_cast hl
  set e : ℝ := (top : ℝ) / low with he
  have e0 : 0 < e := div_pos t' l'
  have e6 : e ≤ 6 := by rw [he, div_le_iff₀ l']; exact_mod_cast h6
  have hU := Spei.U_pos
  have x1 : ((top * top : ℤ) : ℝ) / ((2 * (low * low) : ℤ) : ℝ) = e ^ 2 / 2 := by push_cast; rw [he]; field_simp
  have x2 : ((top * top : ℤ) : ℝ) / ((low * low : ℤ) : ℝ) = e ^ 2 := by push_cast; rw [he]; field_simp
  have A := Spei.exp_parts_near (top * top) (2 * (low * low)) (by positivity) (by positivity) 90 0
  have B := Spei.step_parts_near (top * top) (low * low) (by positivity) (by positivity) 90 0
  simp only [x1, x2] at A B
  norm_num only [Nat.cast_zero, zero_add, mul_zero] at A B
  have n1 := Spei.nest_expo (e ^ 2 / 2) 90 0
  have n2 := Spei.nest_steps e 90 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add, mul_zero, pow_one] at n1 n2
  have od : Spei.odd 0 = 1 := by simp [Spei.odd]
  rw [od, div_one] at n2
  set a : ℤ := exp_parts (top * top) (2 * (low * low)) 1 90 with ha
  set b : ℤ := step_parts (top * top) (low * low) 3 90 with hb
  rw [n1] at A
  have r1 : (e ^ 2 / 2) ^ (90 + 1) / ((90 + 1).factorial : ℝ) ≤ 1 / 10 ^ 20 := le_trans (by gcongr) few
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := Spei.sums_close e a b (1 / 10 ^ 20) 90 e0 (by linarith) r1 A _ n2 B
  have bp := Spei.bell_pos e
  have U60 : 1 / U ≤ 1 / 10 ^ 20 := by unfold U; norm_num
  have U0 : 0 < 1 / U := by positivity
  have al0 : 0 < bell e * (a / U) := lt_of_lt_of_le (by linarith [show (1:ℝ) / 10 ^ 20 ≤ 1 / 4 by norm_num]) c1
  have a0 : (0:ℝ) < a := by
    have := pos_of_mul_pos_right al0 bp.le
    by_contra k; push Not at k; linarith [div_nonpos_of_nonpos_of_nonneg k hU.le]
  have q1 := Spei.half_close (bell e * (a / U)) (1 / 10 ^ 20) al0.le (by positivity) c2 c1
  have Gb := Spei.G_below e
  have G0 : 0 ≤ Spei.G e := by have := Spei.G_grows.monotone e0.le; rwa [Spei.G_zero] at this
  have q := quotient_near (u := (half_root : ℝ) / U * (bell e * (a / U))) (g := bell e * (e * (b / U))) (d := 20 / 10 ^ 20) h_low (by rw [abs_of_nonneg G0]; exact Gb.le) (by norm_num)
    (q1.trans (by linarith)) (by rw [abs_le]; constructor <;> linarith)
  have hr : (0:ℝ) < half_root := by unfold half_root; norm_num
  have ea : (half_a top low : ℝ) = half_root * (low * a) := by unfold half_a; push_cast; rfl
  have eb : (half_b top low : ℝ) = U * (top * b) := by unfold half_b; push_cast; rw [Spei.two_real]
  have a1 : (0:ℝ) < half_a top low := by rw [ea]; positivity
  have up : (a : ℝ) ≤ 10 ^ 20 * U := by
    refine A.1.trans (mul_le_mul_of_nonneg_right ?_ hU.le)
    have := Real.sum_le_exp_of_nonneg (x := e ^ 2 / 2) (by positivity) (90 + 1)
    have k : exp (e ^ 2 / 2) ≤ exp 18 := exp_le_exp.mpr (by nlinarith)
    have k2 : exp 18 ≤ 3 ^ 18 := by
      have : exp 18 = exp 1 ^ 18 := by rw [← exp_nat_mul]; norm_num
      rw [this]; gcongr; have := exp_one_lt_d9; linarith
    exact this.trans (k.trans (k2.trans (by norm_num)))
  refine ⟨by exact_mod_cast a1, ?_, ?_⟩
  · rw [ea]; calc (half_root : ℝ) * (low * a) ≤ (half_root : ℝ) * (low * (10 ^ 20 * U)) := by gcongr
      _ = low * (half_root * (10 ^ 20 * U)) := by ring
      _ ≤ _ := by refine mul_le_mul_of_nonneg_left ?_ l'.le; unfold half_root U; norm_num
  · have k : ((half_a top low + half_b top low : ℤ) : ℝ) / (2 * half_a top low) = 1 / 2 + 1 / 2 * (bell e * (e * (b / U)) / ((half_root : ℝ) / U * (bell e * (a / U)))) := by
      push_cast; rw [ea, eb]; have he' : e * low = top := by rw [he]; field_simp
      rw [← he']; generalize bell e = c at bp; field_simp
    have hp := Spei.h_pos
    have k2 : N e = 1 / 2 + 1 / 2 * (Spei.G e / h) := by rw [Spei.N_eq]; field_simp
    rw [k, k2, show ∀ x y : ℝ, 1 / 2 + 1 / 2 * x - (1 / 2 + 1 / 2 * y) = 1 / 2 * (x - y) by intro x y; ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith [show (20:ℝ) / 10 ^ 20 ≤ 1 / 10 ^ 16 by norm_num]

lemma N_neg (z : ℝ) : N (-z) = 1 - N z := by
  rw [Spei.N_eq, Spei.N_eq, Spei.G_odd]; have := Spei.h_pos; field_simp; ring

/-- For each fraction from -6 to 6. -/
theorem normal_near (top low : ℤ) (hl : 0 < low) (h6 : |top| ≤ 6 * low) :
    0 < half_a top low ∧ (half_a top low : ℝ) ≤ low * 10 ^ 142 ∧ |((half_a top low + half_b top low : ℤ) : ℝ) / (2 * half_a top low) - N ((top : ℝ) / low)| ≤ 1 / 10 ^ 16 := by
  obtain ⟨k1, k2⟩ := abs_le.mp h6
  rcases lt_trichotomy top 0 with t | t | t
  · obtain ⟨p, q, r⟩ := normal_pos (-top) low (by omega) hl (by omega)
    have ea : half_a (-top) low = half_a top low := by unfold half_a; rw [neg_mul_neg]
    have eb : half_b (-top) low = - half_b top low := by unfold half_b; rw [neg_mul_neg]; ring
    rw [ea] at p q; rw [ea, eb] at r
    refine ⟨p, q, ?_⟩
    have p' : (0:ℝ) < half_a top low := by exact_mod_cast p
    rw [show ((-top : ℤ) : ℝ) / low = -((top : ℝ) / low) by push_cast; ring, N_neg] at r
    rw [← abs_neg]; refine le_of_eq_of_le ?_ r; congr 1; push_cast; field_simp; ring
  · subst t
    obtain ⟨p, q, -⟩ := normal_pos 1 low (by norm_num) hl (by omega)
    have z : half_b 0 low = 0 := by unfold half_b; ring
    have l' : (0:ℝ) < low := by exact_mod_cast hl
    have e0 : exp_parts (0 * 0) (2 * (low * low)) 1 90 = one60 := by
      rw [show (90:ℤ) = ((89 + 1 : ℕ) : ℤ) by norm_num, Spei.exp_parts_succ]; simp
    have ea : (half_a 0 low : ℝ) = half_root * (low * U) := by unfold half_a; rw [e0]; push_cast; rw [Spei.two_real]
    have hr : (0:ℝ) < half_root := by unfold half_root; norm_num
    have hU := Spei.U_pos
    have a1 : (0:ℝ) < half_a 0 low := by rw [ea]; positivity
    refine ⟨by exact_mod_cast a1, ?_, ?_⟩
    · rw [ea]; calc (half_root : ℝ) * (low * U) = low * (half_root * U) := by ring
        _ ≤ _ := by refine mul_le_mul_of_nonneg_left ?_ l'.le; unfold half_root U; norm_num
    · rw [z, add_zero, Int.cast_zero, zero_div, Spei.N_eq, Spei.G_zero]
      have := Spei.h_pos
      have x : (half_a 0 low : ℝ) / (2 * half_a 0 low) - (h + 0) / (2 * h) = 0 := by field_simp; ring
      rw [x, abs_zero]; positivity
  · exact normal_pos top low t hl (by omega)

lemma N_grows : StrictMono N := by
  intro a b k; rw [Spei.N_eq, Spei.N_eq]; have := Spei.G_grows k; have := Spei.h_pos; gcongr
/-- Beyond 6 less than 10^-6 is left. -/
theorem beyond_six (e : ℝ) (h6 : 6 < e) : 1 - 1 / 10 ^ 6 < N e := by
  have hp := h_low
  have a := intervalIntegral.integral_Iic_sub_Iic (f := bell) (a := 0) (b := 6) Spei.bell_integrable.integrableOn Spei.bell_integrable.integrableOn
  have b : (∫ u in Iic (6:ℝ), bell u) + ∫ u in Ioi (6:ℝ), bell u = (∫ u in Iic (0:ℝ), bell u) + ∫ u in Ioi (0:ℝ), bell u := by
    rw [intervalIntegral.integral_Iic_add_Ioi Spei.bell_integrable.integrableOn Spei.bell_integrable.integrableOn, intervalIntegral.integral_Iic_add_Ioi Spei.bell_integrable.integrableOn Spei.bell_integrable.integrableOn]
  have c : ∫ u in Ioi (6:ℝ), bell u ≤ exp (-18) := by
    have i := integrableOn_exp_mul_Ioi (a := -6) (by norm_num) 6
    calc _ ≤ ∫ u in Ioi (6:ℝ), exp 18 * exp (-6 * u) := by
          refine setIntegral_mono_on Spei.bell_integrable.integrableOn (i.const_mul _) measurableSet_Ioi fun u _ => ?_
          unfold bell; rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [sq_nonneg (u - 6)])
      _ = exp 18 * (exp (-36) / 6) := by rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]; norm_num
      _ ≤ _ := by
        have : exp (-18) = exp 18 * exp (-36) := by rw [← exp_add]; norm_num
        rw [this]; have := mul_pos (exp_pos 18) (exp_pos (-36)); linarith
  have d : exp (-18) ≤ 1 / 10 ^ 7 := by
    rw [exp_neg, one_div]; refine inv_anti₀ (by positivity) ?_
    have : exp 18 = exp 1 ^ 18 := by rw [← exp_nat_mul]; norm_num
    rw [this]; calc (10:ℝ) ^ 7 ≤ 2.7 ^ 18 := by norm_num
      _ ≤ _ := by gcongr; have := exp_one_gt_d9; linarith
  rw [Spei.h_left, Spei.h_right] at b; rw [Spei.h_left] at a
  have g : h - 1 / 10 ^ 7 ≤ Spei.G 6 := by unfold Spei.G; linarith
  refine lt_trans ?_ (N_grows h6)
  rw [Spei.N_eq, lt_div_iff₀ (by linarith)]; linarith
theorem below_six (e : ℝ) (h6 : e < -6) : N e < 1 / 10 ^ 6 := by
  have := beyond_six (-e) (by linarith); rw [N_neg] at this; linarith
end Rain
