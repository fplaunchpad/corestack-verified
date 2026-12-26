import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Envspec.Exp

/-! # The exponential that wrote the table

`Envspec.expo` adds 61 terms of the series with exact fractions. Between -7 and 7 it is
within 10^-25 of the real exponential. -/

namespace Equations
open Envspec

theorem term_cast (x : ℚ) (n : ℕ) : ((expTerms x n).1 : ℝ) = (x : ℝ)^n / n.factorial := by
  induction n with
  | zero => simp [expTerms]
  | succ n ih =>
    show (((expTerms x n).1 * x / ((n+1 : ℕ) : ℚ) : ℚ) : ℝ) = _
    push_cast; rw [ih, Nat.factorial_succ]; push_cast
    have := Nat.factorial_ne_zero n
    field_simp; ring

theorem sum_cast (x : ℚ) (n : ℕ) :
    ((expTerms x n).2 : ℝ) = ∑ m ∈ Finset.range (n+1), (x : ℝ)^m / m.factorial := by
  induction n with
  | zero => simp [expTerms]
  | succ n ih => rw [sum_succ, Finset.sum_range_succ, ← ih, ← term_cast]; push_cast; ring

theorem series_error (x : ℚ) (h0 : 0 ≤ x) (h7 : x ≤ 7) :
    |Real.exp x - ((expTerms x 60).2 : ℝ)| ≤ 1/10^25 := by
  have h0' : (0:ℝ) ≤ x := by exact_mod_cast h0
  have h7' : (x:ℝ) ≤ 7 := by exact_mod_cast h7
  have b := Complex.exp_bound' (x := ((x:ℝ):ℂ)) (n := 61) (by
    rw [Complex.norm_real, Real.norm_of_nonneg h0', div_le_iff₀ (by positivity)]; push_cast; linarith)
  rw [Complex.norm_real, Real.norm_of_nonneg h0'] at b
  have e : Complex.exp ((x:ℝ):ℂ) - ∑ m ∈ Finset.range 61, ((x:ℝ):ℂ)^m / m.factorial =
      ((Real.exp x - ∑ m ∈ Finset.range 61, (x:ℝ)^m / m.factorial : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at b
  rw [sum_cast]
  have p : (x:ℝ)^61 ≤ 7^61 := pow_le_pow_left₀ h0' h7' 61
  have q : (x:ℝ)^61 / (Nat.factorial 61 : ℝ) * 2 ≤ 7^61 / (Nat.factorial 61 : ℝ) * 2 := by gcongr
  refine b.trans (q.trans ?_)
  norm_num [Nat.factorial]

theorem expo_error (x : ℚ) (h0 : -7 ≤ x) (h7 : x ≤ 7) : |Real.exp x - (expo x : ℝ)| ≤ 1/10^25 := by
  unfold expo; split
  · rename_i h; exact series_error x h h7
  · rename_i h
    have b := series_error (-x) (by linarith) (by linarith)
    have s : (1:ℝ) ≤ ((expTerms (-x) 60).2 : ℝ) := by
      exact_mod_cast sum_pos (-x) (by linarith) 60
    have t : (1:ℝ) ≤ Real.exp ((-x : ℚ) : ℝ) := by
      apply Real.one_le_exp; have : (0:ℚ) ≤ -x := by linarith
      exact_mod_cast this
    have e : Real.exp x = (Real.exp ((-x : ℚ) : ℝ))⁻¹ := by rw [← Real.exp_neg]; push_cast; rw [neg_neg]
    rw [e, Rat.cast_div, Rat.cast_one, one_div]
    generalize Real.exp ((-x : ℚ) : ℝ) = u at *
    generalize ((expTerms (-x) 60).2 : ℝ) = v at *
    have i : u⁻¹ - v⁻¹ = (v - u) * (u⁻¹ * v⁻¹) := by field_simp
    have k0 : 0 ≤ u⁻¹ * v⁻¹ := by positivity
    have k1 : u⁻¹ * v⁻¹ ≤ 1 := mul_le_one₀ (inv_le_one_of_one_le₀ t) (by positivity) (inv_le_one_of_one_le₀ s)
    rw [i, abs_mul, abs_of_nonneg k0, abs_sub_comm]
    calc |u - v| * (u⁻¹ * v⁻¹) ≤ |u - v| * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact b

end Equations

#print axioms Equations.expo_error
