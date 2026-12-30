import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import Asked

/-! What the whole numbers of ../pi_spec.ml say of pi and of the compactness in section 3 of the rule. `Vox` has the definitions as translate.py writes them. The way
is that of ../../watershed_texts/lean/Logarithms.lean, which has 50 places of pi: `waves_sum` is a copy. -/
open Real
noncomputable section
namespace Figures

/-! ## Pi -/

theorem waves_sum (x : ℝ) (n : ℕ) (hx : |x| / (2 * n + 1) ≤ 1 / 2) :
    |∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial - cos x| ≤ |x| ^ (2 * n) / (2 * n).factorial * 2 ∧
    |∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial - sin x| ≤ |x| ^ (2 * n) / (2 * n).factorial * 2 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have b := Complex.exp_bound' (x := x * Complex.I) (n := 2 * n) (by rw [hn]; push_cast; exact hx)
  rw [hn] at b
  have hp (k : ℕ) : Complex.I ^ (2 * k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) ∧ Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; exact ⟨rfl, rfl⟩
  have hs : ∑ m ∈ Finset.range (2 * n), ((x : ℂ) * Complex.I) ^ m / m.factorial =
      ((∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial : ℝ) : ℂ) +
      ((∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial : ℝ) : ℂ) * Complex.I := by
    clear b hx
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
        mul_pow, mul_pow, (hp n).1, (hp n).2]
      push_cast; ring
  rw [hs, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at b
  have c := (Complex.abs_re_le_norm _).trans b
  have d := (Complex.abs_im_le_norm _).trans b
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
    Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at c d
  exact ⟨by rw [abs_sub_comm]; exact c, by rw [abs_sub_comm]; exact d⟩

/-- The sine of a number near pi is the difference. 45 terms of the series are within 10^-88 of it. -/
theorem sine_low : 0 < sin 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280 := by
  have s := (waves_sum 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280 45 (by rw [abs_of_pos (by norm_num)]; norm_num)).2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280)] at s
  have r : 1 / 10 ^ 86 ≤ ∑ k ∈ Finset.range 45, (-1) ^ k * (3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280 : ℝ) ^ (2 * k + 1) / (2 * k + 1).factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have t : (3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280 : ℝ) ^ (2 * 45) / (2 * 45).factorial * 2 ≤ 1 / 10 ^ 88 := by norm_num [Nat.factorial]
  rw [abs_le] at s; linarith [s.1, s.2]
theorem sine_high : sin 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986281 < 0 := by
  have s := (waves_sum 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986281 45 (by rw [abs_of_pos (by norm_num)]; norm_num)).2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986281)] at s
  have r : ∑ k ∈ Finset.range 45, (-1) ^ k * (3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986281 : ℝ) ^ (2 * k + 1) / (2 * k + 1).factorial ≤ - (1 / 10 ^ 86) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have t : (3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986281 : ℝ) ^ (2 * 45) / (2 * 45).factorial * 2 ≤ 1 / 10 ^ 88 := by norm_num [Nat.factorial]
  rw [abs_le] at s; linarith [s.1, s.2]
theorem pi_between : Asked.pi_between := by
  have g := pi_gt_d20; have l := pi_lt_d20
  constructor
  · rw [show (Vox.pi_low : ℝ) / Vox.pi_unit = 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280 by norm_num [Vox.pi_low, Vox.pi_unit]]
    by_contra h; push Not at h
    have := sin_nonpos_of_nonpos_of_neg_pi_le (x := π - 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280) (by linarith) (by linarith)
    rw [sin_pi_sub] at this; linarith [sine_low]
  · rw [show (Vox.pi_high : ℝ) / Vox.pi_unit = 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986281 by norm_num [Vox.pi_high, Vox.pi_unit]]
    by_contra h; push Not at h
    have := sin_nonneg_of_nonneg_of_le_pi (x := π - 3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986281) (by linarith) (by linarith)
    rw [sin_pi_sub] at this; linarith [sine_high]

/-! ## The compactness -/

theorem round_right : Asked.round_right := by
  intro p a k hp ha ⟨⟨h0, h1⟩, h2⟩
  obtain ⟨lo, hi⟩ := pi_between
  have uu : (0 : ℝ) < Vox.pi_unit := by norm_num [Vox.pi_unit]
  rw [div_lt_iff₀ uu] at lo; rw [lt_div_iff₀ uu] at hi
  have a0 : (0 : ℝ) < a := by exact_mod_cast (by linarith : (0 : ℤ) < a)
  have p0 : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have k0 : (0 : ℝ) ≤ k := by exact_mod_cast h0
  have up : 100 * (p : ℝ) ^ 2 < (2 * (k : ℝ) + 1) ^ 2 * π * a * 10 ^ 6 := by
    have h : (100 * p * p * Vox.pi_unit : ℝ) < (2 * k + 1) * (2 * k + 1) * a * 1000000 * Vox.pi_low := by exact_mod_cast h2
    have m : (2 * (k : ℝ) + 1) ^ 2 * a * 10 ^ 6 * Vox.pi_low ≤ (2 * (k : ℝ) + 1) ^ 2 * a * 10 ^ 6 * (π * Vox.pi_unit) := by gcongr
    have : 100 * (p : ℝ) ^ 2 * Vox.pi_unit < ((2 * (k : ℝ) + 1) ^ 2 * π * a * 10 ^ 6) * Vox.pi_unit := by linarith
    exact lt_of_mul_lt_mul_right this uu.le
  have down : Asked.allowed p a k := by
    rcases h1 with h | h
    · exact Or.inl h
    · rcases eq_or_lt_of_le h0 with e | l
      · exact Or.inl e.symm
      · refine Or.inr ⟨l, ?_⟩
        have h : ((2 * k - 1) * (2 * k - 1) * a * 1000000 * Vox.pi_high : ℝ) ≤ 100 * p * p * Vox.pi_unit := by exact_mod_cast h
        have m : (2 * (k : ℝ) - 1) ^ 2 * a * 10 ^ 6 * (π * Vox.pi_unit) ≤ (2 * (k : ℝ) - 1) ^ 2 * a * 10 ^ 6 * Vox.pi_high := by gcongr
        have : ((2 * (k : ℝ) - 1) ^ 2 * π * a * 10 ^ 6) * Vox.pi_unit ≤ 100 * (p : ℝ) ^ 2 * Vox.pi_unit := by linarith
        exact le_of_mul_le_mul_right this uu
  refine ⟨⟨down, ?_⟩, ?_⟩
  · rintro j (h | ⟨h, g⟩)
    · linarith
    · by_contra c; push Not at c
      have c' : (k : ℝ) + 1 ≤ j := by exact_mod_cast c
      have : (2 * (k : ℝ) + 1) ^ 2 * π * a * 10 ^ 6 ≤ (2 * (j : ℝ) - 1) ^ 2 * π * a * 10 ^ 6 := by gcongr; linarith
      linarith
  · have r0 : 0 < √(π * a) := sqrt_pos.2 (by positivity)
    have r2 : √(π * a) ^ 2 = π * a := sq_sqrt (by positivity)
    set r := √(π * a)
    symm; rw [Int.floor_eq_iff]
    have e : 100 * ((p : ℝ) / (10000 * (2 * r))) + 1 / 2 = (10 * p + 1000 * r) / (2000 * r) := by field_simp; ring
    rw [e]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      rcases down with h | ⟨h, g⟩
      · rw [h]; push_cast; nlinarith
      · have h' : (1 : ℝ) ≤ k := by exact_mod_cast h
        have := abs_le_of_sq_le_sq' (a := (2 * (k : ℝ) - 1) * (1000 * r)) (b := 10 * p) (by rw [mul_pow, mul_pow, r2]; linarith) (by positivity)
        linarith [this.2]
    · rw [div_lt_iff₀ (by positivity)]
      have := lt_of_pow_lt_pow_left₀ 2 (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * (1000 * r)) (a := 10 * (p : ℝ)) (by rw [mul_pow, mul_pow, mul_pow, r2]; linarith)
      linarith

end Figures
