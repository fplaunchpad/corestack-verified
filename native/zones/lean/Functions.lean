import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The functions of the rule over the real numbers, and the series that stand for them -/
open Real
noncomputable section
namespace Zone

/-! ## The rule: sections 2, 6 and 7 -/

/-- Hectares of `a` square centimetres. -/
def hectares (a : ℤ) : ℝ := a / 10 ^ 8
def s (A : ℝ) : ℝ := 1 / (1 + exp (-50 * (A - 0.2)))
def small (A : ℝ) : ℝ := 126.84 * log (A + 0.05) + 383.57
def large (A : ℝ) : ℝ := 140 * log (A + 0.05) + 500
/-- The radius in metres. -/
def f (A : ℝ) : ℝ := (1 - s A) * small A + s A * large A

/-- The nearest whole number, and of two the larger. -/
def round (v : ℝ) : ℤ := ⌊v + 1 / 2⌋

def radiusNone (A : ℝ) : ℤ := round (1000 * f A)
def radiusSecond (A : ℝ) : ℤ := round (1000 * ((1 - s A) * small A + round (s A * large A)))
def radiusWhole (A : ℝ) : ℤ := 1000 * round (f A)

def axis : ℝ := 6378137000
def flattening : ℝ := 1 / 298.257223563
def ecc : ℝ := flattening * (2 - flattening)
/-- The angle of a latitude of `y` billionths of a degree. -/
def angle (y : ℤ) : ℝ := y / 10 ^ 9 * (π / 180)
def w (φ : ℝ) : ℝ := 1 - ecc * sin φ ^ 2
def scaleEast (φ : ℝ) : ℝ := π / 180 * axis * cos φ / √(w φ)
def scaleNorth (φ : ℝ) : ℝ := π / 180 * axis * (1 - ecc) / (w φ * √(w φ))
/-- The area of the zone in hundredths of a hectare, for a radius of `r` millimetres. -/
def zoneArea (r : ℤ) : ℝ := π * r ^ 2 / 10 ^ 8

/-! ## The logarithm -/

/-- `2 z (1 + z²/3 + ... + z³²/33)`. -/
def odds (z : ℝ) : ℝ := 2 * z * (1 + z ^ 2 * (1/3 + z ^ 2 * (1/5 + z ^ 2 * (1/7 + z ^ 2 * (1/9 + z ^ 2 * (1/11 + z ^ 2 *
  (1/13 + z ^ 2 * (1/15 + z ^ 2 * (1/17 + z ^ 2 * (1/19 + z ^ 2 * (1/21 + z ^ 2 * (1/23 + z ^ 2 * (1/25 + z ^ 2 *
  (1/27 + z ^ 2 * (1/29 + z ^ 2 * (1/31 + z ^ 2 * (1/33)))))))))))))))))

theorem log_two_sums {z : ℝ} (h : |z| < 1) (n : ℕ) :
    |(∑ i ∈ Finset.range n, z ^ (i + 1) / (i + 1)) - (∑ i ∈ Finset.range n, (-z) ^ (i + 1) / (i + 1))
      - (log (1 + z) - log (1 - z))| ≤ 2 * (|z| ^ (n + 1) / (1 - |z|)) := by
  have h1 := abs_log_sub_add_sum_range_le h n
  have h2 := abs_log_sub_add_sum_range_le (x := -z) (by rwa [abs_neg]) n
  rw [abs_neg, sub_neg_eq_add] at h2
  have := abs_sub (( ∑ i ∈ Finset.range n, z ^ (i + 1) / (i + 1)) + log (1 - z)) ((∑ i ∈ Finset.range n, (-z) ^ (i + 1) / (i + 1)) + log (1 + z))
  calc _ = |((∑ i ∈ Finset.range n, z ^ (i + 1) / (i + 1)) + log (1 - z)) - ((∑ i ∈ Finset.range n, (-z) ^ (i + 1) / (i + 1)) + log (1 + z))| := by
        congr 1; ring
    _ ≤ _ := by linarith

theorem odds_near {z : ℝ} (h : |z| ≤ 3 / 17) : |odds z - (log (1 + z) - log (1 - z))| ≤ 2e-26 := by
  have k := log_two_sums (z := z) (by linarith) 34
  have e : (∑ i ∈ Finset.range 34, z ^ (i + 1) / ((i : ℝ) + 1)) - (∑ i ∈ Finset.range 34, (-z) ^ (i + 1) / ((i : ℝ) + 1)) = odds z := by
    rw [← Finset.sum_sub_distrib]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, odds]; push_cast; ring
  rw [e] at k
  refine k.trans ?_
  have p : |z| ^ 35 ≤ (3 / 17) ^ 35 := pow_le_pow_left₀ (abs_nonneg z) h 35
  calc 2 * (|z| ^ (34 + 1) / (1 - |z|)) ≤ 2 * ((3 / 17) ^ 35 / (1 - 3 / 17)) := by
        have : (0:ℝ) < 1 - 3 / 17 := by norm_num
        gcongr
    _ ≤ 2e-26 := by norm_num

theorem log_two_near : |(693147180559945309417232121458176568 : ℝ) / 10 ^ 36 - log 2| ≤ 1 / 10 ^ 36 := by
  have k := log_two_sums (z := 1 / 3) (by rw [abs_of_pos] <;> norm_num) 80
  have e : log (1 + 1 / 3) - log (1 - 1 / 3) = log 2 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  rw [e, abs_of_pos (by norm_num : (0:ℝ) < 1 / 3)] at k
  rw [abs_le] at k ⊢
  norm_num [Finset.sum_range_succ] at k
  constructor <;> norm_num <;> linarith [k.1, k.2]

/-! ## The exponential -/

def powers (x : ℝ) : ℝ := ∑ m ∈ Finset.range 27, x ^ m / m.factorial

theorem powers_near {x : ℝ} (h : |x| ≤ 1 / 2) : |powers x - exp x| ≤ 1 / 10 ^ 36 := by
  have k := Real.exp_bound (x := x) (h.trans (by norm_num)) (n := 27) (by norm_num)
  rw [abs_sub_comm]
  refine k.trans ?_
  have p : |x| ^ 27 ≤ (1 / 2) ^ 27 := pow_le_pow_left₀ (abs_nonneg x) h 27
  calc _ ≤ (1 / 2 : ℝ) ^ 27 * (((Nat.succ 27 : ℕ) : ℝ) / ((Nat.factorial 27 : ℕ) * ((27 : ℕ) : ℝ))) := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

/-! ## The cosine -/

def cosines (x : ℝ) : ℝ := ∑ k ∈ Finset.range 14, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial

theorem cosines_near {x : ℝ} (hx : |x| ≤ 1.05) : |cosines x - cos x| ≤ 1e-26 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound' (x := x * Complex.I) (n := 28) (by rw [hn]; norm_num; linarith)
  have h2 := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, hn] at h2
  have h3 : (∑ m ∈ Finset.range 28, ((x : ℂ) * Complex.I) ^ m / m.factorial).re = cosines x := by
    have ht (m : ℕ) : (((x : ℂ) * Complex.I) ^ m / m.factorial).re = x ^ m / m.factorial * (Complex.I ^ m).re := by
      rw [show ((x : ℂ) * Complex.I) ^ m / m.factorial = ((x ^ m / m.factorial : ℝ) : ℂ) * Complex.I ^ m by push_cast; ring]
      exact Complex.re_ofReal_mul _ _
    have hp (k : ℕ) : (Complex.I ^ (2 * k)).re = (-1) ^ k ∧ (Complex.I ^ (2 * k + 1)).re = 0 := by
      rw [pow_succ, pow_mul, Complex.I_sq]
      have : ((-1 : ℂ)) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [this]; exact ⟨Complex.ofReal_re _, by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]⟩
    rw [Complex.re_sum]; simp only [ht]
    have hs (n : ℕ) : ∑ m ∈ Finset.range (2 * n), x ^ m / m.factorial * (Complex.I ^ m).re =
        ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, (hp n).1, (hp n).2]
        ring
    exact hs 14
  rw [h3, abs_sub_comm] at h2
  refine h2.trans ?_
  have := pow_le_pow_left₀ (abs_nonneg x) hx 28
  calc |x| ^ 28 / (Nat.factorial 28) * 2 ≤ 1.05 ^ 28 / (Nat.factorial 28) * 2 := by gcongr
    _ ≤ 1e-26 := by norm_num [Nat.factorial]

/-! ## The radius grows with the area -/

theorem s_range (A : ℝ) : 0 < s A ∧ s A < 1 := by
  have := exp_pos (-50 * (A - 0.2))
  exact ⟨by unfold s; positivity, by unfold s; rw [div_lt_one] <;> linarith⟩

theorem s_mono {A B : ℝ} (h : A ≤ B) : s A ≤ s B := by
  unfold s
  have : exp (-50 * (B - 0.2)) ≤ exp (-50 * (A - 0.2)) := exp_le_exp.2 (by linarith)
  have := exp_pos (-50 * (B - 0.2))
  gcongr

theorem log_low {A : ℝ} (h : 0 ≤ A) : -3 ≤ log (A + 0.05) := by
  rw [le_log_iff_exp_le (by linarith)]
  have h2 : (2.718 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 3
  have h3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
  have h4 : exp (-3) * exp 3 = 1 := by rw [← exp_add]; norm_num
  have h5 : (20 : ℝ) ≤ exp 3 := by rw [h3]; refine le_trans ?_ h2; norm_num
  nlinarith [exp_pos (-3)]

theorem log_high {A : ℝ} (h : 0 ≤ A) (h1 : A ≤ 10 ^ 7) : log (A + 0.05) ≤ 17 := by
  rw [log_le_iff_le_exp (by linarith)]
  have h2 : (2.718 : ℝ) ^ 17 ≤ exp 1 ^ 17 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 17
  have h3 : exp 17 = exp 1 ^ 17 := by rw [← exp_nat_mul]; norm_num
  rw [h3]; refine le_trans ?_ h2; norm_num; linarith

/-- A larger area has a larger radius, by at least 126.84 times the step over the larger area, in metres. -/
theorem f_grows {A B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) : 126.84 * ((B - A) / (B + 0.05)) ≤ f B - f A := by
  have h0 : 0 < A + 0.05 := by linarith
  have h1 : 0 < B + 0.05 := by linarith
  have d : (B - A) / (B + 0.05) ≤ log (B + 0.05) - log (A + 0.05) := by
    rw [← log_div h1.ne' h0.ne']
    refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos (div_pos h1 h0))
    field_simp; ring
  have q : 0 ≤ (B - A) / (B + 0.05) := div_nonneg (by linarith) h1.le
  have e (A : ℝ) : f A = small A + s A * (13.16 * log (A + 0.05) + 116.43) := by unfold f small large; ring
  have m : s A * (13.16 * log (A + 0.05) + 116.43) ≤ s B * (13.16 * log (B + 0.05) + 116.43) :=
    mul_le_mul (s_mono h) (by linarith) (by linarith [log_low hA]) (s_range B).1.le
  rw [e, e]; unfold small; linarith

theorem f_mono {A B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) : f A ≤ f B := by
  have := f_grows hA h
  have : 0 ≤ 126.84 * ((B - A) / (B + 0.05)) := mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
  linarith

theorem round_mono {x y : ℝ} (h : x ≤ y) : round x ≤ round y := Int.floor_le_floor (by linarith)

end Zone
