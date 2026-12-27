import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
What the whole numbers of `landforms_spec.ml` say about real numbers: comparing squares is comparing
with a root, the three brackets hold the squared tangents of 5, 6 and 20 degrees, and the limit from
powers of ten is three less a logarithm, rounded down to a thousandth.
-/

namespace Landforms
open Real

/-- `Exact.below_root` is `a < c √v`. -/
theorem below_root (a c v : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v) :
    (a < 0 ∨ a * a < c * c * v) ↔ a < c * √v := by
  have hr : 0 ≤ c * √v := mul_nonneg hc (sqrt_nonneg v)
  have hs : (c * √v) * (c * √v) = c * c * v := by
    rw [mul_mul_mul_comm, mul_self_sqrt hv]
  rw [← hs]
  constructor
  · rintro (h | h)
    · linarith
    · by_contra hn
      push Not at hn
      nlinarith
  · intro h
    by_cases ha : a < 0
    · exact Or.inl ha
    · exact Or.inr (by push Not at ha; nlinarith)

/-- The index of CoRE Stack, a hundred times the deviations from the mean and a half, is below `k / 10`
exactly when `1000 (n t - s) < (k - 5) √(n q - s²)`. -/
theorem index_below (n s q t k : ℝ) (hn : 0 < n) (hv : 0 < n * q - s * s) :
    (t - s / n) / √(q / n - (s / n) ^ 2) * 100 + 1 / 2 < k / 10
      ↔ 1000 * (n * t - s) < (k - 5) * √(n * q - s * s) := by
  have hd : √(q / n - (s / n) ^ 2) = √(n * q - s * s) / n := by
    rw [show q / n - (s / n) ^ 2 = (n * q - s * s) / n ^ 2 by field_simp, sqrt_div hv.le, sqrt_sq hn.le]
  have hp : 0 < √(n * q - s * s) := sqrt_pos.mpr hv
  rw [hd, show (t - s / n) / (√(n * q - s * s) / n) = (n * t - s) / √(n * q - s * s) by field_simp]
  rw [← sub_pos, ← sub_pos (b := 1000 * (n * t - s))]
  have : k / 10 - ((n * t - s) / √(n * q - s * s) * 100 + 1 / 2)
      = ((k - 5) * √(n * q - s * s) - 1000 * (n * t - s)) / (10 * √(n * q - s * s)) := by
    generalize √(n * q - s * s) = r at hp
    field_simp; ring
  rw [this, div_pos_iff_of_pos_right (by positivity)]

/-- The same for the lower limit. -/
theorem index_above (n s q t k : ℝ) (hn : 0 < n) (hv : 0 < n * q - s * s) :
    -(k / 10) < (t - s / n) / √(q / n - (s / n) ^ 2) * 100 + 1 / 2
      ↔ 1000 * (s - n * t) < (k + 5) * √(n * q - s * s) := by
  have hd : √(q / n - (s / n) ^ 2) = √(n * q - s * s) / n := by
    rw [show q / n - (s / n) ^ 2 = (n * q - s * s) / n ^ 2 by field_simp, sqrt_div hv.le, sqrt_sq hn.le]
  have hp : 0 < √(n * q - s * s) := sqrt_pos.mpr hv
  rw [hd, show (t - s / n) / (√(n * q - s * s) / n) = (n * t - s) / √(n * q - s * s) by field_simp]
  rw [← sub_pos, ← sub_pos (b := 1000 * (s - n * t))]
  have : (n * t - s) / √(n * q - s * s) * 100 + 1 / 2 - -(k / 10)
      = ((k + 5) * √(n * q - s * s) - 1000 * (s - n * t)) / (10 * √(n * q - s * s)) := by
    generalize √(n * q - s * s) = r at hp
    field_simp; ring
  rw [this, div_pos_iff_of_pos_right (by positivity)]

/-! ### The tangents -/

lemma cubic_bracket (c lo hi y : ℝ) (h : 4 * c ^ 3 - 3 * c = y) (hc : 1 / 2 ≤ c) (_ : 1 / 2 ≤ lo) (hh : 1 / 2 ≤ hi)
    (l : 4 * lo ^ 3 - 3 * lo < y) (u : y < 4 * hi ^ 3 - 3 * hi) : lo < c ∧ c < hi := by
  have grow : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → 4 * a ^ 3 - 3 * a ≤ 4 * b ^ 3 - 3 * b := by
    intro a b ha hab
    have : 0 ≤ (b - a) * (4 * (a ^ 2 + a * b + b ^ 2) - 3) := by
      apply mul_nonneg (by linarith); nlinarith
    nlinarith
  constructor
  · by_contra hn; push Not at hn; linarith [grow c lo hc hn]
  · by_contra hn; push Not at hn; linarith [grow hi c hh hn]

lemma half_le_cos (x : ℝ) (h0 : 0 ≤ x) (h : x ≤ π / 3) : 1 / 2 ≤ cos x := by
  rw [← cos_pi_div_three]; exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h

lemma tan_bracket (x lo hi p : ℝ) (hlo : 0 < lo) (h : lo < cos x ∧ cos x < hi)
    (l : p * hi ^ 2 < 1 - hi ^ 2) (u : 1 - lo ^ 2 < (p + 1 / 10 ^ 12) * lo ^ 2) (_ : 0 ≤ p) :
    p < tan x ^ 2 ∧ tan x ^ 2 < p + 1 / 10 ^ 12 := by
  have hc : 0 < cos x := hlo.trans h.1
  have ht : tan x ^ 2 = (1 - cos x ^ 2) / cos x ^ 2 := by rw [tan_eq_sin_div_cos, div_pow, sin_sq]
  have a : cos x ^ 2 < hi ^ 2 := by nlinarith [h.2]
  have b : lo ^ 2 < cos x ^ 2 := by nlinarith [h.1]
  rw [ht, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem twenty : (132474331431 : ℝ) / 10 ^ 12 < tan (20 * π / 180) ^ 2
    ∧ tan (20 * π / 180) ^ 2 < 132474331431 / 10 ^ 12 + 1 / 10 ^ 12 := by
  have h := cos_three_mul (20 * π / 180)
  rw [show 3 * (20 * π / 180) = π / 3 by ring, cos_pi_div_three] at h
  refine tan_bracket _ (939692620785908384 / 10 ^ 18) (939692620785908385 / 10 ^ 18) _ (by norm_num)
    (cubic_bracket _ _ _ _ h.symm (half_le_cos _ (by positivity) (by linarith [pi_pos])) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

lemma cos_fifteen : (9659258262890682867497 / 10 ^ 22 : ℝ) < cos (π / 12) ∧ cos (π / 12) < 9659258262890682867498 / 10 ^ 22 := by
  have h := cos_two_mul (π / 12)
  rw [show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six] at h
  have hp := half_le_cos (π / 12) (by positivity) (by linarith [pi_pos])
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have h0 := sqrt_nonneg (3 : ℝ)
  have l : (1732050807568877293527446 / 10 ^ 24 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have u : √3 < (1732050807568877293527447 / 10 ^ 24 : ℝ) := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> by_contra hn <;> push Not at hn <;> nlinarith

theorem five : (7654266245 : ℝ) / 10 ^ 12 < tan (5 * π / 180) ^ 2
    ∧ tan (5 * π / 180) ^ 2 < 7654266245 / 10 ^ 12 + 1 / 10 ^ 12 := by
  have h := cos_three_mul (5 * π / 180)
  rw [show 3 * (5 * π / 180) = π / 12 by ring] at h
  obtain ⟨l, u⟩ := cos_fifteen
  refine tan_bracket _ (996194698091745532 / 10 ^ 18) (996194698091745533 / 10 ^ 18) _ (by norm_num)
    (cubic_bracket _ _ _ _ h.symm (half_le_cos _ (by positivity) (by linarith [pi_pos])) (by norm_num) (by norm_num)
      (lt_trans (by norm_num) l) (lt_trans u (by norm_num))) (by norm_num) (by norm_num) (by norm_num)

lemma cos_eighteen : (9510565162951535721164 / 10 ^ 22 : ℝ) < cos (π / 10) ∧ cos (π / 10) < 9510565162951535721165 / 10 ^ 22 := by
  have h := cos_two_mul (π / 10)
  rw [show 2 * (π / 10) = π / 5 by ring, cos_pi_div_five] at h
  have hp := half_le_cos (π / 10) (by positivity) (by linarith [pi_pos])
  have l : (2236067977499789696409173 / 10 ^ 24 : ℝ) < √5 := lt_sqrt_of_sq_lt (by norm_num)
  have u : √5 < (2236067977499789696409174 / 10 ^ 24 : ℝ) := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> by_contra hn <;> push Not at hn <;> nlinarith

theorem six : (11046900270 : ℝ) / 10 ^ 12 < tan (6 * π / 180) ^ 2
    ∧ tan (6 * π / 180) ^ 2 < 11046900270 / 10 ^ 12 + 1 / 10 ^ 12 := by
  have h := cos_three_mul (6 * π / 180)
  rw [show 3 * (6 * π / 180) = π / 10 by ring] at h
  obtain ⟨l, u⟩ := cos_eighteen
  refine tan_bracket _ (994521895368273336 / 10 ^ 18) (994521895368273337 / 10 ^ 18) _ (by norm_num)
    (cubic_bracket _ _ _ _ h.symm (half_le_cos _ (by positivity) (by linarith [pi_pos])) (by norm_num) (by norm_num)
      (lt_trans (by norm_num) l) (lt_trans u (by norm_num))) (by norm_num) (by norm_num) (by norm_num)

/-- A slope from 0 to below 90 degrees is less than another exactly when its squared tangent is. So a squared tangent outside the
bracket of an angle tells on which side of it the slope lies. -/
theorem slope_less (x y : ℝ) (hx : 0 ≤ x) (hx' : x < π / 2) (hy : 0 ≤ y) (hy' : y < π / 2) :
    tan x ^ 2 < tan y ^ 2 ↔ x < y := by
  have a : 0 ≤ tan x := tan_nonneg_of_nonneg_of_le_pi_div_two hx hx'.le
  have b : 0 ≤ tan y := tan_nonneg_of_nonneg_of_le_pi_div_two hy hy'.le
  rw [pow_lt_pow_iff_left₀ a b (by norm_num)]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rcases hn.eq_or_lt with e | l
    · rw [e] at h; exact lt_irrefl _ h
    · exact absurd (tan_lt_tan_of_nonneg_of_lt_pi_div_two hy hx' l) (by linarith)
  · exact fun h => tan_lt_tan_of_nonneg_of_lt_pi_div_two hx hy' h

/-! ### The limit -/

lemma power_of_ten (e m : ℕ) (hm : 0 < m) :
    (10 ^ 6 * (10 : ℝ) ^ ((e : ℝ) / m)) ^ m = 10 ^ (6 * m + e) := by
  have h : ((10 : ℝ) ^ ((e : ℝ) / m)) ^ m = 10 ^ e := by
    rw [← rpow_natCast ((10 : ℝ) ^ ((e : ℝ) / m)), ← rpow_mul (by norm_num),
      div_mul_cancel₀ _ (by exact_mod_cast hm.ne'), rpow_natCast]
  rw [mul_pow, h, ← pow_mul, ← pow_add]

lemma power_at_least (e m g : ℕ) (hm : 0 < m) (l : g ^ m ≤ 10 ^ (6 * m + e)) :
    (g : ℝ) ≤ 10 ^ 6 * (10 : ℝ) ^ ((e : ℝ) / m) := by
  apply le_of_pow_le_pow_left₀ hm.ne' (by positivity)
  rw [power_of_ten e m hm]; exact_mod_cast l

lemma power_below (e m g : ℕ) (hm : 0 < m) (u : 10 ^ (6 * m + e) < (g + 1) ^ m) :
    10 ^ 6 * (10 : ℝ) ^ ((e : ℝ) / m) < g + 1 := by
  apply lt_of_pow_lt_pow_left₀ m (by positivity)
  rw [power_of_ten e m hm]; exact_mod_cast u

/-- With `m = 1000` this is `is_tenth_power`: `g` is a million times the `e / m`th power of ten, rounded down.
`limit_is` has the limit: for `e = 3000 - k` a deviation `d` that the step `g` allows, and the step before does not,
is one with `k / 1000` at most three less the logarithm, and `(k + 1) / 1000` more than that for a deviation
greater by a millionth. -/
theorem tenth_power (e m g : ℕ) (hm : 0 < m) (l : g ^ m ≤ 10 ^ (6 * m + e)) (u : 10 ^ (6 * m + e) < (g + 1) ^ m) :
    (g : ℝ) ≤ 10 ^ 6 * (10 : ℝ) ^ ((e : ℝ) / m) ∧ 10 ^ 6 * (10 : ℝ) ^ ((e : ℝ) / m) < g + 1 :=
  ⟨power_at_least e m g hm l, power_below e m g hm u⟩

theorem limit_is (e m g b : ℕ) (d : ℝ) (hm : 0 < m) (hd : 0 ≤ d) (he : 1 ≤ e) (hg : g ^ m ≤ 10 ^ (6 * m + e))
    (hb : 10 ^ (6 * m + (e - 1)) < (b + 1) ^ m) (reach : 1 + d ≤ g / 10 ^ 6) (before : b / 10 ^ 6 < 1 + d) :
    3 - (e : ℝ) / m ≤ 3 - logb 10 (1 + d) ∧ 3 - logb 10 (1 + d + 1 / 10 ^ 6) < 3 - ((e : ℝ) - 1) / m := by
  have ten : (1 : ℝ) < 10 := by norm_num
  constructor
  · have h1 : 1 + d ≤ (10 : ℝ) ^ ((e : ℝ) / m) := by
      refine reach.trans ?_
      rw [div_le_iff₀ (by positivity)]; linarith [power_at_least e m g hm hg]
    have := logb_le_logb_of_le ten (by linarith) h1
    rw [logb_rpow (by norm_num) (by norm_num)] at this
    linarith
  · have h := power_below (e - 1) m b hm hb
    rw [Nat.cast_sub he, Nat.cast_one] at h
    have h2 : (10 : ℝ) ^ (((e : ℝ) - 1) / m) < 1 + d + 1 / 10 ^ 6 := by
      have : (b : ℝ) < (1 + d) * 10 ^ 6 := by rwa [div_lt_iff₀ (by positivity)] at before
      nlinarith
    have := logb_lt_logb ten (by positivity) h2
    rw [logb_rpow (by norm_num) (by norm_num)] at this
    linarith

/-- `Exact.deviates_at_most` with `a = g - 10^6` and the spread `v`: the deviation of `n` heights in centimetres is at most
`a` millionths of a metre. -/
theorem deviates (n v a : ℝ) (hn : 0 < n) (ha : 0 ≤ a) :
    10 ^ 12 * v ≤ (100 * n * a) * (100 * n * a) ↔ √(v / n ^ 2) / 100 ≤ a / 10 ^ 6 := by
  rw [div_le_iff₀ (by norm_num), sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

end Landforms
#print axioms Landforms.five
#print axioms Landforms.six
#print axioms Landforms.twenty
#print axioms Landforms.index_below
#print axioms Landforms.index_above
#print axioms Landforms.below_root
#print axioms Landforms.limit_is
#print axioms Landforms.slope_less
#print axioms Landforms.deviates
