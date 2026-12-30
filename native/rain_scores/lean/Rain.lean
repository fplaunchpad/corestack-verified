import Gamma
import Mathlib.Analysis.Complex.ExponentialBounds
/-! G by one positive series at the rain and at one far split point. -/
namespace Rain
open MeasureTheory ProbabilityTheory Real Set

/-- The probability of at most 1 for the shape a and the rate y. -/
noncomputable def P (a y : ℝ) : ℝ := cdf (gammaMeasure a y) 1

/-! ## The distribution and its tail -/
lemma whole {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : IntegrableOn (fun s : ℝ => s ^ (a - 1) * exp (-(y * s))) (Ioi 0) := by
  by_contra k
  have := integral_rpow_mul_exp_neg_mul_Ioi ha hy
  rw [integral_undef k] at this
  exact (mul_pos (rpow_pos_of_pos (by positivity) a) (Gamma_pos_of_pos ha)).ne this

theorem P_eq {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : P a y = y ^ a / Gamma a * (exp (-y) * Gamma.S y a) := by
  have low : exp (-y) * Gamma.S y a = ∫ s in Ioc (0:ℝ) 1, s ^ (a - 1) * exp (-(y * s)) := by
    rw [Gamma.S, intervalIntegral.integral_of_le zero_le_one, ← mul_assoc, ← exp_add]; simp
  have i1 := (whole ha hy).mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0)
  have f0 : ∀ s : ℝ, 0 < s → gammaPDFReal a y s = y ^ a / Gamma a * (s ^ (a - 1) * exp (-(y * s))) := by
    intro s hs; rw [gammaPDFReal, if_pos hs.le]; ring
  have z : ∫ s in Iic (0:ℝ), gammaPDFReal a y s = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by rw [gammaPDFReal, if_neg (not_le.mpr hs)]
  have j0 : IntegrableOn (gammaPDFReal a y) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact (integrableOn_zero).congr_fun (fun s hs => by rw [gammaPDFReal, if_neg (not_le.mpr hs)]) measurableSet_Iio
  have j1 : IntegrableOn (gammaPDFReal a y) (Ioc 0 1) :=
    IntegrableOn.congr_fun (i1.const_mul (y ^ a / Gamma a)) (fun s hs => (f0 s hs.1).symm) measurableSet_Ioc
  rw [P, cdf_gammaMeasure_eq_integral ha hy, ← Iic_union_Ioc_eq_Iic zero_le_one,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc j0 j1, z, zero_add, low, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => f0 s hs.1

/-- What is left beyond 1 is at most 2^a e^(-y/2). -/
theorem tail_le {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : 1 - P a y ≤ 2 ^ a * exp (-(y / 2)) := by
  have g := Gamma_pos_of_pos ha
  have low : exp (-y) * Gamma.S y a = ∫ s in Ioc (0:ℝ) 1, s ^ (a - 1) * exp (-(y * s)) := by
    rw [Gamma.S, intervalIntegral.integral_of_le zero_le_one, ← mul_assoc, ← exp_add]; simp
  have w := whole ha hy
  have w2 := whole ha (half_pos hy)
  have total : (∫ s in Ioc (0:ℝ) 1, s ^ (a - 1) * exp (-(y * s))) + ∫ s in Ioi (1:ℝ), s ^ (a - 1) * exp (-(y * s)) = (1 / y) ^ a * Gamma a := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (w.mono_set Ioc_subset_Ioi_self) (w.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one, integral_rpow_mul_exp_neg_mul_Ioi ha hy]
  have up : ∫ s in Ioi (1:ℝ), s ^ (a - 1) * exp (-(y * s)) ≤ exp (-(y / 2)) * ((1 / (y / 2)) ^ a * Gamma a) := by
    rw [← integral_rpow_mul_exp_neg_mul_Ioi ha (half_pos hy), ← integral_const_mul]
    calc _ ≤ ∫ s in Ioi (1:ℝ), exp (-(y / 2)) * (s ^ (a - 1) * exp (-(y / 2 * s))) := by
          refine setIntegral_mono_on (w.mono_set (Ioi_subset_Ioi zero_le_one)) ((w2.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _) measurableSet_Ioi fun s hs => ?_
          have h : (1:ℝ) < s := hs
          have s0 : 0 < s := by linarith
          rw [mul_left_comm, ← exp_add]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg s0.le _)
          nlinarith
      _ ≤ _ := by
          refine setIntegral_mono_set (w2.const_mul _) ?_ (Ioi_subset_Ioi zero_le_one).eventuallyLE
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have h : (0:ℝ) < s := hs
          simp only [Pi.zero_apply]; positivity
  have q := rpow_pos_of_pos hy a
  have e1 : y ^ a * (1 / y) ^ a = 1 := by rw [← mul_rpow hy.le (by positivity)]; simp [hy.ne']
  have e2 : y ^ a * (1 / (y / 2)) ^ a = 2 ^ a := by rw [← mul_rpow hy.le (by positivity)]; congr 1; field_simp
  have k : y ^ a / Gamma a * (∫ s in Ioi (1:ℝ), s ^ (a - 1) * exp (-(y * s))) ≤ y ^ a / Gamma a * (exp (-(y / 2)) * ((1 / (y / 2)) ^ a * Gamma a)) :=
    mul_le_mul_of_nonneg_left up (by positivity)
  have k2 : y ^ a / Gamma a * (exp (-(y / 2)) * ((1 / (y / 2)) ^ a * Gamma a)) = 2 ^ a * exp (-(y / 2)) := by rw [← e2]; field_simp
  have k3 : y ^ a / Gamma a * ((1 / y) ^ a * Gamma a) = 1 := by
    have : y ^ a / Gamma a * ((1 / y) ^ a * Gamma a) = y ^ a * (1 / y) ^ a := by generalize (1 / y) ^ a = x; field_simp
    rw [this, e1]
  rw [P_eq ha hy, low]; rw [← total, mul_add] at k3; linarith

/-- One split point for every shape: beyond 7a/5 + 66 less than e^(-33) is left. -/
theorem split_far {a y : ℝ} (ha : 0 < a) (h : 7 / 5 * a + 66 ≤ y) : 1 - P a y ≤ exp (-33) := by
  refine (tail_le ha (by linarith)).trans ?_
  rw [rpow_def_of_pos two_pos, ← exp_add]
  have := log_two_lt_d9
  exact exp_le_exp.mpr (by nlinarith)

/-! ## The series -/
/-- T = a S = 1 + y/(a+1) (1 + y/(a+2) (...)), from the place j on. -/
noncomputable def T (a y : ℝ) (j : ℕ) : ℝ := (a + j) * Gamma.S y (a + j)
/-- Its first n + 1 terms. -/
noncomputable def part (a y : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | j, n + 1 => 1 + y / (a + (j + 1 : ℕ)) * part a y (j + 1) n

theorem T_step {a y : ℝ} (ha : 0 < a) (j : ℕ) : T a y j = 1 + y / (a + (j + 1 : ℕ)) * T a y (j + 1) := by
  have h : 0 < a + ((j + 1 : ℕ) : ℝ) := by positivity
  unfold T; rw [Gamma.S_step y (by positivity : 0 < a + (j : ℝ))]
  rw [show a + (j : ℝ) + 1 = a + ((j + 1 : ℕ) : ℝ) by push_cast; ring]; field_simp
theorem T_ge {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (j : ℕ) : 1 ≤ T a y j := by
  rw [T_step ha]; have : 0 ≤ T a y (j + 1) := mul_nonneg (by positivity) (Gamma.S_nonneg _ _)
  have : 0 ≤ y / (a + ((j + 1 : ℕ) : ℝ)) * T a y (j + 1) := by positivity
  linarith
theorem part_ge {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (n : ℕ) : ∀ j, 1 ≤ part a y j n := by
  induction n with
  | zero => intro j; simp [part]
  | succ n ih => intro j; rw [part]; have := ih (j + 1); have : 0 ≤ y / (a + ((j + 1 : ℕ) : ℝ)) * part a y (j + 1) n := by positivity
                 linarith
theorem part_le {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (n : ℕ) : ∀ j, part a y j n ≤ T a y j := by
  induction n with
  | zero => intro j; simpa [part] using T_ge ha hy j
  | succ n ih => intro j; rw [part, T_step ha]; have := ih (j + 1); gcongr
/-- Behind the place 2 y the rest halves with each term. -/
theorem rest_halves {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (n : ℕ) : ∀ j : ℕ, 2 * y ≤ a + j → T a y j ≤ part a y j n * (1 + 1 / 2 ^ n) := by
  have two : ∀ j : ℕ, 2 * y ≤ a + j → T a y j ≤ 2 := by
    intro j h
    have p : 0 < a + (j : ℝ) := by positivity
    have s := Gamma.S_start p hy (by linarith)
    unfold T
    calc _ ≤ (a + j) * (1 / (a + j - y)) := by gcongr
      _ ≤ 2 := by rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  induction n with
  | zero => intro j h; have := two j h; simp [part]; linarith
  | succ n ih =>
    intro j h
    have h' : 2 * y ≤ a + ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have p : 0 < a + ((j + 1 : ℕ) : ℝ) := by positivity
    have i := ih (j + 1) h'
    have c0 : 0 ≤ y / (a + ((j + 1 : ℕ) : ℝ)) := by positivity
    have c1 : y / (a + ((j + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by rw [div_le_iff₀ p]; linarith
    have b := (part_le ha hy n (j + 1)).trans (two (j + 1) h')
    have b0 := part_ge ha hy n (j + 1)
    rw [T_step ha, part]
    generalize y / (a + ((j + 1 : ℕ) : ℝ)) = c at *
    generalize part a y (j + 1) n = q at *
    have k : c * q ≤ 1 := by nlinarith
    have e : (1:ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    have t0 : (0:ℝ) < 1 / 2 ^ n := by positivity
    rw [e]; generalize (1:ℝ) / 2 ^ n = t at *
    have := mul_le_mul_of_nonneg_left i c0
    nlinarith
/-- M terms to come behind 2 y, and n more. -/
theorem T_le {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (n M : ℕ) : ∀ j : ℕ, 2 * y ≤ a + (j + M : ℕ) → T a y j ≤ part a y j (M + n) * (1 + 1 / 2 ^ n) := by
  induction M with
  | zero => intro j h; rw [zero_add]; exact rest_halves ha hy n j (by simpa using h)
  | succ M ih =>
    intro j h
    have i := ih (j + 1) (by rw [show j + 1 + M = j + (M + 1) by ring]; exact h)
    rw [show M + 1 + n = (M + n) + 1 by ring, part, T_step ha]
    have c0 : 0 ≤ y / (a + ((j + 1 : ℕ) : ℝ)) := by positivity
    have t0 : (0:ℝ) < 1 / 2 ^ n := by positivity
    have := mul_le_mul_of_nonneg_left i c0
    nlinarith

/-! ## The shape between two numbers -/
lemma share_le {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    r * a / (a + (j : ℝ)) ≤ r * b / (b + (j : ℝ)) ∧ r * b / (b + (j : ℝ)) ≤ b / a * (r * a / (a + (j : ℝ))) := by
  have hb : 0 < b := by linarith
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hr j0) (sub_nonneg.mpr h)]
  · rw [show b / a * (r * a / (a + (j : ℝ))) = r * b / (a + j) by field_simp]
    gcongr
/-- The series grows with the shape when the rain, as a share r of the mean, is kept, and no faster than its power. -/
theorem part_shape {a b r : ℝ} (ha : 0 < a) (h : a ≤ b) (hr : 0 ≤ r) (n : ℕ) :
    ∀ j, part a (r * a) j n ≤ part b (r * b) j n ∧ part b (r * b) j n ≤ (b / a) ^ n * part a (r * a) j n := by
  have hb : 0 < b := by linarith
  have q : 1 ≤ b / a := (one_le_div ha).mpr h
  induction n with
  | zero => intro j; simp [part]
  | succ n ih =>
    intro j
    obtain ⟨i1, i2⟩ := ih (j + 1)
    obtain ⟨s1, s2⟩ := share_le ha h r hr (j + 1)
    have p := part_ge ha (mul_nonneg hr ha.le) n (j + 1)
    have p' := part_ge hb (mul_nonneg hr hb.le) n (j + 1)
    have c0 : 0 ≤ r * a / (a + ((j + 1 : ℕ) : ℝ)) := by positivity
    have c1 : 0 ≤ r * b / (b + ((j + 1 : ℕ) : ℝ)) := by positivity
    simp only [part]
    constructor
    · gcongr
    · have k := mul_le_mul s2 i2 (by linarith) (by positivity)
      have q1 : (1:ℝ) ≤ (b / a) ^ (n + 1) := one_le_pow₀ q
      calc _ ≤ 1 + b / a * (r * a / (a + ((j + 1 : ℕ) : ℝ))) * ((b / a) ^ n * part a (r * a) (j + 1) n) := by linarith
        _ = 1 + (b / a) ^ (n + 1) * (r * a / (a + ((j + 1 : ℕ) : ℝ)) * part a (r * a) (j + 1) n) := by ring
        _ ≤ _ := by rw [mul_add, mul_one]; linarith
/-- No value of the gamma function is left. -/
theorem P_quotient {a y v : ℝ} (ha : 0 < a) (hy : 0 < y) (hv : 0 < v) : P a y = exp (a * log (y / v) + (v - y)) * (T a y 0 / T a v 0) * P a v := by
  have g := Gamma_pos_of_pos ha
  have t : ∀ y, 0 ≤ y → a * Gamma.S y a = T a y 0 := by intro y _; simp [T]
  have t1 := T_ge ha hv.le 0
  have s : ∀ y, 0 ≤ y → Gamma.S y a = T a y 0 / a := by intro y h; rw [← t y h]; field_simp
  rw [P_eq ha hy, P_eq ha hv, s y hy.le, s v hv.le, exp_add, mul_comm a, ← rpow_def_of_pos (div_pos hy hv), div_rpow hy.le hv.le,
    show v - y = v + -y by ring, exp_add]
  have q := rpow_pos_of_pos hv a
  have e : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
  have : T a v 0 ≠ 0 := by positivity
  field_simp
  linear_combination (-(T a y 0)) * e
end Rain
