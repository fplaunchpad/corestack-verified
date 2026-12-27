import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The gamma distribution as a fraction of two numbers with simple recursions

For shape `a` and rate `y`, the probability of at most 1 is `S d / (1 + S d)`. Here `S = S 0`, with
`(a + i) S i = 1 + y S (i+1)`, and `d = d 0`, with `d i = y + (i + 1 - a) u i` and
`u i = d (i+1) / (d (i+1) + i + 1)`. The gamma function, powers and exponentials cancel. -/

namespace Gamma
open MeasureTheory ProbabilityTheory Real Set Filter Topology

variable {a y : ℝ}

/-! ## The part up to 1 -/

/-- `e^y` times the integral of `s^(c-1) e^(-ys)` from 0 to 1. -/
noncomputable def S (y c : ℝ) : ℝ := exp y * ∫ s in (0:ℝ)..1, s ^ (c - 1) * exp (-(y * s))

lemma part_integrable (y : ℝ) {c : ℝ} (hc : 0 < c) : IntervalIntegrable (fun s : ℝ => s ^ (c - 1) * exp (-(y * s))) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by fun_prop)

lemma S_nonneg (y c : ℝ) : 0 ≤ S y c :=
  mul_nonneg (exp_pos _).le (intervalIntegral.integral_nonneg zero_le_one fun _ hs => mul_nonneg (rpow_nonneg hs.1 _) (exp_pos _).le)

lemma S_step (y : ℝ) {c : ℝ} (hc : 0 < c) : c * S y c = 1 + y * S y (c + 1) := by
  have i1 := part_integrable y hc
  have i2 := part_integrable y (c := c + 1) (by linarith)
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1) zero_le_one
    (f := fun s : ℝ => s ^ c * exp (-(y * s)))
    (f' := fun s => c * (s ^ (c - 1) * exp (-(y * s))) - y * (s ^ (c + 1 - 1) * exp (-(y * s))))
    ((continuousOn_id.rpow_const fun _ _ => Or.inr hc.le).mul (by fun_prop))
    (fun s hs => by
      have h1 := hasDerivAt_rpow_const (p := c) (Or.inl hs.1.ne')
      have h2 := (((hasDerivAt_id s).const_mul y).neg).exp
      refine (h1.mul h2).congr_deriv ?_
      simp only [id, Pi.neg_apply, add_sub_cancel_right]; ring)
    ((i1.const_mul c).sub (i2.const_mul y))
  rw [intervalIntegral.integral_sub (i1.const_mul c) (i2.const_mul y), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, zero_rpow hc.ne'] at k
  simp only [one_rpow, mul_one, one_mul, zero_mul, sub_zero] at k
  have e : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  unfold S; linear_combination exp y * k + e

lemma S_anti (y : ℝ) {c : ℝ} (hc : 0 < c) : S y (c + 1) ≤ S y c := by
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (part_integrable y (by linarith)) (part_integrable y hc) fun s hs => ?_) (exp_pos _).le
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (by linarith)) (exp_pos _).le

/-- Where the recursion starts. -/
lemma S_start {c : ℝ} (hc : 0 < c) (y0 : 0 ≤ y) (h : y < c) : S y c ≤ 1 / (c - y) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [S_step y hc, mul_le_mul_of_nonneg_left (S_anti y hc) y0]

/-! ## The part from 1 on -/

/-- The integral of `(s-1)^n s^(-e) e^(-ys)` from 1 on. -/
noncomputable def K (y : ℝ) (n : ℕ) (e : ℝ) : ℝ := ∫ s in Ioi (1:ℝ), (s - 1) ^ n * s ^ (-e) * exp (-(y * s))

lemma tail_small (hy : 0 < y) (n : ℕ) (e : ℝ) :
    (fun s : ℝ => (s - 1) ^ n * s ^ (-e) * exp (-(y * s))) =O[atTop] fun s => exp (-(y / 2) * s) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop ((n:ℝ) - e) (half_pos hy)).isBigO
  refine Asymptotics.IsBigO.trans (g := fun s : ℝ => s ^ ((n:ℝ) - e) * exp (-(y * s))) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    have s0 : 0 < s := by linarith
    rw [one_mul, norm_of_nonneg (by have := sub_nonneg.mpr hs; positivity), norm_of_nonneg (by positivity), sub_eq_add_neg (n:ℝ),
      rpow_add s0, rpow_natCast]
    gcongr; linarith
  · refine (h.mul (Asymptotics.isBigO_refl (fun s : ℝ => exp (-(y * s))) atTop)).congr_right fun s => ?_
    rw [← exp_add]; ring_nf

lemma tail_continuous (y : ℝ) (n : ℕ) (e : ℝ) : ContinuousOn (fun s : ℝ => (s - 1) ^ n * s ^ (-e) * exp (-(y * s))) (Ici 1) := by
  refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) (continuousOn_id.rpow_const fun s hs => Or.inl ?_)) (by fun_prop)
  have : (1:ℝ) ≤ s := hs
  exact (by linarith : (0:ℝ) < s).ne'

lemma tail_integrable (hy : 0 < y) (n : ℕ) (e : ℝ) :
    IntegrableOn (fun s : ℝ => (s - 1) ^ n * s ^ (-e) * exp (-(y * s))) (Ioi 1) :=
  integrable_of_isBigO_exp_neg (half_pos hy) (tail_continuous y n e) (tail_small hy n e)

lemma K_pos (hy : 0 < y) (n : ℕ) (e : ℝ) : 0 < K y n e := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (tail_integrable hy n e)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h : (1:ℝ) < s := hs
    have := sub_pos.mpr h
    have : 0 < s := by linarith
    simp only [Pi.zero_apply]; positivity
  · refine lt_of_lt_of_le (b := volume (Ioi (1:ℝ))) (by simp) (measure_mono fun s hs => ⟨?_, hs⟩)
    have h : (1:ℝ) < s := hs
    have := sub_pos.mpr h
    have : 0 < s := by linarith
    exact (by positivity : 0 < (s - 1) ^ n * s ^ (-e) * exp (-(y * s))).ne'

/-- `s = 1 + (s - 1)`. -/
lemma K_split (hy : 0 < y) (n : ℕ) (e : ℝ) : K y n e = K y n (e + 1) + K y (n + 1) (e + 1) := by
  unfold K
  rw [← integral_add (tail_integrable hy _ _) (tail_integrable hy _ _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have h : (0:ℝ) < s := lt_trans one_pos hs
  have k : s ^ (-e) = s ^ (-(e + 1)) * s := by rw [← rpow_add_one h.ne']; ring_nf
  simp only [k, pow_succ]; ring

/-- Integration by parts. At 1 the function is `e^(-y)` for `n = 0`, and 0 for other `n`. -/
lemma K_parts (hy : 0 < y) (n : ℕ) (e : ℝ) :
    y * K y n e + e * K y n (e + 1) = (if n = 0 then exp (-y) else n * K y (n - 1) e) := by
  have i0 := (tail_integrable hy n e).const_mul y
  have i1 := (tail_integrable hy n (e + 1)).const_mul e
  have i2 := (tail_integrable hy (n - 1) e).const_mul (n:ℝ)
  have lim : Tendsto (fun s : ℝ => (s - 1) ^ n * s ^ (-e) * exp (-(y * s))) atTop (𝓝 0) := by
    refine (tail_small hy n e).trans_tendsto ?_
    exact tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith)).mpr tendsto_id)
  have k := integral_Ioi_of_hasDerivAt_of_tendsto (a := 1) (f := fun s : ℝ => (s - 1) ^ n * s ^ (-e) * exp (-(y * s)))
    (f' := fun s => n * ((s - 1) ^ (n - 1) * s ^ (-e) * exp (-(y * s)))
      - (y * ((s - 1) ^ n * s ^ (-e) * exp (-(y * s))) + e * ((s - 1) ^ n * s ^ (-(e + 1)) * exp (-(y * s)))))
    ((tail_continuous y n e) 1 self_mem_Ici)
    (fun s hs => by
      have h : (0:ℝ) < s := lt_trans one_pos hs
      have h0 := ((hasDerivAt_id s).sub_const 1).pow n
      have h1 := hasDerivAt_rpow_const (p := -e) (Or.inl h.ne')
      have h2 := (((hasDerivAt_id s).const_mul y).neg).exp
      refine ((h0.mul h1).mul h2).congr_deriv ?_
      simp only [id, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply]; rw [show -(e + 1) = -e - 1 by ring]; ring)
    (i2.sub (i0.add i1)) lim
  have j : IntegrableOn (fun s => y * ((s - 1) ^ n * s ^ (-e) * exp (-(y * s))) + e * ((s - 1) ^ n * s ^ (-(e + 1)) * exp (-(y * s)))) (Ioi 1) := i0.add i1
  rw [integral_sub i2 j, integral_add i0 i1, integral_const_mul, integral_const_mul, integral_const_mul] at k
  change n * K y (n - 1) e - (y * K y n e + e * K y n (e + 1)) = _ at k
  split_ifs with z
  · subst z; simp only [Nat.cast_zero, zero_mul, pow_zero, one_rpow, one_mul, mul_one] at k; linarith
  · simp only [sub_self, zero_pow z, zero_mul] at k; linarith

/-- A share: how much of `K` is left with one more power below. -/
noncomputable def u (a y : ℝ) (n : ℕ) : ℝ := K y n (n + 1 - a + 1) / K y n (n + 1 - a)

noncomputable def d (a y : ℝ) (n : ℕ) : ℝ := y + (n + 1 - a) * u a y n

lemma u_range (a : ℝ) (hy : 0 < y) (n : ℕ) : 0 ≤ u a y n ∧ u a y n ≤ 1 := by
  have p := K_pos hy n (n + 1 - a)
  refine ⟨(div_pos (K_pos hy _ _) p).le, (div_le_one p).mpr ?_⟩
  linarith [K_split hy n (n + 1 - a), K_pos hy (n + 1) (n + 1 - a + 1)]

lemma d_eq (hy : 0 < y) (n : ℕ) : d a y n * K y n (n + 1 - a) = y * K y n (n + 1 - a) + (n + 1 - a) * K y n (n + 1 - a + 1) := by
  have := (K_pos hy n (n + 1 - a)).ne'
  unfold d u; field_simp

lemma d_pos (a : ℝ) (hy : 0 < y) (n : ℕ) : 0 < d a y n := by
  have h := d_eq (a := a) hy n
  rw [K_parts hy] at h
  refine pos_of_mul_pos_left (b := K y n (n + 1 - a)) (h ▸ ?_) (K_pos hy _ _).le
  split_ifs with z
  · exact exp_pos _
  · exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero z) (K_pos hy _ _)

lemma u_step (a : ℝ) (hy : 0 < y) (n : ℕ) : u a y n = d a y (n + 1) / (d a y (n + 1) + (n + 1)) := by
  have h := d_eq (a := a) hy (n + 1)
  rw [K_parts hy, if_neg n.succ_ne_zero, Nat.add_sub_cancel] at h
  have s := K_split hy n (n + 1 - a)
  have p := K_pos hy n (n + 1 - a)
  have p' := K_pos hy n (n + 1 - a + 1)
  have q := d_pos a hy (n + 1)
  push_cast at h
  rw [show (n:ℝ) + 1 + 1 - a = n + 1 - a + 1 by ring] at h
  have : (0:ℝ) < n + 1 := by positivity
  unfold u; rw [div_eq_div_iff p.ne' (by positivity)]
  linear_combination -h - d a y (n + 1) * s

/-! ## Together -/

theorem cdf_eq (ha : 0 < a) (hy : 0 < y) :
    cdf (gammaMeasure a y) 1 = S y a * d a y 0 / (1 + S y a * d a y 0) := by
  have g := Gamma_pos_of_pos ha
  have q := rpow_pos_of_pos hy a
  have f0 : ∀ s : ℝ, 0 < s → gammaPDFReal a y s = y ^ a / Gamma a * (s ^ (a - 1) * exp (-(y * s))) := by
    intro s hs; rw [gammaPDFReal, if_pos hs.le]; ring
  have whole : IntegrableOn (fun s : ℝ => s ^ (a - 1) * exp (-(y * s))) (Ioi 0) := by
    by_contra k
    have := integral_rpow_mul_exp_neg_mul_Ioi ha hy
    rw [integral_undef k] at this
    exact (mul_pos (rpow_pos_of_pos (by positivity) a) g).ne this
  have i1 : IntegrableOn (fun s : ℝ => s ^ (a - 1) * exp (-(y * s))) (Ioc 0 1) := whole.mono_set Ioc_subset_Ioi_self
  have low : exp y * ∫ s in Ioc (0:ℝ) 1, s ^ (a - 1) * exp (-(y * s)) = S y a := by
    rw [S, intervalIntegral.integral_of_le zero_le_one]
  have high : exp y * (∫ s in Ioi (1:ℝ), s ^ (a - 1) * exp (-(y * s))) * d a y 0 = 1 := by
    have h := d_eq (a := a) hy 0
    rw [K_parts hy, if_pos rfl] at h
    have k : K y 0 ((0:ℕ) + 1 - a) = ∫ s in Ioi (1:ℝ), s ^ (a - 1) * exp (-(y * s)) := by
      unfold K; congr 1; funext s; push_cast; rw [pow_zero, one_mul]; ring_nf
    rw [← k, mul_assoc, mul_comm _ (d a y 0), h, ← exp_add]; simp
  have total : (∫ s in Ioc (0:ℝ) 1, s ^ (a - 1) * exp (-(y * s))) + ∫ s in Ioi (1:ℝ), s ^ (a - 1) * exp (-(y * s))
      = Gamma a / y ^ a := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 (whole.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one, integral_rpow_mul_exp_neg_mul_Ioi ha hy, one_div, inv_rpow hy.le]
    field_simp
  have below : cdf (gammaMeasure a y) 1 = y ^ a / Gamma a * ∫ s in Ioc (0:ℝ) 1, s ^ (a - 1) * exp (-(y * s)) := by
    have z : ∫ s in Iic (0:ℝ), gammaPDFReal a y s = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by rw [gammaPDFReal, if_neg (not_le.mpr hs)]
    have j0 : IntegrableOn (gammaPDFReal a y) (Iic 0) := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      exact (integrableOn_zero).congr_fun (fun s hs => by rw [gammaPDFReal, if_neg (not_le.mpr hs)]) measurableSet_Iio
    have j1 : IntegrableOn (gammaPDFReal a y) (Ioc 0 1) :=
      IntegrableOn.congr_fun (i1.const_mul (y ^ a / Gamma a)) (fun s hs => (f0 s hs.1).symm) measurableSet_Ioc
    rw [cdf_gammaMeasure_eq_integral ha hy, ← Iic_union_Ioc_eq_Iic zero_le_one,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc j0 j1, z, zero_add, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => f0 s hs.1
  rw [below, ← low]
  generalize (∫ s in Ioc (0:ℝ) 1, s ^ (a - 1) * exp (-(y * s))) = I at *
  generalize (∫ s in Ioi (1:ℝ), s ^ (a - 1) * exp (-(y * s))) = C at *
  have e := exp_pos y
  have p := d_pos a hy 0
  have s0 : 0 ≤ exp y * I * d a y 0 := mul_nonneg (low ▸ S_nonneg y a) p.le
  rw [eq_div_iff (by linarith)]
  have t : y ^ a * (I + C) = Gamma a := by rw [total]; field_simp
  field_simp
  linear_combination (- I) * y ^ a * high + I * exp y * d a y 0 * t

end Gamma
