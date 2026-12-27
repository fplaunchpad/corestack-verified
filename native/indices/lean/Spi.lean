import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.CDF
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! # The standardised precipitation index over the real numbers

The definition of `rule.md`, and what it takes to decide whether the index is under -1.5.
The rain of the past years is `past`, that of the window `x`, in any unit. -/

namespace Spi
open MeasureTheory ProbabilityTheory Real Set
open scoped Pointwise

/-! ## The definition -/

/-- The standard normal distribution. -/
noncomputable def N (s : ℝ) : ℝ := cdf (gaussianReal 0 1) s

section
variable {n : ℕ} (past : Fin n → ℝ)

/-- The years with rain. -/
noncomputable def wet : Finset (Fin n) := Finset.univ.filter (0 < past ·)

/-- The share of the years without rain. -/
noncomputable def dryShare : ℝ := (n - (wet past).card : ℝ) / n

noncomputable def mean : ℝ := (∑ i ∈ wet past, past i) / (wet past).card

/-- Logarithm of the mean less the mean of the logarithms, over the wet years. -/
noncomputable def gap : ℝ := log (mean past) - (∑ i ∈ wet past, log (past i)) / (wet past).card

/-- Thom's estimate of the shape. -/
noncomputable def shape : ℝ := (1 + √(1 + 4 * gap past / 3)) / (4 * gap past)

noncomputable def scale : ℝ := mean past / shape past

/-- The gamma distribution with this shape and scale. Mathlib takes 1 / scale. -/
noncomputable def G (x : ℝ) : ℝ := cdf (gammaMeasure (shape past) (1 / scale past)) x

/-- The probability of a total of at most `x`. -/
noncomputable def H (x : ℝ) : ℝ := dryShare past + (1 - dryShare past) * (if 0 < x then G past x else 0)

/-- What the program asks of the past years: at least three with rain, not all alike. The shape needs
    only that they are not all alike (`gap_pos_iff`). Three is a CHOICE of `rule.md`. -/
def HasSpi : Prop := 3 ≤ (wet past).card ∧ ∃ i ∈ wet past, ∃ j ∈ wet past, past i ≠ past j

/-- `H` cut to 0.000001 and 0.999999. `H` is 0 when there is no rain and no dry year, and no number
    has `N s = 0`. -/
noncomputable def cutH (x : ℝ) : ℝ := min (max (H past x) 0.000001) 0.999999

/-- `s` is the index of the total `x`. -/
def IsSpi (x s : ℝ) : Prop := N s = cutH past x

/-! ## The normal distribution -/

end

lemma N_eq (s : ℝ) : N s = ∫ t in Iic s, gaussianPDFReal 0 1 t := by
  rw [N, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

lemma N_sub (a b : ℝ) : N b - N a = ∫ t in a..b, gaussianPDFReal 0 1 t := by
  rw [N_eq, N_eq, intervalIntegral.integral_Iic_sub_Iic] <;>
  exact (integrable_gaussianPDFReal _ _).integrableOn

lemma continuous_pdf : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

theorem N_strictMono : StrictMono N := by
  intro a b h
  have := N_sub a b
  have p : 0 < ∫ t in a..b, gaussianPDFReal 0 1 t :=
    intervalIntegral.intervalIntegral_pos_of_pos (continuous_pdf.intervalIntegrable _ _)
      (fun x => gaussianPDFReal_pos _ _ _ one_ne_zero) h
  linarith

theorem N_continuous : Continuous N := by
  have e : N = fun s => N 0 + ∫ t in (0:ℝ)..s, gaussianPDFReal 0 1 t := by
    funext s; have := N_sub 0 s; linarith
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => continuous_pdf.intervalIntegrable a b) 0)

/-- Every probability strictly between 0 and 1 has one index. -/
theorem exists_unique_index (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : ∃! s, N s = h := by
  have lo := (tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds h0)
  have hi := (tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds h1)
  obtain ⟨a, ha⟩ := lo.exists
  obtain ⟨b, hb⟩ := hi.exists
  have ha : N a < h := ha
  have hb : h < N b := hb
  have ab : a ≤ b := (N_strictMono.lt_iff_lt.mp (ha.trans hb)).le
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc ab N_continuous.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨s, hs, fun t ht => N_strictMono.injective (ht.trans hs.symm)⟩

/-- Every total has one index, whatever the past years. -/
theorem spi_exists_unique {n : ℕ} (past : Fin n → ℝ) (x : ℝ) : ∃! s, IsSpi past x s :=
  exists_unique_index _ (lt_min (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))

/-- Without the cut a season without rain would have no index when no past year was dry. -/
theorem no_index_uncut {n : ℕ} (past : Fin n → ℝ) (d : dryShare past = 0) (s : ℝ) : N s ≠ H past 0 := by
  have p : 0 < N s := lt_of_le_of_lt (cdf_nonneg (gaussianReal 0 1) (s-1)) (N_strictMono (by linarith : s - 1 < s))
  simp only [H, lt_irrefl, if_false, mul_zero, add_zero, d]; exact p.ne'

/-- Cutting the probability does not change on which side of `c` it lies. -/
theorem cut_changes_nothing (h c : ℝ) (lo : 0.000001 < c) (hi : c < 0.999999) :
    min (max h 0.000001) 0.999999 < c ↔ h < c := by
  constructor
  · intro k
    rcases min_lt_iff.mp k with k | k
    · exact (max_lt_iff.mp k).1
    · linarith
  · intro k; exact min_lt_of_left_lt (max_lt k lo)

/-! ## The value at -1.5 -/

lemma N_zero : N 0 = 1/2 := by
  have m : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have a : (gaussianReal 0 1).real (Iic 0) = (gaussianReal 0 1).real (Ici 0) := by
    conv_lhs => rw [← m]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1; ext x; simp
  have b : (gaussianReal 0 1).real (Ici 0) = (gaussianReal 0 1).real (Ioi 0) := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measureReal_congr Ioi_ae_eq_Ici.symm
  have c : (gaussianReal 0 1).real (Iic 0) + (gaussianReal 0 1).real (Ioi 0) = 1 := by
    have := probReal_add_probReal_compl (μ := gaussianReal 0 1) (s := Iic (0:ℝ)) measurableSet_Iic
    rwa [compl_Iic] at this
  rw [N, cdf_eq_real]; linarith

/-- The first 16 terms of the series of exp(-t²/2). -/
noncomputable def series (t : ℝ) : ℝ := ∑ k ∈ Finset.range 16, (-t^2/2)^k / (k.factorial : ℝ)

lemma series_close (t : ℝ) (h : t ∈ Icc (-3/2 : ℝ) 0) : |exp (-t^2/2) - series t| ≤ 1/10^12 := by
  have u : |(-t^2/2 : ℝ)| ≤ 9/8 := by
    rw [abs_le]; constructor <;> nlinarith [h.1, h.2, sq_nonneg t]
  have b := Complex.exp_bound' (x := ((-t^2/2 : ℝ) : ℂ)) (n := 16) (by
    rw [Complex.norm_real, Real.norm_eq_abs]; push_cast; linarith)
  rw [Complex.norm_real, Real.norm_eq_abs] at b
  have e : Complex.exp ((-t^2/2 : ℝ) : ℂ) - ∑ m ∈ Finset.range 16, ((-t^2/2 : ℝ) : ℂ)^m / (m.factorial : ℂ)
      = ((exp (-t^2/2) - series t : ℝ) : ℂ) := by
    unfold series; push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at b
  refine b.trans ?_
  have p : |(-t^2/2 : ℝ)|^16 ≤ (9/8)^16 := pow_le_pow_left₀ (abs_nonneg _) u 16
  have f : ((16).factorial : ℝ) = 20922789888000 := by norm_num [Nat.factorial]
  rw [f]
  calc |(-t^2/2 : ℝ)|^16 / 20922789888000 * 2 ≤ (9/8)^16 / 20922789888000 * 2 := by gcongr
    _ ≤ 1/10^12 := by norm_num

lemma series_continuous : Continuous series := by unfold series; fun_prop

lemma series_integral : ∫ t in (-3/2 : ℝ)..0, series t = ∑ k ∈ Finset.range 16, (-1/2 : ℝ)^k / (k.factorial : ℝ) * ((3/2)^(2*k+1) / (2*k+1)) := by
  unfold series
  rw [intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ t : ℝ, (-t^2/2)^k / (k.factorial : ℝ) = (-1/2 : ℝ)^k / (k.factorial : ℝ) * t^(2*k) := by
    intro t; rw [show -t^2/2 = (-1/2) * t^2 by ring, mul_pow, ← pow_mul]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  congr 1
  have o : (-3/2 : ℝ)^(2*k+1) = -(3/2)^(2*k+1) := by
    rw [show (-3/2 : ℝ) = -(3/2) by ring, Odd.neg_pow ⟨k, rfl⟩]
  rw [o]; push_cast; simp

lemma root_bounds : 0.398942280401 < (√(2*π))⁻¹ ∧ (√(2*π))⁻¹ < 0.398942280402 := by
  have a := pi_gt_d20; have b := pi_lt_d20
  have p : 0 < √(2*π) := by positivity
  have l : √(2*π) < 0.398942280401⁻¹ := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  have h : 0.398942280402⁻¹ < √(2*π) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  exact ⟨by rw [lt_inv_comm₀ (by norm_num) p]; exact l, by rw [inv_lt_comm₀ p (by norm_num)]; exact h⟩

/-- `N (-3/2)` is 0.0668072..., the two limits of `Indices_spec.verdict`. -/
theorem N_bounds : 66807201 / 10^9 < N (-3/2) ∧ N (-3/2) < 66807202 / 10^9 := by
  have s := N_sub (-3/2) 0
  rw [N_zero] at s
  have e : ∫ t in (-3/2 : ℝ)..0, gaussianPDFReal 0 1 t = (√(2*π))⁻¹ * ∫ t in (-3/2 : ℝ)..0, exp (-t^2/2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext t; simp [gaussianPDFReal]
  have c : |(∫ t in (-3/2 : ℝ)..0, exp (-t^2/2)) - ∫ t in (-3/2 : ℝ)..0, series t| ≤ 1/10^12 * |0 - (-3/2 : ℝ)| := by
    rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) (series_continuous.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by norm_num)] at ht
    exact series_close t ⟨ht.1.le, ht.2⟩
  have v : (1.0858533176 : ℝ) < ∫ t in (-3/2 : ℝ)..0, series t ∧ ∫ t in (-3/2 : ℝ)..0, series t < 1.0858533177 := by
    rw [series_integral]
    constructor <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  obtain ⟨r1, r2⟩ := root_bounds
  rw [abs_le] at c
  rw [abs_of_nonneg (by norm_num)] at c
  rw [e] at s
  set I := ∫ t in (-3/2 : ℝ)..0, exp (-t^2/2)
  set c0 := (√(2*π))⁻¹
  have i1 : (1.08585331759 : ℝ) < I := by linarith [c.1, v.1]
  have i2 : I < 1.08585331771 := by linarith [c.2, v.2]
  have p1 : 0.398942280401 * 1.08585331759 < c0 * I := by
    apply mul_lt_mul'' r1 i1 <;> norm_num
  have p2 : c0 * I < 0.398942280402 * 1.08585331771 := by
    apply mul_lt_mul'' r2 i2 <;> [exact (by norm_num : (0:ℝ) < 0.398942280401).le.trans r1.le; exact (by norm_num : (0:ℝ) < 1.08585331759).le.trans i1.le]
  constructor <;> linarith

/-! ## When the index is under -1.5 -/

/-- The index is under -1.5 exactly when the probability is under `N (-3/2)`, with or without the
    cut. No normal deviate has to be computed. -/
theorem below_iff {n : ℕ} (past : Fin n → ℝ) (x s : ℝ) (h : IsSpi past x s) :
    s < -3/2 ↔ H past x < N (-3/2) := by
  have b := N_bounds
  rw [← cut_changes_nothing (H past x) (N (-3/2)) (by linarith [b.1]) (by linarith [b.2])]
  show _ ↔ cutH past x < _
  rw [← h, N_strictMono.lt_iff_lt]

section
variable {n : ℕ} (past : Fin n → ℝ)

lemma wet_pos {i : Fin n} (h : i ∈ wet past) : 0 < past i := by simpa [wet] using h

lemma G_range (x : ℝ) : 0 ≤ G past x ∧ G past x ≤ 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

lemma card_le : ((wet past).card : ℝ) ≤ n := by
  have := Finset.card_le_univ (wet past); rw [Fintype.card_fin] at this; exact_mod_cast this

lemma dryShare_range (hn : 0 < n) : 0 ≤ dryShare past ∧ dryShare past ≤ 1 := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have c := card_le past
  constructor
  · exact div_nonneg (by linarith) p.le
  · rw [dryShare, div_le_one p]; linarith [Nat.cast_nonneg (α := ℝ) (wet past).card]

/-- With no rain the probability is the share of dry years. -/
theorem H_zero : H past 0 = dryShare past := by simp [H]

/-- Rain is never less likely than a dry window. -/
theorem dryShare_le_H (hn : 0 < n) (x : ℝ) : dryShare past ≤ H past x := by
  have := (dryShare_range past hn).2
  unfold H
  split
  · nlinarith [(G_range past x).1]
  · simp

/-- With enough dry years the index is never under -1.5, whatever the rain. -/
theorem never_low (hn : 0 < n) (x s : ℝ) (h : IsSpi past x s) (q : 66807202 / 10^9 ≤ dryShare past) : -3/2 ≤ s := by
  by_contra k
  have := (below_iff past x s h).mp (not_le.mp k)
  linarith [N_bounds.2, dryShare_le_H past hn x]

/-- The comparison that the program makes for [Low]: `dry` and `wet` years, and an upper bound
    of the gamma distribution in billionths. -/
theorem low_is_right (hn : 0 < n) (x s : ℝ) (h : IsSpi past x s) (dry w g : ℕ)
    (hw : w = (wet past).card) (hd : dry + w = n)
    (hg : (if 0 < x then G past x else 0) ≤ g / 10^9)
    (v : 10^9 * dry + g * w < 66807201 * n) : s < -3/2 := by
  rw [below_iff past x s h]
  refine lt_trans ?_ N_bounds.1
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have e : H past x = (dry + w * (if 0 < x then G past x else 0)) / n := by
    have d : (dry : ℝ) + w = n := by exact_mod_cast hd
    unfold H dryShare; rw [← hw]; field_simp; linear_combination -d
  rw [e, div_lt_div_iff₀ p (by norm_num)]
  have v' : (10^9 * dry + g * w : ℝ) < 66807201 * n := by exact_mod_cast v
  have m := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) w)
  have m' : (w : ℝ) * (g / 10^9) * 10^9 = g * w := by field_simp
  nlinarith

/-- And the one for [Not_low], with a lower bound. -/
theorem not_low_is_right (hn : 0 < n) (x s : ℝ) (h : IsSpi past x s) (dry w g : ℕ)
    (hw : w = (wet past).card) (hd : dry + w = n)
    (hg : g / 10^9 ≤ (if 0 < x then G past x else 0))
    (v : 66807202 * n ≤ 10^9 * dry + g * w) : -3/2 ≤ s := by
  by_contra k
  have k := (below_iff past x s h).mp (not_le.mp k)
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have e : H past x = (dry + w * (if 0 < x then G past x else 0)) / n := by
    have d : (dry : ℝ) + w = n := by exact_mod_cast hd
    unfold H dryShare; rw [← hw]; field_simp; linear_combination -d
  have k := k.trans N_bounds.2
  rw [e, div_lt_div_iff₀ p (by norm_num)] at k
  have v' : (66807202 * n : ℝ) ≤ 10^9 * dry + g * w := by exact_mod_cast v
  have m := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) w)
  have m' : (w : ℝ) * (g / 10^9) * 10^9 = g * w := by field_simp
  nlinarith

/-- The logarithm of the mean is above the mean of the logarithms exactly when the wet years are
    not all alike. So `HasSpi` is what the shape needs. -/
theorem gap_pos_iff (hc : 0 < (wet past).card) :
    0 < gap past ↔ ∃ i ∈ wet past, ∃ j ∈ wet past, past i ≠ past j := by
  have c : (0:ℝ) < (wet past).card := by exact_mod_cast hc
  have j := strictConcaveOn_log_Ioi.lt_map_sum_iff_of_pos (t := wet past)
    (w := fun _ => ((wet past).card : ℝ)⁻¹) (p := past) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun i hi => wet_pos past hi)
  rw [← j, gap, sub_pos, mean]
  simp only [smul_eq_mul, ← Finset.mul_sum]
  rw [div_eq_inv_mul, div_eq_inv_mul]

lemma mean_pos (hc : 0 < (wet past).card) : 0 < mean past := by
  have c : (0:ℝ) < (wet past).card := by exact_mod_cast hc
  exact div_pos (Finset.sum_pos (fun i hi => wet_pos past hi) (Finset.card_pos.mp hc)) c

lemma shape_pos (h : 0 < gap past) : 0 < shape past := by unfold shape; positivity

/-! ## The unit of the rain does not matter -/

variable {past} {c : ℝ}

lemma wet_scaled (hc : 0 < c) : wet (fun i => c * past i) = wet past := by
  ext i; simp [wet, hc]

lemma mean_scaled (hc : 0 < c) : mean (fun i => c * past i) = c * mean past := by
  simp [mean, wet_scaled hc, ← Finset.mul_sum, mul_div_assoc]

lemma gap_scaled (hc : 0 < c) (h : 0 < (wet past).card) : gap (fun i => c * past i) = gap past := by
  have k : ((wet past).card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  unfold gap
  rw [mean_scaled hc, wet_scaled hc, log_mul hc.ne' (mean_pos past h).ne',
    Finset.sum_congr rfl (fun i hi => log_mul hc.ne' (wet_pos past hi).ne'), Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  field_simp; ring

lemma gamma_scaled {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) (x : ℝ) :
    cdf (gammaMeasure a (r / c)) (c * x) = cdf (gammaMeasure a r) x := by
  rw [cdf_gammaMeasure_eq_integral ha (div_pos hr hc), cdf_gammaMeasure_eq_integral ha hr]
  have s : Iic x = (fun t => c • t) ⁻¹' Iic (c * x) := by
    ext t; simp [mul_le_mul_iff_right₀ hc]
  have e : ∀ t, gammaPDFReal a r t = c * gammaPDFReal a (r / c) (c * t) := by
    intro t
    unfold gammaPDFReal
    by_cases h : 0 ≤ t
    · rw [if_pos h, if_pos (mul_nonneg hc.le h), div_rpow hr.le hc.le, mul_rpow hc.le h,
        show r / c * (c * t) = r * t by field_simp, rpow_sub_one hc.ne']
      have := (rpow_pos_of_pos hc a).ne'
      field_simp
    · rw [if_neg h, if_neg (by simpa [mul_nonneg_iff_of_pos_left hc] using h), mul_zero]
  simp_rw [e]
  rw [integral_const_mul]
  have k := Measure.setIntegral_comp_smul_of_pos volume (fun t => gammaPDFReal a (r / c) t) (Iic x) hc
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at k
  rw [k]
  have im : c • Iic x = Iic (c * x) := by
    ext t; rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']; simp [inv_mul_le_iff₀ hc]
  rw [im, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- The index of a total is the same in any unit, for the mean over the pixels and for their sum. -/
theorem unit_free (hc : 0 < c) (h : HasSpi past) (x s : ℝ) :
    IsSpi (fun i => c * past i) (c * x) s ↔ IsSpi past x s := by
  have k : 0 < (wet past).card := by have := h.1; omega
  have g := (gap_pos_iff past k).mpr h.2
  have sh : shape (fun i => c * past i) = shape past := by unfold shape; rw [gap_scaled hc k]
  have sc : 1 / scale (fun i => c * past i) = 1 / scale past / c := by
    unfold scale; rw [sh, mean_scaled hc]; field_simp
  have p : 0 < 1 / scale past := by
    have := mean_pos past k; have := shape_pos past g; unfold scale; positivity
  have e : H (fun i => c * past i) (c * x) = H past x := by
    unfold H G dryShare
    rw [sh, sc, wet_scaled hc, gamma_scaled (shape_pos past g) p hc]
    simp [mul_pos_iff_of_pos_left hc]
  unfold IsSpi cutH; rw [e]

end

end Spi

#print axioms Spi.spi_exists_unique
#print axioms Spi.no_index_uncut
#print axioms Spi.below_iff
#print axioms Spi.N_bounds
#print axioms Spi.never_low
#print axioms Spi.low_is_right
#print axioms Spi.not_low_is_right
#print axioms Spi.gap_pos_iff
#print axioms Spi.unit_free
#print axioms Spi.cut_changes_nothing
