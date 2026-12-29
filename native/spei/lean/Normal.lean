import Sine
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! The normal distribution by two sums of positive terms. -/
open Finset MeasureTheory
namespace Spei
open Vox

/-! ### The two sums over the real numbers -/
noncomputable def bell (u : ℝ) : ℝ := Real.exp (-u ^ 2 / 2)
theorem bell_pos (u : ℝ) : 0 < bell u := Real.exp_pos _
theorem bell_continuous : Continuous bell := by unfold bell; fun_prop
/-- The integral of the bell from 0. -/
noncomputable def G (e : ℝ) : ℝ := ∫ u in (0 : ℝ)..e, bell u
theorem G_deriv (e : ℝ) : HasDerivAt G (bell e) e := intervalIntegral.integral_hasDerivAt_right (bell_continuous.intervalIntegrable _ _) (bell_continuous.stronglyMeasurableAtFilter _ _) bell_continuous.continuousAt
theorem G_zero : G 0 = 0 := by simp [G]

/-- A function on [0, e] whose derivative is not below 0 grows. -/
theorem grows (f f' : ℝ → ℝ) (h : ∀ x, HasDerivAt f (f' x) x) (e : ℝ) (e0 : 0 ≤ e) (p : ∀ x, 0 ≤ x → 0 ≤ f' x) : f 0 ≤ f e := by
  have m : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => (h x).differentiableAt.differentiableWithinAt) ?_
    intro x hx; rw [interior_Ici] at hx; rw [(h x).deriv]; exact p x (le_of_lt hx)
  exact m (by simp) (by simpa using e0) e0

noncomputable def expo (x : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), x ^ i / i.factorial
theorem expo_deriv (n : ℕ) : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (-x) * expo x n) (-(Real.exp (-x) * (x ^ n / n.factorial))) x := by
  induction n with
  | zero =>
    intro x; have a := (hasDerivAt_neg x).exp
    have e : (fun x => Real.exp (-x) * expo x 0) = fun x => Real.exp (-x) := by funext y; simp [expo]
    rw [e]; exact a.congr_deriv (by simp)
  | succ n ih =>
    intro x
    have a := (hasDerivAt_neg x).exp
    have b := ((hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ))
    have c := (ih x).add (a.mul b)
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have e : (fun x => Real.exp (-x) * expo x (n + 1)) = (fun x => Real.exp (-x) * expo x n) + (fun x => Real.exp (-x)) * fun x => x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      funext y; simp only [expo, Pi.add_apply, Pi.mul_apply]; rw [Finset.sum_range_succ _ (n + 1)]; ring
    rw [e]; refine c.congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
theorem expo_near (x : ℝ) (h : 0 ≤ x) (n : ℕ) : 1 - x ^ (n + 1) / (n + 1).factorial ≤ Real.exp (-x) * expo x n ∧ Real.exp (-x) * expo x n ≤ 1 := by
  have z : expo 0 n = 1 := by unfold expo; rw [Finset.sum_range_succ']; simp
  constructor
  · have d : ∀ y : ℝ, HasDerivAt (fun y => Real.exp (-y) * expo y n + y ^ (n + 1) / (n + 1).factorial) (-(Real.exp (-y) * (y ^ n / n.factorial)) + ((n + 1 : ℕ) : ℝ) * y ^ n / (n + 1).factorial) y := by
      intro y; have := (hasDerivAt_pow (n + 1) y).div_const ((n + 1).factorial : ℝ)
      exact (expo_deriv n y).add this
    have g := grows _ _ d x h (fun y hy => by
      have e : ((n + 1 : ℕ) : ℝ) * y ^ n / (n + 1).factorial = y ^ n / n.factorial := by rw [Nat.factorial_succ]; push_cast; field_simp
      rw [e]; have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have : 0 ≤ y ^ n / n.factorial := by positivity
      nlinarith)
    simp only [neg_zero, Real.exp_zero, z, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div] at g; linarith
  · have d : ∀ y : ℝ, HasDerivAt (fun y => -(Real.exp (-y) * expo y n)) (Real.exp (-y) * (y ^ n / n.factorial)) y := by
      intro y; have := (expo_deriv n y).neg; rwa [neg_neg] at this
    have g := grows _ _ d x h (fun y hy => by positivity)
    simp only [neg_zero, Real.exp_zero, z] at g; linarith

/-- 1 3 5 ... (2 i + 1) -/
noncomputable def odd (i : ℕ) : ℝ := ∏ j ∈ range (i + 1), ((2 * j + 1 : ℕ) : ℝ)
theorem odd_pos (i : ℕ) : 0 < odd i := Finset.prod_pos fun j _ => by positivity
theorem odd_succ (i : ℕ) : odd (i + 1) = odd i * (2 * i + 3) := by unfold odd; rw [Finset.prod_range_succ]; push_cast; ring
noncomputable def steps (e : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), e ^ (2 * i + 1) / odd i
theorem bell_deriv (e : ℝ) : HasDerivAt bell (bell e * -e) e := by
  have := (((hasDerivAt_pow 2 e).neg).div_const 2).exp
  refine this.congr_deriv ?_; unfold bell; simp; ring
theorem steps_deriv (n : ℕ) : ∀ e : ℝ, HasDerivAt (fun e => bell e * steps e n) (bell e * (1 - e ^ (2 * n + 2) / odd n)) e := by
  induction n with
  | zero =>
    intro e; have o : odd 0 = 1 := by simp [odd]
    have := (bell_deriv e).mul (hasDerivAt_id e)
    have f : (fun e => bell e * steps e 0) = bell * id := by funext y; simp [steps, o]
    rw [f]; refine this.congr_deriv ?_; rw [o]; simp; ring
  | succ n ih =>
    intro e
    have b := (hasDerivAt_pow (2 * (n + 1) + 1) e).div_const (odd (n + 1))
    have c := (ih e).add ((bell_deriv e).mul b)
    have h := (odd_pos n).ne'
    have f : (fun e => bell e * steps e (n + 1)) = (fun e => bell e * steps e n) + bell * fun x => x ^ (2 * (n + 1) + 1) / odd (n + 1) := by
      funext y; simp only [steps, Pi.add_apply, Pi.mul_apply]; rw [Finset.sum_range_succ _ (n + 1)]; ring
    rw [f]; refine c.congr_deriv ?_
    · rw [odd_succ]; push_cast; have : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      have e1 : e ^ (2 * (n + 1) + 2) = e ^ (2 * n + 2) * e ^ 2 := by rw [← pow_add]; congr 1
      have e2 : e ^ (2 * (n + 1) + 1) = e ^ (2 * n + 2) * e := by rw [← pow_succ]; congr 1
      have e3 : e ^ (2 * (n + 1)) = e ^ (2 * n + 2) := by congr 1
      rw [e1, e2, e3]; field_simp; ring
theorem steps_near (e : ℝ) (h : 0 ≤ e) (n : ℕ) : G e - e ^ (2 * n + 3) / odd (n + 1) ≤ bell e * steps e n ∧ bell e * steps e n ≤ G e := by
  have z : steps 0 n = 0 := by unfold steps; exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), zero_div]
  have o := odd_pos n
  constructor
  · have d : ∀ y : ℝ, HasDerivAt (fun y => bell y * steps y n + y ^ (2 * n + 3) / odd (n + 1) - G y) (bell y * (1 - y ^ (2 * n + 2) / odd n) + ((2 * n + 3 : ℕ) : ℝ) * y ^ (2 * n + 2) / odd (n + 1) - bell y) y := by
      intro y; have := (hasDerivAt_pow (2 * n + 3) y).div_const (odd (n + 1))
      exact ((steps_deriv n y).add this).sub (G_deriv y)
    have g := grows _ _ d e h (fun y hy => by
      have e : ((2 * n + 3 : ℕ) : ℝ) * y ^ (2 * n + 2) / odd (n + 1) = y ^ (2 * n + 2) / odd n := by
        rw [odd_succ]; push_cast; have : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
        field_simp
      rw [e]; have : bell y ≤ 1 := by unfold bell; exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
      have : 0 ≤ y ^ (2 * n + 2) / odd n := by positivity
      nlinarith)
    simp only [z, G_zero, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div, mul_zero, add_zero, sub_zero] at g; linarith
  · have d : ∀ y : ℝ, HasDerivAt (fun y => G y - bell y * steps y n) (bell y - bell y * (1 - y ^ (2 * n + 2) / odd n)) y := fun y => (G_deriv y).sub (steps_deriv n y)
    have g := grows _ _ d e h (fun y hy => by
      have : 0 ≤ bell y * (y ^ (2 * n + 2) / odd n) := by have := bell_pos y; positivity
      linarith)
    simp only [z, G_zero, mul_zero, sub_zero] at g; linarith

/-! ### The distribution -/
/-- As the rule writes it. -/
noncomputable def N (z : ℝ) : ℝ := 1 / √(2 * Real.pi) * ∫ u in Set.Iic z, Real.exp (-u ^ 2 / 2)
theorem pdf_eq (u : ℝ) : ProbabilityTheory.gaussianPDFReal 0 1 u = 1 / √(2 * Real.pi) * Real.exp (-u ^ 2 / 2) := by simp [ProbabilityTheory.gaussianPDFReal]
theorem N_cdf (z : ℝ) : N z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _))]
  unfold N; rw [← integral_const_mul]; congr 1; funext u; rw [pdf_eq]
theorem bell_integrable : Integrable bell := by
  have := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num); unfold bell; convert this using 2; ring_nf
/-- The root of pi / 2, the integral of the bell from 0 on. -/
noncomputable def h : ℝ := √(Real.pi / 2)
theorem h_pos : 0 < h := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
theorem h_double : √(2 * Real.pi) = 2 * h := by
  unfold h; rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
theorem h_right : ∫ u in Set.Ioi (0 : ℝ), bell u = h := by
  have := integral_gaussian_Ioi (1 / 2); unfold bell; rw [show (fun u : ℝ => Real.exp (-u ^ 2 / 2)) = fun u => Real.exp (-(1 / 2) * u ^ 2) by funext u; ring_nf, this]; unfold h
  have e : Real.pi / (1 / 2) = 2 ^ 2 * (Real.pi / 2) := by ring
  rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
theorem h_left : ∫ u in Set.Iic (0 : ℝ), bell u = h := by
  have a := integral_comp_neg_Iic (0 : ℝ) bell; rw [neg_zero, h_right] at a; rw [← a]; congr 1; funext u; unfold bell; rw [neg_sq]
theorem N_eq (z : ℝ) : N z = (h + G z) / (2 * h) := by
  have a := intervalIntegral.integral_Iic_sub_Iic (f := bell) (a := 0) (b := z) bell_integrable.integrableOn bell_integrable.integrableOn
  have : ∫ u in Set.Iic z, bell u = h + G z := by rw [h_left] at a; unfold G; linarith
  unfold N; rw [h_double]; unfold bell at this; rw [this]; ring
theorem G_grows : StrictMono G := by
  intro a b hh; have : G b - G a = ∫ u in a..b, bell u := by
    unfold G; exact intervalIntegral.integral_interval_sub_left (bell_continuous.intervalIntegrable _ _) (bell_continuous.intervalIntegrable _ _)
  have p := intervalIntegral.intervalIntegral_pos_of_pos (bell_continuous.intervalIntegrable a b) bell_pos hh
  linarith
theorem N_range (z : ℝ) : 0 < N z ∧ N z < 1 := by
  have m : StrictMono N := by intro a b k; rw [N_eq, N_eq]; have := G_grows k; have := h_pos; gcongr
  have a := m (show z - 1 < z by linarith); have b := m (show z < z + 1 by linarith)
  have c : 0 ≤ N (z - 1) := by rw [N_cdf]; exact ProbabilityTheory.cdf_nonneg _ _
  have d : N (z + 1) ≤ 1 := by rw [N_cdf]; exact ProbabilityTheory.cdf_le_one _ _
  exact ⟨lt_of_le_of_lt c a, lt_of_lt_of_le b d⟩
theorem G_below (z : ℝ) : G z < h := by
  have := (N_range z).2; rw [N_eq, div_lt_one (by have := h_pos; linarith)] at this; linarith
theorem G_odd (z : ℝ) : G (-z) = - G z := by
  unfold G; have := intervalIntegral.integral_comp_neg (a := 0) (b := z) bell; rw [neg_zero] at this
  rw [intervalIntegral.integral_symm, ← this]; congr 2; funext u; unfold bell; rw [neg_sq]
/-- ln (N / (1 - N)) -/
noncomputable def L (z : ℝ) : ℝ := Real.log (N z / (1 - N z))
theorem L_eq (z : ℝ) : L z = Real.log ((h + G z) / (h - G z)) := by
  unfold L; rw [N_eq]; have := h_pos; have := G_below z; congr 1
  have a : 1 - (h + G z) / (2 * h) = (h - G z) / (2 * h) := by field_simp; ring
  rw [a, div_div_div_cancel_right₀ (by linarith)]
theorem L_odd (z : ℝ) : L (-z) = - L z := by
  rw [L_eq, L_eq, G_odd, ← Real.log_inv, inv_div]; congr 1; rw [sub_neg_eq_add, ← sub_eq_add_neg]
theorem L_grows : StrictMono L := by
  intro a b k; rw [L_eq, L_eq]; have p := G_grows k; have := G_below b; have := h_pos
  have a' := G_below (-a); rw [G_odd] at a'
  refine Real.log_lt_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
/-- Each number is that of one z. -/
theorem L_onto (E : ℝ) : ∃ z, L z = E := by
  have c : Continuous L := by
    have g : Continuous G := continuous_iff_continuousAt.2 fun e => (G_deriv e).continuousAt
    have : L = fun z => Real.log ((h + G z) / (h - G z)) := by funext z; exact L_eq z
    rw [this]; refine Continuous.log (Continuous.div (by fun_prop) (by fun_prop) (fun z => by have := G_below z; linarith)) fun z => ?_
    have a := G_below z; have a' := G_below (-z); rw [G_odd] at a'; exact (div_pos (by linarith) (by linarith)).ne'
  set p := Real.exp E / (1 + Real.exp E) with hp
  have ep := Real.exp_pos E
  have p0 : 0 < p := by positivity
  have p1 : p < 1 := by rw [hp, div_lt_one (by linarith)]; linarith
  have lo := (ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).eventually (gt_mem_nhds p0)
  have hi := (ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)).eventually (lt_mem_nhds p1)
  obtain ⟨a, ha⟩ := lo.exists; obtain ⟨b, hb⟩ := hi.exists
  rw [← N_cdf] at ha hb
  have m : ∀ u v : ℝ, 0 < u → u < v → v < 1 → Real.log (u / (1 - u)) < Real.log (v / (1 - v)) := by
    intro u v u0 uv v1; refine Real.log_lt_log (div_pos u0 (by linarith)) ?_
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have e : Real.log (p / (1 - p)) = E := by
    have : p / (1 - p) = Real.exp E := by rw [hp]; field_simp; ring
    rw [this, Real.log_exp]
  have la : L a < E := by rw [← e]; exact m _ _ (N_range a).1 ha p1
  have lb : E < L b := by rw [← e]; exact m _ _ p0 hb (N_range b).2
  have ab : a ≤ b := (L_grows.lt_iff_lt.1 (la.trans lb)).le
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc ab c.continuousOn ⟨la.le, lb.le⟩
  exact ⟨z, hz⟩
end Spei
