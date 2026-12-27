import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-! The area of a part of an ellipsoid between two latitudes and two longitudes: from the points of the surface to
the closed formula. -/
open Real intervalIntegral
open scoped Matrix
noncomputable section
namespace Ground

/-- The squared eccentricity of an ellipsoid with the flattening `f`. -/
def ecc (f : ℝ) : ℝ := f * (2 - f)

/-- The point at the geodetic latitude `φ` and the longitude `l`, for the equatorial radius `a` and the squared
eccentricity `e`. -/
def point (a e φ l : ℝ) : Fin 3 → ℝ :=
  ![a / √(1 - e * sin φ ^ 2) * cos φ * cos l, a / √(1 - e * sin φ ^ 2) * cos φ * sin l,
    a / √(1 - e * sin φ ^ 2) * (1 - e) * sin φ]

/-- The surface element: the length of the cross product of the two derivatives of the point. -/
def element (a e φ l : ℝ) : ℝ :=
  let u := deriv (fun x => point a e x l) φ; let v := deriv (fun x => point a e φ x) l
  √((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v))

/-- The area of the surface between the latitudes `s` and `n` and the longitudes `l` and `m`. -/
def surface (a e s n l m : ℝ) : ℝ := ∫ y in l..m, ∫ x in s..n, element a e x y

/-- The points are those of the ellipsoid whose half axis to the poles is `a (1 - f)`. -/
theorem on_ellipsoid {a f : ℝ} (ha : 0 < a) (h0 : 0 < f) (h1 : f < 1) (φ l : ℝ) : let p := point a (ecc f) φ l
    (p 0 ^ 2 + p 1 ^ 2) / a ^ 2 + p 2 ^ 2 / (a * (1 - f)) ^ 2 = 1 := by
  have hs := sin_sq_add_cos_sq φ
  have hl := sin_sq_add_cos_sq l
  have he : ecc f < 1 := by unfold ecc; nlinarith [sq_pos_of_pos (sub_pos.2 h1)]
  have he0 : 0 < ecc f := by unfold ecc; nlinarith
  have hw : 0 < 1 - ecc f * sin φ ^ 2 := by nlinarith [sq_nonneg (cos φ), sq_nonneg (sin φ)]
  have h2 : 1 - ecc f = (1 - f) ^ 2 := by unfold ecc; ring
  have hf : 1 - f ≠ 0 := by linarith
  have hr := sq_sqrt hw.le
  have hr0 : √(1 - ecc f * sin φ ^ 2) ≠ 0 := (sqrt_pos.2 hw).ne'
  simp only [point, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have : cos l ^ 2 = 1 - sin l ^ 2 := by linarith
  rw [h2]
  field_simp
  rw [hr, this]
  have : cos φ ^ 2 = 1 - sin φ ^ 2 := by linarith
  rw [this]; unfold ecc; ring

/-- `φ` is the geodetic latitude: the normal of the surface, along the derivatives of `(x² + y²) / a² + z² / b²`,
points at the angle `φ` above the plane of the equator and at the longitude `l`. -/
theorem normal_at {a f : ℝ} (ha : 0 < a) (h0 : 0 < f) (h1 : f < 1) (φ l : ℝ) : let p := point a (ecc f) φ l
    ∃ c > 0, 2 * p 0 / a ^ 2 = c * (cos φ * cos l) ∧ 2 * p 1 / a ^ 2 = c * (cos φ * sin l) ∧
      2 * p 2 / (a * (1 - f)) ^ 2 = c * sin φ := by
  have he : ecc f < 1 := by unfold ecc; nlinarith [sq_pos_of_pos (sub_pos.2 h1)]
  have he0 : 0 < ecc f := by unfold ecc; nlinarith
  have hw : 0 < 1 - ecc f * sin φ ^ 2 := by nlinarith [sq_nonneg (cos φ), sq_nonneg (sin φ), sin_sq_add_cos_sq φ]
  have hr := sqrt_pos.2 hw
  have h2 : 1 - ecc f = (1 - f) ^ 2 := by unfold ecc; ring
  have hf : 1 - f ≠ 0 := by linarith
  refine ⟨2 / (a * √(1 - ecc f * sin φ ^ 2)), by positivity, ?_⟩
  simp only [point, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by field_simp, by field_simp, ?_⟩
  rw [h2]; field_simp

section
variable {a e : ℝ} (e0 : 0 < e) (e1 : e < 1)
include e0 e1

theorem root_pos {x : ℝ} (hx : x ^ 2 ≤ 1) : 0 < 1 - e * x ^ 2 := by nlinarith [sq_nonneg x]

theorem root_pos' (φ : ℝ) : 0 < 1 - e * sin φ ^ 2 := root_pos e0 e1 (sin_sq_le_one φ)

/-- The derivative of `a / √W`. -/
theorem radius_deriv (φ : ℝ) : HasDerivAt (fun x => a / √(1 - e * sin x ^ 2))
    (a * e * sin φ * cos φ / √(1 - e * sin φ ^ 2) ^ 3) φ := by
  have hw := root_pos' e0 e1 φ
  have hr := (sqrt_pos.2 hw).ne'
  have h1 : HasDerivAt (fun x => 1 - e * sin x ^ 2) (-(e * (2 * sin φ * cos φ))) φ := by
    exact (((hasDerivAt_sin φ).fun_pow 2).const_mul e).const_sub 1 |>.congr_deriv (by push_cast; ring)
  have := (h1.sqrt hw.ne').fun_inv hr |>.const_mul a
  simp only [div_eq_mul_inv] at this ⊢
  exact this.congr_deriv (by field_simp)

theorem element_eq (ha : 0 < a) {φ : ℝ} (hc : 0 ≤ cos φ) (l : ℝ) :
    element a e φ l = a ^ 2 * (1 - e) * (cos φ / (1 - e * sin φ ^ 2) ^ 2) := by
  have hw := root_pos' e0 e1 φ
  have hr := sqrt_pos.2 hw
  have hq := sq_sqrt hw.le
  have hN := radius_deriv (a := a) e0 e1 φ
  have hs := sin_sq_add_cos_sq φ
  have hl := sin_sq_add_cos_sq l
  set r := √(1 - e * sin φ ^ 2) with hrdef
  have hu : deriv (fun x => point a e x l) φ =
      ![-(a * (1 - e) * sin φ / r ^ 3) * cos l, -(a * (1 - e) * sin φ / r ^ 3) * sin l, a * (1 - e) * cos φ / r ^ 3] := by
    apply HasDerivAt.deriv
    rw [hasDerivAt_pi]
    have hX : HasDerivAt (fun x => a / √(1 - e * sin x ^ 2) * cos x) (-(a * (1 - e) * sin φ / r ^ 3)) φ := by
      refine (hN.fun_mul (hasDerivAt_cos φ)).congr_deriv ?_
      rw [← hrdef]; field_simp; rw [hq]; have : cos φ ^ 2 = 1 - sin φ ^ 2 := by linarith
      rw [this]; ring
    have hZ : HasDerivAt (fun x => a / √(1 - e * sin x ^ 2) * (1 - e) * sin x) (a * (1 - e) * cos φ / r ^ 3) φ := by
      refine ((hN.mul_const (1 - e)).fun_mul (hasDerivAt_sin φ)).congr_deriv ?_
      rw [← hrdef]; field_simp; rw [hq]; ring
    intro i; fin_cases i
    · simpa [point] using hX.mul_const (cos l)
    · simpa [point] using hX.mul_const (sin l)
    · simpa [point] using hZ
  have hv : deriv (fun x => point a e φ x) l = ![-(a / r * cos φ * sin l), a / r * cos φ * cos l, 0] := by
    apply HasDerivAt.deriv
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [point] using (hasDerivAt_cos l).const_mul (a / r * cos φ)
    · simpa [point] using (hasDerivAt_sin l).const_mul (a / r * cos φ)
    · simpa [point] using hasDerivAt_const l (a / r * (1 - e) * sin φ)
  have h4 : (1 - e * sin φ ^ 2) ^ 2 = r ^ 4 := by rw [← hq]; ring
  unfold element
  simp only [hu, hv, h4]
  have : (0:ℝ) ≤ a ^ 2 * (1 - e) * (cos φ / r ^ 4) := by have := sub_pos.2 e1; positivity
  rw [← sqrt_sq this]
  congr 1
  simp [crossProduct]
  have h2 : cos l ^ 2 = 1 - sin l ^ 2 := by linarith
  have h3 : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith
  field_simp
  ring_nf
  rw [show cos l ^ 4 = (cos l ^ 2) ^ 2 by ring, h2, h3]; ring

/-- The area from the equator to the sine `x`, for a width of 1 and a half axis of 1 to the poles. -/
def zone (e x : ℝ) : ℝ := (x / (1 - e * x ^ 2) + artanh (√e * x) / √e) / 2

omit e1 in
theorem zone_deriv {x : ℝ} (hx : e * x ^ 2 < 1) : HasDerivAt (zone e) (1 / (1 - e * x ^ 2) ^ 2) x := by
  have hw : 0 < 1 - e * x ^ 2 := by linarith
  have hr := sqrt_pos.2 e0
  have hq := sq_sqrt e0.le
  have hm : |√e * x| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; rw [mul_pow, hq]; exact hx
  obtain ⟨ha, hb⟩ := abs_lt.1 hm
  have h1 : HasDerivAt (fun x => 1 - e * x ^ 2) (-(e * (2 * x))) x := by
    exact ((hasDerivAt_pow 2 x).const_mul e).const_sub 1 |>.congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (fun x => artanh (√e * x)) (√e / (1 - e * x ^ 2)) x := by
    have hk : HasDerivAt (fun x => √e * x) √e x := by simpa using (hasDerivAt_id x).const_mul √e
    have hl := ((hk.const_add 1).log (by linarith)).sub ((hk.const_sub 1).log (by linarith)) |>.const_mul (1/2)
    have : (1 - e * x ^ 2) = (1 + √e * x) * (1 - √e * x) := by linear_combination x ^ 2 * hq
    have hd : √e / (1 - e * x ^ 2) = 1 / 2 * (√e / (1 + √e * x) - -√e / (1 - √e * x)) := by
      have := (by linarith : 0 < 1 + √e * x).ne'; have := (by linarith : 0 < 1 - √e * x).ne'
      rw [‹1 - e * x ^ 2 = _›]; field_simp; ring
    rw [hd]
    refine hl.congr_of_eventuallyEq ?_
    have ho : ∀ᶠ y in nhds x, |√e * y| < 1 := (by fun_prop : Continuous fun y => |√e * y|).continuousAt.eventually_lt_const hm
    filter_upwards [ho] with y hy
    obtain ⟨hc, hd⟩ := abs_lt.1 hy
    rw [artanh_eq_half_log ⟨hc.le, hd.le⟩, log_div (by linarith) (by linarith)]; simp
  refine (((hasDerivAt_id' x).fun_div h1 hw.ne').fun_add (h2.div_const √e)).div_const 2 |>.congr_deriv ?_
  field_simp; ring

omit e0 e1 in
theorem zone_zero : zone e 0 = 0 := by simp [zone]

/-- The closed formula. -/
theorem surface_eq (ha : 0 < a) {s n : ℝ} (hs : -(π / 2) ≤ s) (hn : n ≤ π / 2) (h : s ≤ n) (l m : ℝ) :
    surface a e s n l m = (m - l) * (a ^ 2 * (1 - e) * (zone e (sin n) - zone e (sin s))) := by
  have hi (y : ℝ) : ∫ x in s..n, element a e x y = a ^ 2 * (1 - e) * (zone e (sin n) - zone e (sin s)) := by
    have hd (x : ℝ) : HasDerivAt (fun x => a ^ 2 * (1 - e) * zone e (sin x))
        (a ^ 2 * (1 - e) * (cos x / (1 - e * sin x ^ 2) ^ 2)) x := by
      have := ((zone_deriv e0 (by linarith [root_pos' e0 e1 x])).comp x (hasDerivAt_sin x)).const_mul (a ^ 2 * (1 - e))
      exact this.congr_deriv (by ring)
    rw [integral_congr (g := fun x => a ^ 2 * (1 - e) * (cos x / (1 - e * sin x ^ 2) ^ 2)) (fun x hx => ?_),
      integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
    · ring
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_cos.div (by fun_prop) (fun x => (pow_pos (root_pos' e0 e1 x) 2).ne'))
    · rw [Set.uIcc_of_le h] at hx
      exact element_eq e0 e1 ha (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩) y
  unfold surface
  simp only [hi, integral_const, smul_eq_mul]
end
end Ground
