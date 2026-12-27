import Ellipsoid
import Defs

/-! `Vox.area` of ground_spec.ml is the area of a pixel on the WGS 84 ellipsoid, rounded. -/
open Real
noncomputable section
namespace Ground

/-- WGS 84: the flattening is 1 / 298.257223563, and the equatorial radius is 6378137 m. -/
def flattening : ℝ := 1 / 298.257223563
def radius : ℝ := 6378137

/-- The angle of a latitude or width of `v` units of which a degree has `d`. -/
def angle (d v : ℤ) : ℝ := v / d * (π / 180)

/-- The area in square centimetres of the pixel between the latitudes `s` and `n`, `w` wide. Its west side is at the
longitude `l`. -/
def pixel (d n s w : ℤ) (l : ℝ) : ℝ :=
  10000 * surface radius (ecc flattening) (angle d s) (angle d n) l (l + angle d w)

local notation "K" => (1208925819614629174706176 : ℝ)
local notation "e2" => ecc flattening

theorem ecc_pos : 0 < e2 := by norm_num [ecc, flattening]
theorem ecc_small : e2 < 0.0067 := by norm_num [ecc, flattening]
theorem ecc_lt : e2 < 1 := by linarith [ecc_small]

/-- A quotient of whole numbers is at most 1 below the exact one. -/
theorem floor (n : ℤ) {d : ℤ} (h : 0 < d) : (n : ℝ) / d - 1 ≤ (n / d : ℤ) ∧ ((n / d : ℤ) : ℝ) ≤ n / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h
  have h1 : ((n / d * d : ℤ) : ℝ) ≤ n := by exact_mod_cast Int.ediv_mul_le n h.ne'
  have h2 : (n : ℝ) < ((n / d + 1) * d : ℤ) := by exact_mod_cast Int.lt_ediv_add_one_mul_self n h
  push_cast at h1 h2
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hd]; exact h2.le
  · rwa [le_div_iff₀ hd]

/-! ## The sine -/

def series (x : ℝ) : ℝ := ∑ k ∈ Finset.range 14, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial

theorem sin_series {x : ℝ} (hx : |x| ≤ 1.571) : |sin x - series x| ≤ 1e-24 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound' (x := x * Complex.I) (n := 29) (by rw [hn]; norm_num; linarith)
  have h2 := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, hn] at h2
  have h3 : (∑ m ∈ Finset.range 29, ((x : ℂ) * Complex.I) ^ m / m.factorial).im = series x := by
    have ht (m : ℕ) : (((x : ℂ) * Complex.I) ^ m / m.factorial).im = x ^ m / m.factorial * (Complex.I ^ m).im := by
      rw [show ((x : ℂ) * Complex.I) ^ m / m.factorial = ((x ^ m / m.factorial : ℝ) : ℂ) * Complex.I ^ m by push_cast; ring]
      exact Complex.im_ofReal_mul _ _
    have hp (k : ℕ) : (Complex.I ^ (2 * k)).im = 0 ∧ (Complex.I ^ (2 * k + 1)).im = (-1) ^ k := by
      rw [pow_succ, pow_mul, Complex.I_sq]
      have : ((-1 : ℂ)) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [this]; exact ⟨Complex.ofReal_im _, by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]⟩
    rw [Complex.im_sum]; simp only [ht]
    have hs (n : ℕ) : ∑ m ∈ Finset.range (2 * n + 1), x ^ m / m.factorial * (Complex.I ^ m).im =
        ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, (hp n).2, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, (hp (n + 1)).1]
        ring
    exact hs 14
  rw [h3] at h2
  refine h2.trans ?_
  have := pow_le_pow_left₀ (abs_nonneg x) hx 29
  calc |x| ^ 29 / (Nat.factorial 29) * 2 ≤ 1.571 ^ 29 / (Nat.factorial 29) * 2 := by gcongr
    _ ≤ 1e-24 := by norm_num [Nat.factorial]

theorem bracket_near {c xx y : ℤ} {X Y : ℝ} (hc : 6 ≤ c) (hX : 0 ≤ X ∧ X ≤ 2.469) (hY : 0 ≤ Y ∧ Y ≤ 1)
    (hx : |xx - X * K| ≤ 1) (hy : |y - Y * K| ≤ 3) :
    |(Vox.bracket c xx y : ℝ) - (1 - X / c * Y) * K| ≤ 3 ∧ 0 ≤ 1 - X / c * Y ∧ 1 - X / c * Y ≤ 1 := by
  have hc' : (6 : ℝ) ≤ c := by exact_mod_cast hc
  have hq : 0 ≤ X / c * Y ∧ X / c * Y ≤ 1 := by
    have : X / c ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h0 : 0 ≤ X / c := div_nonneg hX.1 (by linarith)
    exact ⟨mul_nonneg h0 hY.1, by nlinarith⟩
  refine ⟨?_, by linarith, by linarith⟩
  obtain ⟨f1, f2⟩ := floor (xx * y) (d := c * Vox.scale) (by unfold Vox.scale; linarith)
  obtain ⟨α, hα⟩ : ∃ α, α = xx - X * K := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = y - Y * K := ⟨_, rfl⟩
  rw [← hα] at hx; rw [← hβ] at hy
  have hxx : (xx : ℝ) = X * K + α := by linarith
  have hyy : (y : ℝ) = Y * K + β := by linarith
  obtain ⟨a1, a2⟩ := abs_le.1 hx; obtain ⟨b1, b2⟩ := abs_le.1 hy
  have he : ((xx * y : ℤ) : ℝ) / ((c * Vox.scale : ℤ) : ℝ) = X / c * Y * K + (α * Y + β * X + α * β / K) / c := by
    push_cast [Vox.scale]; rw [hxx, hyy]; field_simp; ring
  have hs : |α * Y + β * X + α * β / K| ≤ 9 := by
    have h1 : |α * Y| ≤ 1 := by rw [abs_mul, abs_of_nonneg hY.1]; nlinarith [abs_nonneg α]
    have h2 : |β * X| ≤ 7.5 := by rw [abs_mul, abs_of_nonneg hX.1]; nlinarith [abs_nonneg β]
    have h3 : |α * β / K| ≤ 0.1 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < K), div_le_iff₀ (by norm_num)]
      nlinarith [abs_nonneg α, abs_nonneg β]
    calc _ ≤ |α * Y| + |β * X| + |α * β / K| := abs_add_three _ _ _
      _ ≤ 9 := by linarith
  have hs' : |(α * Y + β * X + α * β / K) / c| ≤ 1.5 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < c), div_le_iff₀ (by linarith)]; linarith
  rw [he] at f1 f2
  obtain ⟨s1, s2⟩ := abs_le.1 hs'
  have : (Vox.bracket c xx y : ℝ) = K - (xx * y / (c * Vox.scale) : ℤ) := by simp [Vox.bracket, Vox.scale]
  rw [this, abs_le]; constructor <;> linarith

theorem sine_near {x : ℤ} (hx : |(x : ℝ) / K| ≤ 1.5711) : |(Vox.sine x : ℝ) - series (x / K) * K| ≤ 6 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (x : ℝ) / K := ⟨_, rfl⟩
  have hxt : (x : ℝ) = t * K := by rw [ht]; field_simp
  rw [← ht] at hx ⊢
  have hX : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 2.469 := ⟨sq_nonneg _, by rw [← sq_abs]; nlinarith [abs_nonneg t]⟩
  obtain ⟨xx, hxx⟩ : ∃ xx, xx = x * x / Vox.scale := ⟨_, rfl⟩
  have hx1 : |(xx : ℝ) - t ^ 2 * K| ≤ 1 := by
    obtain ⟨f1, f2⟩ := floor (x * x) (d := Vox.scale) (by norm_num [Vox.scale])
    have : ((x * x : ℤ) : ℝ) / (Vox.scale : ℤ) = t ^ 2 * K := by push_cast [Vox.scale]; rw [hxt]; field_simp
    rw [this, ← hxx] at f1 f2; rw [abs_le]; constructor <;> linarith
  obtain ⟨y13, h13⟩ : ∃ y, y = Vox.bracket 702 xx Vox.scale := ⟨_, rfl⟩
  have b13 := bracket_near (c := 702) (xx := xx) (y := Vox.scale) (Y := 1) (by norm_num) hX (by norm_num) hx1 (by norm_num [Vox.scale])
  have b12 := bracket_near (c := 600) (by norm_num) hX b13.2 hx1 b13.1
  have b11 := bracket_near (c := 506) (by norm_num) hX b12.2 hx1 b12.1
  have b10 := bracket_near (c := 420) (by norm_num) hX b11.2 hx1 b11.1
  have b9 := bracket_near (c := 342) (by norm_num) hX b10.2 hx1 b10.1
  have b8 := bracket_near (c := 272) (by norm_num) hX b9.2 hx1 b9.1
  have b7 := bracket_near (c := 210) (by norm_num) hX b8.2 hx1 b8.1
  have b6 := bracket_near (c := 156) (by norm_num) hX b7.2 hx1 b7.1
  have b5 := bracket_near (c := 110) (by norm_num) hX b6.2 hx1 b6.1
  have b4 := bracket_near (c := 72) (by norm_num) hX b5.2 hx1 b5.1
  have b3 := bracket_near (c := 42) (by norm_num) hX b4.2 hx1 b4.1
  have b2 := bracket_near (c := 20) (by norm_num) hX b3.2 hx1 b3.1
  have b1 := (bracket_near (c := 6) (by norm_num) hX b2.2 hx1 b2.1).1
  clear b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  obtain ⟨y, hy⟩ : ∃ y, y = Vox.bracket 6 xx (Vox.bracket 20 xx (Vox.bracket 42 xx (Vox.bracket 72 xx (Vox.bracket 110 xx
    (Vox.bracket 156 xx (Vox.bracket 210 xx (Vox.bracket 272 xx (Vox.bracket 342 xx (Vox.bracket 420 xx (Vox.bracket 506 xx
    (Vox.bracket 600 xx (Vox.bracket 702 xx Vox.scale)))))))))))) := ⟨_, rfl⟩
  have hv : Vox.sine x = x * y / Vox.scale := by rw [hy, hxx]; rfl
  rw [← hy] at b1
  generalize hY : (1 - t ^ 2 / ((6 : ℤ) : ℝ) * _) = Y at b1
  have hS : series t = t * Y := by
    rw [← hY]; simp only [series, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  obtain ⟨f1, f2⟩ := floor (x * y) (d := Vox.scale) (by norm_num [Vox.scale])
  have he : ((x * y : ℤ) : ℝ) / (Vox.scale : ℤ) = t * Y * K + t * (y - Y * K) := by
    push_cast [Vox.scale]; rw [hxt]; field_simp; ring
  have hm : |t * (y - Y * K)| ≤ 4.8 := by rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg ((y : ℝ) - Y * K)]
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  rw [he] at f1 f2; rw [hv, hS, abs_le]; constructor <;> linarith

/-! ## The area from the equator -/

def powers (e x : ℝ) : ℝ := ∑ k ∈ Finset.range 11, ((k : ℝ) + 1) / (2 * k + 1) * e ^ k * x ^ (2 * k + 1)

theorem small {x : ℝ} (hx : |x| ≤ 1.01) : 0 ≤ e2 * x ^ 2 ∧ e2 * x ^ 2 ≤ 0.00684 := by
  have h : x ^ 2 ≤ 1.0201 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have := ecc_pos; have := ecc_small
  exact ⟨by positivity, by nlinarith [sq_nonneg x]⟩

theorem zone_powers {x : ℝ} (hx : |x| ≤ 1.01) : |zone e2 x - powers e2 x| ≤ 1e-22 := by
  have hd (y : ℝ) (hy : y ∈ Set.Icc (-1.01 : ℝ) 1.01) : HasDerivWithinAt (fun x => zone e2 x - powers e2 x)
      ((e2 * y ^ 2) ^ 11 * (12 - 11 * (e2 * y ^ 2)) / (1 - e2 * y ^ 2) ^ 2) (Set.Icc (-1.01) 1.01) y := by
    have hu := small (abs_le.2 ⟨by linarith [hy.1], hy.2⟩)
    have h1 := zone_deriv ecc_pos (x := y) (by linarith)
    have h2 : HasDerivAt (powers e2) (∑ k ∈ Finset.range 11, ((k : ℝ) + 1) * (e2 * y ^ 2) ^ k) y := by
      unfold powers
      refine (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow (2 * k + 1) y).const_mul _).congr_deriv ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, mul_pow, ← pow_mul]; push_cast; field_simp
    refine ((h1.sub h2).congr_deriv ?_).hasDerivWithinAt
    have hw : 1 - e2 * y ^ 2 ≠ 0 := by linarith
    generalize e2 * y ^ 2 = u at *
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; field_simp; ring
  have hb (y : ℝ) (hy : y ∈ Set.Icc (-1.01 : ℝ) 1.01) :
      ‖(e2 * y ^ 2) ^ 11 * (12 - 11 * (e2 * y ^ 2)) / (1 - e2 * y ^ 2) ^ 2‖ ≤ 5e-23 := by
    have hu := small (abs_le.2 ⟨by linarith [hy.1], hy.2⟩)
    generalize e2 * y ^ 2 = u at *
    have h3 : u ^ 11 ≤ 0.00684 ^ 11 := pow_le_pow_left₀ hu.1 hu.2 11
    have h4 : (0.98 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith
    have h0 := pow_nonneg hu.1 11
    rw [norm_eq_abs, abs_of_nonneg (by apply div_nonneg (mul_nonneg h0 (by linarith)); positivity), div_le_iff₀ (by linarith)]
    calc u ^ 11 * (12 - 11 * u) ≤ 0.00684 ^ 11 * 12 := by apply mul_le_mul h3 (by linarith) (by linarith) (by positivity)
      _ ≤ 5e-23 * 0.98 := by norm_num
      _ ≤ _ := by gcongr
  have h := (convex_Icc (-1.01 : ℝ) 1.01).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (x := 0) (y := x) (by norm_num) ⟨by linarith [(abs_le.1 hx).1], (abs_le.1 hx).2⟩
  have h0 : zone e2 0 - powers e2 0 = 0 := by rw [zone_zero]; simp [powers]
  simp only [h0, sub_zero, norm_eq_abs] at h
  linarith

/-- Two places have areas from the equator that differ by at most 1.02 times as much. -/
theorem zone_lipschitz {x y : ℝ} (hx : |x| ≤ 1.01) (hy : |y| ≤ 1.01) : |zone e2 x - zone e2 y| ≤ 1.02 * |x - y| := by
  have hd (z : ℝ) (hz : z ∈ Set.Icc (-1.01 : ℝ) 1.01) :=
    (zone_deriv ecc_pos (x := z) (by linarith [small (abs_le.2 ⟨by linarith [hz.1], hz.2⟩)])).hasDerivWithinAt (s := Set.Icc (-1.01) 1.01)
  have hb (z : ℝ) (hz : z ∈ Set.Icc (-1.01 : ℝ) 1.01) : ‖1 / (1 - e2 * z ^ 2) ^ 2‖ ≤ 1.02 := by
    have hu := small (abs_le.2 ⟨by linarith [hz.1], hz.2⟩)
    generalize e2 * z ^ 2 = u at *
    have h4 : (0.985 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith
    rw [norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]; linarith
  exact (convex_Icc (-1.01 : ℝ) 1.01).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    ⟨by linarith [(abs_le.1 hy).1], (abs_le.1 hy).2⟩ ⟨by linarith [(abs_le.1 hx).1], (abs_le.1 hx).2⟩

theorem term_near {k u y : ℤ} {U Y : ℝ} (hk : 0 ≤ k) (hU : 0 ≤ U ∧ U ≤ 0.00684) (hY : 0 ≤ Y ∧ Y ≤ 1.01)
    (hu : |u - U * K| ≤ 1) (hy : |y - Y * K| ≤ 4) :
    |(Vox.term k u y : ℝ) - ((k + 1) / (2 * k + 1) + U * Y) * K| ≤ 4 ∧
      0 ≤ ((k : ℝ) + 1) / (2 * k + 1) + U * Y ∧ ((k : ℝ) + 1) / (2 * k + 1) + U * Y ≤ 1.01 := by
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 0 ≤ U * Y ∧ U * Y ≤ 0.007 := ⟨mul_nonneg hU.1 hY.1, by nlinarith⟩
  have h1 : 0 ≤ ((k : ℝ) + 1) / (2 * k + 1) ∧ ((k : ℝ) + 1) / (2 * k + 1) ≤ 1 :=
    ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  refine ⟨?_, by linarith, by linarith⟩
  obtain ⟨f1, f2⟩ := floor ((k + 1) * Vox.scale) (d := 2 * k + 1) (by linarith)
  obtain ⟨g1, g2⟩ := floor (u * y) (d := Vox.scale) (by norm_num [Vox.scale])
  obtain ⟨α, hα⟩ : ∃ α, α = u - U * K := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = y - Y * K := ⟨_, rfl⟩
  rw [← hα] at hu; rw [← hβ] at hy
  have hxx : (u : ℝ) = U * K + α := by linarith
  have hyy : (y : ℝ) = Y * K + β := by linarith
  have he : ((u * y : ℤ) : ℝ) / (Vox.scale : ℤ) = U * Y * K + (α * Y + β * U + α * β / K) := by
    push_cast [Vox.scale]; rw [hxx, hyy]; field_simp; ring
  have hf : (((k + 1) * Vox.scale : ℤ) : ℝ) / ((2 * k + 1 : ℤ) : ℝ) = (k + 1) / (2 * k + 1) * K := by
    push_cast [Vox.scale]; ring
  have hs : |α * Y + β * U + α * β / K| ≤ 2 := by
    have h1 : |α * Y| ≤ 1.01 := by rw [abs_mul, abs_of_nonneg hY.1]; nlinarith [abs_nonneg α]
    have h2 : |β * U| ≤ 0.1 := by rw [abs_mul, abs_of_nonneg hU.1]; nlinarith [abs_nonneg β]
    have h3 : |α * β / K| ≤ 0.1 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < K), div_le_iff₀ (by norm_num)]
      nlinarith [abs_nonneg α, abs_nonneg β]
    calc _ ≤ |α * Y| + |β * U| + |α * β / K| := abs_add_three _ _ _
      _ ≤ 2 := by linarith
  rw [he] at g1 g2; rw [hf] at f1 f2
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  unfold Vox.term; push_cast only [Int.cast_add]; rw [abs_le]; constructor <;> linarith

theorem ecc_eq : e2 = (Vox.e_above : ℝ) / Vox.e_below := by norm_num [ecc, flattening, Vox.e_above, Vox.e_below, Vox.flat]
theorem below_pos : 0 < Vox.e_below := by norm_num [Vox.e_below, Vox.flat]

theorem zone_near {x : ℤ} (hx : |(x : ℝ) / K| ≤ 1.01) : |(Vox.zone x : ℝ) - powers e2 (x / K) * K| ≤ 6 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (x : ℝ) / K := ⟨_, rfl⟩
  have hxt : (x : ℝ) = t * K := by rw [ht]; field_simp
  rw [← ht] at hx ⊢
  have hU := small hx
  obtain ⟨u, hu⟩ : ∃ u, u = Vox.e_above * x * x / (Vox.e_below * Vox.scale) := ⟨_, rfl⟩
  have hu1 : |(u : ℝ) - e2 * t ^ 2 * K| ≤ 1 := by
    obtain ⟨f1, f2⟩ := floor (Vox.e_above * x * x) (d := Vox.e_below * Vox.scale)
      (mul_pos below_pos (by norm_num [Vox.scale]))
    have hb : (Vox.e_below : ℝ) ≠ 0 := by exact_mod_cast below_pos.ne'
    have : ((Vox.e_above * x * x : ℤ) : ℝ) / ((Vox.e_below * Vox.scale : ℤ) : ℝ) = e2 * t ^ 2 * K := by
      rw [ecc_eq]; push_cast [Vox.scale]; rw [hxt]; field_simp
    rw [this, ← hu] at f1 f2; rw [abs_le]; constructor <;> linarith
  have b10 := term_near (k := 10) (y := 0) (Y := 0) (by norm_num) hU (by norm_num) hu1 (by norm_num)
  have b9 := term_near (k := 9) (by norm_num) hU b10.2 hu1 b10.1
  have b8 := term_near (k := 8) (by norm_num) hU b9.2 hu1 b9.1
  have b7 := term_near (k := 7) (by norm_num) hU b8.2 hu1 b8.1
  have b6 := term_near (k := 6) (by norm_num) hU b7.2 hu1 b7.1
  have b5 := term_near (k := 5) (by norm_num) hU b6.2 hu1 b6.1
  have b4 := term_near (k := 4) (by norm_num) hU b5.2 hu1 b5.1
  have b3 := term_near (k := 3) (by norm_num) hU b4.2 hu1 b4.1
  have b2 := term_near (k := 2) (by norm_num) hU b3.2 hu1 b3.1
  have b1 := term_near (k := 1) (by norm_num) hU b2.2 hu1 b2.1
  have b0 := (term_near (k := 0) (by norm_num) hU b1.2 hu1 b1.1).1
  clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  obtain ⟨y, hy⟩ : ∃ y, y = Vox.term 0 u (Vox.term 1 u (Vox.term 2 u (Vox.term 3 u (Vox.term 4 u (Vox.term 5 u
    (Vox.term 6 u (Vox.term 7 u (Vox.term 8 u (Vox.term 9 u (Vox.term 10 u 0)))))))))) := ⟨_, rfl⟩
  have hv : Vox.zone x = x * y / Vox.scale := by rw [hy, hu]; rfl
  rw [← hy] at b0
  generalize hY : (((0 : ℤ) : ℝ) + 1) / (2 * ((0 : ℤ) : ℝ) + 1) + _ = Y at b0
  have hS : powers e2 t = t * Y := by
    rw [← hY]; simp only [powers, Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  obtain ⟨f1, f2⟩ := floor (x * y) (d := Vox.scale) (by norm_num [Vox.scale])
  have he : ((x * y : ℤ) : ℝ) / (Vox.scale : ℤ) = t * Y * K + t * (y - Y * K) := by
    push_cast [Vox.scale]; rw [hxt]; field_simp; ring
  have hm : |t * (y - Y * K)| ≤ 4.1 := by rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg ((y : ℝ) - Y * K)]
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  rw [he] at f1 f2; rw [hv, hS, abs_le]; constructor <;> linarith

/-! ## An edge and a pixel -/

theorem pi_near : |π - (Vox.pi20 : ℝ) / Vox.ten20| ≤ 1e-20 := by
  have h1 := pi_gt_d20; have h2 := pi_lt_d20
  norm_num [Vox.pi20, Vox.ten20] at *; rw [abs_le]; constructor <;> linarith

theorem angle_near {d v : ℤ} (hd : 0 < d) (h1 : -(90 * d) ≤ v) (h2 : v ≤ 90 * d) :
    |(Vox.angle d v : ℝ) - angle d v * K| ≤ 6047 ∧ |angle d v| ≤ π / 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : |(v : ℝ) / d| ≤ 90 := by
    rw [abs_div, abs_of_pos hd', div_le_iff₀ hd', abs_le]
    exact ⟨by have : ((-(90 * d) : ℤ) : ℝ) ≤ v := by exact_mod_cast h1
              push_cast at this; linarith, by exact_mod_cast h2⟩
  constructor
  · obtain ⟨f1, f2⟩ := floor (v * Vox.pi20 * Vox.scale) (d := 180 * Vox.ten20 * d) (mul_pos (by norm_num [Vox.ten20]) hd)
    have he : ((v * Vox.pi20 * Vox.scale : ℤ) : ℝ) / ((180 * Vox.ten20 * d : ℤ) : ℝ) =
        angle d v * K - v / d * (π - (Vox.pi20 : ℝ) / Vox.ten20) / 180 * K := by
      have : (Vox.ten20 : ℝ) ≠ 0 := by norm_num [Vox.ten20]
      unfold angle; push_cast [Vox.scale]; field_simp; ring
    have hm : |v / d * (π - (Vox.pi20 : ℝ) / Vox.ten20) / 180 * K| ≤ 6046 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < K), abs_of_pos (by norm_num : (0 : ℝ) < 180)]
      calc _ ≤ 90 * 1e-20 / 180 * K := by gcongr; exact pi_near
        _ ≤ 6046 := by norm_num
    obtain ⟨m1, m2⟩ := abs_le.1 hm
    unfold Vox.angle; rw [he] at f1 f2; rw [abs_le]; constructor <;> linarith
  · unfold angle; rw [abs_mul, abs_of_pos (by positivity : 0 < π / 180)]; nlinarith [pi_pos]

theorem edge_near {d v : ℤ} (hd : 0 < d) (h1 : -(90 * d) ≤ v) (h2 : v ≤ 90 * d) :
    |(Vox.zone (Vox.sine (Vox.angle d v)) : ℝ) - zone e2 (sin (angle d v)) * K| ≤ 6500 := by
  obtain ⟨ha, hp⟩ := angle_near hd h1 h2
  have hk : (0 : ℝ) < K := by norm_num
  set x := Vox.angle d v
  set φ := angle d v
  have near {p q c : ℝ} (h : |p - q * K| ≤ c) : |p / K - q| ≤ c / K := by
    rw [show p / K - q = (p - q * K) / K by field_simp, abs_div, abs_of_pos hk]; gcongr
  have ha' := near ha
  have hx : |(x : ℝ) / K| ≤ 1.571 := by
    have : |(x : ℝ) / K| ≤ |x / K - φ| + |φ| := by simpa using abs_add_le (x / K - φ) φ
    have : (6047 : ℝ) / K ≤ 0.0001 := by norm_num
    linarith [pi_lt_d6]
  have hs := near (sine_near (hx.trans (by norm_num)))
  have ht := sin_series hx
  have hl : |sin (x / K) - sin φ| ≤ |x / K - φ| := by
    simpa [dist_eq] using lipschitzWith_sin.dist_le_mul (x / K) φ
  set s := Vox.sine x
  have h3 : |(s : ℝ) / K - sin φ| ≤ 6056 / K := by
    have : |(s : ℝ) / K - sin φ| ≤ |s / K - series (x / K)| + |sin (x / K) - series (x / K)| + |sin (x / K) - sin φ| := by
      rw [abs_sub_comm (sin (x / K)) (series _)]
      calc _ = |(s / K - series (x / K)) + (series (x / K) - sin (x / K)) + (sin (x / K) - sin φ)| := by congr 1; ring
        _ ≤ _ := abs_add_three _ _ _
    have : (6 : ℝ) / K + 1e-24 + 6047 / K ≤ 6056 / K := by norm_num
    linarith
  have hb : |(s : ℝ) / K| ≤ 1.01 := by
    have : |(s : ℝ) / K| ≤ |s / K - sin φ| + |sin φ| := by simpa using abs_add_le (s / K - sin φ) (sin φ)
    have : (6056 : ℝ) / K ≤ 0.0001 := by norm_num
    linarith [abs_sin_le_one φ]
  have h4 := near (zone_near hb)
  have h5 := zone_powers hb
  have h6 := zone_lipschitz hb ((abs_sin_le_one φ).trans (by norm_num))
  set z := Vox.zone s
  have h7 : |(z : ℝ) / K - zone e2 (sin φ)| ≤ 6500 / K := by
    have : |(z : ℝ) / K - zone e2 (sin φ)| ≤ |z / K - powers e2 (s / K)| + |zone e2 (s / K) - powers e2 (s / K)|
        + |zone e2 (s / K) - zone e2 (sin φ)| := by
      rw [abs_sub_comm (zone e2 (s / K)) (powers _ _)]
      calc _ = |(z / K - powers e2 (s / K)) + (powers e2 (s / K) - zone e2 (s / K)) + (zone e2 (s / K) - zone e2 (sin φ))| := by
            congr 1; ring
        _ ≤ _ := abs_add_three _ _ _
    have : (6 : ℝ) / K + 1e-22 + 1.02 * (6056 / K) ≤ 6500 / K := by norm_num
    linarith
  rw [show (z : ℝ) - zone e2 (sin φ) * K = (z / K - zone e2 (sin φ)) * K by field_simp, abs_mul, abs_of_pos hk]
  rwa [le_div_iff₀ hk] at h7

/-- The closed formula for a pixel. -/
theorem pixel_eq {d n s w : ℤ} (h : Vox.fits d n s w) (l : ℝ) : pixel d n s w l =
    10000 * (angle d w * (radius ^ 2 * (1 - e2) * (zone e2 (sin (angle d n)) - zone e2 (sin (angle d s))))) := by
  obtain ⟨hd, h1, h2, h3, -, -⟩ := h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := (angle_near hd h1 (h2.trans h3)).2
  have hn := (angle_near hd (h1.trans h2) h3).2
  have hsn : angle d s ≤ angle d n := by
    unfold angle; have : (s : ℝ) ≤ n := by exact_mod_cast h2
    gcongr
  unfold pixel
  rw [surface_eq ecc_pos ecc_lt (by norm_num [radius]) (abs_le.1 hs).1 (abs_le.1 hn).2 hsn]; ring

/-- The number before rounding is at most 0.0002 cm² for each degree of width from the area. -/
theorem pixel_near {d n s w : ℤ} (h : Vox.fits d n s w) (l : ℝ) :
    |pixel d n s w l - (Vox.above d n s w : ℝ) / Vox.below d| ≤ 0.0002 * (w / d) ∧
      (Vox.slack w : ℝ) / Vox.below d = 0.0002 * (w / d) := by
  have heq := pixel_eq h l
  obtain ⟨hd, h1, h2, h3, hw, -⟩ := h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hb : (Vox.e_below : ℝ) ≠ 0 := by exact_mod_cast below_pos.ne'
  have hk : (0 : ℝ) < K := by norm_num
  constructor
  · have hn := edge_near hd (h1.trans h2) h3
    have hs := edge_near hd h1 (h2.trans h3)
    have zn := zone_lipschitz (x := sin (angle d n)) (y := sin (angle d s))
      ((abs_sin_le_one _).trans (by norm_num)) ((abs_sin_le_one _).trans (by norm_num))
    have h2 : |sin (angle d n) - sin (angle d s)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [neg_one_le_sin (angle d n), sin_le_one (angle d n),
        neg_one_le_sin (angle d s), sin_le_one (angle d s)]
    rw [heq]
    set A := Vox.zone (Vox.sine (Vox.angle d n))
    set B := Vox.zone (Vox.sine (Vox.angle d s))
    set G := zone e2 (sin (angle d n))
    set H := zone e2 (sin (angle d s))
    have hp := pi_near
    set p := (Vox.pi20 : ℝ) / Vox.ten20 with hpdef
    have ht : (Vox.ten20 : ℝ) ≠ 0 := by norm_num [Vox.ten20]
    have hv : (Vox.above d n s w : ℝ) / Vox.below d = w / d * (637813700 ^ 2 * (1 - e2) / 180) * (p * ((A - B) / K)) := by
      have : 1 - e2 = ((Vox.e_below : ℝ) - Vox.e_above) / Vox.e_below := by rw [ecc_eq]; field_simp
      rw [this, hpdef]; unfold Vox.above Vox.below; push_cast [Vox.scale, Vox.radius]; field_simp; rfl
    have he : 10000 * (angle d w * (radius ^ 2 * (1 - e2) * (G - H))) - (Vox.above d n s w : ℝ) / Vox.below d =
        w / d * (637813700 ^ 2 * (1 - e2) / 180) * ((π - p) * (G - H) - p * (((A - G * K) - (B - H * K)) / K)) := by
      rw [hv]; unfold angle radius; field_simp; ring
    clear_value p
    have hpp : 0 ≤ p ∧ p ≤ 3.15 := by constructor <;> norm_num [hpdef, Vox.pi20, Vox.ten20]
    have h5 : |(A - G * K) - (B - H * K)| ≤ 13000 := (abs_sub _ _).trans (by linarith)
    have h6 : |(π - p) * (G - H) - p * (((A - G * K) - (B - H * K)) / K)| ≤ 1e-20 * 2.04 + 3.15 * (13000 / K) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hk, abs_of_nonneg hpp.1]
      have : |G - H| ≤ 2.04 := by linarith
      gcongr; exact hpp.2
    have hc : 0 ≤ (637813700 : ℝ) ^ 2 * (1 - e2) / 180 ∧ (637813700 : ℝ) ^ 2 * (1 - e2) / 180 ≤ 637813700 ^ 2 / 180 := by
      have := ecc_pos; have := ecc_lt
      constructor
      · have : 0 ≤ 1 - e2 := by linarith
        positivity
      · apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    rw [he, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hc.1)]
    calc _ ≤ w / d * (637813700 ^ 2 / 180) * (1e-20 * 2.04 + 3.15 * (13000 / K)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc.2 (by positivity)) h6 (abs_nonneg _) (by positivity)
      _ = w / d * ((637813700 ^ 2 / 180) * (1e-20 * 2.04 + 3.15 * (13000 / K))) := by ring
      _ ≤ w / d * 0.0002 := by gcongr; norm_num
      _ = _ := by ring
  · unfold Vox.slack Vox.below; push_cast [Vox.scale, Vox.ten20]; field_simp; norm_num

theorem all_below {d : ℤ} (hd : 0 < d) : 0 < Vox.below d := by
  unfold Vox.below
  exact mul_pos (mul_pos (mul_pos (by norm_num [Vox.ten20]) hd) below_pos) (by norm_num [Vox.scale])

/-- For every pixel, the whole number is within 0.5002 square centimetres of the area. -/
theorem area_within {d n s w : ℤ} (h : Vox.fits d n s w) (l : ℝ) :
    |pixel d n s w l - Vox.area d n s w| ≤ 0.5002 := by
  have hb := all_below h.1
  have hb' : (0 : ℝ) < Vox.below d := by exact_mod_cast hb
  have hw : (w : ℝ) / d ≤ 1 := by
    rw [div_le_one (by exact_mod_cast h.1)]; exact_mod_cast h.2.2.2.2.2
  have hn := (pixel_near h l).1
  obtain ⟨f1, f2⟩ := floor (2 * Vox.above d n s w + Vox.below d) (d := 2 * Vox.below d) (by linarith)
  have he : ((2 * Vox.above d n s w + Vox.below d : ℤ) : ℝ) / ((2 * Vox.below d : ℤ) : ℝ) =
      (Vox.above d n s w : ℝ) / Vox.below d + 1 / 2 := by push_cast; field_simp
  rw [he] at f1 f2; obtain ⟨h1, h2⟩ := abs_le.1 hn
  unfold Vox.area; rw [abs_le]; constructor <;> linarith

/-- Where the program says that it is sure, no whole number is nearer to the area. -/
theorem area_nearest {d n s w : ℤ} (h : Vox.fits d n s w) (hs : Vox.sure d n s w) (l : ℝ) :
    |pixel d n s w l - Vox.area d n s w| ≤ 1 / 2 ∧
      ∀ m : ℤ, |pixel d n s w l - Vox.area d n s w| ≤ |pixel d n s w l - m| := by
  have hb := all_below h.1
  have hb' : (0 : ℝ) < Vox.below d := by exact_mod_cast hb
  obtain ⟨hn, hk⟩ := pixel_near h l
  rw [← hk] at hn; obtain ⟨h1, h2⟩ := abs_le.1 hn
  have hr := Int.mul_ediv_add_emod (2 * Vox.above d n s w + Vox.below d) (2 * Vox.below d)
  obtain ⟨r1, r2⟩ := hs
  change _ + _ = _ at hr
  have hq : (Vox.above d n s w : ℝ) / Vox.below d = Vox.area d n s w - 1 / 2
      + ((2 * Vox.above d n s w + Vox.below d) % (2 * Vox.below d) : ℤ) / (2 * Vox.below d) := by
    have := congrArg (Int.cast (R := ℝ)) hr
    push_cast only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at this
    unfold Vox.area; field_simp; linarith
  generalize (2 * Vox.above d n s w + Vox.below d) % (2 * Vox.below d) = r at *
  have q1 : 2 * (Vox.slack w : ℝ) ≤ r := by exact_mod_cast r1
  have q2 : (r : ℝ) + 2 * Vox.slack w ≤ 2 * Vox.below d := by exact_mod_cast r2
  have t1 : (Vox.slack w : ℝ) / Vox.below d ≤ r / (2 * Vox.below d) := by rw [div_le_div_iff₀ hb' (by linarith)]; nlinarith
  have t2 : (r : ℝ) / (2 * Vox.below d) + Vox.slack w / Vox.below d ≤ 1 := by
    rw [show (Vox.slack w : ℝ) / Vox.below d = 2 * Vox.slack w / (2 * Vox.below d) by field_simp, ← add_div, div_le_one (by linarith)]
    exact q2
  have half : |pixel d n s w l - Vox.area d n s w| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  refine ⟨half, fun m => ?_⟩
  by_cases hm : m = Vox.area d n s w
  · rw [hm]
  · have : (1 : ℝ) ≤ |((Vox.area d n s w - m : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Ne.symm hm))
    push_cast at this
    have h3 : |(Vox.area d n s w : ℝ) - m| ≤ |pixel d n s w l - m| + |pixel d n s w l - Vox.area d n s w| := by
      rw [abs_sub_comm (pixel d n s w l) (Vox.area d n s w : ℝ), add_comm]
      simpa using abs_add_le ((Vox.area d n s w : ℝ) - pixel d n s w l) (pixel d n s w l - m)
    linarith
end Ground
