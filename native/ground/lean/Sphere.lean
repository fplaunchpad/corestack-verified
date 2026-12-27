import Ground

/-! What the area of a pixel is on a sphere, against the ellipsoid. -/
open Real
noncomputable section
namespace Ground
local notation "e2" => ecc flattening

/-- The area in square centimetres of the same pixel on a sphere with the equatorial radius. -/
def sphere (d n s w : ℤ) : ℝ := 10000 * (radius ^ 2 * angle d w * (sin (angle d n) - sin (angle d s)))

/-- The areas on the ellipsoid and on the sphere are to each other as `(1 - e²) / (1 - e² x²)²`, for a sine `x`
between those of the two latitudes. -/
theorem sphere_between {d n s w : ℤ} (h : Vox.fits d n s w) (l : ℝ) {m M : ℝ} (hb : ∀ x, sin (angle d s) ≤ x →
    x ≤ sin (angle d n) → m ≤ (1 - e2) / (1 - e2 * x ^ 2) ^ 2 ∧ (1 - e2) / (1 - e2 * x ^ 2) ^ 2 ≤ M) :
    m * sphere d n s w ≤ pixel d n s w l ∧ pixel d n s w l ≤ M * sphere d n s w := by
  have heq := pixel_eq h l
  obtain ⟨hd, h1, h2, h3, hw, -⟩ := h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hsn : angle d s ≤ angle d n := by
    unfold angle; have : (s : ℝ) ≤ n := by exact_mod_cast h2
    gcongr
  have hn := (abs_le.1 (angle_near hd (h1.trans h2) h3).2).2
  have hs := (abs_le.1 (angle_near hd h1 (h2.trans h3)).2).1
  have hx := sin_le_sin_of_le_of_le_pi_div_two hs hn hsn
  have l0 := neg_one_le_sin (angle d s); have l1 := sin_le_one (angle d n)
  have hi (x : ℝ) (hx : x ∈ Set.Icc (sin (angle d s)) (sin (angle d n))) :
      HasDerivAt (fun x => (1 - e2) * zone e2 x) ((1 - e2) / (1 - e2 * x ^ 2) ^ 2) x :=
    ((zone_deriv ecc_pos (by linarith [small (x := x) (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)])).const_mul _).congr_deriv
      (by ring)
  have hc : ContinuousOn (fun x => (1 - e2) * zone e2 x) (Set.Icc (sin (angle d s)) (sin (angle d n))) :=
    fun x hx => (hi x hx).continuousAt.continuousWithinAt
  have hd2 : DifferentiableOn ℝ (fun x => (1 - e2) * zone e2 x) (interior (Set.Icc (sin (angle d s)) (sin (angle d n)))) :=
    fun x hx => (hi x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have lo := (convex_Icc (sin (angle d s)) (sin (angle d n))).mul_sub_le_image_sub_of_le_deriv hc hd2 (C := m)
    (fun x hx => by have := interior_subset hx; rw [(hi x this).deriv]; exact (hb x this.1 this.2).1)
    _ (Set.left_mem_Icc.2 hx) _ (Set.right_mem_Icc.2 hx) hx
  have up := (convex_Icc (sin (angle d s)) (sin (angle d n))).image_sub_le_mul_sub_of_deriv_le hc hd2 (C := M)
    (fun x hx => by have := interior_subset hx; rw [(hi x this).deriv]; exact (hb x this.1 this.2).2)
    _ (Set.left_mem_Icc.2 hx) _ (Set.right_mem_Icc.2 hx) hx
  have hk : 0 ≤ 10000 * (angle d w * radius ^ 2) := by unfold angle; positivity
  have lo' := mul_le_mul_of_nonneg_left lo hk; have up' := mul_le_mul_of_nonneg_left up hk
  rw [heq]; unfold sphere; constructor <;> linarith

theorem ratio {x : ℝ} {p q : ℝ} (hp : p ≤ x ^ 2) (hq : x ^ 2 ≤ q) (q1 : q ≤ 1) :
    (1 - e2) / (1 - e2 * p) ^ 2 ≤ (1 - e2) / (1 - e2 * x ^ 2) ^ 2 ∧
      (1 - e2) / (1 - e2 * x ^ 2) ^ 2 ≤ (1 - e2) / (1 - e2 * q) ^ 2 := by
  have := ecc_pos; have := ecc_small
  have h1 : e2 * q ≤ e2 := by nlinarith
  have h2 : e2 * x ^ 2 ≤ e2 * q := by gcongr
  have h3 : e2 * p ≤ e2 * x ^ 2 := by gcongr
  have h4 : 0 ≤ 1 - e2 := by linarith
  constructor <;> (apply div_le_div_of_nonneg_left h4 (by apply pow_pos; linarith); apply pow_le_pow_left₀ (by linarith); linarith)

/-- Between 45 degrees south and 45 degrees north the sphere never gives less than the ellipsoid, and at most
0.674% more. -/
theorem sphere_to_45 {d n s w : ℤ} (h : Vox.fits d n s w) (hs : -(45 * d) ≤ s) (hn : n ≤ 45 * d) (l : ℝ) :
    pixel d n s w l ≤ sphere d n s w ∧ sphere d n s w ≤ 1.00674 * pixel d n s w l := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast h.1
  have a1 : -(π / 4) ≤ angle d s := by
    unfold angle; have : (-(45 * d) : ℝ) ≤ s := by exact_mod_cast hs
    have : -45 ≤ (s : ℝ) / d := by rw [le_div_iff₀ hd']; linarith
    nlinarith [pi_pos]
  have a2 : angle d n ≤ π / 4 := by
    unfold angle; have : (n : ℝ) ≤ 45 * d := by exact_mod_cast hn
    have : (n : ℝ) / d ≤ 45 := by rwa [div_le_iff₀ hd']
    nlinarith [pi_pos]
  have a3 : angle d s ≤ angle d n := by
    unfold angle; have : (s : ℝ) ≤ n := by exact_mod_cast h.2.2.1
    gcongr
  have b1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) a1
  have b2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) a2
  rw [sin_neg] at b1
  have hq : sin (π / 4) ^ 2 = 1 / 2 := by rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
  have hb := sphere_between h l (m := (1 - e2) / (1 - e2 * 0) ^ 2) (M := (1 - e2) / (1 - e2 * (1 / 2)) ^ 2)
    (fun x h1 h2 => ratio (sq_nonneg x) (by rw [← hq]; exact sq_le_sq' (by linarith) (by linarith)) (by norm_num))
  have hz : 0 ≤ sphere d n s w := by
    have : sin (angle d s) ≤ sin (angle d n) := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) a3
    have : 0 ≤ sin (angle d n) - sin (angle d s) := by linarith
    have : (0 : ℝ) < w := by exact_mod_cast h.2.2.2.2.1
    unfold sphere angle at *; positivity
  have c1 : (1 - e2) / (1 - e2 * (1 / 2)) ^ 2 ≤ 1 := by norm_num [ecc, flattening]
  have c2 : 1 / 1.00674 ≤ (1 - e2) / (1 - e2 * 0) ^ 2 := by norm_num [ecc, flattening]
  constructor
  · nlinarith [hb.2]
  · have : 1 / 1.00674 * sphere d n s w ≤ pixel d n s w l := (mul_le_mul_of_nonneg_right c2 hz).trans hb.1
    linarith

/-- Between 13 and 14 degrees north, where Chintamani is, the sphere gives 0.59% to 0.61% more. -/
theorem sphere_at_13 {d n s w : ℤ} (h : Vox.fits d n s w) (hs : 13 * d ≤ s) (hn : n ≤ 14 * d) (l : ℝ) :
    1.0059 * pixel d n s w l ≤ sphere d n s w ∧ sphere d n s w ≤ 1.0061 * pixel d n s w l := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast h.1
  have hp1 := pi_gt_d6; have hp2 := pi_lt_d6
  have a1 : 0.2268 ≤ angle d s := by
    unfold angle; have : (13 * d : ℝ) ≤ s := by exact_mod_cast hs
    have : 13 ≤ (s : ℝ) / d := by rwa [le_div_iff₀ hd']
    nlinarith
  have a2 : angle d n ≤ 0.2444 := by
    unfold angle; have : (n : ℝ) ≤ 14 * d := by exact_mod_cast hn
    have : (n : ℝ) / d ≤ 14 := by rwa [div_le_iff₀ hd']
    nlinarith
  have a3 : angle d s ≤ angle d n := by
    unfold angle; have : (s : ℝ) ≤ n := by exact_mod_cast h.2.2.1
    gcongr
  have b1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a1
  have b2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a2
  have s1 := (abs_le.1 (sin_bound (x := 0.2268) (by norm_num [abs_of_pos]))).1
  have s2 := (abs_le.1 (sin_bound (x := 0.2444) (by norm_num [abs_of_pos]))).2
  norm_num [abs_of_pos] at s1 s2
  have c1 : (0.2244 : ℝ) ≤ sin 0.2268 := by norm_num; linarith
  have c2 : sin 0.2444 ≤ (0.2425 : ℝ) := by norm_num; linarith
  have hb := sphere_between h l (m := (1 - e2) / (1 - e2 * 0.2244 ^ 2) ^ 2) (M := (1 - e2) / (1 - e2 * 0.2425 ^ 2) ^ 2)
    (fun x h1 h2 => ratio (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (by norm_num))
  have hz : 0 ≤ sphere d n s w := by
    have : sin (angle d s) ≤ sin (angle d n) := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a3
    have : 0 ≤ sin (angle d n) - sin (angle d s) := by linarith
    have : (0 : ℝ) < w := by exact_mod_cast h.2.2.2.2.1
    unfold sphere angle at *; positivity
  have g1 : (1 - e2) / (1 - e2 * 0.2425 ^ 2) ^ 2 ≤ 1 / 1.0059 := by norm_num [ecc, flattening]
  have g2 : 1 / 1.0061 ≤ (1 - e2) / (1 - e2 * 0.2244 ^ 2) ^ 2 := by norm_num [ecc, flattening]
  have f1 := hb.2.trans (mul_le_mul_of_nonneg_right g1 hz)
  have f2 := (mul_le_mul_of_nonneg_right g2 hz).trans hb.1
  constructor <;> linarith
end Ground
