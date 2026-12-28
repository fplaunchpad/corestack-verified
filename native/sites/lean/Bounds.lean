import Ground

/-! What the bounds of bounds_spec.ml say of the angle between north and a direction. `Vox` has the definitions as translate.py writes them. The
theorems from `wave_near` to `half_waves` are those of ../../forest_maps/lean/Bounds.lean. -/
open Real
noncomputable section
namespace Sites
namespace Vox
export Ground.Vox (scale sine angle rise run wave_error reaches misses quarter_is quarter_sure from_north from_east from_south from_west full_turn north_sure east_sure south_sure west_sure
  aspect_is aspect_sure)
end Vox
local notation "K" => (1208925819614629174706176 : ℝ)

/-- The direction with the angle `v` in degrees, from north and clockwise, goes `x` to the east and `y` to the north, in some unit. -/
def faces (v : ℝ) (x y : ℤ) : Prop := 0 ≤ v ∧ v < 360 ∧ ∃ r : ℝ, 0 < r ∧ (x : ℝ) = r * sin (v * (π / 180)) ∧ (y : ℝ) = r * cos (v * (π / 180))
/-- The nearest number of thousandths of a degree, and 0 for a full turn. -/
def nearest (v : ℝ) : ℤ := ⌊1000 * v + 1 / 2⌋ % 360000
/-- The angle is less than 1 / 10^9 of a degree from the half step after `m`. -/
def close (v : ℝ) (m : ℤ) : Prop := |v - (m + 1 / 2) / 1000| < 1 / 10 ^ 9

/-! ## A quarter turn -/

/-- The angle of `s` thousandths of a degree and a half. -/
def half (s : ℤ) : ℝ := (s + 1 / 2) / 1000 * (π / 180)
/-- The angle, in thousandths of a degree, whose tangent is `n / d`. -/
def tilt (n d : ℤ) : ℝ := arctan (n / d) * (180 / π) * 1000

theorem wave_near {v : ℤ} (h1 : -(90 * 2000) ≤ v) (h2 : v ≤ 90 * 2000) : |(Vox.sine (Vox.angle 2000 v) : ℝ) - sin (Ground.angle 2000 v) * K| ≤ 6056 := by
  obtain ⟨ha, hp⟩ := Ground.angle_near (d := 2000) (v := v) (by norm_num) h1 h2
  have hk : (0 : ℝ) < K := by norm_num
  set x := Vox.angle 2000 v
  set φ := Ground.angle 2000 v
  have near {p q c : ℝ} (h : |p - q * K| ≤ c) : |p / K - q| ≤ c / K := by
    rw [show p / K - q = (p - q * K) / K by field_simp, abs_div, abs_of_pos hk]; gcongr
  have ha' := near ha
  have hx : |(x : ℝ) / K| ≤ 1.571 := by
    have : |(x : ℝ) / K| ≤ |x / K - φ| + |φ| := by simpa using abs_add_le (x / K - φ) φ
    have : (6047 : ℝ) / K ≤ 0.0001 := by norm_num
    linarith [pi_lt_d6]
  have hs := near (Ground.sine_near (hx.trans (by norm_num)))
  have ht := Ground.sin_series hx
  have hl : |sin (x / K) - sin φ| ≤ |x / K - φ| := by simpa [dist_eq] using lipschitzWith_sin.dist_le_mul (x / K) φ
  have h3 : |(Vox.sine x : ℝ) / K - sin φ| ≤ 6056 / K := by
    have : |(Vox.sine x : ℝ) / K - sin φ| ≤ |Vox.sine x / K - Ground.series (x / K)| + |sin (x / K) - Ground.series (x / K)| + |sin (x / K) - sin φ| := by
      rw [abs_sub_comm (sin (x / K)) (Ground.series _)]
      calc _ = |(Vox.sine x / K - Ground.series (x / K)) + (Ground.series (x / K) - sin (x / K)) + (sin (x / K) - sin φ)| := by congr 1; ring
        _ ≤ _ := abs_add_three _ _ _
    have : (6 : ℝ) / K + 1e-24 + 6047 / K ≤ 6056 / K := by norm_num
    linarith
  rw [show (Vox.sine x : ℝ) - sin φ * K = (Vox.sine x / K - sin φ) * K by field_simp, abs_mul, abs_of_pos hk]
  rwa [le_div_iff₀ hk] at h3

/-- What is known of a half step: it lies between 0 and a right angle, and its sine and cosine are far above the errors. -/
theorem half_range {s : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) : 0.000008 ≤ half s ∧ half s ≤ π / 2 - 0.000008 := by
  have a : (0 : ℝ) ≤ s := by exact_mod_cast h0
  have b : (s : ℝ) ≤ 89999 := by exact_mod_cast h1
  have := pi_gt_d6; unfold half; constructor
  · nlinarith
  · have : (s + 1 / 2) / 1000 * (π / 180) ≤ 89.9995 * (π / 180) := by gcongr; linarith
    linarith
theorem sin_far {x : ℝ} (h0 : 0.000008 ≤ x) (h1 : x ≤ π / 2) : 0.000005 ≤ sin x := by
  have := mul_le_sin (by linarith : 0 ≤ x) h1; have hp := pi_pos; have := pi_lt_d2
  have : 0.63 * x ≤ 2 / π * x := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); rw [le_div_iff₀ hp]; linarith
  linarith
theorem half_waves {s : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) :
    |(Vox.rise s : ℝ) - sin (half s) * K| ≤ 6056 ∧ |(Vox.run s : ℝ) - cos (half s) * K| ≤ 6056 ∧ 0.000005 ≤ sin (half s) ∧ 0.000005 ≤ cos (half s) := by
  obtain ⟨a, b⟩ := half_range h0 h1
  refine ⟨?_, ?_, sin_far a (by linarith), ?_⟩
  · have := wave_near (v := 2 * s + 1) (by linarith) (by linarith)
    have e : Ground.angle 2000 (2 * s + 1) = half s := by unfold Ground.angle half; push_cast; ring
    rw [e] at this; exact this
  · have := wave_near (v := 179999 - 2 * s) (by linarith) (by linarith)
    have e : Ground.angle 2000 (179999 - 2 * s) = π / 2 - half s := by unfold Ground.angle half; push_cast; ring
    rw [e, sin_pi_div_two_sub] at this; exact this
  · rw [← sin_pi_div_two_sub]; exact sin_far (by linarith) (by linarith)

/-- The angle and its tangent. -/
theorem tilt_angle {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) : let φ := arctan ((n : ℝ) / d)
    0 ≤ φ ∧ φ < π / 2 ∧ 0 < cos φ ∧ 0 ≤ sin φ ∧ d * sin φ = n * cos φ := by
  intro φ
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have p0 : 0 ≤ φ := arctan_nonneg.2 (div_nonneg hn' hd'.le)
  have p1 : φ < π / 2 := arctan_lt_pi_div_two _
  have c : 0 < cos φ := cos_arctan_pos _
  refine ⟨p0, p1, c, sin_nonneg_of_nonneg_of_le_pi p0 (by linarith [pi_pos]), ?_⟩
  have t : sin φ / cos φ = (n : ℝ) / d := by rw [← tan_eq_sin_div_cos]; exact tan_arctan _
  rw [div_eq_div_iff c.ne' hd'.ne'] at t; linarith
theorem half_le {n d s : ℤ} : (half s ≤ arctan ((n : ℝ) / d) ↔ (s : ℝ) + 1 / 2 ≤ tilt n d) := by
  have hp := pi_pos
  have e : tilt n d = arctan ((n : ℝ) / d) / (π / 180) * 1000 := by unfold tilt; field_simp
  rw [e, ← div_le_iff₀ (by norm_num), le_div_iff₀ (by positivity)]; rfl
theorem tilt_range {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) : 0 ≤ tilt n d ∧ tilt n d < 90000 := by
  obtain ⟨p0, p1, -⟩ := tilt_angle hn hd; have hp := pi_pos
  constructor
  · unfold tilt; positivity
  · have e : tilt n d = arctan ((n : ℝ) / d) * (180000 / π) := by unfold tilt; ring
    have : arctan ((n : ℝ) / d) * (180000 / π) < π / 2 * (180000 / π) := by gcongr
    have : π / 2 * (180000 / π) = 90000 := by field_simp; norm_num
    linarith

/-- `reaches`: the angle is at least the half step after `s`. -/
theorem reaches_right {s n d : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) (hn : 0 ≤ n) (hd : 0 < d) (h : Vox.reaches s n d) : (s : ℝ) + 1 / 2 ≤ tilt n d := by
  rw [← half_le]
  obtain ⟨p0, p1, c, sn, e⟩ := tilt_angle hn hd
  obtain ⟨w1, w2, w3, w4⟩ := half_waves h0 h1; obtain ⟨r0, r1⟩ := half_range h0 h1
  obtain ⟨a1, a2⟩ := abs_le.1 w1; obtain ⟨b1, b2⟩ := abs_le.1 w2
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (d : ℝ) * (Vox.rise s + 6100) ≤ n * (Vox.run s - 6100) := by
    unfold Vox.reaches Vox.wave_error at h; exact_mod_cast h
  have k1 : (d * sin (half s)) * K ≤ (n * cos (half s)) * K := by
    calc (d * sin (half s)) * K = d * (sin (half s) * K) := by ring
      _ ≤ (d : ℝ) * (Vox.rise s + 6100) := by gcongr; linarith
      _ ≤ _ := h'
      _ ≤ n * (cos (half s) * K) := by gcongr; linarith
      _ = _ := by ring
  have k2 : (d : ℝ) * sin (half s) ≤ n * cos (half s) := le_of_mul_le_mul_right k1 (by norm_num)
  by_contra hlt; push Not at hlt
  set φ := arctan ((n : ℝ) / d)
  have s1 : sin φ < sin (half s) := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hlt
  have c1 : cos (half s) < cos φ := cos_lt_cos_of_nonneg_of_le_pi_div_two p0 (by linarith) hlt
  have q1 : (d : ℝ) * sin φ < d * sin (half s) := by gcongr
  have q2 : (n : ℝ) * cos (half s) ≤ n * cos φ := by gcongr
  linarith

/-- `misses`: the angle is below the half step after `s`. -/
theorem misses_right {s n d : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) (hn : 0 ≤ n) (hd : 0 < d) (h : Vox.misses s n d) : tilt n d < (s : ℝ) + 1 / 2 := by
  rw [← not_le, ← half_le]; intro hle
  obtain ⟨p0, p1, c, sn, e⟩ := tilt_angle hn hd
  obtain ⟨w1, w2, w3, w4⟩ := half_waves h0 h1; obtain ⟨r0, r1⟩ := half_range h0 h1
  obtain ⟨a1, a2⟩ := abs_le.1 w1; obtain ⟨b1, b2⟩ := abs_le.1 w2
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (n : ℝ) * (Vox.run s + 6100) < d * (Vox.rise s - 6100) := by
    unfold Vox.misses Vox.wave_error at h; exact_mod_cast h
  have k1 : (n * cos (half s)) * K < (d * sin (half s)) * K := by
    calc (n * cos (half s)) * K = n * (cos (half s) * K) := by ring
      _ ≤ (n : ℝ) * (Vox.run s + 6100) := by gcongr; linarith
      _ < _ := h'
      _ ≤ d * (sin (half s) * K) := by gcongr; linarith
      _ = _ := by ring
  have k2 : (n : ℝ) * cos (half s) < d * sin (half s) := lt_of_mul_lt_mul_right k1 (by norm_num)
  set φ := arctan ((n : ℝ) / d)
  have s1 : sin (half s) ≤ sin φ := sin_le_sin_of_le_of_le_pi_div_two (by linarith) p1.le hle
  have c1 : cos φ ≤ cos (half s) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hle
  have q1 : (d : ℝ) * sin (half s) ≤ d * sin φ := by gcongr
  have q2 : (n : ℝ) * cos φ ≤ n * cos (half s) := by gcongr
  linarith

/-- Two angles that are 1 / 10^9 of a degree apart or more. -/
theorem apart {x : ℝ} (h0 : 1 / 10 ^ 11 ≤ x) (h1 : x ≤ π / 2) : 1 / 10 ^ 12 ≤ sin x := by
  have := mul_le_sin (by linarith : 0 ≤ x) h1; have := pi_lt_d2
  have : 0.63 * x ≤ 2 / π * x := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); rw [le_div_iff₀ pi_pos]; linarith
  linarith
theorem tilt_back {n d : ℤ} : arctan ((n : ℝ) / d) = tilt n d / 1000 * (π / 180) := by unfold tilt; have := pi_pos; field_simp

/-- When `reaches` does not hold, the angle is less than 1 / 10^9 of a degree above the half step. -/
theorem not_reaches {s n d : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) (hn : 0 ≤ n) (hd : 0 < d) (h : ¬ Vox.reaches s n d) : tilt n d < (s : ℝ) + 1 / 2 + 1 / 10 ^ 6 := by
  by_contra hle; push Not at hle; apply h
  obtain ⟨p0, p1, c, sn, e⟩ := tilt_angle hn hd
  obtain ⟨w1, w2, w3, w4⟩ := half_waves h0 h1; obtain ⟨r0, r1⟩ := half_range h0 h1
  obtain ⟨a1, a2⟩ := abs_le.1 w1; obtain ⟨b1, b2⟩ := abs_le.1 w2
  have hp := pi_gt_d6
  have gap : half s + 1 / 10 ^ 11 ≤ arctan ((n : ℝ) / d) := by
    have : half s + 1 / 10 ^ 9 * (π / 180) = (s + 1 / 2 + 1 / 10 ^ 6) / 1000 * (π / 180) := by unfold half; ring
    have : (s + 1 / 2 + 1 / 10 ^ 6) / 1000 * (π / 180) ≤ tilt n d / 1000 * (π / 180) := by gcongr
    rw [tilt_back]; linarith
  set φ := arctan ((n : ℝ) / d)
  have far : 1 / 10 ^ 12 ≤ sin (φ - half s) := apart (by linarith) (by linarith)
  rw [sin_sub] at far
  have line : cos φ * (Vox.rise s + 6100) ≤ sin φ * (Vox.run s - 6100) := by
    have i1 : cos φ * (Vox.rise s + 6100) ≤ cos φ * (sin (half s) * K + 12200) := mul_le_mul_of_nonneg_left (by linarith) c.le
    have i2 : sin φ * (cos (half s) * K - 12200) ≤ sin φ * (Vox.run s - 6100) := mul_le_mul_of_nonneg_left (by linarith) sn
    nlinarith [cos_le_one φ, sin_le_one φ]
  have fin : (d : ℝ) * (Vox.rise s + 6100) ≤ n * (Vox.run s - 6100) := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    refine le_of_mul_le_mul_left ?_ c
    calc cos φ * (d * (Vox.rise s + 6100 : ℝ)) = d * (cos φ * (Vox.rise s + 6100)) := by ring
      _ ≤ d * (sin φ * (Vox.run s - 6100)) := by gcongr
      _ = (d * sin φ) * (Vox.run s - 6100) := by ring
      _ = _ := by rw [e]; ring
  unfold Vox.reaches Vox.wave_error
  exact_mod_cast fin
/-- When `misses` does not hold, the angle is less than 1 / 10^9 of a degree below the half step, or above it. -/
theorem not_misses {s n d : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) (hn : 0 ≤ n) (hd : 0 < d) (h : ¬ Vox.misses s n d) : (s : ℝ) + 1 / 2 - 1 / 10 ^ 6 < tilt n d := by
  by_contra hle; push Not at hle; apply h
  obtain ⟨p0, p1, c, sn, e⟩ := tilt_angle hn hd
  obtain ⟨w1, w2, w3, w4⟩ := half_waves h0 h1; obtain ⟨r0, r1⟩ := half_range h0 h1
  obtain ⟨a1, a2⟩ := abs_le.1 w1; obtain ⟨b1, b2⟩ := abs_le.1 w2
  have hp := pi_gt_d6
  have gap : arctan ((n : ℝ) / d) + 1 / 10 ^ 11 ≤ half s := by
    have : half s - 1 / 10 ^ 9 * (π / 180) = (s + 1 / 2 - 1 / 10 ^ 6) / 1000 * (π / 180) := by unfold half; ring
    have : tilt n d / 1000 * (π / 180) ≤ (s + 1 / 2 - 1 / 10 ^ 6) / 1000 * (π / 180) := by gcongr
    rw [tilt_back]; linarith
  set φ := arctan ((n : ℝ) / d)
  have far : 1 / 10 ^ 12 ≤ sin (half s - φ) := apart (by linarith) (by linarith)
  rw [sin_sub] at far
  have line : sin φ * (Vox.run s + 6100) < cos φ * (Vox.rise s - 6100) := by
    have i1 : sin φ * (Vox.run s + 6100) ≤ sin φ * (cos (half s) * K + 12200) := mul_le_mul_of_nonneg_left (by linarith) sn
    have i2 : cos φ * (sin (half s) * K - 12200) ≤ cos φ * (Vox.rise s - 6100) := mul_le_mul_of_nonneg_left (by linarith) c.le
    nlinarith [cos_le_one φ, sin_le_one φ]
  have fin : (n : ℝ) * (Vox.run s + 6100) < d * (Vox.rise s - 6100) := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    refine lt_of_mul_lt_mul_left ?_ c.le
    calc cos φ * (n * (Vox.run s + 6100 : ℝ)) = (n * cos φ) * (Vox.run s + 6100) := by ring
      _ = (d * sin φ) * (Vox.run s + 6100) := by rw [e]
      _ = d * (sin φ * (Vox.run s + 6100)) := by ring
      _ < d * (cos φ * (Vox.rise s - 6100)) := by gcongr
      _ = _ := by ring
  unfold Vox.misses Vox.wave_error
  exact_mod_cast fin

/-- A result in a quarter. -/
theorem quarter_right {s n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (g : Vox.quarter_is s n d) : 0 ≤ s ∧ s ≤ 90000 ∧
    (s : ℝ) - 1 / 2 ≤ tilt n d ∧ tilt n d < s + 1 / 2 + 1 / 10 ^ 6 ∧ (Vox.quarter_sure s n d → tilt n d < s + 1 / 2) ∧
      (¬ Vox.quarter_sure s n d → s ≤ 89999 ∧ |tilt n d - (s + 1 / 2)| < 1 / 10 ^ 6) := by
  obtain ⟨h0, h1, a, b⟩ := g; obtain ⟨t0, t1⟩ := tilt_range hn hd
  have low : (s : ℝ) - 1 / 2 ≤ tilt n d := by
    rcases a with a | a
    · rw [a]; push_cast; linarith
    · by_cases hs : s = 0
      · rw [hs]; push_cast; linarith
      · have := reaches_right (by omega) (by omega) hn hd a; push_cast at this; linarith
  have top : tilt n d < s + 1 / 2 + 1 / 10 ^ 6 := by
    by_cases hs : s = 90000
    · rw [hs]; push_cast; linarith
    · exact not_reaches h0 (by omega) hn hd (b.resolve_left hs)
  refine ⟨h0, h1, low, top, fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · rw [h]; push_cast; linarith
    · by_cases hs : s = 90000
      · rw [hs]; push_cast; linarith
      · exact misses_right h0 (by omega) hn hd h
  · unfold Vox.quarter_sure at h; push Not at h; obtain ⟨hs, hm⟩ := h
    have l : s ≤ 89999 := by omega
    have := not_misses h0 l hn hd hm
    exact ⟨l, abs_lt.2 ⟨by linarith, by linarith⟩⟩
/-- Only one number fits, also when it is not sure. -/
theorem quarter_one {s t n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (g : Vox.quarter_is s n d) (h : Vox.quarter_is t n d) : s = t := by
  have a := quarter_right hn hd g; have b := quarter_right hn hd h
  have x : (t : ℝ) < s + 2 := by linarith [a.2.2.2.1, b.2.2.1]
  have y : (s : ℝ) < t + 2 := by linarith [a.2.2.1, b.2.2.2.1]
  have x' : t < s + 2 := by exact_mod_cast x
  have y' : s < t + 2 := by exact_mod_cast y
  obtain ⟨g0, g1, g2, g3⟩ := g; obtain ⟨h0, h1, h2, h3⟩ := h
  rcases (by omega : t = s + 1 ∨ t = s ∨ t = s - 1) with q | q | q
  · subst q; rw [add_sub_cancel_right] at h2; rcases h2 with h2 | h2
    · omega
    · rcases g3 with g3 | g3
      · omega
      · exact absurd h2 g3
  · exact q.symm
  · subst q; rcases g2 with g2 | g2
    · omega
    · rcases h3 with h3 | h3
      · omega
      · exact absurd g2 h3

/-! ## The four quarters -/

theorem faces_one {x y : ℤ} {v w : ℝ} (h : faces v x y) (g : faces w x y) : v = w := by
  obtain ⟨v0, v1, r, r0, rx, ry⟩ := h; obtain ⟨w0, w1, q, q0, qx, qy⟩ := g; have hp := pi_pos
  have e : r = q := by
    have a : r ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by rw [rx, ry]; nlinarith [sin_sq_add_cos_sq (v * (π / 180))]
    have b : q ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by rw [qx, qy]; nlinarith [sin_sq_add_cos_sq (w * (π / 180))]
    exact (pow_left_inj₀ r0.le q0.le (by norm_num : (2 : ℕ) ≠ 0)).1 (a.trans b.symm)
  subst e
  have s : sin (v * (π / 180)) = sin (w * (π / 180)) := mul_left_cancel₀ r0.ne' (rx.symm.trans qx)
  have c : cos (v * (π / 180)) = cos (w * (π / 180)) := mul_left_cancel₀ r0.ne' (ry.symm.trans qy)
  have one : cos (v * (π / 180) - w * (π / 180)) = 1 := by rw [cos_sub, s, c]; nlinarith [sin_sq_add_cos_sq (w * (π / 180))]
  have z := (cos_eq_one_iff_of_lt_of_lt (x := v * (π / 180) - w * (π / 180)) (by nlinarith) (by nlinarith)).1 one
  have : (v - w) * (π / 180) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h (by positivity)

/-- The angle of a direction in the quarter that begins at `k` right angles, from `arctan`. -/
theorem quarter_faces {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) : ∃ r : ℝ, 0 < r ∧ (n : ℝ) = r * sin (tilt n d / 1000 * (π / 180)) ∧ (d : ℝ) = r * cos (tilt n d / 1000 * (π / 180)) := by
  obtain ⟨p0, p1, c, sn, e⟩ := tilt_angle hn hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← tilt_back]
  refine ⟨d / cos (arctan ((n : ℝ) / d)), by positivity, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, e, mul_div_assoc, div_self c.ne', mul_one]
  · rw [div_mul_cancel₀ _ c.ne']
theorem north_quarter {x y : ℤ} (hx : 0 ≤ x) (hy : 0 < y) : faces (tilt x y / 1000) x y := by
  obtain ⟨a, b⟩ := tilt_range hx hy
  exact ⟨by linarith, by linarith, quarter_faces hx hy⟩
theorem east_quarter {x y : ℤ} (hx : 0 < x) (hy : y ≤ 0) : faces (90 + tilt (0 - y) x / 1000) x y := by
  obtain ⟨a, b⟩ := tilt_range (by omega : 0 ≤ 0 - y) hx; obtain ⟨r, r0, h1, h2⟩ := quarter_faces (by omega : 0 ≤ 0 - y) hx
  refine ⟨by linarith, by linarith, r, r0, ?_, ?_⟩ <;>
    rw [show (90 + tilt (0 - y) x / 1000) * (π / 180) = tilt (0 - y) x / 1000 * (π / 180) + π / 2 by ring]
  · rw [sin_add_pi_div_two]; exact h2
  · rw [cos_add_pi_div_two]; push_cast at h1; linarith
theorem south_quarter {x y : ℤ} (hx : x ≤ 0) (hy : y < 0) : faces (180 + tilt (0 - x) (0 - y) / 1000) x y := by
  obtain ⟨a, b⟩ := tilt_range (by omega : 0 ≤ 0 - x) (by omega : 0 < 0 - y); obtain ⟨r, r0, h1, h2⟩ := quarter_faces (by omega : 0 ≤ 0 - x) (by omega : 0 < 0 - y)
  refine ⟨by linarith, by linarith, r, r0, ?_, ?_⟩ <;>
    rw [show (180 + tilt (0 - x) (0 - y) / 1000) * (π / 180) = tilt (0 - x) (0 - y) / 1000 * (π / 180) + π by ring]
  · rw [sin_add_pi]; push_cast at h1; linarith
  · rw [cos_add_pi]; push_cast at h2; linarith
theorem west_quarter {x y : ℤ} (hx : x < 0) (hy : 0 ≤ y) : faces (270 + tilt y (0 - x) / 1000) x y := by
  obtain ⟨a, b⟩ := tilt_range hy (by omega : 0 < 0 - x); obtain ⟨r, r0, h1, h2⟩ := quarter_faces hy (by omega : 0 < 0 - x)
  refine ⟨by linarith, by linarith, r, r0, ?_, ?_⟩ <;>
    rw [show (270 + tilt y (0 - x) / 1000) * (π / 180) = tilt y (0 - x) / 1000 * (π / 180) + π / 2 + π by ring]
  · rw [sin_add_pi, sin_add_pi_div_two]; push_cast at h2; linarith
  · rw [cos_add_pi, cos_add_pi_div_two]; linarith

/-- What a result in the quarter that begins at `first` says of the whole angle. -/
theorem quarter_whole {s n d first : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (g : Vox.quarter_is s n d) :
    (Vox.quarter_sure s n d → (first + s) % 360000 = nearest (first / 1000 + tilt n d / 1000)) ∧
      (¬ Vox.quarter_sure s n d → s ≤ 89999 ∧ close (first / 1000 + tilt n d / 1000) (first + s)) := by
  obtain ⟨h0, h1, low, -, yes, no⟩ := quarter_right hn hd g
  refine ⟨fun h => ?_, fun h => ⟨(no h).1, ?_⟩⟩
  · have : ⌊1000 * ((first : ℝ) / 1000 + tilt n d / 1000) + 1 / 2⌋ = first + s := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [yes h]
    unfold nearest; rw [this]
  · obtain ⟨a, b⟩ := abs_lt.1 (no h).2; unfold close; push_cast; rw [abs_lt]; constructor <;> linarith

/-- What `aspect_is` and `aspect_sure` say of the angle. -/
theorem aspect_right {a x y : ℤ} {v : ℝ} (g : Vox.aspect_is a x y) (f : faces v x y) :
    0 ≤ a ∧ a < 360000 ∧ (Vox.aspect_sure a x y → a = nearest v) ∧ (¬ Vox.aspect_sure a x y → close v a) := by
  unfold Vox.aspect_sure Vox.north_sure Vox.east_sure Vox.south_sure Vox.west_sure
  rcases g with ⟨hx, hy, q⟩ | ⟨hx, hy, q⟩ | ⟨hx, hy, q⟩ | ⟨hx, hy, ha, q⟩ | ⟨hx, hy, ha, q⟩
  · have r := quarter_right hx hy q; obtain ⟨w1, w2⟩ := quarter_whole (first := 0) hx hy q
    rw [faces_one f (north_quarter hx hy)]; push_cast at w1 w2; rw [zero_div, zero_add, zero_add] at w1 w2
    refine ⟨r.1, by omega, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h | h | h
      · rw [← w1 h.2.2]; omega
      all_goals omega
    · exact (w2 fun k => h (Or.inl ⟨hx, hy, k⟩)).2
  · have hn : 0 ≤ 0 - y := by omega
    have r := quarter_right hn hx q; obtain ⟨w1, w2⟩ := quarter_whole (first := 90000) hn hx q
    rw [faces_one f (east_quarter hx hy)]; push_cast at w1 w2; rw [show (90000 : ℝ) / 1000 = 90 by norm_num, show 90000 + (a - 90000) = a by ring] at w1 w2
    refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h | h | h
      · omega
      · rw [← w1 h.2.2]; omega
      all_goals omega
    · exact (w2 fun k => h (Or.inr (Or.inl ⟨hx, hy, k⟩))).2
  · have hn : 0 ≤ 0 - x := by omega
    have hd : 0 < 0 - y := by omega
    have r := quarter_right hn hd q; obtain ⟨w1, w2⟩ := quarter_whole (first := 180000) hn hd q
    rw [faces_one f (south_quarter hx hy)]; push_cast at w1 w2; rw [show (180000 : ℝ) / 1000 = 180 by norm_num, show 180000 + (a - 180000) = a by ring] at w1 w2
    refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h | h | h
      · omega
      · omega
      · rw [← w1 h.2.2]; omega
      · omega
    · exact (w2 fun k => h (Or.inr (Or.inr (Or.inl ⟨hx, hy, k⟩)))).2
  · have hd : 0 < 0 - x := by omega
    have r := quarter_right hy hd q; obtain ⟨w1, w2⟩ := quarter_whole (first := 270000) hy hd q
    rw [faces_one f (west_quarter hx hy)]; push_cast at w1 w2; rw [show (270000 : ℝ) / 1000 = 270 by norm_num, show 270000 + (a - 270000) = a by ring] at w1 w2
    refine ⟨by omega, ha, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h | h | ⟨-, -, h | h⟩
      any_goals omega
      rw [← w1 h]; omega
    · exact (w2 fun k => h (Or.inr (Or.inr (Or.inr ⟨hx, hy, Or.inr k⟩)))).2
  · have hd : 0 < 0 - x := by omega
    obtain ⟨w1, -⟩ := quarter_whole (first := 270000) hy hd q
    rw [faces_one f (west_quarter hx hy)]; push_cast at w1; rw [show (270000 : ℝ) / 1000 = 270 by norm_num] at w1
    refine ⟨by omega, by omega, fun _ => ?_, fun h => absurd (Or.inr (Or.inr (Or.inr ⟨hx, hy, Or.inl ha⟩))) h⟩
    rw [← w1 (Or.inl rfl), ha]
/-- `sure` is there whenever the angle is 1 / 10^9 of a degree or more from the half steps. -/
theorem aspect_clear {a x y : ℤ} {v : ℝ} (g : Vox.aspect_is a x y) (f : faces v x y) (h : ∀ m : ℤ, ¬ close v m) : Vox.aspect_sure a x y := by
  by_contra k; exact h a ((aspect_right g f).2.2.2 k)
/-- One number only is right, also when it is not sure. -/
theorem aspect_one {a b x y : ℤ} (g : Vox.aspect_is a x y) (h : Vox.aspect_is b x y) : a = b := by
  rcases g with ⟨hx, hy, q⟩ | ⟨hx, hy, q⟩ | ⟨hx, hy, q⟩ | ⟨hx, hy, i, q⟩ | ⟨hx, hy, i, q⟩ <;>
    rcases h with ⟨kx, ky, r⟩ | ⟨kx, ky, r⟩ | ⟨kx, ky, r⟩ | ⟨kx, ky, j, r⟩ | ⟨kx, ky, j, r⟩ <;>
    first
    | omega
    | (have := quarter_one (by omega) (by omega) q r; omega)
/-- Every direction has an angle, and one only. -/
theorem faces_some {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) : ∃ v, faces v x y ∧ ∀ w, faces w x y → w = v := by
  have k : ∃ v, faces v x y := by
    by_cases a : 0 ≤ x ∧ 0 < y
    · exact ⟨_, north_quarter a.1 a.2⟩
    by_cases b : 0 < x ∧ y ≤ 0
    · exact ⟨_, east_quarter b.1 b.2⟩
    by_cases c : x ≤ 0 ∧ y < 0
    · exact ⟨_, south_quarter c.1 c.2⟩
    exact ⟨_, west_quarter (by omega) (by omega)⟩
  obtain ⟨v, hv⟩ := k; exact ⟨v, hv, fun w hw => faces_one hw hv⟩
/-- What the rule allows: with `sure` the nearest number, and else the number below a half step that is close. -/
def allowed (v : ℝ) (a : ℤ) (sure : Prop) : Prop := (sure → a = nearest v) ∧ (¬ sure → 0 ≤ a ∧ a < 360000 ∧ close v a)
/-- The result is allowed. Another answer that is allowed differs from it only when a half step is close. -/
theorem aspect_allowed {a x y : ℤ} {v : ℝ} (g : Vox.aspect_is a x y) (f : faces v x y) : allowed v a (Vox.aspect_sure a x y) := by
  obtain ⟨h0, h1, yes, no⟩ := aspect_right g f; exact ⟨yes, fun h => ⟨h0, h1, no h⟩⟩
theorem aspect_free {a b x y : ℤ} {v : ℝ} {sure : Prop} (g : Vox.aspect_is a x y) (f : faces v x y) (h : allowed v b sure) :
    (b = a ∧ (sure ↔ Vox.aspect_sure a x y)) ∨ ∃ m : ℤ, close v m := by
  by_cases c : ∃ m : ℤ, close v m
  · exact Or.inr c
  · push Not at c; have s := aspect_clear g f c
    have s' : sure := by by_contra k; exact c b (h.2 k).2.2
    exact Or.inl ⟨by rw [h.1 s', (aspect_right g f).2.2.1 s], iff_of_true s' s⟩
end Sites
