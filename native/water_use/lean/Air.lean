import Spec
import Mathlib.Analysis.Complex.ExponentialBounds
/-! What the whole numbers of air.ml are, with the exponential of real numbers. -/
namespace Air
open Real

/-! ## The rule, in its words -/

/-- Between 0 and 1. -/
noncomputable def clamp (x : ℝ) : ℝ := if x < 0 then 0 else if 1 < x then 1 else x

/-- Pressure of saturated vapour in Pa, for thousandths of K. -/
noncomputable def es (warm : ℝ) : ℝ :=
  let c := warm / 1000 - 273.15
  611.2 * exp (17.67 * c / (c + 243.5))

/-- Pressure of vapour in Pa. -/
noncomputable def ea (damp press : ℝ) : ℝ :=
  let q := damp / 10 ^ 8
  press * q / (0.622 + 0.378 * q)

noncomputable def light (sun : ℝ) : ℝ := max sun 0 / 1000 * 0.0864 * 0.45
noncomputable def leaf (ndvi : ℝ) : ℝ := clamp (1.24 * ndvi / 10 ^ 6 - 0.168)
noncomputable def fT (cold tlow thigh : ℝ) : ℝ := clamp ((cold / 1000 - 273.15 - tlow / 100) / (thigh / 100 - tlow / 100))
noncomputable def fV (e damp press vlow vhigh : ℝ) : ℝ := clamp ((vhigh - max (e - ea damp press) 0) / (vhigh - vlow))

/-- The growth in millionths of g C per m² and day, when saturated vapour has the pressure `s`. -/
noncomputable def Gat (s sun ndvi cold damp press e tlow thigh vlow vhigh : ℝ) : ℝ :=
  10 ^ 6 * light sun * leaf ndvi * (e / 1000) * fT cold tlow thigh * fV s damp press vlow vhigh

noncomputable def G (sun ndvi warm cold damp press e tlow thigh vlow vhigh : ℝ) : ℝ :=
  Gat (es warm) sun ndvi cold damp press e tlow thigh vlow vhigh

/-! ## Saturated vapour -/

lemma down (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ a / b ∧ (a : ℝ) / b - 1 < ((a / b : ℤ) : ℝ) := by
  have h : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ h]; exact_mod_cast Int.ediv_mul_le a hb.ne'
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h]; exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

def O : ℝ := 10 ^ 16

/-- One step of the series stays within 5 of the 16th place. -/
lemma step_near (up : Prop) [Decidable up] (b k r : ℤ) (y P : ℝ) (hk : 1 ≤ k) (hb : |b / O - y| ≤ 1 / O) (hy : 0 ≤ y ∧ y ≤ 0.3423)
    (hr : |r / O - P| ≤ 5 / O) (hP : |P| ≤ 2) :
    |(Vox.step up b k r : ℝ) / O - (1 + (if up then y else -y) / k * P)| ≤ 5 / O ∧ |1 + (if up then y else -y) / k * P| ≤ 2 := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hO : (0 : ℝ) < O := by unfold O; positivity
  obtain ⟨d1, d2⟩ := down (b * r) (k * 10000000000000000) (by positivity)
  set q := (b * r / (k * 10000000000000000) : ℤ) with hq
  have e : ((b * r : ℤ) : ℝ) / ((k * 10000000000000000 : ℤ) : ℝ) = O * ((b / O) * (r / O) / k) := by
    push_cast; unfold O; field_simp; norm_num
  rw [e] at d1 d2
  have t1 : |(b / O) * (r / O) - y * P| ≤ 3.8 / O := by
    have : (b / O) * (r / O) - y * P = (b / O) * (r / O - P) + (b / O - y) * P := by ring
    rw [this]
    have b1 : |b / O| ≤ 0.35 := by
      have := abs_le.1 hb; have : 1 / O ≤ 0.001 := by unfold O; norm_num
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    calc |(b / O) * (r / O - P) + (b / O - y) * P| ≤ |b / O| * |r / O - P| + |b / O - y| * |P| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 0.35 * (5 / O) + 1 / O * 2 := by gcongr
      _ ≤ 3.8 / O := by rw [← sub_nonneg]; ring_nf; positivity
  have t2 : |(b / O) * (r / O) / k - y / k * P| ≤ 3.8 / O := by
    have : (b / O) * (r / O) / k - y / k * P = ((b / O) * (r / O) - y * P) / k := by ring
    rw [this, abs_div, abs_of_pos (by linarith : (0 : ℝ) < k)]
    exact (div_le_self (abs_nonneg _) k1).trans t1
  have t3 : |(q : ℝ) / O - y / k * P| ≤ 5 / O := by
    have a1 : |(q : ℝ) / O - (b / O) * (r / O) / k| ≤ 1 / O := by
      have : (q : ℝ) / O - (b / O) * (r / O) / k = (q - O * ((b / O) * (r / O) / k)) / O := by field_simp
      rw [this, abs_div, abs_of_pos hO]; gcongr; rw [abs_le]; constructor <;> linarith
    calc |(q : ℝ) / O - y / k * P| ≤ |(q : ℝ) / O - (b / O) * (r / O) / k| + |(b / O) * (r / O) / k - y / k * P| := abs_sub_le _ _ _
      _ ≤ 1 / O + 3.8 / O := add_le_add a1 t2
      _ ≤ 5 / O := by rw [← sub_nonneg]; ring_nf; positivity
  have t4 : |y / k * P| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hy.1 (by linarith))]
    have : y / k ≤ 0.3423 := (div_le_self hy.1 k1).trans hy.2
    calc y / k * |P| ≤ 0.3423 * 2 := by gcongr
      _ ≤ 1 := by norm_num
  have h1 : (10000000000000000 : ℝ) / O = 1 := by unfold O; norm_num
  unfold Vox.step
  split_ifs with h
  · push_cast; rw [← hq, add_div, h1]
    constructor
    · convert t3 using 2; ring
    · rw [abs_le] at *; constructor <;> linarith
  · push_cast; rw [← hq, sub_div, h1]
    constructor
    · rw [← abs_neg]; convert t3 using 2; ring
    · have : 1 + -y / k * P = 1 - y / k * P := by ring
      rw [this]; rw [abs_le] at *; constructor <;> linarith

lemma series_near (up : Prop) [Decidable up] (b : ℤ) (y : ℝ) (hb : |b / O - y| ≤ 1 / O) (hy : 0 ≤ y ∧ y ≤ 0.3423) :
    |(Vox.series up b : ℝ) / O - exp (if up then y else -y)| ≤ 6 / O := by
  have s0 : |((10000000000000000 : ℤ) : ℝ) / O - 1| ≤ 5 / O ∧ |(1 : ℝ)| ≤ 2 := by unfold O; norm_num
  have s13 := step_near up b 13 _ y _ (by norm_num) hb hy s0.1 s0.2
  have s12 := step_near up b 12 _ y _ (by norm_num) hb hy s13.1 s13.2
  have s11 := step_near up b 11 _ y _ (by norm_num) hb hy s12.1 s12.2
  have s10 := step_near up b 10 _ y _ (by norm_num) hb hy s11.1 s11.2
  have s9 := step_near up b 9 _ y _ (by norm_num) hb hy s10.1 s10.2
  have s8 := step_near up b 8 _ y _ (by norm_num) hb hy s9.1 s9.2
  have s7 := step_near up b 7 _ y _ (by norm_num) hb hy s8.1 s8.2
  have s6 := step_near up b 6 _ y _ (by norm_num) hb hy s7.1 s7.2
  have s5 := step_near up b 5 _ y _ (by norm_num) hb hy s6.1 s6.2
  have s4 := step_near up b 4 _ y _ (by norm_num) hb hy s5.1 s5.2
  have s3 := step_near up b 3 _ y _ (by norm_num) hb hy s4.1 s4.2
  have s2 := step_near up b 2 _ y _ (by norm_num) hb hy s3.1 s3.2
  have s1 := (step_near up b 1 _ y _ (by norm_num) hb hy s2.1 s2.2).1
  set x : ℝ := if up then y else -y with hx
  have ax : |x| ≤ 0.3423 := by rw [hx]; split_ifs <;> simp only [abs_neg, abs_of_nonneg hy.1] <;> exact hy.2
  have e := Real.exp_bound (x := x) (ax.trans (by norm_num)) (n := 14) (by norm_num)
  have small : |x| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) : ℝ) ≤ 1 / O := by
    calc |x| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) : ℝ)
        ≤ 0.3423 ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) : ℝ) := by gcongr
      _ ≤ 1 / O := by unfold O; norm_num [Nat.factorial]
  have same : ∑ m ∈ Finset.range 14, x ^ m / (m.factorial : ℝ) = 1 + x / (1:ℤ) * (1 + x / (2:ℤ) * (1 + x / (3:ℤ) * (1 + x / (4:ℤ) * (1 + x / (5:ℤ) * (1 + x / (6:ℤ) *
      (1 + x / (7:ℤ) * (1 + x / (8:ℤ) * (1 + x / (9:ℤ) * (1 + x / (10:ℤ) * (1 + x / (11:ℤ) * (1 + x / (12:ℤ) * (1 + x / (13:ℤ) * 1)))))))))))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [same] at e
  rw [abs_sub_comm] at e
  unfold Vox.series Vox.later_steps
  calc _ ≤ _ + _ := abs_sub_le _ _ _
    _ ≤ 5 / O + 1 / O := add_le_add s1 (e.trans small)
    _ = 6 / O := by ring

lemma squared_near (r : ℤ) (E a m : ℝ) (h : |r / O - E| ≤ a / O) (h0 : 0 ≤ E) (hm : E ≤ m) (ha : a ≤ 1000) (hm1 : 1 ≤ m) :
    |(Vox.squared r : ℝ) / O - E * E| ≤ (a * (2 * m + 0.01) + 1) / O := by
  have hO : (0 : ℝ) < O := by unfold O; positivity
  have h' : a / O ≤ 0.01 := by rw [div_le_iff₀ hO]; unfold O; linarith
  obtain ⟨d1, d2⟩ := down (r * r) 10000000000000000 (by norm_num)
  have e : ((r * r : ℤ) : ℝ) / ((10000000000000000 : ℤ) : ℝ) = O * ((r / O) * (r / O)) := by push_cast; unfold O; field_simp; norm_num
  rw [e] at d1 d2
  unfold Vox.squared
  set q := (r * r / 10000000000000000 : ℤ)
  have a0 : 0 ≤ a / O := (abs_nonneg _).trans h
  have t1 : |(q : ℝ) / O - (r / O) * (r / O)| ≤ 1 / O := by
    have : (q : ℝ) / O - (r / O) * (r / O) = (q - O * ((r / O) * (r / O))) / O := by field_simp
    rw [this, abs_div, abs_of_pos hO]; gcongr; rw [abs_le]; constructor <;> linarith
  have t2 : |(r / O) * (r / O) - E * E| ≤ a / O * (2 * m + 0.01) := by
    have : (r / O) * (r / O) - E * E = (r / O - E) * (r / O - E + 2 * E) := by ring
    rw [this, abs_mul]
    have : |r / O - E + 2 * E| ≤ 2 * m + 0.01 := by rw [abs_le] at *; constructor <;> linarith
    gcongr
  calc |(q : ℝ) / O - E * E| ≤ |(q : ℝ) / O - (r / O) * (r / O)| + |(r / O) * (r / O) - E * E| := abs_sub_le _ _ _
    _ ≤ 1 / O + a / O * (2 * m + 0.01) := add_le_add t1 t2
    _ = _ := by ring

/-- The number of air.ml is within 2 billionths of a Pa of the pressure of saturated vapour. -/
theorem saturation_near (w : ℤ) (h1 : 180000 ≤ w) (h2 : w ≤ 340000) :
    |(Vox.saturation w : ℝ) - 10 ^ 9 * es w| ≤ 2 := by
  have w1 : (180000 : ℝ) ≤ w := by exact_mod_cast h1
  have w2 : (w : ℝ) ≤ 340000 := by exact_mod_cast h2
  have hO : (0 : ℝ) < O := by unfold O; positivity
  set up : Prop := 273150 ≤ w with hup
  have dpos : (0 : ℝ) < w - 29650 := by linarith
  set a : ℝ := (Vox.away w : ℝ) with ha
  have away : a = if up then (w : ℝ) - 273150 else 273150 - w := by
    rw [ha]; unfold Vox.away
    by_cases h : up
    · have : ¬ w < 273150 := not_lt.2 h
      simp [h, this]
    · have : w < 273150 := not_le.1 h
      simp [h, this]
  set y : ℝ := 1767 * a / (3200 * (w - 29650)) with hy
  have a0 : 0 ≤ a := by
    rw [away]; split_ifs with h
    · have : (273150 : ℝ) ≤ w := by exact_mod_cast h
      linarith
    · have : (w : ℝ) < 273150 := by exact_mod_cast (not_le.1 h)
      linarith
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y ≤ 0.3423 := by
    rw [hy, div_le_iff₀ (by positivity), away]; split_ifs <;> linarith
  have y2 : up → y ≤ 0.125 := by
    intro h; rw [hy, div_le_iff₀ (by positivity), away, if_pos h]; linarith
  have near : |(Vox.part w : ℝ) / O - y| ≤ 1 / O := by
    obtain ⟨d1, d2⟩ := down (1767 * Vox.away w * 10000000000000000) (3200 * (w - 29650)) (by omega)
    have e : ((1767 * Vox.away w * 10000000000000000 : ℤ) : ℝ) / ((3200 * (w - 29650) : ℤ) : ℝ) = O * y := by
      push_cast; rw [← ha, hy]; unfold O; field_simp; norm_num
    rw [e] at d1 d2; unfold Vox.part
    set q := (1767 * Vox.away w * 10000000000000000 / (3200 * (w - 29650)) : ℤ)
    have : (q : ℝ) / O - y = (q - O * y) / O := by field_simp
    rw [this, abs_div, abs_of_pos hO]; gcongr; rw [abs_le]; constructor <;> linarith
  have s := series_near up (Vox.part w) y near ⟨y0, y1⟩
  set x : ℝ := if up then y else -y with hx
  have x1 : x ≤ 0.125 := by rw [hx]; split_ifs with h; exacts [y2 h, by linarith]
  have x32 : 32 * x = 17.67 * (w / 1000 - 273.15) / (w / 1000 - 273.15 + 243.5) := by
    have : (w : ℝ) / 1000 - 273.15 + 243.5 = (w - 29650) / 1000 := by ring
    rw [this, hx, hy, away]; split_ifs <;> field_simp <;> ring
  set E := exp x with hE
  have E0 : 0 < E := exp_pos _
  have E8 : E ^ 8 ≤ 2.7183 := by
    rw [hE, ← Real.exp_nat_mul]
    calc exp ((8 : ℕ) * x) ≤ exp 1 := by apply Real.exp_le_exp.2; push_cast; linarith
      _ ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
  have E1 : E ≤ 1.1332 := by
    by_contra h; rw [not_le] at h
    have : (1.1332 : ℝ) ^ 8 ≤ E ^ 8 := by gcongr
    norm_num at this; linarith
  have E2 : E * E ≤ 1.2842 := by nlinarith
  have E4 : E * E * (E * E) ≤ 1.6492 := by nlinarith [mul_pos E0 E0]
  have E8' : E * E * (E * E) * (E * E * (E * E)) ≤ 2.7183 := by calc _ = E ^ 8 := by ring
    _ ≤ _ := E8
  have E16 : E * E * (E * E) * (E * E * (E * E)) * (E * E * (E * E) * (E * E * (E * E))) ≤ 7.39 := by
    have : 0 < E * E * (E * E) * (E * E * (E * E)) := by positivity
    nlinarith
  have q1 := squared_near _ E 6 1.1332 s E0.le E1 (by norm_num) (by norm_num)
  have q2 := squared_near _ _ _ 1.2842 q1 (by positivity) E2 (by norm_num) (by norm_num)
  have q3 := squared_near _ _ _ 1.6492 q2 (by positivity) E4 (by norm_num) (by norm_num)
  have q4 := squared_near _ _ _ 2.7183 q3 (by positivity) E8' (by norm_num) (by norm_num)
  have q5 := squared_near _ _ _ 7.39 q4 (by positivity) E16 (by norm_num) (by norm_num)
  have full : exp (17.67 * (w / 1000 - 273.15) / (w / 1000 - 273.15 + 243.5))
      = E * E * (E * E) * (E * E * (E * E)) * (E * E * (E * E) * (E * E * (E * E))) * (E * E * (E * E) * (E * E * (E * E)) * (E * E * (E * E) * (E * E * (E * E)))) := by
    rw [← x32, hE]; have := Real.exp_nat_mul x 32; push_cast at this; rw [this]; ring
  unfold es Vox.saturation Vox.power; simp only []; rw [full]
  set F := E * E * (E * E) * (E * E * (E * E)) * (E * E * (E * E) * (E * E * (E * E))) * (E * E * (E * E) * (E * E * (E * E)) * (E * E * (E * E) * (E * E * (E * E))))
  set r := Vox.squared (Vox.squared (Vox.squared (Vox.squared (Vox.squared (Vox.series up (Vox.part w))))))
  obtain ⟨d1, d2⟩ := down (6112 * r) 100000000 (by norm_num)
  set q := (6112 * r / 100000000 : ℤ)
  have big : |(r : ℝ) / O - F| ≤ 16000 / O := q5.trans (by gcongr; norm_num)
  have big' : |(r : ℝ) - O * F| ≤ 16000 := by
    have : (r : ℝ) / O - F = (r - O * F) / O := by field_simp
    rw [this, abs_div, abs_of_pos hO] at big
    exact (div_le_div_iff_of_pos_right hO).1 big
  unfold O at big'
  push_cast at d1 d2
  rw [abs_le] at *
  constructor <;> linarith [big'.1, big'.2]

/-! ## The growth -/

lemma clamp_same (x top : ℤ) (z : ℝ) (h : 0 < top) (hx : (x : ℝ) = z * top) : (Vox.clamp x top : ℝ) = clamp z * top := by
  have t : (0 : ℝ) < top := by exact_mod_cast h
  unfold Vox.clamp clamp
  have a : x < 0 ↔ z < 0 := by
    rw [← @Int.cast_lt ℝ, hx, Int.cast_zero]; constructor
    · intro h; by_contra k; rw [not_lt] at k; linarith [mul_nonneg k t.le]
    · intro h; exact mul_neg_of_neg_of_pos h t
  have b : top < x ↔ 1 < z := by
    rw [← @Int.cast_lt ℝ, hx]; constructor
    · intro h; by_contra k; rw [not_lt] at k; nlinarith
    · intro h; nlinarith
  simp only [a, b]
  split_ifs <;> simp [hx]

lemma clamp_mono {x y : ℝ} (h : x ≤ y) : clamp x ≤ clamp y := by
  unfold clamp; split_ifs <;> linarith

lemma clamp_nonneg (x : ℝ) : 0 ≤ clamp x := by unfold clamp; split_ifs <;> linarith

/-- What the arguments have to be: the ranges of the rule, and limits in order. -/
structure Inside (warm damp e tlow thigh vlow vhigh : ℤ) : Prop where
  warm_low : 180000 ≤ warm
  warm_high : warm ≤ 340000
  damp : 0 ≤ damp
  e : 0 ≤ e
  cold : tlow < thigh
  dry : vlow < vhigh

variable {sun ndvi warm cold damp press e tlow thigh vlow vhigh : ℤ}

lemma moist_pos (h : 0 ≤ damp) : (0 : ℝ) < Vox.moist damp := by
  have : (0 : ℝ) ≤ damp := by exact_mod_cast h
  unfold Vox.moist; push_cast; linarith

lemma below_pos (h : Inside warm damp e tlow thigh vlow vhigh) : (0 : ℝ) < Vox.below damp tlow thigh vlow vhigh := by
  have := moist_pos h.damp
  have c : (0 : ℝ) < thigh - tlow := by have := h.cold; rify at this; linarith
  have d : (0 : ℝ) < vhigh - vlow := by have := h.dry; rify at this; linarith
  unfold Vox.below; push_cast; positivity

/-- The two whole numbers are the growth as a fraction, for vapour of `t` billionths of a Pa. -/
lemma fraction (h : Inside warm damp e tlow thigh vlow vhigh) (t : ℤ) :
    (Vox.above t sun ndvi cold damp press e tlow thigh vlow vhigh : ℝ)
      = Gat (t / 10 ^ 9) sun ndvi cold damp press e tlow thigh vlow vhigh * Vox.below damp tlow thigh vlow vhigh := by
  have m := moist_pos h.damp
  have c : (0 : ℝ) < thigh - tlow := by have := h.cold; rify at this; linarith
  have d : (0 : ℝ) < vhigh - vlow := by have := h.dry; rify at this; linarith
  have m' : 0 < Vox.moist damp := by exact_mod_cast m
  have f1 : (Vox.light sun e : ℝ) = 10 ^ 6 * light sun * (e / 1000) * 100000 := by
    unfold Vox.light light; split_ifs with k
    · have : (sun : ℝ) < 0 := by exact_mod_cast k
      rw [max_eq_right this.le]; simp
    · have : (0 : ℝ) ≤ sun := by exact_mod_cast not_lt.1 k
      rw [max_eq_left this]; push_cast; ring
  have f2 : (Vox.leaf ndvi : ℝ) = leaf ndvi * 25000000 := by
    unfold Vox.leaf leaf
    have := clamp_same (31 * ndvi - 4200000) 25000000 (1.24 * ndvi / 10 ^ 6 - 0.168) (by norm_num) (by push_cast; ring)
    rw [this]; norm_num
  have f3 : (Vox.mild cold tlow thigh : ℝ) = fT cold tlow thigh * (10 * (thigh - tlow)) := by
    unfold Vox.mild fT
    have := clamp_same (cold - 273150 - 10 * tlow) (10 * (thigh - tlow)) ((cold / 1000 - 273.15 - tlow / 100) / (thigh / 100 - tlow / 100))
      (by have := h.cold; omega) (by
        have : (thigh : ℝ) / 100 - tlow / 100 = (thigh - tlow) / 100 := by ring
        rw [this]; push_cast; field_simp; ring)
    rw [this]; push_cast; ring
  have f4 : (Vox.damp_air t damp press vlow vhigh : ℝ)
      = fV (t / 10 ^ 9) damp press vlow vhigh * ((vhigh - vlow) * 1000000000 * Vox.moist damp) := by
    unfold Vox.damp_air fV; simp only []
    have v : ((if t * Vox.moist damp - 1000000000000 * press * damp < 0 then 0 else t * Vox.moist damp - 1000000000000 * press * damp : ℤ) : ℝ)
        = max ((t : ℝ) / 10 ^ 9 - ea damp press) 0 * (10 ^ 9 * Vox.moist damp) := by
      have k : ((t * Vox.moist damp - 1000000000000 * press * damp : ℤ) : ℝ) = ((t : ℝ) / 10 ^ 9 - ea damp press) * (10 ^ 9 * Vox.moist damp) := by
        have : (0.622 : ℝ) + 0.378 * (damp / 10 ^ 8) = Vox.moist damp / 10 ^ 11 := by unfold Vox.moist; push_cast; ring
        unfold ea; simp only []; rw [this]; push_cast; field_simp; ring
      have p : (0 : ℝ) < 10 ^ 9 * Vox.moist damp := by positivity
      split_ifs with q
      · have q' : ((t * Vox.moist damp - 1000000000000 * press * damp : ℤ) : ℝ) < 0 := by exact_mod_cast q
        rw [k] at q'
        have : (t : ℝ) / 10 ^ 9 - ea damp press ≤ 0 := by by_contra r; rw [not_le] at r; linarith [mul_pos r p]
        rw [max_eq_right this]; simp
      · have q' : (0 : ℝ) ≤ ((t * Vox.moist damp - 1000000000000 * press * damp : ℤ) : ℝ) := by exact_mod_cast not_lt.1 q
        rw [k] at q'
        have : 0 ≤ (t : ℝ) / 10 ^ 9 - ea damp press := by by_contra r; rw [not_le] at r; linarith [mul_neg_of_neg_of_pos r p]
        rw [max_eq_left this, k]
    have := clamp_same (vhigh * 1000000000 * Vox.moist damp
        - (if t * Vox.moist damp - 1000000000000 * press * damp < 0 then 0 else t * Vox.moist damp - 1000000000000 * press * damp))
      ((vhigh - vlow) * 1000000000 * Vox.moist damp) ((vhigh - max ((t : ℝ) / 10 ^ 9 - ea damp press) 0) / (vhigh - vlow))
      (by have : 0 < vhigh - vlow := by have := h.dry; omega
          positivity)
      (by rw [Int.cast_sub, v]; push_cast; field_simp; ring)
    rw [this]; push_cast; ring
  unfold Vox.above Vox.below Gat; push_cast; rw [f1, f2, f3, f4]; ring

lemma light_nonneg (s : ℝ) : 0 ≤ light s := by unfold light; have := le_max_right s 0; positivity

/-- Air that could hold more vapour gives less growth. -/
lemma falls (h : Inside warm damp e tlow thigh vlow vhigh) {s r : ℝ} (hs : s ≤ r) :
    Gat r sun ndvi cold damp press e tlow thigh vlow vhigh ≤ Gat s sun ndvi cold damp press e tlow thigh vlow vhigh := by
  have d : (0 : ℝ) < vhigh - vlow := by have := h.dry; rify at this; linarith
  have e0 : (0 : ℝ) ≤ e := by exact_mod_cast h.e
  have k : fV r damp press vlow vhigh ≤ fV s damp press vlow vhigh := by
    unfold fV; apply clamp_mono; gcongr
  unfold Gat
  have := light_nonneg sun; have := clamp_nonneg (1.24 * ndvi / 10 ^ 6 - 0.168)
  have := clamp_nonneg ((cold / 1000 - 273.15 - tlow / 100 : ℝ) / (thigh / 100 - tlow / 100))
  have : 0 ≤ leaf ndvi := by assumption
  have : 0 ≤ fT cold tlow thigh := by assumption
  gcongr

/-- [close] is what the rule asks for: within 1 of the growth with the exponential of real numbers. -/
theorem close_is_right (h : Inside warm damp e tlow thigh vlow vhigh) (g : ℤ)
    (k : Vox.close sun ndvi warm cold damp press e tlow thigh vlow vhigh g) :
    |(g : ℝ) - G sun ndvi warm cold damp press e tlow thigh vlow vhigh| ≤ 1 ∧
    (G sun ndvi warm cold damp press e tlow thigh vlow vhigh = 0 → g = 0) := by
  obtain ⟨⟨-, -⟩, k1, k2, k3⟩ := k
  have b := below_pos h
  have n := saturation_near warm h.warm_low h.warm_high
  rw [abs_le] at n
  have low : ((Vox.saturation warm - 2 : ℤ) : ℝ) / 10 ^ 9 ≤ es warm := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith [n.1]
  have high : es warm ≤ ((Vox.saturation warm + 2 : ℤ) : ℝ) / 10 ^ 9 := by
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith [n.2]
  have k1' := (Int.cast_le (R := ℝ)).2 k1
  have k2' := (Int.cast_le (R := ℝ)).2 k2
  rw [Int.cast_mul, fraction h] at k1' k2'
  have u1 := le_of_mul_le_mul_right k1' b
  have u2 := le_of_mul_le_mul_right k2' b
  have g1 := falls (sun := sun) (ndvi := ndvi) (cold := cold) (press := press) h low
  have g2 := falls (sun := sun) (ndvi := ndvi) (cold := cold) (press := press) h high
  push_cast at u1 u2 g1 g2
  unfold G
  constructor
  · rw [abs_le]; constructor <;> linarith
  · intro z
    rcases k3 with k3 | k3
    · have := (Int.cast_lt (R := ℝ)).2 k3
      rw [fraction h] at this; push_cast at this
      have := pos_of_mul_pos_left this b.le
      linarith
    · exact k3

end Air
