import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Defs

/-! # The distances of ../number_spec.ml, in `Vox`, are those between points of the plane -/
open Real
namespace Near

/-- The point `x`, `y` lies on the side from `ax`, `ay` to `bx`, `by_`. -/
def On (ax ay bx by_ x y : ℝ) : Prop := ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = ax + s * (bx - ax) ∧ y = ay + s * (by_ - ay)
/-- The square of the distance between two points. -/
def gap (px py qx qy : ℝ) : ℝ := (px - qx) ^ 2 + (py - qy) ^ 2

theorem On.swap {ax ay bx by_ x y : ℝ} (h : On ax ay bx by_ x y) : On bx by_ ax ay x y := by
  obtain ⟨s, h0, h1, e, f⟩ := h
  exact ⟨1 - s, by linarith, by linarith, by rw [e]; ring, by rw [f]; ring⟩
theorem gap_swap (px py qx qy : ℝ) : gap px py qx qy = gap qx qy px py := by unfold gap; ring

/-! ## A point and a side -/

theorem off_pos (px py ax ay bx by_ : ℤ) : 0 < Vox.off_below px py ax ay bx by_ := by
  unfold Vox.off_below; dsimp only
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2; linarith

/-- The distance is reached at a point of the side. -/
theorem off_reached (px py ax ay bx by_ : ℤ) :
    ∃ x y : ℝ, On ax ay bx by_ x y ∧ gap px py x y = (Vox.off_above px py ax ay bx by_ : ℝ) / Vox.off_below px py ax ay bx by_ := by
  unfold Vox.off_above Vox.off_below; dsimp only
  split_ifs with h1 h2
  · refine ⟨ax, ay, ⟨0, le_rfl, by norm_num, by ring, by ring⟩, ?_⟩
    unfold gap Vox.square; push_cast; ring
  · refine ⟨bx, by_, ⟨1, by norm_num, le_rfl, by ring, by ring⟩, ?_⟩
    unfold gap Vox.square; push_cast; ring
  · push Not at h1 h2
    have g1 : (0:ℝ) < Vox.along px py ax ay bx by_ := by exact_mod_cast h1
    have g2 : (Vox.along px py ax ay bx by_ : ℝ) < Vox.square (bx - ax) (by_ - ay) := by exact_mod_cast h2
    have L : (0:ℝ) < Vox.square (bx - ax) (by_ - ay) := by linarith
    refine ⟨_, _, ⟨(Vox.along px py ax ay bx by_ : ℝ) / Vox.square (bx - ax) (by_ - ay), by positivity, by rw [div_le_one L]; exact g2.le, rfl, rfl⟩, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Vox.square (bx - ax) (by_ - ay) : ℝ) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (Vox.along px py ax ay bx by_ : ℝ) := ⟨_, rfl⟩
    rw [← hm, ← hv]; rw [← hm] at L
    have T : ((Vox.turn px py ax ay bx by_ * Vox.turn px py ax ay bx by_ : ℤ) : ℝ) = (((px:ℝ) - ax) ^ 2 + (py - ay) ^ 2) * m - v ^ 2 := by
      rw [hm, hv]; unfold Vox.turn Vox.along Vox.square; push_cast; ring
    have R : gap px py (ax + v / m * (bx - ax)) (ay + v / m * (by_ - ay)) = ((px:ℝ) - ax) ^ 2 + (py - ay) ^ 2 - 2 * (v / m) * v + (v / m) ^ 2 * m := by
      have e1 : v = (px - ax) * (bx - ax) + (py - ay) * (by_ - ay) := by rw [hv]; unfold Vox.along; push_cast; ring
      have e2 : m = (bx - ax) * (bx - ax) + (by_ - ay) * (by_ - ay) := by rw [hm]; unfold Vox.square; push_cast; ring
      unfold gap; linear_combination (2 * (v / m)) * e1 - (v / m) ^ 2 * e2
    rw [R, T]; field_simp; ring

/-- No point of the side is nearer. -/
theorem off_least (px py ax ay bx by_ : ℤ) {x y : ℝ} (h : On ax ay bx by_ x y) :
    (Vox.off_above px py ax ay bx by_ : ℝ) / Vox.off_below px py ax ay bx by_ ≤ gap px py x y := by
  obtain ⟨s, h0, h1, e, f⟩ := h
  have R : gap px py x y = ((px:ℝ) - ax) ^ 2 + (py - ay) ^ 2 - 2 * s * (Vox.along px py ax ay bx by_ : ℝ) + s ^ 2 * (Vox.square (bx - ax) (by_ - ay) : ℝ) := by
    rw [e, f]; unfold gap Vox.along Vox.square; push_cast; ring
  have L : (0:ℝ) ≤ Vox.square (bx - ax) (by_ - ay) := by unfold Vox.square; push_cast; nlinarith [sq_nonneg ((bx:ℝ) - ax), sq_nonneg ((by_:ℝ) - ay)]
  unfold Vox.off_above Vox.off_below; dsimp only
  split_ifs with c1 c2
  · have g : (Vox.along px py ax ay bx by_ : ℝ) ≤ 0 := by exact_mod_cast c1
    rw [R]; unfold Vox.square at L ⊢; push_cast at L ⊢
    have := mul_nonneg h0 (neg_nonneg.2 g); have := mul_nonneg (sq_nonneg s) L
    linarith
  · have g : (Vox.square (bx - ax) (by_ - ay) : ℝ) ≤ Vox.along px py ax ay bx by_ := by exact_mod_cast c2
    have B : ((Vox.square (px - bx) (py - by_) : ℤ) : ℝ) = ((px:ℝ) - ax) ^ 2 + (py - ay) ^ 2 - 2 * (Vox.along px py ax ay bx by_ : ℝ) + (Vox.square (bx - ax) (by_ - ay) : ℝ) := by
      unfold Vox.along Vox.square; push_cast; ring
    rw [R, B]; push_cast; rw [div_one]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 g), mul_nonneg (sq_nonneg (1 - s)) L]
  · push Not at c1 c2
    have g1 : (0:ℝ) < Vox.along px py ax ay bx by_ := by exact_mod_cast c1
    have g2 : (Vox.along px py ax ay bx by_ : ℝ) < Vox.square (bx - ax) (by_ - ay) := by exact_mod_cast c2
    have L1 : (0:ℝ) < Vox.square (bx - ax) (by_ - ay) := by linarith
    have T : ((Vox.turn px py ax ay bx by_ * Vox.turn px py ax ay bx by_ : ℤ) : ℝ)
        = (((px:ℝ) - ax) ^ 2 + (py - ay) ^ 2) * (Vox.square (bx - ax) (by_ - ay) : ℝ) - (Vox.along px py ax ay bx by_ : ℝ) ^ 2 := by
      unfold Vox.turn Vox.along Vox.square; push_cast; ring
    rw [R, div_le_iff₀ L1, T]
    nlinarith [sq_nonneg (s * (Vox.square (bx - ax) (by_ - ay) : ℝ) - Vox.along px py ax ay bx by_)]

theorem off_nonneg (px py ax ay bx by_ : ℤ) : (0:ℝ) ≤ (Vox.off_above px py ax ay bx by_ : ℝ) / Vox.off_below px py ax ay bx by_ := by
  obtain ⟨x, y, _, g⟩ := off_reached px py ax ay bx by_
  rw [← g]; unfold gap; positivity

/-- `on_side` says that the point is one of the side. -/
theorem on_side_iff (px py ax ay bx by_ : ℤ) : Vox.on_side px py ax ay bx by_ ↔ On ax ay bx by_ px py := by
  have mid {a v b : ℤ} {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (e : (v:ℝ) = a + s * (b - a)) : Vox.between a v b := by
    unfold Vox.between
    rcases le_total a b with k | k
    · have k' : (a:ℝ) ≤ b := by exact_mod_cast k
      left; constructor
      · have : (a:ℝ) ≤ v := by nlinarith [mul_nonneg s0 (sub_nonneg.2 k')]
        exact_mod_cast this
      · have : (v:ℝ) ≤ b := by nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 k')]
        exact_mod_cast this
    · have k' : (b:ℝ) ≤ a := by exact_mod_cast k
      right; constructor
      · have : (b:ℝ) ≤ v := by nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 k')]
        exact_mod_cast this
      · have : (v:ℝ) ≤ a := by nlinarith [mul_nonneg s0 (sub_nonneg.2 k')]
        exact_mod_cast this
  have share {a v b : ℤ} (h : Vox.between a v b) (k : a ≠ b) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (v:ℝ) = a + s * (b - a) := by
    have k' : (b:ℝ) - a ≠ 0 := fun z => k (by exact_mod_cast (sub_eq_zero.1 z).symm)
    refine ⟨((v:ℝ) - a) / (b - a), ?_, ?_, by field_simp; ring⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (a:ℝ) ≤ v := by exact_mod_cast h1
        have h2' : (v:ℝ) ≤ b := by exact_mod_cast h2
        exact div_nonneg (by linarith) (by linarith)
      · have h1' : (b:ℝ) ≤ v := by exact_mod_cast h1
        have h2' : (v:ℝ) ≤ a := by exact_mod_cast h2
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (a:ℝ) ≤ v := by exact_mod_cast h1
        have h2' : (v:ℝ) ≤ b := by exact_mod_cast h2
        have : (0:ℝ) < b - a := lt_of_le_of_ne (by linarith) (Ne.symm k')
        rw [div_le_one this]; linarith
      · have h1' : (b:ℝ) ≤ v := by exact_mod_cast h1
        have h2' : (v:ℝ) ≤ a := by exact_mod_cast h2
        have : (b:ℝ) - a < 0 := lt_of_le_of_ne (by linarith) k'
        rw [div_le_one_of_neg this]; linarith
  constructor
  · rintro ⟨⟨t, bx'⟩, by'⟩
    have t' : ((bx:ℝ) - ax) * (py - ay) = (by_ - ay) * (px - ax) := by unfold Vox.turn at t; have := sub_eq_zero.1 t; exact_mod_cast this
    by_cases k : ax = bx
    · have ex : (px:ℝ) = ax := by
        have : px = ax := by unfold Vox.between at bx'; omega
        exact_mod_cast this
      by_cases l : ay = by_
      · have ey : (py:ℝ) = ay := by
          have : py = ay := by unfold Vox.between at by'; omega
          exact_mod_cast this
        exact ⟨0, le_rfl, by norm_num, by rw [ex]; ring, by rw [ey]; ring⟩
      · obtain ⟨s, s0, s1, e⟩ := share by' l
        exact ⟨s, s0, s1, by rw [ex, k]; ring, e⟩
    · obtain ⟨s, s0, s1, e⟩ := share bx' k
      refine ⟨s, s0, s1, e, ?_⟩
      have k' : (bx:ℝ) - ax ≠ 0 := fun z => k (by exact_mod_cast (sub_eq_zero.1 z).symm)
      have : ((bx:ℝ) - ax) * (py - ay) = (bx - ax) * (s * (by_ - ay)) := by rw [t', e]; ring
      have := mul_left_cancel₀ k' this
      linarith
  · rintro ⟨s, s0, s1, e, f⟩
    refine ⟨⟨?_, mid s0 s1 e⟩, mid s0 s1 f⟩
    have : ((Vox.turn px py ax ay bx by_ : ℤ) : ℝ) = 0 := by unfold Vox.turn; push_cast; rw [e, f]; ring
    exact_mod_cast this

/-- `ray_meets` says that exactly one end is strictly north of the point, and that the side has a point strictly east of it. -/
theorem ray_meets_iff (px py ax ay bx by_ : ℤ) :
    Vox.ray_meets px py ax ay bx by_ ↔ (¬ (py < ay ↔ py < by_)) ∧ ∃ x : ℝ, On ax ay bx by_ x py ∧ (px:ℝ) < x := by
  have T : ((Vox.turn px py ax ay bx by_ : ℤ) : ℝ) = (bx - ax) * (py - ay) - (by_ - ay) * (px - ax) := by unfold Vox.turn; push_cast; ring
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · refine ⟨by omega, ?_⟩
      have a1 : (py:ℝ) < by_ := by exact_mod_cast h1
      have a2 : (ay:ℝ) ≤ py := by exact_mod_cast h2
      have a3 : (0:ℝ) < (bx - ax) * (py - ay) - (by_ - ay) * (px - ax) := by rw [← T]; exact_mod_cast h3
      have D : (0:ℝ) < by_ - ay := by linarith
      refine ⟨_, ⟨((py:ℝ) - ay) / (by_ - ay), div_nonneg (by linarith) D.le, by rw [div_le_one D]; linarith, rfl, by field_simp; ring⟩, ?_⟩
      have : (px:ℝ) - ax < (py - ay) / (by_ - ay) * (bx - ax) := by rw [div_mul_eq_mul_div, lt_div_iff₀ D]; linarith
      linarith
    · refine ⟨by omega, ?_⟩
      have a1 : (py:ℝ) < ay := by exact_mod_cast h1
      have a2 : (by_:ℝ) ≤ py := by exact_mod_cast h2
      have a3 : ((bx:ℝ) - ax) * (py - ay) - (by_ - ay) * (px - ax) < 0 := by rw [← T]; exact_mod_cast h3
      have D : (0:ℝ) < ay - by_ := by linarith
      refine ⟨_, ⟨((ay:ℝ) - py) / (ay - by_), div_nonneg (by linarith) D.le, by rw [div_le_one D]; linarith, rfl, by field_simp; ring⟩, ?_⟩
      have : (px:ℝ) - ax < (ay - py) / (ay - by_) * (bx - ax) := by rw [div_mul_eq_mul_div, lt_div_iff₀ D]; linarith
      linarith
  · rintro ⟨h, x, ⟨s, s0, s1, e, f⟩, g⟩
    have key : ((Vox.turn px py ax ay bx by_ : ℤ) : ℝ) = (by_ - ay) * (x - px) := by rw [T, e]; rw [f]; ring
    unfold Vox.ray_meets
    by_cases k : py < by_
    · have k2 : ay ≤ py := by omega
      left; refine ⟨⟨k, k2⟩, ?_⟩
      have a : (ay:ℝ) < by_ := by exact_mod_cast (by omega : ay < by_)
      have : (0:ℝ) < Vox.turn px py ax ay bx by_ := by rw [key]; exact mul_pos (by linarith) (by linarith)
      exact_mod_cast this
    · have k2 : py < ay := by omega
      right; refine ⟨⟨k2, by omega⟩, ?_⟩
      have a : (by_:ℝ) < ay := by exact_mod_cast (by omega : by_ < ay)
      have : ((Vox.turn px py ax ay bx by_ : ℤ) : ℝ) < 0 := by rw [key]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      exact_mod_cast this

/-- A fraction compared with another one, and with the limit. -/
theorem closer_iff {n d m c : ℤ} (hd : 0 < d) (hc : 0 < c) : Vox.closer n d m c ↔ (n:ℝ) / d < m / c := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have c0 : (0:ℝ) < c := by exact_mod_cast hc
  rw [div_lt_div_iff₀ d0 c0]; unfold Vox.closer; exact_mod_cast Iff.rfl
theorem within_iff {l u n d : ℤ} (hl : 0 ≤ l) (hu : 0 < u) (hd : 0 < d) : Vox.within l u n d ↔ √((n:ℝ) / d) / u ≤ 1000 * l := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have u0 : (0:ℝ) < u := by exact_mod_cast hu
  have l0 : (0:ℝ) ≤ l := by exact_mod_cast hl
  rw [div_le_iff₀ u0, sqrt_le_left (by positivity), div_le_iff₀ d0]; unfold Vox.within
  constructor
  · intro h
    have h' : (n:ℝ) ≤ 1000 * l * u * (1000 * l * u) * d := by exact_mod_cast h
    rw [sq]; exact h'
  · intro h; rw [sq] at h; exact_mod_cast h

/-! ## Two sides -/

/-- Sides that cross have a point in common. -/
theorem crossing_meets {ax ay bx by_ cx cy dx dy : ℤ} (h : Vox.crossing ax ay bx by_ cx cy dx dy) :
    ∃ x y : ℝ, On ax ay bx by_ x y ∧ On cx cy dx dy x y := by
  obtain ⟨h1, h2⟩ := h
  have key : ∀ {p q : ℤ}, Vox.opposite p q → (q:ℝ) - p ≠ 0 ∧ 0 ≤ -(p:ℝ) / (q - p) ∧ -(p:ℝ) / (q - p) ≤ 1 := by
    intro p q k
    rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have a : (p:ℝ) < 0 := by exact_mod_cast k1
      have b : (0:ℝ) < q := by exact_mod_cast k2
      exact ⟨by linarith, div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
    · have a : (q:ℝ) < 0 := by exact_mod_cast k1
      have b : (0:ℝ) < p := by exact_mod_cast k2
      refine ⟨by linarith, div_nonneg_of_nonpos (by linarith) (by linarith), by rw [div_le_one_of_neg (by linarith)]; linarith⟩
  obtain ⟨d1, u1, v1⟩ := key h1; obtain ⟨d2, u2, v2⟩ := key h2
  refine ⟨_, _, ⟨_, u1, v1, rfl, rfl⟩, ⟨_, u2, v2, ?_, ?_⟩⟩ <;>
  · unfold Vox.turn at *; push_cast at *; field_simp; ring

/-- A way from `s`, `t` in the square to a place with `s0 ≤ 0` leaves the square through one of three sides. -/
theorem walk {s t s0 t0 : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (h0 : s0 ≤ 0) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ s + l * (s0 - s) ∧ s + l * (s0 - s) ≤ 1 ∧ 0 ≤ t + l * (t0 - t) ∧ t + l * (t0 - t) ≤ 1 ∧
      (s + l * (s0 - s) = 0 ∨ t + l * (t0 - t) = 0 ∨ t + l * (t0 - t) = 1) := by
  by_cases z : s = 0
  · exact ⟨0, le_rfl, by norm_num, by simp [z], by simp [z], by simpa using ht.1, by simpa using ht.2, Or.inl (by simp [z])⟩
  have sp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm z)
  have S : 0 < s - s0 := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = s / (s - s0) := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have m1 : m ≤ 1 := by rw [hm, div_le_one S]; linarith
  have mS : m * (s - s0) = s := by rw [hm]; field_simp
  by_cases a : 1 < t + m * (t0 - t)
  · have T : 0 < t0 - t := by by_contra k; nlinarith [mul_nonneg m0 (by linarith : 0 ≤ t - t0)]
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (1 - t) / (t0 - t) := ⟨_, rfl⟩
    have lT : l * (t0 - t) = 1 - t := by rw [hl]; field_simp
    have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) T.le
    have lm : l ≤ m := by by_contra k; nlinarith
    refine ⟨l, l0, by linarith, by nlinarith, by nlinarith, by linarith, by linarith, Or.inr (Or.inr (by linarith))⟩
  · by_cases b : t + m * (t0 - t) < 0
    · have T : 0 < t - t0 := by by_contra k; nlinarith [mul_nonneg m0 (by linarith : 0 ≤ t0 - t)]
      obtain ⟨l, hl⟩ : ∃ l : ℝ, l = t / (t - t0) := ⟨_, rfl⟩
      have lT : l * (t - t0) = t := by rw [hl]; field_simp
      have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg ht.1 T.le
      have lm : l ≤ m := by by_contra k; nlinarith
      refine ⟨l, l0, by linarith, by nlinarith, by nlinarith, by linarith, by linarith, Or.inr (Or.inl (by linarith))⟩
    · push Not at a b
      exact ⟨m, m0, m1, by linarith, by linarith, b, a, Or.inl (by linarith)⟩

def side (px py ax ay bx by_ : ℝ) : ℝ := (bx - ax) * (py - ay) - (by_ - ay) * (px - ax)
/-- An end of one of the two sides is within `r` of the other side. -/
def EndWithin (ax ay bx by_ cx cy dx dy r : ℝ) : Prop :=
  (∃ x y, On cx cy dx dy x y ∧ (gap ax ay x y ≤ r ∨ gap bx by_ x y ≤ r)) ∨ ∃ x y, On ax ay bx by_ x y ∧ (gap cx cy x y ≤ r ∨ gap dx dy x y ≤ r)

theorem EndWithin.first {ax ay bx by_ cx cy dx dy r : ℝ} (h : EndWithin bx by_ ax ay cx cy dx dy r) : EndWithin ax ay bx by_ cx cy dx dy r := by
  rcases h with ⟨x, y, o, k⟩ | ⟨x, y, o, k⟩
  · exact Or.inl ⟨x, y, o, k.symm⟩
  · exact Or.inr ⟨x, y, o.swap, k⟩
theorem EndWithin.second {ax ay bx by_ cx cy dx dy r : ℝ} (h : EndWithin ax ay bx by_ dx dy cx cy r) : EndWithin ax ay bx by_ cx cy dx dy r := by
  rcases h with ⟨x, y, o, k⟩ | ⟨x, y, o, k⟩
  · exact Or.inl ⟨x, y, o.swap, k⟩
  · exact Or.inr ⟨x, y, o, k.symm⟩
theorem EndWithin.other {ax ay bx by_ cx cy dx dy r : ℝ} (h : EndWithin cx cy dx dy ax ay bx by_ r) : EndWithin ax ay bx by_ cx cy dx dy r := Or.symm h

/-- When the first side lies on the left of the second and its first end is not farther from that line, the way goes towards the meeting of the two lines. -/
theorem side_swap (px py ax ay bx by_ : ℝ) : side px py bx by_ ax ay = -side px py ax ay bx by_ := by unfold side; ring

theorem from_left {ax ay bx by_ cx cy dx dy px py qx qy : ℝ} (h0 : 0 ≤ side ax ay cx cy dx dy) (h1 : side ax ay cx cy dx dy ≤ side bx by_ cx cy dx dy)
    (hp : On ax ay bx by_ px py) (hq : On cx cy dx dy qx qy) : EndWithin ax ay bx by_ cx cy dx dy (gap px py qx qy) := by
  by_cases w : dx - cx = 0 ∧ dy - cy = 0
  · -- The second side is a point.
    obtain ⟨t, _, _, f1, f2⟩ := hq
    rw [w.1, mul_zero, add_zero] at f1; rw [w.2, mul_zero, add_zero] at f2
    exact Or.inr ⟨px, py, hp, Or.inl (by rw [f1, f2, gap_swap])⟩
  obtain ⟨s, s0, s1, e1, e2⟩ := hp; obtain ⟨t, t0, t1, f1, f2⟩ := hq
  -- A place with a first number of at most 0, on the way to which the distance does not grow.
  have goal : ∃ u v : ℝ, u ≤ 0 ∧ ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      gap (ax + (s + l * (u - s)) * (bx - ax)) (ay + (s + l * (u - s)) * (by_ - ay)) (cx + (t + l * (v - t)) * (dx - cx)) (cy + (t + l * (v - t)) * (dy - cy)) ≤ gap px py qx qy := by
    by_cases par : side ax ay cx cy dx dy = side bx by_ cx cy dx dy
    · have c : (bx - ax) * (dy - cy) = (by_ - ay) * (dx - cx) := by unfold side at par; linarith
      obtain ⟨m, m1, m2⟩ : ∃ m : ℝ, bx - ax = m * (dx - cx) ∧ by_ - ay = m * (dy - cy) := by
        by_cases x : dx - cx = 0
        · have y : dy - cy ≠ 0 := fun k => w ⟨x, k⟩
          refine ⟨(by_ - ay) / (dy - cy), ?_, by field_simp⟩
          rw [x, mul_zero] at c; rw [x, mul_zero]; exact (mul_eq_zero.1 c).resolve_right y
        · refine ⟨(bx - ax) / (dx - cx), by field_simp, ?_⟩
          field_simp; linarith
      refine ⟨0, t - m * s, le_rfl, ?_⟩
      intro l l0 l1
      refine le_of_eq ?_
      rw [e1, e2, f1, f2, m1, m2]; unfold gap; ring
    · have D : 0 < side bx by_ cx cy dx dy - side ax ay cx cy dx dy := by
        rcases lt_or_eq_of_le h1 with k | k
        · linarith
        · exact absurd k par
      obtain ⟨n, hn⟩ : ∃ n : ℝ, n = side bx by_ cx cy dx dy - side ax ay cx cy dx dy := ⟨_, rfl⟩
      rw [← hn] at D
      refine ⟨-(side ax ay cx cy dx dy) / n, -(side cx cy ax ay bx by_) / -n, div_nonpos_of_nonpos_of_nonneg (by linarith) D.le, ?_⟩
      intro l l0 l1
      have z1 : ax + -(side ax ay cx cy dx dy) / n * (bx - ax) = cx + -(side cx cy ax ay bx by_) / -n * (dx - cx) := by
        have := D.ne'; field_simp; rw [hn]; unfold side; ring
      have z2 : ay + -(side ax ay cx cy dx dy) / n * (by_ - ay) = cy + -(side cx cy ax ay bx by_) / -n * (dy - cy) := by
        have := D.ne'; field_simp; rw [hn]; unfold side; ring
      generalize -(side ax ay cx cy dx dy) / n = u at *
      generalize -(side cx cy ax ay bx by_) / -n = v at *
      have g1 : ax + (s + l * (u - s)) * (bx - ax) - (cx + (t + l * (v - t)) * (dx - cx)) = (1 - l) * (px - qx) := by rw [e1, f1]; linear_combination l * z1
      have g2 : ay + (s + l * (u - s)) * (by_ - ay) - (cy + (t + l * (v - t)) * (dy - cy)) = (1 - l) * (py - qy) := by rw [e2, f2]; linear_combination l * z2
      unfold gap; rw [g1, g2, mul_pow, mul_pow, ← mul_add]
      have : (1 - l) ^ 2 ≤ 1 := by nlinarith
      nlinarith [add_nonneg (sq_nonneg (px - qx)) (sq_nonneg (py - qy))]
  obtain ⟨u, v, u0, G⟩ := goal
  obtain ⟨l, l0, l1, a0, a1, b0, b1, k⟩ := walk ⟨s0, s1⟩ ⟨t0, t1⟩ u0 (t0 := v)
  have g := G l l0 l1
  rcases k with k | k | k
  · refine Or.inl ⟨_, _, ⟨_, b0, b1, rfl, rfl⟩, Or.inl ?_⟩; rw [k] at g; simpa using g
  · refine Or.inr ⟨_, _, ⟨_, a0, a1, rfl, rfl⟩, Or.inl ?_⟩; rw [k] at g; rw [gap_swap]; simpa using g
  · refine Or.inr ⟨_, _, ⟨_, a0, a1, rfl, rfl⟩, Or.inr ?_⟩; rw [k] at g; rw [gap_swap]; simpa using g
/-- The same for a first side that lies on one side of the second, whichever that is. -/
theorem one_sided {ax ay bx by_ cx cy dx dy px py qx qy : ℝ} (h : 0 ≤ side ax ay cx cy dx dy ∧ 0 ≤ side bx by_ cx cy dx dy ∨ side ax ay cx cy dx dy ≤ 0 ∧ side bx by_ cx cy dx dy ≤ 0)
    (hp : On ax ay bx by_ px py) (hq : On cx cy dx dy qx qy) : EndWithin ax ay bx by_ cx cy dx dy (gap px py qx qy) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_total (side ax ay cx cy dx dy) (side bx by_ cx cy dx dy) with k | k
    · exact from_left h1 k hp hq
    · exact (from_left h2 k hp.swap hq).first
  · have e1 := side_swap ax ay cx cy dx dy; have e2 := side_swap bx by_ cx cy dx dy
    rcases le_total (side ax ay cx cy dx dy) (side bx by_ cx cy dx dy) with k | k
    · exact (from_left (by linarith) (by linarith) hp.swap hq.swap).first.second
    · exact (from_left (by linarith) (by linarith) hp hq.swap).second

/-- Sides that do not cross: no two points of them are nearer than an end of one is to the other. -/
theorem ends_are_nearest {ax ay bx by_ cx cy dx dy : ℤ} (h : ¬ Vox.crossing ax ay bx by_ cx cy dx dy) {px py qx qy : ℝ}
    (hp : On ax ay bx by_ px py) (hq : On cx cy dx dy qx qy) :
    (Vox.off_above ax ay cx cy dx dy : ℝ) / Vox.off_below ax ay cx cy dx dy ≤ gap px py qx qy ∨ (Vox.off_above bx by_ cx cy dx dy : ℝ) / Vox.off_below bx by_ cx cy dx dy ≤ gap px py qx qy ∨
    (Vox.off_above cx cy ax ay bx by_ : ℝ) / Vox.off_below cx cy ax ay bx by_ ≤ gap px py qx qy ∨ (Vox.off_above dx dy ax ay bx by_ : ℝ) / Vox.off_below dx dy ax ay bx by_ ≤ gap px py qx qy := by
  have key : ∀ {p q : ℤ}, ¬ Vox.opposite p q → (0:ℝ) ≤ p ∧ (0:ℝ) ≤ q ∨ (p:ℝ) ≤ 0 ∧ (q:ℝ) ≤ 0 := by
    intro p q k
    have : 0 ≤ p ∧ 0 ≤ q ∨ p ≤ 0 ∧ q ≤ 0 := by
      unfold Vox.opposite at k; by_contra c; apply k; omega
    exact_mod_cast this
  have e (px py ax ay bx by_ : ℤ) : ((Vox.turn px py ax ay bx by_ : ℤ) : ℝ) = side px py ax ay bx by_ := by unfold Vox.turn side; push_cast; ring
  have r : EndWithin ax ay bx by_ cx cy dx dy (gap px py qx qy) := by
    unfold Vox.crossing at h
    by_cases k : Vox.opposite (Vox.turn ax ay cx cy dx dy) (Vox.turn bx by_ cx cy dx dy)
    · have m := key (fun l => h ⟨k, l⟩); simp only [e] at m
      rw [gap_swap]; exact (one_sided m hq hp).other
    · have m := key k; simp only [e] at m; exact one_sided m hp hq
  rcases r with ⟨x, y, o, k | k⟩ | ⟨x, y, o, k | k⟩
  · exact Or.inl ((off_least _ _ _ _ _ _ o).trans k)
  · exact Or.inr (Or.inl ((off_least _ _ _ _ _ _ o).trans k))
  · exact Or.inr (Or.inr (Or.inl ((off_least _ _ _ _ _ _ o).trans k)))
  · exact Or.inr (Or.inr (Or.inr ((off_least _ _ _ _ _ _ o).trans k)))

/-- What ../shape_spec.ml takes for two sides that touch. -/
def Touch (ax ay bx by_ cx cy dx dy : ℤ) : Prop :=
  Vox.crossing ax ay bx by_ cx cy dx dy ∨ Vox.on_side ax ay cx cy dx dy ∨ Vox.on_side bx by_ cx cy dx dy ∨ Vox.on_side cx cy ax ay bx by_ ∨ Vox.on_side dx dy ax ay bx by_

theorem gap_zero {px py x y : ℝ} (h : gap px py x y = 0) : px = x ∧ py = y := by
  unfold gap at h
  have a := sq_nonneg (px - x); have b := sq_nonneg (py - y)
  have a0 : (px - x) ^ 2 = 0 := by linarith
  have b0 : (py - y) ^ 2 = 0 := by linarith
  exact ⟨sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 a0), sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 b0)⟩

theorem start (ax ay bx by_ : ℝ) : On ax ay bx by_ ax ay := ⟨0, le_rfl, by norm_num, by ring, by ring⟩
theorem stop (ax ay bx by_ : ℝ) : On ax ay bx by_ bx by_ := ⟨1, by norm_num, le_rfl, by ring, by ring⟩

theorem off_zero {px py ax ay bx by_ : ℤ} (h : Vox.off_above px py ax ay bx by_ = 0) : On ax ay bx by_ px py := by
  obtain ⟨x, y, o, g⟩ := off_reached px py ax ay bx by_
  rw [h, Int.cast_zero, zero_div] at g
  obtain ⟨rfl, rfl⟩ := gap_zero g; exact o

/-- Two sides touch exactly when they have a point in common. -/
theorem touch_iff (ax ay bx by_ cx cy dx dy : ℤ) : Touch ax ay bx by_ cx cy dx dy ↔ ∃ x y : ℝ, On ax ay bx by_ x y ∧ On cx cy dx dy x y := by
  simp only [Touch, on_side_iff]
  constructor
  · rintro (h | h | h | h | h)
    · exact crossing_meets h
    · exact ⟨_, _, start _ _ _ _, h⟩
    · exact ⟨_, _, stop _ _ _ _, h⟩
    · exact ⟨_, _, h, start _ _ _ _⟩
    · exact ⟨_, _, h, stop _ _ _ _⟩
  · rintro ⟨x, y, h1, h2⟩
    by_cases c : Vox.crossing ax ay bx by_ cx cy dx dy
    · exact Or.inl c
    have z : gap x y x y = 0 := by unfold gap; ring
    have null {px py ax ay bx by_ : ℤ} (h : (Vox.off_above px py ax ay bx by_ : ℝ) / Vox.off_below px py ax ay bx by_ ≤ 0) : On ax ay bx by_ px py := by
      have b : (0:ℝ) < Vox.off_below px py ax ay bx by_ := by exact_mod_cast off_pos px py ax ay bx by_
      have e := le_antisymm h (off_nonneg _ _ _ _ _ _)
      rcases div_eq_zero_iff.1 e with e | e
      · exact off_zero (by exact_mod_cast e)
      · linarith
    have k := ends_are_nearest c h1 h2
    rw [z] at k
    rcases k with k | k | k | k
    · exact Or.inr (Or.inl (null k))
    · exact Or.inr (Or.inr (Or.inl (null k)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (null k))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (null k))))

/-- So touching does not depend on the scales. -/
theorem touch_scaled {kx ky : ℤ} (hx : 0 < kx) (hy : 0 < ky) (ax ay bx by_ cx cy dx dy : ℤ) :
    Touch (ax * kx) (ay * ky) (bx * kx) (by_ * ky) (cx * kx) (cy * ky) (dx * kx) (dy * ky) ↔ Touch ax ay bx by_ cx cy dx dy := by
  have x0 : (0:ℝ) < kx := by exact_mod_cast hx
  have y0 : (0:ℝ) < ky := by exact_mod_cast hy
  have down {ax ay bx by_ : ℤ} {x y : ℝ} (h : On ((ax * kx : ℤ) : ℝ) ((ay * ky : ℤ) : ℝ) ((bx * kx : ℤ) : ℝ) ((by_ * ky : ℤ) : ℝ) x y) : On ax ay bx by_ (x / kx) (y / ky) := by
    obtain ⟨s, s0, s1, e, f⟩ := h
    exact ⟨s, s0, s1, by rw [e]; push_cast; field_simp, by rw [f]; push_cast; field_simp⟩
  have up {ax ay bx by_ : ℤ} {x y : ℝ} (h : On ax ay bx by_ x y) : On ((ax * kx : ℤ) : ℝ) ((ay * ky : ℤ) : ℝ) ((bx * kx : ℤ) : ℝ) ((by_ * ky : ℤ) : ℝ) (x * kx) (y * ky) := by
    obtain ⟨s, s0, s1, e, f⟩ := h
    exact ⟨s, s0, s1, by rw [e]; push_cast; ring, by rw [f]; push_cast; ring⟩
  rw [touch_iff, touch_iff]
  exact ⟨fun ⟨_, _, h1, h2⟩ => ⟨_, _, down h1, down h2⟩, fun ⟨_, _, h1, h2⟩ => ⟨_, _, up h1, up h2⟩⟩

/-! ## The nearest whole number to a root -/

theorem nearest_root {n d r : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (h : Vox.is_nearest_root n d r) : r = ⌊√((n:ℝ) / d) + 1 / 2⌋ := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have n0 : (0:ℝ) ≤ n := by exact_mod_cast hn
  have r0 : (0:ℝ) ≤ r := by exact_mod_cast h0
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = √((n:ℝ) / d) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q2 : q * q * d = n := by rw [hq, mul_self_sqrt (by positivity)]; field_simp
  have g1 : 4 * (n:ℝ) < (2 * r + 1) * (2 * r + 1) * d := by exact_mod_cast h1
  rw [← hq]; symm; rw [Int.floor_eq_iff]
  constructor
  · rcases h2 with h2 | h2
    · rw [h2]; push_cast; linarith
    · have g2 : (2 * (r:ℝ) - 1) * (2 * r - 1) * d ≤ 4 * n := by exact_mod_cast h2
      by_contra c; push Not at c
      have : (2 * q) * (2 * q) < (2 * r - 1) * (2 * r - 1) := mul_self_lt_mul_self (by linarith) (by linarith)
      nlinarith
  · by_contra c; push Not at c
    have : (2 * (r:ℝ) + 1) * (2 * r + 1) ≤ (2 * q) * (2 * q) := mul_self_le_mul_self (by linarith) (by linarith)
    nlinarith
end Near
