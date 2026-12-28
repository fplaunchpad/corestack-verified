import Scales
import Plane
/-! What check.py asks for, word for word. A theorem of the same name that says less does not fit here. `Vox` is
number_spec.ml, written in Lean by translate.py. The rule is written out: a latitude is `y / d` degrees. -/
open Real
namespace Results
noncomputable section
/-- The nearest whole number, a half up. -/
def nearest (v : ℝ) : ℤ := ⌊v + 1 / 2⌋
def a : ℝ := 6378137000
def e2 : ℝ := 1 / 298.257223563 * (2 - 1 / 298.257223563)
def w (φ : ℝ) : ℝ := 1 - e2 * sin φ ^ 2
def kx (φ : ℝ) : ℝ := π / 180 * a * cos φ / √(w φ)
def ky (φ : ℝ) : ℝ := π / 180 * a * (1 - e2) / (w φ * √(w φ))
/-- The point `x`, `y` lies on the side from `ax`, `ay` to `bx`, `by_`. -/
def On (ax ay bx by_ x y : ℝ) : Prop := ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = ax + s * (bx - ax) ∧ y = ay + s * (by_ - ay)
def gap (px py qx qy : ℝ) : ℝ := (px - qx) ^ 2 + (py - qy) ^ 2
end
/-- What scales.ml works out: the cosine at the latitude, and w. -/
def C (d y : ℤ) : ℤ := Vox.cosine (Vox.angle d y)
def W (d y : ℤ) : ℤ := Vox.shrink (C d y)

/-- With `sure` the scales are those of the rule, at every latitude up to 60 degrees. -/
example : ∀ {d y r : ℤ}, 0 < d → |y| ≤ 60 * d → Vox.is_root (W d y * Vox.one) r → Vox.sure_east (C d y) r →
    Vox.scale_east (C d y) r = nearest (kx (y / d * (π / 180))) := fun hd hy => Near.east_right ⟨hd, hy⟩
example : ∀ {d y r : ℤ}, 0 < d → |y| ≤ 60 * d → Vox.is_root (W d y * Vox.one) r → Vox.sure_north (W d y) r →
    Vox.scale_north (W d y) r = nearest (ky (y / d * (π / 180))) := fun hd hy => Near.north_right ⟨hd, hy⟩
/-- In any case the number lies between bounds that are 2 * 10^-9 mm apart, and `clear` says that both have the same nearest whole number. -/
example : ∀ {d y r : ℤ}, 0 < d → |y| ≤ 60 * d → Vox.is_root (W d y * Vox.one) r →
    |((Vox.billion * Vox.east_above (C d y) : ℤ) : ℝ) / ((Vox.billion * Vox.east_below r : ℤ) : ℝ) - kx (y / d * (π / 180))| ≤ 1e-9 ∧
    |((Vox.billion * Vox.north_above : ℤ) : ℝ) / ((Vox.billion * Vox.north_below (W d y) r : ℤ) : ℝ) - ky (y / d * (π / 180))| ≤ 1e-9 := fun hd hy => Near.scales_within ⟨hd, hy⟩
example : ∀ {n d s : ℤ}, 0 < d → 0 ≤ s → (Vox.clear n d s ↔ Vox.nearest (n - s) d = Vox.nearest (n + s) d) := Near.clear_iff
/-- `sure` is said exactly when the two bounds, 10^-9 on either side, have the same nearest whole number: so it is also 1 whenever it can be. -/
example : ∀ {d y r : ℤ}, 0 < d → |y| ≤ 60 * d → Vox.is_root (W d y * Vox.one) r →
    (Vox.sure_east (C d y) r ↔ Vox.nearest (Vox.billion * Vox.east_above (C d y) - Vox.east_below r) (Vox.billion * Vox.east_below r) = Vox.nearest (Vox.billion * Vox.east_above (C d y) + Vox.east_below r) (Vox.billion * Vox.east_below r)) ∧
    (Vox.sure_north (W d y) r ↔ Vox.nearest (Vox.billion * Vox.north_above - Vox.north_below (W d y) r) (Vox.billion * Vox.north_below (W d y) r) = Vox.nearest (Vox.billion * Vox.north_above + Vox.north_below (W d y) r) (Vox.billion * Vox.north_below (W d y) r)) := by
  intro d y r hd hy h
  have e := Near.east_below_pos ⟨hd, hy⟩ h; have n : 0 < Vox.north_below (W d y) r := Near.north_below_pos ⟨hd, hy⟩ h
  exact ⟨Near.clear_iff (by unfold Vox.billion; linarith) (le_of_lt e), Near.clear_iff (by unfold Vox.billion; linarith) (le_of_lt n)⟩
/-- Without `sure` the scales are one of the two whole numbers on either side. -/
example : ∀ {d y r : ℤ}, 0 < d → |y| ≤ 60 * d → Vox.is_root (W d y * Vox.one) r →
    |(Vox.scale_east (C d y) r : ℝ) - kx (y / d * (π / 180))| ≤ 1 / 2 + 1e-9 ∧ |(Vox.scale_north (W d y) r : ℝ) - ky (y / d * (π / 180))| ≤ 1 / 2 + 1e-9 := fun hd hy => Near.scales_near ⟨hd, hy⟩
example : ∀ {d y r : ℤ}, 0 < d → |y| ≤ 60 * d → Vox.is_root (W d y * Vox.one) r → 0 < Vox.scale_east (C d y) r ∧ 0 < Vox.scale_north (W d y) r := fun hd hy => Near.scales_pos ⟨hd, hy⟩
example : ∀ {n r t : ℤ}, Vox.is_root n r → Vox.is_root n t → r = t := Near.one_root

/-- A point and a side: the fraction is the square of the smallest distance, which is reached. -/
example : ∀ px py ax ay bx by_ : ℤ, 0 < Vox.off_below px py ax ay bx by_ ∧
    (∃ x y : ℝ, On ax ay bx by_ x y ∧ gap px py x y = (Vox.off_above px py ax ay bx by_ : ℝ) / Vox.off_below px py ax ay bx by_) ∧
    ∀ x y : ℝ, On ax ay bx by_ x y → (Vox.off_above px py ax ay bx by_ : ℝ) / Vox.off_below px py ax ay bx by_ ≤ gap px py x y :=
  fun px py ax ay bx by_ => ⟨Near.off_pos _ _ _ _ _ _, Near.off_reached px py ax ay bx by_, fun _ _ => Near.off_least px py ax ay bx by_⟩
/-- The point lies on the side. -/
example : ∀ px py ax ay bx by_ : ℤ, Vox.on_side px py ax ay bx by_ ↔ On ax ay bx by_ px py := Near.on_side_iff
/-- The ray to the east: exactly one end is strictly north of it, and the side has a point at the height of `p` that is strictly east of `p`. -/
example : ∀ px py ax ay bx by_ : ℤ, Vox.ray_meets px py ax ay bx by_ ↔ (¬ (py < ay ↔ py < by_)) ∧ ∃ x : ℝ, On ax ay bx by_ x py ∧ (px:ℝ) < x := Near.ray_meets_iff
/-- Comparing two squares of distances, and one with a limit of `l` metres. -/
example : ∀ {n d m c : ℤ}, 0 < d → 0 < c → (Vox.closer n d m c ↔ (n:ℝ) / d < m / c) := Near.closer_iff
example : ∀ {l u n d : ℤ}, 0 ≤ l → 0 < u → 0 < d → (Vox.within l u n d ↔ √((n:ℝ) / d) / u ≤ 1000 * l) := Near.within_iff
/-- Two sides that cross have a point in common. For two others no two points are nearer than one of the ends is to the other side. -/
example : ∀ {ax ay bx by_ cx cy dx dy : ℤ}, Vox.crossing ax ay bx by_ cx cy dx dy → ∃ x y : ℝ, On ax ay bx by_ x y ∧ On cx cy dx dy x y := Near.crossing_meets
example : ∀ {ax ay bx by_ cx cy dx dy : ℤ}, ¬ Vox.crossing ax ay bx by_ cx cy dx dy → ∀ {px py qx qy : ℝ}, On ax ay bx by_ px py → On cx cy dx dy qx qy →
    (Vox.off_above ax ay cx cy dx dy : ℝ) / Vox.off_below ax ay cx cy dx dy ≤ gap px py qx qy ∨ (Vox.off_above bx by_ cx cy dx dy : ℝ) / Vox.off_below bx by_ cx cy dx dy ≤ gap px py qx qy ∨
    (Vox.off_above cx cy ax ay bx by_ : ℝ) / Vox.off_below cx cy ax ay bx by_ ≤ gap px py qx qy ∨ (Vox.off_above dx dy ax ay bx by_ : ℝ) / Vox.off_below dx dy ax ay bx by_ ≤ gap px py qx qy := Near.ends_are_nearest
/-- Two sides touch exactly when they have a point in common, and that does not depend on the scales. -/
def Touch (ax ay bx by_ cx cy dx dy : ℤ) : Prop :=
  Vox.crossing ax ay bx by_ cx cy dx dy ∨ Vox.on_side ax ay cx cy dx dy ∨ Vox.on_side bx by_ cx cy dx dy ∨ Vox.on_side cx cy ax ay bx by_ ∨ Vox.on_side dx dy ax ay bx by_
example : ∀ ax ay bx by_ cx cy dx dy : ℤ, Touch ax ay bx by_ cx cy dx dy ↔ ∃ x y : ℝ, On ax ay bx by_ x y ∧ On cx cy dx dy x y := Near.touch_iff
example : ∀ {kx ky : ℤ}, 0 < kx → 0 < ky → ∀ ax ay bx by_ cx cy dx dy : ℤ,
    Touch (ax * kx) (ay * ky) (bx * kx) (by_ * ky) (cx * kx) (cy * ky) (dx * kx) (dy * ky) ↔ Touch ax ay bx by_ cx cy dx dy := Near.touch_scaled
/-- The distance that is given out is the nearest whole number to the root, a half up. -/
example : ∀ {n d r : ℤ}, 0 ≤ n → 0 < d → Vox.is_nearest_root n d r → r = nearest √((n:ℝ) / d) := Near.nearest_root
end Results
#print axioms Near.east_right
#print axioms Near.north_right
#print axioms Near.scales_within
#print axioms Near.clear_iff
#print axioms Near.scales_near
#print axioms Near.east_below_pos
#print axioms Near.north_below_pos
#print axioms Near.scales_pos
#print axioms Near.one_root
#print axioms Near.off_pos
#print axioms Near.off_reached
#print axioms Near.off_least
#print axioms Near.on_side_iff
#print axioms Near.ray_meets_iff
#print axioms Near.closer_iff
#print axioms Near.within_iff
#print axioms Near.crossing_meets
#print axioms Near.ends_are_nearest
#print axioms Near.touch_iff
#print axioms Near.touch_scaled
#print axioms Near.nearest_root
