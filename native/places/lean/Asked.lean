import Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! What is proved about ../sphere_spec.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in those can
change how it is read. Nothing is opened, and each name is in full. `Ground.Vox` are the definitions that translate.py has written in Defs.lean. -/

/-- The words of section 8 of the rule: the radius, the angle of a position in units of 10^-15 degrees, `h` and the distance in metres. -/
noncomputable def Asked.radius : ℝ := 6371008.8
noncomputable def Asked.rad (v : ℤ) : ℝ := v / (180 * 10 ^ 15) * Real.pi
noncomputable def Asked.h (x1 y1 x2 y2 : ℤ) : ℝ := (1 - Real.cos (Asked.rad y1 - Asked.rad y2)) / 2 +
  Real.cos (Asked.rad y1) * Real.cos (Asked.rad y2) * (1 - Real.cos (Asked.rad x1 - Asked.rad x2)) / 2
noncomputable def Asked.distance (x1 y1 x2 y2 : ℤ) : ℝ := 2 * Asked.radius * Real.arcsin (Real.sqrt (Asked.h x1 y1 x2 y2))
/-- The nearest whole number. -/
noncomputable def Asked.whole (d : ℝ) : ℤ := ⌊d + 1 / 2⌋
/-- The positions of the rule. -/
def Asked.right (x y : ℤ) : Prop := -(180 * 10 ^ 15) ≤ x ∧ x ≤ 180 * 10 ^ 15 ∧ -(60 * 10 ^ 15) ≤ y ∧ y ≤ 60 * 10 ^ 15
/-- What the program works out for two positions: `straight` of ../nearest_plain.ml and `gap` of ../nearest_spec.ml. -/
def Asked.straight (x1 y1 x2 y2 : ℤ) : ℤ := Ground.Vox.gap (Ground.Vox.across x1 y1) (Ground.Vox.along x1 y1) (Ground.Vox.up y1)
  (Ground.Vox.across x2 y2) (Ground.Vox.along x2 y2) (Ground.Vox.up y2)
/-- The number of metres that it finds, `is_metres` of ../nearest_spec.ml, and when it is sure of it, `is_sure` there. -/
def Asked.found (g m : ℤ) : Prop := 0 ≤ m ∧ m ≤ 20015114 ∧ (m = 0 ∨ Ground.Vox.beyond g (m - 1)) ∧ (m = 20015114 ∨ ¬ Ground.Vox.beyond g m)
def Asked.sure (g m : ℤ) : Prop := m = 20015114 ∨ Ground.Vox.short g m

/-- The rounded distance is from 0 to 20,015,114. -/
def Asked.whole_range : Prop := ∀ x1 y1 x2 y2 : ℤ, 0 ≤ Asked.whole (Asked.distance x1 y1 x2 y2) ∧ Asked.whole (Asked.distance x1 y1 x2 y2) ≤ 20015114
/-- A number that is sure is the distance, rounded to whole metres. -/
def Asked.found_sure : Prop := ∀ x1 y1 x2 y2 : ℤ, Asked.right x1 y1 → Asked.right x2 y2 → ∀ m : ℤ, Asked.found (Asked.straight x1 y1 x2 y2) m →
  Asked.sure (Asked.straight x1 y1 x2 y2) m → m = Asked.whole (Asked.distance x1 y1 x2 y2)
/-- When a number is not sure, the distance is less than 10^-15 m from the half after it. -/
def Asked.found_close : Prop := ∀ x1 y1 x2 y2 : ℤ, Asked.right x1 y1 → Asked.right x2 y2 → ∀ m : ℤ, Asked.found (Asked.straight x1 y1 x2 y2) m →
  ¬ Asked.sure (Asked.straight x1 y1 x2 y2) m → |Asked.distance x1 y1 x2 y2 - ((m : ℝ) + 1 / 2)| < 1 / 10 ^ 15
/-- There is one such number, and it is at most the rounded distance, sure or not. -/
def Asked.found_one : Prop := ∀ g m n : ℤ, Asked.found g m → Asked.found g n → m = n
def Asked.found_low : Prop := ∀ x1 y1 x2 y2 : ℤ, Asked.right x1 y1 → Asked.right x2 y2 → ∀ m : ℤ, Asked.found (Asked.straight x1 y1 x2 y2) m →
  m ≤ Asked.whole (Asked.distance x1 y1 x2 y2)
/-- State 1. The facilities `i` at `(u i, v i)` have the numbers `m i`, of which `n` is the smallest, and those with the number `n` are sure. Then no rounded
distance is less than `n`, and the facilities with the number `n` are those whose rounded distance is `n`. -/
def Asked.nearest_right : Prop := ∀ (ι : Type) (x y : ℤ), Asked.right x y → ∀ u v m : ι → ℤ, (∀ i, Asked.right (u i) (v i)) →
  (∀ i, Asked.found (Asked.straight x y (u i) (v i)) (m i)) → ∀ n : ℤ, (∀ i, n ≤ m i) → (∀ i, m i = n → Asked.sure (Asked.straight x y (u i) (v i)) n) → ∀ i,
  n ≤ Asked.whole (Asked.distance x y (u i) (v i)) ∧ (Asked.whole (Asked.distance x y (u i) (v i)) = n ↔ m i = n)
/-- The premise `grow` of ../nearest_laws.ml. -/
def Asked.step_grows : Prop := ∀ d e : ℤ, 0 ≤ d → d < e → e < 20015114 → Ground.Vox.step d < Ground.Vox.step e
