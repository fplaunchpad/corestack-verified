import Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! What is proved about ../bounds_spec.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in those
can change how it is read. Nothing is opened, and each name is in full. `Ground.Vox` are the definitions that translate.py has written in Defs.lean. -/

/-- `v` is the angle in degrees from north, clockwise, of the direction that goes `x` to the east and `y` to the north. -/
def Asked.faces (v : ℝ) (x y : ℤ) : Prop :=
  0 ≤ v ∧ v < 360 ∧ ∃ r : ℝ, 0 < r ∧ (x : ℝ) = r * Real.sin (v * (Real.pi / 180)) ∧ (y : ℝ) = r * Real.cos (v * (Real.pi / 180))
/-- The nearest number of thousandths, with 0 for a full turn. -/
noncomputable def Asked.nearest (v : ℝ) : ℤ := ⌊1000 * v + 1 / 2⌋ % 360000
/-- The angle is less than 10^-9 of a degree from the half step after `m`. -/
def Asked.close (v : ℝ) (m : ℤ) : Prop := |v - (m + 1 / 2) / 1000| < 1 / 10 ^ 9
/-- What the rule allows. -/
def Asked.allowed (v : ℝ) (a : ℤ) (sure : Prop) : Prop :=
  (sure → a = Asked.nearest v) ∧ (¬ sure → 0 ≤ a ∧ a < 360000 ∧ Asked.close v a)

/-- Every direction has one angle. -/
def Asked.faces_some : Prop := ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 → ∃ v, Asked.faces v x y ∧ ∀ w, Asked.faces w x y → w = v
/-- The result is from 0 to 359,999. When it is sure it is the nearest number, and else the number below a half step that is close. -/
def Asked.aspect_right : Prop := ∀ (a x y : ℤ) (v : ℝ), Ground.Vox.aspect_is a x y → Asked.faces v x y →
  0 ≤ a ∧ a < 360000 ∧ (Ground.Vox.aspect_sure a x y → a = Asked.nearest v) ∧ (¬ Ground.Vox.aspect_sure a x y → Asked.close v a)
/-- It is sure when no half step is close. -/
def Asked.aspect_clear : Prop := ∀ (a x y : ℤ) (v : ℝ), Ground.Vox.aspect_is a x y → Asked.faces v x y →
  (∀ m : ℤ, ¬ Asked.close v m) → Ground.Vox.aspect_sure a x y
/-- One number only, also when it is not sure. -/
def Asked.aspect_one : Prop := ∀ a b x y : ℤ, Ground.Vox.aspect_is a x y → Ground.Vox.aspect_is b x y → a = b
/-- The result is one that the rule allows, and another one that it allows is the same, or a half step is close. -/
def Asked.aspect_allowed : Prop := ∀ (a x y : ℤ) (v : ℝ), Ground.Vox.aspect_is a x y → Asked.faces v x y →
  Asked.allowed v a (Ground.Vox.aspect_sure a x y)
def Asked.aspect_free : Prop := ∀ (a b x y : ℤ) (v : ℝ) (sure : Prop), Ground.Vox.aspect_is a x y → Asked.faces v x y →
  Asked.allowed v b sure → (b = a ∧ (sure ↔ Ground.Vox.aspect_sure a x y)) ∨ ∃ m : ℤ, Asked.close v m
