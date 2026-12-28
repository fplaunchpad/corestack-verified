import Defs
import Bounds

/-! What check.py asks for, word for word: the angle is written out again here, and each theorem in terms of it. A theorem of the same name that
says less does not fit. Nothing is opened and each name is in full, so that no other definition can stand for one of these: `Ground.Vox` are the
definitions that translate.py has written in Defs.lean, `Sites` those of Bounds.lean, which are written out here first. -/

/-- The angle `v` in degrees from north, clockwise, of the direction that goes `x` to the east and `y` to the north. -/
example : ∀ (v : ℝ) (x y : ℤ), Sites.faces v x y ↔
    0 ≤ v ∧ v < 360 ∧ ∃ r : ℝ, 0 < r ∧ (x : ℝ) = r * Real.sin (v * (Real.pi / 180)) ∧ (y : ℝ) = r * Real.cos (v * (Real.pi / 180)) := fun _ _ _ => Iff.rfl
/-- The nearest number of thousandths, with 0 for a full turn, and an angle that is close to the half step after `m`. -/
example : ∀ v : ℝ, Sites.nearest v = ⌊1000 * v + 1 / 2⌋ % 360000 := fun _ => rfl
example : ∀ (v : ℝ) (m : ℤ), Sites.close v m ↔ |v - (m + 1 / 2) / 1000| < 1 / 10 ^ 9 := fun _ _ => Iff.rfl
/-- What the rule allows. -/
example : ∀ (v : ℝ) (a : ℤ) (sure : Prop), Sites.allowed v a sure ↔
    (sure → a = Sites.nearest v) ∧ (¬ sure → 0 ≤ a ∧ a < 360000 ∧ Sites.close v a) := fun _ _ _ => Iff.rfl

/-- Every direction has one angle. -/
example : ∀ {x y : ℤ}, x ≠ 0 ∨ y ≠ 0 → ∃ v, Sites.faces v x y ∧ ∀ w, Sites.faces w x y → w = v := Sites.faces_some
/-- The result is from 0 to 359,999. When it is sure it is the nearest number, and else the number below a half step that is close. -/
example : ∀ {a x y : ℤ} {v : ℝ}, Ground.Vox.aspect_is a x y → Sites.faces v x y →
    0 ≤ a ∧ a < 360000 ∧ (Ground.Vox.aspect_sure a x y → a = Sites.nearest v) ∧ (¬ Ground.Vox.aspect_sure a x y → Sites.close v a) := Sites.aspect_right
/-- It is sure when no half step is close. -/
example : ∀ {a x y : ℤ} {v : ℝ}, Ground.Vox.aspect_is a x y → Sites.faces v x y → (∀ m : ℤ, ¬ Sites.close v m) → Ground.Vox.aspect_sure a x y := Sites.aspect_clear
/-- One number only, also when it is not sure. -/
example : ∀ {a b x y : ℤ}, Ground.Vox.aspect_is a x y → Ground.Vox.aspect_is b x y → a = b := Sites.aspect_one
/-- The result is one that the rule allows, and another one that it allows is the same, or a half step is close. -/
example : ∀ {a x y : ℤ} {v : ℝ}, Ground.Vox.aspect_is a x y → Sites.faces v x y → Sites.allowed v a (Ground.Vox.aspect_sure a x y) := Sites.aspect_allowed
example : ∀ {a b x y : ℤ} {v : ℝ} {sure : Prop}, Ground.Vox.aspect_is a x y → Sites.faces v x y → Sites.allowed v b sure →
    (b = a ∧ (sure ↔ Ground.Vox.aspect_sure a x y)) ∨ ∃ m : ℤ, Sites.close v m := Sites.aspect_free
#print axioms Sites.faces_some
#print axioms Sites.aspect_right
#print axioms Sites.aspect_clear
#print axioms Sites.aspect_one
#print axioms Sites.aspect_allowed
#print axioms Sites.aspect_free
