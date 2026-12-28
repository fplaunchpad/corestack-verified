import Bounds

/-! What check.py asks for, word for word: the angle is written out again here, and each theorem in terms of it. A theorem of the same name that
says less does not fit. -/
open Real Sites
noncomputable section

/-- The angle `v` in degrees from north, clockwise, of the direction that goes `x` to the east and `y` to the north. -/
example : ∀ (v : ℝ) (x y : ℤ), faces v x y ↔
    0 ≤ v ∧ v < 360 ∧ ∃ r : ℝ, 0 < r ∧ (x : ℝ) = r * sin (v * (π / 180)) ∧ (y : ℝ) = r * cos (v * (π / 180)) := fun _ _ _ => Iff.rfl
/-- The nearest number of thousandths, with 0 for a full turn, and an angle that is close to the half step after `m`. -/
example : ∀ v : ℝ, nearest v = ⌊1000 * v + 1 / 2⌋ % 360000 := fun _ => rfl
example : ∀ (v : ℝ) (m : ℤ), close v m ↔ |v - (m + 1 / 2) / 1000| < 1 / 10 ^ 9 := fun _ _ => Iff.rfl
/-- What the rule allows. -/
example : ∀ (v : ℝ) (a : ℤ) (sure : Prop), allowed v a sure ↔
    (sure → a = nearest v) ∧ (¬ sure → 0 ≤ a ∧ a < 360000 ∧ close v a) := fun _ _ _ => Iff.rfl

/-- Every direction has one angle. -/
example : ∀ {x y : ℤ}, x ≠ 0 ∨ y ≠ 0 → ∃ v, faces v x y ∧ ∀ w, faces w x y → w = v := faces_some
/-- The result is from 0 to 359,999. When it is sure it is the nearest number, and else the number below a half step that is close. -/
example : ∀ {a x y : ℤ} {v : ℝ}, Ground.Vox.aspect_is a x y → faces v x y →
    0 ≤ a ∧ a < 360000 ∧ (Ground.Vox.aspect_sure a x y → a = nearest v) ∧ (¬ Ground.Vox.aspect_sure a x y → close v a) := aspect_right
/-- It is sure when no half step is close. -/
example : ∀ {a x y : ℤ} {v : ℝ}, Ground.Vox.aspect_is a x y → faces v x y → (∀ m : ℤ, ¬ close v m) → Ground.Vox.aspect_sure a x y := aspect_clear
/-- One number only, also when it is not sure. -/
example : ∀ {a b x y : ℤ}, Ground.Vox.aspect_is a x y → Ground.Vox.aspect_is b x y → a = b := aspect_one
/-- The result is one that the rule allows, and another one that it allows is the same, or a half step is close. -/
example : ∀ {a x y : ℤ} {v : ℝ}, Ground.Vox.aspect_is a x y → faces v x y → allowed v a (Ground.Vox.aspect_sure a x y) := aspect_allowed
example : ∀ {a b x y : ℤ} {v : ℝ} {sure : Prop}, Ground.Vox.aspect_is a x y → faces v x y → allowed v b sure →
    (b = a ∧ (sure ↔ Ground.Vox.aspect_sure a x y)) ∨ ∃ m : ℤ, close v m := aspect_free
#print axioms faces_some
#print axioms aspect_right
#print axioms aspect_clear
#print axioms aspect_one
#print axioms aspect_allowed
#print axioms aspect_free
