import Words
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! What is proved about ../sphere_spec.ml, word for word. This file knows Mathlib and Words.lean, and no file of the proofs, so nothing in those can
change how it is read. Nothing is opened, and each name is in full. `Asked.right`, `straight`,
`found`, `sure`, `counted` and `grows` are in Words.lean, which words.py writes, and stand with the same text in the contract of ../build.sh. -/

/-- The words of section 8 of the rule: the radius, the angle of a position in units of 10^-15 degrees, `h` and the distance in metres. -/
noncomputable def Asked.radius : ℝ := 6371008.8
noncomputable def Asked.rad (v : ℤ) : ℝ := v / (180 * 10 ^ 15) * Real.pi
noncomputable def Asked.h (x1 y1 x2 y2 : ℤ) : ℝ := (1 - Real.cos (Asked.rad y1 - Asked.rad y2)) / 2 +
  Real.cos (Asked.rad y1) * Real.cos (Asked.rad y2) * (1 - Real.cos (Asked.rad x1 - Asked.rad x2)) / 2
noncomputable def Asked.distance (x1 y1 x2 y2 : ℤ) : ℝ := 2 * Asked.radius * Real.arcsin (Real.sqrt (Asked.h x1 y1 x2 y2))
/-- The nearest whole number. -/
noncomputable def Asked.whole (d : ℝ) : ℤ := ⌊d + 1 / 2⌋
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
/-- State 1. `m` is the number of a facility and `n` the smallest of its class, which is sure for those that have it. Then the rounded distance of the
facility is not less than `n`, and it is `n` exactly when `m` is `n`. The contract proves `counted` for each facility of a class with this state. -/
def Asked.nearest_right : Prop := ∀ x y u v m n : ℤ, Asked.counted x y u v m n →
  n ≤ Asked.whole (Asked.distance x y u v) ∧ (Asked.whole (Asked.distance x y u v) = n ↔ m = n)
/-- The contract takes this as an argument. -/
def Asked.step_grows : Prop := ∀ d e : ℤ, Asked.grows d e
