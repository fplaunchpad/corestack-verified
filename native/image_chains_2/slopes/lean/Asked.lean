import Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! What is proved about ../cosine_spec.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in those can
change how it is read. Nothing is opened, and each name is in full. `Values.Vox` are the definitions that the translator has written in Defs.lean. -/

/-- The latitude `f`, in billionths of a degree, as an angle. -/
noncomputable def Asked.angle (f : ℤ) : ℝ := (f : ℝ) / 1000000000 * (Real.pi / 180)
/-- From the south to the north neighbour in m: two cells, with `per` cells in a degree and a degree of `degree` mm. -/
noncomputable def Asked.span (per degree : ℤ) : ℝ := 2 * (degree : ℝ) / (1000 * (per : ℝ))
/-- The square of the tangent of the slope. The cells are narrower by the cosine of the latitude from west to east. `x` is east - west and `y` north - south, in m. -/
noncomputable def Asked.slope_squared (f x y per degree : ℤ) : ℝ :=
  ((x : ℝ) / (Asked.span per degree * Real.cos (Asked.angle f))) ^ 2 + ((y : ℝ) / Asked.span per degree) ^ 2
/-- K of the rule, with the limit top / under. -/
noncomputable def Asked.room (y per degree top under : ℤ) : ℝ := (top : ℝ) / (under : ℝ) * Asked.span per degree ^ 2 - (y : ℝ) ^ 2
/-- What a question of the rule has. -/
def Asked.good (f per degree top under : ℤ) : Prop := -60000000000 ≤ f ∧ f ≤ 60000000000 ∧ 1 ≤ per ∧ 1 ≤ degree ∧ 1 ≤ top ∧ 1 ≤ under
/-- 0, 30, 45 and 60 degrees, north or south. -/
def Asked.listed (f : ℤ) : Prop := f = 0 ∨ f = 30000000000 ∨ f = -30000000000 ∨ f = 45000000000 ∨ f = -45000000000 ∨ f = 60000000000 ∨ f = -60000000000

/-- With 1 the real slope is at least the limit. -/
def Asked.steep_right : Prop := ∀ f x y per degree top under : ℤ, Asked.good f per degree top under → Values.Vox.decided f x y per degree top under = 1 →
  (top : ℝ) / (under : ℝ) ≤ Asked.slope_squared f x y per degree
/-- With 0 it is below. -/
def Asked.flat_right : Prop := ∀ f x y per degree top under : ℤ, Asked.good f per degree top under → Values.Vox.decided f x y per degree top under = 0 →
  Asked.slope_squared f x y per degree < (top : ℝ) / (under : ℝ)
/-- With any other number the latitude is none of the seven, K is above 0, and x^2 / K lies within 10^-30 of the square of the cosine, as the rule demands of reason 5. -/
def Asked.open_near : Prop := ∀ f x y per degree top under : ℤ, Asked.good f per degree top under → Values.Vox.decided f x y per degree top under ≠ 1 → Values.Vox.decided f x y per degree top under ≠ 0 →
  ¬ Asked.listed f ∧ 0 < Asked.room y per degree top under ∧ |(x : ℝ) ^ 2 / Asked.room y per degree top under - Real.cos (Asked.angle f) ^ 2| ≤ 1 / 10 ^ 30
/-- For any latitude but these seven the square of the cosine is no fraction. -/
def Asked.no_fraction : Prop := ∀ f : ℤ, -60000000000 ≤ f → f ≤ 60000000000 → ¬ Asked.listed f → ∀ q : ℚ, Real.cos (Asked.angle f) ^ 2 ≠ (q : ℝ)
/-- So for each question there is a distance such that any bounds of it that are closer decide: both say the same of the slope. -/
def Asked.closer_decides : Prop := ∀ f x y per degree top under : ℤ, Asked.good f per degree top under → ¬ Asked.listed f → ∃ d : ℝ, 0 < d ∧
  ∀ low high : ℝ, low ≤ Real.cos (Asked.angle f) ^ 2 → Real.cos (Asked.angle f) ^ 2 ≤ high → high - low < d →
    (low * Asked.room y per degree top under ≤ (x : ℝ) ^ 2 ↔ high * Asked.room y per degree top under ≤ (x : ℝ) ^ 2)
/-- And there the slope is never equal to the limit when the heights of west and east differ. -/
def Asked.never_equal : Prop := ∀ f x y per degree top under : ℤ, Asked.good f per degree top under → ¬ Asked.listed f → x ≠ 0 → Asked.slope_squared f x y per degree ≠ (top : ℝ) / (under : ℝ)
