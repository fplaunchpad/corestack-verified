import Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! What is proved about ../cosine_spec.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in those can
change how it is read. Nothing is opened, and each name is in full. `Values.Vox` are the definitions that the translator has written in Defs.lean. -/

/-- The latitude of `n / m` degrees as an angle. -/
noncomputable def Asked.angle (n m : ℤ) : ℝ := (n : ℝ) / (m : ℝ) * (Real.pi / 180)
/-- From the south to the north neighbour in m: two cells, with `per` cells in a degree and a degree of `degree` mm. -/
noncomputable def Asked.span (per degree : ℤ) : ℝ := 2 * (degree : ℝ) / (1000 * (per : ℝ))
/-- The square of the tangent of the slope. The cells are narrower by the cosine of the latitude from west to east. `x` is east - west and `y` north - south, in m. -/
noncomputable def Asked.slope_squared (n m x y per degree : ℤ) : ℝ :=
  ((x : ℝ) / (Asked.span per degree * Real.cos (Asked.angle n m))) ^ 2 + ((y : ℝ) / Asked.span per degree) ^ 2
/-- K of the rule, with the limit top / under. -/
noncomputable def Asked.room (y per degree top under : ℤ) : ℝ := (top : ℝ) / (under : ℝ) * Asked.span per degree ^ 2 - (y : ℝ) ^ 2
/-- What a question of the rule has. -/
def Asked.good (n m per degree top under : ℤ) : Prop := 1 ≤ m ∧ -60 * m ≤ n ∧ n ≤ 60 * m ∧ 1 ≤ per ∧ 1 ≤ degree ∧ 1 ≤ top ∧ 1 ≤ under
/-- 0, 30, 45 and 60 degrees, north or south. -/
def Asked.listed (n m : ℤ) : Prop := n = 0 ∨ n = 30 * m ∨ n = -30 * m ∨ n = 45 * m ∨ n = -45 * m ∨ n = 60 * m ∨ n = -60 * m

/-- With 1 the real slope is at least the limit. -/
def Asked.steep_right : Prop := ∀ n m x y per degree top under : ℤ, Asked.good n m per degree top under → Values.Vox.decided n m x y per degree top under = 1 →
  (top : ℝ) / (under : ℝ) ≤ Asked.slope_squared n m x y per degree
/-- With 0 it is below. -/
def Asked.flat_right : Prop := ∀ n m x y per degree top under : ℤ, Asked.good n m per degree top under → Values.Vox.decided n m x y per degree top under = 0 →
  Asked.slope_squared n m x y per degree < (top : ℝ) / (under : ℝ)
/-- With any other number K is above 0, and x^2 / K lies within 10^-30 of the square of the cosine, as the rule demands of reason 5. -/
def Asked.open_near : Prop := ∀ n m x y per degree top under : ℤ, Asked.good n m per degree top under → Values.Vox.decided n m x y per degree top under ≠ 1 → Values.Vox.decided n m x y per degree top under ≠ 0 →
  0 < Asked.room y per degree top under ∧ |(x : ℝ) ^ 2 / Asked.room y per degree top under - Real.cos (Asked.angle n m) ^ 2| ≤ 1 / 10 ^ 30
/-- The centre of the cell in row `row` of a grid with `per` cells in a degree, whose north edge is at `edge` degrees, has the latitude edge - (2 row + 1) / (2 per). It is none of these. -/
def Asked.never_there : Prop := ∀ per edge row : ℤ, 1 ≤ per → ¬ Asked.listed (2 * per * edge - (2 * row + 1)) (2 * per)
/-- For any latitude but these seven the square of the cosine is no fraction. -/
def Asked.no_fraction : Prop := ∀ n m : ℤ, 1 ≤ m → -60 * m ≤ n → n ≤ 60 * m → ¬ Asked.listed n m → ∀ q : ℚ, Real.cos (Asked.angle n m) ^ 2 ≠ (q : ℝ)
/-- So for each question there is a distance such that any bounds of it that are closer decide: both say the same of the slope. -/
def Asked.closer_decides : Prop := ∀ n m x y per degree top under : ℤ, Asked.good n m per degree top under → ¬ Asked.listed n m → ∃ d : ℝ, 0 < d ∧
  ∀ low high : ℝ, low ≤ Real.cos (Asked.angle n m) ^ 2 → Real.cos (Asked.angle n m) ^ 2 ≤ high → high - low < d →
    (low * Asked.room y per degree top under ≤ (x : ℝ) ^ 2 ↔ high * Asked.room y per degree top under ≤ (x : ℝ) ^ 2)
/-- And there the slope is never equal to the limit when the heights of west and east differ. -/
def Asked.never_equal : Prop := ∀ n m x y per degree top under : ℤ, Asked.good n m per degree top under → ¬ Asked.listed n m → x ≠ 0 → Asked.slope_squared n m x y per degree ≠ (top : ℝ) / (under : ℝ)
/-- Each cell that the rule allows is a good question: with its grid, row, degree and limit in their ranges, the centre has a latitude of which all of the above speaks, and it is none of the seven. -/
def Asked.cells_good : Prop := ∀ per edge row degree top under : ℤ, 1 ≤ per → -59 ≤ edge → edge ≤ 60 → 0 ≤ row → row < (edge + 60) * per → 1 ≤ degree → 1 ≤ top → 1 ≤ under →
  Asked.good (2 * per * edge - (2 * row + 1)) (2 * per) per degree top under ∧ ¬ Asked.listed (2 * per * edge - (2 * row + 1)) (2 * per)
/-- The angle is that of the latitude edge - (2 row + 1) / (2 per) degrees. -/
def Asked.at_centre : Prop := ∀ per edge row : ℤ, 1 ≤ per → Asked.angle (2 * per * edge - (2 * row + 1)) (2 * per) = ((edge : ℝ) - (2 * (row : ℝ) + 1) / (2 * (per : ℝ))) * (Real.pi / 180)
/-- So for each cell that the rule allows, an answer of 1 or 0 says whether the real slope at that latitude is at least the limit. -/
def Asked.cell_right : Prop := ∀ per edge row x y degree top under : ℤ, 1 ≤ per → -59 ≤ edge → edge ≤ 60 → 0 ≤ row → row < (edge + 60) * per → 1 ≤ degree → 1 ≤ top → 1 ≤ under →
  Values.Vox.decided (2 * per * edge - (2 * row + 1)) (2 * per) x y per degree top under = 1 ∨ Values.Vox.decided (2 * per * edge - (2 * row + 1)) (2 * per) x y per degree top under = 0 →
  (Values.Vox.decided (2 * per * edge - (2 * row + 1)) (2 * per) x y per degree top under = 1 ↔ (top : ℝ) / (under : ℝ) ≤
    ((x : ℝ) / (Asked.span per degree * Real.cos (((edge : ℝ) - (2 * (row : ℝ) + 1) / (2 * (per : ℝ))) * (Real.pi / 180)))) ^ 2 + ((y : ℝ) / Asked.span per degree) ^ 2)
