import Results
/-- The premise of the statements is met by each cell of each grid of the rule, and its centre is at none of the seven latitudes. -/
theorem met (per edge row degree top under : ℤ) (a : 1 ≤ per) (_b : -59 ≤ edge) (c : edge ≤ 60) (d : 0 ≤ row) (e : row < (edge + 60) * per) (f : 1 ≤ degree) (g : 1 ≤ top) (h : 1 ≤ under) :
    Asked.good (2 * per * edge - (2 * row + 1)) (2 * per) per degree top under ∧ ¬ Asked.listed (2 * per * edge - (2 * row + 1)) (2 * per) := by
  refine ⟨⟨by omega, by nlinarith, by nlinarith, a, f, g, h⟩, Results.never_there per edge row a⟩
/-- The angle is that of the latitude edge - (2 row + 1) / (2 per). -/
theorem centre (per edge row : ℤ) (a : 1 ≤ per) : Asked.angle (2 * per * edge - (2 * row + 1)) (2 * per) = ((edge : ℝ) - (2 * (row : ℝ) + 1) / (2 * (per : ℝ))) * (Real.pi / 180) := by
  have k : (per : ℝ) ≠ 0 := by have : (0 : ℝ) < per := by exact_mod_cast (by omega : 0 < per)
                               exact this.ne'
  unfold Asked.angle; push_cast; field_simp
/-- So with 1 or 0 the answer is the comparison of the rule itself, x^2 + y^2 c with t s^2 c. -/
theorem rule_line (n m x y per degree top under : ℤ) (g : Asked.good n m per degree top under) (e : Values.Vox.decided n m x y per degree top under = 1 ∨ Values.Vox.decided n m x y per degree top under = 0) :
    Values.Vox.decided n m x y per degree top under = 1 ↔ (top : ℝ) / under ≤ Asked.slope_squared n m x y per degree := by
  constructor
  · exact Results.steep_right n m x y per degree top under g
  · intro h; rcases e with e | e
    · exact e
    · exact absurd h (not_le.2 (Results.flat_right n m x y per degree top under g e))
