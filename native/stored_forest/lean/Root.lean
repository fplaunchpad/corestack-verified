import Mathlib.Analysis.Real.Sqrt

/-! Feature 0 of rule_8.md, with the real root. `Root.at_most` is the text of root_spec.ml in the signs of Lean: check.py compares the two. -/

def Root.at_most (red near limit : ℤ) : Prop := let s := (2 * near + 1) * 1000000000 - 2 * limit; s ≤ 0 ∨ s * s ≤ ((2 * near - 1) * (2 * near - 1) + 8 * red) * 1000000000000000000

/-- The feature as the table of the rule has it, for B4 = red and B5 = near. -/
noncomputable def Root.feature (red near : ℤ) : ℝ := (2 * (near : ℝ) + 1 - Real.sqrt ((2 * (near : ℝ) + 1) ^ 2 - 8 * ((near : ℝ) - (red : ℝ)))) / 2

/-- For stored numbers, which are never below 0, the text decides whether the feature is at most the limit, which is in billionths. -/
def Root.asked : Prop := ∀ red near limit : ℤ, 0 ≤ red → (Root.at_most red near limit ↔ Root.feature red near ≤ (limit : ℝ) / 10 ^ 9)

/-- The number below the root is never below 0, so the root is a real one. -/
def Root.never_below_0 : Prop := ∀ red near : ℤ, 0 ≤ red → 0 ≤ (2 * (near : ℝ) + 1) ^ 2 - 8 * ((near : ℝ) - (red : ℝ))

theorem Root.under (red near : ℤ) (h : 0 ≤ red) : 0 ≤ (2 * (near : ℝ) + 1) ^ 2 - 8 * ((near : ℝ) - (red : ℝ)) := by
  have r : (0 : ℝ) ≤ red := by exact_mod_cast h
  nlinarith [sq_nonneg (2 * (near : ℝ) - 1)]

theorem Root.proved_never_below_0 : Root.never_below_0 := fun red near h => Root.under red near h

theorem Root.proved : Root.asked := by
  intro red near limit h
  have u := Root.under red near h
  unfold Root.at_most Root.feature
  generalize e : ((2 : ℝ) * near + 1) ^ 2 - 8 * ((near : ℝ) - red) = d at u
  have c : ((((2 * near - 1) * (2 * near - 1) + 8 * red) * 1000000000000000000 : ℤ) : ℝ) = d * (10 ^ 9) ^ 2 := by rw [← e]; push_cast; ring
  have s : (((2 * near + 1) * 1000000000 - 2 * limit : ℤ) : ℝ) = (2 * (near : ℝ) + 1 - 2 * ((limit : ℝ) / 10 ^ 9)) * 10 ^ 9 := by push_cast; ring
  have k : ((2 * (near : ℝ) + 1 - Real.sqrt d) / 2 ≤ (limit : ℝ) / 10 ^ 9) ↔ 2 * (near : ℝ) + 1 - 2 * ((limit : ℝ) / 10 ^ 9) ≤ Real.sqrt d := by constructor <;> intro g <;> linarith
  rw [k]
  generalize 2 * (near : ℝ) + 1 - 2 * ((limit : ℝ) / 10 ^ 9) = x at s
  have a : ((2 * near + 1) * 1000000000 - 2 * limit ≤ 0) ↔ x ≤ 0 := by
    rw [← Int.cast_nonpos (R := ℝ), s]; constructor <;> intro g <;> nlinarith
  have b : (((2 * near + 1) * 1000000000 - 2 * limit) * ((2 * near + 1) * 1000000000 - 2 * limit) ≤ ((2 * near - 1) * (2 * near - 1) + 8 * red) * 1000000000000000000) ↔ x ^ 2 ≤ d := by
    rw [← Int.cast_le (R := ℝ), c, Int.cast_mul, s]; constructor <;> intro g <;> nlinarith
  simp only []
  rw [a, b]
  constructor
  · rintro (g | g)
    · exact g.trans (Real.sqrt_nonneg d)
    · exact Real.le_sqrt_of_sq_le g
  · intro g
    by_cases z : x ≤ 0
    · exact Or.inl z
    · exact Or.inr ((Real.le_sqrt (not_le.1 z).le u).1 g)
