import Defs
import Mathlib.Analysis.Real.Sqrt

/-! What is proved about ../root_plain.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in those can change how
it is read. Nothing is opened, and each name is in full. `Gaps.Vox` are the definitions that translate.py has written in Defs.lean. -/

/-- A quarter: the squared distance n is at least 1. It is empty, with 0 for t and m, or has the value t / m. -/
def Asked.quarter (t m n : ℤ) : Prop := 1 ≤ n ∧ ((m = 0 ∧ t = 0) ∨ 1 ≤ m)
/-- 1 / √n, and 0 for an empty quarter. -/
noncomputable def Asked.weight (m n : ℤ) : ℝ := if m = 0 then 0 else 1 / Real.sqrt (n : ℝ)
/-- The value of a gap: (Σ v / √n) / (Σ 1 / √n) over the quarters that are not empty. -/
noncomputable def Asked.value (t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 : ℤ) : ℝ :=
  ((t1 : ℝ) / (m1 : ℝ) * Asked.weight m1 n1 + (t2 : ℝ) / (m2 : ℝ) * Asked.weight m2 n2 + (t3 : ℝ) / (m3 : ℝ) * Asked.weight m3 n3 + (t4 : ℝ) / (m4 : ℝ) * Asked.weight m4 n4) /
    (Asked.weight m1 n1 + Asked.weight m2 n2 + Asked.weight m3 n3 + Asked.weight m4 n4)
/-- What the sign that the rule asks for is about: Σ c / √n with c = 2 a v - (2 k - 1) b. -/
noncomputable def Asked.sum (a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 : ℤ) : ℝ :=
  (2 * (a : ℝ) * ((t1 : ℝ) / (m1 : ℝ)) - (2 * (k : ℝ) - 1) * (b : ℝ)) * Asked.weight m1 n1 + (2 * (a : ℝ) * ((t2 : ℝ) / (m2 : ℝ)) - (2 * (k : ℝ) - 1) * (b : ℝ)) * Asked.weight m2 n2 +
    (2 * (a : ℝ) * ((t3 : ℝ) / (m3 : ℝ)) - (2 * (k : ℝ) - 1) * (b : ℝ)) * Asked.weight m3 n3 + (2 * (a : ℝ) * ((t4 : ℝ) / (m4 : ℝ)) - (2 * (k : ℝ) - 1) * (b : ℝ)) * Asked.weight m4 n4

/-- The decision of ../root_plain.ml is the sign of this real sum, an equality with 0 included. -/
def Asked.sum_right : Prop := ∀ a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 : ℤ,
  Asked.quarter t1 m1 n1 → Asked.quarter t2 m2 n2 → Asked.quarter t3 m3 n3 → Asked.quarter t4 m4 n4 →
  (Gaps.Vox.reaches a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 = true ↔ 0 ≤ Asked.sum a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4)
/-- The number that ../root_plain.ml calls the largest is the nearest whole number to the value of the gap times a / b, a half up. -/
def Asked.largest_right : Prop := ∀ a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 : ℤ, 1 ≤ a → 1 ≤ b →
  Asked.quarter t1 m1 n1 → Asked.quarter t2 m2 n2 → Asked.quarter t3 m3 n3 → Asked.quarter t4 m4 n4 → ¬(m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0) →
  (Gaps.Vox.is_largest a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 = true ↔ k = ⌊Asked.value t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 * (a : ℝ) / (b : ℝ) + 1 / 2⌋)
/-- Below a number that is reached each one is. This is the type `falls` of ../rule_laws.ml, which its theorem on one answer asks for. -/
def Asked.falls : Prop := ∀ a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h : ℤ, 1 ≤ a → 1 ≤ b →
  Asked.quarter t1 m1 n1 → Asked.quarter t2 m2 n2 → Asked.quarter t3 m3 n3 → Asked.quarter t4 m4 n4 → k ≤ h →
  Gaps.Vox.reaches a b h t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 = true → Gaps.Vox.reaches a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 = true
