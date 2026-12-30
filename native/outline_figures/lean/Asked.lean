import Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! What is proved about ../pi_spec.ml, word for word. This file knows Mathlib and Defs.lean, which translate.py writes, and no file of the proofs, so nothing in
those can change how it is read. Nothing is opened, and each name is in full. -/

/-- Pi lies between the two numbers of the program. -/
def Asked.pi_between : Prop := (Vox.pi_low : ℝ) / Vox.pi_unit < Real.pi ∧ Real.pi < (Vox.pi_high : ℝ) / Vox.pi_unit
/-- The numbers that the rule allows: 0, and each `k` from 1 on with (2k - 1)² π A 10^6 at most 100 P². -/
def Asked.allowed (p a k : ℤ) : Prop := k = 0 ∨ (1 ≤ k ∧ (2 * (k : ℝ) - 1) ^ 2 * Real.pi * a * 10 ^ 6 ≤ 100 * (p : ℝ) ^ 2)
/-- A number that is round for the program is the largest of these. With P in thousandths of a mm and A in square centimetres it is also P over the perimeter of the
circle that has the area A, in hundredths and rounded, and a half would go up: that perimeter is 2 √(π A) centimetres, and a centimetre has 10,000 of the thousandths. -/
def Asked.round_right : Prop := ∀ p a k : ℤ, 0 ≤ p → 1 ≤ a → Vox.is_round p a k →
  IsGreatest {j : ℤ | Asked.allowed p a j} k ∧ k = ⌊100 * ((p : ℝ) / (10000 * (2 * Real.sqrt (Real.pi * a)))) + 1 / 2⌋
