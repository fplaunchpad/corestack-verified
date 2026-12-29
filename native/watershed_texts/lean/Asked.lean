import Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! What is proved about ../numbers_spec.ml, word for word. This file knows Mathlib and Defs.lean, which translate.py writes, and no file of the
proofs, so nothing in those can change how it is read. Nothing is opened, and each name is in full. -/

/-- Section 4. Pi lies between the two numbers of the program. -/
def Asked.pi_between : Prop := (Vox.pi_low : ℝ) / Vox.pi_unit < Real.pi ∧ Real.pi < (Vox.pi_high : ℝ) / Vox.pi_unit
/-- The numbers that the rule allows: 0, and each `k` from 1 on with (2k - 1)² π A at most 100 P². -/
def Asked.allowed (p a k : ℤ) : Prop := k = 0 ∨ (1 ≤ k ∧ (2 * (k : ℝ) - 1) ^ 2 * Real.pi * a ≤ 100 * (p : ℝ) ^ 2)
/-- A number that is round for the program is the largest of these. With P in millimetres and A in square centimetres it is also P over the perimeter
of the circle in hundredths, rounded, and a half would go up. -/
def Asked.round_right : Prop := ∀ p a k : ℤ, 0 ≤ p → 1 ≤ a → Vox.is_round p a k →
  IsGreatest {j : ℤ | Asked.allowed p a j} k ∧ k = ⌊10 * (p : ℝ) / (2 * Real.sqrt (Real.pi * a)) + 1 / 2⌋

/-- Section 7. A term of the divergence, for a share `x` of the one list and `y` of the other: x ln (x / m), where m is their mean. The logarithm of
Mathlib is 0 at 0, so that a term with x = 0 is 0. -/
noncomputable def Asked.part (x y : ℝ) : ℝ := x * Real.log (x / ((x + y) / 2))
/-- The divergence of two lists of five numbers. Each is divided by the sum of its list. -/
noncomputable def Asked.divergence (a b : Fin 5 → ℤ) : ℝ :=
  1 / 2 * ∑ i, Asked.part ((a i : ℝ) / ((∑ j, a j : ℤ) : ℝ)) ((b i : ℝ) / ((∑ j, b j : ℤ) : ℝ)) +
  1 / 2 * ∑ i, Asked.part ((b i : ℝ) / ((∑ j, b j : ℤ) : ℝ)) ((a i : ℝ) / ((∑ j, a j : ℤ) : ℝ))
/-- The shares of the rule: from 0 to 1,000,000, and not all 0. -/
def Asked.shares (a : Fin 5 → ℤ) : Prop := (∀ i, 0 ≤ a i ∧ a i ≤ 1000000) ∧ 0 < ∑ i, a i
/-- What the program works out for them and a limit in millionths. -/
def Asked.answer (a b : Fin 5 → ℤ) (limit : ℤ) : ℤ := Vox.verdict (a 0) (a 1) (a 2) (a 3) (a 4) (b 0) (b 1) (b 2) (b 3) (b 4) limit
/-- 1 says that the divergence is above the limit, and 0 that it is below. -/
def Asked.verdict_one : Prop := ∀ (a b : Fin 5 → ℤ) (limit : ℤ), Asked.shares a → Asked.shares b → Asked.answer a b limit = 1 →
  (limit : ℝ) / 1000000 < Asked.divergence a b
def Asked.verdict_zero : Prop := ∀ (a b : Fin 5 → ℤ) (limit : ℤ), Asked.shares a → Asked.shares b → Asked.answer a b limit = 0 →
  Asked.divergence a b < (limit : ℝ) / 1000000
/-- When it is neither, the two are less than 10^-109 apart. -/
def Asked.verdict_near : Prop := ∀ (a b : Fin 5 → ℤ) (limit : ℤ), Asked.shares a → Asked.shares b → Asked.answer a b limit = 2 →
  |Asked.divergence a b - (limit : ℝ) / 1000000| < 1 / 10 ^ 109
def Asked.verdict_all : Prop := ∀ (a b : Fin 5 → ℤ) (limit : ℤ), Asked.answer a b limit = 1 ∨ Asked.answer a b limit = 0 ∨ Asked.answer a b limit = 2
/-- The divergence is never below 0, and it is above 0 exactly when some share is another part of its list than the one beside it. -/
def Asked.differ_at_zero : Prop := ∀ a b : Fin 5 → ℤ, Asked.shares a → Asked.shares b →
  0 ≤ Asked.divergence a b ∧ (0 < Asked.divergence a b ↔ ∃ i, a i * ∑ j, b j ≠ b i * ∑ j, a j)
