import Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-! What is proved about ../values/pair_spec.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in those can
change how it is read. Nothing is opened, and each name is in full. `Values.Vox` are the definitions that translate.py has written in Defs.lean. -/

/-- The mean of tanh of the squares of n / m and p / q, with the scale a / b. -/
noncomputable def Asked.half_sum (n m p q a b : ℤ) : ℝ := (Real.tanh (((n : ℝ) / (m : ℝ)) ^ 2) + Real.tanh (((p : ℝ) / (q : ℝ)) ^ 2)) / 2 * (a : ℝ) / (b : ℝ)
/-- The nearest whole number, a half up. -/
noncomputable def Asked.nearest (v : ℝ) : ℤ := ⌊v + 1 / 2⌋
/-- What a question of the rule has: numbers under the fractions, and a scale in its range. -/
def Asked.good (m q a b : ℤ) : Prop := m ≠ 0 ∧ q ≠ 0 ∧ 1 ≤ a ∧ a ≤ 1000000000 ∧ 1 ≤ b ∧ b ≤ 1000000000

/-- The two figures always have the nearest number between them. -/
def Asked.pair_between : Prop := ∀ n m p q a b : ℤ, Asked.good m q a b →
  Values.Vox.low_pair n m p q a b ≤ Asked.nearest (Asked.half_sum n m p q a b) ∧ Asked.nearest (Asked.half_sum n m p q a b) ≤ Values.Vox.high_pair n m p q a b
/-- When both are one, it is the nearest number to the real half sum. -/
def Asked.pair_right : Prop := ∀ n m p q a b : ℤ, Asked.good m q a b → Values.Vox.low_pair n m p q a b = Values.Vox.high_pair n m p q a b →
  Values.Vox.low_pair n m p q a b = Asked.nearest (Asked.half_sum n m p q a b)
/-- When they differ, some k + 1/2 is within 10^-30 of the real number, as the rule demands of reason 5. -/
def Asked.pair_open : Prop := ∀ n m p q a b : ℤ, Asked.good m q a b → Values.Vox.low_pair n m p q a b ≠ Values.Vox.high_pair n m p q a b →
  ∃ k : ℤ, |Asked.half_sum n m p q a b - ((k : ℝ) + 1 / 2)| ≤ 1 / 10 ^ 30
/-- For one number that is taken twice it is the nearest number to its own tanh. -/
def Asked.pair_of_one : Prop := ∀ n m a b : ℤ, Asked.good m m a b → Values.Vox.low_pair n m n m a b = Values.Vox.high_pair n m n m a b →
  Values.Vox.low_pair n m n m a b = Asked.nearest (Real.tanh (((n : ℝ) / (m : ℝ)) ^ 2) * (a : ℝ) / (b : ℝ))
/-- The order of the squares is that of their tanh, so the two in the middle are the same. -/
def Asked.order_kept : Prop := ∀ n m p q : ℤ, ((n : ℝ) / (m : ℝ)) ^ 2 ≤ ((p : ℝ) / (q : ℝ)) ^ 2 ↔ Real.tanh (((n : ℝ) / (m : ℝ)) ^ 2) ≤ Real.tanh (((p : ℝ) / (q : ℝ)) ^ 2)
