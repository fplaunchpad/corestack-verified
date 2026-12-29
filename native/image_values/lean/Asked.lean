import Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-! What is proved about ../tanh_spec.ml and ../root_plain.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in
those can change how it is read. Nothing is opened, and each name is in full. `Values.Vox` are the definitions that translate.py has written in Defs.lean. -/

/-- tanh of the square of n / m, with the scale a / b. -/
noncomputable def Asked.kernel (n m a b : ℤ) : ℝ := Real.tanh (((n : ℝ) / (m : ℝ)) ^ 2) * (a : ℝ) / (b : ℝ)
/-- The nearest whole number, a half up. -/
noncomputable def Asked.nearest (v : ℝ) : ℤ := ⌊v + 1 / 2⌋
/-- What a question of the rule has: a number under the fraction, and a scale in its range. -/
def Asked.good (m a b : ℤ) : Prop := m ≠ 0 ∧ 1 ≤ a ∧ a ≤ 1000000000 ∧ 1 ≤ b ∧ b ≤ 1000000000

/-- When both figures are one, it is the nearest number to the real tanh. -/
def Asked.kernel_right : Prop := ∀ n m a b : ℤ, Asked.good m a b → Values.Vox.low_figure n m a b = Values.Vox.high_figure n m a b →
  Values.Vox.low_figure n m a b = Asked.nearest (Asked.kernel n m a b)
/-- They always have the nearest number between them. -/
def Asked.kernel_between : Prop := ∀ n m a b : ℤ, Asked.good m a b →
  Values.Vox.low_figure n m a b ≤ Asked.nearest (Asked.kernel n m a b) ∧ Asked.nearest (Asked.kernel n m a b) ≤ Values.Vox.high_figure n m a b
/-- When they differ, some k + 1/2 is within 10^-30 of the real number, as the rule demands of reason 8. -/
def Asked.kernel_open : Prop := ∀ n m a b : ℤ, Asked.good m a b → Values.Vox.low_figure n m a b ≠ Values.Vox.high_figure n m a b →
  ∃ k : ℤ, |Asked.kernel n m a b - ((k : ℝ) + 1 / 2)| ≤ 1 / 10 ^ 30
/-- From 4 on for n / m they never differ. -/
def Asked.kernel_far : Prop := ∀ n m a b : ℤ, 16 * m ^ 2 ≤ n ^ 2 → Values.Vox.low_figure n m a b = Values.Vox.high_figure n m a b
/-- The real tanh grows with its argument and is below 1, and that of a square is at least 0. -/
def Asked.tanh_grows : Prop := (∀ x y : ℝ, x < y → Real.tanh x < Real.tanh y) ∧ (∀ x : ℝ, Real.tanh x < 1) ∧ (∀ x : ℝ, 0 ≤ Real.tanh (x ^ 2))
/-- So a decided figure is from 0 to the nearest number to a / b, and does not fall when n / m moves away from 0. -/
def Asked.kernel_range : Prop := ∀ n m a b : ℤ, Asked.good m a b → Values.Vox.low_figure n m a b = Values.Vox.high_figure n m a b →
  0 ≤ Values.Vox.low_figure n m a b ∧ Values.Vox.low_figure n m a b ≤ Asked.nearest ((a : ℝ) / (b : ℝ))
def Asked.kernel_grows : Prop := ∀ n m p q a b : ℤ, Asked.good m a b → Asked.good q a b → ((n : ℝ) / (m : ℝ)) ^ 2 ≤ ((p : ℝ) / (q : ℝ)) ^ 2 →
  Values.Vox.low_figure n m a b = Values.Vox.high_figure n m a b → Values.Vox.low_figure p q a b = Values.Vox.high_figure p q a b →
  Values.Vox.low_figure n m a b ≤ Values.Vox.low_figure p q a b
/-- The number that ../root_plain.ml calls right is the nearest number to the value with the real root: 2 p + 1 is d / g, and the number under the root u / g^2. -/
def Asked.root_right : Prop := ∀ a b d g u k : ℤ, 0 < a → 0 < b → 0 < g → 0 ≤ u →
  (Values.Vox.is_largest a b d g u k = true ↔ k = Asked.nearest (((d : ℝ) / (g : ℝ) - Real.sqrt ((u : ℝ) / (g : ℝ) ^ 2)) / 2 * (a : ℝ) / (b : ℝ)))

/-- The value of a band is p / s, and q / r for the second. D of the rule, from both. -/
noncomputable def Asked.apart (p s q r : ℤ) : ℝ := ((p : ℝ) / (s : ℝ) - (q : ℝ) / (r : ℝ)) / ((p : ℝ) / (s : ℝ) + (q : ℝ) / (r : ℝ))
/-- S of the rule, the number under the root. -/
noncomputable def Asked.under_root (p s q r : ℤ) : ℝ := (2 * ((p : ℝ) / (s : ℝ)) + 1) ^ 2 - 8 * ((p : ℝ) / (s : ℝ) - (q : ℝ) / (r : ℝ))
/-- The whole numbers that ../root_plain.ml makes of two bands are D, 2 p + 1 and S, each as a fraction, and they are 0 or below 0 when those are. -/
def Asked.bands_right : Prop := ∀ p s q r : ℤ, 0 < s → 0 < r →
  (Values.Vox.top_less p s q r : ℝ) / (Values.Vox.top_plus p s q r : ℝ) = Asked.apart p s q r ∧
  (Values.Vox.top_plus p s q r = 0 ↔ (p : ℝ) / (s : ℝ) + (q : ℝ) / (r : ℝ) = 0) ∧
  (Values.Vox.top_wide p s r : ℝ) / (Values.Vox.low_both s r : ℝ) = 2 * ((p : ℝ) / (s : ℝ)) + 1 ∧
  (Values.Vox.top_square p s q r : ℝ) / (Values.Vox.low_both s r : ℝ) ^ 2 = Asked.under_root p s q r ∧
  (Values.Vox.top_square p s q r < 0 ↔ Asked.under_root p s q r < 0) ∧ 0 < Values.Vox.low_both s r
/-- So the figure of `kernel` is the nearest number to tanh(D^2) a / b for the values of both bands, -/
def Asked.kernel_of_bands : Prop := ∀ p s q r a b : ℤ, 0 < s → 0 < r → Asked.good (Values.Vox.top_plus p s q r) a b →
  Values.Vox.low_figure (Values.Vox.top_less p s q r) (Values.Vox.top_plus p s q r) a b = Values.Vox.high_figure (Values.Vox.top_less p s q r) (Values.Vox.top_plus p s q r) a b →
  Values.Vox.low_figure (Values.Vox.top_less p s q r) (Values.Vox.top_plus p s q r) a b = Asked.nearest (Real.tanh (Asked.apart p s q r ^ 2) * (a : ℝ) / (b : ℝ))
/-- and that of `modified` to (2 p + 1 - the root of S) / 2 a / b. -/
def Asked.root_of_bands : Prop := ∀ p s q r a b k : ℤ, 0 < s → 0 < r → 0 < a → 0 < b → 0 ≤ Asked.under_root p s q r →
  (Values.Vox.is_largest a b (Values.Vox.top_wide p s r) (Values.Vox.low_both s r) (Values.Vox.top_square p s q r) k = true ↔
    k = Asked.nearest ((2 * ((p : ℝ) / (s : ℝ)) + 1 - Real.sqrt (Asked.under_root p s q r)) / 2 * (a : ℝ) / (b : ℝ)))
