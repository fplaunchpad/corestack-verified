import Defs
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! What is proved about ../curve_spec.ml and ../table_spec.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in
those can change how it is read. Nothing is opened, and each name is in full. `Spei.Vox` are the definitions that translate.py has written in Defs.lean. -/

/-- The normal distribution as the rule writes it. -/
noncomputable def Asked.N (z : ℝ) : ℝ := 1 / √(2 * Real.pi) * ∫ u in Set.Iic z, Real.exp (-u ^ 2 / 2)
/-- ln (N / (1 - N)), the big lambda of the rule. -/
noncomputable def Asked.lambda (z : ℝ) : ℝ := Real.log (Asked.N z / (1 - Asked.N z))
/-- The nearest whole number, a half up. -/
noncomputable def Asked.nearest (v : ℝ) : ℤ := ⌊v + 1 / 2⌋

/-- The three means of m sums, t, y and r. The total of the sums is b0, l2 is m (m - 1) L2, and l3 is m (m - 1) (m - 2) L3; s is the sum of the month. -/
noncomputable def Asked.mean (m b0 : ℤ) : ℝ := (b0 : ℝ) / (m : ℝ)
noncomputable def Asked.second (m l2 : ℤ) : ℝ := (l2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
noncomputable def Asked.third (m l3 : ℤ) : ℝ := (l3 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2))
noncomputable def Asked.t (m l2 l3 : ℤ) : ℝ := Asked.third m l3 / Asked.second m l2
noncomputable def Asked.y (m s b0 l2 : ℤ) : ℝ := ((s : ℝ) - Asked.mean m b0) / Asked.second m l2
noncomputable def Asked.r (m s b0 l2 l3 : ℤ) : ℝ := 1 + Asked.t m l2 l3 * Asked.y m s b0 l2
/-- E of the rule, for r above 0. -/
noncomputable def Asked.exponent (m s b0 l2 l3 : ℤ) : ℝ :=
  if Asked.t m l2 l3 = 0 then Asked.y m s b0 l2
  else (Real.log (Real.pi * Asked.t m l2 l3 / Real.sin (Real.pi * Asked.t m l2 l3)) + Real.log (Asked.r m s b0 l2 l3)) / Asked.t m l2 l3
/-- What the program gives for it. -/
def Asked.given (m s b0 l2 l3 : ℤ) : ℤ := Spei.Vox.exponent m s b0 l2 l3 (Spei.Vox.sine_for m l2 l3)
/-- The premise on the numbers of a month. for_lean of ../build.sh says that each month with an index has such numbers. -/
def Asked.month (m s b0 l2 l3 : ℤ) : Prop := 3 ≤ m ∧ 0 < l2 ∧ l2 ≤ 1000000000000000 ∧ (m - 2) * l2 ≤ 100000000000000000 ∧ |l3| < (m - 2) * l2 ∧
  |(m * s - b0) * (m - 1)| ≤ 10000000000000000

/-- The scale and the largest index. -/
def Asked.scale (a b far : ℤ) : Prop := 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ far ∧ far * b ≤ 8 * a
/-- The edge below the index k. -/
noncomputable def Asked.edge (a b k : ℤ) : ℝ := (2 * (k : ℝ) - 1) * (b : ℝ) / (2 * (a : ℝ))
/-- `g` is what the program has for the edge k above 0: by the two sums, or from the table when a is 100 b. -/
def Asked.edge_above (a b k g : ℤ) : Prop := 1 ≤ k ∧ (g = Spei.Vox.edge_by_sums ((2 * k - 1) * b) (2 * a) ∨
  (a = 100 * b ∧ ∃ v : ℤ, Spei.Vox.known_edges[(k - 1).toNat]? = some v ∧ g = v * 10000000000000000))
/-- For any k. The edge of k is that of 1 - k with the other sign. -/
def Asked.edge_given (a b k g : ℤ) : Prop := Asked.edge_above a b k g ∨ ∃ u : ℤ, Asked.edge_above a b (1 - k) u ∧ g = 0 - u

/-- N is the standard normal distribution of Mathlib. Each E has one z. -/
def Asked.normal_right : Prop := (∀ z : ℝ, Asked.N z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z) ∧
  (∀ v w : ℝ, v < w → Asked.lambda v < Asked.lambda w) ∧ (∀ e : ℝ, ∃! z : ℝ, Asked.lambda z = e)
/-- t, y and r from the whole numbers: t is between -1 and 1, and r and t have the signs of r_top and l3. -/
def Asked.curve_right : Prop := ∀ m s b0 l2 l3 : ℤ, Asked.month m s b0 l2 l3 →
  -1 < Asked.t m l2 l3 ∧ Asked.t m l2 l3 < 1 ∧ (0 < Asked.r m s b0 l2 l3 ↔ 0 < Spei.Vox.r_top m s b0 l2 l3) ∧
  (0 < Asked.t m l2 l3 ↔ 0 < l3) ∧ (Asked.t m l2 l3 = 0 ↔ l3 = 0)
/-- An edge that is reached is at most z, -/
def Asked.reached_right : Prop := ∀ (m s b0 l2 l3 a b far k g : ℤ) (z : ℝ), Asked.month m s b0 l2 l3 → 0 < Asked.r m s b0 l2 l3 → Asked.scale a b far →
  -far ≤ k → k ≤ far + 1 → Asked.edge_given a b k g → Asked.lambda z = Asked.exponent m s b0 l2 l3 →
  Spei.Vox.is_reached g (Asked.given m s b0 l2 l3) = true → Asked.edge a b k ≤ z
/-- one that is missed is above z, -/
def Asked.missed_right : Prop := ∀ (m s b0 l2 l3 a b far k g : ℤ) (z : ℝ), Asked.month m s b0 l2 l3 → 0 < Asked.r m s b0 l2 l3 → Asked.scale a b far →
  -far ≤ k → k ≤ far + 1 → Asked.edge_given a b k g → Asked.lambda z = Asked.exponent m s b0 l2 l3 →
  Spei.Vox.is_missed g (Asked.given m s b0 l2 l3) = true → z < Asked.edge a b k
/-- and one that is neither is far closer to E than the 10^-12 of the rule. -/
def Asked.open_right : Prop := ∀ m s b0 l2 l3 a b far k g : ℤ, Asked.month m s b0 l2 l3 → 0 < Asked.r m s b0 l2 l3 → Asked.scale a b far →
  -far ≤ k → k ≤ far + 1 → Asked.edge_given a b k g →
  Spei.Vox.is_reached g (Asked.given m s b0 l2 l3) = false → Spei.Vox.is_missed g (Asked.given m s b0 l2 l3) = false →
  |Asked.lambda (Asked.edge a b k) - Asked.exponent m s b0 l2 l3| ≤ 1 / 100000000000000
/-- So the index is right: when the edge of k is reached and that of k + 1 is missed, k is the nearest whole number to z a / b. -/
def Asked.index_right : Prop := ∀ (m s b0 l2 l3 a b far k g h : ℤ) (z : ℝ), Asked.month m s b0 l2 l3 → 0 < Asked.r m s b0 l2 l3 → Asked.scale a b far →
  -far ≤ k → k ≤ far → Asked.edge_given a b k g → Asked.edge_given a b (k + 1) h → Asked.lambda z = Asked.exponent m s b0 l2 l3 →
  Spei.Vox.is_reached g (Asked.given m s b0 l2 l3) = true → Spei.Vox.is_missed h (Asked.given m s b0 l2 l3) = true → k = Asked.nearest (z * (a : ℝ) / (b : ℝ))
/-- When the lowest edge is missed that number is below -far, and when the highest is reached it is above far. -/
def Asked.cut_right : Prop := ∀ (m s b0 l2 l3 a b far g : ℤ) (z : ℝ), Asked.month m s b0 l2 l3 → 0 < Asked.r m s b0 l2 l3 → Asked.scale a b far →
  Asked.lambda z = Asked.exponent m s b0 l2 l3 →
  (Asked.edge_given a b (-far) g → Spei.Vox.is_missed g (Asked.given m s b0 l2 l3) = true → Asked.nearest (z * (a : ℝ) / (b : ℝ)) < -far) ∧
  (Asked.edge_given a b (far + 1) g → Spei.Vox.is_reached g (Asked.given m s b0 l2 l3) = true → far < Asked.nearest (z * (a : ℝ) / (b : ℝ)))
