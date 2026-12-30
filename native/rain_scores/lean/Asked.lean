import Defs
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF

/-! What is proved about ../bounds_spec.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in those can change how it is
read. Nothing is opened, and each name is in full. `Spei.Vox` are the definitions that translate.py has written in Defs.lean. The only ones that are named here are
is_question and is_answer. The rest of this file is `gamma` of section 2 of rule_7.md over the real numbers. `l` are the totals of the past windows, dry ones too,
`x` is the total of the window that is asked for, and the scale is a / b. -/

/-- The past totals above 0. -/
def Asked.wet (l : List ℤ) : List ℤ := l.filter (fun p => decide (0 < p))
/-- The share of the past windows without rain. -/
noncomputable def Asked.dry (l : List ℤ) : ℝ := ((l.length : ℝ) - ((Asked.wet l).length : ℝ)) / (l.length : ℝ)
/-- The mean of the wet totals. -/
noncomputable def Asked.mean (l : List ℤ) : ℝ := ((Asked.wet l).sum : ℝ) / ((Asked.wet l).length : ℝ)
/-- The logarithm of the mean less the mean of the logarithms. -/
noncomputable def Asked.g (l : List ℤ) : ℝ := Real.log (Asked.mean l) - ((Asked.wet l).map (fun p : ℤ => Real.log (p : ℝ))).sum / ((Asked.wet l).length : ℝ)
noncomputable def Asked.shape (l : List ℤ) : ℝ := (1 + √(1 + 4 * Asked.g l / 3)) / (4 * Asked.g l)
/-- The gamma function. -/
noncomputable def Asked.Gamma (a : ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t)
/-- The gamma distribution with this shape and this mean, at x. -/
noncomputable def Asked.G (x : ℤ) (l : List ℤ) : ℝ :=
  if 0 < x then 1 / Asked.Gamma (Asked.shape l) * ∫ t in (0 : ℝ)..(Asked.shape l * (x : ℝ) / Asked.mean l), t ^ (Asked.shape l - 1) * Real.exp (-t) else 0
/-- H of the rule, with its cut. -/
noncomputable def Asked.H (x : ℤ) (l : List ℤ) : ℝ := min (max (Asked.dry l + (1 - Asked.dry l) * Asked.G x l) (1 / 1000000)) (999999 / 1000000)
/-- The normal distribution as the rule writes it. -/
noncomputable def Asked.N (z : ℝ) : ℝ := 1 / √(2 * Real.pi) * ∫ u in Set.Iic z, Real.exp (-u ^ 2 / 2)
/-- The nearest whole number, a half up. -/
noncomputable def Asked.nearest (v : ℝ) : ℤ := ⌊v + 1 / 2⌋
/-- The edge below the index k. -/
noncomputable def Asked.edge (a b k : ℤ) : ℝ := (2 * (k : ℝ) - 1) * (b : ℝ) / (2 * (a : ℝ))

/-- The premise says this: a and b are from 1 to 10^9, all totals from 0 to 10^24, there are at most 200, and two of the wet ones differ. -/
def Asked.question_right : Prop := ∀ (a b x : ℤ) (l : List ℤ), Spei.Vox.is_question a b x l = true ↔
  (1 ≤ a ∧ a ≤ 1000000000 ∧ 1 ≤ b ∧ b ≤ 1000000000) ∧ (0 ≤ x ∧ x ≤ 1000000000000000000000000) ∧ (∀ p ∈ l, 0 ≤ p ∧ p ≤ 1000000000000000000000000) ∧ l.length ≤ 200 ∧
    ∃ p ∈ l, ∃ r ∈ l, 0 < p ∧ 0 < r ∧ p ≠ r
/-- N is the standard normal distribution of Mathlib, and each number between 0 and 1 is N of exactly one z. -/
def Asked.normal_right : Prop := (∀ z : ℝ, Asked.N z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z) ∧ ∀ h : ℝ, 0 < h → h < 1 → ∃! z : ℝ, Asked.N z = h
/-- The shape is the positive number with 12 g a² = 6 a + 1, where g is above 0, and G is the gamma distribution of Mathlib with this shape, whose second number is the shape
divided by the mean. -/
def Asked.gamma_right : Prop := ∀ (a b x : ℤ) (l : List ℤ), Spei.Vox.is_question a b x l = true →
  0 < Asked.g l ∧ 0 < Asked.shape l ∧ 12 * Asked.g l * Asked.shape l ^ 2 = 6 * Asked.shape l + 1 ∧
    (0 < x → Asked.G x l = ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure (Asked.shape l) (Asked.shape l / Asked.mean l)) (x : ℝ))
/-- What ../bounds_spec.ml calls the answer is that of the rule. With reason 0 the index is the nearest whole number to z a / b for the z with N(z) = H. With any other
number the reason is 5, and then there is rain and the shape is below 1 or above 10,000, or some edge has N within 10^-12 of H. -/
def Asked.answer_right : Prop := ∀ (a b x : ℤ) (l : List ℤ) (k why : ℤ), Spei.Vox.is_question a b x l = true → Spei.Vox.is_answer a b x l k why = true →
  (why = 0 ∧ ∃ z : ℝ, Asked.N z = Asked.H x l ∧ k = Asked.nearest (z * (a : ℝ) / (b : ℝ))) ∨
  (why = 5 ∧ ((0 < x ∧ (Asked.shape l < 1 ∨ 10000 < Asked.shape l)) ∨ ∃ j : ℤ, |Asked.N (Asked.edge a b j) - Asked.H x l| ≤ 1 / 1000000000000))
/-- No other answer is right, with the limit of the scale that the rule has. So a question that has an index has no reason 5, and one with reason 5 no index. -/
def Asked.one_right : Prop := ∀ (a b x : ℤ) (l : List ℤ) (k why m how : ℤ), Spei.Vox.is_question a b x l = true → a ≤ 1000 * b → Spei.Vox.is_answer a b x l k why = true →
  Spei.Vox.is_answer a b x l m how = true → why = how ∧ (why = 0 → k = m)

/-! For a reader: three laws about the index alone, for lists of any length up to 200. `k` and `m` are the indices of two questions. -/

/-- More rain in the window never has a smaller index. -/
def Asked.more_right : Prop := ∀ (a b x y : ℤ) (l : List ℤ) (k m : ℤ), Spei.Vox.is_question a b x l = true → Spei.Vox.is_question a b y l = true → x ≤ y →
  Spei.Vox.is_answer a b x l k 0 = true → Spei.Vox.is_answer a b y l m 0 = true → k ≤ m
/-- One more past window without rain never lowers the index. -/
def Asked.dry_right : Prop := ∀ (a b x : ℤ) (l : List ℤ) (k m : ℤ), Spei.Vox.is_question a b x l = true → Spei.Vox.is_question a b x (0 :: l) = true →
  Spei.Vox.is_answer a b x l k 0 = true → Spei.Vox.is_answer a b x (0 :: l) m 0 = true → k ≤ m
/-- All totals times one number have the same index. -/
def Asked.times_right : Prop := ∀ (a b x c : ℤ) (l : List ℤ) (k m : ℤ), 0 < c → Spei.Vox.is_question a b x l = true → Spei.Vox.is_question a b (c * x) (l.map (fun p : ℤ => c * p)) = true →
  Spei.Vox.is_answer a b x l k 0 = true → Spei.Vox.is_answer a b (c * x) (l.map (fun p : ℤ => c * p)) m 0 = true → k = m
/-- The last four in the words of ../proved_spec.ml, which is what the laws of Vox take from here. -/
def Asked.vox_right : Prop := (∀ (a b x : ℤ) (l : List ℤ) (k why m how : ℤ), Spei.Vox.is_one a b x l k why m how = true) ∧ (∀ (a b x y : ℤ) (l : List ℤ) (k m : ℤ), Spei.Vox.is_more a b x y l k m = true) ∧
  (∀ (a b x : ℤ) (l : List ℤ) (k m : ℤ), Spei.Vox.is_dry a b x l k m = true) ∧ (∀ (a b x c : ℤ) (l : List ℤ) (k m : ℤ), Spei.Vox.is_times a b x c l k m = true)
