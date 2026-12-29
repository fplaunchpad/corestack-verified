import Defs
import Mathlib.Data.List.Sublists
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! What is proved about ../plain_month.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in those can change how it
is read. Nothing is opened, and each name is in full. `Spei.Vox` are the definitions that translate.py has written in Defs.lean. The only ones that are named here
are is_index, is_undecided, beyond and the two premises has_curve and is_scale. The rest of this file is steps 3 to 5 of the rule over the real numbers.
`l` are the sums of the reference, `s` is the sum of the month, and the scale is a / b. -/

/-- The mean of a list, and 0 for an empty one. -/
noncomputable def Asked.mean (l : List ℤ) : ℝ := (l.sum : ℝ) / (l.length : ℝ)
/-- Of two numbers, the larger less the smaller. -/
def Asked.apart : List ℤ → ℤ
  | [x, y] => max x y - min x y
  | _ => 0
/-- Of three numbers, the largest less twice the middle one plus the smallest. The middle one is what is left of all three. -/
def Asked.bent : List ℤ → ℤ
  | [x, y, z] => max x (max y z) - 2 * (x + y + z - max x (max y z) - min x (min y z)) + min x (min y z)
  | _ => 0
/-- L₂ is half the mean over all pairs, and L₃ a third of the mean over all threes. `sublistsLen n` are all choices of n places of the list. -/
noncomputable def Asked.second (l : List ℤ) : ℝ := 1 / 2 * Asked.mean ((l.sublistsLen 2).map Asked.apart)
noncomputable def Asked.third (l : List ℤ) : ℝ := 1 / 3 * Asked.mean ((l.sublistsLen 3).map Asked.bent)
noncomputable def Asked.t (l : List ℤ) : ℝ := Asked.third l / Asked.second l
noncomputable def Asked.y (l : List ℤ) (s : ℤ) : ℝ := ((s : ℝ) - Asked.mean l) / Asked.second l
noncomputable def Asked.r (l : List ℤ) (s : ℤ) : ℝ := 1 + Asked.t l * Asked.y l s
/-- E of the rule, for r above 0. -/
noncomputable def Asked.exponent (l : List ℤ) (s : ℤ) : ℝ :=
  if Asked.t l = 0 then Asked.y l s else (Real.log (Real.pi * Asked.t l / Real.sin (Real.pi * Asked.t l)) + Real.log (Asked.r l s)) / Asked.t l

/-- The normal distribution as the rule writes it. -/
noncomputable def Asked.N (z : ℝ) : ℝ := 1 / √(2 * Real.pi) * ∫ u in Set.Iic z, Real.exp (-u ^ 2 / 2)
/-- ln (N / (1 - N)), the big lambda of the rule. -/
noncomputable def Asked.lambda (z : ℝ) : ℝ := Real.log (Asked.N z / (1 - Asked.N z))
/-- The nearest whole number, a half up. -/
noncomputable def Asked.nearest (v : ℝ) : ℤ := ⌊v + 1 / 2⌋
/-- The edge below the index k. -/
noncomputable def Asked.edge (a b k : ℤ) : ℝ := (2 * (k : ℝ) - 1) * (b : ℝ) / (2 * (a : ℝ))

/-- The index of a number z: the nearest whole number to z a / b, cut at -far and at far. -/
def Asked.index_of (a b far : ℤ) (z : ℝ) (index cut : ℤ) : Prop :=
  (-far ≤ Asked.nearest (z * (a : ℝ) / (b : ℝ)) ∧ Asked.nearest (z * (a : ℝ) / (b : ℝ)) ≤ far ∧ index = Asked.nearest (z * (a : ℝ) / (b : ℝ)) ∧ cut = 0) ∨
  (Asked.nearest (z * (a : ℝ) / (b : ℝ)) < -far ∧ index = -far ∧ cut = 1) ∨ (far < Asked.nearest (z * (a : ℝ) / (b : ℝ)) ∧ index = far ∧ cut = 1)
/-- The index of the rule: that of the z with Λ(z) = E when r is above 0, and else, with z infinite, -far for t above 0 and far for t below 0. -/
def Asked.index (a b far : ℤ) (l : List ℤ) (s index cut : ℤ) : Prop :=
  (0 < Asked.r l s ∧ ∃ z : ℝ, Asked.lambda z = Asked.exponent l s ∧ Asked.index_of a b far z index cut) ∨
  (Asked.r l s ≤ 0 ∧ 0 < Asked.t l ∧ index = -far ∧ cut = 1) ∨ (Asked.r l s ≤ 0 ∧ Asked.t l < 0 ∧ index = far ∧ cut = 1)

/-- N is the standard normal distribution of Mathlib. Λ grows, and each E has one z. -/
def Asked.normal_right : Prop := (∀ z : ℝ, Asked.N z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z) ∧
  (∀ v w : ℝ, v < w → Asked.lambda v < Asked.lambda w) ∧ (∀ e : ℝ, ∃! z : ℝ, Asked.lambda z = e)
/-- With the premise on the list, t is between -1 and 1, and the sum is beyond the curve exactly when r is not above 0. -/
def Asked.curve_right : Prop := ∀ (l : List ℤ) (s : ℤ), Spei.Vox.has_curve l s = true →
  -1 < Asked.t l ∧ Asked.t l < 1 ∧ (Spei.Vox.beyond l s = true ↔ Asked.r l s ≤ 0)
/-- What ../plain_month.ml calls the index is the index of the rule. -/
def Asked.index_right : Prop := ∀ (a b far : ℤ) (l : List ℤ) (s index cut : ℤ), Spei.Vox.is_scale a b far = true → Spei.Vox.has_curve l s = true →
  Spei.Vox.is_index a b far l s index cut = true → Asked.index a b far l s index cut
/-- When the bounds do not decide, r is above 0 and an edge from that of -far to that of far + 1 is far closer to E than the 10^-12 of the rule. -/
def Asked.open_right : Prop := ∀ (a b far : ℤ) (l : List ℤ) (s : ℤ), Spei.Vox.is_scale a b far = true → Spei.Vox.has_curve l s = true →
  Spei.Vox.is_undecided a b far l s = true → 0 < Asked.r l s ∧ ∃ k : ℤ, -far ≤ k ∧ k ≤ far + 1 ∧ |Asked.lambda (Asked.edge a b k) - Asked.exponent l s| ≤ 1 / 100000000000000
