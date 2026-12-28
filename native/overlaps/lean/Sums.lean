import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic
import AreaDefs

/-! Fractions: what they stand for, and that sums and shortening keep it. -/
set_option linter.all false
noncomputable section
namespace Shapes
open Vox

/-- The number that a fraction stands for. -/
def val (f : Fraction) : ℝ := f.n / f.d
def Good (f : Fraction) : Prop := 0 < f.d

theorem zero_good : Good zero := by norm_num [Good, zero]
@[simp] theorem zero_val : val zero = 0 := by simp [val, zero]

theorem val_pos {f : Fraction} (h : Good f) : 0 < val f ↔ 0 < f.n := by
  have : (0 : ℝ) < f.d := by exact_mod_cast h
  unfold val; rw [div_pos_iff_of_pos_right this]; exact_mod_cast Iff.rfl

theorem divisor_ok : ∀ (n : ℕ) (a b : ℤ), b.toNat ≤ n → 0 ≤ a → 0 ≤ b → 0 < a ∨ 0 < b →
    0 < divisor a b ∧ divisor a b ∣ a ∧ divisor a b ∣ b := by
  intro n
  induction n with
  | zero =>
    intro a b hn ha hb h
    have : b = 0 := by omega
    subst this; unfold divisor; simpa using h
  | succ n ih =>
    intro a b hn ha hb h
    unfold divisor
    by_cases hp : 0 < b
    · simp only [hp, decide_true, if_true]
      have h1 := Int.emod_lt_of_pos a hp
      have h2 := Int.emod_nonneg a hp.ne'
      obtain ⟨g, d1, d2⟩ := ih b (a % b) (by omega) hb h2 (Or.inl hp)
      refine ⟨g, ?_, d1⟩
      have := dvd_add (d1.mul_right (a / b)) d2
      rwa [Int.mul_ediv_add_emod] at this
    · have : b = 0 := by omega
      subst this; simpa using h

theorem reduced_ok {f : Fraction} (h : Good f) : Good (reduced f) ∧ val (reduced f) = val f := by
  unfold reduced
  set a := if decide (f.n < 0) then 0 - f.n else f.n with ha
  have ha0 : 0 ≤ a := by rw [ha]; split <;> simp_all <;> omega
  obtain ⟨g, d1, d2⟩ := divisor_ok _ a f.d le_rfl ha0 (le_of_lt h) (Or.inr h)
  set g' := divisor a f.d
  by_cases h1 : 1 < g'
  · simp only [h1, decide_true, if_true]
    have dn : g' ∣ f.n := by rw [ha] at d1; split at d1 <;> simp_all
    obtain ⟨x, hx⟩ := dn
    obtain ⟨y, hy⟩ := d2
    have hg : g' ≠ 0 := g.ne'
    have e1 : f.n / g' = x := by rw [hx]; exact Int.mul_ediv_cancel_left _ hg
    have e2 : f.d / g' = y := by conv_lhs => rw [hy]
                                 exact Int.mul_ediv_cancel_left _ hg
    unfold Good val at *
    simp only [e1, e2]
    have hy0 : 0 < y := by rw [hy] at h; exact (mul_pos_iff_of_pos_left g).1 h
    refine ⟨hy0, ?_⟩
    rw [hx, hy]; push_cast
    have : (g' : ℝ) ≠ 0 := by exact_mod_cast hg
    exact (mul_div_mul_left _ _ this).symm
  · simp only [h1, decide_false]; exact ⟨h, rfl⟩

theorem plus_ok {a b : Fraction} (ha : Good a) (hb : Good b) : Good (plus a b) ∧ val (plus a b) = val a + val b := by
  unfold plus
  by_cases h : a.n = 0
  · simp [h, hb, val]
  · by_cases h2 : b.n = 0
    · simp [h, h2, ha, val]
    · simp only [h, h2, decide_false]
      have h3 : (0 : ℝ) < a.d := by exact_mod_cast ha
      have h4 : (0 : ℝ) < b.d := by exact_mod_cast hb
      refine ⟨mul_pos ha hb, ?_⟩
      simp only [val, Bool.false_eq_true, if_false]; push_cast; field_simp

def total (l : List Fraction) : ℝ := (l.map val).sum
def AllGood (l : List Fraction) : Prop := ∀ f ∈ l, Good f

theorem by_two_ok : ∀ (l : List Fraction), AllGood l → AllGood (by_two l) ∧ total (by_two l) = total l
  | [], _ => by simp [by_two, AllGood]
  | [a], h => by simpa [by_two, AllGood] using h
  | a :: b :: rest, h => by
    obtain ⟨h1, h2⟩ := by_two_ok rest (fun f hf => h f (by simp [hf]))
    obtain ⟨p1, p2⟩ := plus_ok (h a (by simp)) (h b (by simp))
    obtain ⟨r1, r2⟩ := reduced_ok p1
    constructor
    · intro f hf; simp only [by_two, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact r1
      · exact h1 f hf
    · simp only [total, by_two, List.map_cons, List.sum_cons] at *
      rw [r2, p2, h2]; ring

theorem one_by_one_ok : ∀ (l : List Fraction), AllGood l → Good (one_by_one l) ∧ val (one_by_one l) = total l
  | [], _ => by simp [one_by_one, total, zero_good]
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := one_by_one_ok l (fun f hf => h f (by simp [hf]))
    obtain ⟨p1, p2⟩ := plus_ok (h a (by simp)) h1
    exact ⟨p1, by simp only [one_by_one, total, List.map_cons, List.sum_cons] at *; rw [p2, h2]⟩

theorem sum_ok : ∀ (n : ℕ) (r : ℤ) (l : List Fraction), r.toNat ≤ n → AllGood l →
    Good (Vox.sum r l) ∧ val (Vox.sum r l) = total l := by
  intro n
  induction n with
  | zero => intro r l hr h; unfold Vox.sum; have : ¬ 0 < r := by omega
            simpa [this] using one_by_one_ok l h
  | succ n ih =>
    intro r l hr h; unfold Vox.sum
    by_cases h0 : 0 < r
    · obtain ⟨h1, h2⟩ := by_two_ok l h
      obtain ⟨h3, h4⟩ := ih (r - 1) (by_two l) (by omega) h1
      simp only [h0, decide_true, if_true]; exact ⟨h3, h4.trans h2⟩
    · simpa [h0] using one_by_one_ok l h

end Shapes
