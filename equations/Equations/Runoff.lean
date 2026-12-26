import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Equations.Paper
import Equations.Exponential
import Envspec.RetentionTable
import Envspec.VoxLink

/-! # The program computes the runoff equation

`Paper` has the equation over the real numbers. `Vox.Runoff` is the specification that
the shipped code is proved to compute. The theorems here bound the difference. -/

namespace Equations
open Envspec Envspec.Curve Envspec.Table Envspec.VoxLink

/-! ## The curve number -/

/-- The corrected number with the real exponential, against the one in fractions. -/
theorem sloped_error (c s : ℚ) (h0 : 30 ≤ c) (h1 : c ≤ 100) (hs0 : 0 ≤ s) (hs : s ≤ 1/2) :
    |Paper.sloped c s - (Curve.sloped expo c s : ℝ)| ≤ 1/10^22 ∧
      6 ≤ (Curve.sloped expo c s : ℝ) ∧ Paper.sloped c s ≤ 100 := by
  have a := gain_bounds expo_growth c (by linarith) h1
  have m := expo_growth.mono (-(1386/100 * s)) 0 (by linarith)
  have q := expo_growth.pos (-(1386/100 * s)); rw [expo_growth.zero] at m
  have eg := expo_error (673/100000 * (100 - c)) (by linarith) (by linarith)
  have ef := expo_error (-(1386/100 * s)) (by linarith) (by linarith)
  have h0' : (30:ℝ) ≤ c := by exact_mod_cast h0
  have h1' : (c:ℝ) ≤ 100 := by exact_mod_cast h1
  have hs0' : (0:ℝ) ≤ s := by exact_mod_cast hs0
  have cg : (((673/100000 * (100 - c) : ℚ)) : ℝ) = 0.00673 * (100 - c) := by push_cast; norm_num
  have cf : ((-(1386/100 * s) : ℚ) : ℝ) = -13.86 * s := by push_cast; ring
  rw [cg] at eg; rw [cf] at ef
  have g' : Real.exp (0.00673 * (100 - (c:ℝ))) ≤ 1 / (1 - 0.00673 * (100 - (c:ℝ))) :=
    Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
  have g1 : 1 ≤ Real.exp (0.00673 * (100 - (c:ℝ))) := Real.one_le_exp (by linarith)
  have f1 : Real.exp (-13.86 * (s:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have f0 := Real.exp_pos (-13.86 * (s:ℝ))
  have most : c * Real.exp (0.00673 * (100 - (c:ℝ))) ≤ 100 := by
    have : (c:ℝ) * (1 / (1 - 0.00673 * (100 - (c:ℝ)))) ≤ 100 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    exact (mul_le_mul_of_nonneg_left g' (by linarith)).trans this
  have a1 : (1:ℝ) ≤ (expo (673/100000 * (100 - c)) : ℝ) := by exact_mod_cast a.1
  have a2 : (expo (673/100000 * (100 - c)) : ℝ) ≤ 7/2 := by
    have := (Rat.cast_le (K := ℝ)).mpr a.2.1; push_cast at this; exact this
  have a3 : (c:ℝ) * (expo (673/100000 * (100 - c)) : ℝ) ≤ 100 := by
    have := (Rat.cast_le (K := ℝ)).mpr a.2.2; push_cast at this; exact this
  have m' : (expo (-(1386/100 * s)) : ℝ) ≤ 1 := by exact_mod_cast m
  have q' : (0:ℝ) < (expo (-(1386/100 * s)) : ℝ) := by exact_mod_cast q
  unfold Paper.sloped Paper.wetForSlope Curve.sloped Curve.wetForSlope Curve.slopeFactor
  push_cast
  generalize Real.exp (0.00673 * (100 - (c:ℝ))) = G at *
  generalize Real.exp (-13.86 * (s:ℝ)) = F at *
  generalize (expo (673/100000 * (100 - c)) : ℝ) = g at *
  generalize (expo (-(1386/100 * s)) : ℝ) = f at *
  generalize (c:ℝ) = C at *
  rw [abs_le] at eg ef
  refine ⟨?_, ?_, ?_⟩
  · have e : (C * G - C) / 3 * (1 - 2 * F) + C - ((C * g - C) / 3 * (1 - 2 * f) + C) =
        C / 3 * ((G - g) * (1 - 2 * F) + 2 * (g - 1) * (f - F)) := by ring
    have b1 : |(G - g) * (1 - 2 * F)| ≤ 1/10^25 := by
      rw [abs_mul]
      calc |G - g| * |1 - 2 * F| ≤ 1/10^25 * 1 := by
            apply mul_le_mul (abs_le.mpr eg) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have b2 : |2 * (g - 1) * (f - F)| ≤ 5 * (1/10^25) := by
      rw [abs_mul]
      apply mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) (by norm_num)
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ C / 3)]
    calc C / 3 * |(G - g) * (1 - 2 * F) + 2 * (g - 1) * (f - F)|
        ≤ 100 / 3 * (1/10^25 + 5 * (1/10^25)) := by
          apply mul_le_mul (by linarith) ((abs_add_le _ _).trans (add_le_add b1 b2)) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  · have : (C * g - C) / 3 * (-1) ≤ (C * g - C) / 3 * (1 - 2 * f) := by
      apply mul_le_mul_of_nonneg_left (by linarith); nlinarith
    linarith
  · have : (C * G - C) / 3 * (1 - 2 * F) ≤ (C * G - C) / 3 * 1 := by
      apply mul_le_mul_of_nonneg_left (by linarith); nlinarith
    linarith

/-! ## The retention -/

/-- The three retentions as functions of the corrected number. -/
theorem retention_dry (c : ℝ) (h : 0 < c) (h1 : c ≤ 100) :
    Paper.retention (Paper.dry c) = (254000/4.2) / c - (1473.2/4.2 + 254) := by
  have : 10 - 0.058 * c ≠ 0 := by linarith
  unfold Paper.retention Paper.dry; field_simp; ring
theorem retention_wet (c : ℝ) (h : 0 < c) :
    Paper.retention (Paper.wet c) = (254000/23) / c - (254 - 3302/23) := by
  have : 10 + 0.13 * c ≠ 0 := by positivity
  unfold Paper.retention Paper.wet; field_simp; ring
theorem retention_average (c : ℝ) : Paper.retention c = 25400 / c - 254 := by
  unfold Paper.retention; ring

theorem storage_dry (c : ℚ) (h : 0 < c) (h1 : c ≤ 100) :
    ((storage (Curve.dry c) : ℚ) : ℝ) = (254000/4.2) / c - (1473.2/4.2 + 254) := by
  have h' : (0:ℝ) < c := by exact_mod_cast h
  have h1' : (c:ℝ) ≤ 100 := by exact_mod_cast h1
  rw [← retention_dry _ h' h1']; unfold Paper.retention Paper.dry storage Curve.dry; push_cast
  norm_num; ring
theorem storage_wet (c : ℚ) (h : 0 < c) :
    ((storage (Curve.wet c) : ℚ) : ℝ) = (254000/23) / c - (254 - 3302/23) := by
  have h' : (0:ℝ) < c := by exact_mod_cast h
  rw [← retention_wet _ h']; unfold Paper.retention Paper.wet storage Curve.wet; push_cast
  norm_num; ring

theorem quotient_error (K x y : ℝ) (hK : 0 ≤ K) (hK' : K ≤ 70000) (hx : 4 ≤ x) (hy : 4 ≤ y)
    (h : |x - y| ≤ 1/10^22) : |K / x - K / y| ≤ 1/10^18 := by
  have e : K / x - K / y = K * (y - x) / (x * y) := by field_simp
  have p : 16 ≤ x * y := by nlinarith
  rw [e, abs_div, abs_mul, abs_of_nonneg hK, abs_of_pos (by linarith : 0 < x * y), abs_sub_comm,
    div_le_iff₀ (by linarith)]
  have : K * |x - y| ≤ 70000 * (1/10^22) := mul_le_mul hK' h (abs_nonneg _) (by norm_num)
  refine this.trans ?_; nlinarith

theorem number_least (k : Cover) (g : Soil) : 30 ≤ number k g := by
  cases k <;> cases g <;> decide +kernel

theorem middle_most (bin : ℕ) : middle bin ≤ 1/2 := by
  unfold middle; split
  · rename_i h
    have : (bin:ℚ) ≤ 99 := by exact_mod_cast (by omega : bin ≤ 99)
    linarith
  · exact le_refl _

/-- The retention of the equation, in millimetres. -/
noncomputable def held (k : Cover) (g : Soil) (slope P5 : ℝ) : ℝ :=
  Paper.retention (Paper.antecedent P5 (Paper.sloped (number k g : ℚ) slope))

/-- The number that the program takes from the table is the retention of the equation to
    the nearest micrometre, but for 10^-14 of a micrometre. -/
theorem chosen_error (k : Cover) (g : Soil) (bin : ℕ) (p5 : ℤ) :
    |(chosen p5 (row k g bin).dry (row k g bin).average (row k g bin).wet : ℝ) -
        1000 * held k g (middle bin : ℚ) (p5 / 1000)| ≤ 1/2 + 1/10^14 ∧
      0 ≤ held k g (middle bin : ℚ) (p5 / 1000) := by
  have n0 := number_least k g; have n1 := (number_range k g).2
  obtain ⟨e, lo, hi⟩ := sloped_error _ _ n0 n1 (middle_nonneg bin) (middle_most bin)
  have r := sloped_range expo_growth _ _ (by linarith : 0 < number k g) n1 (middle_nonneg bin)
  have mc : ∀ x : ℚ, |(micro x : ℝ) - 1000 * (x : ℝ)| ≤ 1/2 := by
    intro x; have m := micro_error x
    have a : 1000 * (x:ℝ) - 1/2 ≤ micro x := by
      have := (Rat.cast_le (K := ℝ)).mpr m.1; push_cast at this; exact this
    have b : (micro x : ℝ) ≤ 1000 * (x:ℝ) + 1/2 := by
      have := (Rat.cast_le (K := ℝ)).mpr m.2; push_cast at this; exact this
    rw [abs_le]; constructor <;> linarith
  have join : ∀ (x : ℚ) (y : ℝ), |y - x| ≤ 1/10^18 → |(micro x : ℝ) - 1000 * y| ≤ 1/2 + 1/10^14 := by
    intro x y h; have m := mc x; rw [abs_le] at *; constructor <;> linarith
  unfold held Paper.antecedent
  show |((chosen p5 (micro (storage (Curve.dry (sloped expo (number k g) (middle bin)))))
    (micro (storage (sloped expo (number k g) (middle bin))))
    (micro (storage (Curve.wet (sloped expo (number k g) (middle bin))))) : ℤ) : ℝ) - _| ≤ _ ∧ _
  generalize Paper.sloped ((number k g : ℚ) : ℝ) ((middle bin : ℚ) : ℝ) = C at *
  generalize sloped expo (number k g) (middle bin) = c at *
  have C4 : 4 ≤ C := by rw [abs_le] at e; linarith
  unfold chosen
  have t1 : ((p5:ℝ) / 1000 ≤ 35) ↔ p5 ≤ 35000 := by
    rw [div_le_iff₀ (by norm_num)]; constructor <;> intro h
    · have : (p5:ℝ) ≤ (35000:ℤ) := by push_cast; linarith
      exact_mod_cast this
    · have : (p5:ℝ) ≤ (35000:ℤ) := by exact_mod_cast h
      push_cast at this; linarith
  have t2 : ((p5:ℝ) / 1000 ≤ 52.5) ↔ p5 ≤ 52500 := by
    rw [div_le_iff₀ (by norm_num)]; constructor <;> intro h
    · have : (p5:ℝ) ≤ (52500:ℤ) := by push_cast; linarith
      exact_mod_cast this
    · have : (p5:ℝ) ≤ (52500:ℤ) := by exact_mod_cast h
      push_cast at this; linarith
  simp only [t1, t2]
  have inv : ∀ K : ℝ, 0 ≤ K → K / 100 ≤ K / C := fun K h =>
    div_le_div_of_nonneg_left h (by linarith) hi
  split
  · refine ⟨join _ _ ?_, ?_⟩
    · rw [retention_dry C (by linarith) hi, storage_dry c r.1 r.2, sub_sub_sub_cancel_right]
      exact quotient_error _ _ _ (by norm_num) (by norm_num) C4 (by linarith) e
    · rw [retention_dry C (by linarith) hi]; have := inv (254000/4.2) (by norm_num); norm_num at *; linarith
  · split
    · refine ⟨join _ _ ?_, ?_⟩
      · rw [retention_average, show ((storage c : ℚ) : ℝ) = 25400 / c - 254 by unfold storage; push_cast; rfl,
          sub_sub_sub_cancel_right]
        exact quotient_error _ _ _ (by norm_num) (by norm_num) C4 (by linarith) e
      · rw [retention_average]; have := inv 25400 (by norm_num); norm_num at *; linarith
    · refine ⟨join _ _ ?_, ?_⟩
      · rw [retention_wet C (by linarith), storage_wet c r.1, sub_sub_sub_cancel_right]
        exact quotient_error _ _ _ (by norm_num) (by norm_num) C4 (by linarith) e
      · rw [retention_wet C (by linarith)]; have := inv (254000/23) (by norm_num); norm_num at *; linarith

/-! ## The runoff of a day -/

/-- Eqs. 2-1 and 2-2 together. -/
noncomputable def Q (P S : ℝ) : ℝ := Paper.runoff P (Paper.abstraction S) S

theorem Q_scale (P S : ℝ) : Q (1000 * P) (1000 * S) = 1000 * Q P S := by
  unfold Q Paper.runoff Paper.abstraction
  by_cases h : P ≤ 0.2 * S
  · rw [if_pos h, if_pos (by linarith), mul_zero]
  · rw [if_neg h, if_neg (by linarith),
      show (1000 * P - 0.2 * (1000 * S))^2 = 1000 * (1000 * (P - 0.2 * S)^2) by ring,
      show 1000 * P - 0.2 * (1000 * S) + 1000 * S = 1000 * (P - 0.2 * S + S) by ring,
      mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (1000:ℝ) ≠ 0)]

theorem Q_cast (P S : ℚ) : ((Runoff.scs P S : ℚ) : ℝ) = Q P S := by
  unfold Q Paper.runoff Paper.abstraction Runoff.scs
  have t : ((P:ℝ) ≤ 0.2 * S) ↔ P ≤ S / 5 := by
    constructor <;> intro h
    · have : (P:ℝ) ≤ ((S/5 : ℚ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (P:ℝ) ≤ ((S/5 : ℚ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
  simp only [t]
  split
  · rename_i h; rw [if_pos h.le, Rat.cast_zero]
  · rename_i h
    by_cases e : P ≤ S / 5
    · rw [if_pos e, show P - S/5 = 0 by linarith [not_lt.mp h]]; simp
    · rw [if_neg e]; push_cast; rw [show (P:ℝ) - S/5 = P - 0.2 * S by ring]; ring

/-- More retention gives no more runoff, and at most 6/5 of the difference less. -/
theorem Q_retention (P S S' : ℝ) (hS : 0 ≤ S) (h : S ≤ S') :
    0 ≤ Q P S - Q P S' ∧ Q P S - Q P S' ≤ 6/5 * (S' - S) := by
  unfold Q Paper.runoff Paper.abstraction
  by_cases a : P ≤ 0.2 * S
  · rw [if_pos a, if_pos (by linarith)]; constructor <;> linarith
  · rw [if_neg a]; push Not at a
    have x0 : 0 < P - 0.2 * S := by linarith
    have le : (P - 0.2 * S)^2 / (P - 0.2 * S + S) ≤ P - 0.2 * S := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have ge : 0 ≤ (P - 0.2 * S)^2 / (P - 0.2 * S + S) := by positivity
    split
    · constructor <;> linarith
    · rename_i b; push Not at b
      obtain ⟨d, rfl⟩ : ∃ d, S' = S + d := ⟨S' - S, by ring⟩
      have d0 : 0 ≤ d := by linarith
      have e1 : P - 0.2 * (S + d) = (P - 0.2 * S) - 0.2 * d := by ring
      have e2 : P - 0.2 * (S + d) + (S + d) = (P - 0.2 * S) + S + 0.8 * d := by ring
      rw [e2, e1]
      have y0 : 0 < (P - 0.2 * S) - 0.2 * d := by linarith
      generalize P - 0.2 * S = x at *
      rw [div_sub_div _ _ (by linarith) (by linarith)]
      have xs := mul_nonneg x0.le hS; have dd := mul_nonneg d0 d0
      constructor
      · apply div_nonneg _ (by positivity)
        have : x^2 * (x + S + 0.8 * d) - (x + S) * (x - 0.2 * d)^2 =
            d * (0.8 * x^2 + (x + S) * (0.4 * x - 0.04 * d)) := by ring
        rw [this]; apply mul_nonneg d0
        have := mul_nonneg (by linarith : 0 ≤ x + S) (by linarith : 0 ≤ 0.4 * x - 0.04 * d); positivity
      · rw [div_le_iff₀ (by positivity)]
        have : 6/5 * (S + d - S) * ((x + S) * (x + S + 0.8 * d)) -
            (x^2 * (x + S + 0.8 * d) - (x + S) * (x - 0.2 * d)^2) =
            d * (2 * (x * S) + 1.2 * S^2) + d * d * (x + S) := by ring
        have k : 0 ≤ d * (2 * (x * S) + 1.2 * S^2) + d * d * (x + S) := by positivity
        linarith

theorem Q_close (P S S' δ : ℝ) (hS : 0 ≤ S) (hS' : 0 ≤ S') (h : |S - S'| ≤ δ) :
    |Q P S - Q P S'| ≤ 6/5 * δ := by
  rw [abs_le] at *
  rcases le_total S S' with l | l
  · have := Q_retention P S S' hS l; constructor <;> linarith
  · have := Q_retention P S' S hS' l; constructor <;> linarith

/-- The program's whole micrometres against the equation, for one land unit and day. -/
theorem day_close (k : Cover) (g : Soil) (bin : ℕ) (p p5 : ℤ) (hp : 0 ≤ p) :
    let q := Whole.scsInt p (chosen p5 (row k g bin).dry (row k g bin).average (row k g bin).wet)
    let true_ := 1000 * Paper.day k g (middle bin : ℚ) (p / 1000) (p5 / 1000)
    true_ - 8/5 - 1/10^9 < q ∧ (q:ℝ) ≤ true_ + 3/5 + 1/10^9 := by
  intro q true_
  obtain ⟨e, pos⟩ := chosen_error k g bin p5
  have o := row_order k g bin
  have s0 : 0 ≤ chosen p5 (row k g bin).dry (row k g bin).average (row k g bin).wet := by
    unfold chosen; split <;> (try split) <;> omega
  have b1 := (Rat.cast_le (K := ℝ)).mpr (Whole.scsInt_bounds p _ hp s0).1
  have b2 := (Rat.cast_lt (K := ℝ)).mpr (Whole.scsInt_bounds p _ hp s0).2
  rw [Q_cast] at b1 b2; push_cast at b1 b2
  have t : true_ = Q p (1000 * held k g (middle bin : ℚ) (p5 / 1000)) := by
    show 1000 * Q (p / 1000) (held k g (middle bin : ℚ) (p5 / 1000)) = _
    rw [← Q_scale]; congr 1; ring
  have c := Q_close p _ _ _ (by exact_mod_cast s0) (by linarith) e
  rw [← t, abs_le] at c
  constructor <;> linarith

/-! ## A land unit -/

/-- The rain that an array stands for, in millimetres. -/
noncomputable def rainOf (rain : Array ℤ) (d : ℤ) : Option ℝ :=
  if Vox.Runoff.«at» rain d < 0 then none else some (Vox.Runoff.«at» rain d / 1000)

/-- Runoff where water and flooded land either all runs off, as in the equation with
    their curve number 100, or not at all. -/
noncomputable def dayOf (waterRunsOff : Bool) (k : Cover) (g : Soil) (slope P P5 : ℝ) : ℝ :=
  if !waterRunsOff ∧ (k = .water ∨ k = .flooded) then 0 else Paper.day k g slope P P5

theorem dayOf_true (k : Cover) (g : Soil) (slope P P5 : ℝ) :
    dayOf true k g slope P P5 = Paper.day k g slope P P5 := by unfold dayOf; simp

theorem entry_range (w : Bool) (k : Cover) (g : Soil) (bin : ℕ) :
    0 ≤ (entry w k g bin).wet ∧ 0 ≤ (entry w k g bin).average ∧ 0 ≤ (entry w k g bin).dry := by
  unfold entry; split
  · decide
  · have := row_order k g bin; omega

/-- No retention of the table is above 10 m. -/
theorem entry_most (w : Bool) (k : Cover) (g : Soil) (bin : ℕ) :
    (entry w k g bin).wet ≤ 10000000 ∧ (entry w k g bin).average ≤ 10000000 ∧
      (entry w k g bin).dry ≤ 10000000 := by
  unfold entry; split
  · decide
  · have o := row_order k g bin
    have d : (row k g bin).dry ≤ 10000000 := by
      obtain ⟨_, lo, _⟩ := sloped_error _ _ (number_least k g) (number_range k g).2
        (middle_nonneg bin) (middle_most bin)
      have r := sloped_range expo_growth _ _ (by linarith [number_least k g] : 0 < number k g)
        (number_range k g).2 (middle_nonneg bin)
      show micro (storage (Curve.dry _)) ≤ _
      have m := (Rat.cast_le (K := ℝ)).mpr
        (micro_error (storage (Curve.dry (sloped expo (number k g) (middle bin))))).2
      push_cast at m; rw [storage_dry _ r.1 r.2] at m
      have : (254000/4.2) / ((sloped expo (number k g) (middle bin) : ℚ) : ℝ) ≤ (254000/4.2) / 6 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) lo
      have : ((micro (storage (Curve.dry (sloped expo (number k g) (middle bin)))) : ℤ) : ℝ) ≤ (10000000 : ℤ) := by
        push_cast; norm_num at *; linarith
      exact_mod_cast this
    omega

theorem entry_close (w : Bool) (k : Cover) (g : Soil) (bin : ℕ) (p p5 : ℤ) (hp : 0 ≤ p ∧ p ≤ 2000000) :
    let q := Whole.scsInt p (chosen p5 (entry w k g bin).dry (entry w k g bin).average (entry w k g bin).wet)
    let true_ := 1000 * dayOf w k g (middle bin : ℚ) (p / 1000) (p5 / 1000)
    true_ - 8/5 - 1/10^9 < q ∧ (q:ℝ) ≤ true_ + 3/5 + 1/10^9 := by
  unfold entry dayOf
  by_cases h : (!w) = true ∧ (k = .water ∨ k = .flooded)
  · simp only [if_pos h]
    have : Whole.scsInt p (chosen p5 10000000 10000000 10000000) = 0 := by
      unfold chosen Whole.scsInt; simp only [ite_self]; rw [if_pos (by omega)]
    rw [this]; norm_num
  · simp only [if_neg h]; exact day_close k g bin p p5 hp.1

/-- The daily series, with the choice for water. -/
noncomputable def daily (w : Bool) (rain : ℤ → Option ℝ) (k : Cover) (g : Soil) (slope : ℝ) (d : ℤ) :
    Option ℝ := do
  let P ← rain d
  let P5 := (← rain (d-5)) + (← rain (d-4)) + (← rain (d-3)) + (← rain (d-2)) + (← rain (d-1))
  return dayOf w k g slope P P5

theorem daily_true (rain : ℤ → Option ℝ) (k : Cover) (g : Soil) (slope : ℝ) (d : ℤ) :
    daily true rain k g slope d = Paper.daily rain k g slope d := by
  unfold daily Paper.daily; simp only [dayOf_true]

theorem daily_missing (w : Bool) (rain : Array ℤ) (k : Cover) (g : Soil) (slope : ℝ) (d : ℤ)
    (h : ¬ Present rain d) : daily w (rainOf rain) k g slope d = none := by
  rw [present_iff] at h; unfold daily rainOf
  by_cases a : Vox.Runoff.«at» rain d < 0 <;> by_cases b : Vox.Runoff.«at» rain (d-5) < 0 <;>
    by_cases c : Vox.Runoff.«at» rain (d-4) < 0 <;> by_cases e : Vox.Runoff.«at» rain (d-3) < 0 <;>
    by_cases f : Vox.Runoff.«at» rain (d-2) < 0 <;> by_cases i : Vox.Runoff.«at» rain (d-1) < 0 <;>
    first
    | (exfalso; apply h; omega)
    | simp [a, b, c, e, f, i]

theorem daily_present (w : Bool) (rain : Array ℤ) (k : Cover) (g : Soil) (slope : ℝ) (d : ℤ)
    (h : Present rain d) : daily w (rainOf rain) k g slope d =
      some (dayOf w k g slope ((Vox.Runoff.«at» rain d : ℤ) / 1000) ((five5 rain d : ℤ) / 1000)) := by
  rw [present_iff] at h; obtain ⟨a, b, c, e, f, i⟩ := h
  unfold daily rainOf five5
  simp only [if_neg (not_lt.mpr a), if_neg (not_lt.mpr b), if_neg (not_lt.mpr c), if_neg (not_lt.mpr e),
    if_neg (not_lt.mpr f), if_neg (not_lt.mpr i)]
  show some _ = some _
  congr 2; push_cast; ring

/-- A figure of the program in whole micrometres, -1 for missing, against the equation in
    millimetres: at most 1.6 micrometres too low and 0.6 too high, but for 10^-9. -/
def Agrees (q : ℤ) : Option ℝ → Prop
  | none => q = -1
  | some true_ => 0 ≤ q ∧ 1000 * true_ - 8/5 - 1/10^9 < q ∧ (q:ℝ) ≤ 1000 * true_ + 3/5 + 1/10^9

/-- **The runoff of a land unit.** For any rain, cover and soil, and the slope in the middle
    of a bin, the program's figure is that of the equation, and missing on the same days. Without `w`, water and flooded land
    have no runoff in place of that of the equation. -/
theorem unit_runoff (w : Bool) (rain : Array ℤ) (k : Cover) (g : Soil) (bin : ℕ) (d : ℤ)
    (hd : 0 ≤ d ∧ d < 4611686018427387904) :
    let t := entry w k g bin
    let q := Vox.Runoff.unit_day rain t.dry t.average t.wet d
    Agrees q (daily w (rainOf rain) k g (middle bin : ℚ) d) := by
  intro t q
  by_cases h : Present rain d
  · have p := h d (by omega) (by omega); have c := at_cases rain d
    have r := entry_range w k g bin
    have m := entry_most w k g bin
    have e : q = _ := unit_day_present rain t.dry t.average t.wet d hd h ⟨r.2.2, m.2.2⟩ ⟨r.2.1, m.2.1⟩ ⟨r.1, m.1⟩
    have b := entry_close w k g bin (Vox.Runoff.«at» rain d) (five5 rain d) (by omega)
    rw [daily_present w rain k g _ d h, e]
    refine ⟨(scsInt_range _ _ p ?_).1, b⟩
    show 0 ≤ chosen _ (entry w k g bin).dry (entry w k g bin).average (entry w k g bin).wet
    unfold chosen; split <;> (try split) <;> omega
  · rw [daily_missing w rain k g _ d h]; exact unit_day_missing rain _ _ _ d hd h

/-! ## A watershed -/

theorem total_cast (f : ℕ → ℤ) (n : ℕ) :
    ((Whole.totalInt f n : ℤ) : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [Whole.totalInt]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [Whole.totalInt]

theorem total_nonneg (f : ℕ → ℤ) (h : ∀ i, 0 ≤ f i) (n : ℕ) : 0 ≤ Whole.totalInt f n := by
  induction n with
  | zero => simp [Whole.totalInt]
  | succ n ih => simp only [Whole.totalInt]; have := h n; omega

/-- The mean of the units' runoff, each counted by its area. -/
noncomputable def mean (area runoff : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, runoff i * area i) / ∑ i ∈ Finset.range n, area i

/-- **The runoff of a watershed.** Unit `i` has cover `k i`, soil `g i`, the slope of bin
    `b i` and area `a[i]`. The program's figure is the mean of the equation over the
    area: missing on the same days, and otherwise at most 2.6 micrometres too low and 0.6
    too high, but for 10^-9. -/
theorem watershed_runoff (w : Bool) (rain dry average wet a : Array ℤ) (k : ℕ → Cover) (g : ℕ → Soil)
    (b : ℕ → ℕ) (d : ℤ) (hd : 0 ≤ d ∧ d < 4611686018427387904) (hn : a.size ≤ 1000000)
    (h0 : 0 < wholeArea a) (h1 : wholeArea a ≤ 2000000000000)
    (hr : ∀ i < a.size, Vox.Runoff.held dry i = (entry w (k i) (g i) (b i)).dry ∧
      Vox.Runoff.held average i = (entry w (k i) (g i) (b i)).average ∧
      Vox.Runoff.held wet i = (entry w (k i) (g i) (b i)).wet) :
    let q := Vox.Runoff.watershed_day rain dry average wet a d
    (Present rain d →
      ∃ units : ℕ → ℝ,
        (∀ i, daily w (rainOf rain) (k i) (g i) (middle (b i) : ℚ) d = some (units i)) ∧
        let true_ := mean (fun i => Vox.Runoff.part_at a i) units a.size
        0 ≤ q ∧ 1000 * true_ - 13/5 - 1/10^9 < q ∧ (q:ℝ) ≤ 1000 * true_ + 3/5 + 1/10^9) ∧
    (¬ Present rain d → q = -1 ∧ ∀ i, daily w (rainOf rain) (k i) (g i) (middle (b i) : ℚ) d = none) := by
  intro q
  constructor
  · intro h
    have p := h d (by omega) (by omega); have c := at_cases rain d
    refine ⟨_, fun i => daily_present w rain (k i) (g i) _ d h, ?_⟩
    intro true_
    have e : q = _ := watershed_day_present rain dry average wet a d hd h (by omega) h0 h1
    set u : ℕ → ℝ := fun i => dayOf w (k i) (g i) (middle (b i) : ℚ)
      ((Vox.Runoff.«at» rain d : ℤ) / 1000) ((five5 rain d : ℤ) / 1000) with hu
    set v : ℕ → ℤ := fun i => Whole.scsInt (Vox.Runoff.«at» rain d) (chosen (five5 rain d)
      (Vox.Runoff.held dry i) (Vox.Runoff.held average i) (Vox.Runoff.held wet i)) with hv
    have close : ∀ i < a.size, 1000 * u i - 8/5 - 1/10^9 ≤ v i ∧ (v i : ℝ) ≤ 1000 * u i + 3/5 + 1/10^9 := by
      intro i hi
      have r := hr i hi
      have z := entry_close w (k i) (g i) (b i) (Vox.Runoff.«at» rain d) (five5 rain d) (by omega)
      simp only [hu, hv]; rw [r.1, r.2.1, r.2.2]; exact ⟨z.1.le, z.2⟩
    have A0 : (0:ℝ) < ∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ) := by
      rw [← total_cast (fun i => Vox.Runoff.part_at a i)]; exact_mod_cast h0
    have an : ∀ i : ℕ, (0:ℝ) ≤ Vox.Runoff.part_at a i := fun i => by exact_mod_cast (part_range a i).1
    have V := total_cast (fun i => v i * Vox.Runoff.part_at a i) a.size
    have W := total_cast (fun i => Vox.Runoff.part_at a i) a.size
    have fl : (q:ℝ) ≤ (∑ i ∈ Finset.range a.size, (v i : ℝ) * Vox.Runoff.part_at a i) /
          (∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ)) ∧
        (∑ i ∈ Finset.range a.size, (v i : ℝ) * Vox.Runoff.part_at a i) /
          (∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ)) < q + 1 := by
      have x1 : q * wholeArea a ≤ Whole.totalInt (fun i => v i * Vox.Runoff.part_at a i) a.size := by
        rw [e]; exact Int.ediv_mul_le _ (by omega)
      have x2 : Whole.totalInt (fun i => v i * Vox.Runoff.part_at a i) a.size < (q + 1) * wholeArea a := by
        rw [e]; exact Int.lt_ediv_add_one_mul_self _ h0
      have y1 : (q:ℝ) * (wholeArea a : ℤ) ≤ (Whole.totalInt (fun i => v i * Vox.Runoff.part_at a i) a.size : ℤ) := by
        exact_mod_cast x1
      have y2 : ((Whole.totalInt (fun i => v i * Vox.Runoff.part_at a i) a.size : ℤ) : ℝ) < ((q:ℝ) + 1) * (wholeArea a : ℤ) := by
        exact_mod_cast x2
      unfold wholeArea at y1 y2
      rw [V, W] at y1 y2; push_cast at y1 y2
      exact ⟨(le_div_iff₀ A0).mpr y1, (div_lt_iff₀ A0).mpr y2⟩
    have T : true_ * (∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ)) =
        ∑ i ∈ Finset.range a.size, u i * Vox.Runoff.part_at a i := div_mul_cancel₀ _ A0.ne'
    have lo : 1000 * true_ - 8/5 - 1/10^9 ≤ (∑ i ∈ Finset.range a.size, (v i : ℝ) * Vox.Runoff.part_at a i) /
        (∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ)) := by
      rw [le_div_iff₀ A0, show (1000 * true_ - 8/5 - 1/10^9) * (∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ)) =
        1000 * (true_ * ∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ)) -
          (8/5 + 1/10^9) * ∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ) by ring, T,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro i hi
      have := mul_le_mul_of_nonneg_right (close i (Finset.mem_range.mp hi)).1 (an i)
      linarith
    have up : (∑ i ∈ Finset.range a.size, (v i : ℝ) * Vox.Runoff.part_at a i) /
        (∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ)) ≤ 1000 * true_ + 3/5 + 1/10^9 := by
      rw [div_le_iff₀ A0, show (1000 * true_ + 3/5 + 1/10^9) * (∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ)) =
        1000 * (true_ * ∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ)) +
          (3/5 + 1/10^9) * ∑ i ∈ Finset.range a.size, (Vox.Runoff.part_at a i : ℝ) by ring, T,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i hi
      have := mul_le_mul_of_nonneg_right (close i (Finset.mem_range.mp hi)).2 (an i)
      linarith
    refine ⟨?_, by linarith, by linarith⟩
    rw [e]; refine Int.ediv_nonneg (total_nonneg _ (fun i => Int.mul_nonneg ?_ (part_range a i).1) _) h0.le
    refine (scsInt_range _ _ p ?_).1
    have r1 := held_range dry i; have r2 := held_range average i; have r3 := held_range wet i
    unfold chosen; split <;> (try split) <;> omega
  · intro h
    exact ⟨watershed_day_missing rain dry average wet a d hd h, fun i => daily_missing w rain _ _ _ d h⟩

end Equations

#print axioms Equations.unit_runoff
#print axioms Equations.watershed_runoff
