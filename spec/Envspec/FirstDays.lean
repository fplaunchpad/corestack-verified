import Envspec.Calendar
import Envspec.Runoff

/-! # The first days of a hydrological year

Rain is kept in one record a year, from 1 July to 30 June. The runoff of 1 to 5
July needs rain from the record of the year before. `joined` makes one series
from the two records, and the definition of daily runoff applies to it as it is. -/

namespace Envspec.FirstDays

open Runoff

/-- 1 July. -/
def yearStart (y : Int) : Int := date y 7 1

/-- The days before the year that its runoff needs. -/
def leadIn (start : Int) : List Int := antecedent.days start

/-- They are 26 to 30 June, in leap years too. -/
theorem leadIn_dates (y : Int) :
    leadIn (yearStart y) = [date y 6 26, date y 6 27, date y 6 28, date y 6 29, date y 6 30] := by
  have h : leadIn (yearStart y) = [yearStart y - 5, yearStart y - 4, yearStart y - 3, yearStart y - 2,
      yearStart y - 1] := by
    simp only [leadIn, antecedent, Window.days, Window.length_previous]
    simp [List.range_succ, Window.previous]; omega
  rw [h]
  simp only [yearStart, date, monthStart, blockStart, monthLength, List.cons.injEq, and_true]
  omega

theorem antecedent_days (d : Int) : antecedent.days d = daysFrom (d-5) d := by
  simp only [antecedent, daysFrom, Window.days, Window.length_previous, Window.length_halfOpen]
  rw [show (d - (d-5)).toNat = 5 by omega]
  apply List.map_congr_left; intro i _; simp only [Window.previous, Window.halfOpen]; omega

theorem daysFrom_drop (a b : Int) (n : Nat) : (daysFrom a b).drop n = daysFrom (a+n) b := by
  apply List.ext_getElem
  · rw [List.length_drop, length_daysFrom, length_daysFrom]; omega
  · intro i h1 h2
    simp only [daysFrom, Window.days, Window.halfOpen, List.getElem_drop, List.getElem_map,
      List.getElem_range]; omega

/-- On day `k` of the year, counted from 0, the days before it are the lead-in
    without its first `k` days, followed by the first `k` days of the year. -/
theorem window_split (start : Int) (k : Nat) (h : k ≤ 5) :
    antecedent.days (start + k) = (leadIn start).drop k ++ daysFrom start (start + k) := by
  rw [leadIn, antecedent_days, antecedent_days, daysFrom_drop,
    show start + (k:Int) - 5 = start - 5 + k by omega]
  exact (daysFrom_append (by omega) (by omega)).symm

/-- Runoff from day `start` on depends on the older record only through the
    lead-in, and not at all from the sixth day on. -/
theorem older_record (start : Int) (old old' new : Series) (S1 S2 S3 : Rat) (d : Int) (hd : start ≤ d)
    (h : d < start + 5 → ∀ x ∈ leadIn start, old x = old' x) :
    daily (joined start old new) S1 S2 S3 d = daily (joined start old' new) S1 S2 S3 d := by
  have e : joined start old new d = joined start old' new d := by
    simp only [joined]; rw [if_neg (by omega), if_neg (by omega)]
  have w := windowTotal_congr antecedent (joined start old new) (joined start old' new) d (by
    intro x hx
    rw [Window.mem_days] at hx; simp only [antecedent, Window.previous] at hx
    simp only [joined]; split
    · refine h (by omega) x ?_
      rw [leadIn, Window.mem_days]; simp only [antecedent, Window.previous]; omega
    · rfl)
  unfold daily; rw [e, w]

/-- With no older record, the first five days have no runoff and all later days
    have one. No runoff here means missing, not zero. -/
theorem without_lead_in (start : Int) (new : Series) (S1 S2 S3 : Rat) (d : Int) (hd : start ≤ d)
    (h : ∀ x, start ≤ x → x ≤ d → (new x).isSome) :
    (daily (joined start (fun _ => none) new) S1 S2 S3 d).isSome ↔ start + 5 ≤ d := by
  rw [daily_isSome]
  constructor
  · intro k
    by_cases c : start + 5 ≤ d
    · exact c
    · have := k (d - 5) (by omega) (by omega)
      simp only [joined, show d - 5 < start by omega, if_true] at this; cases this
  · intro k x h1 h2
    simp only [joined]; rw [if_neg (by omega)]; exact h x (by omega) h2

/-! ## Periods

A period of `n` days starting on a day `d`. -/

def period (n : Nat) : Window := .halfOpen 0 n

/-- Counting back from the end of a period with steps 0 to `n`, both included,
    gives `n+1` days: the period and the day before it. -/
theorem steps_back (n : Nat) (d x : Int) :
    (∃ i : Nat, i ≤ n ∧ x = d + n - i - 1) ↔ x ∈ (period n).days d ∨ x = d - 1 := by
  simp only [Window.mem_days, period, Window.halfOpen]
  constructor
  · rintro ⟨i, h, rfl⟩; omega
  · intro h; exact ⟨(d + n - x - 1).toNat, by omega, by omega⟩

end Envspec.FirstDays

#print axioms Envspec.FirstDays.leadIn_dates
#print axioms Envspec.FirstDays.window_split
#print axioms Envspec.FirstDays.older_record
#print axioms Envspec.FirstDays.without_lead_in
#print axioms Envspec.FirstDays.steps_back
