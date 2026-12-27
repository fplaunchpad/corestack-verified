import Envspec.Weeks

/-! The week starts of `Indices_spec.week_start` are the standard weeks of `Envspec.Weeks`. The
formula is written here once more by hand: Lean does not read the Vox file. -/

namespace Indices
open Envspec Envspec.Weeks

/-- `Indices_spec.week_start`: `l` is the number of leap days, days of a year count from 1. -/
def start (l w : Int) : Int :=
  if w ≤ 9 then 7*(w-1) + 1 else if w ≤ 52 then 64 + l + 7*(w-10) else 366 + l

theorem start_eq (y : Int) (w : Nat) (h : 1 ≤ w) (k : w ≤ 53) :
    newYear y + (start (leapDay y) w - 1) = weekStart y w := by
  have m : date y 3 5 = newYear y + 63 + leapDay y := by
    simp only [date, monthStart, blockStart, monthLength]; omega
  by_cases e : w = 53
  · subst e
    rw [weeks_end, newYear_succ, yearLength, start]; simp only [leapDay]; split <;> omega
  · rw [weekStart_eq y w h (by omega), m, start]
    split <;> split <;> omega

end Indices
#print axioms Indices.start_eq
