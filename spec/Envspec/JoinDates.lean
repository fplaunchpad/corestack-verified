import Envspec.Calendar

/-! # The dates of `native/join`

`july` and `start` have the text of `native/join/join_spec.ml`, kept equal by
hand. Here they are proved to be days of the Gregorian calendar. Day 0 is
26 June 2017. -/

namespace Envspec.JoinDates

def july (j : Int) : Int := if 0 ≤ j ∧ j ≤ 81 then 5 + 365 * j + (j + 1) / 4 else 0

def start (j s : Int) : Int :=
  if j < 0 ∨ j > 80 then 0
  else if s ≤ 0 then july j
  else if s = 1 then july j + 123
  else if s = 2 then july (j + 1) - 122
  else july (j + 1)

/-- Days from 26 June 2017. -/
def dayOf (y : Int) (month day : Nat) : Int := date y month day - date 2017 6 26

/-- The seasons start on 1 July, 1 November and 1 March, for the hydrological
    years from 2017 to 2097. -/
theorem start_is_date : ∀ j : Fin 81,
    start j.val 0 = dayOf (2017 + j.val) 7 1 ∧
    start j.val 1 = dayOf (2017 + j.val) 11 1 ∧
    start j.val 2 = dayOf (2018 + j.val) 3 1 ∧
    start j.val 3 = dayOf (2018 + j.val) 7 1 := by decide +kernel

end Envspec.JoinDates

#print axioms Envspec.JoinDates.start_is_date
