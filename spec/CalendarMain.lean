import Envspec

/-! Reference program. Prints the calendar of the years FIRST to LAST.
`day Y D M N W`: day number D is day N of month M and in week W.
`week Y W A B` and `window Y S A B`: first and last day.
`season O S ...`: the window starts for an onset in week O.
`windows O W S ...`: the windows that judge week W. -/

open Envspec Envspec.Weeks

def ends (ds : List Int) : String := s!"{ds.head?.getD 0} {ds.getLast?.getD 0}"
def words (xs : List Nat) : String := String.join (xs.map (s!" {·}"))

def main (args : List String) : IO Unit := do
  let some [first, last] := args.mapM String.toNat? | throw (IO.userError "usage: calendar FIRST LAST")
  for y in [first:last+1] do
    for d in daysFrom (newYear y) (newYear (y+1)) do
      let m := blockOf (newYear y) (monthLength y) 11 d
      IO.println s!"day {y} {d} {m+1} {d - monthStart y m + 1} {weekOf y d}"
    for w in [1:53] do IO.println s!"week {y} {w} {ends (weekDays y w)}"
    for s in [1:50] do IO.println s!"window {y} {s} {ends (windowDays y s)}"
  for o in [1:53] do
    IO.println s!"season {o}{words (windowStarts o)}"
    for w in seasonWeeks o do IO.println s!"windows {o} {w}{words (windowsOf o w)}"
