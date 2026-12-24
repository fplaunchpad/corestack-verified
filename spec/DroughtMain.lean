import Envspec
import Envspec.Parse

/-! Reference program for weeks 19 to 43. Each line holds, separated by spaces,
the onset week, 25 weeks of rain, 25 of normal rain, then 22 windows each of
SPI, VCI and MAI, and the area sown. Prints 25 labels and the longest dry spell. -/

open Envspec Envspec.Drought

def season (xs : Array Reading) (offset count : Nat) : Series := fun w =>
  if 19 ≤ w ∧ w < 19 + count then (xs[offset + (w - 19).toNat]?).join else none

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: drought FILE")
  let weeks : List Int := (List.range 25).map fun i : Nat => (i : Int) + 19
  for line in ← IO.FS.lines path do
    let some xs := (line.splitOn " ").mapM parseReading | throw (IO.userError "bad reading")
    let a := xs.toArray
    unless a.size == 118 do throw (IO.userError s!"expected 118 values, got {a.size}")
    let x : Inputs := {
      onset := a[0]!.map (·.num), rain := season a 1 25, normal := season a 26 25,
      spi := season a 51 22, vci := season a 73 22, mai := season a 95 22, sown := a[117]! }
    let labels := weeks.map fun w => toString (label x 19 40 w)
    IO.println s!"{" ".intercalate labels} {longestDrySpell x weeks}"
