import Envspec

/-! Reference program. The first line holds S1 S2 S3. Each later line is a
rain series, one reading a day, with `-` for a missing one. Fractions are
written n/d. Prints the runoff from the sixth day on, in the same form. -/

open Envspec

def parseRat (s : String) : Option Rat := do
  let [n, d] := s.splitOn "/" | none
  let d ← d.toNat?
  if d == 0 then none else return ((← n.toInt?) : Rat) / (d : Rat)

def parseReading (s : String) : Option Reading :=
  if s == "-" then some none else (parseRat s).map some

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: runoff FILE")
  let lines ← IO.FS.lines path
  let some [S1, S2, S3] := lines[0]?.bind fun l => (l.splitOn " ").mapM parseRat
    | throw (IO.userError "expected three retentions")
  for line in lines.toList.drop 1 do
    let some xs := (line.splitOn " ").mapM parseReading | throw (IO.userError "bad reading")
    let a := xs.toArray
    let rain : Series := fun d => if d < 0 then none else (a[d.toNat]?).join
    let out := (List.range (a.size - 5)).map fun i : Nat =>
      match Runoff.daily rain S1 S2 S3 (i + 5) with
      | some q => s!"{q.num}/{q.den}"
      | none => "-"
    IO.println (" ".intercalate out)
