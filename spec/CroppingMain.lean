import Envspec.Cropping
import Envspec.Parse

/-! Reference program. Each line is a zone: pixels separated by `;`, each an
area n/d and the land cover class of every year. Prints the cropping intensity
of every year, or `-` when nothing was ever cropped. -/

open Envspec Envspec.Cropping

def parsePixel (s : String) : Option (Pixel History) := do
  let a :: cs := s.splitOn " " | none
  return ⟨← parseRat a, (← cs.mapM String.toNat?).map crops⟩

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: cropping FILE")
  for line in ← IO.FS.lines path do
    let some z := (line.splitOn ";").mapM parsePixel | throw (IO.userError "bad pixel")
    let n := (z.map (·.value.length)).foldl max 0
    let out := (List.range n).map fun y : Nat =>
      match intensity n y z with
      | some q => s!"{q.num}/{q.den}"
      | none => "-"
    IO.println (" ".intercalate out)
