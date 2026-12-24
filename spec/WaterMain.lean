import Envspec.Water
import Envspec.Parse

/-! Reference program. Each line is a water body: pixels separated by `;`, each
an area n/d and the land cover class of every year. Prints the extent, then for
every year the kharif, rabi and zaid areas. -/

open Envspec Envspec.Water

def parsePixel (s : String) : Option (Pixel (List Nat)) := do
  let a :: cs := s.splitOn " " | none
  return ⟨← parseRat a, ← cs.mapM String.toNat?⟩

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: water FILE")
  for line in ← IO.FS.lines path do
    let some b := (line.splitOn ";").mapM parsePixel | throw (IO.userError "bad pixel")
    let n := (b.map (·.value.length)).foldl max 0
    let years := (List.range n).flatMap fun y => [Season.kharif, .rabi, .zaid].map fun s => seasonArea s y b
    IO.println (" ".intercalate ((extent n b :: years).map fun q => s!"{q.num}/{q.den}"))
