import Envspec.Missing

/-! Readings as text: n/d for a value, `-` for a missing one. -/

namespace Envspec

def parseRat (s : String) : Option Rat := do
  let [n, d] := s.splitOn "/" | none
  let d ← d.toNat?
  if d == 0 then none else return ((← n.toInt?) : Rat) / (d : Rat)

def parseReading (s : String) : Option Reading :=
  if s == "-" then some none else (parseRat s).map some

end Envspec
