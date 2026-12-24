import WellDepth.Spec

/-! Reading watersheds from text and printing answers. -/

namespace WellDepth

/-- Digits only. `String.toNat?` also accepts underscores. -/
def parseNat (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then s.toNat? else none

/-- `n/d`, `-n/d`, or a whole number. The denominator must not be zero. -/
def parseRat (s : String) : Option Rat := do
  let (neg, body) := match s.toList with
    | '-' :: cs => (true, String.ofList cs)
    | _ => (false, s)
  let q ← match body.splitOn "/" with
    | [n] => (fun n => (n : Rat)) <$> parseNat n
    | [n, d] => do
      let n ← parseNat n
      let d ← parseNat d
      if d = 0 then none else some (mkRat n d)
    | _ => none
  return if neg then -q else q

/-- A number, or `-` for a missing value. The outer `none` means that the text is neither. -/
def parseValue (s : String) : Option (Option Rat) :=
  if s = "-" then some none else some <$> parseRat s

def parsePiece (s : String) : Option Piece :=
  match s.splitOn ":" with
  | [a, y] => return { area := ← parseValue a, specificYield := ← parseValue y }
  | _ => none

def fields (line : String) : List String :=
  (line.splitToList Char.isWhitespace).filter (!·.isEmpty)

def parseWatershed (line : String) : Option Watershed :=
  match fields line with
  | a :: g :: ps => return {
      area := ← parseValue a, deltaG := ← parseValue g, pieces := ← ps.mapM parsePiece }
  | _ => none

def showRat (q : Rat) : String := s!"{q.num}/{q.den}"

def showAnswer : Option Rat → String
  | some q => showRat q
  | none => "-"

/-- Reason to look at the source data again, if there is one. -/
def warning? (w : Watershed) : Option String :=
  if ¬ w.Valid then
    some "an area or a yield is out of range"
  else match w.area with
    | some a =>
      if a < (w.pieces.filterMap Piece.area).sum then
        some "the pieces add up to more than the watershed's area"
      else none
    | none => none

end WellDepth
