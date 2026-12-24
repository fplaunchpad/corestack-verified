/-!
# Change in well depth of a watershed

All quantities are exact rationals. `none` stands for a value that is missing or not known.
-/

namespace WellDepth

/-- The part of one aquifer that lies in the watershed. -/
structure Piece where
  area : Option Rat
  /-- Specific yield, as a fraction of the rock's volume. -/
  specificYield : Option Rat
deriving Repr, DecidableEq

structure Watershed where
  /-- Total area, in the same unit as the areas of the pieces. -/
  area : Option Rat
  /-- Groundwater gained over the year, in millimetres over the whole watershed. -/
  deltaG : Option Rat
  pieces : List Piece
deriving Repr, DecidableEq

/-- The values that are present are physically possible: areas are not negative and a specific
yield is a fraction between 0 and 1. -/
def Piece.Valid (p : Piece) : Prop :=
  (∀ a ∈ p.area, 0 ≤ a) ∧ (∀ y ∈ p.specificYield, 0 ≤ y ∧ y ≤ 1)

instance (p : Piece) : Decidable p.Valid := by unfold Piece.Valid; infer_instance

def Watershed.Valid (w : Watershed) : Prop :=
  (∀ a ∈ w.area, 0 < a) ∧ (∀ p ∈ w.pieces, p.Valid)

instance (w : Watershed) : Decidable w.Valid := by unfold Watershed.Valid; infer_instance

/-- Area and yield of a piece, if both are known. -/
def Piece.known? (p : Piece) : Option (Rat × Rat) :=
  match p.area, p.specificYield with
  | some a, some y => some (a, y)
  | _, _ => none

/-- Total area of the pieces whose area and yield are both known. -/
def knownArea (ps : List Piece) : Rat :=
  ((ps.filterMap Piece.known?).map fun k => k.1).sum

/-- Sum of area times yield over the same pieces. -/
def yieldArea (ps : List Piece) : Rat :=
  ((ps.filterMap Piece.known?).map fun k => k.1 * k.2).sum

/-- Average yield, weighted by area, over the pieces whose area and yield are both known. -/
def meanYield (ps : List Piece) : Option Rat :=
  if 0 < knownArea ps then some (yieldArea ps / knownArea ps) else none

/-- Metres of rock that `g` millimetres of water fill (or drain) at specific yield `y`. -/
def depthOf (g y : Rat) : Rat := g / (y * 1000)

/-- Change in well depth, in metres; negative for a loss of groundwater. -/
def wellDepth (w : Watershed) : Option Rat :=
  if w.Valid then
    match w.deltaG, meanYield w.pieces with
    | some g, some y => if 0 < y then some (depthOf g y) else none
    | _, _ => none
  else none

end WellDepth
