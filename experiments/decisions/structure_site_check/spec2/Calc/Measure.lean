import Calc.Rules
/-! # The five measures at a point

A measure that the maps do not supply is `none`; it is never a number (Decision 1).
-/

namespace Calc

/-! ## Slope from degrees to percent

Lean's core library has no real numbers, so the tangent is a quotient of rational
Taylor sums. That these sums approximate the true tangent is the one fact here that
is not proved; `Calc.Example` compares them with known tangents. All other results
hold whatever the conversion returns. -/

/-- π to 30 decimals. -/
def piApprox : Rat := 3141592653589793238462643383280 / 10 ^ 30

/-- `n` further terms of the Taylor series whose term of degree `k` is `t`. -/
def taylor (x2 : Rat) : (n k : Nat) → (t : Rat) → Rat
  | 0, _, _ => 0
  | n + 1, k, t => t + taylor x2 n (k + 2) (-t * x2 / ((k + 1) * (k + 2) : Nat))

def sinApprox (x : Rat) : Rat := taylor (x * x) 14 1 x
def cosApprox (x : Rat) : Rat := taylor (x * x) 14 0 1

/-- 100 × tan(slope), for a slope in degrees. -/
def percentOfDegrees (d : Rat) : Rat :=
  let x := d * piApprox / 180
  100 * (sinApprox x / cosApprox x)

/-! ## Reading the layers -/

/-- A map cell near the site: the distance from the point to it (m), and its value,
`none` where the layer has no data. -/
structure Cell where
  dist : Rat
  value : Option Rat

/-- What the map service returns around a point. -/
structure Layers where
  /-- slope of each nearby cell, in degrees -/
  slopeDegrees : List Cell
  /-- catchment area of each nearby cell, in hectares -/
  catchment : List Cell
  /-- stream order at the point (Decision 4) -/
  streamOrder : Option Rat
  /-- distances (m) from the point to the drainage lines; `none` where the layer does
  not cover the point, `some []` where it does and has no line -/
  drainageLines : Option (List Rat)

/-- Radius (m) for slope and catchment area; a cell at exactly 30 m is included. -/
def radius : Rat := 30

/-- Limit (m) of the search for a drainage line. -/
def searchLimit : Rat := 10000

/-- The usable values within the radius. Cells without data are left out (Decision 15). -/
def valuesWithin (valid : Rat → Bool) (cells : List Cell) : List Rat :=
  (cells.filter (·.dist ≤ radius)).filterMap fun c => c.value.filter valid

def sum (xs : List Rat) : Rat := xs.foldr (· + ·) 0

def mean? : List Rat → Option Rat
  | [] => none
  | x :: xs => some (sum (x :: xs) / ((x :: xs).length : Nat))

def largest? : List Rat → Option Rat
  | [] => none
  | x :: xs => match largest? xs with
    | none => some x
    | some m => some (if m ≤ x then x else m)

def smallest? : List Rat → Option Rat
  | [] => none
  | x :: xs => match smallest? xs with
    | none => some x
    | some m => some (if x ≤ m then x else m)

/-- Mean of the cells' slopes, each converted to percent before the mean is taken. -/
def slopePercent (l : Layers) : Option Rat :=
  mean? ((valuesWithin (fun d => 0 ≤ d && d < 90) l.slopeDegrees).map percentOfDegrees)

def catchmentValues (l : Layers) : List Rat := valuesWithin (0 ≤ ·) l.catchment

/-- Stream orders are whole numbers from 1; any other map value is no order. -/
def wholeOrder? (q : Rat) : Option Nat :=
  if q.den = 1 ∧ 1 ≤ q then some q.num.toNat else none

/-- Result of the search for the nearest drainage line. -/
inductive Drainage where
  /-- distance (m) to the nearest line -/
  | at (d : Rat)
  /-- the layer covers the site and has no line within the search limit -/
  | noneWithinLimit
  /-- no drainage data for the site -/
  | noData
  deriving DecidableEq, Repr

def nearestDrainage (l : Layers) : Drainage :=
  match l.drainageLines with
  | none => .noData
  | some ds => match smallest? (ds.filter (· ≤ searchLimit)) with
    | none => .noneWithinLimit
    | some d => .at d

/-- The measures that decide a site, unrounded. -/
structure Measures where
  slope : Option Rat
  /-- largest catchment area within the radius (Decision 3) -/
  catchment : Option Rat
  order : Option Nat
  drainage : Drainage
  cover : Option LandCover

def measure (l : Layers) (cover : Option LandCover) : Measures where
  slope := slopePercent l
  catchment := largest? (catchmentValues l)
  order := l.streamOrder.bind wholeOrder?
  drainage := nearestDrainage l
  cover := cover

/-! ## Rounding, for display only (Decision 11) -/

/-- Hundredths of `x`, the nearest whole number, a half going up. -/
def hundredths (x : Rat) : Int := (x * 100 + 1 / 2).floor

def round2 (x : Rat) : Rat := (hundredths x : Rat) / 100

def showRat (x : Rat) : String :=
  let h := hundredths x
  let a := h.natAbs
  let frac := a % 100
  (if h < 0 then "-" else "") ++ toString (a / 100) ++
    (if frac = 0 then "" else "." ++ (if frac < 10 then "0" else "") ++ toString frac)

end Calc
