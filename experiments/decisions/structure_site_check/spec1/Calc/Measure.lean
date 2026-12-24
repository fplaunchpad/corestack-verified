/-!
# Measured values at a point

Quantities are exact rationals. A map cell carries the distance of its centre from the
point; `none` is a cell without data.
-/

namespace SiteCheck

/-- A map cell near the point. -/
structure Cell where
  /-- Distance from the point to the cell centre, in metres. -/
  distance : Rat
  value : Option Rat
deriving Repr, DecidableEq

/-- Radius around the point for slope and catchment area, in metres. -/
def radius : Rat := 30

/-- Farthest drainage line that is looked for, in metres. -/
def searchLimit : Rat := 10000

/-- The values of the cells within `radius` (inclusive) that have data. -/
def valuesNear (cells : List Cell) : List Rat :=
  (cells.filter (·.distance ≤ radius)).filterMap (·.value)

/-! ## Mean, smallest, largest -/

def total : List Rat → Rat
  | [] => 0
  | x :: xs => x + total xs

/-- The mean, or `none` when there is no value to average. -/
def mean (xs : List Rat) : Option Rat :=
  if xs = [] then none else some (total xs / (xs.length : Rat))

def largest : List Rat → Option Rat
  | [] => none
  | x :: xs => match largest xs with
    | none => some x
    | some y => some (if x ≤ y then y else x)

def smallest : List Rat → Option Rat
  | [] => none
  | x :: xs => match smallest xs with
    | none => some x
    | some y => some (if x ≤ y then x else y)

/-- The cell whose centre is nearest to the point; the first one on a tie. -/
def nearestCell : List Cell → Option Cell
  | [] => none
  | c :: cs => match nearestCell cs with
    | none => some c
    | some d => some (if c.distance ≤ d.distance then c else d)

/-! ## Slope in percent

The tangent is a quotient of Taylor polynomials for sine and cosine, evaluated exactly.
That these polynomials approximate the real tangent is standard analysis and is not proved
here (there are no real numbers in core Lean); `Calc.Examples` checks known values. The
argument is a slope in degrees, at least 0 and below 90. -/

/-- π to 20 decimal places. -/
def piApprox : Rat := 314159265358979323846 / 100000000000000000000

/-- `t - t·x²/((k+1)(k+2)) + ⋯`, with `n` further terms. -/
def alternating (x2 : Rat) : Nat → Nat → Rat → Rat
  | 0, _, t => t
  | n + 1, k, t => t + alternating x2 n (k + 2) (-t * x2 / (((k + 1) * (k + 2) : Nat) : Rat))

def sinDeg (d : Rat) : Rat :=
  let x := d * piApprox / 180
  alternating (x * x) 12 1 x

def cosDeg (d : Rat) : Rat :=
  let x := d * piApprox / 180
  alternating (x * x) 12 0 1

/-- `100 × tan(d)` for a slope of `d` degrees. -/
def percentOfDegrees (d : Rat) : Rat := 100 * sinDeg d / cosDeg d

/-- Mean slope in percent: each cell is converted first, then the mean is taken. -/
def meanSlope (degrees : List Cell) : Option Rat :=
  mean ((valuesNear degrees).map percentOfDegrees)

/-! ## Distance to drainage -/

/-- The outcome of looking up a number on a map. -/
inductive Reading
  /-- There is no data. -/
  | missing
  /-- There is data, and it shows no drainage line within `searchLimit`. -/
  | beyondSearch
  | value (q : Rat)
deriving Repr, DecidableEq

def Reading.ofOption : Option Rat → Reading
  | none => .missing
  | some q => .value q

def Reading.toOption : Reading → Option Rat
  | .value q => some q
  | _ => none

/-- Distance to the nearest drainage line. The argument holds the distance to each line, or
`none` if the drainage layer has no data for this place. -/
def nearestLine : Option (List Rat) → Reading
  | none => .missing
  | some ds => match smallest (ds.filter (· ≤ searchLimit)) with
    | none => .beyondSearch
    | some d => .value d

/-! ## Rounding -/

/-- Round to two decimals, halves upwards. -/
def round2 (q : Rat) : Rat := ((q * 100 + 1 / 2).floor : Rat) / 100

/-- Decimal text of a value after rounding to two decimals. -/
def showRat (q : Rat) : String :=
  let n := (q * 100 + 1 / 2).floor
  let a := n.natAbs
  let cents := a % 100
  (if n < 0 then "-" else "") ++ toString (a / 100) ++ "." ++
    (if cents < 10 then "0" else "") ++ toString cents

end SiteCheck
