import Calc.Measure

/-! # The rule table and the two policies -/

namespace SiteCheck

inductive Structure
  | checkDam | farmPond | model3040 | looseBoulder | contourTrenches
deriving Repr, DecidableEq

def Structure.all : List Structure :=
  [.checkDam, .farmPond, .model3040, .looseBoulder, .contourTrenches]

def Structure.name : Structure → String
  | .checkDam => "check_dam"
  | .farmPond => "farm_pond"
  | .model3040 => "30_40_model_structure"
  | .looseBoulder => "loose_boulder_structure"
  | .contourTrenches => "continuous_contour_trenches_cct"

def Structure.ofName (s : String) : Option Structure :=
  Structure.all.find? (·.name = s)

/-! ## Land cover -/

inductive LandCover
  | croplands | singleKharif | singleNonKharif | doubleCrop | tripleCrop
  | barren | shrubs | trees | builtUp
  | waterKharif | waterKharifRabi | waterKharifRabiZaid
deriving Repr, DecidableEq

def LandCover.all : List LandCover :=
  [.croplands, .singleKharif, .singleNonKharif, .doubleCrop, .tripleCrop, .barren, .shrubs,
   .trees, .builtUp, .waterKharif, .waterKharifRabi, .waterKharifRabiZaid]

def LandCover.name : LandCover → String
  | .croplands => "Croplands"
  | .singleKharif => "Single Kharif Cropping"
  | .singleNonKharif => "Single non-Kharif cropping"
  | .doubleCrop => "Double cropping"
  | .tripleCrop => "Triple cropping"
  | .barren => "Barren lands"
  | .shrubs => "Shrubs/Scrubs"
  | .trees => "Trees/forest"
  | .builtUp => "Built-up"
  | .waterKharif => "Kharif water"
  | .waterKharifRabi => "Kharif and rabi water"
  | .waterKharifRabiZaid => "Kharif, rabi and zaid water"

/-- Drop outer spaces and ignore capitals. -/
def normalise (s : List Char) : List Char :=
  (((s.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse).map
    Char.toLower

def LandCover.ofChars (s : List Char) : Option LandCover :=
  LandCover.all.find? (fun c => normalise c.name.toList = normalise s)

/-- The class with this name; `none` if the name is not one of the twelve classes. -/
def LandCover.ofName (s : String) : Option LandCover := LandCover.ofChars s.toList

/-! ## Rules -/

/-- A closed range; `lo = none` means that there is no lower limit. -/
structure Range where
  lo : Option Rat
  hi : Rat
deriving Repr, DecidableEq

def Range.Contains (r : Range) (q : Rat) : Prop := (∀ l ∈ r.lo, l ≤ q) ∧ q ≤ r.hi

instance (r : Range) (q : Rat) : Decidable (r.Contains q) := by
  unfold Range.Contains; exact inferInstance

/-- The rule for a number. `below` and `above` transcribe the "Not accepted" column. They do
not affect the result; `Calc.Properties` proves that the result agrees with them. -/
structure NumRule where
  accepted : Range
  partly : Option Range := none
  below : Option Rat := none
  above : Option Rat := none
deriving Repr, DecidableEq

structure OrderRule where
  accepted : List Nat
  partly : List Nat := []
  above : Option Nat := none
deriving Repr, DecidableEq

structure CoverRule where
  accepted : List LandCover
  partly : List LandCover
  rejected : List LandCover
deriving Repr, DecidableEq

structure Rules where
  slope : NumRule
  catchment : NumRule
  order : OrderRule
  distance : NumRule
  cover : CoverRule
deriving Repr, DecidableEq

def upTo (lo hi : Rat) : Range := ⟨some lo, hi⟩

/-- Drainage distance has the same ranges for every structure. -/
def distanceRule : NumRule :=
  { accepted := upTo 0 60, partly := some (upTo 60 150), above := some 150 }

/-- The table of the description. -/
def tableAsWritten : Structure → Rules
  | .checkDam =>
    { slope := { accepted := ⟨none, 15⟩ }
      catchment := { accepted := upTo 10 40, partly := some (upTo 40 100),
                     below := some 10, above := some 100 }
      order := { accepted := [1, 2, 3], partly := [4, 5, 6], above := some 6 }
      distance := distanceRule
      cover :=
        { accepted := [.croplands, .singleKharif, .singleNonKharif, .doubleCrop, .tripleCrop]
          partly := [.barren, .shrubs]
          rejected := [.trees, .builtUp, .waterKharif, .waterKharifRabiZaid,
                       .waterKharifRabi] } }
  | .farmPond =>
    { slope := { accepted := upTo 0 6, above := some 6 }
      catchment := { accepted := upTo 1 2, below := some 1, above := some 2 }
      order := { accepted := [2, 3, 4, 5, 6] }
      distance := distanceRule
      cover :=
        { accepted := [.singleKharif, .singleNonKharif, .croplands, .shrubs, .barren,
                       .doubleCrop]
          partly := []
          rejected := [.trees, .builtUp, .waterKharif, .waterKharifRabi,
                       .waterKharifRabiZaid, .tripleCrop] } }
  | .model3040 =>
    { slope := { accepted := upTo 3 10, below := some 3, above := some 10 }
      catchment := { accepted := upTo 1 10, below := some 1, above := some 10 }
      order := { accepted := [2, 3, 4, 5, 6] }
      distance := distanceRule
      cover :=
        { accepted := [.singleKharif, .singleNonKharif, .doubleCrop, .tripleCrop, .barren,
                       .shrubs]
          partly := [.trees]
          rejected := [.builtUp, .waterKharif, .waterKharifRabi, .waterKharifRabiZaid] } }
  | .looseBoulder =>
    { slope := { accepted := upTo 1 10, partly := some (upTo 6 20), above := some 20 }
      catchment := { accepted := upTo 2 10, below := some 2, above := some 10 }
      order := { accepted := [1, 2, 3], partly := [4], above := some 4 }
      distance := distanceRule
      cover :=
        { accepted := [.croplands, .singleKharif, .singleNonKharif, .doubleCrop, .tripleCrop,
                       .barren, .shrubs, .trees]
          partly := []
          rejected := [.builtUp, .waterKharif, .waterKharifRabi, .waterKharifRabiZaid] } }
  | .contourTrenches =>
    { slope := { accepted := upTo 1 10, below := some 1, above := some 10 }
      catchment := { accepted := upTo 2 10, partly := some (upTo 10 20),
                     below := some 2, above := some 20 }
      order := { accepted := [1, 2, 3], partly := [4], above := some 4 }
      distance := distanceRule
      cover :=
        { accepted := [.barren, .shrubs, .trees]
          partly := [.singleKharif, .singleNonKharif, .doubleCrop, .tripleCrop, .croplands]
          rejected := [.builtUp, .waterKharif, .waterKharifRabi, .waterKharifRabiZaid] } }

/-- The table with two entries completed. For the 30-40 model, "Croplands" is accepted, as
each kind of cropping is. For loose boulders, the partially accepted slopes start where the
accepted ones end, as in every other row with two ranges. All other entries are kept. -/
def tableProposed : Structure → Rules
  | .model3040 =>
    let r := tableAsWritten .model3040
    { r with cover := { r.cover with accepted := .croplands :: r.cover.accepted } }
  | .looseBoulder =>
    let r := tableAsWritten .looseBoulder
    { r with slope := { r.slope with partly := some (upTo 10 20) } }
  | s => tableAsWritten s

/-! ## Policies -/

/-- Structures that are built across a stream or gully. -/
def Structure.onChannel : Structure → Bool
  | .checkDam | .looseBoulder => true
  | .farmPond | .model3040 | .contourTrenches => false

/-- The choices on which the description and this specification may differ. -/
structure Policy where
  table : Structure → Rules
  /-- A drainage distance up to this limit is not accepted. -/
  nearLimit : Structure → Option Rat
  /-- Take the catchment area of the cell nearest to the point, not the largest one near it. -/
  catchmentAtPoint : Structure → Bool
  /-- Replace a missing number by 0. -/
  missingIsZero : Bool
  /-- Compare values after rounding them to two decimals. -/
  roundFirst : Bool
  /-- Give no recommendation while a measure is not evaluated. -/
  needsAllMeasures : Bool
  /-- Say in the decision that some measure is only partially accepted. -/
  showsCaution : Bool
  /-- Refuse a latitude outside -90 to 90 or a longitude outside -180 to 180. -/
  checksCoordinates : Bool
  /-- The most failed measures that the comment lists. -/
  commentLimit : Nat

/-- The description, read literally. -/
def asWritten : Policy where
  table := tableAsWritten
  nearLimit _ := some 10
  catchmentAtPoint _ := false
  missingIsZero := true
  roundFirst := true
  needsAllMeasures := false
  showsCaution := false
  checksCoordinates := false
  commentLimit := 3

/-- What the check should do, according to this specification. -/
def proposed : Policy where
  table := tableProposed
  nearLimit s := if s.onChannel then none else some 10
  catchmentAtPoint s := !s.onChannel
  missingIsZero := false
  roundFirst := false
  needsAllMeasures := true
  showsCaution := true
  checksCoordinates := true
  commentLimit := 5

end SiteCheck
