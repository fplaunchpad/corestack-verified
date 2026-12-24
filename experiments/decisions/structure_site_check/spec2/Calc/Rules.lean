/-! # The rules decided beforehand for each structure -/

namespace Calc

inductive Structure where
  | checkDam | farmPond | model3040 | looseBoulder | contourTrenches
  deriving DecidableEq, Repr

namespace Structure

def all : List Structure := [checkDam, farmPond, model3040, looseBoulder, contourTrenches]

def name : Structure → String
  | checkDam => "check_dam"
  | farmPond => "farm_pond"
  | model3040 => "30_40_model_structure"
  | looseBoulder => "loose_boulder_structure"
  | contourTrenches => "continuous_contour_trenches_cct"

/-- A structure name with no rules gives `none`. -/
def ofName? (s : String) : Option Structure := all.find? (·.name == s)

end Structure

inductive LandCover where
  | croplands | singleKharif | singleNonKharif | double | triple
  | barren | shrubs | trees | builtUp
  | kharifWater | kharifRabiWater | kharifRabiZaidWater
  deriving DecidableEq, Repr

namespace LandCover

def all : List LandCover :=
  [croplands, singleKharif, singleNonKharif, double, triple, barren, shrubs, trees,
   builtUp, kharifWater, kharifRabiWater, kharifRabiZaidWater]

def name : LandCover → String
  | croplands => "Croplands"
  | singleKharif => "Single Kharif Cropping"
  | singleNonKharif => "Single non-Kharif cropping"
  | double => "Double cropping"
  | triple => "Triple cropping"
  | barren => "Barren lands"
  | shrubs => "Shrubs/Scrubs"
  | trees => "Trees/forest"
  | builtUp => "Built-up"
  | kharifWater => "Kharif water"
  | kharifRabiWater => "Kharif and rabi water"
  | kharifRabiZaidWater => "Kharif, rabi and zaid water"

/-- Drops outer spaces. -/
def trimSpaces (cs : List Char) : List Char :=
  ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- The form in which two class names are compared: no outer spaces, no capitals. -/
def normalise (s : String) : List Char := (trimSpaces s.toList).map Char.toLower

def ofName? (s : String) : Option LandCover :=
  all.find? fun c => normalise c.name == normalise s

/-- Land under seasonal or perennial water. -/
def isWater : LandCover → Bool
  | kharifWater | kharifRabiWater | kharifRabiZaidWater => true
  | _ => false

end LandCover

/-- The category of one measure. -/
inductive Category where
  | accepted | partially | notAccepted | notEvaluated
  deriving DecidableEq, Repr

/-- An interval; both ends belong to it. -/
structure Range where
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

def Range.Holds (r : Range) (x : Rat) : Prop := r.lo ≤ x ∧ x ≤ r.hi

instance (r : Range) (x : Rat) : Decidable (r.Holds x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Rule for a measure on a scale. `accepted` has precedence at a shared end;
a value in neither range is not accepted. -/
structure BandRule where
  accepted : Range
  partially : Option Range := none

/-- Rule for the stream order. An order in neither list is not accepted. -/
structure OrderRule where
  accepted : List Nat
  partially : List Nat := []

structure Rules where
  /-- percent -/
  slope : BandRule
  /-- hectares -/
  catchment : BandRule
  order : OrderRule
  /-- metres -/
  drainage : BandRule
  /-- A site at this distance (m) from a drainage line, or nearer, is not accepted. -/
  tooClose : Rat
  /-- Total, so that every class has a rule for every structure. -/
  cover : LandCover → Category

/-- The drainage distance bands, the same for all structures. -/
def drainageBand : BandRule := ⟨⟨0, 60⟩, some ⟨60, 150⟩⟩

open LandCover in
def rules : Structure → Rules
  | .checkDam => {
      -- Slope cannot be negative, so "maximum 15" is the range 0 to 15.
      slope := ⟨⟨0, 15⟩, none⟩
      catchment := ⟨⟨10, 40⟩, some ⟨40, 100⟩⟩
      order := ⟨[1, 2, 3], [4, 5, 6]⟩
      drainage := drainageBand
      tooClose := 10            -- Decision 2
      cover := fun
        | croplands | singleKharif | singleNonKharif | double | triple => .accepted
        | barren | shrubs => .partially
        | trees | builtUp | kharifWater | kharifRabiZaidWater | kharifRabiWater => .notAccepted }
  | .farmPond => {
      slope := ⟨⟨0, 6⟩, none⟩
      catchment := ⟨⟨1, 2⟩, none⟩
      order := ⟨[2, 3, 4, 5, 6], []⟩   -- Decision 7
      drainage := drainageBand
      tooClose := 10
      cover := fun
        | singleKharif | singleNonKharif | croplands | shrubs | barren | double => .accepted
        | trees | builtUp | kharifWater | kharifRabiWater | kharifRabiZaidWater
        | triple => .notAccepted }
  | .model3040 => {
      slope := ⟨⟨3, 10⟩, none⟩
      catchment := ⟨⟨1, 10⟩, none⟩
      order := ⟨[2, 3, 4, 5, 6], []⟩   -- Decision 7
      drainage := drainageBand
      tooClose := 10
      cover := fun
        | singleKharif | singleNonKharif | double | triple | barren | shrubs => .accepted
        | croplands => .accepted      -- Decision 6: the table has no entry
        | trees => .partially
        | builtUp | kharifWater | kharifRabiWater | kharifRabiZaidWater => .notAccepted }
  | .looseBoulder => {
      -- Decision 10: the table's partial range is 6 to 20, overlapping 1 to 10.
      -- Decision 13: a slope below 1% is in neither range.
      slope := ⟨⟨1, 10⟩, some ⟨10, 20⟩⟩
      catchment := ⟨⟨2, 10⟩, none⟩
      order := ⟨[1, 2, 3], [4]⟩
      drainage := drainageBand
      tooClose := 10
      cover := fun
        | croplands | singleKharif | singleNonKharif | double | triple
        | barren | shrubs | trees => .accepted
        | builtUp | kharifWater | kharifRabiWater | kharifRabiZaidWater => .notAccepted }
  | .contourTrenches => {
      slope := ⟨⟨1, 10⟩, none⟩
      catchment := ⟨⟨2, 10⟩, some ⟨10, 20⟩⟩
      order := ⟨[1, 2, 3], [4]⟩
      drainage := drainageBand
      tooClose := 10
      cover := fun
        | barren | shrubs | trees => .accepted
        | singleKharif | singleNonKharif | double | triple | croplands => .partially
        | builtUp | kharifWater | kharifRabiWater | kharifRabiZaidWater => .notAccepted }

end Calc
