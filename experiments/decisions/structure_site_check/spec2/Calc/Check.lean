import Calc.Measure
/-! # Classification, decision and report -/

namespace Calc

inductive Measure where
  | slope | catchment | order | drainage | cover
  deriving DecidableEq, Repr

namespace Measure

/-- The order in which measures are reported. -/
def all : List Measure := [slope, catchment, order, drainage, cover]

def label : Measure → String
  | slope => "Slope (%)"
  | catchment => "Catchment area (ha)"
  | order => "Stream order"
  | drainage => "Drainage distance (m)"
  | cover => "Land cover"

end Measure

/-- Why a measure has its category. The category and the explanation are both read
from it, so they cannot disagree. -/
inductive Reason where
  | inAccepted | inPartial | inNotAccepted | tooCloseToDrainage | noDrainageNearby | noValue
  deriving DecidableEq, Repr

def Reason.category : Reason → Category
  | inAccepted => .accepted
  | inPartial => .partially
  | inNotAccepted | tooCloseToDrainage | noDrainageNearby => .notAccepted
  | noValue => .notEvaluated

def Reason.text : Reason → String
  | inAccepted => "the value meets the accepted rule"
  | inPartial => "the value meets only the partially accepted rule"
  | inNotAccepted => "the value meets neither the accepted nor the partially accepted rule"
  | tooCloseToDrainage => "the site is too close to a drainage line"
  | noDrainageNearby => "there is no drainage line within the search limit"
  | noValue => "there is no value for the site, so the rule was not applied"

def BandRule.classify (r : BandRule) (x : Rat) : Reason :=
  if r.accepted.Holds x then .inAccepted
  else match r.partially with
    | some p => if p.Holds x then .inPartial else .inNotAccepted
    | none => .inNotAccepted

def OrderRule.classify (r : OrderRule) (n : Nat) : Reason :=
  if n ∈ r.accepted then .inAccepted
  else if n ∈ r.partially then .inPartial
  else .inNotAccepted

def Rules.classifyDrainage (r : Rules) : Drainage → Reason
  | .noData => .noValue
  | .noneWithinLimit => .noDrainageNearby
  | .at d => if d ≤ r.tooClose then .tooCloseToDrainage else r.drainage.classify d

def coverReason : Category → Reason
  | .accepted => .inAccepted
  | .partially => .inPartial
  | .notAccepted => .inNotAccepted
  | .notEvaluated => .noValue

def reason (s : Structure) (m : Measures) : Measure → Reason
  | .slope => (m.slope.map (rules s).slope.classify).getD .noValue
  | .catchment => (m.catchment.map (rules s).catchment.classify).getD .noValue
  | .order => (m.order.map (rules s).order.classify).getD .noValue
  | .drainage => (rules s).classifyDrainage m.drainage
  | .cover => (m.cover.map fun c => coverReason ((rules s).cover c)).getD .noValue

def category (s : Structure) (m : Measures) (k : Measure) : Category := (reason s m k).category

/-- `undetermined`: nothing measured rules the site out, but a measure is missing
(Decision 1). -/
inductive Decision where
  | recommended | notRecommended | undetermined
  deriving DecidableEq, Repr

def Decision.text : Decision → String
  | recommended => "Recommended"
  | notRecommended => "Not Recommended"
  | undetermined => "Undetermined"

/-- The decision as true or false; an undetermined site has neither. -/
def Decision.asBool : Decision → Option Bool
  | recommended => some true
  | notRecommended => some false
  | undetermined => none

/-- The measures in a category, in reporting order. -/
def inCategory (s : Structure) (m : Measures) (c : Category) : List Measure :=
  Measure.all.filter fun k => category s m k = c

def decide (s : Structure) (m : Measures) : Decision :=
  if inCategory s m .notAccepted ≠ [] then .notRecommended
  else if inCategory s m .notEvaluated ≠ [] then .undetermined
  else .recommended

/-! ## The report -/

def showRange (r : Range) : String := showRat r.lo ++ " to " ++ showRat r.hi

def BandRule.text (r : BandRule) : String :=
  "accepted " ++ showRange r.accepted ++
    match r.partially with
    | some p => "; partially accepted " ++ showRange p
    | none => ""

def showOrders (ns : List Nat) : String := ", ".intercalate (ns.map toString)

def showCovers (r : Rules) (c : Category) : String :=
  "; ".intercalate ((LandCover.all.filter fun k => r.cover k = c).map (·.name))

def ruleText (s : Structure) : Measure → String
  | .slope => (rules s).slope.text
  | .catchment => (rules s).catchment.text
  | .order => "accepted " ++ showOrders (rules s).order.accepted ++
      (if (rules s).order.partially = [] then ""
       else "; partially accepted " ++ showOrders (rules s).order.partially)
  | .drainage => "not accepted at " ++ showRat (rules s).tooClose ++ " or less; " ++
      (rules s).drainage.text
  | .cover => "accepted: " ++ showCovers (rules s) .accepted ++
      ". Partially accepted: " ++ showCovers (rules s) .partially ++
      ". Not accepted: " ++ showCovers (rules s) .notAccepted

def valueText (m : Measures) : Measure → String
  | .slope => (m.slope.map showRat).getD "no value"
  | .catchment => (m.catchment.map showRat).getD "no value"
  | .order => (m.order.map toString).getD "no value"
  | .drainage => match m.drainage with
    | .at d => showRat d
    | .noneWithinLimit => "more than " ++ showRat searchLimit
    | .noData => "no value"
  | .cover => (m.cover.map (·.name)).getD "no value"

structure Assessment where
  measure : Measure
  value : String
  category : Category
  explanation : String
  rule : String

def assess (s : Structure) (m : Measures) (k : Measure) : Assessment where
  measure := k
  value := valueText m k
  category := category s m k
  explanation := (reason s m k).text
  rule := ruleText s k

/-- The overall comment: every failed measure (Decision 14), and the measures that are
only partially accepted or have no value, whatever the decision (Decision 9). -/
structure Comment where
  failed : List Measure
  cautions : List Measure
  missing : List Measure
  deriving DecidableEq, Repr

def comment (s : Structure) (m : Measures) : Comment where
  failed := inCategory s m .notAccepted
  cautions := inCategory s m .partially
  missing := inCategory s m .notEvaluated

def Comment.text (c : Comment) : String :=
  let part (title : String) (ks : List Measure) : List String :=
    if ks = [] then [] else [title ++ ": " ++ ", ".intercalate (ks.map (·.label))]
  let parts := part "Not accepted" c.failed ++ part "Partially accepted" c.cautions ++
    part "No value" c.missing
  if parts = [] then "All measures are accepted" else ". ".intercalate parts

/-- Where the land cover class used in the decision came from. -/
inductive CoverSource where
  | request | map
  deriving DecidableEq, Repr

structure Report where
  latitude : Rat
  longitude : Rat
  structureType : Structure
  decision : Decision
  assessments : List Assessment
  comment : Comment
  /-- the measured values, rounded for display -/
  slope : Option Rat
  smallestCatchment : Option Rat
  largestCatchment : Option Rat
  streamOrder : Option Nat
  drainage : Drainage
  /-- as written in the request -/
  coverSupplied : Option String
  /-- the class used in the decision, and its source; `DESCRIPTION.md` reports only the
  supplied class, which does not show a class worked out from the map -/
  coverUsed : Option LandCover
  coverSource : CoverSource
  /-- how the class is worked out for this structure type when none is supplied -/
  coverMethod : String

/-! ## The request, the services and the messages -/

inductive Coordinate where
  | absent
  | notANumber (text : String)
  | number (q : Rat)

structure Request where
  latitude : Coordinate
  longitude : Coordinate
  structureType : Option String
  landCover : Option String := none

/-- What the check asks of other systems. `DESCRIPTION.md` does not say how a land cover
class is worked out for a point, so it is an input here (Decision 12). -/
structure Services where
  /-- `none` when the map service is unavailable -/
  layers : (latitude longitude : Rat) → Option Layers
  derivedCover : (latitude longitude : Rat) → Structure → Option LandCover
  coverMethod : Structure → String

/-- The message that replaces the results. -/
inductive Problem where
  | missingCoordinates | coordinatesNotNumbers | coordinatesOutOfRange
  | missingStructure | noRules (name : String) | mapsUnavailable
  deriving DecidableEq, Repr

def Problem.text : Problem → String
  | missingCoordinates => "The latitude or longitude is missing"
  | coordinatesNotNumbers => "The latitude and longitude must be numbers"
  | coordinatesOutOfRange =>
      "The latitude must be from -90 to 90 and the longitude from -180 to 180"
  | missingStructure => "The structure type is missing"
  | noRules n => "There are no rules for the structure " ++ n
  | mapsUnavailable => "The map service is unavailable"

def validPoint (lat lon : Rat) : Prop := -90 ≤ lat ∧ lat ≤ 90 ∧ -180 ≤ lon ∧ lon ≤ 180

instance (lat lon : Rat) : Decidable (validPoint lat lon) :=
  inferInstanceAs (Decidable (_ ∧ _))

def readPoint : Coordinate → Coordinate → Except Problem (Rat × Rat)
  | .absent, _ | _, .absent => .error .missingCoordinates
  | .notANumber _, _ | _, .notANumber _ => .error .coordinatesNotNumbers
  | .number lat, .number lon =>
      if validPoint lat lon then .ok (lat, lon) else .error .coordinatesOutOfRange

def readStructure : Option String → Except Problem Structure
  | none => .error .missingStructure
  | some n => match Structure.ofName? n with
    | some s => .ok s
    | none => .error (.noRules n)

/-- The class used. A supplied class has precedence. A supplied name that is not one of
the classes gives no class; it is not replaced by the class from the map (Decision 5). -/
def usedCover (supplied : Option String) (derived : Option LandCover) :
    Option LandCover × CoverSource :=
  match supplied with
  | some n => (LandCover.ofName? n, .request)
  | none => (derived, .map)

def report (lat lon : Rat) (s : Structure) (l : Layers) (supplied : Option String)
    (derived : Option LandCover) (method : String) : Report :=
  let used := usedCover supplied derived
  let m := measure l used.1
  { latitude := lat, longitude := lon, structureType := s
    decision := decide s m
    assessments := Measure.all.map (assess s m)
    comment := comment s m
    slope := m.slope.map round2
    smallestCatchment := (smallest? (catchmentValues l)).map round2
    largestCatchment := m.catchment.map round2
    streamOrder := m.order
    drainage := match m.drainage with
      | .at d => .at (round2 d)
      | other => other
    coverSupplied := supplied
    coverUsed := used.1
    coverSource := used.2
    coverMethod := method }

def check (sv : Services) (r : Request) : Except Problem Report :=
  match readPoint r.latitude r.longitude with
  | .error p => .error p
  | .ok (lat, lon) => match readStructure r.structureType with
    | .error p => .error p
    | .ok s => match sv.layers lat lon with
      | none => .error .mapsUnavailable
      | some l => .ok (report lat lon s l r.landCover (sv.derivedCover lat lon s)
          (sv.coverMethod s))

end Calc
