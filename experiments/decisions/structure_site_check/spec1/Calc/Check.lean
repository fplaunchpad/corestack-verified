import Calc.Rules

/-! # Classification, decision and report -/

namespace SiteCheck

inductive Measure
  | slope | catchment | order | distance | cover
deriving Repr, DecidableEq

/-- The measures in the order in which they are reported. -/
def Measure.all : List Measure := [.slope, .catchment, .order, .distance, .cover]

def Measure.name : Measure → String
  | .slope => "Slope (%)"
  | .catchment => "Catchment area (ha)"
  | .order => "Stream order"
  | .distance => "Drainage distance (m)"
  | .cover => "Land cover"

/-- The values that are compared with the rules. -/
structure Measured where
  slope : Reading
  catchment : Reading
  order : Option Nat
  distance : Reading
  cover : Option LandCover
deriving Repr, DecidableEq

inductive Category
  | accepted | partlyAccepted | notAccepted | notEvaluated
deriving Repr, DecidableEq

/-- Why a measure has its category. -/
inductive Reason
  | inAccepted | inPartly | inRejected | inNeither | tooNearDrainage | noLineFound
  | noValue | unlisted
deriving Repr, DecidableEq

def Reason.category : Reason → Category
  | .inAccepted => .accepted
  | .inPartly => .partlyAccepted
  | .inRejected | .inNeither | .tooNearDrainage | .noLineFound => .notAccepted
  | .noValue | .unlisted => .notEvaluated

/-! ## One measure -/

def classifyNumber (r : NumRule) (q : Rat) : Reason :=
  if r.accepted.Contains q then .inAccepted
  else if ∃ p ∈ r.partly, p.Contains q then .inPartly
  else .inNeither

def classifyOrder (r : OrderRule) (n : Nat) : Reason :=
  if n ∈ r.accepted then .inAccepted
  else if n ∈ r.partly then .inPartly
  else .inNeither

def classifyCover (r : CoverRule) (c : LandCover) : Reason :=
  if c ∈ r.accepted then .inAccepted
  else if c ∈ r.partly then .inPartly
  else if c ∈ r.rejected then .inRejected
  else .unlisted

/-- The rule on being too near a drainage line comes before the ranges. -/
def classifyDistance (near : Option Rat) (r : NumRule) (q : Rat) : Reason :=
  if ∃ l ∈ near, q ≤ l then .tooNearDrainage else classifyNumber r q

/-- The number that a policy compares. -/
def Policy.prepare (p : Policy) : Reading → Reading
  | .value q => .value (if p.roundFirst then round2 q else q)
  | r => if p.missingIsZero then .value 0 else r

def Policy.prepareOrder (p : Policy) : Option Nat → Option Nat
  | some n => some n
  | none => if p.missingIsZero then some 0 else none

def classifyReading (f : Rat → Reason) : Reading → Reason
  | .missing => .noValue
  | .beyondSearch => .noLineFound
  | .value q => f q

def Policy.reason (p : Policy) (s : Structure) (m : Measured) : Measure → Reason
  | .slope => classifyReading (classifyNumber (p.table s).slope) (p.prepare m.slope)
  | .catchment =>
    classifyReading (classifyNumber (p.table s).catchment) (p.prepare m.catchment)
  | .order => match p.prepareOrder m.order with
    | none => .noValue
    | some n => classifyOrder (p.table s).order n
  | .distance =>
    classifyReading (classifyDistance (p.nearLimit s) (p.table s).distance)
      (p.prepare m.distance)
  | .cover => match m.cover with
    | none => .noValue
    | some c => classifyCover (p.table s).cover c

def Policy.category (p : Policy) (s : Structure) (m : Measured) (k : Measure) : Category :=
  (p.reason s m k).category

/-! ## The decision -/

inductive Decision
  | recommended | recommendedWithCaution | cannotDecide | notRecommended
deriving Repr, DecidableEq

def Decision.name : Decision → String
  | .recommended => "Recommended"
  | .recommendedWithCaution => "Recommended with caution"
  | .cannotDecide => "Cannot be decided"
  | .notRecommended => "Not Recommended"

/-- The decision as true or false. -/
def Decision.isRecommended : Decision → Bool
  | .recommended | .recommendedWithCaution => true
  | .cannotDecide | .notRecommended => false

/-- Some measure of the site has category `c`. -/
def Policy.Some (p : Policy) (s : Structure) (m : Measured) (c : Category) : Prop :=
  ∃ k ∈ Measure.all, p.category s m k = c

instance (p : Policy) (s : Structure) (m : Measured) (c : Category) :
    Decidable (p.Some s m c) := by unfold Policy.Some; exact inferInstance

def Policy.decide (p : Policy) (s : Structure) (m : Measured) : Decision :=
  if p.Some s m .notAccepted then .notRecommended
  else if p.needsAllMeasures ∧ p.Some s m .notEvaluated then .cannotDecide
  else if p.showsCaution ∧ p.Some s m .partlyAccepted then .recommendedWithCaution
  else .recommended

/-- The measures of a given category, in reporting order. -/
def Policy.having (p : Policy) (s : Structure) (m : Measured) (c : Category) : List Measure :=
  Measure.all.filter (fun k => p.category s m k = c)

/-! ## Texts -/

def Range.text (r : Range) : String :=
  match r.lo with
  | none => "at most " ++ showRat r.hi
  | some l => showRat l ++ " to " ++ showRat r.hi

def NumRule.text (r : NumRule) : String :=
  "accepted " ++ r.accepted.text ++
    (match r.partly with
     | none => ""
     | some p => "; partially accepted " ++ p.text)

def listText (xs : List String) : String :=
  if xs = [] then "none" else String.intercalate "; " xs

def Policy.ruleText (p : Policy) (s : Structure) : Measure → String
  | .slope => (p.table s).slope.text
  | .catchment => (p.table s).catchment.text
  | .order =>
    let r := (p.table s).order
    "accepted " ++ listText (r.accepted.map toString) ++
      "; partially accepted " ++ listText (r.partly.map toString)
  | .distance =>
    (match p.nearLimit s with
     | none => ""
     | some l => "not accepted up to " ++ showRat l ++ "; ") ++ (p.table s).distance.text
  | .cover =>
    let r := (p.table s).cover
    "accepted " ++ listText (r.accepted.map LandCover.name) ++
      "; partially accepted " ++ listText (r.partly.map LandCover.name) ++
      "; not accepted " ++ listText (r.rejected.map LandCover.name)

def Reason.text : Reason → String
  | .inAccepted => "in the accepted values"
  | .inPartly => "in the partially accepted values"
  | .inRejected => "in the values that are not accepted"
  | .inNeither => "outside the accepted and partially accepted values"
  | .tooNearDrainage => "too near a drainage line"
  | .noLineFound => "no drainage line within the search distance"
  | .noValue => "no value, so not evaluated"
  | .unlisted => "not in the rules, so not evaluated"

def Reading.text : Reading → String
  | .missing => "no data"
  | .beyondSearch => "more than " ++ showRat searchLimit
  | .value q => showRat q

def Policy.valueText (p : Policy) (m : Measured) : Measure → String
  | .slope => (p.prepare m.slope).text
  | .catchment => (p.prepare m.catchment).text
  | .order => match p.prepareOrder m.order with
    | none => "no data"
    | some n => toString n
  | .distance => (p.prepare m.distance).text
  | .cover => match m.cover with
    | none => "no class"
    | some c => c.name

def Policy.comment (p : Policy) (s : Structure) (m : Measured) : String :=
  let names (c : Category) (n : Nat) :=
    String.intercalate ", " (((p.having s m c).take n).map Measure.name)
  match p.decide s m with
  | .notRecommended => "Not accepted: " ++ names .notAccepted p.commentLimit
  | .cannotDecide => "Not evaluated: " ++ names .notEvaluated 5
  | .recommendedWithCaution => "Partially accepted: " ++ names .partlyAccepted 5
  | .recommended => "The site meets the rules"

/-! ## From a request to a report -/

/-- What the map layers hold around the point. -/
structure Maps where
  slopeDegrees : List Cell
  catchment : List Cell
  orderAtPoint : Option Nat
  /-- Distances to drainage lines; `none` if the layer has no data here. -/
  drainage : Option (List Rat)
  /-- The class worked out for the point and structure type. How that is done is outside the
  description, so it is an input. -/
  derivedCover : Structure → Option String
  /-- The name of the method that works it out. -/
  coverMethod : Structure → String

inductive Coordinate
  | missing | notANumber | degrees (q : Rat)
deriving Repr, DecidableEq

structure Request where
  latitude : Coordinate
  longitude : Coordinate
  structureType : Option String
  landCover : Option String := none

inductive Problem
  | missingInput | coordinateNotANumber | coordinateOutOfRange | noRules | mapsUnavailable
deriving Repr, DecidableEq

/-- The class to use: the supplied one, or the derived one if none, or only spaces, is given. -/
def coverUsed (supplied derived : Option String) : Option LandCover :=
  match supplied with
  | none => derived.bind LandCover.ofName
  | some t => if normalise t.toList = [] then derived.bind LandCover.ofName
              else LandCover.ofName t

def Policy.catchmentValue (p : Policy) (s : Structure) (cells : List Cell) : Option Rat :=
  if p.catchmentAtPoint s then
    (nearestCell (cells.filter (·.distance ≤ radius))).bind (·.value)
  else largest (valuesNear cells)

def Policy.measure (p : Policy) (s : Structure) (cover : Option String) (maps : Maps) :
    Measured where
  slope := .ofOption (meanSlope maps.slopeDegrees)
  catchment := .ofOption (p.catchmentValue s maps.catchment)
  order := maps.orderAtPoint
  distance := nearestLine maps.drainage
  cover := coverUsed cover (maps.derivedCover s)

structure Assessment where
  measure : Measure
  value : String
  category : Category
  explanation : String
  rule : String
deriving Repr, DecidableEq

structure Report where
  latitude : Rat
  longitude : Rat
  structureType : Structure
  decision : Decision
  isRecommended : Bool
  assessments : List Assessment
  comment : String
  /-- The unrounded measured values, with the land cover class that was used. -/
  measured : Measured
  smallestCatchment : Option Rat
  largestCatchment : Option Rat
  suppliedCover : Option String
  coverMethod : String
deriving Repr, DecidableEq

def Policy.assess (p : Policy) (s : Structure) (m : Measured) (k : Measure) : Assessment where
  measure := k
  value := p.valueText m k
  category := p.category s m k
  explanation := (p.reason s m k).text
  rule := p.ruleText s k

def Policy.report (p : Policy) (lat lon : Rat) (s : Structure) (cover : Option String)
    (maps : Maps) : Report :=
  let m := p.measure s cover maps
  { latitude := lat
    longitude := lon
    structureType := s
    decision := p.decide s m
    isRecommended := (p.decide s m).isRecommended
    assessments := Measure.all.map (p.assess s m)
    comment := p.comment s m
    measured := m
    smallestCatchment := smallest (valuesNear maps.catchment)
    largestCatchment := largest (valuesNear maps.catchment)
    suppliedCover := cover
    coverMethod := maps.coverMethod s }

def OnEarth (lat lon : Rat) : Prop := (-90 ≤ lat ∧ lat ≤ 90) ∧ (-180 ≤ lon ∧ lon ≤ 180)

instance (lat lon : Rat) : Decidable (OnEarth lat lon) := by
  unfold OnEarth; exact inferInstance

/-- The whole calculation. `maps = none` means that the map service is unavailable. -/
def check (p : Policy) (r : Request) (maps : Option Maps) : Except Problem Report :=
  match r.latitude, r.longitude, r.structureType with
  | .missing, _, _ | _, .missing, _ | _, _, none => .error .missingInput
  | .notANumber, _, _ | _, .notANumber, _ => .error .coordinateNotANumber
  | .degrees lat, .degrees lon, some t =>
    if p.checksCoordinates ∧ ¬ OnEarth lat lon then .error .coordinateOutOfRange
    else match Structure.ofName t, maps with
      | none, _ => .error .noRules
      | some _, none => .error .mapsUnavailable
      | some s, some maps => .ok (p.report lat lon s r.landCover maps)

end SiteCheck
