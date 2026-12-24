import Calc.Properties
/-! # The worked example, and cases where a choice matters -/

namespace Calc.Example

/-! ## The slope conversion against known tangents -/

def near (a b tol : Rat) : Bool := a - b ≤ tol && b - a ≤ tol

example : percentOfDegrees 0 = 0 := by decide +kernel
/-- tan 45° = 1 -/
example : near (percentOfDegrees 45) 100 (1 / 10 ^ 12) = true := by decide +kernel
/-- tan² 60° = 3 -/
example : near (percentOfDegrees 60 ^ 2) 30000 (1 / 10 ^ 9) = true := by decide +kernel
/-- tan² 30° = 1/3 -/
example : near (3 * percentOfDegrees 30 ^ 2) 10000 (1 / 10 ^ 9) = true := by decide +kernel
/-- tan 89° × tan 1° = 1 -/
example : near (percentOfDegrees 89 * percentOfDegrees 1) 10000 (1 / 10 ^ 9) = true := by
  decide +kernel
/-- A steeper slope in whole degrees has a larger percentage. -/
example : ∀ d ∈ List.range 89,
    percentOfDegrees (d : Nat) < percentOfDegrees ((d + 1 : Nat)) := by decide +kernel

/-! ## The worked example -/

def layers (distance : Rat) : Layers where
  slopeDegrees := [⟨0, some 5⟩, ⟨20, some 5⟩, ⟨30, some 5⟩, ⟨31, some 40⟩]
  catchment := [⟨0, some 12⟩, ⟨20, some 55⟩, ⟨30, some 30⟩, ⟨31, some 900⟩]
  streamOrder := some 2
  drainageLines := some [400, distance]

def services (distance : Rat) : Services where
  layers := fun _ _ => some (layers distance)
  derivedCover := fun _ _ _ => none
  coverMethod := fun _ => "not described"

def request : Request where
  latitude := .number (12 + 99 / 100)
  longitude := .number (80 + 23 / 100)
  structureType := some "check_dam"
  landCover := some "Barren lands"

def result (distance : Rat) : Option Report := (check (services distance) request).toOption

example : (result 45).map (·.decision) = some .recommended := by decide +kernel

example : (result 45).map (fun r => r.assessments.map fun a => (a.measure, a.category)) =
    some [(.slope, .accepted), (.catchment, .partially), (.order, .accepted),
      (.drainage, .accepted), (.cover, .partially)] := by decide +kernel

example : (result 45).map (fun r => (r.slope, r.smallestCatchment, r.largestCatchment,
      r.streamOrder, r.drainage)) =
    some (some (875 / 100), some 12, some 55, some 2, .at 45) := by decide +kernel

example : (result 8).map (fun r => (r.decision, r.comment.failed)) =
    some (.notRecommended, [.drainage]) := by decide +kernel

#guard (result 45).map (fun r => r.assessments.map (·.value)) ==
  some ["8.75", "55", "2", "45", "Barren lands"]
#guard (result 45).map (·.comment.text) ==
  some "Partially accepted: Catchment area (ha), Land cover"
#guard LandCover.ofName? "  bArren LANDS " == some .barren
#guard LandCover.ofName? "Barren  lands" == none

/-! ## Cases where a choice matters -/

/-- The measures of the worked example, with the slope exactly 8.75%. -/
def m : Measures := ⟨some (875 / 100), some 55, some 2, .at 45, some .barren⟩

/-- Decision 1: with no slope the check dam is undetermined; a slope of 0 in place of
the missing value would make it recommended. -/
example : decide .checkDam { m with slope := none } = .undetermined ∧
    decide .checkDam { m with slope := some 0 } = .recommended := by decide +kernel

/-- A missing value does not hide a failed measure. -/
example : decide .checkDam { m with slope := none, cover := some .builtUp } =
    .notRecommended := by decide +kernel

/-- Decision 8: with no line within 10,000 m the site fails as too far, not as too near. -/
example : reason .checkDam { m with drainage := .noneWithinLimit } .drainage =
    .noDrainageNearby := by decide +kernel

/-- Decision 11: 15.004% is over the limit, though it is displayed as 15. -/
example : decide .checkDam { m with slope := some (15004 / 1000) } = .notRecommended ∧
    decide .checkDam { m with slope := some (round2 (15004 / 1000)) } = .recommended := by
  decide +kernel

/-- Shared ends belong to the accepted range. -/
example : category .checkDam { m with catchment := some 40 } .catchment = .accepted ∧
    category .checkDam { m with drainage := .at 60 } .drainage = .accepted ∧
    category .checkDam { m with drainage := .at 10 } .drainage = .notAccepted := by
  decide +kernel

/-- Decision 5: an unknown class does not lead to a recommendation. -/
example : decide .checkDam { m with cover := (usedCover (some "Orchard") (some .barren)).1 } =
    .undetermined := by decide +kernel

/-- Decision 14: all failed measures are listed. -/
example : (comment .checkDam ⟨some 30, some 5, some 7, .at 200, some .trees⟩).failed =
    Measure.all := by decide +kernel

/-- Each structure has a site that is recommended, so no set of rules is contradictory. -/
example : decide .checkDam m = .recommended ∧
    decide .farmPond ⟨some 2, some 2, some 2, .at 45, some .croplands⟩ = .recommended ∧
    decide .model3040 ⟨some 5, some 5, some 2, .at 45, some .croplands⟩ = .recommended ∧
    decide .looseBoulder ⟨some 5, some 5, some 2, .at 45, some .trees⟩ = .recommended ∧
    decide .contourTrenches ⟨some 5, some 5, some 2, .at 45, some .barren⟩ = .recommended := by
  decide +kernel

/-! ## Messages -/

def outcome (r : Request) (sv : Services := services 45) : Option Problem :=
  match check sv r with
  | .error p => some p
  | .ok _ => none

example : outcome { request with latitude := .absent } = some .missingCoordinates := by
  decide +kernel
example : outcome { request with longitude := .notANumber "east" } =
    some .coordinatesNotNumbers := by decide +kernel
example : outcome { request with latitude := .number 120 } = some .coordinatesOutOfRange := by
  decide +kernel
example : outcome { request with structureType := none } = some .missingStructure := by
  decide +kernel
example : outcome { request with structureType := some "canal" } = some (.noRules "canal") := by
  decide +kernel
example : outcome request { services 45 with layers := fun _ _ => none } =
    some .mapsUnavailable := by decide +kernel

end Calc.Example

#print axioms Calc.check_ok_iff
#print axioms Calc.decision_stands
