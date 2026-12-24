import Calc.Properties

/-! # The worked example, and sites on which the two policies differ -/

namespace SiteCheck

/-! ## The slope conversion at known angles, and its growth -/

/-- `a` and `b` differ by at most 10⁻⁹. -/
def Near (a b : Rat) : Prop := a - b ≤ 1 / 1000000000 ∧ b - a ≤ 1 / 1000000000

instance (a b : Rat) : Decidable (Near a b) := by unfold Near; exact inferInstance

example : percentOfDegrees 0 = 0 := by decide +kernel
example : Near (percentOfDegrees 45) 100 := by decide +kernel
/-- tan² 30° = 1/3 and tan² 60° = 3. -/
example : Near ((percentOfDegrees 30 / 100) ^ 2) (1 / 3) ∧
    Near ((percentOfDegrees 60 / 100) ^ 2) 3 := by decide +kernel
/-- The percentage grows from each whole degree to the next, up to 89°. -/
example : ∀ n ∈ List.range 89,
    percentOfDegrees (n : Nat) < percentOfDegrees ((n + 1 : Nat) : Rat) := by decide +kernel

/-! ## The worked example -/

def exampleMaps (drainage : Rat) : Maps where
  slopeDegrees := [⟨0, some 5⟩, ⟨30, some 5⟩, ⟨30, some 5⟩, ⟨31, some 40⟩]
  catchment := [⟨0, some 12⟩, ⟨30, some 55⟩, ⟨30, some 20⟩, ⟨60, some 900⟩]
  orderAtPoint := some 2
  drainage := some [300, drainage]
  derivedCover _ := none
  coverMethod _ := "not used"

def exampleRequest : Request where
  latitude := .degrees 13
  longitude := .degrees 80
  structureType := some "check_dam"
  landCover := some " barren LANDS "

def exampleMeasured (p : Policy) (d : Rat) : Measured :=
  p.measure .checkDam exampleRequest.landCover (exampleMaps d)

/-- The decision and the category of each measure. -/
def outcome (p : Policy) (r : Request) (maps : Option Maps) :
    Except Problem (Decision × List Category) :=
  (check p r maps).map fun rep => (rep.decision, rep.assessments.map (·.category))

deriving instance DecidableEq for Except

example : (exampleMeasured asWritten 45).slope.text = "8.75" := by decide +kernel
example : (exampleMeasured asWritten 45).catchment = .value 55 := by decide +kernel

theorem worked_example : outcome asWritten exampleRequest (some (exampleMaps 45)) =
    .ok (.recommended,
      [.accepted, .partlyAccepted, .accepted, .accepted, .partlyAccepted]) := by
  decide +kernel

theorem worked_example_near : outcome asWritten exampleRequest (some (exampleMaps 8)) =
    .ok (.notRecommended,
      [.accepted, .partlyAccepted, .accepted, .notAccepted, .partlyAccepted]) := by
  decide +kernel

/-- The proposal gives the same categories, and the decision mentions the partial ones. -/
theorem worked_example_proposed : outcome proposed exampleRequest (some (exampleMaps 45)) =
    .ok (.recommendedWithCaution,
      [.accepted, .partlyAccepted, .accepted, .accepted, .partlyAccepted]) := by
  decide +kernel

/-- **Departure from the worked example.** A check dam is built across a stream, so the
proposal does not reject it for being 8 m from the drainage line. -/
theorem worked_example_near_proposed :
    outcome proposed exampleRequest (some (exampleMaps 8)) =
    .ok (.recommendedWithCaution,
      [.accepted, .partlyAccepted, .accepted, .accepted, .partlyAccepted]) := by
  decide +kernel

/-! ## Where the policies differ -/

/-- A check dam site with every measure accepted. -/
def goodDam : Measured := ⟨.value 5, .value 20, some 2, .value 45, some .croplands⟩

example : asWritten.decide .checkDam goodDam = .recommended ∧
    proposed.decide .checkDam goodDam = .recommended := by decide +kernel

/-- No slope data and no land cover: recommended as written, undecided in the proposal. -/
theorem missing_data_recommended :
    let m := { goodDam with slope := .missing, cover := none }
    asWritten.decide .checkDam m = .recommended ∧
      proposed.decide .checkDam m = .cannotDecide := by decide +kernel

/-- As written, supplying the missing slope (20%) can overturn a recommendation. -/
theorem written_overturned :
    ∃ m m', Fills m m' ∧ asWritten.decide .checkDam m = .recommended ∧
      asWritten.decide .checkDam m' = .notRecommended :=
  ⟨{ goodDam with slope := .missing }, { goodDam with slope := .value 20 },
    ⟨.inl rfl, .inr rfl, .inr rfl, .inr rfl, .inr rfl⟩, by decide +kernel, by decide +kernel⟩

/-- No drainage line within 10 km: as written, the reason is "too near a drainage line". -/
theorem far_reported_as_near :
    let m := { goodDam with distance := .beyondSearch }
    asWritten.reason .checkDam m .distance = .tooNearDrainage ∧
      proposed.reason .checkDam m .distance = .noLineFound := by decide +kernel

/-- Rounding first accepts a slope of 15.004% against a maximum of 15. -/
theorem rounding_changes_decision :
    let m := { goodDam with slope := .value (15004 / 1000) }
    asWritten.decide .checkDam m = .recommended ∧
      proposed.decide .checkDam m = .notRecommended := by decide +kernel

/-- A pond whose own cell has 1.5 ha fails as written if a stream cell lies 30 m away. -/
theorem pond_beside_stream :
    let cells : List Cell := [⟨5, some (3 / 2)⟩, ⟨30, some 400⟩]
    asWritten.catchmentValue .farmPond cells = some 400 ∧
      proposed.catchmentValue .farmPond cells = some (3 / 2) := by decide +kernel

/-- A failing site: the comment as written omits the last two of five failed measures. -/
theorem comment_omits :
    let m : Measured := ⟨.value 20, .value 5, some 7, .value 200, some .builtUp⟩
    asWritten.comment .checkDam m =
        "Not accepted: Slope (%), Catchment area (ha), Stream order" ∧
      proposed.comment .checkDam m =
        "Not accepted: Slope (%), Catchment area (ha), Stream order, " ++
          "Drainage distance (m), Land cover" := by decide +kernel

/-- Messages. -/
example : outcome proposed { exampleRequest with latitude := .missing } none =
    .error .missingInput := by decide +kernel
example : outcome proposed { exampleRequest with longitude := .notANumber } none =
    .error .coordinateNotANumber := by decide +kernel
example : outcome proposed { exampleRequest with latitude := .degrees 130 } none =
    .error .coordinateOutOfRange := by decide +kernel
example : outcome proposed { exampleRequest with structureType := some "well" } none =
    .error .noRules := by decide +kernel
example : outcome proposed exampleRequest none = .error .mapsUnavailable := by
  decide +kernel

#guard_msgs (drop info) in
#eval (check proposed exampleRequest (some (exampleMaps 45))).toOption

/-- info: 'SiteCheck.proposed_decision_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposed_decision_stable

/-- info: 'SiteCheck.worked_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms worked_example

end SiteCheck
