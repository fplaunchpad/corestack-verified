/-! # Groundwater figures for each micro-watershed

What the yearly map layers and the workbook sheet should contain, given the
measured overlaps between micro-watersheds and assessment areas.

Quantities are exact rationals: hectares for areas, percent for stage and
share, billion cubic metres (bcm) for volumes. Polygon geometry is outside this
file; the measured areas and overlaps, in an equal-area projection, are inputs.
A missing quantity is `none`, never a number (D5). Numbered references such as (D1)
point to `DECISIONS.md`.
-/

namespace Groundwater

/-! ## Inputs -/

inductive Class
  | safe | semiCritical | critical | overExploited | saline | lake | hillyArea
  deriving DecidableEq, Repr

/-- Classes defined by a stage of extraction. -/
def Class.hasStage : Class → Bool
  | .safe | .semiCritical | .critical | .overExploited => true
  | .saline | .lake | .hillyArea => false

def Class.label : Class → String
  | .safe => "Safe" | .semiCritical => "Semi-Critical" | .critical => "Critical"
  | .overExploited => "Over-Exploited" | .saline => "Saline" | .lake => "Lake"
  | .hillyArea => "Hilly Area"

/-- The class that a stage in percent falls in. Used only to check the source. -/
def classOfStage (s : Rat) : Class :=
  if s ≤ 70 then .safe else if s ≤ 90 then .semiCritical
  else if s ≤ 100 then .critical else .overExploited

/-- One assessment area of a year's national map. All volumes are totals for the
whole assessment area. -/
structure Assessment where
  id : Nat
  cls : Option Class
  /-- Percent: 100 × total extraction / annual extractable resource. -/
  stage : Option Rat
  irrigation : Option Rat
  domesticIndustrial : Option Rat
  total : Option Rat
  recharge : Option Rat
  discharge : Option Rat
  /-- Annual extractable resource: recharge less natural discharge (D13). -/
  availability : Option Rat
  deriving DecidableEq, Repr

/-- One polygon of the overlay of a micro-watershed on the assessment map. -/
structure Piece where
  areaId : Nat
  ha : Rat
  deriving DecidableEq, Repr

structure Watershed where
  id : Nat
  /-- Area attribute, where present. -/
  suppliedHa : Option Rat
  /-- Area of the boundary in the projection used for the overlaps. -/
  boundaryHa : Rat
  pieces : List Piece
  deriving DecidableEq, Repr

structure YearInput where
  year : Nat
  areas : List Assessment
  watersheds : List Watershed
  deriving DecidableEq, Repr

/-! ## Choosing the assessment area -/

/-- Overlap with one assessment area, over all the polygons it is mapped as (D14). -/
def Watershed.overlap (w : Watershed) (areaId : Nat) : Rat :=
  ((w.pieces.filter (·.areaId == areaId)).map (·.ha)).sum

structure Candidate where
  area : Assessment
  ha : Rat
  deriving DecidableEq, Repr

/-- The assessment areas that `w` overlaps. -/
def candidates (areas : List Assessment) (w : Watershed) : List Candidate :=
  (areas.map fun a => ⟨a, w.overlap a.id⟩).filter fun c => decide (0 < c.ha)

/-- Larger overlap first; the lower identifier on a tie. -/
def Candidate.beats (c d : Candidate) : Prop :=
  d.ha < c.ha ∨ (c.ha = d.ha ∧ c.area.id < d.area.id)

instance (c d : Candidate) : Decidable (c.beats d) :=
  inferInstanceAs (Decidable (_ ∨ _))

def best : List Candidate → Option Candidate
  | [] => none
  | c :: cs =>
    match best cs with
    | none => some c
    | some d => if d.beats c then some d else some c

/-- Percent of the micro-watershed's own boundary area (D11). -/
def Watershed.share (w : Watershed) (ha : Rat) : Rat := ha / w.boundaryHa * 100

/-- What is known of one micro-watershed in one year. -/
inductive Outcome
  /-- No assessment area overlaps it. -/
  | noOverlap
  /-- The largest overlap covers half of it or less, so no figures are given (D2). -/
  | noMajority (c : Candidate) (share : Rat)
  /-- More than half of it lies in the assessment area of `c`. -/
  | assigned (c : Candidate) (share : Rat)
  deriving DecidableEq, Repr

def outcome (areas : List Assessment) (w : Watershed) : Outcome :=
  match best (candidates areas w) with
  | none => .noOverlap
  | some c =>
    if 50 < w.share c.ha then .assigned c (w.share c.ha) else .noMajority c (w.share c.ha)

/-! ## The yearly map layer -/

/-- Stage is given only for a class that is defined by one (D8). -/
def Assessment.publishedStage (a : Assessment) : Option Rat :=
  match a.cls with
  | some c => if c.hasStage then a.stage else none
  | none => a.stage

structure LayerRow where
  watershedId : Nat
  /-- The assessment area that the figures describe. -/
  sourceArea : Option Nat
  overlapHa : Rat
  sharePct : Rat
  classLabel : String
  stage : Option Rat
  irrigation : Option Rat
  domesticIndustrial : Option Rat
  total : Option Rat
  recharge : Option Rat
  discharge : Option Rat
  availability : Option Rat
  deriving DecidableEq, Repr

def Outcome.row (id : Nat) : Outcome → LayerRow
  | .noOverlap =>
    ⟨id, none, 0, 0, "No Data", none, none, none, none, none, none, none⟩
  | .noMajority c s =>
    ⟨id, some c.area.id, c.ha, s, "No majority area", none, none, none, none, none, none, none⟩
  | .assigned c s =>
    { watershedId := id, sourceArea := some c.area.id, overlapHa := c.ha, sharePct := s
      classLabel := (c.area.cls.map Class.label).getD "No Data"
      stage := c.area.publishedStage
      irrigation := c.area.irrigation, domesticIndustrial := c.area.domesticIndustrial
      total := c.area.total, recharge := c.area.recharge
      discharge := c.area.discharge, availability := c.area.availability }

def YearInput.layerRow (y : YearInput) (w : Watershed) : LayerRow :=
  (outcome y.areas w).row w.id

def YearInput.layer (y : YearInput) : List LayerRow := y.watersheds.map y.layerRow

/-! ## Rounding -/

/-- Round to `d` decimals, halves upwards, on the exact decimal value. -/
def roundTo (d : Nat) (x : Rat) : Rat :=
  ((x * (10 ^ d : Nat) + 1 / 2).floor : Rat) / (10 ^ d : Nat)

/-- Decimals for hectares, percentages and stage. -/
def plainDigits : Nat := 2
/-- Decimals for volumes in bcm (D4). -/
def bcmDigits : Nat := 4

/-! ## The workbook sheet -/

inductive Cell
  | blank
  | num (x : Rat)
  | text (s : String)
  deriving DecidableEq, Repr

def numCell (d : Nat) : Option Rat → Cell
  | none => .blank
  | some x => .num (roundTo d x)

/-- The eight figures in the order of the description. `bcm` is the number of
decimals for volumes. -/
def LayerRow.figureCells (bcm : Nat) (r : LayerRow) : List Cell :=
  [ numCell plainDigits r.stage, .text r.classLabel,
    numCell bcm r.irrigation, numCell bcm r.domesticIndustrial, numCell bcm r.total,
    numCell bcm r.recharge, numCell bcm r.discharge, numCell bcm r.availability ]

/-- The figures, then the assessment area they belong to and the share (D1, D3). -/
def LayerRow.cells (r : LayerRow) : List Cell :=
  r.figureCells bcmDigits ++
    [ match r.sourceArea with | none => .blank | some a => .text (toString a),
      .num (roundTo plainDigits r.sharePct) ]

def columnsPerYear : Nat := 10

/-- Assessment method behind a year's figures (D9). -/
inductive Method
  | gec1997 | gec2015
  deriving DecidableEq, Repr

def methodOf (year : Nat) : Method := if year < 2017 then .gec1997 else .gec2015

/-- Insert into a strictly increasing list, dropping a duplicate. -/
def insertKey (k : Nat) : List Nat → List Nat
  | [] => [k]
  | x :: xs => if k < x then k :: x :: xs else if k = x then x :: xs else x :: insertKey k xs

def sortKeys : List Nat → List Nat
  | [] => []
  | k :: ks => insertKey k (sortKeys ks)

def YearInput.find (y : YearInput) (id : Nat) : Option Watershed :=
  y.watersheds.find? (·.id == id)

def years (inp : List YearInput) : List Nat := sortKeys (inp.map (·.year))

/-- The inputs, oldest year first. -/
def ordered (inp : List YearInput) : List YearInput :=
  (years inp).filterMap fun n => inp.find? (·.year == n)

def ids (inp : List YearInput) : List Nat :=
  sortKeys (inp.flatMap fun y => y.watersheds.map (·.id))

def Watershed.areaHa (w : Watershed) : Rat := w.suppliedHa.getD w.boundaryHa

/-- Area from the earliest year in which the micro-watershed is present (D12). -/
def rowArea (inp : List YearInput) (id : Nat) : Option Rat :=
  (ordered inp).findSome? fun y => (y.find id).map (·.areaHa)

/-- Cells of one year; all blank when the micro-watershed is absent that year. -/
def YearInput.cells (y : YearInput) (id : Nat) : List Cell :=
  match y.find id with
  | none => List.replicate columnsPerYear .blank
  | some w => (y.layerRow w).cells

structure SheetRow where
  id : Nat
  areaHa : Cell
  years : List (List Cell)
  deriving DecidableEq, Repr

def sheetRow (inp : List YearInput) (id : Nat) : SheetRow :=
  ⟨id, numCell plainDigits (rowArea inp id), (ordered inp).map (·.cells id)⟩

/-! ## Checks on the source and the run -/

inductive Issue
  /-- The class is not the one that the stage gives. -/
  | classStage
  /-- Total extraction is not irrigation plus domestic and industrial. -/
  | extractionSum
  /-- Availability is not recharge less natural discharge. -/
  | availabilityBalance
  /-- Stage is not total extraction over availability. -/
  | stageRatio
  /-- A quantity is below zero, such as a no-data code. -/
  | negative
  deriving DecidableEq, Repr

/-- Largest difference in bcm put down to rounding in the source. -/
def tolerance : Rat := 1 / 1000

def differ (x y : Rat) : Bool := decide (tolerance < x - y ∨ tolerance < y - x)

/-- Inconsistencies in the published figures. They are reported with the results
and the figures are left as published (D6). -/
def Assessment.issues (a : Assessment) : List Issue :=
  (match a.cls, a.publishedStage with
    | some c, some s => if c = classOfStage s then [] else [.classStage]
    | _, _ => []) ++
  (match a.irrigation, a.domesticIndustrial, a.total with
    | some i, some d, some t => if differ (i + d) t then [.extractionSum] else []
    | _, _, _ => []) ++
  (match a.recharge, a.discharge, a.availability with
    | some r, some d, some v => if differ (r - d) v then [.availabilityBalance] else []
    | _, _, _ => []) ++
  (match a.publishedStage, a.total, a.availability with
    | some s, some t, some v => if differ (s * v / 100) t then [.stageRatio] else []
    | _, _, _ => []) ++
  (if [a.stage, a.irrigation, a.domesticIndustrial, a.total, a.recharge, a.discharge,
      a.availability].any (fun q => q.any (fun x => decide (x < 0)))
    then [.negative] else [])

/-- What the inputs must satisfy for the results to mean anything. -/
structure Watershed.Valid (areas : List Assessment) (w : Watershed) : Prop where
  boundary : 0 < w.boundaryHa
  supplied : ∀ x ∈ w.suppliedHa, 0 < x
  pieces : ∀ p ∈ w.pieces, 0 ≤ p.ha ∧ p.areaId ∈ areas.map (·.id)
  within : ∀ a ∈ areas, w.overlap a.id ≤ w.boundaryHa

structure YearInput.Valid (y : YearInput) : Prop where
  areaIds : (y.areas.map (·.id)).Nodup
  watershedIds : (y.watersheds.map (·.id)).Nodup
  watersheds : ∀ w ∈ y.watersheds, w.Valid y.areas

structure ValidInput (inp : List YearInput) : Prop where
  years : (inp.map (·.year)).Nodup
  each : ∀ y ∈ inp, y.Valid

instance (areas : List Assessment) (w : Watershed) : Decidable (w.Valid areas) :=
  decidable_of_iff
    (0 < w.boundaryHa ∧ (∀ x ∈ w.suppliedHa, 0 < x) ∧
      (∀ p ∈ w.pieces, 0 ≤ p.ha ∧ p.areaId ∈ areas.map (·.id)) ∧
      ∀ a ∈ areas, w.overlap a.id ≤ w.boundaryHa)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance (y : YearInput) : Decidable y.Valid :=
  decidable_of_iff
    ((y.areas.map (·.id)).Nodup ∧ (y.watersheds.map (·.id)).Nodup ∧
      ∀ w ∈ y.watersheds, w.Valid y.areas)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

instance (inp : List YearInput) : Decidable (ValidInput inp) :=
  decidable_of_iff ((inp.map (·.year)).Nodup ∧ ∀ y ∈ inp, y.Valid)
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

structure Result where
  /-- Year and method of each block of columns, oldest first. -/
  years : List (Nat × Method)
  layers : List (Nat × List LayerRow)
  sheet : List SheetRow
  /-- Years in which no micro-watershed meets an assessment area (D10). -/
  unmatchedYears : List Nat
  /-- Year, assessment area and inconsistency. -/
  issues : List (Nat × Nat × Issue)
  deriving DecidableEq, Repr

def YearInput.matched (y : YearInput) : Bool :=
  y.watersheds.any fun w => decide (outcome y.areas w ≠ .noOverlap)

/-- The whole calculation. Invalid inputs give no result. -/
def run (inp : List YearInput) : Option Result :=
  if ValidInput inp then
    some
      { years := (years inp).map fun n => (n, methodOf n)
        layers := (ordered inp).map fun y => (y.year, y.layer)
        sheet := (ids inp).map (sheetRow inp)
        unmatchedYears := ((ordered inp).filter (!·.matched)).map (·.year)
        issues := (ordered inp).flatMap fun y =>
          y.areas.flatMap fun a => a.issues.map fun i => (y.year, a.id, i) }
  else none

/-! ## Properties of the choice -/

theorem div_le {x y c : Rat} (hc : 0 < c) : x / c ≤ y ↔ x ≤ y * c := by
  have e : x / c * c = x := Rat.div_mul_cancel (by grind)
  constructor
  · intro h; have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc); grind
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp hn) hc; grind

theorem le_div {x y c : Rat} (hc : 0 < c) : y ≤ x / c ↔ y * c ≤ x := by
  have e : x / c * c = x := Rat.div_mul_cancel (by grind)
  constructor
  · intro h; have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc); grind
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp hn) hc; grind

theorem best_none {l : List Candidate} : best l = none ↔ l = [] := by
  cases l with
  | nil => simp [best]
  | cons c cs => simp only [best]; split <;> (try split) <;> simp

theorem best_mem {l : List Candidate} {c : Candidate} (h : best l = some c) : c ∈ l := by
  induction l generalizing c with
  | nil => simp [best] at h
  | cons a cs ih =>
    simp only [best] at h
    split at h
    · simp_all
    · next d hd =>
      split at h
      · cases h; exact List.mem_cons_of_mem _ (ih hd)
      · cases h; simp

/-- Nothing beats the chosen area. -/
theorem best_unbeaten {l : List Candidate} {c : Candidate} (h : best l = some c) :
    ∀ d ∈ l, ¬ d.beats c := by
  induction l generalizing c with
  | nil => simp
  | cons a cs ih =>
    simp only [best] at h
    split at h
    · next hn =>
      cases best_none.mp hn; cases h
      intro d hd; simp at hd; subst hd; simp only [Candidate.beats]; grind
    · next e he =>
      have := ih he
      split at h <;> cases h <;> intro d hd <;>
        rcases List.mem_cons.mp hd with rfl | hd
      all_goals (try have := this d hd)
      all_goals simp only [Candidate.beats] at *; grind

/-- The chosen area has the largest overlap. -/
theorem best_largest {l : List Candidate} {c : Candidate} (h : best l = some c) :
    ∀ d ∈ l, d.ha ≤ c.ha := by
  intro d hd
  have := best_unbeaten h d hd
  simp only [Candidate.beats] at this; grind

theorem mem_candidates {areas : List Assessment} {w : Watershed} {c : Candidate} :
    c ∈ candidates areas w ↔ c.area ∈ areas ∧ c.ha = w.overlap c.area.id ∧ 0 < c.ha := by
  simp only [candidates, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨ha, rfl, h⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨c.area, h1, by cases c; simp_all⟩, h3⟩

theorem eq_of_id {areas : List Assessment} (h : (areas.map (·.id)).Nodup)
    {a b : Assessment} (ha : a ∈ areas) (hb : b ∈ areas) (e : a.id = b.id) : a = b := by
  induction areas with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd e.symm (h.1 b hb')
    · exact absurd e (h.1 a ha')
    · exact ih h.2 ha' hb'

/-- The result does not depend on the order in which the map lists its areas. -/
theorem outcome_order {as bs : List Assessment} (hn : (as.map (·.id)).Nodup)
    (same : ∀ a, a ∈ as ↔ a ∈ bs) (w : Watershed) : outcome as w = outcome bs w := by
  have mem : ∀ c, c ∈ candidates as w ↔ c ∈ candidates bs w := by
    intro c; simp [mem_candidates, same]
  suffices best (candidates as w) = best (candidates bs w) by simp [outcome, this]
  cases h1 : best (candidates as w) with
  | none =>
    have e := best_none.mp h1
    cases h2 : best (candidates bs w) with
    | none => rfl
    | some d => have := (mem d).mpr (best_mem h2); simp [e] at this
  | some c =>
    cases h2 : best (candidates bs w) with
    | none => have := (mem c).mp (best_mem h1); simp [best_none.mp h2] at this
    | some d =>
      have hd := (mem d).mpr (best_mem h2)
      have u1 := best_unbeaten h1 d hd
      have u2 := best_unbeaten h2 c ((mem c).mp (best_mem h1))
      have mc := mem_candidates.mp (best_mem h1)
      have md := mem_candidates.mp hd
      simp only [Candidate.beats] at u1 u2
      have e : c.area.id = d.area.id := by grind
      have e' := eq_of_id hn mc.1 md.1 e
      have : c.ha = d.ha := by rw [mc.2.1, md.2.1, e]
      cases c; cases d; simp_all

/-- `noOverlap` means exactly that no assessment area overlaps. -/
theorem noOverlap_iff {areas : List Assessment} {w : Watershed} :
    outcome areas w = .noOverlap ↔ ∀ a ∈ areas, w.overlap a.id ≤ 0 := by
  have : outcome areas w = .noOverlap ↔ best (candidates areas w) = none := by
    unfold outcome; split
    · simp_all
    · split <;> simp_all
  rw [this, best_none]
  constructor
  · intro h a ha
    refine Classical.byContradiction fun hc => ?_
    have : (⟨a, w.overlap a.id⟩ : Candidate) ∈ candidates areas w :=
      mem_candidates.mpr ⟨ha, rfl, by grind⟩
    simp [h] at this
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    have ⟨h1, h2, h3⟩ := mem_candidates.mp hc
    have := h _ h1; grind

/-- What an assignment guarantees: a real area of that year's map, with the
largest overlap, holding more than half of the micro-watershed. -/
theorem assigned_spec {areas : List Assessment} {w : Watershed} {c : Candidate} {s : Rat}
    (h : outcome areas w = .assigned c s) :
    c.area ∈ areas ∧ c.ha = w.overlap c.area.id ∧ s = w.share c.ha ∧ 50 < s ∧
      ∀ a ∈ areas, w.overlap a.id ≤ c.ha := by
  unfold outcome at h
  split at h
  · cases h
  · next d hd =>
    split at h
    · next h50 =>
      cases h
      have m := mem_candidates.mp (best_mem hd)
      refine ⟨m.1, m.2.1, rfl, h50, fun a ha => ?_⟩
      by_cases hp : 0 < w.overlap a.id
      · exact best_largest hd ⟨a, _⟩ (mem_candidates.mpr ⟨ha, rfl, hp⟩)
      · grind
    · cases h

/-- Two areas that do not overlap each other cannot both hold a majority. -/
theorem majority_unique {w : Watershed} (hb : 0 < w.boundaryHa) {x y : Rat}
    (disjoint : x + y ≤ w.boundaryHa) (h : 50 < w.share x) : w.share y < 50 := by
  have e : w.share x + w.share y = (x + y) / w.boundaryHa * 100 := by
    simp only [Watershed.share]; grind
  have : (x + y) / w.boundaryHa ≤ 1 := by
    rw [div_le hb]; grind
  grind

theorem share_bounds {w : Watershed} (hb : 0 < w.boundaryHa) {x : Rat}
    (h0 : 0 ≤ x) (h1 : x ≤ w.boundaryHa) : 0 ≤ w.share x ∧ w.share x ≤ 100 := by
  have a : x / w.boundaryHa ≤ 1 := by rw [div_le hb]; grind
  have b : 0 ≤ x / w.boundaryHa := by rw [le_div hb]; grind
  simp only [Watershed.share]; grind

/-- With valid inputs every share on a map layer lies between 0 and 100. -/
theorem layer_share_bounds {y : YearInput} (hv : y.Valid) :
    ∀ r ∈ y.layer, 0 ≤ r.sharePct ∧ r.sharePct ≤ 100 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  have v := hv.watersheds w hw
  simp only [YearInput.layerRow, outcome]
  split
  · simp only [Outcome.row]; grind
  · next c hc =>
    have m := mem_candidates.mp (best_mem hc)
    have := share_bounds v.boundary (x := c.ha) (by grind) (by rw [m.2.1]; exact v.within _ m.1)
    split <;> simpa only [Outcome.row] using this

/-- Figures are given only with a majority share and a named source area. -/
theorem figures_need_majority {o : Outcome} {id : Nat}
    (h : (o.row id).stage ≠ none ∨ (o.row id).total ≠ none ∨ (o.row id).recharge ≠ none ∨
      (o.row id).irrigation ≠ none ∨ (o.row id).domesticIndustrial ≠ none ∨
      (o.row id).discharge ≠ none ∨ (o.row id).availability ≠ none) :
    ∃ c s, o = .assigned c s ∧ (o.row id).sourceArea = some c.area.id := by
  cases o with
  | assigned c s => exact ⟨c, s, rfl, rfl⟩
  | _ => simp [Outcome.row] at h

/-- Volumes are the assessment area's totals, unscaled: they do not depend on the
micro-watershed. Adding them over micro-watersheds therefore counts the same
water repeatedly (D1). -/
theorem volumes_unscaled (c d : Candidate) (s t : Rat) (i j : Nat) (h : c.area = d.area) :
    ((Outcome.assigned c s).row i).total = ((Outcome.assigned d t).row j).total ∧
    ((Outcome.assigned c s).row i).total = c.area.total := by
  simp [Outcome.row, h]

/-- A saline, lake or hilly area is never shown with a stage. -/
theorem stage_only_if_assessed {a : Assessment} {c : Class} (h : a.cls = some c)
    (hs : a.publishedStage ≠ none) : c.hasStage = true := by
  simp only [Assessment.publishedStage, h] at hs
  split at hs <;> simp_all

/-- A stage of a class that has one is copied as published. -/
theorem stage_copied {a : Assessment} {c : Class} (h : a.cls = some c)
    (hc : c.hasStage = true) : a.publishedStage = a.stage := by
  simp [Assessment.publishedStage, h, hc]

theorem classOfStage_mono {s t : Rat} (h : s ≤ t) :
    (classOfStage t = .safe → classOfStage s = .safe) ∧
    (classOfStage s = .overExploited → classOfStage t = .overExploited) := by
  simp only [classOfStage]; grind

/-! ## Properties of rounding -/

theorem scale_pos (d : Nat) : (0 : Rat) < ((10 ^ d : Nat) : Rat) := by
  have : 0 < 10 ^ d := Nat.pow_pos (by decide)
  exact_mod_cast this

/-- Rounding moves a value by at most half a unit in the last place. -/
theorem roundTo_error (d : Nat) (x : Rat) :
    (roundTo d x - x) * (10 ^ d : Nat) ≤ 1 / 2 ∧ -(1 / 2) < (roundTo d x - x) * (10 ^ d : Nat) := by
  have hp := scale_pos d
  have e : roundTo d x * (10 ^ d : Nat) = ((x * (10 ^ d : Nat) + 1 / 2).floor : Rat) := by
    simp only [roundTo]; exact Rat.div_mul_cancel (by grind)
  have h1 := Rat.floor_le (x * (10 ^ d : Nat) + 1 / 2)
  have h2 := Rat.lt_floor_add_one (x * (10 ^ d : Nat) + 1 / 2)
  have e2 : (roundTo d x - x) * (10 ^ d : Nat) =
      roundTo d x * (10 ^ d : Nat) - x * (10 ^ d : Nat) := by grind
  rw [Rat.intCast_add] at h2
  rw [e2, e]
  constructor <;> grind

theorem roundTo_mono (d : Nat) {x y : Rat} (h : x ≤ y) : roundTo d x ≤ roundTo d y := by
  have hp := scale_pos d
  have h1 : x * (10 ^ d : Nat) + 1 / 2 ≤ y * (10 ^ d : Nat) + 1 / 2 := by
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp); grind
  have h2 : ((x * (10 ^ d : Nat) + 1 / 2).floor : Rat) ≤ ((y * (10 ^ d : Nat) + 1 / 2).floor : Rat) :=
    Rat.intCast_le_intCast.mpr (Rat.floor_monotone h1)
  simp only [roundTo]
  rw [div_le hp, Rat.div_mul_cancel (by grind)]; exact h2

/-! ## Properties of the workbook -/

theorem mem_insertKey {k x : Nat} {l : List Nat} : x ∈ insertKey k l ↔ x = k ∨ x ∈ l := by
  induction l with
  | nil => simp [insertKey]
  | cons a l ih => simp only [insertKey]; grind

theorem mem_sortKeys {x : Nat} {l : List Nat} : x ∈ sortKeys l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortKeys]
  | cons a l ih => simp [sortKeys, mem_insertKey, ih]

theorem insertKey_sorted {k : Nat} {l : List Nat} (h : l.Pairwise (· < ·)) :
    (insertKey k l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertKey]
  | cons a l ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [insertKey]
    split
    · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, h⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · assumption
      · have := h1 b hb; omega
    · split
      · exact h
      · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih h2⟩
        rcases mem_insertKey.mp hb with rfl | hb
        · omega
        · exact h1 b hb

theorem sortKeys_sorted (l : List Nat) : (sortKeys l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [sortKeys]
  | cons a l ih => exact insertKey_sorted ih

theorem find_year {inp : List YearInput} {n : Nat} {y : YearInput}
    (h : inp.find? (·.year == n) = some y) : y ∈ inp ∧ y.year = n :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Year blocks are in strictly increasing order, one for each year supplied. -/
theorem ordered_years (inp : List YearInput) :
    (ordered inp).map (·.year) = years inp := by
  have key : ∀ l : List Nat, (∀ n ∈ l, n ∈ inp.map (·.year)) →
      (l.filterMap fun n => inp.find? (·.year == n)).map (·.year) = l := by
    intro l
    induction l with
    | nil => simp
    | cons n l ih =>
      intro h
      have hn := h n (by simp)
      cases hf : inp.find? (·.year == n) with
      | none =>
        obtain ⟨y, hy, e⟩ := List.mem_map.mp hn
        have := List.find?_eq_none.mp hf y hy
        simp [e] at this
      | some y =>
        simp [hf, (find_year hf).2, ih (fun m hm => h m (List.mem_cons_of_mem _ hm))]
  exact key _ fun n hn => mem_sortKeys.mp hn

theorem years_sorted (inp : List YearInput) : (years inp).Pairwise (· < ·) := sortKeys_sorted _

variable {inp : List YearInput} {r : Result}

theorem run_sheet (h : run inp = some r) : r.sheet = (ids inp).map (sheetRow inp) := by
  unfold run at h; split at h <;> cases h; rfl

/-- Rows are in strictly increasing identifier order: one row each. -/
theorem sheet_sorted (h : run inp = some r) : (r.sheet.map (·.id)).Pairwise (· < ·) := by
  rw [run_sheet h, List.map_map]
  have : ((fun s : SheetRow => s.id) ∘ sheetRow inp) = id := rfl
  rw [this, List.map_id]; exact sortKeys_sorted _

/-- A micro-watershed has a row exactly when some year has it. -/
theorem sheet_complete (h : run inp = some r) (i : Nat) :
    i ∈ r.sheet.map (·.id) ↔ ∃ y ∈ inp, ∃ w ∈ y.watersheds, w.id = i := by
  rw [run_sheet h, List.map_map]
  have : ((fun s : SheetRow => s.id) ∘ sheetRow inp) = id := rfl
  rw [this, List.map_id]; simp [ids, mem_sortKeys]

theorem cells_length (y : YearInput) (i : Nat) : (y.cells i).length = columnsPerYear := by
  unfold YearInput.cells; split
  · simp
  · simp [LayerRow.cells, LayerRow.figureCells, columnsPerYear]

/-- Every row has one full block of columns for each year. -/
theorem sheet_rectangular (h : run inp = some r) :
    ∀ s ∈ r.sheet, s.years.length = r.years.length ∧ ∀ b ∈ s.years, b.length = columnsPerYear := by
  have hy : r.years.length = (years inp).length := by
    unfold run at h; split at h <;> cases h; simp
  rw [run_sheet h]
  intro s hs
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
  constructor
  · rw [hy, ← ordered_years]; simp [sheetRow]
  · intro b hb
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact cells_length y i

/-- Every row has an area, whichever year the micro-watershed first appears in. -/
theorem sheet_area_present (h : run inp = some r) : ∀ s ∈ r.sheet, s.areaHa ≠ .blank := by
  intro s hs
  have hid := List.mem_map_of_mem (f := (·.id)) hs
  obtain ⟨y, hy, w, hw, hwi⟩ := (sheet_complete h s.id).mp hid
  rw [run_sheet h] at hs
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
  have hv : ValidInput inp := by unfold run at h; split at h <;> simp_all
  have hyo : y ∈ ordered inp := by
    refine List.mem_filterMap.mpr ⟨y.year, mem_sortKeys.mpr (List.mem_map_of_mem hy), ?_⟩
    cases hf : inp.find? (·.year == y.year) with
    | none => have := List.find?_eq_none.mp hf y hy; simp at this
    | some z =>
      have ⟨hz, e⟩ := find_year hf
      have nd := hv.years
      clear hf hv h
      congr 1
      induction inp with
      | nil => cases hy
      | cons x xs ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
        rcases List.mem_cons.mp hz with rfl | hz' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact absurd e.symm (nd.1 y hy')
        · exact absurd e (nd.1 z hz')
        · exact eq_year xs nd.2 hz' hy' e
  have : rowArea inp i ≠ none := by
    intro hn
    have := List.findSome?_eq_none_iff.mp hn y hyo
    simp only [Option.map_eq_none_iff, YearInput.find] at this
    have := List.find?_eq_none.mp this w hw
    simp [sheetRow] at hwi; simp [hwi] at this
  cases ha : rowArea inp i with
  | none => exact absurd ha this
  | some x => simp [sheetRow, ha, numCell]
where
  eq_year : ∀ (l : List YearInput), (l.map (·.year)).Nodup → ∀ {a b : YearInput},
      a ∈ l → b ∈ l → a.year = b.year → a = b := by
    intro l nd a b ha hb e
    induction l with
    | nil => cases ha
    | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd e.symm (nd.1 b hb')
      · exact absurd e (nd.1 a ha')
      · exact ih nd.2 ha' hb'

/-! ## Worked example -/

namespace Example

def areaA : Assessment :=
  { id := 1, cls := some .safe, stage := some 64.869, irrigation := some 0.2163
    domesticIndustrial := some 0.0254, total := some 0.2417, recharge := some 0.4140
    discharge := some 0.0414, availability := some 0.3726 }

/-- Invented figures; the description gives none for area B. -/
def areaB : Assessment :=
  { id := 2, cls := some .critical, stage := some 95, irrigation := some 0.15
    domesticIndustrial := some 0.04, total := some 0.19, recharge := some 0.22
    discharge := some 0.02, availability := some 0.2 }

def w : Watershed := ⟨7, some 1000, 1000, [⟨1, 620⟩, ⟨2, 380⟩]⟩
def y2020 : YearInput := ⟨2020, [areaA, areaB], [w]⟩

example : outcome y2020.areas w = .assigned ⟨areaA, 620⟩ 62 := by decide +kernel

/-- The workbook row of the description, with volumes to 2 decimals. -/
example : (y2020.layerRow w).figureCells 2 =
    [.num 64.87, .text "Safe", .num 0.22, .num 0.03, .num 0.24, .num 0.41, .num 0.04,
      .num 0.37] := by decide +kernel

/-- The same row as specified here, with volumes to 4 decimals. -/
example : (run [y2020]).map (·.sheet) = some
    [⟨7, .num 1000, [[.num 64.87, .text "Safe", .num 0.2163, .num 0.0254, .num 0.2417,
      .num 0.414, .num 0.0414, .num 0.3726, .text "1", .num 62]]⟩] := by decide +kernel

/-- The source figures of the example agree with one another. -/
example : areaA.issues = [] := by decide +kernel

/-- At 2 decimals the example's own extraction figures do not add up. -/
example : roundTo 2 0.2163 + roundTo 2 0.0254 ≠ roundTo 2 0.2417 := by decide +kernel

/-- At 2 decimals a volume of 4.9 million cubic metres shows as zero. -/
example : roundTo 2 0.0049 = 0 ∧ roundTo 4 0.0049 = 0.0049 := by decide +kernel

/-- A stage just over a limit rounds onto it; the class follows the exact stage. -/
example : roundTo 2 70.004 = 70 ∧ classOfStage 70.004 = .semiCritical := by decide +kernel

/-- An overlap of 1% gives no figures. -/
example : outcome y2020.areas { w with pieces := [⟨1, 10⟩] } = .noMajority ⟨areaA, 10⟩ 1 := by
  decide +kernel

/-- Polygons of one assessment area are added before areas are compared. -/
example : outcome y2020.areas { w with pieces := [⟨1, 300⟩, ⟨2, 400⟩, ⟨1, 300⟩] } =
    .assigned ⟨areaA, 600⟩ 60 := by decide +kernel

/-- Years are put in order, a year without a match does not stop the run, and a
micro-watershed that first appears in a later year keeps its area. -/
example : (run [y2020, ⟨2011, [], [⟨9, none, 500, []⟩]⟩]).map
    (fun r => (r.years, r.unmatchedYears, r.sheet.map (fun s => (s.id, s.areaHa)))) =
    some ([(2011, .gec1997), (2020, .gec2015)], [2011], [(7, .num 1000), (9, .num 500)]) := by
  decide +kernel

/-- Conflicting class and stage are reported. -/
example : { areaA with cls := some .critical }.issues = [.classStage] := by decide +kernel

end Example

end Groundwater
