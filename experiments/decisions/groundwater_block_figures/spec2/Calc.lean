/-!
# Groundwater figures for each micro-watershed

Geometry enters as measurements: the area of each micro-watershed's boundary and
the area in hectares of each piece of it that lies in an assessment area, both in
one equal-area projection. Everything after that is exact rational arithmetic.

`Policy.adopted` is what this specification says the calculation should be.
`Policy.described` follows the description on the four points in `Policy`: the
least share, the decimals of bcm figures, missing numbers, and the columns of the
workbook. The definitions common to both hold the other decisions: a failed year
does not stop the others, and shares use the measured area.
-/

namespace Groundwater

abbrev MwsId := String
abbrev AreaId := String

/-! ## Inputs -/

inductive Class
  | safe | semiCritical | critical | overExploited | saline | lake | hilly
  deriving DecidableEq, Repr

def Class.label : Class → String
  | .safe => "Safe" | .semiCritical => "Semi-Critical" | .critical => "Critical"
  | .overExploited => "Over-Exploited" | .saline => "Saline" | .lake => "Lake"
  | .hilly => "Hilly Area"

/-- The figures of one assessment area. `none` is a figure the source lacks.
Volumes are bcm per year for the whole assessment area. -/
structure Figures where
  /-- 100 × `total` / `availability`, in percent, as published. -/
  stage : Option Rat := none
  cls : Option Class := none
  irrigation : Option Rat := none
  domesticIndustrial : Option Rat := none
  total : Option Rat := none
  recharge : Option Rat := none
  discharge : Option Rat := none
  /-- The annual extractable resource: recharge less natural discharge. It is not
  the resource left for future use after extraction. -/
  availability : Option Rat := none
  deriving DecidableEq, Repr

structure Area where
  id : AreaId
  figures : Figures
  deriving DecidableEq, Repr

structure Mws where
  id : MwsId
  /-- Area in hectares carried by the input, if any. -/
  suppliedArea : Option Rat := none
  /-- Area in hectares measured from the boundary, in the projection used for overlaps. -/
  boundaryArea : Rat
  deriving DecidableEq, Repr

/-- One piece of the overlay. An assessment area drawn as several polygons gives
several pieces with the same `area`. -/
structure Piece where
  mws : MwsId
  area : AreaId
  hectares : Rat
  deriving DecidableEq, Repr

structure YearInput where
  year : Nat
  mws : List Mws
  areas : List Area
  pieces : List Piece
  deriving Repr

inductive Cell
  | blank
  | text (s : String)
  | num (x : Rat)
  deriving DecidableEq, Repr

/-- The choices on which the description and this specification differ. -/
structure Policy where
  /-- The chosen area's figures are given only if its share is above this percentage. -/
  minShare : Rat
  /-- Decimals of the bcm columns in the workbook. -/
  bcmDecimals : Nat
  /-- What the workbook shows for a missing number. -/
  missing : Cell
  /-- Whether each year also has the source area's identifier and the share. -/
  provenance : Bool

def Policy.described : Policy := ⟨0, 2, .num (-9999), false⟩
def Policy.adopted : Policy := ⟨50, 4, .blank, true⟩

/-! ## Choosing the assessment area -/

/-- Total hectares of the pieces that satisfy `p`. -/
def hectaresOf (p : Piece → Bool) : List Piece → Rat
  | [] => 0
  | x :: xs => (if p x then x.hectares else 0) + hectaresOf p xs

/-- Overlap of a micro-watershed with an assessment area, over all its pieces. -/
def overlap (ps : List Piece) (m : MwsId) (a : AreaId) : Rat :=
  hectaresOf (fun p => p.mws == m && p.area == a) ps

/-- An element with the largest value of `f`; the first of them on a tie. -/
def largest (f : α → Rat) : List α → Option α
  | [] => none
  | a :: as =>
    match largest f as with
    | none => some a
    | some b => if f b ≤ f a then some a else some b

def share (m : Mws) (ha : Rat) : Rat := ha / m.boundaryArea * 100

/-- The published area: the supplied one if it is positive, else the measured one. -/
def Mws.area (m : Mws) : Rat :=
  match m.suppliedArea with
  | some a => if 0 < a then a else m.boundaryArea
  | none => m.boundaryArea

/-! ## The yearly record -/

structure Record where
  id : MwsId
  areaHa : Rat
  /-- The assessment area whose figures these are. -/
  source : Option AreaId
  /-- Largest overlap with one assessment area, whether or not it is enough. -/
  overlapHa : Rat
  sharePct : Rat
  figures : Figures
  deriving DecidableEq, Repr

def record (pol : Policy) (y : YearInput) (m : Mws) : Record :=
  match largest (fun a => overlap y.pieces m.id a.id) y.areas with
  | none => ⟨m.id, m.area, none, 0, 0, {}⟩
  | some a =>
    let ha := overlap y.pieces m.id a.id
    if 0 < ha ∧ pol.minShare < share m ha then
      ⟨m.id, m.area, some a.id, ha, share m ha, a.figures⟩
    else
      ⟨m.id, m.area, none, ha, share m ha, {}⟩

inductive YearError
  | duplicateMws | duplicateArea | noAreaMeetsTehsil
  deriving DecidableEq, Repr

/-- Some micro-watershed has a positive overlap with some mapped area. -/
def meetsTehsil (y : YearInput) : Bool :=
  y.mws.any fun m => y.areas.any fun a => decide (0 < overlap y.pieces m.id a.id)

def runYear (pol : Policy) (y : YearInput) : Except YearError (List Record) :=
  if ¬ (y.mws.map (·.id)).Nodup then .error .duplicateMws
  else if ¬ (y.areas.map (·.id)).Nodup then .error .duplicateArea
  else if meetsTehsil y then .ok (y.mws.map (record pol y))
  else .error .noAreaMeetsTehsil

/-! ## Rounding -/

/-- Nearest multiple of `10 ^ (-d)`, with halves rounded away from zero. -/
def roundTo (d : Nat) (x : Rat) : Rat :=
  let s : Rat := ((10 ^ d : Nat) : Rat)
  if 0 ≤ x then ((x * s + 1 / 2).floor : Rat) / s
  else -(((-x * s + 1 / 2).floor : Rat) / s)

/-! ## Sorting -/

def insertBy (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: insertBy le a l

/-- `l` in the order `le`; elements that `le` does not separate keep their order. -/
def sortBy (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: l => insertBy le a (sortBy le l)

/-! ## Yearly map layer -/

def classCell (c : Option Class) : Cell :=
  .text ((c.map Class.label).getD "No Data")

/-- Attributes of the map layer, unrounded. -9999 is the layer's no-data value. -/
def mapAttributes (r : Record) : List (String × Cell) :=
  let n (x : Option Rat) : Cell := .num (x.getD (-9999))
  [ ("identifier", .text r.id), ("area_ha", .num r.areaHa),
    ("source_area", .text (r.source.getD "No Data")),
    ("overlap_ha", .num r.overlapHa), ("share_percent", .num r.sharePct),
    ("stage_percent", n r.figures.stage), ("class", classCell r.figures.cls),
    ("irrigation_bcm", n r.figures.irrigation),
    ("domestic_industrial_bcm", n r.figures.domesticIndustrial),
    ("total_bcm", n r.figures.total), ("recharge_bcm", n r.figures.recharge),
    ("discharge_bcm", n r.figures.discharge),
    ("availability_bcm", n r.figures.availability) ]

/-! ## Workbook sheet -/

/-- One year's records. A year that failed has its error and no records. -/
structure YearTable where
  year : Nat
  records : List Record
  error : Option YearError := none
  deriving Repr

def yearTable (pol : Policy) (y : YearInput) : YearTable :=
  match runYear pol y with
  | .ok rs => ⟨y.year, rs, none⟩
  | .error e => ⟨y.year, [], some e⟩

def YearTable.find (t : YearTable) (i : MwsId) : Option Record :=
  t.records.find? (·.id == i)

def yearHeader (pol : Policy) : List String :=
  ["Stage of extraction (percent)", "Class", "Irrigation extraction (bcm)",
   "Domestic and industrial extraction (bcm)", "Total extraction (bcm)",
   "Recharge (bcm)", "Natural discharge (bcm)", "Availability (bcm)"]
  ++ if pol.provenance then ["Source assessment area", "Share (percent)"] else []

/-- The cells of one year. A year without the micro-watershed is all blank, class
included; a year with no usable assessment area says "No Data" as its class. -/
def yearCells (pol : Policy) : Option Record → List Cell
  | none => List.replicate (yearHeader pol).length .blank
  | some r =>
    let n (d : Nat) (x : Option Rat) : Cell :=
      match x with
      | some v => .num (roundTo d v)
      | none => pol.missing
    let b := n pol.bcmDecimals
    [ n 2 r.figures.stage, classCell r.figures.cls, b r.figures.irrigation,
      b r.figures.domesticIndustrial, b r.figures.total, b r.figures.recharge,
      b r.figures.discharge, b r.figures.availability ]
    ++ if pol.provenance then
        [match r.source with | some a => .text a | none => .blank,
         .num (roundTo 2 r.sharePct)] else []

structure Row where
  id : MwsId
  areaHa : Option Rat
  cells : List Cell
  deriving DecidableEq, Repr

/-- The area in the earliest year that has the micro-watershed. -/
def earliestArea (ts : List YearTable) (i : MwsId) : Option Rat :=
  (ts.findSome? (·.find i)).map (·.areaHa)

def row (pol : Policy) (ts : List YearTable) (i : MwsId) : Row :=
  ⟨i, (earliestArea ts i).map (roundTo 2), ts.flatMap fun t => yearCells pol (t.find i)⟩

def allIds (ts : List YearTable) : List MwsId :=
  ts.flatMap fun t => t.records.map (·.id)

/-- `l` without repeats. -/
def distinct : List String → List String
  | [] => []
  | a :: l => if a ∈ l then distinct l else a :: distinct l

def sortedIds (ts : List YearTable) : List MwsId :=
  sortBy (fun a b => decide (a ≤ b)) (distinct (allIds ts))

def header (pol : Policy) (ts : List YearTable) : List String :=
  ["Identifier", "Area (hectares)"] ++
    ts.flatMap fun t => (yearHeader pol).map fun h => s!"{h} {t.year}"

def sheet (pol : Policy) (ts : List YearTable) : List Row :=
  (sortedIds ts).map (row pol ts)

/-- All years, oldest first. A failed year keeps its error and blank columns. -/
def run (pol : Policy) (ys : List YearInput) : List YearTable :=
  (sortBy (fun a b => decide (a.year ≤ b.year)) ys).map (yearTable pol)

/-! ## Checks on the source figures

Figures and classes are copied from the national assessment. These checks report
disagreements in the source and change nothing. -/

def classify (stage : Rat) : Class :=
  if stage ≤ 70 then .safe else if stage ≤ 90 then .semiCritical
  else if stage ≤ 100 then .critical else .overExploited

/-- Classes that follow from the stage alone, by the ranges in `classify`. -/
def Class.byStage : Class → Bool
  | .safe | .semiCritical | .critical | .overExploited => true
  | _ => false

inductive Flag
  | classDisagrees | stageDisagrees | extractionDisagrees | availabilityDisagrees
  deriving DecidableEq, Repr

def apart (tol x y : Rat) : Bool := decide (tol < x - y ∨ tol < y - x)

/-- Assessments up to 2013 also used the water-level trend for the class, so the
class is compared with the stage from 2017 on. Tolerances are one percentage point
and 0.001 bcm, to allow for rounding in the source. -/
def flags (year : Nat) (f : Figures) : List Flag :=
  (match f.stage, f.cls with
    | some s, some c =>
      if 2017 ≤ year ∧ c.byStage = true ∧ classify s ≠ c then [.classDisagrees] else []
    | _, _ => []) ++
  (match f.stage, f.total, f.availability with
    | some s, some t, some a =>
      if 0 < a ∧ apart 1 s (t / a * 100) = true then [.stageDisagrees] else []
    | _, _, _ => []) ++
  (match f.irrigation, f.domesticIndustrial, f.total with
    | some i, some d, some t => if apart (1/1000) t (i + d) then [.extractionDisagrees] else []
    | _, _, _ => []) ++
  (match f.recharge, f.discharge, f.availability with
    | some r, some d, some a => if apart (1/1000) a (r - d) then [.availabilityDisagrees] else []
    | _, _, _ => [])

/-! ## Properties: the overlap -/

/-- What an overlay of non-overlapping assessment areas satisfies. -/
structure SoundOverlay (ps : List Piece) (m : Mws) : Prop where
  positive : 0 < m.boundaryArea
  nonneg : ∀ p ∈ ps, 0 ≤ p.hectares
  within : hectaresOf (fun p => p.mws == m.id) ps ≤ m.boundaryArea

theorem hectaresOf_nonneg {ps : List Piece} (h : ∀ p ∈ ps, 0 ≤ p.hectares)
    (q : Piece → Bool) : 0 ≤ hectaresOf q ps := by
  induction ps with
  | nil => simp [hectaresOf]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun p hp => h p (by simp [hp]))
    simp only [hectaresOf]
    split <;> grind

/-- Two different areas together overlap no more than the pieces of the micro-watershed. -/
theorem overlap_add_le {ps : List Piece} (h : ∀ p ∈ ps, 0 ≤ p.hectares)
    (m : MwsId) {a b : AreaId} (hab : a ≠ b) :
    overlap ps m a + overlap ps m b ≤ hectaresOf (fun p => p.mws == m) ps := by
  induction ps with
  | nil => simp [overlap, hectaresOf]; grind
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun p hp => h p (by simp [hp]))
    simp only [overlap, hectaresOf] at *
    by_cases hm : x.mws = m <;> by_cases ha : x.area = a <;> by_cases hb : x.area = b <;>
      simp_all <;> grind

theorem overlap_le {ps : List Piece} (h : ∀ p ∈ ps, 0 ≤ p.hectares) (m : MwsId) (a : AreaId) :
    overlap ps m a ≤ hectaresOf (fun p => p.mws == m) ps := by
  induction ps with
  | nil => simp [overlap, hectaresOf]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun p hp => h p (by simp [hp]))
    simp only [overlap, hectaresOf] at *
    by_cases hm : x.mws = m <;> by_cases ha : x.area = a <;> simp_all <;> grind

/-! ## Properties: the chosen area -/

theorem largest_mem {f : α → Rat} {l : List α} {a : α} (h : largest f l = some a) : a ∈ l := by
  induction l generalizing a with
  | nil => simp [largest] at h
  | cons x xs ih =>
    simp only [largest] at h
    split at h
    · simp_all
    · split at h <;> simp_all

theorem largest_eq_none {f : α → Rat} {l : List α} : largest f l = none ↔ l = [] := by
  cases l with
  | nil => simp [largest]
  | cons x xs =>
    simp only [largest]
    split
    · simp
    · split <;> simp

theorem le_largest {f : α → Rat} {l : List α} {a : α} (h : largest f l = some a) :
    ∀ b ∈ l, f b ≤ f a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [largest] at h
    split at h
    · next h0 => have := largest_eq_none.1 h0; simp_all
    · next b h0 =>
      have hb := ih h0
      split at h <;> simp only [Option.some.injEq] at h <;> subst h <;> intro c hc <;>
        rcases List.mem_cons.1 hc with rfl | hc <;> grind

/-- The recorded overlap is at least the overlap with every mapped area. -/
theorem record_overlap_max (pol : Policy) (y : YearInput) (m : Mws) (a : Area) (ha : a ∈ y.areas) :
    overlap y.pieces m.id a.id ≤ (record pol y m).overlapHa := by
  unfold record
  split
  · next h => rw [largest_eq_none.1 h] at ha; simp at ha
  · next b h =>
    have := le_largest h a ha
    dsimp only
    split <;> exact this

/-- Figures come unchanged from one mapped area, which the record names and whose
share is above the minimum. -/
theorem record_source (pol : Policy) (y : YearInput) (m : Mws) (i : AreaId)
    (h : (record pol y m).source = some i) :
    ∃ a ∈ y.areas, a.id = i ∧ (record pol y m).figures = a.figures ∧
      (record pol y m).overlapHa = overlap y.pieces m.id i ∧
      0 < (record pol y m).overlapHa ∧ pol.minShare < (record pol y m).sharePct := by
  unfold record at *
  split at h
  · simp at h
  · next b hb =>
    dsimp only at *
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨b, largest_mem hb, rfl, by simp [hc], by simp [hc], by simp [hc], by simp [hc]⟩
    · simp at h

/-- Without a source there are no figures and no class. -/
theorem record_no_source (pol : Policy) (y : YearInput) (m : Mws)
    (h : (record pol y m).source = none) : (record pol y m).figures = {} := by
  unfold record at *
  split at h
  · rfl
  · dsimp only at *
    split at h
    · simp at h
    · next hc => simp [hc]

/-- With no overlap the overlap and share are 0 and there are no figures. -/
theorem record_no_overlap (pol : Policy) (y : YearInput) (m : Mws)
    (h : ∀ a ∈ y.areas, overlap y.pieces m.id a.id = 0) :
    record pol y m = ⟨m.id, m.area, none, 0, 0, {}⟩ := by
  unfold record
  split
  · rfl
  · next b hb =>
    have := h b (largest_mem hb)
    simp [this, share, Rat.div_def, Rat.zero_mul]

/-- The share is the recorded overlap as a percentage of the measured area. -/
theorem record_share (pol : Policy) (y : YearInput) (m : Mws) :
    (record pol y m).sharePct = share m (record pol y m).overlapHa := by
  unfold record
  split
  · simp [share, Rat.div_def, Rat.zero_mul]
  · dsimp only; split <;> rfl

theorem lt_share_iff {m : Mws} (h : 0 < m.boundaryArea) (c ha : Rat) :
    c < share m ha ↔ c * m.boundaryArea < ha * 100 := by
  have e : share m ha = ha * 100 / m.boundaryArea := by
    simp only [share, Rat.div_def]; grind
  rw [e, Rat.lt_div_iff h]

theorem record_overlap_bounds (pol : Policy) (y : YearInput) (m : Mws)
    (h : SoundOverlay y.pieces m) :
    0 ≤ (record pol y m).overlapHa ∧ (record pol y m).overlapHa ≤ m.boundaryArea := by
  unfold record
  have := h.positive
  split
  · exact ⟨Rat.le_refl, Rat.le_of_lt h.positive⟩
  · next b _ =>
    have h1 : 0 ≤ overlap y.pieces m.id b.id := hectaresOf_nonneg h.nonneg _
    have h2 := Rat.le_trans (overlap_le h.nonneg m.id b.id) h.within
    dsimp only
    split <;> exact ⟨h1, h2⟩

/-- Shares are percentages. -/
theorem record_share_bounds (pol : Policy) (y : YearInput) (m : Mws)
    (h : SoundOverlay y.pieces m) :
    0 ≤ (record pol y m).sharePct ∧ (record pol y m).sharePct ≤ 100 := by
  have ⟨h1, h2⟩ := record_overlap_bounds pol y m h
  have hp := h.positive
  rw [record_share]
  constructor
  · unfold share
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg h1 (Rat.le_of_lt (Rat.inv_pos.2 hp))) (by decide)
  · apply Rat.not_lt.1
    rw [lt_share_iff hp]
    grind

/-- An area with more than half of the micro-watershed is the one chosen, so the
result does not depend on the order of the map or on a rule for ties. -/
theorem majority_chosen (pol : Policy) (y : YearInput) (m : Mws) (h : SoundOverlay y.pieces m)
    (a : Area) (ha : a ∈ y.areas) (h50 : 50 < share m (overlap y.pieces m.id a.id))
    (hmin : pol.minShare < share m (overlap y.pieces m.id a.id)) :
    (record pol y m).source = some a.id := by
  have hp := h.positive
  have h50' := (lt_share_iff hp _ _).1 h50
  unfold record
  split
  · next h0 => rw [largest_eq_none.1 h0] at ha; simp at ha
  · next b hb =>
    have hle := le_largest hb a ha
    have hid : b.id = a.id := by
      by_cases e : b.id = a.id
      · exact e
      · have h1 := overlap_add_le h.nonneg m.id e
        have h2 := h.within
        grind
    dsimp only
    rw [hid]
    have hpos : 0 < overlap y.pieces m.id a.id := by grind
    simp [hpos, hmin]

/-- Under the adopted policy an area is the source exactly if it has more than half. -/
theorem adopted_source_iff (y : YearInput) (m : Mws) (h : SoundOverlay y.pieces m)
    (a : Area) (ha : a ∈ y.areas) :
    (record .adopted y m).source = some a.id ↔ 50 < share m (overlap y.pieces m.id a.id) := by
  constructor
  · intro hs
    obtain ⟨_, _, _, _, ho, _, hm⟩ := record_source _ _ _ _ hs
    rw [record_share, ho] at hm
    exact hm
  · intro hs
    exact majority_chosen _ _ _ h a ha hs hs

/-- Under the described policy any positive largest overlap gives a source. -/
theorem described_source (y : YearInput) (m : Mws) (hp : 0 < m.boundaryArea)
    (h : 0 < (record .described y m).overlapHa) :
    (record .described y m).source ≠ none := by
  unfold record at *
  split at h
  · simp at h
  · next b hb =>
    dsimp only at *
    split at h
    · next hc => simp [hc]
    · next hc =>
      exact absurd ⟨h, (lt_share_iff hp 0 _).2 (by grind)⟩ hc

/-! ## Properties: one year -/

/-- A year that succeeds has one record per micro-watershed, in input order. -/
theorem runYear_ids (pol : Policy) (y : YearInput) (rs : List Record)
    (h : runYear pol y = .ok rs) :
    rs.map (·.id) = y.mws.map (·.id) ∧ (rs.map (·.id)).Nodup := by
  have hid : ∀ m, (record pol y m).id = m.id := by
    intro m; unfold record; split
    · rfl
    · dsimp only; split <;> rfl
  unfold runYear at h
  split at h
  · cases h
  · next hn =>
    split at h
    · cases h
    · split at h
      · simp only [Except.ok.injEq] at h
        subst h
        have : (y.mws.map (record pol y)).map (·.id) = y.mws.map (·.id) := by
          simp [List.map_map, Function.comp_def, hid]
        exact ⟨this, by rw [this]; exact Decidable.not_not.1 hn⟩
      · simp at h

/-- A year in which no assessment area meets the tehsil is an error, never "No Data". -/
theorem runYear_no_area (pol : Policy) (y : YearInput)
    (h : ∀ m ∈ y.mws, ∀ a ∈ y.areas, overlap y.pieces m.id a.id ≤ 0) :
    ∃ e, runYear pol y = .error e := by
  have : meetsTehsil y = false := by
    simp only [meetsTehsil, List.any_eq_false]
    intro m hm h'
    obtain ⟨a, ha, h2⟩ := List.any_eq_true.1 h'
    exact absurd (of_decide_eq_true h2) (Rat.not_lt.2 (h m hm a ha))
  unfold runYear
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · simp [this]

/-! ## Properties: rounding -/

theorem round_aux (d : Nat) (x : Rat) :
    let s : Rat := ((10 ^ d : Nat) : Rat)
    let r := ((x * s + 1 / 2).floor : Rat) / s
    r - x ≤ 1 / 2 / s ∧ x - r ≤ 1 / 2 / s := by
  intro s r
  have hs : 0 < s := by
    have : 0 < 10 ^ d := Nat.pow_pos (by decide)
    exact Rat.natCast_pos.2 this
  have h1 := Rat.floor_le (x * s + 1 / 2)
  have h2 := Rat.lt_floor_add_one (x * s + 1 / 2)
  rw [Rat.intCast_add] at h2
  have hr : r * s = ((x * s + 1 / 2).floor : Rat) := Rat.div_mul_cancel (Rat.ne_of_gt hs)
  have hh : 1 / 2 / s * s = 1 / 2 := Rat.div_mul_cancel (Rat.ne_of_gt hs)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hs <;> grind

/-- A rounded number is within half a unit of its last decimal. -/
theorem roundTo_error (d : Nat) (x : Rat) :
    roundTo d x - x ≤ 1 / 2 / ((10 ^ d : Nat) : Rat) ∧
    x - roundTo d x ≤ 1 / 2 / ((10 ^ d : Nat) : Rat) := by
  unfold roundTo
  dsimp only
  split
  · exact round_aux d x
  · have := round_aux d (-x)
    constructor <;> grind

/-! ## Properties: the workbook -/

theorem insertBy_perm (le : α → α → Bool) (a : α) (l : List α) :
    (insertBy le a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    simp only [insertBy]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap a b l)

theorem sortBy_perm (le : α → α → Bool) (l : List α) : (sortBy le l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (insertBy_perm le a _).trans (ih.cons a)

theorem sortBy_sorted {le : α → α → Bool} (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b ∨ le b a) (l : List α) :
    (sortBy le l).Pairwise (fun a b => le a b = true) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [sortBy]
    generalize sortBy le l = s at ih
    induction s with
    | nil => simp [insertBy]
    | cons b s ihs =>
      have ⟨hb, hs⟩ := List.pairwise_cons.1 ih
      simp only [insertBy]
      split
      · next h =>
        refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h
        · exact trans _ _ _ h (hb c hc)
      · next h =>
        refine List.pairwise_cons.2 ⟨fun c hc => ?_, ihs hs⟩
        rcases List.mem_cons.1 ((insertBy_perm le a s).mem_iff.1 hc) with rfl | hc
        · exact (total _ _).resolve_left h
        · exact hb c hc

theorem mem_distinct {a : String} {l : List String} : a ∈ distinct l ↔ a ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons x xs ih => simp only [distinct]; split <;> simp_all <;> grind

theorem nodup_distinct (l : List String) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons x xs ih =>
    simp only [distinct]
    split
    · exact ih
    · next h => exact List.nodup_cons.2 ⟨fun h' => h (mem_distinct.1 h'), ih⟩

theorem sheet_ids (pol : Policy) (ts : List YearTable) :
    (sheet pol ts).map (·.id) = sortedIds ts := by
  simp [sheet, row, List.map_map, Function.comp_def]

/-- There is a row exactly for each micro-watershed found in some year. -/
theorem mem_sheet_ids (pol : Policy) (ts : List YearTable) (i : MwsId) :
    i ∈ (sheet pol ts).map (·.id) ↔ ∃ t ∈ ts, ∃ r ∈ t.records, r.id = i := by
  simp [sheet_ids, sortedIds, (sortBy_perm _ _).mem_iff, mem_distinct, allIds]

/-- No micro-watershed has two rows. -/
theorem sheet_nodup (pol : Policy) (ts : List YearTable) :
    ((sheet pol ts).map (·.id)).Nodup := by
  rw [sheet_ids]
  exact (sortBy_perm _ _).nodup_iff.2 (nodup_distinct _)

/-- Rows are in order of identifier. -/
theorem sheet_sorted (pol : Policy) (ts : List YearTable) :
    ((sheet pol ts).map (·.id)).Pairwise (· ≤ ·) := by
  rw [sheet_ids]
  refine (sortBy_sorted (le := fun a b : String => decide (a ≤ b)) ?_ ?_ _).imp ?_
  · intro a b c h1 h2
    simp only [decide_eq_true_eq] at *
    exact String.le_trans h1 h2
  · intro a b
    simpa using String.le_total a b
  · intro a b h; exact of_decide_eq_true h

theorem yearCells_length (pol : Policy) (r : Option Record) :
    (yearCells pol r).length = (yearHeader pol).length := by
  cases r with
  | none => simp [yearCells]
  | some r => cases h : pol.provenance <;> simp [yearCells, yearHeader, h]

/-- Every row fits the header: identifier and area, then the same columns per year. -/
theorem sheet_width (pol : Policy) (ts : List YearTable) (r : Row) (h : r ∈ sheet pol ts) :
    2 + r.cells.length = (header pol ts).length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  simp only [row, header, List.length_append, List.length_cons, List.length_nil]
  congr 1
  clear h hi
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.length_append, yearCells_length, List.length_map]
    rw [ih]

/-- A year without the micro-watershed is blank throughout. -/
theorem absent_blank (pol : Policy) (t : YearTable) (i : MwsId)
    (h : ∀ r ∈ t.records, r.id ≠ i) : ∀ c ∈ yearCells pol (t.find i), c = .blank := by
  have : t.find i = none := by simpa [YearTable.find] using h
  rw [this]
  intro c hc
  exact (List.mem_replicate.1 hc).2

/-- The area is that of the first year with the micro-watershed: years before it,
in which it is absent, do not leave it blank. -/
theorem area_earliest (before after : List YearTable) (t : YearTable) (r : Record) (i : MwsId)
    (hb : ∀ u ∈ before, u.find i = none) (ht : t.find i = some r) :
    earliestArea (before ++ t :: after) i = some r.areaHa := by
  have : before.findSome? (·.find i) = none := by simpa using hb
  simp [earliestArea, List.findSome?_append, this, ht]

/-- Years are in order, oldest first. -/
theorem run_sorted (pol : Policy) (ys : List YearInput) :
    ((run pol ys).map (·.year)).Pairwise (· ≤ ·) := by
  have e : (run pol ys).map (·.year) =
      (sortBy (fun a b => decide (a.year ≤ b.year)) ys).map (·.year) := by
    simp only [run, List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp, yearTable]
    split <;> rfl
  rw [e, List.pairwise_map]
  refine (sortBy_sorted (le := fun a b : YearInput => decide (a.year ≤ b.year))
    ?_ ?_ _).imp ?_
  · intro a b c h1 h2; simp at *; omega
  · intro a b; simp; omega
  · intro a b h; exact of_decide_eq_true h

/-- One year's failure leaves the other years' tables as they are. -/
theorem mem_run (pol : Policy) (ys : List YearInput) (y : YearInput) (h : y ∈ ys) :
    yearTable pol y ∈ run pol ys :=
  List.mem_map.2 ⟨y, (sortBy_perm _ _).mem_iff.2 h, rfl⟩

/-- In the adopted workbook -9999 is never written for a missing figure. -/
theorem adopted_missing_blank (r : Record) (h : r.figures = {}) :
    (yearCells .adopted (some r)).take 8 =
      [.blank, .text "No Data", .blank, .blank, .blank, .blank, .blank, .blank] := by
  simp [yearCells, h, Policy.adopted, classCell]

/-! ## Properties: classes -/

theorem classify_spec (s : Rat) :
    (classify s = .safe ↔ s ≤ 70) ∧
    (classify s = .semiCritical ↔ 70 < s ∧ s ≤ 90) ∧
    (classify s = .critical ↔ 90 < s ∧ s ≤ 100) ∧
    (classify s = .overExploited ↔ 100 < s) := by
  unfold classify
  split
  · simp; grind
  · split
    · simp; grind
    · split <;> simp <;> grind

/-! ## Worked example -/

namespace Example

def areaA : Area := ⟨"A", {
  stage := some 64.869, cls := some .safe, irrigation := some 0.2163,
  domesticIndustrial := some 0.0254, total := some 0.2417, recharge := some 0.4140,
  discharge := some 0.0414, availability := some 0.3726 }⟩

def areaB : Area := ⟨"B", { stage := some 95, cls := some .critical }⟩

def m : Mws := { id := "m1", boundaryArea := 1000 }

def y2020 : YearInput :=
  { year := 2020, mws := [m], areas := [areaB, areaA]
    pieces := [⟨"m1", "B", 380⟩, ⟨"m1", "A", 620⟩] }

example : record .described y2020 m = ⟨"m1", 1000, some "A", 620, 62, areaA.figures⟩ := by
  decide +kernel

/-- The workbook row of the description. -/
example : sheet .described (run .described [y2020]) =
    [⟨"m1", some 1000, [.num 64.87, .text "Safe", .num 0.22, .num 0.03, .num 0.24,
      .num 0.41, .num 0.04, .num 0.37]⟩] := by
  decide +kernel

/-- The same row under the adopted policy. The extraction columns add up: with two
decimals they read 0.22 + 0.03 against 0.24. -/
example : sheet .adopted (run .adopted [y2020]) =
    [⟨"m1", some 1000, [.num 64.87, .text "Safe", .num 0.2163, .num 0.0254, .num 0.2417,
      .num 0.4140, .num 0.0414, .num 0.3726, .text "A", .num 62]⟩] := by
  decide +kernel

/-- Area A's figures agree with one another, which fixes the meaning of
availability as recharge less natural discharge. -/
example : flags 2020 areaA.figures = [] := by decide +kernel

/-! Further cases -/

/-- An area in two polygons counts with both: 300 + 300 outweighs 400. -/
def split : YearInput :=
  { y2020 with pieces := [⟨"m1", "A", 300⟩, ⟨"m1", "B", 400⟩, ⟨"m1", "A", 300⟩] }
example : (record .adopted split m).source = some "A" := by decide +kernel

/-- A one-percent sliver gives figures as described, and none as adopted. -/
def sliver : YearInput := { y2020 with pieces := [⟨"m1", "A", 10⟩] }
example : (record .described sliver m).figures = areaA.figures := by decide +kernel
example : record .adopted sliver m = ⟨"m1", 1000, none, 10, 1, {}⟩ := by decide +kernel

/-- A failed 2011 and a micro-watershed first seen in 2022. -/
def y2011 : YearInput := { y2020 with year := 2011, pieces := [] }
def y2022 : YearInput :=
  { year := 2022, mws := [{ m with suppliedArea := some 1100 },
      { id := "m0", boundaryArea := 500 }],
    areas := [areaA], pieces := [⟨"m1", "A", 1000⟩] }
example : (run .adopted [y2022, y2020, y2011]).map (·.error) =
    [some .noAreaMeetsTehsil, none, none] := by decide +kernel
example : (sheet .adopted (run .adopted [y2022, y2020, y2011])).map (fun r => (r.id, r.areaHa)) =
    [("m0", some 500), ("m1", some 1000)] := by decide +kernel

example : roundTo 2 0.125 = 0.13 := by decide +kernel
example : flags 2020 { stage := some 70.004, cls := some .safe } = [.classDisagrees] := by
  decide +kernel
example : flags 2013 { stage := some 72, cls := some .safe } = [] := by decide +kernel

end Example

end Groundwater
