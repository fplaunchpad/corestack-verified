/-!
# Seasonal water availability and cropping area: specification

One table for one micro-watershed and one agricultural year: cropped area, surface water,
rainfall, evapotranspiration (ET) and runoff in the kharif, rabi and zaid seasons.

The principles of this specification are:

* all fifteen figures describe one agricultural year, and the table names it;
* a figure that is not known is withheld with a reason, and is never replaced by zero;
* a zero that was measured is shown as zero.

Quantities are exact rational numbers. Rounding happens only on display.
`DECISIONS.md` lists the choices that need confirmation.
-/

namespace Calc

/-! ## Inputs -/

inductive Season
  | kharif | rabi | zaid
  deriving DecidableEq, Repr

/-- The disjoint classes of cropped land, by area in hectares. `triple` holds land under triple,
annual or perennial crops. -/
inductive CropClass
  | singleKharif | singleNonKharif | double | triple
  deriving DecidableEq, Repr

inductive HydroVar
  | rain | et | runoff
  deriving DecidableEq, Repr

/-- An agricultural year, named by the calendar year in which it starts:
`2024` stands for 2024-2025. -/
abbrev Year := Nat

/-- A row of a sheet. An empty or non-numeric cell is `none`. -/
structure Row (Q : Type) where
  mws : String
  cell : Q → Year → Option Rat

/-- A sheet that was read. `columns` lists the quantity and year of each column. -/
structure Sheet (Q : Type) where
  columns : List (Q × Year)
  rows : List (Row Q)

/-- The unit of the values in the surface water sheet. -/
inductive WaterUnit
  | hectares | percent
  deriving DecidableEq, Repr

/-- The workbook of one tehsil. A sheet that cannot be read is `none`. -/
structure Workbook where
  cropping : Option (Sheet CropClass)
  water : Option (Sheet Season)
  waterUnit : WaterUnit
  hydrology : Option (Sheet (Season × HydroVar))

/-! ## The year of the report -/

section Reading
variable {Q : Type} [DecidableEq Q]

/-- A sheet covers a year if every quantity that it reports in some year has a column for this
year. A quantity without any column does not prevent a year from being covered. -/
def Sheet.covers (s : Sheet Q) (y : Year) : Bool :=
  s.columns.all fun c => s.columns.contains (c.1, y)

/-- An unreadable sheet does not constrain the year. -/
def coversOpt (s : Option (Sheet Q)) (y : Year) : Bool :=
  match s with
  | none => true
  | some s => s.covers y

def yearsOf (s : Option (Sheet Q)) : List Year :=
  match s with
  | none => []
  | some s => s.columns.map (·.2)

end Reading

/-- All readable sheets cover the year. -/
def Workbook.covers (w : Workbook) (y : Year) : Bool :=
  coversOpt w.cropping y && coversOpt w.water y && coversOpt w.hydrology y

def Workbook.years (w : Workbook) : List Year :=
  yearsOf w.cropping ++ yearsOf w.water ++ yearsOf w.hydrology

/-- The latest year that all readable sheets cover. -/
def Workbook.reportYear (w : Workbook) : Option Year :=
  (w.years.filter w.covers).max?

/-! ## Reading one value -/

/-- Why a figure is withheld. -/
inductive Reason
  | sheetUnreadable
  | noCommonYear
  | noColumn
  | noRow
  | conflictingRows
  | emptyCell
  | negativeValue
  | notInHectares
  | seasonsOutOfOrder
  deriving DecidableEq, Repr

/-- An exact value, or the reason why there is none. -/
abbrev Figure := Except Reason Rat

instance : DecidableEq Figure := fun a b =>
  match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (by injection e))
  | .error x, .error y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (by injection e))
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- The one value held by the cells of all rows of the micro-watershed. Repeated rows are accepted
only if they agree. -/
def agreed : List (Option Rat) → Figure
  | [] => .error .noRow
  | c :: cs =>
    if cs.all (· == c) then
      match c with
      | none => .error .emptyCell
      | some v => if 0 ≤ v then .ok v else .error .negativeValue
    else .error .conflictingRows

section Reading
variable {Q : Type} [DecidableEq Q]

def Sheet.read (s : Sheet Q) (id : String) (y : Year) (q : Q) : Figure :=
  if s.columns.contains (q, y) then
    agreed ((s.rows.filter (·.mws == id)).map (·.cell q y))
  else .error .noColumn

def readFigure (s : Option (Sheet Q)) (y : Option Year) (id : String) (q : Q) : Figure :=
  match s, y with
  | none, _ => .error .sheetUnreadable
  | some _, none => .error .noCommonYear
  | some s, some y => s.read id y q

end Reading

/-! ## The columns of the table -/

/-- A sum is known only if both terms are. -/
def add : Figure → Figure → Figure
  | .ok a, .ok b => .ok (a + b)
  | .error e, _ => .error e
  | .ok _, .error e => .error e

/-- The area under a crop in a season. Land cropped twice is taken to carry its crops in kharif and
rabi, and land cropped once outside kharif to carry its crop in rabi. Land under triple, annual or
perennial crops counts in every season. -/
def croppedArea (a : CropClass → Figure) : Season → Figure
  | .kharif => add (add (a .singleKharif) (a .double)) (a .triple)
  | .rabi => add (add (a .singleNonKharif) (a .double)) (a .triple)
  | .zaid => a .triple

/-- `later` does not exceed `earlier`, where both are known. -/
def inOrder : Figure → Figure → Bool
  | .ok earlier, .ok later => decide (later ≤ earlier)
  | _, _ => true

/-- The area in hectares of surface water that is present in a season. The zaid area is part of the
rabi area, which is part of the kharif area; values that contradict this are withheld. The inputs
hold no base area, so a percentage cannot be converted and is withheld. -/
def surfaceWater (unit : WaterUnit) (v : Season → Figure) (s : Season) : Figure :=
  match unit with
  | .percent => .error .notInHectares
  | .hectares =>
    if inOrder (v .kharif) (v .rabi) && inOrder (v .rabi) (v .zaid)
        && inOrder (v .kharif) (v .zaid) then v s
    else match v s with
      | .ok _ => .error .seasonsOutOfOrder
      | .error e => .error e

/-- The table. Areas are in hectares, and rainfall, ET and runoff are depths in mm over the whole
micro-watershed. -/
structure Report where
  year : Option Year
  cropped : Season → Figure
  water : Season → Figure
  hydro : HydroVar → Season → Figure

def report (w : Workbook) (id : String) : Report :=
  let y := w.reportYear
  { year := y
    cropped := croppedArea (readFigure w.cropping y id)
    water := surfaceWater w.waterUnit (readFigure w.water y id)
    hydro := fun h s => readFigure w.hydrology y id (s, h) }

/-! ## Display -/

/-- `x` in hundredths, rounded to nearest with ties upwards. -/
def hundredths (x : Rat) : Int := (x * 100 + 1/2).floor

inductive Shown
  /-- A number, in hundredths. -/
  | number (h : Int)
  /-- More than zero, but zero after rounding. -/
  | lessThanHundredth
  /-- A dash; the report explains it with the reason. -/
  | dash (r : Reason)
  deriving DecidableEq, Repr

def display : Figure → Shown
  | .error r => .dash r
  | .ok x => if 0 < x ∧ hundredths x = 0 then .lessThanHundredth else .number (hundredths x)

/-- Decimal text with one or two decimals. Figures are never negative (`report_nonneg`). -/
def Shown.text : Shown → String
  | .dash _ => "-"
  | .lessThanHundredth => "<0.01"
  | .number h =>
    let n := h.toNat
    let d := n % 100
    toString (n / 100) ++ "." ++
      (if d % 10 = 0 then toString (d / 10) else toString (d / 10) ++ toString (d % 10))

def yearText : Option Year → String
  | none => "-"
  | some y => toString y ++ "-" ++ toString (y + 1)

/-! ## Properties: reading -/

/-- A value is reported exactly when the micro-watershed has a row and all its rows hold this
value. In particular the order of the rows is irrelevant, and zero is reported only when it is in
the data. -/
theorem agreed_ok {l : List (Option Rat)} {v : Rat} :
    agreed l = .ok v ↔ l ≠ [] ∧ (∀ c ∈ l, c = some v) ∧ 0 ≤ v := by
  cases l with
  | nil => simp [agreed]
  | cons c cs =>
    simp only [agreed]
    constructor
    · intro h
      split at h
      · rename_i hall
        cases c with
        | none => simp at h
        | some u =>
          simp only at h
          split at h
          · injection h with h
            subst h
            simp only [List.all_eq_true, beq_iff_eq] at hall
            refine ⟨by simp, ?_, by assumption⟩
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · rfl
            · exact hall c hc
          · simp at h
      · simp at h
    · rintro ⟨_, hall, hv⟩
      have hc := hall c (by simp)
      subst hc
      have : cs.all (· == some v) = true := by
        simp only [List.all_eq_true, beq_iff_eq]
        exact fun c hc => hall c (by simp [hc])
      simp [this, hv]

section
variable {Q : Type} [DecidableEq Q]

theorem read_ok {s : Sheet Q} {id : String} {y : Year} {q : Q} {v : Rat} :
    s.read id y q = .ok v ↔
      (q, y) ∈ s.columns ∧ (∃ r ∈ s.rows, r.mws = id) ∧
      (∀ r ∈ s.rows, r.mws = id → r.cell q y = some v) ∧ 0 ≤ v := by
  unfold Sheet.read
  split
  · rename_i h
    rw [agreed_ok]
    have h' : (q, y) ∈ s.columns := by simpa using h
    simp [h', List.filter_eq_nil_iff]
    intro _ _ _ _
    exact ⟨fun h r hr e => h _ r hr e rfl, fun h _ r hr e hc => hc ▸ h r hr e⟩
  · rename_i h
    have h' : (q, y) ∉ s.columns := by simpa using h
    simp [h']

theorem readFigure_ok {s : Option (Sheet Q)} {y : Option Year} {id : String} {q : Q} {v : Rat} :
    readFigure s y id q = .ok v ↔
      ∃ s' y', s = some s' ∧ y = some y' ∧ s'.read id y' q = .ok v := by
  cases s <;> cases y <;> simp [readFigure]

theorem readFigure_nonneg {s : Option (Sheet Q)} {y : Option Year} {id : String} {q : Q} {v : Rat}
    (h : readFigure s y id q = .ok v) : 0 ≤ v := by
  obtain ⟨s', y', _, _, h⟩ := readFigure_ok.mp h
  exact (read_ok.mp h).2.2.2

end

/-! ## Properties: the year -/

/-- The year of the report is covered by all readable sheets, and no later year in the workbook
is. -/
theorem reportYear_latest {w : Workbook} {y : Year} (h : w.reportYear = some y) :
    y ∈ w.years ∧ w.covers y = true ∧ ∀ z ∈ w.years, w.covers z = true → z ≤ y := by
  unfold Workbook.reportYear at h
  have hm := List.max?_mem h
  rw [List.mem_filter] at hm
  refine ⟨hm.1, hm.2, fun z hz hc => ?_⟩
  exact (List.max?_le_iff h).mp (Nat.le_refl y) z (List.mem_filter.mpr ⟨hz, hc⟩)

/-- There is no year only if no year is covered by all readable sheets. -/
theorem reportYear_none {w : Workbook} :
    w.reportYear = none ↔ ∀ z ∈ w.years, w.covers z = false := by
  simp [Workbook.reportYear, List.filter_eq_nil_iff]

/-- Every figure read is from the year that the table names: a known rainfall, ET or runoff figure
is the cell of that year. -/
theorem hydro_from_year {w : Workbook} {id : String} {h : HydroVar} {s : Season} {v : Rat}
    (e : (report w id).hydro h s = .ok v) :
    ∃ sh y, w.hydrology = some sh ∧ (report w id).year = some y ∧
      ∀ r ∈ sh.rows, r.mws = id → r.cell (s, h) y = some v := by
  obtain ⟨sh, y, h1, h2, h3⟩ := readFigure_ok.mp e
  exact ⟨sh, y, h1, h2, (read_ok.mp h3).2.2.1⟩

/-! ## Properties: cropped area -/

theorem add_ok {a b : Figure} {v : Rat} :
    add a b = .ok v ↔ ∃ x y, a = .ok x ∧ b = .ok y ∧ v = x + y := by
  cases a <;> cases b <;> simp [add, eq_comm]

/-- The kharif area is known exactly when its three classes are, and is their sum. -/
theorem cropped_kharif {a : CropClass → Figure} {v : Rat} :
    croppedArea a .kharif = .ok v ↔ ∃ k d t, a .singleKharif = .ok k ∧ a .double = .ok d ∧
      a .triple = .ok t ∧ v = k + d + t := by
  simp only [croppedArea, add_ok]
  constructor
  · rintro ⟨_, t, ⟨k, d, hk, hd, rfl⟩, ht, rfl⟩
    exact ⟨k, d, t, hk, hd, ht, rfl⟩
  · rintro ⟨k, d, t, hk, hd, ht, rfl⟩
    exact ⟨_, t, ⟨k, d, hk, hd, rfl⟩, ht, rfl⟩

/-- The rabi area is known exactly when its three classes are, and is their sum. -/
theorem cropped_rabi {a : CropClass → Figure} {v : Rat} :
    croppedArea a .rabi = .ok v ↔ ∃ n d t, a .singleNonKharif = .ok n ∧ a .double = .ok d ∧
      a .triple = .ok t ∧ v = n + d + t := by
  simp only [croppedArea, add_ok]
  constructor
  · rintro ⟨_, t, ⟨k, d, hk, hd, rfl⟩, ht, rfl⟩
    exact ⟨k, d, t, hk, hd, ht, rfl⟩
  · rintro ⟨k, d, t, hk, hd, ht, rfl⟩
    exact ⟨_, t, ⟨k, d, hk, hd, rfl⟩, ht, rfl⟩

/-- The three seasons together count each class once per crop: this is the gross cropped area. -/
theorem gross_cropped {a : CropClass → Figure} {k n d t : Rat}
    (hk : a .singleKharif = .ok k) (hn : a .singleNonKharif = .ok n)
    (hd : a .double = .ok d) (ht : a .triple = .ok t) :
    add (add (croppedArea a .kharif) (croppedArea a .rabi)) (croppedArea a .zaid)
      = .ok (k + n + 2 * d + 3 * t) := by
  simp only [croppedArea, hk, hn, hd, ht, add]
  congr 1
  grind

/-- The zaid area is part of the area of each other season. -/
theorem zaid_le_cropped {w : Workbook} {id : String} {s : Season} {z v : Rat}
    (hz : (report w id).cropped .zaid = .ok z) (hv : (report w id).cropped s = .ok v) :
    z ≤ v := by
  have nn : ∀ {c x}, readFigure w.cropping w.reportYear id c = .ok x → 0 ≤ x := readFigure_nonneg
  simp only [report] at hz hv
  cases s with
  | kharif =>
    obtain ⟨k, d, t, hk, hd, ht, rfl⟩ := cropped_kharif.mp hv
    have e : z = t := by simp only [croppedArea, ht] at hz; injection hz with hz; exact hz.symm
    have := nn hk; have := nn hd; grind
  | rabi =>
    obtain ⟨k, d, t, hk, hd, ht, rfl⟩ := cropped_rabi.mp hv
    have e : z = t := by simp only [croppedArea, ht] at hz; injection hz with hz; exact hz.symm
    have := nn hk; have := nn hd; grind
  | zaid =>
    have e : z = v := by rw [hz] at hv; injection hv
    grind

/-! ## Properties: surface water -/

/-- A known surface water figure is the value read, and was given in hectares. -/
theorem water_is_read {u : WaterUnit} {v : Season → Figure} {s : Season} {x : Rat}
    (h : surfaceWater u v s = .ok x) : u = .hectares ∧ v s = .ok x := by
  unfold surfaceWater at h
  cases u with
  | percent => simp at h
  | hectares =>
    simp only at h
    split at h
    · exact ⟨rfl, h⟩
    · split at h <;> simp at h

/-- Published surface water never grows from kharif to rabi, rabi to zaid or kharif to zaid. -/
theorem water_decreasing {u : WaterUnit} {v : Season → Figure} {k r z : Figure}
    (hk : surfaceWater u v .kharif = k) (hr : surfaceWater u v .rabi = r)
    (hz : surfaceWater u v .zaid = z) :
    inOrder k r = true ∧ inOrder r z = true ∧ inOrder k z = true := by
  subst hk hr hz
  unfold surfaceWater
  cases u with
  | percent => simp [inOrder]
  | hectares =>
    simp only
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    · cases v .kharif <;> cases v .rabi <;> cases v .zaid <;> simp [inOrder]

/-! ## Properties: the whole table -/

/-- No figure is negative. -/
theorem report_nonneg (w : Workbook) (id : String) (s : Season) (x : Rat) :
    ((report w id).cropped s = .ok x → 0 ≤ x) ∧
    ((report w id).water s = .ok x → 0 ≤ x) ∧
    (∀ h, (report w id).hydro h s = .ok x → 0 ≤ x) := by
  have nn : ∀ {c x}, readFigure w.cropping w.reportYear id c = .ok x → 0 ≤ x := readFigure_nonneg
  refine ⟨fun h => ?_, fun h => readFigure_nonneg (water_is_read h).2,
    fun _ h => readFigure_nonneg h⟩
  simp only [report] at h
  cases s with
  | kharif =>
    obtain ⟨k, d, t, hk, hd, ht, rfl⟩ := cropped_kharif.mp h
    have := nn hk; have := nn hd; have := nn ht; grind
  | rabi =>
    obtain ⟨k, d, t, hk, hd, ht, rfl⟩ := cropped_rabi.mp h
    have := nn hk; have := nn hd; have := nn ht; grind
  | zaid => exact nn h

/-- An unreadable cropping sheet withholds the cropped area of every season, with this reason. -/
theorem cropping_unreadable {w : Workbook} (h : w.cropping = none) (id : String) (s : Season) :
    (report w id).cropped s = .error .sheetUnreadable := by
  cases s <;> simp [report, h, croppedArea, readFigure, add]

theorem hydrology_unreadable {w : Workbook} (h : w.hydrology = none) (id : String)
    (v : HydroVar) (s : Season) : (report w id).hydro v s = .error .sheetUnreadable := by
  simp [report, h, readFigure]

theorem water_unreadable {w : Workbook} (h : w.water = none) (id : String) (s : Season) (x : Rat) :
    (report w id).water s ≠ .ok x := by
  intro e
  have := (water_is_read e).2
  simp [h, readFigure] at this

/-- For a given year, the rainfall, ET and runoff figures depend on the hydrology sheet only.
The other sheets affect them only through the choice of the year. -/
theorem hydro_independent {w w' : Workbook} (h : w.hydrology = w'.hydrology)
    (y : w.reportYear = w'.reportYear) (id : String) :
    (report w id).hydro = (report w' id).hydro := by
  simp [report, h, y]

/-! ## Properties: display -/

/-- The displayed number is within half a hundredth of the exact value. -/
theorem rounding_error (x : Rat) :
    x * 100 - 1/2 < (hundredths x : Rat) ∧ (hundredths x : Rat) ≤ x * 100 + 1/2 := by
  have h1 := Rat.floor_le (x * 100 + 1/2)
  have h2 := Rat.lt_floor_add_one (x * 100 + 1/2)
  rw [Rat.intCast_add] at h2
  unfold hundredths
  constructor
  · grind
  · exact h1

/-- Rounding preserves order. -/
theorem hundredths_mono {x y : Rat} (h : x ≤ y) : hundredths x ≤ hundredths y := by
  unfold hundredths
  apply Rat.floor_monotone
  grind

/-- A dash means that the figure is not known. -/
theorem dash_iff {f : Figure} {r : Reason} : display f = .dash r ↔ f = .error r := by
  cases f with
  | error e => simp [display]
  | ok x => simp only [display]; split <;> simp

/-- For a figure that is not negative, the table shows zero exactly when the value is zero. -/
theorem zero_iff {f : Figure} (nn : ∀ x, f = .ok x → 0 ≤ x) :
    display f = .number 0 ↔ f = .ok 0 := by
  cases f with
  | error e => simp [display]
  | ok x =>
    have hx := nn x rfl
    simp only [display]
    constructor
    · intro h
      split at h
      · simp at h
      · rename_i hn
        injection h with h
        have : ¬ 0 < x := fun p => hn ⟨p, h⟩
        congr 1
        grind
    · intro h
      injection h with h
      subst h
      decide +kernel

/-! ## The worked example

ET and runoff are not given in the example, so the hydrology sheet has no columns for them. -/

namespace Example

def cropRow : Row CropClass where
  mws := "m"
  cell q y := if y = 2024 then
      match q with
      | .singleKharif => some (40256/1000)
      | .singleNonKharif => some (125/10)
      | .double => some (3011/100)
      | .triple => some (54/10)
    else some 1

def waterRow : Row Season where
  mws := "m"
  cell s y := if y = 2024 then
      match s with
      | .kharif => some (3218/1000)
      | .rabi => some (15/10)
      | .zaid => none
    else some 1

def rainRow : Row (Season × HydroVar) where
  mws := "m"
  cell q y := if y = 2024 then
      match q with
      | (.kharif, .rain) => some (812347/1000)
      | (.rabi, .rain) => some (462/10)
      | (.zaid, .rain) => some 0
      | _ => none
    else some 1

def cropCols (y : Year) : List (CropClass × Year) :=
  [(.singleKharif, y), (.singleNonKharif, y), (.double, y), (.triple, y)]
def waterCols (y : Year) : List (Season × Year) := [(.kharif, y), (.rabi, y), (.zaid, y)]
def rainCols (y : Year) : List ((Season × HydroVar) × Year) :=
  [((.kharif, .rain), y), ((.rabi, .rain), y), ((.zaid, .rain), y)]

def book : Workbook where
  cropping := some ⟨cropCols 2023 ++ cropCols 2024, [cropRow]⟩
  water := some ⟨waterCols 2023 ++ waterCols 2024, [waterRow]⟩
  waterUnit := .hectares
  hydrology := some ⟨rainCols 2023 ++ rainCols 2024, [rainRow]⟩

def texts (f : Season → Figure) : List String :=
  [Season.kharif, .rabi, .zaid].map fun s => (display (f s)).text

example : yearText (report book "m").year = "2024-2025" := by decide +kernel
example : (report book "m").cropped .kharif = .ok (75766/1000) := by decide +kernel
example : texts (report book "m").cropped = ["75.77", "48.01", "5.4"] := by decide +kernel
example : texts (report book "m").water = ["3.22", "1.5", "-"] := by decide +kernel
example : texts ((report book "m").hydro .rain) = ["812.35", "46.2", "0.0"] := by decide +kernel

/-! Cases beyond the worked example. -/

/-- The dash for zaid water stands for an empty cell. -/
example : (report book "m").water .zaid = .error .emptyCell := by decide +kernel

/-- Another micro-watershed gets dashes, not zeros. -/
example : (report book "x").cropped .zaid = .error .noRow := by decide +kernel

/-- If one sheet stops in 2023, the whole table is for 2023. -/
def lagging : Workbook := { book with water := some ⟨waterCols 2023, [waterRow]⟩ }
example : (report lagging "m").year = some 2023 := by decide +kernel
example : (report lagging "m").cropped .kharif = .ok 3 := by decide +kernel

/-- A year with only its kharif columns is passed over. -/
def partialYear : Workbook :=
  { book with water := some ⟨waterCols 2023 ++ [(.kharif, 2024)], [waterRow]⟩ }
example : (report partialYear "m").year = some 2023 := by decide +kernel

/-- An unreadable sheet does not hide the others. -/
def noWater : Workbook := { book with water := none }
example : texts (report noWater "m").water = ["-", "-", "-"] := by decide +kernel
example : texts (report noWater "m").cropped = ["75.77", "48.01", "5.4"] := by decide +kernel

/-- Percentages are not printed under a heading in hectares. -/
example : (report { book with waterUnit := .percent } "m").water .kharif
    = .error .notInHectares := by decide +kernel

/-- Repeated rows are accepted if they agree, and withheld if they do not. -/
example : agreed [some 2, some 2] = .ok 2 := by decide +kernel
example : agreed [some 2, some 3] = .error .conflictingRows := by decide +kernel

/-- Dry, nearly dry and unknown are shown differently. -/
example : (display (.ok 0)).text = "0.0" := by decide +kernel
example : (display (.ok (4/1000))).text = "<0.01" := by decide +kernel
example : (display (.ok (5/1000))).text = "0.01" := by decide +kernel
example : (display (.error .emptyCell)).text = "-" := by decide +kernel

end Example

end Calc
