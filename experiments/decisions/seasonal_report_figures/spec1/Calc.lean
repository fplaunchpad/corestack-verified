/-!
# Seasonal water availability and cropping area

Specification of the fifteen seasonal figures shown for one micro-watershed.
Numbers are exact rationals; rounding happens once, when a figure is shown.
Choices that need confirmation are listed in `DECISIONS.md` (cited as D1, D2, ...).
-/

namespace Calc

/-! ## Inputs -/

/-- Kharif is July to October, rabi November to February, zaid March to June. The
same calendar is assumed for all three sheets (D14). -/
inductive Season | kharif | rabi | zaid
  deriving DecidableEq, Repr

inductive SheetName | cropping | surfaceWater | hydrology
  deriving DecidableEq, Repr

/-- The cropping classes. They are disjoint: a hectare is in at most one of them. -/
inductive CropClass
  /-- one crop a year, grown in kharif -/
  | singleKharif
  /-- one crop a year, grown outside kharif -/
  | singleNonKharif
  /-- two crops a year -/
  | double
  /-- three crops a year, or an annual or perennial crop -/
  | triple
  deriving DecidableEq, Repr

/-- The sixteen quantities read from the workbook. -/
inductive Quantity
  /-- area in hectares -/
  | crop (c : CropClass)
  /-- area in hectares that holds water: in kharif; in kharif and rabi;
  in kharif, rabi and zaid (D3, D7) -/
  | water (s : Season)
  /-- depth in mm -/
  | rain (s : Season)
  /-- depth in mm -/
  | et (s : Season)
  /-- depth in mm -/
  | runoff (s : Season)
  deriving DecidableEq, Repr

def Quantity.sheet : Quantity → SheetName
  | .crop _ => .cropping
  | .water _ => .surfaceWater
  | .rain _ | .et _ | .runoff _ => .hydrology

def Season.all : List Season := [.kharif, .rabi, .zaid]

def Quantity.all : List Quantity :=
  [.crop .singleKharif, .crop .singleNonKharif, .crop .double, .crop .triple]
    ++ Season.all.map .water ++ Season.all.map .rain
    ++ Season.all.map .et ++ Season.all.map .runoff

theorem Quantity.mem_all (q : Quantity) : q ∈ Quantity.all := by
  rcases q with c | s | s | s | s <;> first | (cases c <;> decide) | (cases s <;> decide)

/-- An agricultural year, named by the calendar year in which it starts:
`2024` is 2024-2025, July 2024 to June 2025. -/
abbrev AgYear := Nat

inductive Cell
  | empty
  | number (x : Rat)
  /-- text, NaN, infinity or an error value -/
  | notNumber
  deriving DecidableEq, Repr

structure Row where
  id : String
  cell : Quantity → AgYear → Cell

structure Sheet where
  /-- the columns that the sheet has -/
  columns : List (Quantity × AgYear)
  rows : List Row

/-- The workbook of one tehsil; `none` is a sheet that cannot be read. -/
abbrev Workbook := SheetName → Option Sheet

/-- The last agricultural year that has ended by the given month (1 to 12). -/
def lastEndedYear (year month : Nat) : AgYear :=
  if 7 ≤ month then year - 1 else year - 2

/-! ## The year of the report (D2, D6) -/

def hasColumn (w : Workbook) (q : Quantity) (y : AgYear) : Bool :=
  match w q.sheet with
  | none => false
  | some s => s.columns.contains (q, y)

/-- The ended years for which the workbook has a column for `q`. -/
def yearsOf (w : Workbook) (lastEnded : AgYear) (q : Quantity) : List AgYear :=
  match w q.sheet with
  | none => []
  | some s => (s.columns.filter fun c => c.1 = q ∧ c.2 ≤ lastEnded).map (·.2)

/-- `y` has a column for every quantity that has a column for some ended year. A
quantity with none, for example because its sheet is unreadable, does not constrain
the year. -/
def isCommon (w : Workbook) (lastEnded y : AgYear) : Bool :=
  Quantity.all.all fun q => (yearsOf w lastEnded q).isEmpty || (yearsOf w lastEnded q).contains y

/-- The one year that all the figures describe: the latest common year. -/
def reportYear (w : Workbook) (lastEnded : AgYear) : Option AgYear :=
  ((Quantity.all.flatMap (yearsOf w lastEnded)).filter (isCommon w lastEnded)).max?

/-! ## Reading a value (D1, D12, D13) -/

inductive Reason
  | sheetUnreadable | noYear | noColumn | noRow | conflictingRows | emptyCell | invalid
  deriving DecidableEq, Repr

/-- A known value, or the reason why there is none. -/
inductive Reading
  | value (x : Rat)
  | missing (r : Reason)
  deriving DecidableEq, Repr

/-- Areas and depths cannot be negative. -/
def Cell.read : Cell → Reading
  | .empty => .missing .emptyCell
  | .notNumber => .missing .invalid
  | .number x => if 0 ≤ x then .value x else .missing .invalid

/-- The value on which all the cells agree. -/
def agreed : List Cell → Reading
  | [] => .missing .noRow
  | c :: cs => if cs.all (· = c) then c.read else .missing .conflictingRows

/-- The cells of the micro-watershed in one column. -/
def Sheet.cells (s : Sheet) (id : String) (q : Quantity) (y : AgYear) : List Cell :=
  (s.rows.filter (·.id = id)).map (·.cell q y)

def read (w : Workbook) (year : Option AgYear) (id : String) (q : Quantity) : Reading :=
  match w q.sheet with
  | none => .missing .sheetUnreadable
  | some s =>
    match year with
    | none => .missing .noYear
    | some y =>
      if s.columns.contains (q, y) then agreed (s.cells id q y) else .missing .noColumn

/-! ## The figures -/

/-- A sum is known only if both terms are known (D4). -/
def Reading.add : Reading → Reading → Reading
  | .value x, .value y => .value (x + y)
  | .missing r, _ => .missing r
  | .value _, .missing r => .missing r

inductive Column | cropping | water | rain | et | runoff
  deriving DecidableEq, Repr

/-- Area under crops in a season: single crops outside kharif are counted in rabi, and
double crops in kharif and rabi, and annual and perennial crops in every season
(D9, D10, D11). -/
def cropped (v : CropClass → Reading) : Season → Reading
  | .kharif => ((v .singleKharif).add (v .double)).add (v .triple)
  | .rabi => ((v .singleNonKharif).add (v .double)).add (v .triple)
  | .zaid => v .triple

/-- One exact figure, for a given report year. -/
def figureAt (w : Workbook) (year : Option AgYear) (id : String) (s : Season) :
    Column → Reading
  | .cropping => cropped (fun c => read w year id (.crop c)) s
  | .water => read w year id (.water s)
  | .rain => read w year id (.rain s)
  | .et => read w year id (.et s)
  | .runoff => read w year id (.runoff s)

/-! ## Rounding and showing -/

/-- The nearest whole number of hundredths; halves go up. -/
def hundredths (x : Rat) : Int := (x * 100 + 1 / 2).floor

inductive Shown
  | dash
  | number (hundredths : Nat)
  deriving DecidableEq, Repr

/-- Only a missing figure is a dash; zero is a number in every column (D5, D15). -/
def Reading.toShown : Reading → Shown
  | .missing _ => .dash
  | .value x => .number (hundredths x).toNat

/-- Two decimals, without a trailing zero in the second place. -/
def Shown.render : Shown → String
  | .dash => "-"
  | .number n =>
    toString (n / 100) ++ "." ++ toString (n % 100 / 10)
      ++ (if n % 10 = 0 then "" else toString (n % 10))

def yearLabel (y : AgYear) : String := toString y ++ "-" ++ toString (y + 1)

structure Report where
  /-- shown with the table (D8) -/
  year : Option AgYear
  exact : Season → Column → Reading

def Report.table (r : Report) (s : Season) (c : Column) : Shown := (r.exact s c).toShown

def report (w : Workbook) (lastEnded : AgYear) (id : String) : Report :=
  let year := reportYear w lastEnded
  { year, exact := figureAt w year id }

/-- The surface water readings that are known do not grow from kharif to rabi to zaid,
as the data dictionary's definitions imply. If this is false the sheet does not hold what
the dictionary says, and the report should carry a warning (D7). -/
def Report.waterNested (r : Report) : Bool :=
  let le : Reading → Reading → Bool
    | .value x, .value y => x ≤ y
    | _, _ => true
  let f := fun s => r.exact s .water
  le (f .rabi) (f .kharif) && le (f .zaid) (f .rabi) && le (f .zaid) (f .kharif)

/-! ## Properties: the year -/

theorem mem_yearsOf {w : Workbook} {l : AgYear} {q : Quantity} {y : AgYear} :
    y ∈ yearsOf w l q ↔ hasColumn w q y = true ∧ y ≤ l := by
  unfold yearsOf hasColumn
  cases w q.sheet with
  | none => simp
  | some s =>
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, List.contains_iff_mem]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨h, rfl, hl⟩, rfl⟩; exact ⟨h, hl⟩
    · rintro ⟨h, hl⟩; exact ⟨(q, y), ⟨h, rfl, hl⟩, rfl⟩

/-- What makes a year eligible: it has ended, some quantity has it, and so does every
quantity that has any ended year. -/
def Eligible (w : Workbook) (l y : AgYear) : Prop :=
  y ≤ l ∧ (∃ q, hasColumn w q y = true) ∧
    ∀ q, (∃ y', y' ≤ l ∧ hasColumn w q y' = true) → hasColumn w q y = true

theorem isCommon_iff {w : Workbook} {l y : AgYear} (hy : y ≤ l) :
    isCommon w l y = true ↔
      ∀ q, (∃ y', y' ≤ l ∧ hasColumn w q y' = true) → hasColumn w q y = true := by
  simp only [isCommon, List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.contains_iff_mem,
    mem_yearsOf]
  constructor
  · intro h q ⟨y', hl, hc⟩
    rcases h q q.mem_all with h | h
    · have : y' ∈ yearsOf w l q := mem_yearsOf.2 ⟨hc, hl⟩
      simp [h] at this
    · exact h.1
  · intro h q _
    by_cases he : yearsOf w l q = []
    · exact .inl he
    · obtain ⟨y', hm⟩ := List.exists_mem_of_ne_nil _ he
      have := mem_yearsOf.1 hm
      exact .inr ⟨h q ⟨y', this.2, this.1⟩, hy⟩

theorem mem_candidates {w : Workbook} {l y : AgYear} :
    y ∈ (Quantity.all.flatMap (yearsOf w l)).filter (isCommon w l) ↔ Eligible w l y := by
  simp only [List.mem_filter, List.mem_flatMap, mem_yearsOf, Eligible]
  constructor
  · rintro ⟨⟨q, _, hc, hl⟩, h⟩
    exact ⟨hl, ⟨q, hc⟩, (isCommon_iff hl).1 h⟩
  · rintro ⟨hl, ⟨q, hc⟩, h⟩
    exact ⟨⟨q, q.mem_all, hc, hl⟩, (isCommon_iff hl).2 h⟩

/-- The report year is the latest eligible year. -/
theorem reportYear_eq_some_iff {w : Workbook} {l y : AgYear} :
    reportYear w l = some y ↔ Eligible w l y ∧ ∀ y', Eligible w l y' → y' ≤ y := by
  unfold reportYear
  rw [List.max?_eq_some_iff]
  simp only [mem_candidates]

/-- There is no report year only if no year is eligible. -/
theorem reportYear_eq_none_iff {w : Workbook} {l : AgYear} :
    reportYear w l = none ↔ ∀ y, ¬ Eligible w l y := by
  unfold reportYear
  rw [List.max?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
  simp only [mem_candidates]

/-! ## Properties: reading -/

theorem agreed_value_iff {cs : List Cell} {x : Rat} :
    agreed cs = .value x ↔ cs ≠ [] ∧ (∀ c ∈ cs, c = .number x) ∧ 0 ≤ x := by
  have hr : ∀ c : Cell, c.read = .value x ↔ c = .number x ∧ 0 ≤ x := by
    intro c
    cases c with
    | empty => simp [Cell.read]
    | notNumber => simp [Cell.read]
    | number z =>
      simp only [Cell.read]
      split
      · simp only [Reading.value.injEq, Cell.number.injEq]
        constructor
        · rintro rfl; exact ⟨rfl, by assumption⟩
        · exact fun h => h.1
      · simp only [reduceCtorEq, Cell.number.injEq, false_iff]
        rintro ⟨rfl, h⟩; contradiction
  cases cs with
  | nil => simp [agreed]
  | cons c cs =>
    simp only [agreed]
    split
    · rename_i h
      simp only [List.all_eq_true, decide_eq_true_eq] at h
      rw [hr]
      constructor
      · rintro ⟨rfl, h0⟩
        exact ⟨by simp, by simpa using h, h0⟩
      · rintro ⟨_, ha, h0⟩
        exact ⟨ha c (by simp), h0⟩
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, ha, _⟩
      apply h
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro d hd
      rw [ha d (by simp [hd]), ha c (by simp)]

/-- A value is reported exactly when the sheet is readable and has the column of the
report year, the micro-watershed has a row, and all its rows hold that non-negative
number. So no value is made up, taken from another year or from another
micro-watershed, or dependent on the order of the rows. -/
theorem read_value_iff {w : Workbook} {year : Option AgYear} {id : String} {q : Quantity}
    {x : Rat} :
    read w year id q = .value x ↔
      ∃ s y, w q.sheet = some s ∧ year = some y ∧ (q, y) ∈ s.columns ∧
        (∃ r ∈ s.rows, r.id = id) ∧
        (∀ r ∈ s.rows, r.id = id → r.cell q y = .number x) ∧ 0 ≤ x := by
  unfold read
  cases hs : w q.sheet with
  | none => simp
  | some s =>
    cases year with
    | none => simp
    | some y =>
      by_cases hc : (q, y) ∈ s.columns
      · simp only [List.contains_iff_mem, hc, if_true, agreed_value_iff, Sheet.cells]
        constructor
        · rintro ⟨hne, ha, h0⟩
          obtain ⟨c, hm⟩ := List.exists_mem_of_ne_nil _ hne
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hm ha
          obtain ⟨r, ⟨hr, hid⟩, _⟩ := hm
          exact ⟨s, y, rfl, rfl, hc, ⟨r, hr, hid⟩, fun r hr hid => ha _ ⟨r, ⟨hr, hid⟩, rfl⟩, h0⟩
        · rintro ⟨_, _, hs', hy', _, ⟨r, hr, hid⟩, ha, h0⟩
          cases hs'; cases hy'
          refine ⟨List.ne_nil_of_mem (a := r.cell q y) ?_, ?_, h0⟩
          · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨r, ⟨hr, hid⟩, rfl⟩
          · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
            rintro _ ⟨r, ⟨hr, hid⟩, rfl⟩
            exact ha r hr hid
      · simp [hc]

theorem read_nonneg {w : Workbook} {year : Option AgYear} {id : String} {q : Quantity} {x : Rat}
    (h : read w year id q = .value x) : 0 ≤ x := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := read_value_iff.1 h
  exact h

/-! ## Properties: cropped area -/

theorem Reading.add_value_iff {a b : Reading} {z : Rat} :
    a.add b = .value z ↔ ∃ x y, a = .value x ∧ b = .value y ∧ x + y = z := by
  cases a <;> cases b <;> simp [Reading.add]

theorem cropped_kharif_iff {v : CropClass → Reading} {z : Rat} :
    cropped v .kharif = .value z ↔ ∃ s d t, v .singleKharif = .value s ∧
      v .double = .value d ∧ v .triple = .value t ∧ z = s + d + t := by
  simp only [cropped, Reading.add_value_iff]
  constructor
  · rintro ⟨_, t, ⟨s, d, hs, hd, rfl⟩, ht, rfl⟩; exact ⟨s, d, t, hs, hd, ht, rfl⟩
  · rintro ⟨s, d, t, hs, hd, ht, rfl⟩; exact ⟨_, t, ⟨s, d, hs, hd, rfl⟩, ht, rfl⟩

theorem cropped_rabi_iff {v : CropClass → Reading} {z : Rat} :
    cropped v .rabi = .value z ↔ ∃ s d t, v .singleNonKharif = .value s ∧
      v .double = .value d ∧ v .triple = .value t ∧ z = s + d + t := by
  simp only [cropped, Reading.add_value_iff]
  constructor
  · rintro ⟨_, t, ⟨s, d, hs, hd, rfl⟩, ht, rfl⟩; exact ⟨s, d, t, hs, hd, ht, rfl⟩
  · rintro ⟨s, d, t, hs, hd, ht, rfl⟩; exact ⟨_, t, ⟨s, d, hs, hd, rfl⟩, ht, rfl⟩

/-- The three seasons together count single-cropped land once, double-cropped land
twice and triple-cropped land three times: the gross cropped area. -/
theorem cropped_total {v : CropClass → Reading} {sk sn d t k r z : Rat}
    (h1 : v .singleKharif = .value sk) (h2 : v .singleNonKharif = .value sn)
    (h3 : v .double = .value d) (h4 : v .triple = .value t)
    (hk : cropped v .kharif = .value k) (hr : cropped v .rabi = .value r)
    (hz : cropped v .zaid = .value z) :
    k + r + z = sk + sn + 2 * d + 3 * t := by
  simp only [cropped, h1, h2, h3, h4, Reading.add, Reading.value.injEq] at hk hr hz
  grind

/-- No season has less cropped area than zaid. -/
theorem cropped_zaid_le {w : Workbook} {year : Option AgYear} {id : String} {s : Season}
    {x z : Rat} (hx : figureAt w year id s .cropping = .value x)
    (hz : figureAt w year id .zaid .cropping = .value z) : z ≤ x := by
  simp only [figureAt] at hx hz
  cases s with
  | kharif =>
    obtain ⟨a, d, t, ha, hd, ht, rfl⟩ := cropped_kharif_iff.1 hx
    have := read_nonneg ha; have := read_nonneg hd
    simp only [cropped, ht, Reading.value.injEq] at hz
    grind
  | rabi =>
    obtain ⟨a, d, t, ha, hd, ht, rfl⟩ := cropped_rabi_iff.1 hx
    have := read_nonneg ha; have := read_nonneg hd
    simp only [cropped, ht, Reading.value.injEq] at hz
    grind
  | zaid =>
    rw [hx, Reading.value.injEq] at hz
    grind

/-! ## Properties: all figures -/

theorem figure_nonneg {w : Workbook} {year : Option AgYear} {id : String} {s : Season}
    {c : Column} {x : Rat} (h : figureAt w year id s c = .value x) : 0 ≤ x := by
  cases c with
  | cropping =>
    simp only [figureAt] at h
    cases s with
    | kharif =>
      obtain ⟨a, d, t, ha, hd, ht, rfl⟩ := cropped_kharif_iff.1 h
      have := read_nonneg ha; have := read_nonneg hd; have := read_nonneg ht
      grind
    | rabi =>
      obtain ⟨a, d, t, ha, hd, ht, rfl⟩ := cropped_rabi_iff.1 h
      have := read_nonneg ha; have := read_nonneg hd; have := read_nonneg ht
      grind
    | zaid => exact read_nonneg h
  | water => exact read_nonneg h
  | rain => exact read_nonneg h
  | et => exact read_nonneg h
  | runoff => exact read_nonneg h

def Column.sheet : Column → SheetName
  | .cropping => .cropping
  | .water => .surfaceWater
  | .rain | .et | .runoff => .hydrology

/-- For a given year, a figure depends only on its own sheet, so a fault in one sheet
does not change the figures of the others. -/
theorem figureAt_congr {w w' : Workbook} {c : Column} (h : w c.sheet = w' c.sheet)
    (year : Option AgYear) (id : String) (s : Season) :
    figureAt w year id s c = figureAt w' year id s c := by
  cases c <;> simp only [Column.sheet] at h <;> cases s <;>
    simp [figureAt, cropped, read, Quantity.sheet, h]

/-- Every figure of an unreadable sheet is shown as a dash. -/
theorem unreadable_dash {w : Workbook} {c : Column} (h : w c.sheet = none)
    (l : AgYear) (id : String) (s : Season) : (report w l id).table s c = .dash := by
  cases c <;> simp only [Column.sheet] at h <;> cases s <;>
    simp [report, Report.table, figureAt, cropped, read, Quantity.sheet, h, Reading.add,
      Reading.toShown]

/-! ## Properties: rounding and showing -/

/-- Rounding moves a figure by at most half a hundredth. -/
theorem hundredths_error (x : Rat) :
    x * 100 - 1 / 2 < hundredths x ∧ (hundredths x : Rat) ≤ x * 100 + 1 / 2 := by
  have h1 := Rat.floor_le (x * 100 + 1 / 2)
  have h2 := Rat.lt_floor_add_one (x * 100 + 1 / 2)
  unfold hundredths
  constructor
  · grind
  · exact h1

theorem hundredths_mono {x y : Rat} (h : x ≤ y) : hundredths x ≤ hundredths y := by
  unfold hundredths
  apply Rat.floor_monotone
  grind

theorem hundredths_nonneg {x : Rat} (h : 0 ≤ x) : 0 ≤ hundredths x := by
  have := hundredths_mono h
  have h0 : hundredths 0 = 0 := by decide +kernel
  omega

/-- A dash means that there is no value, and nothing else. -/
theorem table_dash_iff (r : Report) (s : Season) (c : Column) :
    r.table s c = .dash ↔ ∃ why, r.exact s c = .missing why := by
  unfold Report.table
  cases r.exact s c <;> simp [Reading.toShown]

/-- A number in the table is the rounded value of the exact figure. -/
theorem table_number {w : Workbook} {l : AgYear} {id : String} {s : Season} {c : Column}
    {n : Nat} (h : (report w l id).table s c = .number n) :
    ∃ x, (report w l id).exact s c = .value x ∧ 0 ≤ x ∧ hundredths x = n := by
  unfold Report.table at h
  cases hx : (report w l id).exact s c with
  | missing r => simp [hx, Reading.toShown] at h
  | value x =>
    have h0 : 0 ≤ x := figure_nonneg hx
    have := hundredths_nonneg h0
    simp only [hx, Reading.toShown, Shown.number.injEq] at h
    exact ⟨x, rfl, h0, by omega⟩

/-- The text of a number is never the text of a dash. -/
theorem render_number_ne_dash (n : Nat) : (Shown.number n).render ≠ Shown.dash.render := by
  intro h
  have h' := congrArg (fun t => '.' ∈ t.toList) h
  simp [Shown.render] at h'

/-! ## The worked example -/

namespace Example

def values : Quantity → Cell
  | .crop .singleKharif => .number 40.256
  | .crop .singleNonKharif => .number 12.5
  | .crop .double => .number 30.11
  | .crop .triple => .number 5.4
  | .water .kharif => .number 3.218
  | .water .rabi => .number 1.5
  | .water .zaid => .empty
  | .rain .kharif => .number 812.347
  | .rain .rabi => .number 46.2
  | .rain .zaid => .number 0
  -- The description gives no ET or runoff values.
  | .et _ | .runoff _ => .empty

def sheet : Sheet where
  columns := Quantity.all.flatMap fun q => [(q, 2023), (q, 2024)]
  rows := [⟨"other", fun _ _ => .number 1⟩,
    ⟨"mws", fun q y => if y = 2024 then values q else .number 7⟩]

def book : Workbook := fun _ => some sheet

/-- The rows kharif, rabi, zaid of one column, as text. -/
def column (w : Workbook) (id : String) (c : Column) : List String :=
  Season.all.map fun s => ((report w (lastEndedYear 2025 12) id).table s c).render

#guard (report book (lastEndedYear 2025 12) "mws").year.map yearLabel = some "2024-2025"
#guard column book "mws" .cropping = ["75.77", "48.01", "5.4"]
#guard column book "mws" .water = ["3.22", "1.5", "-"]
#guard column book "mws" .rain = ["812.35", "46.2", "0.0"]
#guard column book "mws" .et = ["-", "-", "-"]
#guard (report book 2024 "mws").waterNested

-- The rounded cropping figures, checked by the kernel.
example : hundredths (40.256 + 30.11 + 5.4) = 7577 ∧ hundredths (12.5 + 30.11 + 5.4) = 4801 ∧
    hundredths 5.4 = 540 := by decide +kernel

/-! Cases where the specification differs from the description. -/

-- 2024-2025 is not used before July 2025.
#guard (report book (lastEndedYear 2025 6) "mws").year = some 2023

-- An unknown micro-watershed has no figures, rather than zeros.
#guard column book "unknown" .cropping = ["-", "-", "-"]

-- A sheet without the latest year moves the whole table to the common year.
def lagging : Workbook
  | .cropping => some { sheet with columns := sheet.columns.filter (·.2 = 2023) }
  | n => book n
#guard (report lagging 2024 "mws").year = some 2023
#guard column lagging "mws" .rain = ["7.0", "7.0", "7.0"]

-- An unreadable sheet affects only its own columns.
def noHydrology : Workbook
  | .hydrology => none
  | n => book n
#guard column noHydrology "mws" .rain = ["-", "-", "-"]
#guard column noHydrology "mws" .cropping = ["75.77", "48.01", "5.4"]

-- One empty cropping class leaves only the seasons that use it without a figure, a
-- measured zero is shown as zero, and a negative value is not a figure.
def edited (f : Quantity → Option Cell) : Workbook := fun _ => some
  { sheet with rows := [⟨"mws", fun q _ => (f q).getD (values q)⟩] }
#guard column (edited fun q => if q = .crop .singleKharif then some .empty else none)
  "mws" .cropping = ["-", "48.01", "5.4"]
#guard column (edited fun q => if q = .water .zaid then some (.number 0) else none)
  "mws" .water = ["3.22", "1.5", "0.0"]
#guard column (edited fun q => if q = .rain .rabi then some (.number (-9999)) else none)
  "mws" .rain = ["812.35", "-", "0.0"]

-- Rows that repeat a value are harmless; rows that disagree give no figure.
def twice (second : Cell) : Workbook := fun _ => some
  { sheet with rows := [⟨"mws", fun q _ => values q⟩,
      ⟨"mws", fun q _ => if q = .water .rabi then second else values q⟩] }
#guard column (twice (.number 1.5)) "mws" .water = ["3.22", "1.5", "-"]
#guard column (twice (.number 2)) "mws" .water = ["3.22", "-", "-"]

end Example

end Calc
