import Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! What is proved about ../bounds_spec.ml and ../line_plain.ml, word for word. This file knows Mathlib and Defs.lean, and no file of the proofs, so nothing in those can change how it
is read. Nothing is opened, and each name is in full. `Pet.Vox` are the definitions that translate.py has written in Defs.lean. The first part is section 3 of the rule over the real
numbers, for the grid `modis`. -/

/-! ### The rule -/
noncomputable def Asked.longitude (p : Pet.Vox.Site) : ℝ := (p.x : ℝ) / (p.under : ℝ)
noncomputable def Asked.latitude (p : Pet.Vox.Site) : ℝ := (p.y : ℝ) / (p.under : ℝ)
/-- C and L of the rule. -/
noncomputable def Asked.column (p : Pet.Vox.Site) : ℝ := 240 * (180 + Asked.longitude p * Real.cos (Asked.latitude p * (Real.pi / 180))) - 1 / 2
noncomputable def Asked.row (p : Pet.Vox.Site) : ℝ := 240 * (90 - Asked.latitude p) - 1 / 2
/-- A place that is not refused. -/
def Asked.good (p : Pet.Vox.Site) : Prop :=
  1 ≤ p.under ∧ -180 ≤ Asked.longitude p ∧ Asked.longitude p ≤ 180 ∧ -60 ≤ Asked.latitude p ∧ Asked.latitude p ≤ 60
/-- The places whose column is a fraction. -/
def Asked.exact (p : Pet.Vox.Site) : Prop := Asked.longitude p = 0 ∨ Asked.latitude p = 0 ∨ Asked.latitude p = 60 ∨ Asked.latitude p = -60

/-- The four cells of an image: the weight of each, and its number when it has a valid one. `right` and `down` are the rests of the column and of the row. -/
def Asked.cells (right down : ℝ) (s : Pet.Vox.Share) : List (ℝ × Option ℤ) :=
  [((1 - right) * down, s.lower_left), (right * down, s.lower_right), ((1 - right) * (1 - down), s.upper_left), (right * (1 - down), s.upper_right)]
/-- The sum of the weights of the cells with a number, and the sum of weight times number. -/
noncomputable def Asked.weight (l : List (ℝ × Option ℤ)) : ℝ := (l.map fun c => match c.2 with | none => 0 | some _ => c.1).sum
noncomputable def Asked.drawn (l : List (ℝ × Option ℤ)) : ℝ := (l.map fun c => match c.2 with | none => 0 | some v => c.1 * (v : ℝ)).sum
/-- Each cell with a weight has a number. -/
def Asked.complete (l : List (ℝ × Option ℤ)) : Prop := ∀ c ∈ l, c.1 ≠ 0 → c.2 ≠ none
/-- Whether an image has a value: with `leave` one number is enough, and else no cell with a weight may lack one. -/
def Asked.has_value (leave : Bool) (l : List (ℝ × Option ℤ)) : Prop := Asked.weight l ≠ 0 ∧ (leave = true ∨ Asked.complete l)
/-- The sum of value times days over span, over the images with a value. `right` says for each image which place it is taken at. -/
noncomputable def Asked.total (leave : Bool) (right : Pet.Vox.Share → ℝ) (down : ℝ) (l : List Pet.Vox.Share) : ℝ :=
  (l.map fun s => @ite ℝ (Asked.has_value leave (Asked.cells (right s) down s)) (Classical.propDecidable _)
    (Asked.drawn (Asked.cells (right s) down s) / Asked.weight (Asked.cells (right s) down s) * (s.days : ℝ) / (s.span : ℝ)) 0).sum
/-- The figure: this sum over `over`, times the scale, nearest with a half up. -/
noncomputable def Asked.figure (leave : Bool) (right : Pet.Vox.Share → ℝ) (down : ℝ) (l : List Pet.Vox.Share) (over a b : ℤ) : ℤ :=
  ⌊Asked.total leave right down l / (over : ℝ) * (a : ℝ) / (b : ℝ) + 1 / 2⌋
/-- What the images, the days and the scale of a question are like. -/
def Asked.sound (l : List Pet.Vox.Share) (over a b : ℤ) : Prop := (∀ s ∈ l, 0 ≤ s.days ∧ 1 ≤ s.span) ∧ 1 ≤ over ∧ 1 ≤ a ∧ 1 ≤ b

/-! ### The statements -/
/-- The bounds of the cosine are bounds, and at most 10^-35 apart. -/
def Asked.cosine_between : Prop := ∀ p : Pet.Vox.Site, Asked.good p →
  (Pet.Vox.cosine_low p.y p.under : ℝ) / 10 ^ 60 ≤ Real.cos (Asked.latitude p * (Real.pi / 180)) ∧ Real.cos (Asked.latitude p * (Real.pi / 180)) ≤ (Pet.Vox.cosine_high p.y p.under : ℝ) / 10 ^ 60 ∧
  ((Pet.Vox.cosine_high p.y p.under : ℝ) - (Pet.Vox.cosine_low p.y p.under : ℝ)) / 10 ^ 60 ≤ 1 / 10 ^ 35
/-- So are those of the column, at most 10^-30 apart, and where the column is a fraction both are the column. -/
def Asked.column_between : Prop := ∀ p : Pet.Vox.Site, Asked.good p → 0 < Pet.Vox.column_whole p ∧
  (Pet.Vox.column_low p : ℝ) / (Pet.Vox.column_whole p : ℝ) ≤ Asked.column p ∧ Asked.column p ≤ (Pet.Vox.column_high p : ℝ) / (Pet.Vox.column_whole p : ℝ) ∧
  ((Pet.Vox.column_high p : ℝ) - (Pet.Vox.column_low p : ℝ)) / (Pet.Vox.column_whole p : ℝ) ≤ 1 / 10 ^ 30 ∧ (Asked.exact p → Pet.Vox.column_low p = Pet.Vox.column_high p)
/-- The row and its rest are exact. -/
def Asked.row_right : Prop := ∀ p : Pet.Vox.Site, Asked.good p → Pet.Vox.upper_row p = ⌊Asked.row p⌋ ∧ (Pet.Vox.down_part p : ℝ) / (Pet.Vox.row_whole p : ℝ) = Int.fract (Asked.row p)
/-- A decided column is that of the real place. -/
def Asked.column_right : Prop := ∀ p : Pet.Vox.Site, Asked.good p → Pet.Vox.is_open p = false → Pet.Vox.left_column p = ⌊Asked.column p⌋
/-- When it is not decided, the column is no fraction, and a whole number lies within 10^-30 of it. -/
def Asked.column_open : Prop := ∀ p : Pet.Vox.Site, Asked.good p → Pet.Vox.is_open p = true → ¬ Asked.exact p ∧ ∃ m : ℤ, |Asked.column p - (m : ℝ)| ≤ 1 / 10 ^ 30
/-- But at these places the column is no fraction, and so no whole number. -/
def Asked.no_fraction : Prop := ∀ p : Pet.Vox.Site, Asked.good p → ¬ Asked.exact p → ∀ q : ℚ, Asked.column p ≠ (q : ℝ)
/-- So for each place there is a distance such that bounds that are closer decide the column. -/
def Asked.closer_column : Prop := ∀ p : Pet.Vox.Site, Asked.good p → ¬ Asked.exact p → ∃ d : ℝ, 0 < d ∧
  ∀ low high : ℝ, low ≤ Asked.column p → Asked.column p ≤ high → high - low < d → (⌊Asked.column p⌋ : ℝ) < low ∧ high < (⌊Asked.column p⌋ : ℝ) + 1
/-- With a decided column the program asks for the cells that count: the right ones exactly when the real pixel is off the column of the left centres, and the lower ones when it is off the row of the
upper centres. The definition in Vox and its second statement ask whether `right_high` and `down_part` are 0. -/
def Asked.cells_counted : Prop := ∀ p : Pet.Vox.Site, Asked.good p → Pet.Vox.is_open p = false →
  (Pet.Vox.right_high p ≠ 0 ↔ Int.fract (Asked.column p) ≠ 0) ∧ (Pet.Vox.down_part p ≠ 0 ↔ Int.fract (Asked.row p) ≠ 0)
/-- Which images have a value is the same for both bounds and for the real place. -/
def Asked.value_right : Prop := ∀ (p : Pet.Vox.Site) (leave : Bool) (s : Pet.Vox.Share), Asked.good p → Pet.Vox.is_open p = false →
  (Pet.Vox.has_value leave (Pet.Vox.low_way p) s = true ↔ Asked.has_value leave (Asked.cells (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) s)) ∧
  (Pet.Vox.has_value leave (Pet.Vox.high_way p) s = true ↔ Asked.has_value leave (Asked.cells (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) s))
/-- A figure that is right by ../line_plain.ml is the figure of the real place. -/
def Asked.figure_right : Prop := ∀ (p : Pet.Vox.Site) (leave : Bool) (l : List Pet.Vox.Share) (over a b g : ℤ), Asked.good p → Pet.Vox.is_open p = false → Asked.sound l over a b →
  Pet.Vox.gives_both leave (Pet.Vox.low_way p) (Pet.Vox.high_way p) l over a b g = true →
  g = Asked.figure leave (fun _ => Int.fract (Asked.column p)) (Int.fract (Asked.row p)) l over a b
/-- When the two sums have two figures, the column is no fraction, and two choices of columns within 10^-30 of it have different figures. In each choice all images with all their cells
have one column, and an image with a gap can have its own. -/
def Asked.figure_open : Prop := ∀ (p : Pet.Vox.Site) (leave : Bool) (l : List Pet.Vox.Share) (over a b : ℤ), Asked.good p → Pet.Vox.is_open p = false → Asked.sound l over a b →
  Pet.Vox.is_split leave (Pet.Vox.low_way p) (Pet.Vox.high_way p) l over a b = true →
  ¬ Asked.exact p ∧ ∃ f g : Pet.Vox.Share → ℝ,
    (∀ h ∈ [f, g], (∀ s, 0 ≤ h s ∧ h s < 1 ∧ |(⌊Asked.column p⌋ : ℝ) + h s - Asked.column p| ≤ 1 / 10 ^ 30) ∧
      ∃ t : ℝ, ∀ s, Asked.complete (Asked.cells (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) s) → h s = t) ∧
    Asked.figure leave f (Int.fract (Asked.row p)) l over a b ≠ Asked.figure leave g (Int.fract (Asked.row p)) l over a b
/-- With no missing cell there is a distance such that all bounds that are closer to the real place decide the figure, whatever the images are. -/
def Asked.closer_figure : Prop := ∀ (p : Pet.Vox.Site) (leave : Bool) (l : List Pet.Vox.Share) (over a b : ℤ), Asked.good p → ¬ Asked.exact p → Asked.sound l over a b →
  (∀ s ∈ l, Asked.complete (Asked.cells (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) s)) → ∃ d : ℝ, 0 < d ∧ ∀ low high : Pet.Vox.Way,
    (∀ w ∈ [low, high], 0 < w.whole ∧ 0 < w.tall ∧ (w.down : ℝ) / (w.tall : ℝ) = Int.fract (Asked.row p) ∧ |(w.right : ℝ) / (w.whole : ℝ) - Int.fract (Asked.column p)| < d) →
    Pet.Vox.is_split leave low high l over a b = false
/-- With a missing cell there need not be one. For this place, at longitude 1/120 and latitude 45, and these two images of 8 days, the second with a missing cell, the two sums have two figures for
all bounds that are fractions. -/
def Asked.gap_open : Prop := ∃ (p : Pet.Vox.Site) (l : List Pet.Vox.Share), Asked.good p ∧ ¬ Asked.exact p ∧ Asked.sound l 1 1 2 ∧ Asked.longitude p = 1 / 120 ∧ Asked.latitude p = 45 ∧ l.length = 2 ∧ ∀ low high : Pet.Vox.Way,
  (∀ w ∈ [low, high], 0 < w.right ∧ w.right < w.whole ∧ 0 < w.tall ∧ (w.down : ℝ) / (w.tall : ℝ) = Int.fract (Asked.row p)) →
  (low.right : ℝ) / (low.whole : ℝ) ≤ Int.fract (Asked.column p) → Int.fract (Asked.column p) ≤ (high.right : ℝ) / (high.whole : ℝ) → Pet.Vox.is_split true low high l 1 1 2 = true
