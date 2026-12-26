import Envspec.Area
import Envspec.Time

/-! # Surface water by season

Each pixel of a water body has a land cover class for every year. Class 2 is
water in kharif (July to October), 3 is water until rabi (November to
February) and 4 is water until zaid (March to June). A pixel that holds water
until a later season counts in the earlier ones too. -/

namespace Envspec.Water

inductive Season | kharif | rabi | zaid
deriving DecidableEq, Repr

/-- The lowest class that counts as water in the season. -/
def Season.first : Season → Nat | kharif => 2 | rabi => 3 | zaid => 4

def wetIn (s : Season) (cls : Nat) : Bool := s.first ≤ cls && cls ≤ 4

/-- Water in some season of the year. -/
def wet (cls : Nat) : Bool := 2 ≤ cls && cls ≤ 4

abbrev Body := List (Pixel (List Nat))

def seasonArea (s : Season) (y : Nat) (b : Body) : Rat := areaOf (inYear (wetIn s) y) b
def yearArea (y : Nat) (b : Body) : Rat := areaOf (inYear wet y) b

/-- The land that held water in at least one of the first `n` years. -/
def extent (n : Nat) (b : Body) : Rat := areaOf (inAny wet n) b

/-- The part of the extent that holds water in the season. -/
def seasonShare (s : Season) (n y : Nat) (b : Body) : Option Rat := share (seasonArea s y b) (extent n b)

/-- The mean over the years with water of the season's part of that year's water. -/
def meanShareOfYear (s : Season) (n : Nat) (b : Body) : Option (Rat × Nat) :=
  meanPresent ((List.range n).map fun y => share (seasonArea s y b) (yearArea y b))

theorem inYear_mono (p q : α → Bool) (h : ∀ a, p a = true → q a = true) (y : Nat) (l : List α)
    (hp : inYear p y l = true) : inYear q y l = true := by
  unfold inYear at *
  cases hg : l[y]? with
  | none => rw [hg] at hp; exact hp
  | some a => rw [hg] at hp; exact h a hp

theorem seasons_nested (y : Nat) (b : Body) (h : Valid b) :
    seasonArea .zaid y b ≤ seasonArea .rabi y b ∧ seasonArea .rabi y b ≤ seasonArea .kharif y b := by
  constructor <;> refine areaOf_mono _ _ b h fun l => inYear_mono _ _ ?_ y l <;>
    (intro a; simp only [wetIn, Bool.and_eq_true, decide_eq_true_eq]; unfold Season.first; dsimp only; omega)

theorem seasonArea_le_extent (s : Season) (n y : Nat) (hy : y < n) (b : Body) (h : Valid b) :
    seasonArea s y b ≤ extent n b := by
  refine areaOf_mono _ _ b h fun l hl => inAny_of_inYear wet n y hy l ?_
  refine inYear_mono _ _ ?_ y l hl
  intro a; unfold wetIn wet Season.first; cases s <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;> omega

/-- A share is between 0 and 1 when the extent covers the year. -/
theorem seasonShare_bounds (s : Season) (n y : Nat) (hy : y < n) (b : Body) (h : Valid b) (q : Rat)
    (hq : seasonShare s n y b = some q) : 0 ≤ q ∧ q ≤ 1 :=
  share_bounds _ _ q (areaOf_nonneg _ b h) (seasonArea_le_extent s n y hy b h) hq

/-- The season's area is its share of the extent. Multiplying the share by the
    area of one year instead is a different quantity. -/
theorem extent_mul_share (s : Season) (n y : Nat) (b : Body) (q : Rat)
    (hq : seasonShare s n y b = some q) : extent n b * q = seasonArea s y b := share_mul _ _ q hq

/-- Every class that counts as water counts in kharif. -/
theorem kharif_is_all_water (y : Nat) (b : Body) : seasonArea .kharif y b = yearArea y b := rfl

/-- So kharif's part of a year's water is always the whole of it, or missing. -/
theorem kharif_share_of_year (y : Nat) (b : Body) (q : Rat)
    (h : share (seasonArea .kharif y b) (yearArea y b) = some q) : q = 1 := by
  rw [kharif_is_all_water] at h
  unfold share at h; split at h
  · simp at h
  · rename_i h0; simp only [Option.some.injEq] at h; rw [← h, Rat.div_def, Rat.mul_inv_cancel _ h0]

/-- An extent that leaves out the last year can miss a whole water body. -/
theorem short_extent_misses_body :
    ∃ b : Body, Valid b ∧ yearArea 1 b = 1 ∧ extent 1 b = 0 ∧ extent 2 b = 1 :=
  ⟨[⟨1, [6, 2]⟩], by intro x hx; simp at hx; subst hx; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The class of a pixel from its months

Month 0 is July. -/

def Season.months : Season → Window | kharif => ⟨0, 3⟩ | rabi => ⟨4, 7⟩ | zaid => ⟨8, 11⟩

/-- How many of the four months must be wet. -/
def Season.need : Season → Nat | kharif => 3 | rabi => 2 | zaid => 2

/-- Enough wet months. A month that was not seen counts as dry. -/
def enough (s : Season) (month : Int → Option Bool) : Bool :=
  s.need ≤ ((s.months.days 0).map month).countP (· == some true)

/-- The class CoRE Stack gives: the latest season with enough wet months. -/
def classOf (month : Int → Option Bool) : Nat :=
  if enough .zaid month then 4 else if enough .rabi month then 3 else if enough .kharif month then 2 else 0

theorem countP_mono (l : List Int) (m m' : Int → Option Bool)
    (h : ∀ d, m d = some true → m' d = some true) :
    (l.map m).countP (· == some true) ≤ (l.map m').countP (· == some true) := by
  rw [List.countP_map, List.countP_map]
  apply List.countP_mono_left
  intro x _ hx; simp only [Function.comp, beq_iff_eq] at *; exact h x hx

/-- Months that were not seen can only take water away. -/
theorem unseen_months_only_lower (m m' : Int → Option Bool) (h : ∀ d, m d = some true → m' d = some true) :
    classOf m ≤ classOf m' := by
  have e : ∀ s, enough s m = true → enough s m' = true := by
    intro s hs; simp only [enough, decide_eq_true_eq] at *
    exact Nat.le_trans hs (countP_mono _ _ _ h)
  have k := e .kharif; have r := e .rabi; have z := e .zaid
  unfold classOf
  cases hz : enough .zaid m <;> cases hr : enough .rabi m <;> cases hk : enough .kharif m <;>
    simp_all <;> split <;> (try split) <;> (try split) <;> omega

/-- The class assumes that water in a late season was there all year: a pixel
    wet only from March to June counts as kharif and rabi water. -/
theorem late_water_counts_early :
    ∃ m, enough .kharif m = false ∧ enough .rabi m = false ∧
      wetIn .kharif (classOf m) = true ∧ wetIn .rabi (classOf m) = true :=
  ⟨fun d => some (decide (8 ≤ d)), by decide, by decide, by decide, by decide⟩

#print axioms seasons_nested
#print axioms seasonShare_bounds
#print axioms extent_mul_share
#print axioms kharif_share_of_year
#print axioms short_extent_misses_body
#print axioms unseen_months_only_lower
#print axioms late_water_counts_early

end Envspec.Water
