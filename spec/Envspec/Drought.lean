import Envspec.Time
import Envspec.Classes
import Envspec.Runs

/-! # Weekly drought classes

CoRE Stack's reading of the Manual for Drought Management, updated to December
2020, as its local code documents it. `Envspec.DroughtManual` has the printed
rules and proves where this reading differs. The index of a series is the week number. Percentages run from 0
to 100. The rainfall index (SPI) and the three indicators are inputs. -/

namespace Envspec.Drought

/-- Four weeks from the start week. -/
def fourWeeks : Window := ⟨0, 3⟩

/-- Start weeks of the windows that contain a week. -/
def containing : Window := ⟨-3, 0⟩

/-! ## Rainfall trigger -/

/-- Less than half the normal rain. A week with missing rain is not dry. -/
def dry (rain normal : Series) (w : Int) : Bool :=
  match rain w, normal w with
  | some r, some n => decide (r < n / 2)
  | _, _ => false

/-- Percent above normal, missing without a positive normal. -/
def deviation (rain normal : Series) (w : Int) : Reading := do
  let r ← windowTotal fourWeeks rain w
  let n ← windowTotal fourWeeks normal w
  if 0 < n then some ((r - n) / n * 100) else none

/-- Four dry weeks, rain 60% or more below normal, or SPI under -1.5. -/
def trigger (rain normal spi : Series) (w : Int) : Bool :=
  (fourWeeks.days w).all (dry rain normal)
    || levelOr 0 [.upTo (-60)] (deviation rain normal w) == 1
    || levelOr 0 [.under (-3/2)] (spi w) == 1

/-! ## Indicators

   0 is normal, 1 moderate, 2 severe. A missing indicator counts as normal. -/

def vciCuts : List Cut := [.under 40, .under 60]
def maiCuts : List Cut := [.upTo 50, .upTo 75]
def sownCuts : List Cut := [.upTo 75, .under 85]

/-- 0 none, 1 mild, 2 moderate, 3 severe. The manual has no mild class: this is
    CoRE Stack's name for a trigger without a moderate drought. Severe needs two severe indicators
    and the third at least moderate. Moderate needs two at least moderate. -/
def classOf (triggered : Bool) (a b c : Nat) : Nat :=
  let severe := [a, b, c].countP (2 ≤ ·)
  let affected := [a, b, c].countP (1 ≤ ·)
  if !triggered then 0
  else if 2 ≤ severe ∧ affected = 3 then 3
  else if 2 ≤ affected then 2
  else 1

theorem countP3 (p : Nat → Bool) (a b c : Nat) :
    [a, b, c].countP p = (p a).toNat + (p b).toNat + (p c).toNat := by
  cases h : p a <;> cases i : p b <;> cases j : p c <;> simp [h, i, j]

/-- Worse indicators never give a milder class. -/
theorem classOf_mono (t : Bool) {a b c a' b' c' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : classOf t a b c ≤ classOf t a' b' c' := by
  cases t
  · simp [classOf]
  · simp only [classOf, countP3, Bool.not_true, Bool.false_eq_true, if_false]
    have m : ∀ {k x y : Nat}, x ≤ y → (decide (k ≤ x)).toNat ≤ (decide (k ≤ y)).toNat := by
      intro k x y h
      by_cases p : k ≤ x
      · simp [p, Nat.le_trans p h]
      · simp [p]
    have b1 : ∀ x : Bool, x.toNat ≤ 1 := Bool.toNat_le
    have a1 := m (k := 1) ha; have a2 := m (k := 2) ha
    have b1' := m (k := 1) hb; have b2 := m (k := 2) hb
    have c1 := m (k := 1) hc; have c2 := m (k := 2) hc
    have u1 := b1 (decide (1 ≤ a')); have u2 := b1 (decide (1 ≤ b')); have u3 := b1 (decide (1 ≤ c'))
    repeat' split
    all_goals omega

/-- Counting a missing indicator as normal can only make the class milder than
    it would be with the value. -/
theorem missing_is_milder (t : Bool) (cuts : List Cut) (v : Rat) (b c : Nat) :
    classOf t (levelOr 0 cuts none) b c ≤ classOf t (levelOr 0 cuts (some v)) b c :=
  classOf_mono t (Nat.zero_le _) (Nat.le_refl b) (Nat.le_refl c)

/-! ## The season -/

structure Inputs where
  onset : Option Int
  rain : Series
  normal : Series
  spi : Series
  vci : Series
  mai : Series
  sown : Reading

/-- The class of the window that starts in week `w`, 0 before the onset. -/
def windowClass (x : Inputs) (w : Int) : Nat :=
  match x.onset with
  | none => 0
  | some o =>
    classOf (decide (o ≤ w) && trigger x.rain x.normal x.spi w)
      (levelOr 0 vciCuts (x.vci w)) (levelOr 0 maiCuts (x.mai w)) (levelOr 0 sownCuts x.sown)

/-- The worst class of the windows that contain the week and start in the
    weeks `first` to `last`. -/
def label (x : Inputs) (first last w : Int) : Nat :=
  ((containing.days w).map fun s => if first ≤ s ∧ s ≤ last then windowClass x s else 0).foldl max 0

theorem le_foldl_max (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih => exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))

theorem mem_le_foldl_max (xs : List Nat) (a x : Nat) (h : x ∈ xs) : x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a x) (le_foldl_max ys _)
    · exact ih _ h

/-- A week is labelled at least as badly as every window that contains it. -/
theorem windowClass_le_label (x : Inputs) (first last s w : Int)
    (h1 : first ≤ s) (h2 : s ≤ last) (h : w ∈ fourWeeks.days s) :
    windowClass x s ≤ label x first last w := by
  rw [Window.mem_days] at h
  simp only [fourWeeks] at h
  apply mem_le_foldl_max
  rw [List.mem_map]
  refine ⟨s, ?_, by rw [if_pos ⟨h1, h2⟩]⟩
  rw [Window.mem_days]; simp only [containing]; omega

/-- Longest run of dry weeks from the onset on, 0 when shorter than four. -/
def longestDrySpell (x : Inputs) (weeks : List Int) : Nat :=
  match x.onset with
  | none => 0
  | some o =>
    let n := longestRun (weeks.map fun w => decide (o ≤ w) && dry x.rain x.normal w)
    if 4 ≤ n then n else 0

/-! ## The Earth Engine rule, as read from its source -/

/-- Severe needs three severe indicators. Moderate counts the indicators that
    are exactly moderate. -/
def classGEE (triggered : Bool) (a b c : Nat) : Nat :=
  if !triggered then 0
  else if [a, b, c].countP (· = 2) = 3 then 3
  else if 2 ≤ [a, b, c].countP (· = 1) then 2
  else 1

/-- Two indicators get worse and the class drops from moderate to mild. -/
theorem classGEE_not_mono : classGEE true 1 1 1 = 2 ∧ classGEE true 2 2 1 = 1 := by decide

/-- It is never worse than the definition, for the same indicator levels. -/
theorem classGEE_le : ∀ t : Bool, ∀ a b c : Fin 3,
    classGEE t a b c ≤ classOf t a b c := by decide

/-- Rounding to a whole percent before the comparison changes the class. -/
theorem rounding_changes_class : level vciCuts (396/10) = 2 ∧ level vciCuts 40 = 1 := by
  decide +kernel

end Envspec.Drought

#print axioms Envspec.hasRun_iff
#print axioms Envspec.level_antitone
#print axioms Envspec.Drought.classOf_mono
#print axioms Envspec.Drought.missing_is_milder
#print axioms Envspec.Drought.windowClass_le_label
#print axioms Envspec.Drought.classGEE_not_mono
