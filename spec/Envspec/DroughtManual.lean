import Envspec.Drought

/-! # The drought rules as the manual prints them

Manual for Drought Management, updated to December 2020, Department of
Agriculture, Cooperation and Farmers Welfare, Government of India. Page
numbers are the printed ones. The edition of December 2016 has a section of its
own near the end.

This file states the rules as printed, faults included, and proves how
`Envspec.Drought` differs from them. The manual knows three classes:
normal, moderate and severe. They have the numbers 0, 2 and 3 here, as in
`Envspec.Drought`. -/

namespace Envspec.DroughtManual

open Envspec.Drought

/-! ## Tables of ranges

A row gives the lowest and highest value of a range, both included, and the
level: 0 normal, 1 moderate, 2 severe. -/

structure Row where
  low : Rat
  high : Rat
  level : Nat

/-- The levels that a table gives to a value: none in a gap, two in an overlap. -/
def levels (table : List Row) (x : Rat) : List Nat :=
  (table.filter fun r => decide (r.low ≤ x) && decide (x ≤ r.high)).map (·.level)

/-- Table 3.4, page 35. -/
def table34 : List Row := [⟨60, 100, 0⟩, ⟨40, 60, 1⟩, ⟨0, 40, 2⟩]

/-- Table 3.7, page 39. Table 3.6, for PASM, has the same numbers. -/
def table37 : List Row := [⟨76, 100, 0⟩, ⟨51, 75, 1⟩, ⟨0, 50, 2⟩]

/-- The two shared ends of table 3.4 have two levels each. -/
theorem table34_overlaps : levels table34 40 = [1, 2] ∧ levels table34 60 = [0, 1] := by
  decide +kernel

/-- Everywhere else on the scale the table gives one level, that of `vciCuts`. -/
theorem table34_level (x : Rat) (h0 : 0 ≤ x) (h1 : x ≤ 100) (h40 : x ≠ 40) (h60 : x ≠ 60) :
    levels table34 x = [level vciCuts x] := by
  simp only [levels, table34, level, vciCuts, Cut.under, Cut.holds, List.filter, List.countP,
    List.countP.go]
  grind

/-- At the shared ends `vciCuts` takes the milder of the two levels. -/
theorem table34_ends : level vciCuts 40 = 1 ∧ level vciCuts 60 = 0 := by decide +kernel

/-- Between 50 and 51 and between 75 and 76 table 3.7 gives no level. -/
theorem table37_gaps (x : Rat) (h : (50 < x ∧ x < 51) ∨ (75 < x ∧ x < 76)) :
    levels table37 x = [] := by
  simp only [levels, table37, List.filter]
  grind

/-- Everywhere else on the scale it gives one level, that of `maiCuts`. -/
theorem table37_level (x : Rat) (h0 : 0 ≤ x) (h1 : x ≤ 100)
    (h : ¬((50 < x ∧ x < 51) ∨ (75 < x ∧ x < 76))) :
    levels table37 x = [level maiCuts x] := by
  simp only [levels, table37, level, maiCuts, Cut.upTo, Cut.holds, List.filter, List.countP,
    List.countP.go]
  grind

/-- In the gaps `maiCuts` takes the milder of the levels on the two sides. -/
theorem table37_in_gaps (x : Rat) :
    (50 < x ∧ x < 51 → level maiCuts x = 1) ∧ (75 < x ∧ x < 76 → level maiCuts x = 0) := by
  simp only [level, maiCuts, Cut.upTo, Cut.holds, List.countP, List.countP.go]
  grind

/-- Section 3.2.3.1, page 37: drought below 85% of the normal area, severe if
    the area falls to 75%. -/
def sownLevel (x : Rat) : Nat := if x ≤ 75 then 2 else if x < 85 then 1 else 0

theorem sownLevel_eq (x : Rat) : sownLevel x = level sownCuts x := by
  simp only [sownLevel, level, sownCuts, Cut.upTo, Cut.under, Cut.holds, List.countP,
    List.countP.go]
  grind

/-! ## Trigger 1: table 3.11, page 45

The table is entered with one measure of rain, the deviation or the SPI.
`short` is "deficit or scanty rainfall" or "SPI < -1". `veryShort` is "scanty
rainfall" or "SPI < -1.5". -/

def table311 (short veryShort drySpell : Bool) : Bool :=
  match short, drySpell with
  | true, true => true
  | true, false => veryShort
  | false, true => true
  | false, false => false

/-- The limit for `short` has no effect on the trigger. -/
theorem table311_eq (short veryShort drySpell : Bool) (h : veryShort → short) :
    table311 short veryShort drySpell = (drySpell || veryShort) := by
  cases short <;> cases veryShort <;> cases drySpell <;> simp_all [table311]

/-- Trigger 1 with the deviation of rain. Scanty is 60% or more below normal
    (table 3.1, page 32, which calls it "large deficient"). -/
def triggerRain (rain normal : Series) (w : Int) : Bool :=
  table311 (levelOr 0 [.upTo (-20)] (deviation rain normal w) == 1)
    (levelOr 0 [.upTo (-60)] (deviation rain normal w) == 1)
    ((fourWeeks.days w).all (dry rain normal))

/-- Trigger 1 with the SPI. -/
def triggerSpi (rain normal spi : Series) (w : Int) : Bool :=
  table311 (levelOr 0 [.under (-1)] (spi w) == 1) (levelOr 0 [.under (-3/2)] (spi w) == 1)
    ((fourWeeks.days w).all (dry rain normal))

theorem one_cut (c d : Cut) (h : ∀ x, c.holds x → d.holds x) (r : Reading) :
    (levelOr 0 [c] r == 1) → (levelOr 0 [d] r == 1) := by
  cases r with
  | none => simp [levelOr]
  | some v =>
    have := h v
    cases i : c.holds v <;> cases j : d.holds v <;> simp_all [levelOr, level]

/-- `Drought.trigger` is set off if the table is, with either measure. -/
theorem trigger_eq (rain normal spi : Series) (w : Int) :
    trigger rain normal spi w = (triggerRain rain normal w || triggerSpi rain normal spi w) := by
  unfold triggerRain triggerSpi
  rw [table311_eq, table311_eq]
  · unfold trigger
    generalize (fourWeeks.days w).all (dry rain normal) = a
    generalize (levelOr 0 [.upTo (-60)] (deviation rain normal w) == 1) = b
    generalize (levelOr 0 [.under (-3/2)] (spi w) == 1) = c
    cases a <;> cases b <;> cases c <;> rfl
  · apply one_cut; intro x; simp only [Cut.under, Cut.holds]; grind
  · apply one_cut; intro x; simp only [Cut.upTo, Cut.holds]; grind

/-! ## Trigger 2: the class, page 46

Severe if at least two of the three indicators are severe and one is moderate.
Moderate if at least two of the three are moderate. Normal in all other cases. -/

def kharif (triggered : Bool) (a b c : Nat) : Nat :=
  let severe := [a, b, c].countP (· = 2)
  let moderate := [a, b, c].countP (· = 1)
  if !triggered then 0
  else if 2 ≤ severe ∧ 1 ≤ moderate then 3
  else if 2 ≤ moderate then 2
  else 0

/-- The same, if three severe indicators are taken to be severe as well. -/
def kharifLenient (triggered : Bool) (a b c : Nat) : Nat :=
  if triggered ∧ [a, b, c].countP (· = 2) = 3 then 3 else kharif triggered a b c

/-- A rule never gives a milder class to worse indicators. -/
def Monotone (rule : Nat → Nat → Nat → Nat) : Prop :=
  ∀ a b c a' b' c' : Fin 3, a ≤ a' → b ≤ b' → c ≤ c' → rule a b c ≤ rule a' b' c'

/-- Two moderate indicators make a moderate drought. If both become severe the
    class is normal. Three severe indicators are normal too. -/
theorem kharif_gets_milder :
    kharif true 1 1 0 = 2 ∧ kharif true 2 1 0 = 0 ∧ kharif true 2 2 0 = 0 ∧
    kharif true 2 2 1 = 3 ∧ kharif true 2 2 2 = 0 := by decide

theorem kharif_not_monotone : ¬Monotone (kharif true) :=
  fun h => absurd (h 1 1 0 2 2 0 (by decide) (by decide) (by decide)) (by decide)

/-- Reading three severe indicators as severe does not repair it. -/
theorem kharifLenient_not_monotone : ¬Monotone (kharifLenient true) :=
  fun h => absurd (h 1 1 0 2 2 0 (by decide) (by decide) (by decide)) (by decide)

/-- The same with figures: VCI, MAI and sown area in percent. The second place
    has less green and drier soil, and the milder class. -/
theorem worse_figures_milder_class :
    kharif true (level vciCuts 50) (level maiCuts 60) (level sownCuts 90) = 2 ∧
    kharif true (level vciCuts 30) (level maiCuts 40) (level sownCuts 90) = 0 := by
  decide +kernel

/-! ## What `Drought.classOf` does about it -/

/-- The manual has no mild class. It counts as normal. -/
def official (cls : Nat) : Nat := if cls ≤ 1 then 0 else cls

/-- `classOf` differs from the printed rule in three cases: two severe and
    nothing else, one severe and one moderate, and three severe. -/
theorem classOf_eq_kharif_iff : ∀ a b c : Fin 3,
    official (classOf true a b c) = kharif true a b c ↔
      ¬([a, b, c].countP (· = 2) = 3 ∨
        ([a, b, c].countP (· = 2) ≥ 1 ∧ [a, b, c].countP (· = 0) = 1)) := by decide

/-- The class is never milder than the printed one. -/
theorem kharif_le_classOf (t : Bool) : ∀ a b c : Fin 3,
    kharif t a b c ≤ official (classOf t a b c) := by cases t <;> decide

theorem classOf_monotone : Monotone fun a b c => official (classOf true a b c) := by
  unfold Monotone; decide

/-- Among the rules that never give a milder class to worse indicators and are
    never milder than the printed one, `classOf` is the mildest. -/
theorem classOf_least (rule : Nat → Nat → Nat → Nat) (mono : Monotone rule)
    (above : ∀ a b c : Fin 3, kharif true a b c ≤ rule a b c) (a b c : Fin 3) :
    official (classOf true a b c) ≤ rule a b c := by
  have witness : ∀ a b c : Fin 3, ∃ a' b' c' : Fin 3, a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧
      official (classOf true a b c) = kharif true a' b' c' := by decide
  obtain ⟨a', b', c', ha, hb, hc, e⟩ := witness a b c
  rw [e]
  exact Nat.le_trans (above a' b' c') (mono a' b' c' a b c ha hb hc)

/-- A repaired rule that keeps the printed classes wherever the manual says
    moderate or severe has no choice for one severe and one moderate. For two
    severe and one normal, moderate and severe are both possible. -/
theorem repairs (rule : Nat → Nat → Nat → Nat) (mono : Monotone rule)
    (keeps : ∀ a b c : Fin 3, kharif true a b c ≠ 0 → rule a b c = kharif true a b c) :
    rule 2 1 0 = 2 ∧ 2 ≤ rule 2 2 0 ∧ rule 2 2 0 ≤ 3 ∧ 3 ≤ rule 2 2 2 := by
  have k1 := keeps 1 1 0 (by decide)
  have k2 := keeps 2 1 1 (by decide)
  have k3 := keeps 2 2 1 (by decide)
  have m1 := mono 1 1 0 2 1 0 (by decide) (by decide) (by decide)
  have m2 := mono 2 1 0 2 1 1 (by decide) (by decide) (by decide)
  have m3 := mono 1 1 0 2 2 0 (by decide) (by decide) (by decide)
  have m4 := mono 2 2 0 2 2 1 (by decide) (by decide) (by decide)
  have m5 := mono 2 2 1 2 2 2 (by decide) (by decide) (by decide)
  have e1 : kharif true 1 1 0 = 2 := by decide
  have e2 : kharif true 2 1 1 = 2 := by decide
  have e3 : kharif true 2 2 1 = 3 := by decide
  simp at k1 k2 k3 m1 m2 m3 m4 m5
  omega

/-- The class of a window from the onset on, against the printed rule with the
    same levels. -/
theorem windowClass_ge_kharif (x : Inputs) (o w : Int) (h : x.onset = some o) (hw : o ≤ w) :
    kharif (trigger x.rain x.normal x.spi w)
      (levelOr 0 vciCuts (x.vci w)) (levelOr 0 maiCuts (x.mai w)) (levelOr 0 sownCuts x.sown)
      ≤ official (windowClass x w) := by
  have bound : ∀ (cuts : List Cut) (r : Reading), cuts.length = 2 → levelOr 0 cuts r < 3 := by
    intro cuts r hl
    cases r with
    | none => simp [levelOr]
    | some v => have := level_le cuts v; simp only [levelOr]; omega
  have := kharif_le_classOf (trigger x.rain x.normal x.spi w)
    ⟨_, bound vciCuts (x.vci w) rfl⟩ ⟨_, bound maiCuts (x.mai w) rfl⟩ ⟨_, bound sownCuts x.sown rfl⟩
  simpa [windowClass, h, hw] using this

/-! ## The winter season, page 55

The rules of the same manual for rabi do not have the fault. -/

/-- Situations 1 and 2, with three indicators. Severe if any two are severe.
    Moderate if one is severe and one moderate, or any two are moderate. -/
def rabi (a b c : Nat) : Nat :=
  let severe := [a, b, c].countP (· = 2)
  let moderate := [a, b, c].countP (· = 1)
  if 2 ≤ severe then 3
  else if (1 ≤ severe ∧ 1 ≤ moderate) ∨ 2 ≤ moderate then 2
  else 0

theorem rabi_monotone : Monotone rabi := by unfold Monotone; decide

/-- It differs from `classOf` only for two severe indicators and a normal one. -/
theorem classOf_eq_rabi_iff : ∀ a b c : Fin 3,
    official (classOf true a b c) = rabi a b c ↔
      ¬([a, b, c].countP (· = 2) = 2 ∧ [a, b, c].countP (· = 0) = 1) := by decide

/-! ## The edition of December 2016, page 44

Severe if all three indicators are severe. Moderate if two of the three are "in
'Moderate' or 'Severe' class". Normal in all other cases. -/

def rule2016 (a b c : Nat) : Nat :=
  if [a, b, c].countP (· = 2) = 3 then 3
  else if 2 ≤ [a, b, c].countP (fun x => x = 1 ∨ x = 2) then 2
  else 0

/-- This edition does not have the fault. The update of 2020 brought it in. -/
theorem rule2016_monotone : Monotone rule2016 := by unfold Monotone; decide

/-- What the update changed: two severe with one moderate went from moderate to
    severe. The other changes are all to normal: one severe with one moderate,
    two severe with one normal, and three severe. -/
theorem update_changes : ∀ a b c : Fin 3, kharif true a b c ≠ rule2016 a b c ↔
    (([a, b, c].countP (· = 2) = 2 ∧ [a, b, c].countP (· = 1) = 1 ∧ kharif true a b c = 3) ∨
     (kharif true a b c = 0 ∧ ([a, b, c].countP (· = 2) = 3 ∨
       ([a, b, c].countP (· = 2) ≥ 1 ∧ [a, b, c].countP (· = 0) = 1)))) := by decide

/-- `classOf` has the moderate or severe droughts of 2016. It differs only in
    calling two severe and one moderate severe, as the update does. -/
theorem classOf_eq_2016_iff : ∀ a b c : Fin 3,
    official (classOf true a b c) = rule2016 a b c ↔
      ¬([a, b, c].countP (· = 2) = 2 ∧ [a, b, c].countP (· = 1) = 1) := by decide

/-! ## The Earth Engine rule -/

/-- Against the edition of 2016, whose limits for MAI and whose test for severe
    it has, the Earth Engine rule misses a moderate drought when two indicators
    or more are affected, fewer than two of them are moderate, and not all three
    are severe. -/
theorem classGEE_eq_2016_iff : ∀ a b c : Fin 3,
    official (classGEE true a b c) = rule2016 a b c ↔
      ¬([a, b, c].countP (1 ≤ ·) ≥ 2 ∧ [a, b, c].countP (· = 1) < 2 ∧
        [a, b, c].countP (· = 2) < 3) := by decide

/-- It is never worse than the edition of 2016. -/
theorem classGEE_le_2016 : ∀ a b c : Fin 3,
    official (classGEE true a b c) ≤ rule2016 a b c := by decide

/-- With the same levels, the Earth Engine rule differs from the printed one
    only when at least two indicators are severe and none is normal. -/
theorem classGEE_eq_kharif_iff : ∀ a b c : Fin 3,
    official (classGEE true a b c) = kharif true a b c ↔
      ¬([a, b, c].countP (· = 2) ≥ 2 ∧ [a, b, c].countP (· = 0) = 0) := by decide

/-- The limits in the Earth Engine source for MAI and sown area, in percent.
    Those for MAI are in table 3.5 of the edition of 2016. Its text on sown area
    (page 36) has the same two numbers, but calls 50% severe and 33.3% drought. -/
def maiCutsGEE : List Cut := [.upTo 25, .upTo 50]
def sownCutsGEE : List Cut := [.upTo (333/10), .upTo 50]

/-- They never give a worse level than the edition of 2020. -/
theorem cutsGEE_le (x : Rat) :
    level maiCutsGEE x ≤ level maiCuts x ∧ level sownCutsGEE x ≤ level sownCuts x := by
  simp only [level, maiCutsGEE, maiCuts, sownCutsGEE, sownCuts, Cut.upTo, Cut.under, Cut.holds,
    List.countP, List.countP.go]
  grind

/-- An MAI of 40% and a sown area of 60% are severe in the edition of 2020. -/
theorem cutsGEE_differ :
    level maiCuts 40 = 2 ∧ level maiCutsGEE 40 = 1 ∧
    level sownCuts 60 = 2 ∧ level sownCutsGEE 60 = 0 := by decide +kernel

end Envspec.DroughtManual

#print axioms Envspec.DroughtManual.table34_level
#print axioms Envspec.DroughtManual.table37_level
#print axioms Envspec.DroughtManual.trigger_eq
#print axioms Envspec.DroughtManual.kharif_not_monotone
#print axioms Envspec.DroughtManual.worse_figures_milder_class
#print axioms Envspec.DroughtManual.classOf_least
#print axioms Envspec.DroughtManual.repairs
#print axioms Envspec.DroughtManual.windowClass_ge_kharif
#print axioms Envspec.DroughtManual.cutsGEE_le
#print axioms Envspec.DroughtManual.rule2016_monotone
#print axioms Envspec.DroughtManual.update_changes
#print axioms Envspec.DroughtManual.classOf_eq_2016_iff
#print axioms Envspec.DroughtManual.classGEE_eq_2016_iff
