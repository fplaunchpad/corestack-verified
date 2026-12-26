import Envspec.WholeRunoff

/-! # The table of retentions for whole micrometres

For each land cover, soil group and slope, the retentions of `Curve.retentions`
to the nearest micrometre. Slope is a gradient. Bins are 0.005 wide and take the
middle. Bin 100 has all slopes of 0.5 and more and takes 0.5. -/

namespace Envspec.Table
open Curve

/-- Millimetres to the nearest micrometre. -/
def micro (x : Rat) : Int := (1000 * x + 1/2).floor

theorem micro_error (x : Rat) : 1000 * x - 1/2 ≤ micro x ∧ (micro x : Rat) ≤ 1000 * x + 1/2 := by
  have a := Rat.floor_le (1000 * x + 1/2); have b := Rat.lt_floor_add_one (1000 * x + 1/2)
  push_cast at b; unfold micro; grind

theorem micro_mono (x y : Rat) (h : x ≤ y) : micro x ≤ micro y :=
  Rat.floor_monotone (by grind)

theorem micro_nonneg (x : Rat) (h : 0 ≤ x) : 0 ≤ micro x := by
  have := micro_mono 0 x h; rwa [show micro 0 = 0 by decide +kernel] at this

def middle (bin : Nat) : Rat := if bin < 100 then (2 * bin + 1) / 400 else 1/2

theorem middle_nonneg (bin : Nat) : 0 ≤ middle bin := by
  have : (0:Rat) ≤ (bin : Rat) := by exact_mod_cast Nat.zero_le bin
  unfold middle; split
  · exact (le_div_iff (by decide)).mpr (by grind)
  · decide +kernel

/-- Dry, average and wet, in micrometres. -/
structure Row where
  dry : Int
  average : Int
  wet : Int
deriving DecidableEq, Repr

def row (k : Cover) (g : Soil) (bin : Nat) : Row :=
  let r := retentions expo k g (middle bin)
  ⟨micro r.dry, micro r.average, micro r.wet⟩

/-- What a caller gets. When water does not run off, water and flooded land hold
    10 m, more than any day's rain. -/
def entry (waterRunsOff : Bool) (k : Cover) (g : Soil) (bin : Nat) : Row :=
  if !waterRunsOff ∧ (k = .water ∨ k = .flooded) then ⟨10000000, 10000000, 10000000⟩ else row k g bin

/-- Wetter ground never holds more, in the table too. -/
theorem row_order (k : Cover) (g : Soil) (bin : Nat) :
    0 ≤ (row k g bin).wet ∧ (row k g bin).wet ≤ (row k g bin).average ∧
      (row k g bin).average ≤ (row k g bin).dry := by
  have r := retentions_wetness expo_growth k g (middle bin) (middle_nonneg bin)
  exact ⟨micro_nonneg _ r.1, micro_mono _ _ r.2.1, micro_mono _ _ r.2.2⟩

/-- Water and flooded land hold nothing, on every soil and slope. -/
theorem water_holds_nothing (k : Cover) (h : k = .water ∨ k = .flooded) (g : Soil) (bin : Nat) :
    row k g bin = ⟨0, 0, 0⟩ := by
  have n : number k g = 100 := by rcases h with rfl | rfl <;> cases g <;> rfl
  have s : ∀ x, sloped expo 100 x = 100 := by
    intro x
    unfold sloped wetForSlope
    rw [show (673/100000 * (100 - 100) : Rat) = 0 by decide +kernel, expo_growth.zero]
    grind
  unfold row retentions
  simp only [n, s]
  decide +kernel

/-- The rule for wetness is the same in micrometres. -/
theorem same_wetness (P5 : Rat) (p5 : Int) (h : (p5 : Rat) = 1000 * P5) (r : Retentions) (t : Row)
    (hr : t = ⟨micro r.dry, micro r.average, micro r.wet⟩) :
    ∃ S, S = Runoff.retention P5 r.dry r.average r.wet ∧
      (if p5 ≤ 35000 then t.dry else if p5 ≤ 52500 then t.average else t.wet) = micro S := by
  refine ⟨_, rfl, ?_⟩
  have cut : ∀ c : Int, p5 ≤ c ↔ (p5 : Rat) ≤ (c : Rat) := fun c => by exact_mod_cast Iff.rfl
  have a : p5 ≤ 35000 ↔ P5 ≤ 35 := by
    rw [cut, h, show ((35000 : Int) : Rat) = 1000 * 35 by decide +kernel]; constructor <;> grind
  have b : p5 ≤ 52500 ↔ P5 ≤ 105/2 := by
    rw [cut, h, show ((52500 : Int) : Rat) = 1000 * (105/2) by decide +kernel]; constructor <;> grind
  subst hr; unfold Runoff.retention; simp only [a, b]
  repeat' split
  all_goals rfl

/-- The runoff of a day from the table, against the definition with the slope in
    the middle of the bin: at most 1.6 micrometres too low and 0.6 too high. -/
theorem runoff_error (k : Cover) (g : Soil) (bin : Nat) (P P5 : Rat) (p p5 : Int)
    (hp : 0 ≤ p) (hP : (p : Rat) = 1000 * P) (hP5 : (p5 : Rat) = 1000 * P5) :
    let t := row k g bin
    let q := Whole.scsInt p (if p5 ≤ 35000 then t.dry else if p5 ≤ 52500 then t.average else t.wet)
    1000 * runoff (retentions expo k g (middle bin)) P P5 - 8/5 < q ∧
      (q : Rat) ≤ 1000 * runoff (retentions expo k g (middle bin)) P P5 + 3/5 := by
  intro t q
  have w := retentions_wetness expo_growth k g (middle bin) (middle_nonneg bin)
  obtain ⟨S, hS, e⟩ := same_wetness P5 p5 hP5 (retentions expo k g (middle bin)) t rfl
  have pos : 0 ≤ S := by
    rw [hS]; unfold Runoff.retention; split <;> (try split) <;> grind
  show _ < (Whole.scsInt p _ : Rat) ∧ (Whole.scsInt p _ : Rat) ≤ _
  rw [e]; unfold runoff; rw [← hS]
  exact Whole.day_error P S p (micro S) pos (micro_nonneg S pos) hp hP (micro_error S)

/-- A slope anywhere in a bin gives a runoff between those of the two ends of the
    bin, as does the middle. So the bin adds at most the difference of the ends. -/
theorem bin_error (k : Cover) (g : Soil) (lo hi s m P P5 : Rat) (h0 : 0 ≤ lo) (hP : 0 ≤ P)
    (hs : lo ≤ s ∧ s ≤ hi) (hm : lo ≤ m ∧ m ≤ hi) :
    let f := fun x => runoff (retentions expo k g x) P P5
    f s - f m ≤ f hi - f lo ∧ f m - f s ≤ f hi - f lo := by
  intro f
  have a := runoff_steeper expo_growth k g lo s P P5 h0 hP hs.1
  have b := runoff_steeper expo_growth k g s hi P P5 (by grind) hP hs.2
  have c := runoff_steeper expo_growth k g lo m P P5 h0 hP hm.1
  have d := runoff_steeper expo_growth k g m hi P P5 (by grind) hP hm.2
  show f s - f m ≤ _ ∧ _
  have a' : f lo ≤ f s := a; have b' : f s ≤ f hi := b
  have c' : f lo ≤ f m := c; have d' : f m ≤ f hi := d
  grind

/-- Order of the covers and soils in the table. -/
def covers : List Cover := [.trees, .grass, .shrub, .bare, .crops, .built, .flooded, .water]
def soils : List Soil := [.A, .B, .C, .D]

end Envspec.Table

#print axioms Envspec.Table.row_order
#print axioms Envspec.Table.water_holds_nothing
#print axioms Envspec.Table.runoff_error
#print axioms Envspec.Table.bin_error
