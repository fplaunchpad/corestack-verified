import Equations.Runoff
import Envspec.VoxLookup

/-! # From the inputs of the program to the equation

The functions of `native/runoff/runoff_entry.ml` are proved in Vox to return
`unit_days`, `watershed_days` and `entry` of the specification. These theorems say what
those are in terms of `Paper`. -/

namespace Equations
open Envspec Envspec.Curve Envspec.Table Envspec.VoxLink

/-- The number that the program finds for a cover, soil and slope. Column 0 is for dry
    ground, 1 for average, 2 for wet. -/
def found (w : Bool) (k : Cover) (g : Soil) (slope : ℤ) (column : ℤ) : ℤ :=
  Vox.Runoff.entry Vox.RunoffTable.ground w (coverCode k) (soilCode g) slope column

/-- The slope at which the equation is taken, as rise over run. -/
def slopeUsed (slope : ℤ) : ℚ := middle (binOf slope)

/-- It is within 0.0025 of the slope that is given, up to a slope of 0.5. From there it
    is 0.5. The program takes slopes in ten thousandths. -/
theorem slopeUsed_error (slope : ℤ) (h : 0 ≤ slope) :
    (slope < 5000 → |(slopeUsed slope : ℝ) - slope / 10000| ≤ 0.0025) ∧
      (5000 ≤ slope → slopeUsed slope = 1/2) := by
  constructor
  · intro h'
    have b := binOf_slopes slope h h'
    have n : binOf slope < 100 := by omega
    have b1 : 50 * ((binOf slope : ℕ) : ℝ) ≤ slope := by exact_mod_cast b.1
    have b2 : (slope:ℝ) + 1 ≤ 50 * ((binOf slope : ℕ) : ℝ) + 50 := by exact_mod_cast b.2
    unfold slopeUsed middle; rw [if_pos n]; push_cast; rw [abs_le]
    constructor <;> linarith
  · intro h'; unfold slopeUsed binOf middle; rw [if_pos h']; simp

theorem unit_found (w : Bool) (rain : Array ℤ) (k : Cover) (g : Soil) (slope : ℤ) (hs : 0 ≤ slope)
    (d : ℤ) (hd : 0 ≤ d ∧ d < 4611686018427387904) :
    Agrees (Vox.Runoff.unit_day rain (found w k g slope 0) (found w k g slope 1) (found w k g slope 2) d)
      (daily w (rainOf rain) k g (slopeUsed slope) d) := by
  have u := unit_runoff w rain k g (binOf slope) d hd
  have l := lookup_eq w k g slope hs
  have e0 : found w k g slope 0 = _ := l.1
  have e1 : found w k g slope 1 = _ := l.2.1
  have e2 : found w k g slope 2 = _ := l.2.2
  rw [e0, e1, e2]; exact u

/-- **A land unit, from its cover, soil, slope and rain.** Every figure of the program's
    series is that of the equation, at `slopeUsed` and not at the slope given. With
    `w = true`, `daily` is `Paper.daily` (`daily_true`). Without it, water and flooded
    land have no runoff. The series has a figure for each day (`unit_days_length`). -/
theorem program_unit (w : Bool) (rain : Array ℤ) (k : Cover) (g : Soil) (slope : ℤ) (hs : 0 ≤ slope)
    (hn : rain.size < 18014398509481984) (i : ℕ) (hi : i < rain.size) :
    ∃ q : ℤ, (Vox.Runoff.unit_days rain (found w k g slope 0) (found w k g slope 1)
        (found w k g slope 2) 0)[i]? = some q ∧
      Agrees q (daily w (rainOf rain) k g (slopeUsed slope) i) := by
  refine ⟨_, unit_days_get rain _ _ _ hn i hi, ?_⟩
  have hd : 0 ≤ (i:ℤ) ∧ (i:ℤ) < 4611686018427387904 := by omega
  generalize (i:ℤ) = d at hd ⊢
  exact unit_found w rain k g slope hs d hd

/-- **A watershed, from the cover, soil, slope and area of its units and its rain.** The
    program checks the conditions on sizes and on the total area. It also refuses numbers
    out of range. Here they count as missing rain or as no area. -/
theorem program_watershed (w : Bool) (rain dry average wet a : Array ℤ) (k : ℕ → Cover) (g : ℕ → Soil)
    (slope : ℕ → ℤ) (hs : ∀ i, 0 ≤ slope i) (hn : rain.size < 18014398509481984)
    (ha : a.size ≤ 1000000) (h0 : 0 < Vox.Runoff.area a (Int63.length a))
    (h1 : Vox.Runoff.area a (Int63.length a) ≤ 2000000000000)
    (l1 : dry.size = a.size) (l2 : average.size = a.size) (l3 : wet.size = a.size)
    (hr : ∀ i < a.size, Int63.get dry i = found w (k i) (g i) (slope i) 0 ∧
      Int63.get average i = found w (k i) (g i) (slope i) 1 ∧
      Int63.get wet i = found w (k i) (g i) (slope i) 2)
    (i : ℕ) (hi : i < rain.size) :
    ∃ q : ℤ, (Vox.Runoff.watershed_days rain dry average wet a 0)[i]? = some q ∧
      (Present rain i →
        ∃ units : ℕ → ℝ,
          (∀ j, daily w (rainOf rain) (k j) (g j) (slopeUsed (slope j)) i = some (units j)) ∧
          let true_ := mean (fun j => Vox.Runoff.part_at a j) units a.size
          0 ≤ q ∧ 1000 * true_ - 13/5 - 1/10^9 < q ∧ (q:ℝ) ≤ 1000 * true_ + 3/5 + 1/10^9) ∧
      (¬ Present rain i → q = -1 ∧
        ∀ j, daily w (rainOf rain) (k j) (g j) (slopeUsed (slope j)) i = none) := by
  rw [(whole_area_checked a ha).1] at h0 h1
  refine ⟨_, watershed_days_get rain dry average wet a hn i hi, ?_⟩
  have read : ∀ (l : Array ℤ) (j : ℕ), l.size = a.size → j < a.size →
      0 ≤ Int63.get l j ∧ Int63.get l j ≤ 10000000 → Vox.Runoff.held l j = Int63.get l j := by
    intro l j hl hj r
    unfold Vox.Runoff.held Vox.Runoff.read
    rw [Int63.length_eq l (by omega), if_pos (by omega)]; dsimp only; rw [if_pos r]
  refine watershed_runoff w rain dry average wet a k g (fun j => binOf (slope j)) i (by omega) ha h0 h1 ?_
  intro j hj
  have l := lookup_eq w (k j) (g j) (slope j) (hs j)
  have e0 : found w (k j) (g j) (slope j) 0 = _ := l.1
  have e1 : found w (k j) (g j) (slope j) 1 = _ := l.2.1
  have e2 : found w (k j) (g j) (slope j) 2 = _ := l.2.2
  have r := entry_range w (k j) (g j) (binOf (slope j))
  have m := entry_most w (k j) (g j) (binOf (slope j))
  have q := hr j hj
  rw [e0, e1, e2] at q
  refine ⟨?_, ?_, ?_⟩
  · rw [read dry j l1 hj (by rw [q.1]; exact ⟨r.2.2, m.2.2⟩), q.1]
  · rw [read average j l2 hj (by rw [q.2.1]; exact ⟨r.2.1, m.2.1⟩), q.2.1]
  · rw [read wet j l3 hj (by rw [q.2.2]; exact ⟨r.1, m.1⟩), q.2.2]

end Equations

#print axioms Equations.program_unit
#print axioms Equations.program_watershed
