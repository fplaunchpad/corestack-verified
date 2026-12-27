import Equations.Program
import Envspec.LeanLink

/-! # The equation and the program that is compiled from Lean

In `native/voxlean/runoff` the runoff of a day is the Lean function `DayRunoff.scs`, and
the compiler makes machine code from it. Here that function is the printed equation, and
the series of that program agree with the equation as those of `native/runoff` do. -/

namespace Equations
open Envspec Envspec.Curve Envspec.Table Envspec.VoxLink

/-- **The compiled function is the printed equation**, rounded down, for rain `p` and
    retention `s` in whole micrometres. -/
theorem scs_paper (p s : ℕ) :
    ((_root_.scs p s : ℕ) : ℤ) = ⌊Paper.runoff p (Paper.abstraction s) s⌋ := by
  have h := Q_cast (p : ℚ) (s : ℚ)
  have b := Whole.scsInt_bounds p s (by omega) (by omega)
  rw [← LeanLink.scs_whole] at b
  symm; rw [Int.floor_eq_iff]
  have e : Paper.runoff p (Paper.abstraction s) s = ((Runoff.scs (p:ℚ) (s:ℚ) : ℚ) : ℝ) := by
    rw [h]; unfold Q; push_cast; rfl
  rw [e]
  exact ⟨by exact_mod_cast b.1, by exact_mod_cast b.2⟩

theorem found_range (w : Bool) (k : Cover) (g : Soil) (slope : ℤ) (hs : 0 ≤ slope) :
    (0 ≤ found w k g slope 0 ∧ found w k g slope 0 ≤ 10000000) ∧
    (0 ≤ found w k g slope 1 ∧ found w k g slope 1 ≤ 10000000) ∧
    (0 ≤ found w k g slope 2 ∧ found w k g slope 2 ≤ 10000000) := by
  have l := lookup_eq w k g slope hs
  have e0 : found w k g slope 0 = _ := l.1
  have e1 : found w k g slope 1 = _ := l.2.1
  have e2 : found w k g slope 2 = _ := l.2.2
  have r := entry_range w k g (binOf slope); have m := entry_most w k g (binOf slope)
  rw [e0, e1, e2]; exact ⟨⟨r.2.2, m.2.2⟩, ⟨r.2.1, m.2.1⟩, ⟨r.1, m.1⟩⟩

/-- `program_unit` for the program with the day's runoff from Lean. -/
theorem compiled_unit (w : Bool) (rain : Array ℤ) (k : Cover) (g : Soil) (slope : ℤ) (hs : 0 ≤ slope)
    (hn : rain.size < 18014398509481984) (i : ℕ) (hi : i < rain.size) :
    ∃ q : ℤ, (Vox.LeanRunoff.unit_days rain (found w k g slope 0) (found w k g slope 1)
        (found w k g slope 2) 0)[i]? = some q ∧
      Agrees q (daily w (rainOf rain) k g (slopeUsed slope) i) := by
  have r := found_range w k g slope hs
  rw [LeanLink.unit_days_eq _ _ _ _ _ r.1 r.2.1 r.2.2]
  exact program_unit w rain k g slope hs hn i hi

/-- With this, `program_watershed` is about the same program. -/
theorem compiled_watershed (rain dry average wet a : Array ℤ) :
    Vox.LeanRunoff.watershed_days rain dry average wet a 0 =
      Vox.Runoff.watershed_days rain dry average wet a 0 :=
  LeanLink.watershed_days_eq ..

end Equations

#print axioms Equations.scs_paper
#print axioms Equations.compiled_unit
#print axioms Equations.compiled_watershed
