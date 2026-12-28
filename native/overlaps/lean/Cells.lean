import Ground
import AreaDefs

/-! The table `K`: for every strip from 60 degrees south to 60 degrees north, `cell` is the whole number of square centimetres
that is nearest to the area on the ellipsoid. -/
set_option linter.all false
noncomputable section
namespace Shapes
open Vox

/-- The strip has a pixel for the theorems of `Ground`, its number is above 0, and the errors do not reach the middle between
two whole numbers. -/
def Decided (j : ℤ) : Prop := Ground.Vox.fits 1000 (10 * j + 10) (10 * j) 1 ∧ Ground.Vox.sure 1000 (10 * j + 10) (10 * j) 1 ∧ 0 < Ground.Vox.area 1000 (10 * j + 10) (10 * j) 1

/-- The same as a calculation. -/
def decides (j : ℤ) : Bool :=
  let v := 2 * Ground.Vox.above 1000 (10 * j + 10) (10 * j) 1 + Ground.Vox.below 1000
  let b := 2 * Ground.Vox.below 1000
  let r := v % b
  decide (2 * Ground.Vox.slack 1 ≤ r) && decide (r + 2 * Ground.Vox.slack 1 ≤ b) && decide (0 < v / b)

theorem decides_ok {j : ℤ} (h1 : -6000 ≤ j) (h2 : j < 6000) (h : decides j = true) : Decided j := by
  simp only [decides, Bool.and_eq_true, decide_eq_true_iff] at h
  refine ⟨?_, h.1, h.2⟩
  unfold Ground.Vox.fits; omega

/-- A hundred strips. -/
def hundred (h : ℕ) : Bool := (List.range 100).all fun i => decides (100 * h + i - 6000)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_hundreds {h : ℕ} (hh : h < 120) : hundred h = true := by interval_cases h <;> decide +kernel

theorem decided {j : ℤ} (h1 : -6000 ≤ j) (h2 : j < 6000) : Decided j := by
  have h := all_hundreds (h := ((j + 6000) / 100).toNat) (by omega)
  have := List.all_eq_true.1 h ((j + 6000) % 100).toNat (List.mem_range.2 (by omega))
  have e : 100 * (((j + 6000) / 100).toNat : ℤ) + (((j + 6000) % 100).toNat : ℤ) - 6000 = j := by omega
  rw [e] at this; exact decides_ok h1 h2 this

/-- **`K` is the rounded area.** The cell goes from j / 100 to (j + 1) / 100 degree of latitude and is 1 / 1000 degree wide, from any longitude `l`. -/
theorem cell_nearest {j : ℤ} (h1 : -6000 ≤ j) (h2 : j < 6000) (l : ℝ) :
    let area := 10000 * Ground.surface Ground.radius (Ground.ecc Ground.flattening) (Ground.angle 100 j) (Ground.angle 100 (j + 1)) l (l + Ground.angle 1000 1)
    |area - cell .steps j| ≤ 1 / 2 ∧ ∀ m : ℤ, |area - cell .steps j| ≤ |area - m| := by
  obtain ⟨a, b, -⟩ := decided h1 h2
  have e1 : Ground.angle 100 j = Ground.angle 1000 (10 * j) := by unfold Ground.angle; push_cast; ring
  have e2 : Ground.angle 100 (j + 1) = Ground.angle 1000 (10 * j + 10) := by unfold Ground.angle; push_cast; ring
  have := Ground.area_nearest a b l
  intro area
  have h : area = Ground.pixel 1000 (10 * j + 10) (10 * j) 1 l := by simp only [area, e1, e2]; unfold Ground.pixel; rfl
  rw [h]; exact this

theorem cell_pos (s : Surface) {j : ℤ} (h1 : -6000 ≤ j) (h2 : j < 6000) : 0 < cell s j := by
  cases s
  · exact (decided h1 h2).2.2
  · simp [cell]

end Shapes
