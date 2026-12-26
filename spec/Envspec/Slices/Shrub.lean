import Envspec.Slices.Basic

namespace Envspec.VoxLink
open Envspec.Curve

/-! Lean's kernel works out the numbers again and compares. -/

theorem shrubA : slice 8 = ofSoil .shrub .A := by decide +kernel
theorem shrubB : slice 9 = ofSoil .shrub .B := by decide +kernel
theorem shrubC : slice 10 = ofSoil .shrub .C := by decide +kernel
theorem shrubD : slice 11 = ofSoil .shrub .D := by decide +kernel

end Envspec.VoxLink
