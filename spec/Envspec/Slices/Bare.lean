import Envspec.Slices.Basic

namespace Envspec.VoxLink
open Envspec.Curve

/-! Lean's kernel works out the numbers again and compares. -/

theorem bareA : slice 12 = ofSoil .bare .A := by decide +kernel
theorem bareB : slice 13 = ofSoil .bare .B := by decide +kernel
theorem bareC : slice 14 = ofSoil .bare .C := by decide +kernel
theorem bareD : slice 15 = ofSoil .bare .D := by decide +kernel

end Envspec.VoxLink
