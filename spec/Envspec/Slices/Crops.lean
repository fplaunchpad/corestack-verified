import Envspec.Slices.Basic

namespace Envspec.VoxLink
open Envspec.Curve

/-! Lean's kernel works out the numbers again and compares. -/

theorem cropsA : slice 16 = ofSoil .crops .A := by decide +kernel
theorem cropsB : slice 17 = ofSoil .crops .B := by decide +kernel
theorem cropsC : slice 18 = ofSoil .crops .C := by decide +kernel
theorem cropsD : slice 19 = ofSoil .crops .D := by decide +kernel

end Envspec.VoxLink
