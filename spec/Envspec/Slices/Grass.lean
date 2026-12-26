import Envspec.Slices.Basic

namespace Envspec.VoxLink
open Envspec.Curve

/-! Lean's kernel works out the numbers again and compares. -/

theorem grassA : slice 4 = ofSoil .grass .A := by decide +kernel
theorem grassB : slice 5 = ofSoil .grass .B := by decide +kernel
theorem grassC : slice 6 = ofSoil .grass .C := by decide +kernel
theorem grassD : slice 7 = ofSoil .grass .D := by decide +kernel

end Envspec.VoxLink
