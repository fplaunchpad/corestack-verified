import Envspec.Slices.Basic

namespace Envspec.VoxLink
open Envspec.Curve

/-! Lean's kernel works out the numbers again and compares. -/

theorem builtA : slice 20 = ofSoil .built .A := by decide +kernel
theorem builtB : slice 21 = ofSoil .built .B := by decide +kernel
theorem builtC : slice 22 = ofSoil .built .C := by decide +kernel
theorem builtD : slice 23 = ofSoil .built .D := by decide +kernel

end Envspec.VoxLink
