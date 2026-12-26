import Envspec.Slices.Basic

namespace Envspec.VoxLink
open Envspec.Curve

/-! Lean's kernel works out the numbers again and compares. -/

theorem treesA : slice 0 = ofSoil .trees .A := by decide +kernel
theorem treesB : slice 1 = ofSoil .trees .B := by decide +kernel
theorem treesC : slice 2 = ofSoil .trees .C := by decide +kernel
theorem treesD : slice 3 = ofSoil .trees .D := by decide +kernel

end Envspec.VoxLink
