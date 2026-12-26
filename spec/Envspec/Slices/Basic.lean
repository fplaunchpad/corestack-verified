import Envspec.VoxTable
import Envspec.RetentionTable

/-! # The program's table, cut by land cover and soil

`VoxTable.lean` is the array of `native/runoff/table.ml`, written by a program. The
files next to this one each check a land cover, so that they build side by side. -/

namespace Envspec.VoxLink
open Envspec.Curve Envspec.Table

def cells (r : Row) : List Int := [r.dry, r.average, r.wet]
def ofSoil (k : Cover) (g : Soil) : List Int := (List.range 101).flatMap fun b => cells (row k g b)
def slice (i : Nat) : List Int := (Vox.RunoffTable.ground.toList.drop (303 * i)).take 303

theorem table_range : (Vox.RunoffTable.ground.toList.all fun v => 0 ≤ v && v ≤ 10000000) = true := by
  decide +kernel
theorem table_size : Vox.RunoffTable.ground.size = 7272 := by decide +kernel

end Envspec.VoxLink
