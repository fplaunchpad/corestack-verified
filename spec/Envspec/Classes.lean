import Envspec.Missing

/-! # Classes from thresholds

A cut says whether a value equal to its bound counts as below it. The level of
a value is the number of cuts it is below. Every value gets exactly one level,
so there are no gaps or overlaps to check. -/

namespace Envspec

structure Cut where
  bound : Rat
  closed : Bool

/-- Values up to and including the bound. -/
def Cut.upTo (b : Rat) : Cut := ⟨b, true⟩

/-- Values strictly below the bound. -/
def Cut.under (b : Rat) : Cut := ⟨b, false⟩

def Cut.holds (c : Cut) (x : Rat) : Bool :=
  if c.closed then decide (x ≤ c.bound) else decide (x < c.bound)

def level (cuts : List Cut) (x : Rat) : Nat := cuts.countP (·.holds x)

/-- The level of a reading, with the level that a missing one gets. -/
def levelOr (missing : Nat) (cuts : List Cut) (x : Reading) : Nat :=
  match x with
  | some v => level cuts v
  | none => missing

theorem Cut.holds_mono (c : Cut) {x y : Rat} (h : x ≤ y) (hy : c.holds y) : c.holds x := by
  unfold holds at *; split <;> simp_all <;> grind

/-- A lower value never has a lower level. -/
theorem level_antitone (cuts : List Cut) {x y : Rat} (h : x ≤ y) :
    level cuts y ≤ level cuts x :=
  List.countP_mono_left fun c _ hy => c.holds_mono h hy

theorem level_le (cuts : List Cut) (x : Rat) : level cuts x ≤ cuts.length := List.countP_le_length

end Envspec
