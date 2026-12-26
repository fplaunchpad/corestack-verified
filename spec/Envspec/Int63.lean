/-! # OCaml's `int`

63 bits, two's complement. A result outside the range wraps around. The definitions that
`native/lean/vox2lean.py` writes use these. -/

namespace Envspec.Int63

def wrap (x : Int) : Int := (x + 4611686018427387904) % 9223372036854775808 - 4611686018427387904

theorem wrap_id (x : Int) (h : -4611686018427387904 ≤ x ∧ x < 4611686018427387904) : wrap x = x := by
  unfold wrap; omega

/-- The same number, written as in the Vox compiler for the sum and the difference of
    two values in range. -/
theorem wrap_model (x : Int) (h : -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807) :
    wrap x = if x > 4611686018427387903 then x - 9223372036854775808
      else if x < -4611686018427387904 then x + 9223372036854775808 else x := by
  unfold wrap; split
  · omega
  · split <;> omega

/-- A length is an `int` too. -/
def length (l : Array Int) : Int := wrap l.size

/-- The longest array of the compiler has 2^54 - 1 elements. -/
theorem length_eq (l : Array Int) (h : l.size < 18014398509481984) : length l = l.size :=
  wrap_id _ (by omega)

/-- The proofs in Vox show that every index is in range. -/
def get (l : Array Int) (i : Int) : Int := l.getD i.toNat 0

end Envspec.Int63
