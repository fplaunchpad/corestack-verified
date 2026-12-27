/-- Runoff of a day by the curve number method, rounded down to a whole micrometre:
(p - s/5)² / (p + 4s/5), and 0 while the rain `p` is at most a fifth of the retention `s`. -/
def scs (p s : Nat) : Nat :=
  if 5 * p ≤ s then 0 else (5 * p - s) * (5 * p - s) / (5 * (5 * p + 4 * s))

/-- No more water runs off than falls. -/
theorem scs_le (p s : Nat) : scs p s ≤ p := by
  unfold scs; split
  · omega
  · apply Nat.div_le_of_le_mul
    calc (5 * p - s) * (5 * p - s) ≤ (5 * p + 4 * s) * (5 * p) := Nat.mul_le_mul (by omega) (by omega)
      _ = 5 * (5 * p + 4 * s) * p := by rw [← Nat.mul_assoc, Nat.mul_comm _ 5]

/-- Ground that holds five times the rain or more gives no runoff. -/
theorem scs_holds_all (p s : Nat) (h : s = 10000000) (hp : p ≤ 2000000) : scs p s = 0 := by
  unfold scs; rw [if_pos (by omega)]

/-- Ground that holds nothing gives all rain. -/
theorem scs_holds_nothing (p s : Nat) (h : s = 0) : scs p s = p := by
  subst h; unfold scs; split
  · omega
  · simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
    rw [show 5 * p * (5 * p) = p * (5 * (5 * p)) by grind, Nat.mul_div_cancel _ (by omega)]
