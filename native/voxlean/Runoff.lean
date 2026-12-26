/-- Runoff of a day in micrometres, from the rain and the retention. -/
def runoff (p s : Nat) : Nat :=
  if 5 * p ≤ s then 0 else (5 * p - s) * (5 * p - s) / (5 * (5 * p + 4 * s))

/-- No more water runs off than falls. -/
theorem runoff_le (p s : Nat) : runoff p s ≤ p := by
  unfold runoff; split
  · omega
  · apply Nat.div_le_of_le_mul
    calc (5 * p - s) * (5 * p - s) ≤ (5 * p + 4 * s) * (5 * p) := Nat.mul_le_mul (by omega) (by omega)
      _ = 5 * (5 * p + 4 * s) * p := by rw [← Nat.mul_assoc, Nat.mul_comm _ 5]

/-- More rain never gives less runoff. -/
theorem runoff_mono (p q s : Nat) (h : p ≤ q) : runoff p s ≤ runoff q s := by
  unfold runoff; split
  · omega
  · rw [if_neg (by omega)]
    obtain ⟨x, hx⟩ : ∃ x, 5 * p = x + s := ⟨5 * p - s, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, 5 * q = x + d + s := ⟨5 * q - 5 * p, by omega⟩
    rw [hx, hd, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have hD : 0 < 5 * (x + s + 4 * s) := by omega
    rw [Nat.le_div_iff_mul_le (by omega)]
    apply Nat.le_of_mul_le_mul_right _ hD
    have h1 := Nat.div_mul_le_self (x * x) (5 * (x + s + 4 * s))
    generalize x * x / (5 * (x + s + 4 * s)) = r at *
    calc r * (5 * (x + d + s + 4 * s)) * (5 * (x + s + 4 * s))
        = r * (5 * (x + s + 4 * s)) * (5 * (x + d + s + 4 * s)) := Nat.mul_right_comm ..
      _ ≤ x * x * (5 * (x + d + s + 4 * s)) := Nat.mul_le_mul_right _ h1
      _ ≤ (x + d) * (x + d) * (5 * (x + s + 4 * s)) := by
        have e1 : x * x * (5 * (x + d + s + 4 * s)) = 5 * (x * x * x) + 5 * (x * x * d) + 25 * (x * x * s) := by grind
        have e2 : (x + d) * (x + d) * (5 * (x + s + 4 * s)) = 5 * (x * x * x) + 5 * (x * x * d) + 25 * (x * x * s) + (5 * (x * x * d) + 50 * (x * d * s) + 5 * (d * d * x) + 25 * (d * d * s)) := by grind
        rw [e1, e2]; exact Nat.le_add_right ..
