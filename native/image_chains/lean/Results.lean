import Asked
import Pair

/-! The statements of Asked.lean are proved. Look.lean of native/sites looks at each of these in the compiled files. -/
theorem Results.pair_between : Asked.pair_between := by
  intro n m p q a b h
  obtain ⟨x, y, lo, _, _, e, hi, _⟩ := Values.pair_ends n m p q a b h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  exact ⟨by rw [e]; exact Int.floor_le_floor (by unfold Asked.half_sum; linarith), hi⟩
theorem Results.pair_right : Asked.pair_right := fun n m p q a b h e =>
  le_antisymm (Results.pair_between n m p q a b h).1 (e ▸ (Results.pair_between n m p q a b h).2)
theorem Results.pair_open : Asked.pair_open := by
  intro n m p q a b h d
  have w := Results.pair_between n m p q a b h
  obtain ⟨x, y, lo, up, gap, e, _, top⟩ := Values.pair_ends n m p q a b h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have lt := lt_of_le_of_ne (w.1.trans w.2) d
  have f1 := Int.lt_floor_add_one (x + 1 / 2)
  have f2 : ((⌊x + 1 / 2⌋ : ℝ)) + 1 ≤ y + 1 / 2 := by
    have : ⌊x + 1 / 2⌋ + 1 ≤ ⌊y + 1 / 2⌋ := by omega
    exact le_trans (by exact_mod_cast this) (Int.floor_le _)
  refine ⟨⌊x + 1 / 2⌋, ?_⟩; unfold Asked.half_sum; rw [abs_le]; constructor <;> linarith
theorem Results.pair_of_one : Asked.pair_of_one := by
  intro n m a b h e
  rw [Results.pair_right n m n m a b h e]; unfold Asked.half_sum; congr 1; ring
theorem Results.order_kept : Asked.order_kept := by
  intro n m p q
  exact ⟨Values.tanh_le _ _, fun h => by by_contra k; exact absurd h (not_le.2 (Values.tanh_lt _ _ (not_le.1 k)))⟩
