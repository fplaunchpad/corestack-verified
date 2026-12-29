import Asked
import Tanh

/-! The statements of Asked.lean are proved. Look.lean of native/sites looks at each of these in the compiled files. -/
theorem Results.kernel_between : Asked.kernel_between := fun n m a b h => Values.between n m a b h.1 h.2.1 h.2.2.1 h.2.2.2.1
theorem Results.kernel_right : Asked.kernel_right := fun n m a b h e => le_antisymm (Results.kernel_between n m a b h).1 (e ▸ (Results.kernel_between n m a b h).2)
theorem Results.kernel_open : Asked.kernel_open := fun n m a b h d => Values.open_close n m a b h.1 h.2.1 h.2.2.1 h.2.2.2.1 d
theorem Results.kernel_far : Asked.kernel_far := by
  intro n m a b h
  have f : Values.Vox.far n m = true := by unfold Values.Vox.far; rw [decide_eq_true_iff]; nlinarith
  unfold Values.Vox.low_figure Values.Vox.high_figure; rw [if_pos f, if_pos f]
theorem Results.tanh_grows : Asked.tanh_grows := ⟨Values.tanh_lt, Real.tanh_lt_one, Values.tanh_square⟩
theorem Results.kernel_range : Asked.kernel_range := by
  intro n m a b h e
  have a' : (0 : ℝ) < a := by exact_mod_cast h.2.1
  have b' : (0 : ℝ) < b := by exact_mod_cast h.2.2.2.1
  have t0 := Values.tanh_square ((n : ℝ) / m)
  have t1 := (Real.tanh_lt_one (((n : ℝ) / m) ^ 2)).le
  rw [Results.kernel_right n m a b h e]; unfold Asked.nearest Asked.kernel
  refine ⟨Int.floor_nonneg.2 (by positivity), Int.floor_le_floor ?_⟩
  have := Values.scaled_le _ _ a b h.2.1 h.2.2.2.1 t1; rw [one_mul] at this; linarith
theorem Results.kernel_grows : Asked.kernel_grows := by
  intro n m p q a b h h' le e e'
  rw [Results.kernel_right n m a b h e, Results.kernel_right p q a b h' e']; unfold Asked.nearest Asked.kernel
  exact Int.floor_le_floor (by linarith [Values.scaled_le _ _ a b h.2.1 h.2.2.2.1 (Values.tanh_le _ _ le)])
theorem Results.root_right : Asked.root_right := fun a b d g u k ha hb hg hu => Values.root_right a b d g u k ha hb hg hu
