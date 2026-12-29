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
theorem Results.bands_right : Asked.bands_right := by
  intro p s q r hs hr
  have s' : (0 : ℝ) < s := by exact_mod_cast hs
  have r' : (0 : ℝ) < r := by exact_mod_cast hr
  have g : (0 : ℝ) < (s : ℝ) * r := mul_pos s' r'
  have l : (Values.Vox.top_less p s q r : ℝ) = ((p : ℝ) / s - (q : ℝ) / r) * ((s : ℝ) * r) := by unfold Values.Vox.top_less; push_cast; field_simp
  have m : (Values.Vox.top_plus p s q r : ℝ) = ((p : ℝ) / s + (q : ℝ) / r) * ((s : ℝ) * r) := by unfold Values.Vox.top_plus; push_cast; field_simp
  have w : (Values.Vox.top_wide p s r : ℝ) = (2 * ((p : ℝ) / s) + 1) * ((s : ℝ) * r) := by unfold Values.Vox.top_wide; push_cast; field_simp
  have b : (Values.Vox.low_both s r : ℝ) = (s : ℝ) * r := by unfold Values.Vox.low_both; push_cast; rfl
  have u : (Values.Vox.top_square p s q r : ℝ) = Asked.under_root p s q r * ((s : ℝ) * r) ^ 2 := by
    unfold Values.Vox.top_square Asked.under_root; push_cast; rw [w, l, b]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l, m]; unfold Asked.apart; exact mul_div_mul_right _ _ g.ne'
  · rw [← Int.cast_eq_zero (α := ℝ), m]; exact ⟨fun h => (mul_eq_zero.1 h).resolve_right g.ne', fun h => by rw [h, zero_mul]⟩
  · rw [w, b]; exact mul_div_cancel_right₀ _ g.ne'
  · rw [u, b]; exact mul_div_cancel_right₀ _ (pow_pos g 2).ne'
  · rw [← Int.cast_lt_zero (R := ℝ), u]; exact ⟨fun h => by by_contra n; exact absurd h (not_lt.2 (mul_nonneg (not_lt.1 n) (pow_pos g 2).le)), fun h => mul_neg_of_neg_of_pos h (pow_pos g 2)⟩
  · unfold Values.Vox.low_both; exact mul_pos hs hr
theorem Results.kernel_of_bands : Asked.kernel_of_bands := by
  intro p s q r a b hs hr h e
  rw [Results.kernel_right _ _ a b h e]; unfold Asked.kernel; rw [(Results.bands_right p s q r hs hr).1]
theorem Results.root_of_bands : Asked.root_of_bands := by
  intro p s q r a b k hs hr ha hb hu
  obtain ⟨_, _, w, u, n, g⟩ := Results.bands_right p s q r hs hr
  have := Results.root_right a b (Values.Vox.top_wide p s r) (Values.Vox.low_both s r) (Values.Vox.top_square p s q r) k ha hb g (not_lt.1 fun h => absurd (n.1 h) (not_lt.2 hu))
  rwa [w, u] at this
