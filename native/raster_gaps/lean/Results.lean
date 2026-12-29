import Asked
import Roots

/-! The statements of Asked.lean are proved. Look.lean of native/sites looks at each of these in the compiled files. -/
theorem Results.under_pos {t m n : ℤ} (h : Asked.quarter t m n) : 1 ≤ Gaps.Vox.under m n := by
  unfold Gaps.Vox.under; split_ifs with g
  · exact le_refl 1
  · rcases h with ⟨hn, ⟨hm, _⟩ | hm⟩
    · exact absurd hm g
    · nlinarith
/-- One term: the whole number in front of √n is c / n times the numbers of all quarters. -/
theorem Results.term {t m n : ℤ} (a b k : ℤ) (h : Asked.quarter t m n) :
    ((Gaps.Vox.lead a b k t m : ℤ) : ℝ) * Real.sqrt n = (2 * (a : ℝ) * ((t : ℝ) / (m : ℝ)) - (2 * (k : ℝ) - 1) * (b : ℝ)) * Asked.weight m n * (Gaps.Vox.under m n : ℤ) := by
  obtain ⟨hn, hm⟩ := h
  have n' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold Gaps.Vox.lead Gaps.Vox.under Asked.weight
  rcases hm with ⟨g, g'⟩ | g
  · subst g; subst g'; simp
  · have m' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have r := Real.mul_self_sqrt n'.le
    have r' : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 n').ne'
    rw [if_neg (by omega), if_neg (by omega)]; push_cast; field_simp
    linear_combination (2 * (a : ℝ) * t - (2 * (k : ℝ) - 1) * b * m) * r
theorem Results.sum_right : Asked.sum_right := by
  intro a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h1 h2 h3 h4
  have e1 := Results.term a b k h1; have e2 := Results.term a b k h2; have e3 := Results.term a b k h3; have e4 := Results.term a b k h4
  have u1 : (0 : ℝ) < (Gaps.Vox.under m1 n1 : ℤ) := by exact_mod_cast (by have := Results.under_pos h1; omega : 0 < Gaps.Vox.under m1 n1)
  have u2 : (0 : ℝ) < (Gaps.Vox.under m2 n2 : ℤ) := by exact_mod_cast (by have := Results.under_pos h2; omega : 0 < Gaps.Vox.under m2 n2)
  have u3 : (0 : ℝ) < (Gaps.Vox.under m3 n3 : ℤ) := by exact_mod_cast (by have := Results.under_pos h3; omega : 0 < Gaps.Vox.under m3 n3)
  have u4 : (0 : ℝ) < (Gaps.Vox.under m4 n4 : ℤ) := by exact_mod_cast (by have := Results.under_pos h4; omega : 0 < Gaps.Vox.under m4 n4)
  have p := mul_pos (mul_pos u1 u2) (mul_pos u3 u4)
  unfold Gaps.Vox.reaches; rw [decide_eq_true_iff]
  have f := (Gaps.four (Gaps.Vox.lead a b k t1 m1 * (Gaps.Vox.under m2 n2 * Gaps.Vox.under m3 n3 * Gaps.Vox.under m4 n4)) n1 (Gaps.Vox.lead a b k t2 m2 * (Gaps.Vox.under m1 n1 * Gaps.Vox.under m3 n3 * Gaps.Vox.under m4 n4)) n2
    (Gaps.Vox.lead a b k t3 m3 * (Gaps.Vox.under m1 n1 * Gaps.Vox.under m2 n2 * Gaps.Vox.under m4 n4)) n3 (Gaps.Vox.lead a b k t4 m4 * (Gaps.Vox.under m1 n1 * Gaps.Vox.under m2 n2 * Gaps.Vox.under m3 n3)) n4
    (by have := h1.1; omega) (by have := h2.1; omega) (by have := h3.1; omega) (by have := h4.1; omega)).2
  rw [← not_lt, f, not_lt]
  have s : ∀ x : ℝ, x = Asked.sum a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 * ((Gaps.Vox.under m1 n1 : ℤ) * (Gaps.Vox.under m2 n2 : ℤ) * ((Gaps.Vox.under m3 n3 : ℤ) * (Gaps.Vox.under m4 n4 : ℤ))) →
      (0 ≤ x ↔ 0 ≤ Asked.sum a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4) := by
    intro x hx; rw [hx]; exact mul_nonneg_iff_of_pos_right p
  apply s; unfold Asked.sum; push_cast
  linear_combination ((Gaps.Vox.under m2 n2 : ℝ) * Gaps.Vox.under m3 n3 * Gaps.Vox.under m4 n4) * e1 + ((Gaps.Vox.under m1 n1 : ℝ) * Gaps.Vox.under m3 n3 * Gaps.Vox.under m4 n4) * e2 +
    ((Gaps.Vox.under m1 n1 : ℝ) * Gaps.Vox.under m2 n2 * Gaps.Vox.under m4 n4) * e3 + ((Gaps.Vox.under m1 n1 : ℝ) * Gaps.Vox.under m2 n2 * Gaps.Vox.under m3 n3) * e4
theorem Results.weight_up {t m n : ℤ} (h : Asked.quarter t m n) : 0 ≤ Asked.weight m n ∧ (m ≠ 0 → 0 < Asked.weight m n) := by
  have n' : (0 : ℝ) < n := by exact_mod_cast (by have := h.1; omega : 0 < n)
  unfold Asked.weight; split_ifs with g
  · exact ⟨le_refl _, fun x => absurd g x⟩
  · have := one_div_pos.2 (Real.sqrt_pos.2 n'); exact ⟨this.le, fun _ => this⟩
theorem Results.falls : Asked.falls := by
  unfold Asked.falls Gaps.Vox.falls; intro a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h
  unfold Gaps.Vox.falls_at; rw [decide_eq_true_iff, or_iff_not_imp_left, not_not]; rintro ⟨_, hb, ⟨h1, h2, h3, h4⟩, le, r⟩
  have q : ∀ {t m n : ℤ}, Gaps.Vox.is_quarter t m n = true → Asked.quarter t m n := by
    intro t m n g; unfold Gaps.Vox.is_quarter at g; rwa [decide_eq_true_iff] at g
  replace h1 := q h1; replace h2 := q h2; replace h3 := q h3; replace h4 := q h4
  rw [Results.sum_right a b _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4] at r ⊢
  have b' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have l : (0 : ℝ) ≤ (h : ℝ) - k := by rw [sub_nonneg]; exact_mod_cast le
  have w := add_nonneg (add_nonneg (add_nonneg (Results.weight_up h1).1 (Results.weight_up h2).1) (Results.weight_up h3).1) (Results.weight_up h4).1
  have := mul_nonneg (mul_nonneg l b'.le) w
  unfold Asked.sum at *; linarith
theorem Results.reached {a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 : ℤ} (hb : 1 ≤ b) (h1 : Asked.quarter t1 m1 n1) (h2 : Asked.quarter t2 m2 n2) (h3 : Asked.quarter t3 m3 n3) (h4 : Asked.quarter t4 m4 n4)
    (o : ¬(m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0)) :
    Gaps.Vox.reaches a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 = true ↔ (k : ℝ) ≤ Asked.value t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 * (a : ℝ) / (b : ℝ) + 1 / 2 := by
  rw [Results.sum_right a b _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4]
  have b' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have w1 := Results.weight_up h1; have w2 := Results.weight_up h2; have w3 := Results.weight_up h3; have w4 := Results.weight_up h4
  have w : 0 < Asked.weight m1 n1 + Asked.weight m2 n2 + Asked.weight m3 n3 + Asked.weight m4 n4 := by
    by_cases g1 : m1 = 0
    · by_cases g2 : m2 = 0
      · by_cases g3 : m3 = 0
        · have := w4.2 fun g4 => o ⟨g1, g2, g3, g4⟩; linarith [w1.1, w2.1, w3.1]
        · have := w3.2 g3; linarith [w1.1, w2.1, w4.1]
      · have := w2.2 g2; linarith [w1.1, w3.1, w4.1]
    · have := w1.2 g1; linarith [w2.1, w3.1, w4.1]
  have e : Asked.sum a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 =
      (Asked.value t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 * (a : ℝ) / (b : ℝ) + 1 / 2 - k) * (2 * b * (Asked.weight m1 n1 + Asked.weight m2 n2 + Asked.weight m3 n3 + Asked.weight m4 n4)) := by
    unfold Asked.sum Asked.value
    generalize (t1 : ℝ) / m1 = v1, (t2 : ℝ) / m2 = v2, (t3 : ℝ) / m3 = v3, (t4 : ℝ) / m4 = v4
    generalize Asked.weight m1 n1 = x1 at *; generalize Asked.weight m2 n2 = x2 at *; generalize Asked.weight m3 n3 = x3 at *; generalize Asked.weight m4 n4 = x4 at *
    have w' := w.ne'; have b'' := b'.ne'; field_simp; ring
  rw [e, mul_nonneg_iff_of_pos_right (by positivity), sub_nonneg]
theorem Results.largest_right : Asked.largest_right := by
  intro a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 _ hb h1 h2 h3 h4 o
  have r := @Results.reached a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 hb h1 h2 h3 h4 o
  have r' := @Results.reached a b (k + 1) t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 hb h1 h2 h3 h4 o
  unfold Gaps.Vox.is_largest; rw [decide_eq_true_iff, r, r', eq_comm, Int.floor_eq_iff]; push_cast; rw [not_le]
