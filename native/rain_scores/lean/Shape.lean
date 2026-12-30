import Asked
import Height

/-! The shape: how near the gap of the logarithms is, that it is above 0, and the search for the number with 12 g a² = 6 a + 1. -/
namespace Rain
open Real Set MeasureTheory ProbabilityTheory
open Spei (U W)
open Spei.Vox (one36 ln_of past_count wet_count wet_total wet_gap is_under halved shape_of has_shape)

/-! ### The list -/
lemma past_count_eq (l : List ℤ) : past_count l = (l.length : ℤ) := by
  induction l with
  | nil => rfl
  | cons p r ih => rw [past_count, ih]; simp
lemma wet_nil : Asked.wet [] = [] := rfl
lemma wet_cons (p : ℤ) (r : List ℤ) : Asked.wet (p :: r) = if 0 < p then p :: Asked.wet r else Asked.wet r := by
  unfold Asked.wet; rw [List.filter_cons]; simp
lemma wet_count_eq (l : List ℤ) : wet_count l = ((Asked.wet l).length : ℤ) := by
  induction l with
  | nil => rfl
  | cons p r ih => rw [wet_count, wet_cons, ih]; split_ifs <;> simp
lemma wet_total_eq (l : List ℤ) : wet_total l = (Asked.wet l).sum := by
  induction l with
  | nil => rfl
  | cons p r ih => rw [wet_total, wet_cons, ih]; split_ifs <;> simp
lemma wet_pos {l : List ℤ} {p : ℤ} (h : p ∈ Asked.wet l) : p ∈ l ∧ 0 < p := by unfold Asked.wet at h; simpa using List.mem_filter.mp h
lemma wet_gap_near (T c : ℤ) (d : ℝ) (l : List ℤ) (h : ∀ p ∈ Asked.wet l, |(ln_of T (c * p) : ℝ) / W - log ((T : ℝ) / ((c * p : ℤ) : ℝ))| ≤ d) :
    |(wet_gap T c l : ℝ) / W - ((Asked.wet l).map (fun p : ℤ => log ((T : ℝ) / ((c * p : ℤ) : ℝ)))).sum| ≤ (Asked.wet l).length * d := by
  induction l with
  | nil => simp [wet_gap, wet_nil]
  | cons p r ih =>
    rw [wet_gap, wet_cons]; rw [wet_cons] at h
    split_ifs at h ⊢ with k
    · have a := h p (by simp)
      have b := ih (fun q hq => h q (by simp [hq]))
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have e : ∀ u v x y : ℝ, (u + v) / W - (x + y) = (u / W - x) + (v / W - y) := by intro u v x y; ring
      push_cast at a b ⊢; rw [e]
      refine (abs_add_le _ _).trans ?_; linarith
    · exact ih h
lemma logs_sum (T c : ℝ) (hT : 0 < T) (hc : 0 < c) (l : List ℤ) (h : ∀ p ∈ l, 0 < p) :
    (l.map (fun p : ℤ => log (T / ((c : ℝ) * (p : ℝ))))).sum = l.length * log (T / c) - (l.map (fun p : ℤ => log (p : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons p r ih =>
    have p0 : (0:ℝ) < p := by exact_mod_cast h p (by simp)
    rw [List.map_cons, List.sum_cons, ih (fun q hq => h q (by simp [hq])), List.map_cons, List.sum_cons, List.length_cons]
    have : log (T / (c * p)) = log (T / c) - log p := by rw [← div_div, log_div (by positivity) p0.ne']
    rw [this]; push_cast; ring
/-- The mean of the logarithms is below the logarithm of the mean when two totals differ. -/
lemma gap_pos (l : List ℤ) (h : ∀ p ∈ l, 0 < p) (two : ∃ p ∈ l, ∃ r ∈ l, p ≠ r) : 0 < log ((l.sum : ℝ) / l.length) - (l.map (fun p : ℤ => log (p : ℝ))).sum / l.length := by
  obtain ⟨p, hp, r, hr, pr⟩ := two
  have n0 : 0 < (l.length : ℝ) := by exact_mod_cast List.length_pos_of_mem hp
  have s1 : 0 < l.sum := lt_of_lt_of_le (h p hp) (List.single_le_sum (fun q hq => (h q hq).le) p hp)
  have s0 : (0:ℝ) < l.sum := by exact_mod_cast s1
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (l.sum : ℝ) / l.length := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have k : ((l.map (fun p : ℤ => log ((p : ℝ) / m))).sum) < (l.map (fun p : ℤ => (p : ℝ) / m - 1)).sum := by
    refine List.sum_lt_sum _ _ (fun q hq => log_le_sub_one_of_pos (div_pos (by exact_mod_cast h q hq) m0)) ?_
    have : (p : ℝ) ≠ m ∨ (r : ℝ) ≠ m := by
      by_contra c; push Not at c; exact pr (by exact_mod_cast c.1.trans c.2.symm)
    rcases this with t | t
    · exact ⟨p, hp, log_lt_sub_one_of_pos (div_pos (by exact_mod_cast h p hp) m0) (fun e => t (by rwa [div_eq_one_iff_eq m0.ne'] at e))⟩
    · exact ⟨r, hr, log_lt_sub_one_of_pos (div_pos (by exact_mod_cast h r hr) m0) (fun e => t (by rwa [div_eq_one_iff_eq m0.ne'] at e))⟩
  have e1 : ∀ l : List ℤ, (∀ p ∈ l, 0 < p) → (l.map (fun p : ℤ => log ((p : ℝ) / m))).sum = (l.map (fun p : ℤ => log (p : ℝ))).sum - l.length * log m := by
    intro l h; induction l with
    | nil => simp
    | cons q t ih =>
      have q0 : (0:ℝ) < q := by exact_mod_cast h q (by simp)
      rw [List.map_cons, List.sum_cons, ih (fun q hq => h q (by simp [hq])), List.map_cons, List.sum_cons, List.length_cons, log_div q0.ne' m0.ne']; push_cast; ring
  have e2 : ∀ l : List ℤ, (l.map (fun p : ℤ => (p : ℝ) / m - 1)).sum = (l.sum : ℝ) / m - l.length := by
    intro l; induction l with
    | nil => simp
    | cons q t ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons]; push_cast; ring
  have e3 : (l.sum : ℝ) / m - l.length = 0 := by rw [hm]; field_simp; ring
  rw [e1 l h, e2, e3] at k
  rw [← hm, sub_pos, div_lt_iff₀ n0]; linarith

/-! ### Thom's equation -/
lemma root_right {g : ℝ} (g0 : 0 < g) : 0 < (1 + √(1 + 4 * g / 3)) / (4 * g) ∧ 12 * g * ((1 + √(1 + 4 * g / 3)) / (4 * g)) ^ 2 = 6 * ((1 + √(1 + 4 * g / 3)) / (4 * g)) + 1 := by
  have s := Real.sq_sqrt (show 0 ≤ 1 + 4 * g / 3 by positivity)
  have p := Real.sqrt_nonneg (1 + 4 * g / 3)
  generalize √(1 + 4 * g / 3) = R at *
  refine ⟨by positivity, ?_⟩
  field_simp; nlinarith
/-- Up to the root the left side is not larger. -/
lemma up_to_root {g s t : ℝ} (s0 : 0 < s) (es : 12 * g * s ^ 2 = 6 * s + 1) (t0 : 0 ≤ t) : 12 * g * t ^ 2 ≤ 6 * t + 1 ↔ t ≤ s := by
  have k : s ^ 2 * (6 * t + 1 - 12 * g * t ^ 2) = (s - t) * (6 * s * t + s + t) := by linear_combination (-t ^ 2) * es
  have p : 0 < 6 * s * t + s + t := by positivity
  have s2 : 0 < s ^ 2 := by positivity
  constructor
  · intro h; have : 0 ≤ (s - t) * (6 * s * t + s + t) := by rw [← k]; exact mul_nonneg s2.le (by linarith)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left this p)
  · intro h; have : 0 ≤ s ^ 2 * (6 * t + 1 - 12 * g * t ^ 2) := by rw [k]; exact mul_nonneg (by linarith) p.le
    linarith [nonneg_of_mul_nonneg_right this s2]
lemma is_under_iff (G c a : ℤ) (hc : 0 < c) : is_under G c a = true ↔ 12 * ((G : ℝ) / W / c) * ((a : ℝ) / W) ^ 2 ≤ 6 * ((a : ℝ) / W) + 1 := by
  have hW := Spei.W_pos
  have c' : (0:ℝ) < c := by exact_mod_cast hc
  unfold is_under; rw [decide_eq_true_iff, ← Int.cast_le (R := ℝ)]; push_cast; rw [W_one]
  have e1 : 12 * ((G : ℝ) / W / c) * ((a : ℝ) / W) ^ 2 = 12 * (G * (a * a)) / (c * W * W * W) := by field_simp
  have e2 : 6 * ((a : ℝ) / W) + 1 = c * W * (6 * (a * W) + W * W) / (c * W * W * W) := by field_simp
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)]
lemma halved_zero (G c lo hi : ℤ) : halved G c lo hi 0 = lo := by rw [halved]; simp
lemma halved_succ (G c lo hi : ℤ) (n : ℕ) : halved G c lo hi ((n + 1 : ℕ) : ℤ) =
    if is_under G c ((lo + hi) / 2) = true then halved G c ((lo + hi) / 2) hi n else halved G c lo ((lo + hi) / 2) n := by
  rw [halved, dif_neg (by push_cast; omega)]; have : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
  rw [this]
lemma halved_right (G c : ℤ) (n : ℕ) : ∀ lo hi : ℤ, lo < hi → hi - lo ≤ 2 ^ n → is_under G c lo = true → ¬ is_under G c hi = true →
    let a := halved G c lo hi n; lo ≤ a ∧ a < hi ∧ is_under G c a = true ∧ ¬ is_under G c (a + 1) = true := by
  induction n with
  | zero => intro lo hi h1 h2 u v; simp only [Nat.cast_zero, halved_zero]; rw [pow_zero] at h2; have : hi = lo + 1 := by omega
            rw [this] at v; exact ⟨le_refl _, h1, u, v⟩
  | succ n ih =>
    intro lo hi h1 h2 u v; simp only [halved_succ]; rw [pow_succ] at h2
    generalize (2:ℤ) ^ n = b at *
    have m1 : lo ≤ (lo + hi) / 2 := by omega
    have m2 : (lo + hi) / 2 < hi := by omega
    split_ifs with k
    · obtain ⟨x, y, z⟩ := ih ((lo + hi) / 2) hi m2 (by omega) k v; exact ⟨by omega, y, z⟩
    · have m3 : lo < (lo + hi) / 2 := by
        rcases m1.lt_or_eq with t | t
        · exact t
        · rw [← t] at k; exact absurd u k
      obtain ⟨x, y, z⟩ := ih lo ((lo + hi) / 2) m3 (by omega) u k; exact ⟨x, by omega, z⟩

/-- The shape that is worked out is a little below the shape. Where it is not worked out, the shape is below 1 or above 10,000. -/
theorem shape_right (G c : ℤ) (g s : ℝ) (hc : 0 < c) (s0 : 0 < s) (es : 12 * g * s ^ 2 = 6 * s + 1) (hg : |(G : ℝ) / W / c - g| ≤ 1 / 10 ^ 32) :
    (has_shape G c = true → 1 / 30 ≤ (shape_of G c : ℝ) / W ∧ (shape_of G c : ℝ) / W ≤ s ∧ s ≤ (shape_of G c : ℝ) / W * (1 + 1 / 10 ^ 24) ∧ s ≤ 10100) ∧
    (¬ has_shape G c = true → s < 1 ∨ 10000 < s) := by
  have hW := Spei.W_pos
  have u25 := is_under_iff G c (one36 / 25) hc
  have u10001 := is_under_iff G c (10001 * one36) hc
  have v25 : ((one36 / 25 : ℤ) : ℝ) / W = 1 / 25 := by unfold one36 W; norm_num
  have v10001 : ((10001 * one36 : ℤ) : ℝ) / W = 10001 := by push_cast; rw [W_one]; field_simp
  rw [v25] at u25; rw [v10001] at u10001
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ, g' = (G : ℝ) / W / c := ⟨_, rfl⟩
  rw [← hg'] at u25 u10001 hg
  obtain ⟨b1, b2⟩ := abs_le.mp hg
  have small : (1:ℝ) / 10 ^ 32 ≤ 1 / 10 ^ 12 := by norm_num
  unfold has_shape; rw [decide_eq_true_iff]
  constructor
  · rintro ⟨k1, k2⟩
    have k2' : ¬ (12 * g' * 10001 ^ 2 ≤ 6 * 10001 + 1) := fun t => k2 (u10001.mpr t)
    have g1 : 4 / 10 ^ 5 ≤ g' := by push Not at k2'; linarith
    have g2 : 3 / 10 ^ 5 ≤ g := by linarith
    have s1 : s < 10100 := by
      by_contra t; push Not at t
      have := (up_to_root s0 es (t := 10100) (by norm_num)).mpr t
      push Not at k2'; linarith
    have o := one36_pos
    have zero : is_under G c 0 = true := by rw [is_under_iff G c 0 hc]; simp
    obtain ⟨a1, a2, a3, a4⟩ := halved_right G c 140 0 (10001 * one36) (by omega) (by unfold one36; norm_num) zero k2
    unfold shape_of; push_cast at a1 a2 a3 a4 ⊢
    generalize halved G c 0 (10001 * one36) 140 = A at *
    rw [is_under_iff G c A hc, ← hg'] at a3; rw [is_under_iff G c (A + 1) hc, ← hg'] at a4
    have W1 : 1 / W = 1 / 10 ^ 36 := by unfold W; rfl
    have e1 : ((A + 1 : ℤ) : ℝ) / W = (A : ℝ) / W + 1 / 10 ^ 36 := by push_cast; rw [add_div, W1]
    rw [e1] at a4
    obtain ⟨al, hal⟩ : ∃ al : ℝ, al = (A : ℝ) / W := ⟨_, rfl⟩
    rw [← hal] at a3 a4
    have al0 : 0 ≤ al := by rw [hal]; have : (0:ℝ) ≤ A := by exact_mod_cast a1
                            positivity
    have al25 : 1 / 26 ≤ al := by
      by_contra t; push Not at t
      refine a4 ?_
      have k1' := u25.mp k1
      have g0 : 0 < g' := by linarith
      have : (al + 1 / 10 ^ 36) ^ 2 ≤ (1 / 25) * (al + 1 / 10 ^ 36) := by nlinarith [show (1:ℝ) / 26 + 1 / 10 ^ 36 ≤ 1 / 25 by norm_num, show (0:ℝ) < 1 / 10 ^ 36 by positivity]
      have p1 : 0 ≤ al + 1 / 10 ^ 36 := by positivity
      have q1 : al + 1 / 10 ^ 36 ≤ 1 / 25 := by linarith [show (1:ℝ) / 26 + 1 / 10 ^ 36 ≤ 1 / 25 by norm_num]
      generalize al + 1 / 10 ^ 36 = v at *
      have h1 : 12 * g' * v ^ 2 ≤ 12 * g' * (1 / 25 * v) := mul_le_mul_of_nonneg_left this (by linarith)
      have h2 : 12 * g' * (1 / 25 * v) = 25 * v * (12 * g' * (1 / 25) ^ 2) := by ring
      have h3 := mul_le_mul_of_nonneg_left k1' (show 0 ≤ 25 * v by linarith)
      nlinarith
    -- the shape a little below
    have dv := Spei.div_near A 10000000000000000000000000 (by norm_num)
    obtain ⟨be, hbe⟩ : ∃ be : ℝ, be = ((A : ℝ) - ((A / 10000000000000000000000000 : ℤ) : ℝ) - 1) / W := ⟨_, rfl⟩
    have dv' := abs_le.mp dv
    push_cast at dv'
    have f1 : be ≤ al * (1 - 1 / 10 ^ 25) := by
      rw [hbe, hal, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hW]; linarith [dv'.1]
    have f2 : al * (1 - 1 / 10 ^ 25) - 2 / 10 ^ 36 ≤ be := by
      have : al * (1 - 1 / 10 ^ 25) - 2 / 10 ^ 36 = ((A : ℝ) * (1 - 1 / 10 ^ 25) - 2) / W := by rw [hal, sub_div]; unfold W; ring
      rw [this, hbe, div_le_div_iff_of_pos_right hW]; linarith [dv'.2]
    rw [← hbe]
    have t1 : al * (1 - 1 / 10 ^ 25) ≤ s := by
      refine (up_to_root s0 es (by nlinarith [show (0:ℝ) ≤ 1 - 1 / 10 ^ 25 by norm_num])).mp ?_
      have g3 : g * (1 - 1 / 10 ^ 25) ≤ g' := by linarith [show (3:ℝ) / 10 ^ 5 * (1 / 10 ^ 25) ≥ 1 / 10 ^ 32 by norm_num, mul_le_mul_of_nonneg_right g2 (show (0:ℝ) ≤ 1 / 10 ^ 25 by positivity)]
      have x0 : (0:ℝ) ≤ 1 - 1 / 10 ^ 25 := by norm_num
      have x1 : (1:ℝ) - 1 / 10 ^ 25 ≤ 1 := by norm_num
      generalize (1:ℝ) - 1 / 10 ^ 25 = v at *
      calc 12 * g * (al * v) ^ 2 = (12 * (g * v) * al ^ 2) * v := by ring
        _ ≤ (12 * g' * al ^ 2) * v := by gcongr
        _ ≤ (6 * al + 1) * v := by gcongr
        _ ≤ _ := by linarith
    have t2 : s ≤ (al + 1 / 10 ^ 36) * (1 + 1 / 10 ^ 25) := by
      by_contra t; push Not at t
      have q := (up_to_root s0 es (t := (al + 1 / 10 ^ 36) * (1 + 1 / 10 ^ 25)) (by positivity)).mpr t.le
      refine a4 ?_
      have g3 : g' ≤ g * (1 + 1 / 10 ^ 25) := by linarith [show (3:ℝ) / 10 ^ 5 * (1 / 10 ^ 25) ≥ 1 / 10 ^ 32 by norm_num, mul_le_mul_of_nonneg_right g2 (show (0:ℝ) ≤ 1 / 10 ^ 25 by positivity)]
      have x1 : (1:ℝ) ≤ 1 + 1 / 10 ^ 25 := by norm_num
      have p1 : 0 ≤ al + 1 / 10 ^ 36 := by positivity
      generalize al + 1 / 10 ^ 36 = y at *
      generalize (1:ℝ) + 1 / 10 ^ 25 = v at *
      have h1 : 12 * g' * y ^ 2 * v ≤ (12 * (g * v) * y ^ 2) * v := by gcongr
      have h2 : (12 * (g * v) * y ^ 2) * v = 12 * g * (y * v) ^ 2 := by ring
      have h3 : 12 * g' * y ^ 2 * v ≤ (6 * y + 1) * v := by nlinarith
      exact le_of_mul_le_mul_right h3 (by linarith)
    refine ⟨by linarith [show (1:ℝ) / 26 * (1 - 1 / 10 ^ 25) - 2 / 10 ^ 36 ≥ 1 / 30 by norm_num, mul_le_mul_of_nonneg_right al25 (show (0:ℝ) ≤ 1 - 1 / 10 ^ 25 by norm_num)], f1.trans t1, ?_, s1.le⟩
    refine t2.trans ?_
    have h1 : (al * (1 - 1 / 10 ^ 25) - 2 / 10 ^ 36) * (1 + 1 / 10 ^ 24) ≤ be * (1 + 1 / 10 ^ 24) := mul_le_mul_of_nonneg_right f2 (by positivity)
    refine le_trans ?_ h1
    have h2 : (al * (1 - 1 / 10 ^ 25) - 2 / 10 ^ 36) * (1 + 1 / 10 ^ 24) - (al + 1 / 10 ^ 36) * (1 + 1 / 10 ^ 25)
        = al * ((1 - 1 / 10 ^ 25) * (1 + 1 / 10 ^ 24) - (1 + 1 / 10 ^ 25)) - (2 / 10 ^ 36 * (1 + 1 / 10 ^ 24) + 1 / 10 ^ 36 * (1 + 1 / 10 ^ 25)) := by ring
    have h3 : (1:ℝ) / 26 * ((1 - 1 / 10 ^ 25) * (1 + 1 / 10 ^ 24) - (1 + 1 / 10 ^ 25)) - (2 / 10 ^ 36 * (1 + 1 / 10 ^ 24) + 1 / 10 ^ 36 * (1 + 1 / 10 ^ 25)) ≥ 0 := by norm_num
    have h4 := mul_le_mul_of_nonneg_right al25 (show (0:ℝ) ≤ (1 - 1 / 10 ^ 25) * (1 + 1 / 10 ^ 24) - (1 + 1 / 10 ^ 25) by norm_num)
    linarith
  · intro k
    by_cases k1 : is_under G c (one36 / 25) = true
    · right
      have k2 : is_under G c (10001 * one36) = true := by by_contra t; exact k ⟨k1, t⟩
      have k3 := u10001.mp k2
      by_contra t; push Not at t
      have : 12 * g * 10000 ^ 2 ≥ 6 * 10000 + 1 := by
        rcases t.lt_or_eq with t | t
        · by_contra q; push Not at q; linarith [(up_to_root s0 es (t := 10000) (by norm_num)).mp q.le]
        · rw [t] at es; linarith
      linarith
    · left
      have k3 : ¬ _ := fun t => k1 (u25.mpr t)
      push Not at k3
      by_contra t; push Not at t
      have := (up_to_root s0 es (t := 1) (by norm_num)).mpr t
      linarith
end Rain
