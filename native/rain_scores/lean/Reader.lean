import Closing

/-! No other answer is right, and the laws for a reader. All of them come from answer_right: they speak of H and of the nearest whole number, and not of the bounds. -/
namespace Rain
open Real Set MeasureTheory ProbabilityTheory
open Spei (W bell N h)
open Spei.Vox (is_question is_answer is_index is_open no_shape past_count wet_count given all_times both_scored edge_top is_dry is_more is_one is_times missed_at reached_at)

/-! ### One answer -/
/-- From one edge to the next N grows by more than 10^-12, as far as 6 on both sides. -/
lemma step_up {u v : ℝ} (d : u + 1 / 1000 ≤ v) (hu : -(6001 / 1000) ≤ u) (hv : u + 1 / 1000 ≤ 6001 / 1000) : N u + 2 / 10 ^ 12 ≤ N v := by
  have c := intervalIntegral.integral_mono_on (a := u) (b := u + 1 / 1000) (by linarith) (_root_.intervalIntegrable_const (c := 1 / 10 ^ 8)) (Spei.bell_integrable.intervalIntegrable) (g := bell) (fun t ht => by
    have b1 : t ^ 2 ≤ (6001 / 1000) ^ 2 := by rw [sq_le_sq, abs_of_pos (by norm_num : (0:ℝ) < 6001 / 1000), abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have b2 : exp (-(181 / 10)) ≤ bell t := by unfold bell; exact exp_le_exp.mpr (by nlinarith)
    refine le_trans ?_ b2
    rw [exp_neg, one_div]; refine inv_anti₀ (exp_pos _) ?_
    have : exp (181 / 10) ≤ exp 1 ^ 18 * exp (1 / 10) := by rw [← exp_nat_mul, ← exp_add]; norm_num
    have b3 : exp (1 / 10) ≤ 6 / 5 := by
      have := exp_bound_div_one_sub_of_interval (x := (1:ℝ) / 10) (by norm_num) (by norm_num); linarith [show (1:ℝ) / (1 - 1 / 10) ≤ 6 / 5 by norm_num]
    have b4 : exp 1 ^ 18 ≤ 2.7182818286 ^ 18 := by gcongr; exact exp_one_lt_d9.le
    calc exp (181 / 10) ≤ 2.7182818286 ^ 18 * (6 / 5) := this.trans (mul_le_mul b4 b3 (exp_pos _).le (by norm_num))
      _ ≤ _ := by norm_num)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at c
  have g : Spei.G (u + 1 / 1000) - Spei.G u = ∫ t in u..(u + 1 / 1000), bell t := by
    unfold Spei.G; exact intervalIntegral.integral_interval_sub_left Spei.bell_integrable.intervalIntegrable Spei.bell_integrable.intervalIntegrable
  have hh : h ≤ 2 := by unfold h; rw [Real.sqrt_le_left (by norm_num)]; have := Real.pi_lt_four; linarith
  have h0 := Spei.h_pos
  have m := N_grows.monotone d
  refine le_trans ?_ m
  rw [Spei.N_eq, Spei.N_eq, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  nlinarith
lemma edges_apart {a b i j : ℤ} (a0 : 0 < a) (ab : a ≤ 1000 * b) (h : i < j) : Asked.edge a b i + 1 / 1000 ≤ Asked.edge a b j := by
  have a' : (0:ℝ) < a := by exact_mod_cast a0
  have ab' : (a:ℝ) ≤ 1000 * b := by exact_mod_cast ab
  have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  have b' : (0:ℝ) < b := by linarith
  unfold Asked.edge
  rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  nlinarith
lemma open_within {a b x many wet lng k : ℤ} (a0 : 0 < a) (h1 : ¬ reached_at a b x many wet lng k = true) (h2 : ¬ missed_at a b x many wet lng k = true) :
    -6 ≤ Asked.edge a b k ∧ Asked.edge a b k ≤ 6 := by
  unfold reached_at at h1; unfold missed_at at h2; simp only [decide_eq_true_iff] at h1 h2
  rw [not_or, not_and] at h1 h2
  have a' : (0:ℝ) < ((2 * a : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * a)
  rw [edge_eq, le_div_iff₀ a', div_le_iff₀ a']
  constructor
  · exact_mod_cast (by omega : -6 * (2 * a) ≤ edge_top b k)
  · exact_mod_cast (by omega : edge_top b k ≤ 6 * (2 * a))
/-- An index and an open edge do not go together. -/
lemma not_both {a b x : ℤ} {l : List ℤ} {k j : ℤ} (q : is_question a b x l = true) (ab : a ≤ 1000 * b) (hs : ¬ no_shape x l = true) (hk : is_index a b x l k = true) (hj : is_open a b x l j = true) : False := by
  have n := numbers q
  obtain ⟨⟨a1, a2, -, -⟩, -⟩ := (question_right a b x l).mp q
  have a0 : 0 < a := by omega
  have c := compared n hs
  unfold is_index at hk; unfold is_open at hj; rw [decide_eq_true_iff] at hk hj
  have u := reached_right c a0 a2 hk.1
  have v := missed_right c a0 a2 hk.2
  obtain ⟨o1, o2⟩ := abs_le.mp (open_right c a0 a2 hj.1 hj.2)
  obtain ⟨w1, w2⟩ := open_within a0 hj.1 hj.2
  have e : (1:ℝ) / 1000000000000 = 1 / 10 ^ 12 := by norm_num
  have e2 : (2:ℝ) / 10 ^ 12 = 1 / 10 ^ 12 + 1 / 10 ^ 12 := by norm_num
  have e3 : (0:ℝ) < 1 / 10 ^ 12 := by positivity
  rcases lt_trichotomy j k with t | t | t
  · have := step_up (edges_apart a0 ab t) (by linarith) (by linarith); linarith
  · subst t; exact hj.1 hk.1
  · rcases lt_or_eq_of_le (show k + 1 ≤ j by omega) with s | s
    · have d := edges_apart a0 ab s
      have s1 := step_up (u := Asked.edge a b j - 1 / 1000) (v := Asked.edge a b j) (by linarith) (by linarith) (by linarith)
      have s2 := N_grows.monotone (show Asked.edge a b (k + 1) ≤ Asked.edge a b j - 1 / 1000 by linarith)
      linarith
    · subst s; exact hj.2 hk.2
lemma index_of {a b x : ℤ} {l : List ℤ} {k : ℤ} (q : is_question a b x l = true) (h : is_answer a b x l k 0 = true) : ∃ z : ℝ, N z = Asked.H x l ∧ k = Asked.nearest (z * (a : ℝ) / (b : ℝ)) := by
  rcases answer_right a b x l k 0 q h with ⟨-, p⟩ | ⟨w, -⟩
  · exact p
  · omega
theorem one_right : Asked.one_right := by
  intro a b x l k why m how q ab h1 h2
  have g1 := h1; have g2 := h2
  unfold is_answer at g1 g2; rw [decide_eq_true_iff] at g1 g2
  split_ifs at g1 g2 with u v v
  · subst u; subst v
    obtain ⟨z, hz, e⟩ := index_of q h1
    obtain ⟨y, hy, f⟩ := index_of q h2
    refine ⟨rfl, fun _ => ?_⟩
    rw [e, f, N_grows.injective (hz.trans hy.symm)]
  · exfalso; obtain ⟨j, hj⟩ := some_open_in _ _ _ (le_refl _) (g2.2.resolve_left g1.1); exact not_both q ab g1.1 g1.2 hj
  · exfalso; obtain ⟨j, hj⟩ := some_open_in _ _ _ (le_refl _) (g1.2.resolve_left g2.1); exact not_both q ab g2.1 g2.2 hj
  · exact ⟨g1.1.trans g2.1.symm, fun t => absurd t u⟩

/-! ### For a reader -/
/-- A larger H never has a smaller index. -/
lemma index_grows {a b x y : ℤ} {l r : List ℤ} {k m : ℤ} (q : is_question a b x l = true) (p : is_question a b y r = true) (g : Asked.H x l ≤ Asked.H y r) (h1 : is_answer a b x l k 0 = true)
    (h2 : is_answer a b y r m 0 = true) : k ≤ m := by
  obtain ⟨z, hz, e⟩ := index_of q h1
  obtain ⟨w, hw, f⟩ := index_of p h2
  obtain ⟨⟨a1, -, b1, -⟩, -⟩ := (question_right a b x l).mp q
  have a' : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have b' : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [← hz, ← hw] at g
  have zw := N_grows.le_iff_le.mp g
  rw [e, f]; unfold Asked.nearest; exact Int.floor_le_floor (by gcongr)
lemma dry_part {x : ℤ} {l : List ℤ} (n : Numbers x l) : 0 ≤ Asked.dry l ∧ Asked.dry l ≤ 1 := by
  have w' : (0:ℝ) < wet_count l := by exact_mod_cast n.c0
  have wm : (wet_count l:ℝ) ≤ past_count l := by exact_mod_cast n.cm
  have e : Asked.dry l = ((past_count l : ℝ) - wet_count l) / past_count l := by unfold Asked.dry; rw [past_count_eq, wet_count_eq]; push_cast; rfl
  rw [e]; exact ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
lemma G_part {x : ℤ} {l : List ℤ} (n : Numbers x l) : 0 ≤ Asked.G x l ∧ Asked.G x l ≤ 1 := by
  rcases lt_or_ge 0 x with h | h
  · rw [G_is_P n h]; exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  · unfold Asked.G; rw [if_neg (by omega)]; exact ⟨le_refl _, zero_le_one⟩
theorem more_right : Asked.more_right := by
  intro a b x y l k m q p xy h1 h2
  refine index_grows q p ?_ h1 h2
  have n := numbers q; have n' := numbers p
  have g : Asked.G x l ≤ Asked.G y l := by
    rcases lt_or_ge 0 x with h | h
    · rw [(gamma_right a b x l q).2.2.2 h, (gamma_right a b y l p).2.2.2 (by omega)]
      exact monotone_cdf _ (by exact_mod_cast xy)
    · have : Asked.G x l = 0 := by unfold Asked.G; rw [if_neg (by omega)]
      rw [this]; exact (G_part n').1
  have d := (dry_part n).2
  unfold Asked.H; gcongr
theorem dry_right : Asked.dry_right := by
  intro a b x l k m q p h1 h2
  refine index_grows q p ?_ h1 h2
  have n := numbers q
  have w : Asked.wet (0 :: l) = Asked.wet l := by rw [wet_cons, if_neg (by omega)]
  have G' : Asked.G x (0 :: l) = Asked.G x l := by unfold Asked.G Asked.shape Asked.g Asked.mean; rw [w]
  have w' : (0:ℝ) < (Asked.wet l).length := by have := n.c0; rw [wet_count_eq] at this; exact_mod_cast this
  have wm : ((Asked.wet l).length : ℝ) ≤ l.length := by exact_mod_cast List.length_filter_le _ _
  have d : Asked.dry l ≤ Asked.dry (0 :: l) := by
    unfold Asked.dry; rw [w, List.length_cons]; push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have g := (G_part n).2
  have : Asked.dry l + (1 - Asked.dry l) * Asked.G x l ≤ Asked.dry (0 :: l) + (1 - Asked.dry (0 :: l)) * Asked.G x l := by nlinarith
  unfold Asked.H; rw [G']; gcongr
lemma wet_times (c : ℤ) (c0 : 0 < c) (l : List ℤ) : Asked.wet (l.map (fun p : ℤ => c * p)) = (Asked.wet l).map (fun p : ℤ => c * p) := by
  induction l with
  | nil => rfl
  | cons p r ih =>
    rw [List.map_cons, wet_cons, wet_cons, ih]
    have : 0 < c * p ↔ 0 < p := by constructor <;> intro h
                                   · exact pos_of_mul_pos_right h c0.le
                                   · exact mul_pos c0 h
    by_cases h : 0 < p
    · rw [if_pos h, if_pos (this.mpr h), List.map_cons]
    · rw [if_neg h, if_neg (fun t => h (this.mp t))]
lemma sum_times (c : ℤ) (l : List ℤ) : (l.map (fun p : ℤ => c * p)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons p r ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih]; ring
lemma logs_times (c : ℤ) (c0 : 0 < c) (l : List ℤ) (h : ∀ p ∈ l, 0 < p) :
    ((l.map (fun p : ℤ => c * p)).map (fun p : ℤ => log (p : ℝ))).sum = l.length * log c + (l.map (fun p : ℤ => log (p : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons p r ih =>
    have p0 : (p:ℝ) ≠ 0 := by have := h p (by simp); exact_mod_cast this.ne'
    have c' : (c:ℝ) ≠ 0 := by exact_mod_cast c0.ne'
    rw [List.map_cons, List.map_cons, List.sum_cons, ih (fun q hq => h q (by simp [hq])), List.map_cons, List.sum_cons, List.length_cons, Int.cast_mul, log_mul c' p0]; push_cast; ring
theorem times_right : Asked.times_right := by
  intro a b x c l k m c0 q p h1 h2
  have n := numbers q
  have c' : (0:ℝ) < c := by exact_mod_cast c0
  have w' : (0:ℝ) < (Asked.wet l).length := by have := n.c0; rw [wet_count_eq] at this; exact_mod_cast this
  have t' : (0:ℝ) < (Asked.wet l).sum := by have := n.t0; rw [wet_total_eq] at this; exact_mod_cast this
  have len : (Asked.wet (l.map (fun p : ℤ => c * p))).length = (Asked.wet l).length := by rw [wet_times c c0, List.length_map]
  have me : Asked.mean (l.map (fun p : ℤ => c * p)) = c * Asked.mean l := by unfold Asked.mean; rw [len, wet_times c c0, sum_times]; push_cast; ring
  have m0 : 0 < Asked.mean l := by unfold Asked.mean; positivity
  have ge : Asked.g (l.map (fun p : ℤ => c * p)) = Asked.g l := by
    unfold Asked.g; rw [me, len, wet_times c c0, logs_times c c0 _ (fun p h => (wet_pos h).2), log_mul c'.ne' m0.ne', add_div, mul_div_cancel_left₀ _ w'.ne']; ring
  have se : Asked.shape (l.map (fun p : ℤ => c * p)) = Asked.shape l := by unfold Asked.shape; rw [ge]
  have de : Asked.dry (l.map (fun p : ℤ => c * p)) = Asked.dry l := by unfold Asked.dry; rw [len, List.length_map]
  have xe : (0 < c * x) = (0 < x) := by
    refine propext ⟨fun h => pos_of_mul_pos_right h c0.le, fun h => mul_pos c0 h⟩
  have Ge : Asked.G (c * x) (l.map (fun p : ℤ => c * p)) = Asked.G x l := by
    unfold Asked.G; rw [se, me]; simp only [xe]
    have : Asked.shape l * ((c * x : ℤ) : ℝ) / (c * Asked.mean l) = Asked.shape l * (x : ℝ) / Asked.mean l := by push_cast; field_simp
    rw [this]
  have He : Asked.H (c * x) (l.map (fun p : ℤ => c * p)) = Asked.H x l := by unfold Asked.H; rw [de, Ge]
  exact le_antisymm (index_grows q p He.ge h1 h2) (index_grows p q He.le h2 h1)

/-! ### In the words of ../proved_spec.ml -/
lemma all_times_eq (c : ℤ) (l : List ℤ) : all_times c l = l.map (fun p : ℤ => c * p) := by
  induction l with
  | nil => rw [all_times]; rfl
  | cons p r ih => rw [all_times]; simp only [List.map_cons, ih]
theorem vox_right : Asked.vox_right := by
  refine ⟨fun a b x l k why m how => ?_, fun a b x y l k m => ?_, fun a b x l k m => ?_, fun a b x c l k m => ?_⟩
  · unfold is_one; rw [decide_eq_true_iff]
    by_cases h : is_question a b x l = true ∧ a ≤ 1000 * b ∧ is_answer a b x l k why = true ∧ is_answer a b x l m how = true
    · right; have := one_right a b x l k why m how h.1 h.2.1 h.2.2.1 h.2.2.2; tauto
    · left; tauto
  · unfold is_more both_scored; simp only [decide_eq_true_iff]
    by_cases h : is_question a b x l = true ∧ is_question a b y l = true ∧ is_answer a b x l k 0 = true ∧ is_answer a b y l m 0 = true
    · by_cases g : y < x
      · tauto
      · have := more_right a b x y l k m h.1 h.2.1 (not_lt.mp g) h.2.2.1 h.2.2.2; tauto
    · tauto
  · unfold is_dry both_scored; simp only [decide_eq_true_iff]
    by_cases h : is_question a b x l = true ∧ is_question a b x (0 :: l) = true ∧ is_answer a b x l k 0 = true ∧ is_answer a b x (0 :: l) m 0 = true
    · have := dry_right a b x l k m h.1 h.2.1 h.2.2.1 h.2.2.2; tauto
    · tauto
  · unfold is_times both_scored; simp only [decide_eq_true_iff, all_times_eq]
    by_cases h : is_question a b x l = true ∧ is_question a b (c * x) (l.map (fun p : ℤ => c * p)) = true ∧ is_answer a b x l k 0 = true ∧ is_answer a b (c * x) (l.map (fun p : ℤ => c * p)) m 0 = true
    · by_cases g : c ≤ 0
      · tauto
      · have := times_right a b x c l k m (not_le.mp g) h.1 h.2.1 h.2.2.1 h.2.2.2; tauto
    · tauto
end Rain
