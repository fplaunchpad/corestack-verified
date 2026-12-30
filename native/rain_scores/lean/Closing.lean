import Shape
import Bell

/-! The two sides compared: the index is right, and an edge that is open is near. The premises in plain words stand first. -/
namespace Rain
open Real Set MeasureTheory ProbabilityTheory
open scoped Pointwise
open Spei (U W N)
open Spei.Vox (one36 past_count wet_count wet_total wet_gap shape_of has_shape ln_long ln_gamma given half_a half_b slack share_ln is_at_most is_above reached_by missed_by
  edge_top reached_at missed_at is_index is_open no_shape some_open is_answer is_scale larger smaller most least wet_smaller wet_least is_past is_question)

/-! ### The premise -/
lemma least_iff (l : List ℤ) : 0 ≤ least l ↔ ∀ p ∈ l, 0 ≤ p := by
  induction l with
  | nil => simp [least]
  | cons p r ih => rw [least, List.forall_mem_cons, ← ih]; unfold smaller; split_ifs <;> omega
lemma most_iff (n : ℤ) (h : 0 ≤ n) (l : List ℤ) : most l ≤ n ↔ ∀ p ∈ l, p ≤ n := by
  induction l with
  | nil => simpa [most] using h
  | cons p r ih => rw [most, List.forall_mem_cons, ← ih]; unfold larger; split_ifs <;> omega
lemma most_in (l : List ℤ) : most l = 0 ∨ most l ∈ l := by
  induction l with
  | nil => simp [most]
  | cons p r ih =>
    rw [most]; unfold larger; split_ifs
    · rcases ih with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    · exact .inr List.mem_cons_self
lemma wet_least_in (l : List ℤ) : (wet_least l = 0 ∧ ∀ p ∈ l, p ≤ 0) ∨ (0 < wet_least l ∧ wet_least l ∈ l ∧ ∀ p ∈ l, 0 < p → wet_least l ≤ p) := by
  induction l with
  | nil => simp [wet_least]
  | cons p r ih =>
    rw [wet_least]; simp only [List.forall_mem_cons]; rw [List.mem_cons]; unfold wet_smaller smaller
    rcases ih with ⟨h, k⟩ | ⟨h, k, m⟩
    · rw [h]; by_cases p0 : p ≤ 0
      · left; rw [if_pos p0]; exact ⟨rfl, p0, k⟩
      · right; rw [if_neg p0, if_pos (le_refl _)]; exact ⟨by omega, .inl rfl, fun _ => le_refl _, fun q hq q0 => absurd (k q hq) (by omega)⟩
    · right; by_cases p0 : p ≤ 0
      · rw [if_pos p0]; exact ⟨h, .inr k, fun q => absurd p0 (by omega), m⟩
      · rw [if_neg p0, if_neg (by omega)]; split_ifs with c
        · exact ⟨by omega, .inl rfl, fun _ => le_refl _, fun q hq q0 => c.le.trans (m q hq q0)⟩
        · exact ⟨h, .inr k, fun _ => by omega, m⟩
theorem question_right : Asked.question_right := by
  intro a b x l
  unfold is_question is_scale is_past
  simp only [decide_eq_true_iff]
  rw [least_iff, most_iff _ (by norm_num), past_count_eq]
  have two : (0 < wet_least l ∧ wet_least l < most l) ↔ ∃ p ∈ l, ∃ r ∈ l, 0 < p ∧ 0 < r ∧ p ≠ r := by
    constructor
    · rintro ⟨h1, h2⟩
      rcases wet_least_in l with ⟨h, -⟩ | ⟨-, k, -⟩
      · omega
      · rcases most_in l with m | m
        · omega
        · exact ⟨_, k, _, m, h1, by omega, by omega⟩
    · rintro ⟨p, hp, r, hr, p0, r0, pr⟩
      rcases wet_least_in l with ⟨-, h⟩ | ⟨h, -, k⟩
      · exact absurd (h p hp) (by omega)
      · refine ⟨h, ?_⟩
        by_contra t
        have m0 : 0 ≤ most l := by
          by_contra m; have := (most_iff 0 (le_refl _) l).mp (by omega) p hp; omega
        have u := (most_iff (most l) m0 l).mp (le_refl _)
        have := u p hp; have := u r hr; have := k p hp p0; have := k r hr r0; omega
  constructor
  · rintro ⟨⟨a1, b1, a2, b2⟩, x0, x1, h1, h2, h3, h4, h5⟩
    exact ⟨⟨a1, a2, b1, b2⟩, ⟨x0, x1⟩, fun p hp => ⟨h1 p hp, h2 p hp⟩, by exact_mod_cast h3, two.mp ⟨h4, h5⟩⟩
  · rintro ⟨⟨a1, a2, b1, b2⟩, ⟨x0, x1⟩, h, h3, h4⟩
    obtain ⟨h4, h5⟩ := two.mpr h4
    exact ⟨⟨a1, b1, a2, b2⟩, x0, x1, fun p hp => (h p hp).1, fun p hp => (h p hp).2, by exact_mod_cast h3, h4, h5⟩

/-! ### The normal distribution -/
lemma N_same : Asked.N = N := rfl
lemma N_continuous : Continuous N := by
  have : N = fun z => (Spei.h + Spei.G z) / (2 * Spei.h) := funext Spei.N_eq
  rw [this]
  have g : Continuous Spei.G := continuous_iff_continuousAt.mpr fun x => (Spei.G_deriv x).continuousAt
  exact (continuous_const.add g).div_const _
theorem normal_right : Asked.normal_right := by
  refine ⟨Spei.N_cdf, fun h h0 h1 => ?_⟩
  have lo := tendsto_cdf_atBot (gaussianReal 0 1)
  have hi := tendsto_cdf_atTop (gaussianReal 0 1)
  obtain ⟨u, hu⟩ := (lo.eventually (gt_mem_nhds h0)).exists
  obtain ⟨v, hv⟩ := (hi.eventually (lt_mem_nhds h1)).exists
  rw [← Spei.N_cdf] at hu hv
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge N_continuous ⟨u, hu.le⟩ ⟨v, hv.le⟩
  exact ⟨z, hz, fun w k => N_grows.injective (k.trans hz.symm)⟩

/-! ### The gamma distribution -/
lemma gamma_scaled {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) (x : ℝ) : cdf (gammaMeasure a (r / c)) (c * x) = cdf (gammaMeasure a r) x := by
  rw [cdf_gammaMeasure_eq_integral ha (div_pos hr hc), cdf_gammaMeasure_eq_integral ha hr]
  have e : ∀ t, gammaPDFReal a r t = c * gammaPDFReal a (r / c) (c * t) := by
    intro t
    unfold gammaPDFReal
    by_cases h : 0 ≤ t
    · rw [if_pos h, if_pos (mul_nonneg hc.le h), div_rpow hr.le hc.le, mul_rpow hc.le h, show r / c * (c * t) = r * t by field_simp, rpow_sub_one hc.ne']
      have := (rpow_pos_of_pos hc a).ne'
      field_simp
    · rw [if_neg h, if_neg (by simpa [mul_nonneg_iff_of_pos_left hc] using h), mul_zero]
  simp_rw [e]
  rw [integral_const_mul]
  have k := Measure.setIntegral_comp_smul_of_pos volume (fun t => gammaPDFReal a (r / c) t) (Iic x) hc
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at k
  rw [k]
  have im : c • Iic x = Iic (c * x) := by
    ext t; rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']; simp [inv_mul_le_iff₀ hc]
  rw [im, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
theorem P_is_G {a x m : ℝ} (ha : 0 < a) (hx : 0 < x) (hm : 0 < m) : cdf (gammaMeasure a (a / m)) x = P a (x / m * a) := by
  have k := gamma_scaled (r := x / m * a) ha (by positivity) hx 1
  rw [mul_one, show x / m * a / x = a / m by field_simp] at k; exact k
/-- The integral of the rule is P. -/
theorem P_integral {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : P a y = 1 / (∫ t in Ioi (0:ℝ), t ^ (a - 1) * exp (-t)) * ∫ t in (0:ℝ)..y, t ^ (a - 1) * exp (-t) := by
  have k := gamma_scaled (r := y) ha hy hy 1
  rw [mul_one, div_self hy.ne'] at k
  unfold P; rw [← k, cdf_gammaMeasure_eq_integral ha one_pos]
  have g : ∫ t in Ioi (0:ℝ), t ^ (a - 1) * exp (-t) = Real.Gamma a := by
    rw [Real.Gamma_eq_integral ha]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
  rw [g, intervalIntegral.integral_of_le hy.le, ← integral_const_mul]
  have s : Iic y = Iic 0 ∪ Ioc 0 y := (Iic_union_Ioc_eq_Iic hy.le).symm
  have z : ∀ t ∈ Iic y \ Ioc 0 y, t ≠ 0 → gammaPDFReal a 1 t = 0 := by
    intro t ht t0; have : t < 0 := by
      rcases lt_or_ge 0 t with q | q
      · exact absurd ⟨q, ht.1⟩ ht.2
      · exact lt_of_le_of_ne q t0
    unfold gammaPDFReal; rw [if_neg (by linarith)]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet Ioc_subset_Iic_self
    (by filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff]] with t t0 ht; exact z t ht t0)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp only [gammaPDFReal]; rw [if_pos ht.1.le, one_rpow, one_mul]; ring

/-! ### The numbers of a question -/
/-- What the premise says of the wet totals. -/
structure Numbers (x : ℤ) (l : List ℤ) : Prop where
  few : wet_count l ≤ 200
  c0 : 0 < wet_count l
  cm : wet_count l ≤ past_count l
  m2 : past_count l ≤ 200
  t0 : 0 < wet_total l
  t1 : wet_total l ≤ 200 * 10 ^ 24
  x0 : 0 ≤ x
  x1 : x ≤ 10 ^ 24
  g0 : 0 < Asked.g l
  near : |(wet_gap (wet_total l) (wet_count l) l : ℝ) / W / wet_count l - Asked.g l| ≤ 1 / 10 ^ 32
lemma sum_most (n : ℤ) (l : List ℤ) (h : ∀ p ∈ l, p ≤ n) : l.sum ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons p r ih => have := ih fun q hq => h q (by simp [hq]); have := h p (by simp); rw [List.sum_cons, List.length_cons]; push_cast; linarith
theorem numbers {a b x : ℤ} {l : List ℤ} (q : is_question a b x l = true) : Numbers x l := by
  obtain ⟨-, ⟨x0, x1⟩, hl, hn, p, hp, r, hr, p0, r0, pr⟩ := (question_right a b x l).mp q
  have wp : p ∈ Asked.wet l := List.mem_filter.mpr ⟨hp, by simpa using p0⟩
  have wr : r ∈ Asked.wet l := List.mem_filter.mpr ⟨hr, by simpa using r0⟩
  have pos : ∀ p ∈ Asked.wet l, 0 < p := fun p h => (wet_pos h).2
  have top : ∀ p ∈ Asked.wet l, p ≤ 10 ^ 24 := fun p h => (hl p (wet_pos h).1).2
  have len : (Asked.wet l).length ≤ l.length := List.length_filter_le _ _
  have len0 : 0 < (Asked.wet l).length := List.length_pos_of_mem wp
  have c0 : 0 < wet_count l := by rw [wet_count_eq]; exact_mod_cast len0
  have c2 : wet_count l ≤ 200 := by rw [wet_count_eq]; exact_mod_cast len.trans hn
  have tp : ∀ p ∈ Asked.wet l, p ≤ wet_total l := fun p h => by rw [wet_total_eq]; exact List.single_le_sum (fun q hq => (pos q hq).le) p h
  have t0 : 0 < wet_total l := (pos p wp).trans_le (tp p wp)
  have t1 : wet_total l ≤ 200 * 10 ^ 24 := by
    have := sum_most (10 ^ 24) _ top
    rw [← wet_total_eq, ← wet_count_eq] at this; linarith
  have t' : (0:ℝ) < wet_total l := by exact_mod_cast t0
  have c' : (0:ℝ) < wet_count l := by exact_mod_cast c0
  have ce : ((Asked.wet l).length : ℝ) = wet_count l := by rw [wet_count_eq]; push_cast; rfl
  have te : (((Asked.wet l).sum : ℤ) : ℝ) = wet_total l := by rw [wet_total_eq]
  have g0 : 0 < Asked.g l := by
    have := gap_pos (Asked.wet l) pos ⟨p, wp, r, wr, pr⟩
    unfold Asked.g Asked.mean; exact this
  have n := wet_gap_near (wet_total l) (wet_count l) (65 / 10 ^ 34) l (fun p h => by
    have p1 := pos p h
    have cp : 0 < wet_count l * p := by positivity
    have u1 : wet_count l * p ≤ 200 * 10 ^ 24 := mul_le_mul c2 (top p h) p1.le (by norm_num)
    exact ln_of_near' _ _ t0 cp (not_far cp (by linarith)) (not_far t0 (by linarith)))
  have s := logs_sum (wet_total l) (wet_count l) t' c' (Asked.wet l) pos
  have s' : ((Asked.wet l).map (fun p : ℤ => log ((wet_total l : ℝ) / ((wet_count l * p : ℤ) : ℝ)))).sum = wet_count l * Asked.g l := by
    simp only [Int.cast_mul]; rw [s]; unfold Asked.g Asked.mean; rw [ce, te]; field_simp
  rw [s', ce] at n
  refine ⟨c2, c0, by rw [wet_count_eq, past_count_eq]; exact_mod_cast len, by rw [past_count_eq]; exact_mod_cast hn, t0, t1, x0, x1, g0, ?_⟩
  have e : (wet_gap (wet_total l) (wet_count l) l : ℝ) / W / wet_count l - Asked.g l = ((wet_gap (wet_total l) (wet_count l) l : ℝ) / W - wet_count l * Asked.g l) / wet_count l := by field_simp
  rw [e, abs_div, abs_of_pos c', div_le_iff₀ c']
  refine n.trans ?_
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) c'.le
lemma mean_eq (l : List ℤ) : Asked.mean l = (wet_total l : ℝ) / wet_count l := by unfold Asked.mean; rw [wet_total_eq, wet_count_eq]; push_cast; rfl
theorem G_is_P {x : ℤ} {l : List ℤ} (n : Numbers x l) (h : 0 < x) : Asked.G x l = P (Asked.shape l) ((x : ℝ) / Asked.mean l * Asked.shape l) := by
  have s0 := (root_right n.g0).1
  have t' : (0:ℝ) < wet_total l := by exact_mod_cast n.t0
  have c' : (0:ℝ) < wet_count l := by exact_mod_cast n.c0
  have x' : (0:ℝ) < x := by exact_mod_cast h
  have m0 : 0 < Asked.mean l := by rw [mean_eq]; positivity
  have s0' : 0 < Asked.shape l := s0
  unfold Asked.G Asked.Gamma; rw [if_pos h, P_integral s0' (by positivity)]; congr 3; ring
theorem gamma_right : Asked.gamma_right := by
  intro a b x l q
  have n := numbers q
  have r := root_right n.g0
  have t' : (0:ℝ) < wet_total l := by exact_mod_cast n.t0
  have c' : (0:ℝ) < wet_count l := by exact_mod_cast n.c0
  refine ⟨n.g0, r.1, r.2, fun h => ?_⟩
  rw [G_is_P n h]; exact (P_is_G r.1 (by exact_mod_cast h) (by rw [mean_eq]; positivity)).symm
theorem given_near {x : ℤ} {l : List ℤ} (n : Numbers x l) (hs : ¬ no_shape x l = true) (h : 0 < x) :
    0 < Asked.G x l ∧ Asked.G x l ≤ 1 ∧ |(given x l : ℝ) / W - log (Asked.G x l)| ≤ 6 / 10 ^ 15 := by
  have r := root_right n.g0
  have t' : (0:ℝ) < wet_total l := by exact_mod_cast n.t0
  have c' : (0:ℝ) < wet_count l := by exact_mod_cast n.c0
  have ok : has_shape (wet_gap (wet_total l) (wet_count l) l) (wet_count l) = true := by
    by_contra t; exact hs (by unfold no_shape; rw [decide_eq_true_iff]; exact ⟨h, t⟩)
  obtain ⟨s1, s2, s3, s4⟩ := (shape_right (wet_gap (wet_total l) (wet_count l) l) (wet_count l) (Asked.g l) (Asked.shape l) n.c0 r.1 r.2 n.near).1 ok
  have k := ln_gamma_near (x * wet_count l) (wet_total l) _ (Asked.shape l) (mul_pos h n.c0) n.t0
    (by have := mul_le_mul n.x1 n.few n.c0.le (by norm_num); linarith) (by have := n.t1; linarith) s1 s2 s3 s4
  have e : ((x * wet_count l : ℤ) : ℝ) / wet_total l = (x : ℝ) / Asked.mean l := by rw [mean_eq]; push_cast; field_simp
  rw [e] at k
  rw [G_is_P n h]; unfold given; rw [if_neg (not_le.mpr h)]
  exact ⟨k.1, cdf_le_one _ _, k.2⟩

/-! ### H beside a fraction -/
theorem logs_near {c g ε : ℝ} (hc : 0 < c) (hg : 0 < g) (g1 : g ≤ 1) (e0 : 0 ≤ ε) (h : log g - ε ≤ log c) : g - ε ≤ c := by
  have k := exp_le_exp.mpr h
  rw [exp_log hc, exp_sub, exp_log hg, div_eq_mul_inv, ← exp_neg] at k
  have := add_one_le_exp (-ε)
  nlinarith
/-- What is known of G when it is compared. -/
structure Compared (x many wet lng : ℤ) (G : ℝ) : Prop where
  w0 : 0 < wet
  wm : wet ≤ many
  m2 : many ≤ 200
  dryG : x ≤ 0 → G = 0
  wetG : 0 < x → 0 < G ∧ |(lng : ℝ) / W - log G| ≤ 6 / 10 ^ 15
  g0 : 0 ≤ G
  g1 : G ≤ 1
noncomputable def cut (many wet : ℤ) (G : ℝ) : ℝ := min (max (((many : ℝ) - wet) / many + (1 - ((many : ℝ) - wet) / many) * G) (1 / 1000000)) (999999 / 1000000)
lemma share_near {many wet u v : ℤ} (w0 : 0 < wet) (wm : wet ≤ many) (m2 : many ≤ 200) (v0 : 0 < v) (v1 : v ≤ 10 ^ 170) (h : (many - wet) * v < u * many) (uv : u ≤ v) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ (u : ℝ) / v = ((many : ℝ) - wet) / many + (1 - ((many : ℝ) - wet) / many) * c ∧ |(share_ln many wet u v : ℝ) / W - log c| ≤ 1 / 10 ^ 29 := by
  have w' : (0:ℝ) < wet := by exact_mod_cast w0
  have m' : (0:ℝ) < many := by exact_mod_cast w0.trans_le wm
  have v' : (0:ℝ) < v := by exact_mod_cast v0
  have p0 : 0 < u * many - (many - wet) * v := by linarith
  have q0 : 0 < v * wet := by positivity
  have pq : u * many - (many - wet) * v ≤ v * wet := by
    have := mul_le_mul_of_nonneg_right uv (w0.trans_le wm).le; linarith
  have q1 : v * wet ≤ 10 ^ 170 * 200 := mul_le_mul v1 (wm.trans m2) w0.le (by norm_num)
  have big : (10:ℤ) ^ 170 * 200 < 2 ^ (30000 + 1) := by
    calc (10:ℤ) ^ 170 * 200 < (2 ^ 200) ^ 3 := by norm_num
      _ = 2 ^ 600 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have L := ln_long_near _ _ p0 q0
    (by have : (1:ℤ) < 2 ^ (30000 + 1) := lt_trans (by norm_num) big
        generalize (2:ℤ) ^ (30000 + 1) = g at *; nlinarith)
    (by generalize (2:ℤ) ^ (30000 + 1) = g at *; generalize (10:ℤ) ^ 170 * 200 = o at *; nlinarith)
  have p' : (0:ℝ) < ((u * many - (many - wet) * v : ℤ) : ℝ) := by exact_mod_cast p0
  have q' : (0:ℝ) < ((v * wet : ℤ) : ℝ) := by exact_mod_cast q0
  refine ⟨((u * many - (many - wet) * v : ℤ) : ℝ) / ((v * wet : ℤ) : ℝ), div_pos p' q', (div_le_one q').mpr (by exact_mod_cast pq), ?_, L⟩
  push_cast; field_simp; ring
lemma slack_eq : ((slack : ℤ) : ℝ) / W = 1 / 10 ^ 14 := by unfold slack W; norm_num
section
variable {x many wet lng u v : ℤ} {G : ℝ}
lemma share_part (c : Compared x many wet lng G) : 0 ≤ ((many : ℝ) - wet) / many ∧ ((many : ℝ) - wet) / many < 1 := by
  have w' : (0:ℝ) < wet := by exact_mod_cast c.w0
  have wm : (wet:ℝ) ≤ many := by exact_mod_cast c.wm
  have m' : (0:ℝ) < many := by linarith
  exact ⟨div_nonneg (by linarith) m'.le, by rw [div_lt_one m']; linarith⟩
lemma low_part (c : Compared x many wet lng G) (v0 : 0 < v) : u * many ≤ (many - wet) * v ↔ (u : ℝ) / v ≤ ((many : ℝ) - wet) / many := by
  have m' : (0:ℝ) < many := by exact_mod_cast c.w0.trans_le c.wm
  have v' : (0:ℝ) < v := by exact_mod_cast v0
  rw [div_le_div_iff₀ v' m']; exact_mod_cast Iff.rfl
lemma top_part (v0 : 0 < v) : 1000000 * u ≤ 999999 * v ↔ (u : ℝ) / v ≤ 999999 / 1000000 := by
  have v' : (0:ℝ) < v := by exact_mod_cast v0
  rw [div_le_div_iff₀ v' (by norm_num), mul_comm (u : ℝ)]; exact_mod_cast Iff.rfl
lemma foot_part (v0 : 0 < v) : 1000000 * u ≤ v ↔ (u : ℝ) / v ≤ 1 / 1000000 := by
  have v' : (0:ℝ) < v := by exact_mod_cast v0
  rw [div_le_div_iff₀ v' (by norm_num), mul_comm (u : ℝ), one_mul]; exact_mod_cast Iff.rfl
/-- A fraction that is taken for at most H is at most H, -/
theorem at_most_right (c : Compared x many wet lng G) (v0 : 0 < v) (v1 : v ≤ 10 ^ 170) (h : is_at_most x many wet lng u v = true) : (u : ℝ) / v ≤ cut many wet G := by
  obtain ⟨d0, d1⟩ := share_part c
  unfold is_at_most at h; rw [decide_eq_true_iff] at h; obtain ⟨h1, h2⟩ := h
  have t1 := (top_part v0).mp h1
  refine le_min ?_ t1
  rcases h2 with h2 | h2 | ⟨x0, h2⟩
  · exact ((foot_part v0).mp h2).trans (le_max_right _ _)
  · refine ((low_part c v0).mp h2).trans (le_trans ?_ (le_max_left _ _))
    have := mul_nonneg (sub_pos.mpr d1).le c.g0; linarith
  · rcases le_or_gt (u * many) ((many - wet) * v) with k | k
    · refine ((low_part c v0).mp k).trans (le_trans ?_ (le_max_left _ _))
      have := mul_nonneg (sub_pos.mpr d1).le c.g0; linarith
    · obtain ⟨e, e0, e1, e2, e3⟩ := share_near c.w0 c.wm c.m2 v0 v1 k (by omega)
      obtain ⟨G0, G2⟩ := c.wetG x0
      have h3 : ((share_ln many wet u v : ℝ) + slack) / W ≤ lng / W := by
        rw [div_le_div_iff_of_pos_right Spei.W_pos]; exact_mod_cast h2
      rw [add_div, slack_eq] at h3
      rw [abs_le] at e3 G2
      have l : log e ≤ log G := by linarith [show (6:ℝ) / 10 ^ 15 + 1 / 10 ^ 29 ≤ 1 / 10 ^ 14 by norm_num]
      have l2 := (log_le_log_iff e0 G0).mp l
      rw [e2]; exact le_trans (by gcongr) (le_max_left _ _)
/-- and one that is taken for above H is above it. -/
theorem above_right (c : Compared x many wet lng G) (v0 : 0 < v) (v1 : v ≤ 10 ^ 170) (h : is_above x many wet lng u v = true) : cut many wet G < (u : ℝ) / v := by
  obtain ⟨d0, d1⟩ := share_part c
  unfold is_above at h; rw [decide_eq_true_iff] at h
  rcases le_or_gt (1000000 * u) (999999 * v) with s | s
  · rcases h with h | ⟨h1, h2, h3⟩
    · omega
    refine lt_of_le_of_lt (min_le_left _ _) (max_lt ?_ ?_)
    · obtain ⟨e, e0, e1, e2, e3⟩ := share_near c.w0 c.wm c.m2 v0 v1 h2 (by omega)
      rw [e2]; have q : G < e := by
        rcases le_or_gt x 0 with x0 | x0
        · rw [c.dryG x0]; exact e0
        · obtain ⟨G0, G2⟩ := c.wetG x0
          have h4 : ((lng : ℝ) + slack) / W ≤ (share_ln many wet u v : ℝ) / W := by
            rw [div_le_div_iff_of_pos_right Spei.W_pos]; exact_mod_cast h3.resolve_left (by omega)
          rw [add_div, slack_eq] at h4
          rw [abs_le] at e3 G2
          have l : log G < log e := by linarith [show (6:ℝ) / 10 ^ 15 + 1 / 10 ^ 29 < 1 / 10 ^ 14 by norm_num]
          exact (log_lt_log_iff G0 e0).mp l
      have := mul_lt_mul_of_pos_left q (sub_pos.mpr d1); linarith
    · exact lt_of_not_ge (mt (foot_part v0).mpr (by omega))
  · refine lt_of_le_of_lt (min_le_right _ _) ?_
    exact lt_of_not_ge (mt (top_part v0).mpr (by omega))
/-- When the first fails, H is hardly above the fraction, -/
theorem at_most_open (c : Compared x many wet lng G) (v0 : 0 < v) (v1 : v ≤ 10 ^ 170) (h : ¬ is_at_most x many wet lng u v = true) : cut many wet G ≤ (u : ℝ) / v + 2 / 10 ^ 14 := by
  obtain ⟨d0, d1⟩ := share_part c
  unfold is_at_most at h; rw [decide_eq_true_iff] at h
  rcases le_or_gt (1000000 * u) (999999 * v) with s | s
  · have h' := not_and.mp h s; push Not at h'; obtain ⟨h1, h2, h3⟩ := h'
    refine (min_le_left _ _).trans (max_le ?_ ?_)
    · obtain ⟨e, e0, e1, e2, e3⟩ := share_near c.w0 c.wm c.m2 v0 v1 h2 (by omega)
      rw [e2]; have q : G ≤ e + 2 / 10 ^ 14 := by
        rcases le_or_gt x 0 with x0 | x0
        · rw [c.dryG x0]; positivity
        · obtain ⟨G0, G2⟩ := c.wetG x0
          have h4 : (lng : ℝ) / W ≤ ((share_ln many wet u v : ℝ) + slack) / W := by
            rw [div_le_div_iff_of_pos_right Spei.W_pos]; exact_mod_cast (h3 x0).le
          rw [add_div, slack_eq] at h4
          rw [abs_le] at e3 G2
          have := logs_near e0 G0 c.g1 (show (0:ℝ) ≤ 2 / 10 ^ 14 by positivity) (by linarith [show (6:ℝ) / 10 ^ 15 + 1 / 10 ^ 29 + 1 / 10 ^ 14 ≤ 2 / 10 ^ 14 by norm_num])
          linarith
      nlinarith
    · have := lt_of_not_ge (mt (foot_part v0).mpr (by omega : ¬ 1000000 * u ≤ v)); linarith [show (0:ℝ) < 2 / 10 ^ 14 by positivity]
  · refine (min_le_right _ _).trans ?_
    have := lt_of_not_ge (mt (top_part v0).mpr (by omega : ¬ 1000000 * u ≤ 999999 * v)); linarith [show (0:ℝ) < 2 / 10 ^ 14 by positivity]
/-- and when the second fails, it is hardly below. -/
theorem above_open (c : Compared x many wet lng G) (v0 : 0 < v) (v1 : v ≤ 10 ^ 170) (h : ¬ is_above x many wet lng u v = true) : (u : ℝ) / v - 2 / 10 ^ 14 ≤ cut many wet G := by
  obtain ⟨d0, d1⟩ := share_part c
  have p : (0:ℝ) < 2 / 10 ^ 14 := by positivity
  unfold is_above at h; rw [decide_eq_true_iff] at h; push Not at h; obtain ⟨h1, h2⟩ := h
  refine le_min ?_ (by linarith [(top_part v0).mp h1])
  rcases le_or_gt (1000000 * u) v with s | s
  · exact le_trans (by linarith [(foot_part v0).mp s]) (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  rcases le_or_gt (u * many) ((many - wet) * v) with k | k
  · have := (low_part c v0).mp k; have := mul_nonneg (sub_pos.mpr d1).le c.g0; linarith
  · obtain ⟨x0, h3⟩ := h2 s k
    obtain ⟨e, e0, e1, e2, e3⟩ := share_near c.w0 c.wm c.m2 v0 v1 k (by omega)
    obtain ⟨G0, G2⟩ := c.wetG x0
    have h4 : (share_ln many wet u v : ℝ) / W ≤ ((lng : ℝ) + slack) / W := by
      rw [div_le_div_iff_of_pos_right Spei.W_pos]; exact_mod_cast h3.le
    rw [add_div, slack_eq] at h4
    rw [abs_le] at e3 G2
    have := logs_near G0 e0 e1 p.le (by linarith [show (6:ℝ) / 10 ^ 15 + 1 / 10 ^ 29 + 1 / 10 ^ 14 ≤ 2 / 10 ^ 14 by norm_num])
    rw [e2]; nlinarith
end
lemma cut_range (many wet : ℤ) (G : ℝ) : 1 / 1000000 ≤ cut many wet G ∧ cut many wet G ≤ 999999 / 1000000 := ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

/-! ### At an edge -/
section
variable {a b x many wet lng k : ℤ} {G : ℝ}
lemma edge_eq (a b k : ℤ) : Asked.edge a b k = (edge_top b k : ℝ) / ((2 * a : ℤ) : ℝ) := by unfold Asked.edge edge_top; push_cast; ring
/-- N at the edge beside the two fractions, up to 6 on both sides. -/
lemma edge_near (a0 : 0 < a) (a9 : a ≤ 1000000000) (h1 : -(12 * a) ≤ edge_top b k) (h2 : edge_top b k ≤ 12 * a) : let A := half_a (edge_top b k) (2 * a); let B := half_b (edge_top b k) (2 * a)
    0 < 2 * A * 1000000000000000 ∧ 2 * A * 1000000000000000 ≤ 10 ^ 170 ∧
    N (Asked.edge a b k) ≤ ((((A + B) * 1000000000000000 + 2 * A : ℤ)) : ℝ) / ((2 * A * 1000000000000000 : ℤ) : ℝ) ∧
    ((((A + B) * 1000000000000000 - 2 * A : ℤ)) : ℝ) / ((2 * A * 1000000000000000 : ℤ) : ℝ) ≤ N (Asked.edge a b k) ∧
    ((((A + B) * 1000000000000000 + 2 * A : ℤ)) : ℝ) / ((2 * A * 1000000000000000 : ℤ) : ℝ) ≤ N (Asked.edge a b k) + 2 / 10 ^ 15 ∧
    N (Asked.edge a b k) - 2 / 10 ^ 15 ≤ ((((A + B) * 1000000000000000 - 2 * A : ℤ)) : ℝ) / ((2 * A * 1000000000000000 : ℤ) : ℝ) := by
  obtain ⟨p, u, n⟩ := normal_near (edge_top b k) (2 * a) (by omega) (by rw [abs_le]; omega)
  rw [← edge_eq] at n
  intro A B
  have p' : (0:ℝ) < A := by exact_mod_cast p
  have e1 : ((((A + B) * 1000000000000000 + 2 * A : ℤ)) : ℝ) / ((2 * A * 1000000000000000 : ℤ) : ℝ) = ((A + B : ℤ) : ℝ) / (2 * A) + 1 / 10 ^ 15 := by push_cast; field_simp; norm_num; ring
  have e2 : ((((A + B) * 1000000000000000 - 2 * A : ℤ)) : ℝ) / ((2 * A * 1000000000000000 : ℤ) : ℝ) = ((A + B : ℤ) : ℝ) / (2 * A) - 1 / 10 ^ 15 := by push_cast; field_simp; norm_num; ring
  rw [e1, e2]; obtain ⟨n1, n2⟩ := abs_le.mp n
  have s : (1:ℝ) / 10 ^ 16 ≤ 1 / 10 ^ 15 := by norm_num
  have s2 : (2:ℝ) / 10 ^ 15 = 1 / 10 ^ 15 + 1 / 10 ^ 15 := by norm_num
  refine ⟨by positivity, ?_, by linarith, by linarith, by linarith, by linarith⟩
  have u' : A ≤ 2 * a * 10 ^ 142 := by exact_mod_cast u
  calc 2 * A * 1000000000000000 ≤ 2 * (2 * 1000000000 * 10 ^ 142) * 1000000000000000 := by gcongr; exact u'.trans (by gcongr)
    _ ≤ _ := by norm_num
lemma edge_low (a0 : 0 < a) (h : edge_top b k < 0 - 12 * a) : Asked.edge a b k < -6 := by
  have a' : (0:ℝ) < ((2 * a : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * a)
  rw [edge_eq, div_lt_iff₀ a']; exact_mod_cast (by omega : edge_top b k < -6 * (2 * a))
lemma edge_high (a0 : 0 < a) (h : 12 * a < edge_top b k) : 6 < Asked.edge a b k := by
  have a' : (0:ℝ) < ((2 * a : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * a)
  rw [edge_eq, lt_div_iff₀ a']; exact_mod_cast (by omega : 6 * (2 * a) < edge_top b k)
theorem reached_right (c : Compared x many wet lng G) (a0 : 0 < a) (a9 : a ≤ 1000000000) (h : reached_at a b x many wet lng k = true) : N (Asked.edge a b k) ≤ cut many wet G := by
  unfold reached_at reached_by at h; simp only [decide_eq_true_iff] at h
  rcases lt_or_ge (edge_top b k) (0 - 12 * a) with s | s
  · have := below_six _ (edge_low a0 s); have := (cut_range many wet G).1; linarith [show (1:ℝ) / 10 ^ 6 = 1 / 1000000 by norm_num]
  · obtain ⟨h1, h2⟩ := h.resolve_left (by omega)
    obtain ⟨p, u, n1, -⟩ := edge_near (b := b) (k := k) a0 a9 (by omega) h1
    exact n1.trans (at_most_right c p u h2)
theorem missed_right (c : Compared x many wet lng G) (a0 : 0 < a) (a9 : a ≤ 1000000000) (h : missed_at a b x many wet lng k = true) : cut many wet G < N (Asked.edge a b k) := by
  unfold missed_at missed_by at h; simp only [decide_eq_true_iff] at h
  rcases lt_or_ge (12 * a) (edge_top b k) with s | s
  · have := beyond_six _ (edge_high a0 s); have := (cut_range many wet G).2; linarith [show (1:ℝ) / 10 ^ 6 = 1 / 1000000 by norm_num]
  · obtain ⟨h1, h2⟩ := h.resolve_left (by omega)
    obtain ⟨p, u, -, n2, -⟩ := edge_near (b := b) (k := k) a0 a9 (by omega) s
    exact (above_right c p u h2).trans_le n2
theorem open_right (c : Compared x many wet lng G) (a0 : 0 < a) (a9 : a ≤ 1000000000) (h1 : ¬ reached_at a b x many wet lng k = true) (h2 : ¬ missed_at a b x many wet lng k = true) :
    |N (Asked.edge a b k) - cut many wet G| ≤ 1 / 1000000000000 := by
  unfold reached_at reached_by at h1; unfold missed_at missed_by at h2; simp only [decide_eq_true_iff] at h1 h2
  rw [not_or, not_and] at h1 h2
  obtain ⟨p, u, -, -, n3, n4⟩ := edge_near (b := b) (k := k) a0 a9 (by omega) (by omega)
  have q1 := at_most_open c p u (h1.2 (by omega))
  have q2 := above_open c p u (h2.2 (by omega))
  rw [abs_le]; constructor <;> linarith [show (2:ℝ) / 10 ^ 14 + 2 / 10 ^ 15 ≤ 1 / 1000000000000 by norm_num]
end

/-! ### The answer -/
theorem compared {x : ℤ} {l : List ℤ} (n : Numbers x l) (hs : ¬ no_shape x l = true) : Compared x (past_count l) (wet_count l) (given x l) (Asked.G x l) := by
  have z : x ≤ 0 → Asked.G x l = 0 := fun h => by unfold Asked.G; rw [if_neg (by omega)]
  refine ⟨n.c0, n.cm, n.m2, z, fun h => ⟨(given_near n hs h).1, (given_near n hs h).2.2⟩, ?_, ?_⟩ <;> rcases le_or_gt x 0 with h | h
  · rw [z h]
  · exact (given_near n hs h).1.le
  · rw [z h]; exact zero_le_one
  · exact (given_near n hs h).2.1
lemma H_eq (x : ℤ) (l : List ℤ) : Asked.H x l = cut (past_count l) (wet_count l) (Asked.G x l) := by
  unfold Asked.H cut Asked.dry; rw [past_count_eq, wet_count_eq]; push_cast; rfl
lemma some_open_in {a b x : ℤ} {l : List ℤ} (stop : ℤ) (n : ℕ) : ∀ j : ℤ, (stop + 1 - j).toNat ≤ n → some_open a b x l j stop = true → ∃ k : ℤ, is_open a b x l k = true := by
  induction n with
  | zero => intro j hj h; rw [some_open, dif_neg (by omega)] at h; exact absurd h (by simp)
  | succ n ih =>
    intro j hj h; rw [some_open] at h
    split_ifs at h with c
    · rw [decide_eq_true_iff] at h
      rcases h with h | h
      · exact ⟨j, h⟩
      · exact ih (j + 1) (by omega) h
theorem answer_right : Asked.answer_right := by
  intro a b x l k why q h
  have n := numbers q
  obtain ⟨⟨a1, a2, b1, b2⟩, -⟩ := (question_right a b x l).mp q
  have a0 : 0 < a := by omega
  have a' : (0:ℝ) < a := by exact_mod_cast a0
  have b' : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  unfold is_answer at h; rw [decide_eq_true_iff] at h
  split_ifs at h with w
  · obtain ⟨hs, h⟩ := h
    have c := compared n hs
    unfold is_index at h; rw [decide_eq_true_iff] at h
    left; refine ⟨w, ?_⟩
    have r := cut_range (past_count l) (wet_count l) (Asked.G x l)
    rw [← H_eq] at r
    obtain ⟨z, hz, -⟩ := normal_right.2 (Asked.H x l) (by linarith [r.1]) (by linarith [r.2])
    refine ⟨z, hz, ?_⟩
    have u := reached_right c a0 a2 h.1
    have v := missed_right c a0 a2 h.2
    rw [← H_eq, ← hz, N_same] at u v
    have u' := N_grows.le_iff_le.mp u
    have v' := N_grows.lt_iff_lt.mp v
    unfold Asked.edge at u' v'
    rw [div_le_iff₀ (by positivity)] at u'
    rw [lt_div_iff₀ (by positivity)] at v'; push_cast at v'
    unfold Asked.nearest; symm; rw [Int.floor_eq_iff]
    constructor
    · rw [← sub_le_iff_le_add, le_div_iff₀ b']; linarith
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ b']; linarith
  · obtain ⟨w5, h⟩ := h
    right; refine ⟨w5, ?_⟩
    by_cases hs : no_shape x l = true
    · left
      unfold no_shape at hs; rw [decide_eq_true_iff] at hs
      have r := root_right n.g0
      exact ⟨hs.1, (shape_right _ _ (Asked.g l) (Asked.shape l) n.c0 r.1 r.2 n.near).2 hs.2⟩
    · right
      obtain ⟨j, hj⟩ := some_open_in _ _ _ (le_refl _) (h.resolve_left hs)
      unfold is_open at hj; rw [decide_eq_true_iff] at hj
      refine ⟨j, ?_⟩; rw [N_same, H_eq]; exact open_right (compared n hs) a0 a2 hj.1 hj.2
end Rain
