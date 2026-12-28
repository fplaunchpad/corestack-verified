import Strips
import Cells

/-! What is true of the area of any set of points: `ground` adds up, grows with the set, and is width times height for a
rectangle. The rest leans on these laws. -/
set_option linter.all false
noncomputable section
open Classical MeasureTheory Set
namespace Shapes
open Vox

/-- The set has a finite area in degrees and lies in finitely many strips, where `K` is not below 0. -/
structure Tame (K : ℤ → ℝ) (S : Set Pt) : Prop where
  finite : volume S ≠ ⊤
  bound : ∃ s : Finset ℤ, ∀ j, j ∉ s → S ∩ band j = ∅
  pos : ∀ j, (S ∩ band j).Nonempty → 0 ≤ K j

variable {K : ℤ → ℝ} {S T : Set Pt}

theorem Tame.mono (h : Tame K T) (hs : S ⊆ T) : Tame K S := by
  obtain ⟨s, hs'⟩ := h.bound
  exact ⟨ne_top_of_le_ne_top h.finite (measure_mono hs), ⟨s, fun j hj => subset_empty_iff.1 ((inter_subset_inter_left _ hs).trans (hs' j hj).le)⟩,
    fun j hj => h.pos j (hj.mono (inter_subset_inter_left _ hs))⟩

theorem Tame.finite_band (h : Tame K S) (j : ℤ) : volume (S ∩ band j) ≠ ⊤ := ne_top_of_le_ne_top h.finite (measure_mono inter_subset_left)

theorem Tame.sum (h : Tame K S) : ∃ s : Finset ℤ, ∀ T, T ⊆ S → ground K T = ∑ j ∈ s, 100000 * K j * (volume (T ∩ band j)).toReal := by
  obtain ⟨s, hs⟩ := h.bound
  refine ⟨s, fun T hT => tsum_eq_sum fun j hj => ?_⟩
  rw [subset_empty_iff.1 ((inter_subset_inter_left _ hT).trans (hs j hj).le)]; simp

theorem term_nonneg (h : Tame K S) (hT : T ⊆ S) (j : ℤ) : 0 ≤ 100000 * K j * (volume (T ∩ band j)).toReal := by
  rcases (T ∩ band j).eq_empty_or_nonempty with e | e
  · simp [e]
  · exact mul_nonneg (mul_nonneg (by norm_num) (h.pos j (e.mono (inter_subset_inter_left _ hT)))) ENNReal.toReal_nonneg

/-- An area is never below 0. -/
theorem ground_nonneg (h : Tame K S) : 0 ≤ ground K S := by
  obtain ⟨s, hs⟩ := h.sum; rw [hs S le_rfl]; exact Finset.sum_nonneg fun j _ => term_nonneg h le_rfl j

/-- A set inside another never has more area. -/
theorem ground_mono (h : Tame K T) (hs : S ⊆ T) : ground K S ≤ ground K T := by
  obtain ⟨s, hs'⟩ := h.sum; rw [hs' T le_rfl, hs' S hs]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (S ∩ band j).eq_empty_or_nonempty with e | e
  · rw [e]; simp; simpa using term_nonneg h le_rfl j
  · exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (h.finite_band j) (measure_mono (inter_subset_inter_left _ hs)))
      (mul_nonneg (by norm_num) (h.pos j (e.mono (inter_subset_inter_left _ hs))))

/-- The areas of two sets without a common point add up. -/
theorem ground_union (h : Tame K (S ∪ T)) (hT : MeasurableSet T) (hd : Disjoint S T) : ground K (S ∪ T) = ground K S + ground K T := by
  obtain ⟨s, hs⟩ := h.sum; rw [hs _ le_rfl, hs S subset_union_left, hs T subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have mb : MeasurableSet (band j) := (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)
  rw [union_inter_distrib_right, measure_union (hd.mono inter_subset_left inter_subset_left) (hT.inter mb),
    ENNReal.toReal_add ((h.mono subset_union_left).finite_band j) ((h.mono subset_union_right).finite_band j)]; ring

theorem ground_union_le (h : Tame K (S ∪ T)) : ground K (S ∪ T) ≤ ground K S + ground K T := by
  obtain ⟨s, hs⟩ := h.sum; rw [hs _ le_rfl, hs S subset_union_left, hs T subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have f1 := (h.mono subset_union_left).finite_band j
  have f2 := (h.mono subset_union_right).finite_band j
  rcases ((S ∪ T) ∩ band j).eq_empty_or_nonempty with e | e
  · have e1 : S ∩ band j = ∅ := subset_empty_iff.1 ((inter_subset_inter_left _ subset_union_left).trans e.le)
    have e2 : T ∩ band j = ∅ := subset_empty_iff.1 ((inter_subset_inter_left _ subset_union_right).trans e.le)
    simp [e, e1, e2]
  · rw [← mul_add, ← ENNReal.toReal_add f1 f2]
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, f2⟩) ?_) (mul_nonneg (by norm_num) (h.pos j e))
    rw [union_inter_distrib_right]; exact measure_union_le _ _

/-- What is inside and what is outside add up to the whole. -/
theorem ground_split (h : Tame K S) (hT : MeasurableSet T) : ground K (S ∩ T) + ground K (S \ T) = ground K S := by
  have e : S \ T ∪ S ∩ T = S := by rw [union_comm]; exact inter_union_diff S T
  have hd : Disjoint (S \ T) (S ∩ T) := disjoint_left.2 fun p h1 h2 => h1.2 h2.2
  obtain ⟨s, hs⟩ := h.sum; rw [hs _ inter_subset_left, hs _ diff_subset, hs S le_rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← ENNReal.toReal_add ((h.mono inter_subset_left).finite_band j) ((h.mono diff_subset).finite_band j)]
  congr 2
  rw [show S ∩ T ∩ band j = S ∩ band j ∩ T by ext; simp; tauto, show S \ T ∩ band j = (S ∩ band j) \ T by ext; simp; tauto]
  exact measure_inter_add_diff _ hT

/-! ## The sets of a shape -/

theorem points_iff {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) (p : Pt) : p ∈ points u w ↔ InShape ((100 * (u : ℝ)) • p) (shape w) :=
  (inShape_scale hu p w).symm

theorem points_measurable {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) : MeasurableSet (points u w) := by
  have : points u w = (fun p : Pt => (100 * (u : ℝ)) • p) ⁻¹' {p | In true (edges 0 1 w []) p} := by
    ext p; simp only [mem_preimage, mem_setOf_eq, in_alone, points_iff hu]
  rw [this]; exact (measurable_const_smul (100 * (u : ℝ))) (in_measurable true _)

/-- Every corner is between 60 degrees south and 60 degrees north. -/
def Between (u : ℤ) (w : List (List (List Corner))) : Prop := ∀ q ∈ w, ∀ r ∈ q, ∀ c ∈ r, -6000 * u ≤ c.y ∧ c.y ≤ 6000 * u

theorem points_between {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (h : Between u w) {p : Pt} (hp : p ∈ points u w) : -60 ≤ p.2 ∧ p.2 < 60 := by
  rw [points_iff hu, inShape_map] at hp; obtain ⟨q, hq, hp⟩ := hp
  -- A box that has all corners, as wide as it has to be.
  have hb := part_box_has hp
  rcases hbox : part_box q .nothing with _ | ⟨a, b, s, n⟩ <;> rw [hbox] at hb
  · exact hb.elim
  have hs : ∀ d ∈ q.flatten, Has (.box a b (-6000 * u) (6000 * u)) d := by
    intro d hd; obtain ⟨r, hr, hd⟩ := List.mem_flatten.1 hd
    have h1 := has_part d .nothing q (Or.inl ⟨r, hr, hd⟩); rw [hbox] at h1
    exact ⟨h1.1, h1.2.1, h q hq r hr d hd⟩
  have := part_in_box hp (b := .box a b (-6000 * u) (6000 * u)) fun r hr d hd => hs d (List.mem_flatten.2 ⟨r, hr, hd⟩)
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  obtain ⟨-, -, h1, h2⟩ := this
  simp only [Prod.smul_snd, smul_eq_mul] at h1 h2; push_cast at h1 h2
  constructor <;> nlinarith

theorem band_mem {j : ℤ} {p : Pt} (h : p ∈ band j) (h1 : -60 ≤ p.2) (h2 : p.2 < 60) : -6000 ≤ j ∧ j < 6000 := by
  obtain ⟨a, b⟩ := h
  have e1 : (-6001 : ℝ) < j := by rw [lt_div_iff₀ (by norm_num)] at b; linarith
  have e2 : (j : ℝ) < 6000 := by rw [div_le_iff₀ (by norm_num)] at a; linarith
  have e3 : -6001 < j := by exact_mod_cast e1
  exact ⟨by omega, by exact_mod_cast e2⟩

theorem points_finite {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) : volume (points u w) ≠ ⊤ := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hr : 0 < 100 * (u : ℝ) := by linarith
  rcases hbox : shape_box w .nothing with _ | ⟨a, b, s, n⟩
  · have : points u w = ∅ := by
      ext p; simp only [mem_empty_iff_false, iff_false, points_iff hu]; intro h; have := shape_box_has h; rw [hbox] at this; exact this
    simp [this]
  · refine ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (measure_mono (t := Icc ((a : ℝ) / (100 * u)) (b / (100 * u)) ×ˢ Icc ((s : ℝ) / (100 * u)) (n / (100 * u))) ?_)
    intro p hp; rw [points_iff hu] at hp; have := shape_box_has hp; rw [hbox] at this
    obtain ⟨h1, h2, h3, h4⟩ := this; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3 h4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hr]; linarith
    · rw [le_div_iff₀ hr]; linarith
    · rw [div_le_iff₀ hr]; linarith
    · rw [le_div_iff₀ hr]; linarith

theorem points_tame (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (h : Between u w) : Tame (fun j => cell s j) (points u w) := by
  have hb : ∀ j, (points u w ∩ band j).Nonempty → -6000 ≤ j ∧ j < 6000 := by
    rintro j ⟨p, h1, h2⟩; obtain ⟨a, b⟩ := points_between hu h h1; exact band_mem h2 a b
  refine ⟨points_finite hu w, ⟨Finset.Ico (-6000) 6000, fun j hj => ?_⟩, fun j hj => ?_⟩
  · by_contra hn; exact hj (Finset.mem_Ico.2 (hb j (nonempty_iff_ne_empty.2 hn)))
  · obtain ⟨a, b⟩ := hb j hj; exact_mod_cast (cell_pos s a b).le

/-! ## A rectangle -/

/-- The shape with four corners. -/
def box4 (w e s n : ℤ) : List (List (List Corner)) := [[[⟨w, s⟩, ⟨e, s⟩, ⟨e, n⟩, ⟨w, n⟩]]]

/-- The points of a rectangle are those between its sides. -/
theorem points_box {u : ℤ} (hu : 0 < u) {w e s n : ℤ} (h1 : w ≤ e) (h2 : s ≤ n) :
    points u (box4 w e s n) = Ico ((w : ℝ) / (100 * u)) (e / (100 * u)) ×ˢ Ico ((s : ℝ) / (100 * u)) (n / (100 * u)) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hr : 0 < 100 * (u : ℝ) := by linarith
  have h1' : (w : ℝ) ≤ e := by exact_mod_cast h1
  have h2' : (s : ℝ) ≤ n := by exact_mod_cast h2
  ext p; rw [points_iff hu, inShape_map]
  set q := (100 * (u : ℝ)) • p with hq
  have q1 : q.1 = p.1 * (100 * u) := by simp [hq]; ring
  have q2 : q.2 = p.2 * (100 * u) := by simp [hq]; ring
  simp only [mem_prod, mem_Ico, div_le_iff₀ hr, lt_div_iff₀ hr, ← q1, ← q2]
  simp only [box4, List.mem_singleton, exists_eq_left, inPart_iff, partCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ringCount, pairs,
    List.tail_cons, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.countP_cons, List.countP_nil, zero_add]
  have c1 : ¬ Crosses q (cast ⟨w, s⟩) (cast ⟨e, s⟩) := by rintro ⟨h | h, _⟩ <;> simp only [cast] at h <;> linarith [h.1, h.2]
  have c3 : ¬ Crosses q (cast ⟨e, n⟩) (cast ⟨w, n⟩) := by rintro ⟨h | h, _⟩ <;> simp only [cast] at h <;> linarith [h.1, h.2]
  have c2 : Crosses q (cast ⟨e, s⟩) (cast ⟨e, n⟩) ↔ ((s : ℝ) ≤ q.2 ∧ q.2 < n) ∧ q.1 < e := by
    unfold Crosses lineAt cast; simp only [sub_self, mul_zero, zero_div, add_zero]
    constructor
    · rintro ⟨h | h, h3⟩; exacts [⟨h, h3⟩, by linarith [h.1, h.2]]
    · rintro ⟨h, h3⟩; exact ⟨Or.inl h, h3⟩
  have c4 : Crosses q (cast ⟨w, n⟩) (cast ⟨w, s⟩) ↔ ((s : ℝ) ≤ q.2 ∧ q.2 < n) ∧ q.1 < w := by
    unfold Crosses lineAt cast; simp only [sub_self, mul_zero, zero_div, add_zero]
    constructor
    · rintro ⟨h | h, h3⟩; exacts [by linarith [h.1, h.2], ⟨h, h3⟩]
    · rintro ⟨h, h3⟩; exact ⟨Or.inr h, h3⟩
  simp only [c1, c2, c3, c4, decide_eq_true_iff, if_false, add_zero, zero_add]
  by_cases a : (s : ℝ) ≤ q.2 ∧ q.2 < n <;> by_cases b : q.1 < e <;> by_cases c : q.1 < w <;> simp [a, b, c] <;> first | linarith | tauto | skip
  all_goals (first | exact ⟨fun h => absurd h (by decide), fun h => absurd c (not_lt.2 h)⟩ | exact fun h => absurd c (not_lt.2 h) | (refine ⟨⟨not_lt.1 c, b⟩, a⟩) | skip)

/-- The area in square degrees of a rectangle is its width times its height. -/
theorem box_degrees {u : ℤ} (hu : 0 < u) {w e s n : ℤ} (h1 : w ≤ e) (h2 : s ≤ n) :
    (volume (points u (box4 w e s n))).toReal = ((e - w : ℝ) / (100 * u)) * ((n - s : ℝ) / (100 * u)) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have h1' : (w : ℝ) ≤ e := by exact_mod_cast h1
  have h2' : (s : ℝ) ≤ n := by exact_mod_cast h2
  rw [points_box hu h1 h2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by rw [← sub_div]; exact div_nonneg (by linarith) (by positivity)), ENNReal.toReal_ofReal (by rw [← sub_div]; exact div_nonneg (by linarith) (by positivity))]
  ring

/-- **A rectangle in one strip** has 100,000 `K` times its width times its height as its area. -/
theorem rectangle_area (s : Surface) {u : ℤ} (hu : 0 < u) {w e so n j : ℤ} (h1 : w ≤ e) (h2 : so ≤ n) (h3 : j * u ≤ so) (h4 : n ≤ (j + 1) * u) :
    val (Vox.area s u (box4 w e so n)) = 100000 * cell s j * (((e - w : ℝ) / (100 * u)) * ((n - so : ℝ) / (100 * u))) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hr : 0 < 100 * (u : ℝ) := by linarith
  have h3' : (j : ℝ) * u ≤ so := by exact_mod_cast h3
  have h4' : (n : ℝ) ≤ (j + 1) * u := by exact_mod_cast h4
  have sub : ∀ p ∈ points u (box4 w e so n), p ∈ band j := by
    intro p hp; rw [points_box hu h1 h2] at hp; obtain ⟨-, a, b⟩ := hp
    rw [div_le_iff₀ hr] at a; rw [lt_div_iff₀ hr] at b
    constructor
    · rw [div_le_iff₀ (by norm_num)]; nlinarith
    · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  rw [(area_ok s hu _).2]; unfold ground; rw [tsum_eq_single j]
  · rw [inter_eq_left.2 sub, box_degrees hu h1 h2]
  · intro i hi
    have : points u (box4 w e so n) ∩ band i = ∅ := by
      ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]; rintro ⟨a, b⟩
      have c := sub p a; apply hi
      have e1 : (i : ℝ) < j + 1 := by have := b.1.trans_lt c.2; rw [div_lt_div_iff_of_pos_right (by norm_num)] at this; exact this
      have e2 : (j : ℝ) < i + 1 := by have := c.1.trans_lt b.2; rw [div_lt_div_iff_of_pos_right (by norm_num)] at this; exact this
      have e1' : i < j + 1 := by exact_mod_cast e1
      have e2' : j < i + 1 := by exact_mod_cast e2
      omega
    simp [this]

/-! ## The laws for the program's own numbers -/

/-- The shared area does not depend on which shape comes first. -/
theorem shared_comm (s : Surface) {u : ℤ} (hu : 0 < u) (w r : List (List (List Corner))) : val (shared s u w r) = val (shared s u r w) := by
  rw [(shared_ok s hu w r).2, (shared_ok s hu r w).2, inter_comm]
/-- A shape shares its own area with itself. -/
theorem shared_self (s : Surface) {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) : val (shared s u w w) = val (Vox.area s u w) := by
  rw [(shared_ok s hu w w).2, (area_ok s hu w).2, inter_self]
theorem shared_nonneg (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (h : Between u w) (r : List (List (List Corner))) : 0 ≤ val (shared s u w r) := by
  rw [(shared_ok s hu w r).2]; exact ground_nonneg ((points_tame s hu h).mono inter_subset_left)
/-- The shared area is at most the area of each shape. -/
theorem shared_le (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (h : Between u w) (r : List (List (List Corner))) : val (shared s u w r) ≤ val (Vox.area s u w) := by
  rw [(shared_ok s hu w r).2, (area_ok s hu w).2]; exact ground_mono (points_tame s hu h) inter_subset_left
/-- What a shape shares with another, and the area of its other points, are its area. -/
theorem shared_and_rest (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (h : Between u w) (r : List (List (List Corner))) :
    val (shared s u w r) + ground (fun j => cell s j) (points u w \ points u r) = val (Vox.area s u w) := by
  rw [(shared_ok s hu w r).2, (area_ok s hu w).2]; exact ground_split (points_tame s hu h) (points_measurable hu r)

end Shapes
