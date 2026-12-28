import Laws

/-! A shape and a layer, and a shape and a grid: the program finds every key and every pixel with a shared area above 0, each
once and in order, with its area. -/
set_option linter.all false
noncomputable section
open Classical MeasureTheory Set
namespace Shapes
open Vox

/-! ## Regions in the words of the rule -/

/-- The region of a key: all points in at least one polygon with that key. -/
def regionOf (u : ℤ) (layer : List Polygon) (k : ℤ) : Set Pt := {p | ∃ q ∈ layer, q.key = k ∧ p ∈ points u q.parts}
/-- All points in at least one region. The key 0 has none. -/
def covered (u : ℤ) (layer : List Polygon) : Set Pt := {p | ∃ q ∈ layer, 0 < q.key ∧ p ∈ points u q.parts}

theorem points_joined {u : ℤ} (a b : List (List (List Corner))) : points u (joined a b) = points u a ∪ points u b := by
  have : joined a b = a ++ b := by induction a with
    | nil => rfl
    | cons x a ih => simp [joined, ih]
  ext p; simp only [this, points, InShape, inDegrees, mem_setOf_eq, mem_union, List.map_append, List.mem_append]
  constructor
  · rintro ⟨q, h | h, h2⟩; exacts [Or.inl ⟨q, h, h2⟩, Or.inr ⟨q, h, h2⟩]
  · rintro (⟨q, h, h2⟩ | ⟨q, h, h2⟩); exacts [⟨q, Or.inl h, h2⟩, ⟨q, Or.inr h, h2⟩]

theorem points_nil (u : ℤ) : points u [] = ∅ := by ext p; simp [points, InShape, inDegrees]

theorem region_points (u k : ℤ) : ∀ l : List Polygon, points u (region k l) = regionOf u l k
  | [] => by simp [region, points_nil, regionOf]
  | q :: l => by
    have ih := region_points u k l
    unfold region; by_cases h : q.key = k
    · rw [if_pos (by simpa using h), points_joined, ih]; ext p; simp [regionOf, h]
    · rw [if_neg (by simpa using h), ih]; ext p; simp [regionOf, h]

theorem all_points (u : ℤ) : ∀ l : List Polygon, points u (all_regions l) = {p | ∃ q ∈ l, p ∈ points u q.parts}
  | [] => by simp [all_regions, points_nil]
  | q :: l => by rw [all_regions, points_joined, all_points u l]; ext p; simp

/-- What `around` leaves out has no key or no point in the shape. -/
theorem around_mem {b : Box} {q : Polygon} : ∀ l : List Polygon, q ∈ around b l ↔ q ∈ l ∧ 0 < q.key ∧ apart b (shape_box q.parts .nothing) = false
  | [] => by simp [around]
  | r :: l => by
    have ih := around_mem (b := b) (q := q) l
    unfold around; by_cases h : r.key ≤ 0 <;> by_cases h2 : apart b (shape_box r.parts .nothing) = true
    all_goals simp only [h, h2, decide_true, decide_false, Bool.true_or, Bool.or_true, Bool.or_false, if_true, Bool.false_eq_true, if_false, List.mem_cons, ih]
    all_goals constructor
    all_goals first
      | (rintro ⟨a, b, c⟩; exact ⟨Or.inr a, b, c⟩)
      | (rintro ⟨rfl | a, b, c⟩; · first | omega | simp_all
         · first | exact ⟨a, b, c⟩ | exact Or.inr ⟨a, b, c⟩)
      | (rintro (rfl | ⟨a, b, c⟩); · exact ⟨Or.inl rfl, by omega, by simpa using h2⟩
         · exact ⟨Or.inr a, b, c⟩)

theorem around_keeps {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} {l : List Polygon} {p : Pt} (hp : p ∈ points u w) {q : Polygon} (hq : p ∈ points u q.parts) :
    q ∈ around (shape_box w .nothing) l ↔ q ∈ l ∧ 0 < q.key := by
  rw [around_mem]
  have := apart_ok (shape_box_has ((points_iff hu w p).1 hp)) (shape_box_has ((points_iff hu _ p).1 hq))
  simp [this]

theorem region_around {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) (l : List Polygon) {k : ℤ} (hk : 0 < k) :
    points u w ∩ regionOf u (around (shape_box w .nothing) l) k = points u w ∩ regionOf u l k := by
  ext p; simp only [mem_inter_iff, regionOf, mem_setOf_eq, and_congr_right_iff]; intro hp
  constructor
  · rintro ⟨q, h1, h2, h3⟩; exact ⟨q, ((around_keeps hu hp h3).1 h1).1, h2, h3⟩
  · rintro ⟨q, h1, h2, h3⟩; exact ⟨q, (around_keeps hu hp h3).2 ⟨h1, by omega⟩, h2, h3⟩

theorem covered_around {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) (l : List Polygon) :
    points u w ∩ {p | ∃ q ∈ around (shape_box w .nothing) l, p ∈ points u q.parts} = points u w ∩ covered u l := by
  ext p; simp only [mem_inter_iff, covered, mem_setOf_eq, and_congr_right_iff]; intro hp
  constructor
  · rintro ⟨q, h1, h3⟩; obtain ⟨a, b⟩ := (around_keeps hu hp h3).1 h1; exact ⟨q, a, b, h3⟩
  · rintro ⟨q, h1, h2, h3⟩; exact ⟨q, (around_keeps hu hp h3).2 ⟨h1, h2⟩, h3⟩

/-! ## The keys -/

theorem with_key_ok (k : ℤ) : ∀ l : List ℤ, l.Pairwise (· < ·) → (with_key k l).Pairwise (· < ·) ∧ ∀ j, j ∈ with_key k l ↔ j = k ∨ j ∈ l
  | [], _ => by simp [with_key]
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨i1, i2⟩ := with_key_ok k l h2
    unfold with_key
    by_cases c : k < a
    · simp only [c, decide_true, if_true]
      refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, h⟩, by simp⟩
      rcases List.mem_cons.1 hx with rfl | hx; exacts [c, c.trans (h1 x hx)]
    · by_cases d : k = a
      · subst d; simp [h]
      · simp only [c, d, decide_false, Bool.false_eq_true, if_false]
        refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, i1⟩, fun j => by simp only [List.mem_cons, i2]; tauto⟩
        rcases (i2 x).1 hx with rfl | hx; exacts [by omega, h1 x hx]

theorem keys_ok : ∀ l : List Polygon, (keys l).Pairwise (· < ·) ∧ ∀ j, j ∈ keys l ↔ ∃ q ∈ l, q.key = j
  | [] => by simp [keys]
  | q :: l => by
    obtain ⟨h1, h2⟩ := keys_ok l
    obtain ⟨i1, i2⟩ := with_key_ok q.key (keys l) h1
    refine ⟨i1, fun j => ?_⟩
    rw [keys, i2, h2]; simp [eq_comm]

theorem amounts_ok (s : Surface) {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) (l : List Polygon) : ∀ ks : List ℤ, ks.Pairwise (· < ·) →
    (amounts s u w l ks).Pairwise (fun a b => a.of_key < b.of_key) ∧
    ∀ e, e ∈ amounts s u w l ks ↔ e.of_key ∈ ks ∧ e.amount = shared s u w (region e.of_key l) ∧ 0 < e.amount.n
  | [], _ => by simp [amounts]
  | k :: ks, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨i1, i2⟩ := amounts_ok s hu w l ks h2
    unfold amounts; by_cases c : 0 < (shared s u w (region k l)).n
    · simp only [c, decide_true, if_true]
      refine ⟨List.pairwise_cons.2 ⟨fun x hx => h1 _ ((i2 x).1 hx).1, i1⟩, fun e => ?_⟩
      rw [List.mem_cons, i2, List.mem_cons]
      constructor
      · rintro (rfl | ⟨a, b, d⟩); exacts [⟨Or.inl rfl, rfl, c⟩, ⟨Or.inr a, b, d⟩]
      · rintro ⟨rfl | a, b, d⟩; exacts [Or.inl (by cases e; simp_all), Or.inr ⟨a, b, d⟩]
    · simp only [c, decide_false, Bool.false_eq_true, if_false]
      refine ⟨i1, fun e => ?_⟩
      rw [i2, List.mem_cons]
      constructor
      · rintro ⟨a, b, d⟩; exact ⟨Or.inr a, b, d⟩
      · rintro ⟨rfl | a, b, d⟩; exacts [absurd (b ▸ d) c, ⟨a, b, d⟩]

/-- **Section 5 of the rule.** `whole` is A, `cover` is C, and `each` has every key that the shape meets, once, in growing
order, with I(k). A key is met when the shared area is above 0. -/
theorem measure_ok (s : Surface) {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) (layer : List Polygon) :
    let m := measure s u w layer; let K := fun j => (cell s j : ℝ)
    (Good m.whole ∧ val m.whole = ground K (points u w)) ∧
    (Good m.cover ∧ val m.cover = ground K (points u w ∩ covered u layer)) ∧
    m.each.Pairwise (fun a b => a.of_key < b.of_key) ∧
    (∀ e ∈ m.each, 0 < e.of_key ∧ Good e.amount ∧ val e.amount = ground K (points u w ∩ regionOf u layer e.of_key) ∧ 0 < val e.amount) ∧
    (∀ k, 0 < k → 0 < ground K (points u w ∩ regionOf u layer k) → ∃ e ∈ m.each, e.of_key = k) := by
  intro m K
  set l' := around (shape_box w .nothing) layer with hl
  have hm : m.each = amounts s u w l' (keys l') := rfl
  obtain ⟨k1, k2⟩ := keys_ok l'
  obtain ⟨a1, a2⟩ := amounts_ok s hu w l' (keys l') k1
  have shr : ∀ k, 0 < k → Good (shared s u w (region k l')) ∧ val (shared s u w (region k l')) = ground K (points u w ∩ regionOf u layer k) := by
    intro k hk; obtain ⟨g, h⟩ := shared_ok s hu w (region k l'); refine ⟨g, h.trans ?_⟩
    rw [region_points, hl, region_around hu w layer hk]
  refine ⟨area_ok s hu w, ?_, hm ▸ a1, ?_, ?_⟩
  · obtain ⟨g, h⟩ := shared_ok s hu w (all_regions l'); refine ⟨g, h.trans ?_⟩
    rw [all_points, hl, covered_around hu w layer]
  · intro e he; rw [hm] at he; obtain ⟨b1, b2, b3⟩ := (a2 e).1 he
    obtain ⟨q, hq, h2⟩ := (k2 _).1 b1
    have hk : 0 < e.of_key := by rw [← h2]; exact ((around_mem layer).1 hq).2.1
    obtain ⟨g, h⟩ := shr _ hk
    rw [b2]; exact ⟨hk, g, h, (val_pos g).2 (b2 ▸ b3)⟩
  · intro k hk h0
    obtain ⟨g, h⟩ := shr k hk
    have hn := (val_pos g).1 (h ▸ h0)
    refine ⟨⟨k, shared s u w (region k l')⟩, hm ▸ (a2 _).2 ⟨(k2 k).2 ?_, rfl, hn⟩, rfl⟩
    by_contra hx
    have : regionOf u l' k = ∅ := by
      ext p; simp only [regionOf, mem_setOf_eq, mem_empty_iff_false, iff_false]; rintro ⟨q, a, b, _⟩; exact hx ⟨q, a, b⟩
    rw [← region_around hu w layer hk, ← hl, this, inter_empty, ground_empty K rfl] at h0; exact lt_irrefl _ h0

/-! ## What the laws in Vox take as given -/

theorem at_most_iff {a b : Fraction} (ha : Good a) (hb : Good b) : at_most a b = true ↔ val a ≤ val b := by
  have h1 : (0 : ℝ) < a.d := by exact_mod_cast ha
  have h2 : (0 : ℝ) < b.d := by exact_mod_cast hb
  unfold at_most val; rw [div_le_div_iff₀ h1 h2, decide_eq_true_iff]; exact_mod_cast Iff.rfl

theorem fine_iff {f : Fraction} (h : Good f) : fine f = true ↔ 0 ≤ val f := by
  have h1 : (0 : ℝ) < f.d := by exact_mod_cast h
  have h2 : 0 < f.d := h
  unfold fine val; simp only [Bool.and_eq_true, decide_eq_true_iff, h2, and_true]
  rw [le_div_iff₀ h1, zero_mul]; exact_mod_cast Iff.rfl

theorem total_ok : ∀ l : List Met, (∀ e ∈ l, Good e.amount) → Good (Vox.total l) ∧ val (Vox.total l) = (l.map fun e => val e.amount).sum
  | [], _ => by simp [Vox.total, zero_good]
  | e :: l, h => by
    obtain ⟨h1, h2⟩ := total_ok l (fun f hf => h f (by simp [hf]))
    obtain ⟨p1, p2⟩ := plus_ok (h e (by simp)) h1
    exact ⟨p1, by rw [Vox.total, p2, h2]; simp⟩

theorem ground_list_le {K : ℤ → ℝ} {S : Set Pt} (hS : Tame K S) {α : Type} (f : α → Set Pt) : ∀ l : List α,
    ground K (S ∩ {p | ∃ a ∈ l, p ∈ f a}) ≤ (l.map fun a => ground K (S ∩ f a)).sum
  | [] => by simp [ground]
  | a :: l => by
    have e : S ∩ {p | ∃ b ∈ a :: l, p ∈ f b} = (S ∩ f a) ∪ (S ∩ {p | ∃ b ∈ l, p ∈ f b}) := by ext p; simp; tauto
    rw [e, List.map_cons, List.sum_cons]
    exact (ground_union_le (hS.mono (union_subset inter_subset_left inter_subset_left))).trans (add_le_add_right (ground_list_le hS f l) _)

theorem amounts_sum (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (hw : Between u w) (l : List Polygon) : ∀ ks : List ℤ,
    ((amounts s u w l ks).map fun e => val e.amount).sum = (ks.map fun k => val (shared s u w (region k l))).sum
  | [] => by simp [amounts]
  | k :: ks => by
    have ih := amounts_sum s hu hw l ks
    unfold amounts; simp only [decide_eq_true_iff, List.map_cons, List.sum_cons]; split
    · simp [ih]
    · rename_i h
      have h1 := shared_nonneg s hu hw (region k l)
      have h2 := mt (val_pos (shared_ok s hu w (region k l)).1).1 h
      rw [ih, le_antisymm (not_lt.1 h2) h1, zero_add]

theorem each_ok {cover : Fraction} (hc : Good cover) : ∀ (l : List Met) (last : ℤ), (∀ e ∈ l, last < e.of_key) → l.Pairwise (fun a b => a.of_key < b.of_key) →
    (∀ e ∈ l, Good e.amount ∧ 0 < e.amount.n ∧ val e.amount ≤ val cover) → each_sound cover last l = true
  | [], _, _, _, _ => rfl
  | e :: l, last, h1, h2, h3 => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 h2
    obtain ⟨a, b, c⟩ := h3 e (by simp)
    have a' : 0 < e.amount.d := a
    simp only [each_sound, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨h1 e (by simp), b, a', (at_most_iff a hc).2 c, each_ok hc l e.of_key p1 p2 (fun f hf => h3 f (by simp [hf]))⟩

/-- **`sound` holds for every shape between 60 degrees south and north**: every I(k) is above 0 and at most C, C is at most A
and at most the sum of the I(k), and the keys are above 0 and grow. -/
theorem measure_sound (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (hw : Between u w) (layer : List Polygon) :
    sound (measure s u w layer) = true := by
  obtain ⟨⟨a1, a2⟩, ⟨c1, c2⟩, e1, e2, e3⟩ := measure_ok s hu w layer
  have ht := points_tame s hu hw
  have good : ∀ e ∈ (measure s u w layer).each, Good e.amount := fun e he => (e2 e he).2.1
  obtain ⟨t1, t2⟩ := total_ok _ good
  unfold sound; simp only [Bool.and_eq_true]
  refine ⟨(fine_iff a1).2 (a2 ▸ ground_nonneg ht), (fine_iff c1).2 (c2 ▸ ground_nonneg (ht.mono inter_subset_left)),
    (at_most_iff c1 a1).2 (by rw [c2, a2]; exact ground_mono ht inter_subset_left), (at_most_iff c1 t1).2 ?_, ?_⟩
  · rw [t2]
    show _ ≤ ((amounts s u w _ _).map fun e => val e.amount).sum
    set l' := around (shape_box w .nothing) layer with hl
    rw [amounts_sum s hu hw]
    have h1 : val (measure s u w layer).cover = ground (fun j => (cell s j : ℝ)) (points u w ∩ {p | ∃ k ∈ keys l', p ∈ regionOf u l' k}) := by
      rw [show (measure s u w layer).cover = shared s u w (all_regions l') from rfl, (shared_ok s hu w _).2, all_points]; congr 2
      ext p; simp only [mem_setOf_eq, regionOf, (keys_ok l').2]
      constructor
      · rintro ⟨q, h1, h2⟩; exact ⟨q.key, ⟨q, h1, rfl⟩, q, h1, rfl, h2⟩
      · rintro ⟨k, _, q, h1, _, h2⟩; exact ⟨q, h1, h2⟩
    rw [h1]; refine (ground_list_le ht _ _).trans (le_of_eq ?_)
    congr 1; refine List.map_congr_left fun k _ => ?_
    rw [(shared_ok s hu w _).2, region_points]
  · refine each_ok c1 _ 0 (fun e he => (e2 e he).1) e1 (fun e he => ?_)
    obtain ⟨b1, b2, b3, b4⟩ := e2 e he
    refine ⟨b2, (val_pos b2).1 b4, ?_⟩
    rw [b3, c2]; refine ground_mono (ht.mono inter_subset_left) (inter_subset_inter_right _ ?_)
    rintro p ⟨q, h1, h2, h3⟩; exact ⟨q, h1, by omega, h3⟩

theorem sum_nonpos {α : Type} (g : α → ℝ) : ∀ {l : List α}, (∀ a ∈ l, g a ≤ 0) → (l.map g).sum ≤ 0
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp); have h2 := sum_nonpos g (l := l) fun b hb => h b (by simp [hb])
    simp only [List.map_cons, List.sum_cons]; linarith

/-- The areas of several sets add up to more than the area of all of them together exactly when two of them share area. -/
theorem overlap_iff {K : ℤ → ℝ} {S : Set Pt} (hS : Tame K S) (mS : MeasurableSet S) (f : ℤ → Set Pt) (mf : ∀ k, MeasurableSet (f k)) : ∀ l : List ℤ, l.Nodup →
    (ground K (S ∩ {p | ∃ a ∈ l, p ∈ f a}) < (l.map fun a => ground K (S ∩ f a)).sum ↔ ∃ j ∈ l, ∃ k ∈ l, j ≠ k ∧ 0 < ground K (S ∩ (f j ∩ f k)))
  | [], _ => by simp [ground]
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have ih := overlap_iff hS mS f mf l h2
    set U := {p | ∃ b ∈ l, p ∈ f b} with hU
    have mU : MeasurableSet U := by
      have : U = ⋃ b ∈ {b | b ∈ l}, f b := by ext p; simp [hU]
      rw [this]; exact MeasurableSet.biUnion (l.finite_toSet.countable) fun b _ => mf b
    have e : S ∩ {p | ∃ b ∈ a :: l, p ∈ f b} = (S ∩ U) ∪ ((S ∩ f a) \ U) := by
      ext p; simp only [mem_inter_iff, mem_setOf_eq, mem_union, List.exists_mem_cons_iff, mem_diff, hU]
      by_cases h : ∃ x ∈ l, p ∈ f x <;> simp only [h, or_true, and_true, true_or, or_false, not_true_eq_false, not_false_eq_true, and_false, false_or]
    have t1 : Tame K (S ∩ f a) := hS.mono inter_subset_left
    have g1 : ground K (S ∩ {p | ∃ b ∈ a :: l, p ∈ f b}) = ground K (S ∩ U) + ground K ((S ∩ f a) \ U) := by
      rw [e, ground_union (hS.mono (union_subset inter_subset_left (diff_subset.trans inter_subset_left))) ((mS.inter (mf a)).diff mU)]
      rw [disjoint_left]; rintro p ⟨_, h3⟩ ⟨_, h4⟩; exact h4 h3
    have g2 := ground_split t1 mU
    have le := ground_list_le hS f l
    have n0 : 0 ≤ ground K (S ∩ f a ∩ U) := ground_nonneg (t1.mono inter_subset_left)
    have both : 0 < ground K (S ∩ f a ∩ U) ↔ ∃ k ∈ l, 0 < ground K (S ∩ (f a ∩ f k)) := by
      constructor
      · intro hp; by_contra hn; push Not at hn
        have := ground_list_le t1 f l
        have z : (l.map fun b => ground K (S ∩ f a ∩ f b)).sum ≤ 0 := by
          exact sum_nonpos _ fun b hb => by rw [inter_assoc]; exact hn b hb
        linarith
      · rintro ⟨k, hk, hp⟩; refine hp.trans_le (ground_mono (t1.mono inter_subset_left) ?_)
        rintro p ⟨a1, a2, a3⟩; exact ⟨⟨a1, a2⟩, k, hk, a3⟩
    rw [g1, List.map_cons, List.sum_cons]
    constructor
    · intro hlt
      rcases le.lt_or_eq with h3 | h3
      · obtain ⟨j, hj, k, hk, r⟩ := ih.1 h3; exact ⟨j, List.mem_cons_of_mem _ hj, k, List.mem_cons_of_mem _ hk, r⟩
      · obtain ⟨k, hk, hp⟩ := both.1 (by linarith)
        exact ⟨a, List.mem_cons_self, k, List.mem_cons_of_mem _ hk, fun h => h1 (h ▸ hk), hp⟩
    · rintro ⟨j, hj, k, hk, hne, hp⟩
      rcases List.mem_cons.1 hj with rfl | j1 <;> rcases List.mem_cons.1 hk with rfl | k1
      · exact absurd rfl hne
      · have := both.2 ⟨k, k1, hp⟩; linarith
      · have := both.2 ⟨j, j1, by rw [inter_comm (f k)]; exact hp⟩; linarith
      · have := ih.2 ⟨j, j1, k, k1, hne, hp⟩; linarith

theorem regionOf_measurable {u : ℤ} (hu : 0 < u) (l : List Polygon) (k : ℤ) : MeasurableSet (regionOf u l k) := by
  rw [← region_points]; exact points_measurable hu _

/-- **The double area** is above 0 exactly when two regions share area inside the shape. -/
theorem double_iff (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (hw : Between u w) (layer : List Polygon) :
    let m := measure s u w layer; let K := fun j => (cell s j : ℝ)
    val m.cover < val (Vox.total m.each) ↔ ∃ j k, 0 < j ∧ 0 < k ∧ j ≠ k ∧ 0 < ground K (points u w ∩ (regionOf u layer j ∩ regionOf u layer k)) := by
  intro m K
  have ht := points_tame s hu hw
  obtain ⟨t1, t2⟩ := total_ok m.each fun e he => ((measure_ok s hu w layer).2.2.2.1 e he).2.1
  set l' := around (shape_box w .nothing) layer with hl
  have h1 : val m.cover = ground K (points u w ∩ {p | ∃ k ∈ keys l', p ∈ regionOf u l' k}) := by
    rw [show m.cover = shared s u w (all_regions l') from rfl, (shared_ok s hu w _).2, all_points]; congr 2
    ext p; simp only [mem_setOf_eq, regionOf, (keys_ok l').2]
    constructor
    · rintro ⟨q, h1, h2⟩; exact ⟨q.key, ⟨q, h1, rfl⟩, q, h1, rfl, h2⟩
    · rintro ⟨k, _, q, h1, _, h2⟩; exact ⟨q, h1, h2⟩
  have h2 : val (Vox.total m.each) = ((keys l').map fun k => ground K (points u w ∩ regionOf u l' k)).sum := by
    rw [t2, show m.each = amounts s u w l' (keys l') from rfl, amounts_sum s hu hw]
    congr 1; refine List.map_congr_left fun k _ => ?_; rw [(shared_ok s hu w _).2, region_points]
  have hd : (keys l').Nodup := (keys_ok l').1.imp fun h => h.ne
  rw [h1, h2, overlap_iff ht (points_measurable hu w) _ (regionOf_measurable hu l') _ hd]
  have same : ∀ j k, 0 < j → 0 < k → points u w ∩ (regionOf u l' j ∩ regionOf u l' k) = points u w ∩ (regionOf u layer j ∩ regionOf u layer k) := by
    intro j k hj hk
    rw [inter_inter_distrib_left, hl, region_around hu w layer hj, region_around hu w layer hk, ← inter_inter_distrib_left]
  have kp : ∀ k ∈ keys l', 0 < k := by
    intro k hk; obtain ⟨q, hq, h⟩ := ((keys_ok l').2 k).1 hk; rw [← h]; exact ((around_mem layer).1 hq).2.1
  constructor
  · rintro ⟨j, hj, k, hk, hn, h⟩; exact ⟨j, k, kp j hj, kp k hk, hn, same j k (kp j hj) (kp k hk) ▸ h⟩
  · rintro ⟨j, k, hj, hk, hn, h⟩; rw [← same j k hj hk] at h
    have hne : (points u w ∩ (regionOf u l' j ∩ regionOf u l' k)).Nonempty := by
      by_contra hx; rw [not_nonempty_iff_eq_empty] at hx; rw [hx, ground_empty K rfl] at h; exact absurd h (lt_irrefl _)
    obtain ⟨p, _, ⟨q, a, b, _⟩, ⟨r, c, d, _⟩⟩ := hne
    exact ⟨j, ((keys_ok l').2 j).2 ⟨q, a, b⟩, k, ((keys_ok l').2 k).2 ⟨r, c, d⟩, hn, h⟩

/-! ## Pixels -/

/-- The pixel in row `r` and column `c`: from x0 + c dx to x0 + (c + 1) dx, and from y0 - (r + 1) dy to y0 - r dy. -/
def pixelOf (u : ℤ) (g : Grid) (r c : ℤ) : Set Pt := {p | ((g.left : ℝ) + c * g.wide) / (100 * u) ≤ p.1 ∧ p.1 < ((g.left : ℝ) + (c + 1) * g.wide) / (100 * u) ∧
    ((g.top : ℝ) - (r + 1) * g.high) / (100 * u) ≤ p.2 ∧ p.2 < ((g.top : ℝ) - r * g.high) / (100 * u)}

theorem rectangle_points {u : ℤ} (hu : 0 < u) {g : Grid} (h1 : 0 < g.wide) (h2 : 0 < g.high) (r c : ℤ) : points u (rectangle g r c) = pixelOf u g r c := by
  have : rectangle g r c = box4 (g.left + c * g.wide) (g.left + c * g.wide + g.wide) (g.top - r * g.high - g.high) (g.top - r * g.high) := rfl
  rw [this, points_box hu (by omega) (by omega)]; ext p
  simp only [mem_prod, mem_Ico, pixelOf, mem_setOf_eq]; push_cast
  rw [show (g.left : ℝ) + c * g.wide + g.wide = g.left + (c + 1) * g.wide by ring, show (g.top : ℝ) - r * g.high - g.high = g.top - (r + 1) * g.high by ring]; tauto

/-- One pixel comes before another: in a row further north, or further west in the same row. -/
def Sooner (a b : Pixel) : Prop := a.row < b.row ∨ a.row = b.row ∧ a.column < b.column

theorem along_ok (s : Surface) (u : ℤ) (w : List (List (List Corner))) (g : Grid) (east r : ℤ) (h1 : 0 < g.wide) (rest : List Pixel) (hr : ∀ e ∈ rest, r < e.row)
    (ho : rest.Pairwise Sooner) : ∀ (n : ℕ) (c : ℤ), (g.columns - c).toNat ≤ n → (along s u w g east r c rest).Pairwise Sooner ∧
      ∀ e, e ∈ along s u w g east r c rest ↔ e ∈ rest ∨ (e.row = r ∧ c ≤ e.column ∧ e.column < g.columns ∧ g.left + e.column * g.wide < east ∧
        e.inside_it = shared s u w (rectangle g r e.column) ∧ 0 < e.inside_it.n) := by
  intro n
  induction n with
  | zero => intro c hc; unfold along; have : ¬ c < g.columns := by omega
            simp only [this, decide_false, Bool.false_and, Bool.false_eq_true, if_false]
            exact ⟨ho, fun e => ⟨Or.inl, fun h => h.elim id (fun h => by omega)⟩⟩
  | succ n ih =>
    intro c hc; unfold along
    by_cases h : c < g.columns ∧ g.left + c * g.wide < east
    · obtain ⟨i1, i2⟩ := ih (c + 1) (by omega)
      simp only [h.1, h.2, decide_true, Bool.and_true, if_true]
      by_cases a : 0 < (shared s u w (rectangle g r c)).n
      · simp only [a, decide_true, if_true]
        refine ⟨List.pairwise_cons.2 ⟨fun e he => ?_, i1⟩, fun e => ?_⟩
        · rcases (i2 e).1 he with h | h; exacts [Or.inl (hr e h), Or.inr ⟨h.1.symm, by show c < e.column; omega⟩]
        · rw [List.mem_cons, i2]; constructor
          · rintro (rfl | h' | h'); exacts [Or.inr ⟨rfl, le_rfl, h.1, h.2, rfl, a⟩, Or.inl h', Or.inr ⟨h'.1, by omega, h'.2.2⟩]
          · rintro (h' | ⟨a1, a2, a3⟩); · exact Or.inr (Or.inl h')
            rcases a2.eq_or_lt with h' | h'
            · left; rcases e with ⟨x, y, z⟩; simp only at *; subst a1 h'; rw [a3.2.2.1]
            · exact Or.inr (Or.inr ⟨a1, by omega, a3⟩)
      · simp only [a, decide_false, Bool.false_eq_true, if_false]
        refine ⟨i1, fun e => ?_⟩
        rw [i2]; refine or_congr_right ⟨fun h' => ⟨h'.1, by omega, h'.2.2⟩, fun ⟨a1, a2, a3⟩ => ⟨a1, ?_, a3⟩⟩
        rcases a2.eq_or_lt with h' | h'
        · exfalso; apply a; rw [h', ← a3.2.2.1]; exact a3.2.2.2
        · omega
    · have : (decide (c < g.columns) && decide (g.left + c * g.wide < east)) = false := by rw [Bool.eq_false_iff]; simpa using h
      simp only [this, Bool.false_eq_true, if_false]
      refine ⟨ho, fun e => ⟨Or.inl, fun h' => h'.elim id fun ⟨_, a2, a3, a4, _⟩ => absurd ⟨by omega, ?_⟩ h⟩⟩
      have : c * g.wide ≤ e.column * g.wide := mul_le_mul_of_nonneg_right a2 h1.le
      omega

theorem down_ok (s : Surface) (u : ℤ) (w : List (List (List Corner))) (g : Grid) (west east south : ℤ) (h1 : 0 < g.wide) (h2 : 0 < g.high) : ∀ (n : ℕ) (r : ℤ), (g.rows - r).toNat ≤ n →
    (down s u w g west east south r).Pairwise Sooner ∧
      ∀ e, e ∈ down s u w g west east south r ↔ r ≤ e.row ∧ e.row < g.rows ∧ south < g.top - e.row * g.high ∧ most 0 ((west - g.left) / g.wide) ≤ e.column ∧ e.column < g.columns ∧
        g.left + e.column * g.wide < east ∧ e.inside_it = shared s u w (rectangle g e.row e.column) ∧ 0 < e.inside_it.n := by
  intro n
  induction n with
  | zero => intro r hr; unfold down; have : ¬ r < g.rows := by omega
            simp only [this, decide_false, Bool.false_and, Bool.false_eq_true, if_false]
            exact ⟨List.Pairwise.nil, fun e => ⟨fun h => absurd h (by simp), fun h => by omega⟩⟩
  | succ n ih =>
    intro r hr; unfold down
    by_cases h : r < g.rows ∧ south < g.top - r * g.high
    · obtain ⟨i1, i2⟩ := ih (r + 1) (by omega)
      simp only [h.1, h.2, decide_true, Bool.and_true, if_true]
      obtain ⟨j1, j2⟩ := along_ok s u w g east r h1 _ (fun e he => by have := ((i2 e).1 he).1; omega) i1 _ (most 0 ((west - g.left) / g.wide)) le_rfl
      refine ⟨j1, fun e => ?_⟩
      rw [j2, i2]; constructor
      · rintro (⟨a, b⟩ | ⟨a, b, c, d, f, k⟩); exacts [⟨by omega, b⟩, ⟨a.ge, a ▸ h.1, a ▸ h.2, b, c, d, a ▸ f, k⟩]
      · rintro ⟨a, b, c, d, f, k, m⟩
        rcases a.eq_or_lt with h' | h'
        · exact Or.inr ⟨h'.symm, d, f, k, h' ▸ m.1, m.2⟩
        · exact Or.inl ⟨by omega, b, c, d, f, k, m⟩
    · have : (decide (r < g.rows) && decide (south < g.top - r * g.high)) = false := by rw [Bool.eq_false_iff]; simpa using h
      simp only [this, Bool.false_eq_true, if_false]
      refine ⟨List.Pairwise.nil, fun e => ⟨fun h => absurd h (by simp), fun ⟨a1, a2, a3, _⟩ => absurd ⟨by omega, ?_⟩ h⟩⟩
      have : r * g.high ≤ e.row * g.high := mul_le_mul_of_nonneg_right a1 h2.le
      omega

/-- **Pixels.** The list has every pixel of the grid that shares an area above 0 with the shape, once, row by row, with that area. -/
theorem pixels_ok (s : Surface) {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) {g : Grid} (h1 : 0 < g.wide) (h2 : 0 < g.high) :
    let K := fun j => (cell s j : ℝ)
    (pixels s u w g).Pairwise Sooner ∧
    (∀ e ∈ pixels s u w g, (0 ≤ e.row ∧ e.row < g.rows ∧ 0 ≤ e.column ∧ e.column < g.columns) ∧ Good e.inside_it ∧
      val e.inside_it = ground K (points u w ∩ pixelOf u g e.row e.column) ∧ 0 < val e.inside_it) ∧
    ∀ r c, 0 ≤ r → r < g.rows → 0 ≤ c → c < g.columns → 0 < ground K (points u w ∩ pixelOf u g r c) → ∃ e ∈ pixels s u w g, e.row = r ∧ e.column = c := by
  intro K
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hr : 0 < 100 * (u : ℝ) := by linarith
  have shr : ∀ r c, Good (shared s u w (rectangle g r c)) ∧ val (shared s u w (rectangle g r c)) = ground K (points u w ∩ pixelOf u g r c) := by
    intro r c; obtain ⟨a, b⟩ := shared_ok s hu w (rectangle g r c); exact ⟨a, by rw [b, rectangle_points hu h1 h2]⟩
  unfold pixels
  rcases hbox : shape_box w .nothing with _ | ⟨we, ea, so, no⟩
  · simp only
    refine ⟨List.Pairwise.nil, by simp, fun r c _ _ _ _ h => ?_⟩
    have : points u w = ∅ := by
      ext p; simp only [mem_empty_iff_false, iff_false, points_iff hu]; intro h; have := shape_box_has h; rw [hbox] at this; exact this
    rw [this, empty_inter, ground_empty K rfl] at h; exact absurd h (lt_irrefl _)
  · simp only
    obtain ⟨d1, d2⟩ := down_ok s u w g we ea so h1 h2 _ (most 0 ((g.top - no) / g.high)) le_rfl
    refine ⟨d1, fun e he => ?_, fun r c r0 r1 c0 c1 h => ?_⟩
    · obtain ⟨a1, a2, _, a3, a4, _, a5, a6⟩ := (d2 e).1 he
      obtain ⟨g1, g2⟩ := shr e.row e.column
      rw [most_eq] at a1 a3
      rw [a5]; exact ⟨⟨le_trans (le_max_left _ _) a1, a2, le_trans (le_max_left _ _) a3, a4⟩, g1, g2, (val_pos g1).2 (a5 ▸ a6)⟩
    · obtain ⟨g1, g2⟩ := shr r c
      have hn := (val_pos g1).1 (g2 ▸ h)
      -- There is a point in both, and so the pixel is in the rows and columns that are looked at.
      have hne : (points u w ∩ pixelOf u g r c).Nonempty := by
        by_contra hx; rw [not_nonempty_iff_eq_empty] at hx; rw [hx, ground_empty K rfl] at h; exact absurd h (lt_irrefl _)
      obtain ⟨p, p1, q1, q2, q3, q4⟩ := hne
      have b := shape_box_has ((points_iff hu w p).1 p1); rw [hbox] at b
      obtain ⟨b1, b2, b3, b4⟩ := b; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at b1 b2 b3 b4
      rw [div_le_iff₀ hr] at q1 q3; rw [lt_div_iff₀ hr] at q2 q4
      have e1 : so < g.top - r * g.high := by have : (so : ℝ) < g.top - r * g.high := by linarith
                                              exact_mod_cast this
      have e2 : g.left + c * g.wide < ea := by have : (g.left : ℝ) + c * g.wide < ea := by linarith
                                               exact_mod_cast this
      have e3 : we - g.left < (c + 1) * g.wide := by have : (we : ℝ) - g.left < (c + 1) * g.wide := by linarith
                                                     exact_mod_cast this
      have e4 : g.top - no < (r + 1) * g.high := by have : (g.top : ℝ) - no < (r + 1) * g.high := by linarith
                                                    exact_mod_cast this
      refine ⟨⟨r, c, shared s u w (rectangle g r c)⟩, (d2 _).2 ⟨?_, r1, e1, ?_, c1, e2, rfl, hn⟩, rfl, rfl⟩
      · rw [most_eq]; have := Int.ediv_lt_of_lt_mul h2 e4; show max 0 _ ≤ r; omega
      · rw [most_eq]; have := Int.ediv_lt_of_lt_mul h1 e3; show max 0 _ ≤ c; omega

theorem total_pixels_ok : ∀ l : List Pixel, (∀ e ∈ l, Good e.inside_it) → Good (total_pixels l) ∧ val (total_pixels l) = (l.map fun e => val e.inside_it).sum
  | [], _ => by simp [total_pixels, zero_good]
  | e :: l, h => by
    obtain ⟨h1, h2⟩ := total_pixels_ok l (fun f hf => h f (by simp [hf]))
    obtain ⟨p1, p2⟩ := plus_ok (h e (by simp)) h1
    exact ⟨p1, by rw [total_pixels, p2, h2]; simp⟩

theorem each_pixel_ok : ∀ l : List Pixel, (∀ e ∈ l, Good e.inside_it ∧ 0 < e.inside_it.n) → each_pixel l = true
  | [], _ => rfl
  | e :: l, h => by
    obtain ⟨a, b⟩ := h e (by simp); have a' : 0 < e.inside_it.d := a
    simp [each_pixel, a', b, each_pixel_ok l (fun f hf => h f (by simp [hf]))]

/-- Two pixels have no point in common. -/
theorem pixels_disjoint {u : ℤ} (hu : 0 < u) {g : Grid} (h1 : 0 < g.wide) (h2 : 0 < g.high) {a b : Pixel} (h : Sooner a b) :
    Disjoint (pixelOf u g a.row a.column) (pixelOf u g b.row b.column) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hr : 0 < 100 * (u : ℝ) := by linarith
  have h1' : (0 : ℝ) < g.wide := by exact_mod_cast h1
  have h2' : (0 : ℝ) < g.high := by exact_mod_cast h2
  rw [disjoint_left]; rintro p ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
  rw [div_le_iff₀ hr] at a1 a3 b1 b3; rw [lt_div_iff₀ hr] at a2 a4 b2 b4
  rcases h with h | ⟨h, h'⟩
  · have : (a.row : ℝ) + 1 ≤ b.row := by exact_mod_cast h
    nlinarith
  · have : (a.column : ℝ) + 1 ≤ b.column := by exact_mod_cast h'
    nlinarith

/-- **`sound_pixels` holds for every shape between 60 degrees south and north.** -/
theorem pixels_sound (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (hw : Between u w) {g : Grid} (h1 : 0 < g.wide) (h2 : 0 < g.high) :
    sound_pixels (Vox.area s u w) (pixels s u w g) = true := by
  obtain ⟨o, m, -⟩ := pixels_ok s hu w h1 h2
  obtain ⟨a1, a2⟩ := area_ok s hu w
  obtain ⟨t1, t2⟩ := total_pixels_ok _ fun e he => (m e he).2.1
  have ht := points_tame s hu hw
  unfold sound_pixels; simp only [Bool.and_eq_true]
  refine ⟨(fine_iff a1).2 (a2 ▸ ground_nonneg ht), each_pixel_ok _ fun e he => ⟨(m e he).2.1, (val_pos (m e he).2.1).1 (m e he).2.2.2⟩, (at_most_iff t1 a1).2 ?_⟩
  rw [t2, a2]
  have key : ∀ l : List Pixel, l.Pairwise Sooner → (∀ e ∈ l, val e.inside_it = ground (fun j => (cell s j : ℝ)) (points u w ∩ pixelOf u g e.row e.column)) →
      (l.map fun e => val e.inside_it).sum = ground (fun j => (cell s j : ℝ)) (points u w ∩ {p | ∃ e ∈ l, p ∈ pixelOf u g e.row e.column}) := by
    intro l; induction l with
    | nil => intro _ _; simp [ground]
    | cons e l ih =>
      intro o m; obtain ⟨o1, o2⟩ := List.pairwise_cons.1 o
      have hs : points u w ∩ {p | ∃ b ∈ e :: l, p ∈ pixelOf u g b.row b.column} = (points u w ∩ {p | ∃ b ∈ l, p ∈ pixelOf u g b.row b.column}) ∪ (points u w ∩ pixelOf u g e.row e.column) := by
        ext p; simp only [mem_inter_iff, mem_setOf_eq, mem_union, List.exists_mem_cons_iff, and_or_left]; exact or_comm
      have hm : MeasurableSet (points u w ∩ pixelOf u g e.row e.column) := (points_measurable hu w).inter (rectangle_points hu h1 h2 e.row e.column ▸ points_measurable hu _)
      rw [hs, ground_union (ht.mono (union_subset inter_subset_left inter_subset_left)) hm, List.map_cons, List.sum_cons, m e (by simp), ih o2 (fun f hf => m f (by simp [hf])), add_comm]
      rw [disjoint_left]; rintro p ⟨_, f, hf, h3⟩ ⟨_, h4⟩; exact disjoint_left.1 (pixels_disjoint hu h1 h2 (o1 f hf)) h4 h3
  rw [key _ o fun e he => (m e he).2.2.1]; exact ground_mono ht inter_subset_left

end Shapes
