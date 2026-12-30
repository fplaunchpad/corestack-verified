import Plane
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The segments that leave a point in a level direction: they follow from the others, as at each point as many begin as end. -/
set_option linter.all false
namespace Plane

theorem three (a b : ℚ) : (a < b ∧ a ≤ b ∧ ¬ b ≤ a ∧ ¬ b < a ∧ a ≠ b ∧ b ≠ a) ∨ a = b ∨ (b < a ∧ b ≤ a ∧ ¬ a ≤ b ∧ ¬ a < b ∧ a ≠ b ∧ b ≠ a) := by
  rcases lt_trichotomy a b with h | h | h
  exacts [Or.inl ⟨h, h.le, not_le.2 h, not_lt.2 h.le, h.ne, h.ne'⟩, Or.inr (Or.inl h), Or.inr (Or.inr ⟨h, h.le, not_le.2 h, not_lt.2 h.le, h.ne', h.ne⟩)]

/-- 1 where a segment begins, less 1 where it ends. -/
def ends (s : Seg) (p : Pt) : ℤ := (if s.1 = p then 1 else 0) - (if s.2 = p then 1 else 0)
def slope (s : Seg) : ℚ := (s.2.1 - s.1.1) / (s.2.2 - s.1.2)

theorem leaves_level {s : Seg} (h : s.1.2 = s.2.2) (p : Pt) : leaves s p (1, 0) + leaves s p (-1, 0) = ends s p ∧ ∀ m c : ℚ, c ≠ 0 → leaves s p (m, c) = 0 := by
  constructor
  · unfold leaves ends far left
    have e1 : s.1 = p ↔ s.1.1 = p.1 ∧ s.1.2 = p.2 := Prod.ext_iff
    have e2 : s.2 = p ↔ s.2.1 = p.1 ∧ s.1.2 = p.2 := by rw [Prod.ext_iff, h]
    simp only [e1, e2, ← h, sub_self, zero_mul, mul_zero, sub_zero, if_true, true_and, and_true, one_mul, neg_one_mul, neg_le_neg_iff, neg_lt_neg_iff, mul_eq_zero, sub_eq_zero]
    by_cases y : s.1.2 = p.2
    · simp only [y, or_true, if_true, and_true]
      rcases three s.1.1 p.1 with a | a | a <;> rcases three s.2.1 p.1 with b | b | b <;>
        simp [a, b]
    · have y' : ¬ p.2 = s.1.2 := fun x => y x.symm
      simp only [y, y', or_false, and_false, if_false]
      by_cases x : s.2.1 = s.1.1
      · simp only [x, if_true]; split_ifs <;> first | rfl | (exfalso; linarith [‹_ ≤ _ ∧ _ < _›.1, ‹_ ≤ _ ∧ _ < _›.2])
      · simp [x]
  · intro m c hc; unfold leaves far; simp only [hc, if_false, ← h]
    split_ifs <;> first | rfl | (exfalso; linarith [‹_ ≤ _ ∧ _ < _›.1, ‹_ ≤ _ ∧ _ < _›.2])

theorem leaves_steep {s : Seg} (h : s.1.2 ≠ s.2.2) (p : Pt) : leaves s p (1, 0) = 0 ∧ leaves s p (-1, 0) = 0 ∧
    leaves s p (slope s, 1) + leaves s p (-slope s, -1) = ends s p ∧ ∀ m, m ≠ slope s → leaves s p (m, 1) = 0 ∧ leaves s p (-m, -1) = 0 := by
  have h' : s.2.2 - s.1.2 ≠ 0 := fun x => h (by linarith)
  have sl : s.2.1 - s.1.1 = (s.2.2 - s.1.2) * slope s := by unfold slope; field_simp
  have no : ∀ m c : ℚ, c ≠ 0 → m ≠ slope s → ¬ ((s.2.1 - s.1.1) * c = (s.2.2 - s.1.2) * (m * c)) := fun m c hc hm x => by
    rw [sl] at x; apply hm; have := mul_left_cancel₀ (mul_ne_zero h' hc) (show (s.2.2 - s.1.2) * c * m = (s.2.2 - s.1.2) * c * slope s by linarith); exact this
  refine ⟨?_, ?_, ?_, fun m hm => ⟨?_, ?_⟩⟩
  · exact if_neg fun x => h (by have := x.2; simp only [mul_zero] at this; linarith)
  · exact if_neg fun x => h (by have := x.2; simp only [mul_zero] at this; linarith)
  · have e1 : s.1 = p ↔ left s p = 0 ∧ s.1.2 = p.2 := by
      rw [Prod.ext_iff]; unfold left; constructor
      · rintro ⟨a, b⟩; exact ⟨by rw [a, b]; ring, b⟩
      · rintro ⟨a, b⟩; rw [b] at a h'; refine ⟨?_, b⟩
        have : (s.2.2 - p.2) * (p.1 - s.1.1) = 0 := by linarith
        rcases mul_eq_zero.1 this with x | x; exacts [absurd x h', by linarith]
    have e2 : s.2 = p ↔ left s p = 0 ∧ s.2.2 = p.2 := by
      rw [Prod.ext_iff]; unfold left; constructor
      · rintro ⟨a, b⟩; exact ⟨by rw [a, b]; ring, b⟩
      · rintro ⟨a, b⟩; rw [b] at a h'; refine ⟨?_, b⟩
        have : (p.2 - s.1.2) * (s.2.1 - p.1) = 0 := by linarith
        rcases mul_eq_zero.1 this with x | x; exacts [absurd x h', by linarith]
    unfold leaves ends far
    simp only [e1, e2, sl, mul_one, mul_neg, true_and, and_true, one_ne_zero, neg_eq_zero, if_false, one_mul, neg_one_mul, neg_mul, neg_le_neg_iff, neg_lt_neg_iff]
    by_cases o : left s p = 0
    · simp only [o, true_and, if_true]
      rcases three s.1.2 p.2 with a | a | a <;> rcases three s.2.2 p.2 with b | b | b <;>
        first
        | exact absurd ((show s.1.2 = p.2 from a).trans (show s.2.2 = p.2 from b).symm) h
        | simp [a, b]
    · simp [o]
  · unfold leaves; have := no m 1 one_ne_zero hm; simp only [mul_one] at this; simp [this]
  · unfold leaves; have := no m (-1) (by norm_num) hm; simp only [mul_neg, mul_one] at this; simp only [mul_neg, mul_one, this, and_false, if_false]

/-- The segments that leave a point in all directions, for a set of slopes that has that of the segment. -/
theorem ends_leaves (s : Seg) (p : Pt) (m : Finset ℚ) (h : slope s ∈ m) :
    ends s p = leaves s p (1, 0) + leaves s p (-1, 0) + ∑ a ∈ m, (leaves s p (a, 1) + leaves s p (-a, -1)) := by
  by_cases v : s.1.2 = s.2.2
  · obtain ⟨a, b⟩ := leaves_level v p
    rw [Finset.sum_eq_zero fun x _ => by rw [b x 1 one_ne_zero, b (-x) (-1) (by norm_num), add_zero], a, add_zero]
  · obtain ⟨a, b, c, d⟩ := leaves_steep v p
    rw [Finset.sum_eq_single (slope s) (fun x _ hx => by rw [(d x hx).1, (d x hx).2, add_zero]) (fun x => absurd h x), a, b, c]; ring
theorem total_ends (p : Pt) (m : Finset ℚ) : ∀ l : List Seg, (∀ s ∈ l, slope s ∈ m) →
    total (ends · p) l = total (leaves · p (1, 0)) l + total (leaves · p (-1, 0)) l + ∑ a ∈ m, (total (leaves · p (a, 1)) l + total (leaves · p (-a, -1)) l)
  | [], _ => by simp [total]
  | s :: l, h => by
    have ih := total_ends p m l fun t ht => h t (List.mem_cons_of_mem _ ht)
    have e := ends_leaves s p m (h s List.mem_cons_self)
    simp only [total, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih e ⊢; rw [ih, e]; ring

/-- What comes in from the west at a point leaves each point a little further west to the east. -/
theorem west_east (s : Seg) (p : Pt) : Soon fun e => leaves s p (-1, 0) = - leaves s (p.1 - e, p.2) (1, 0) := by
  refine ((soon_pos (p.1 - s.1.1) (-1)).and ((soon_pos (p.1 - s.2.1) (-1)).and ((soon_pos (s.1.1 - p.1) 1).and (soon_pos (s.2.1 - p.1) 1)))).mono ?_
  rintro e e0 ⟨h1, h2, h3, h4⟩
  by_cases v : s.2.2 - s.1.2 = 0
  · have w : left s (p.1 - e, p.2) = left s p := by simp only [left, v]; ring
    have a1 : s.1.1 ≤ p.1 - e ↔ s.1.1 < p.1 := by
      constructor
      · intro; linarith
      · intro x; have := h1.2 (Or.inl (by linarith)); linarith
    have a2 : s.2.1 ≤ p.1 - e ↔ s.2.1 < p.1 := by
      constructor
      · intro; linarith
      · intro x; have := h2.2 (Or.inl (by linarith)); linarith
    have a3 : p.1 - e < s.1.1 ↔ p.1 ≤ s.1.1 := by rw [← not_le, a1, not_lt]
    have a4 : p.1 - e < s.2.1 ↔ p.1 ≤ s.2.1 := by rw [← not_le, a2, not_lt]
    unfold leaves; simp only [w, far, if_true, one_mul, neg_one_mul, neg_le_neg_iff, neg_lt_neg_iff, a1, a2, a3, a4, v, mul_zero, zero_mul, and_true]
    rcases three s.1.1 p.1 with a | a | a <;> rcases three s.2.1 p.1 with b | b | b <;> simp [a, b] <;> split_ifs <;> rfl
  · have n : ∀ q c, c ≠ 0 → leaves s q (c, 0) = 0 := fun q c hc => if_neg fun x => (mul_ne_zero v hc) (by have := x.2; simp only [mul_zero] at this; exact this.symm)
    rw [n _ _ (by norm_num), n _ _ (by norm_num), neg_zero]

/-- Two lists that have the same segments leaving each point in each direction that is not level, and that have as many beginnings as ends at each point, have the
same ones leaving to the east. -/
theorem east {k l : List Seg} (h : ∀ p d : Pt, d.2 ≠ 0 → total (leaves · p d) k = total (leaves · p d) l)
    (hk : ∀ p, total (ends · p) k = 0) (hl : ∀ p, total (ends · p) l = 0) :
    (∀ p, total (leaves · p (1, 0)) k = total (leaves · p (1, 0)) l) ∧ ∀ p, total (leaves · p (-1, 0)) k = total (leaves · p (-1, 0)) l := by
  classical
  have both : ∀ p, total (leaves · p (1, 0)) k + total (leaves · p (-1, 0)) k = total (leaves · p (1, 0)) l + total (leaves · p (-1, 0)) l := by
    intro p
    have a := total_ends p ((k ++ l).map slope).toFinset k fun s hs => by simp only [List.mem_toFinset, List.mem_map]; exact ⟨s, by simp [hs], rfl⟩
    have b := total_ends p ((k ++ l).map slope).toFinset l fun s hs => by simp only [List.mem_toFinset, List.mem_map]; exact ⟨s, by simp [hs], rfl⟩
    rw [hk] at a; rw [hl] at b
    rw [Finset.sum_congr rfl fun m _ => by rw [h p (m, 1) (by norm_num), h p (-m, -1) (by norm_num)]] at a
    linarith
  have r : ∀ p, total (leaves · p (1, 0)) k = total (leaves · p (1, 0)) l := by
    -- The places at which a segment begins or ends.
    set b : Finset ℚ := ((k ++ l).map fun s => s.1.1).toFinset ∪ ((k ++ l).map fun s => s.2.1).toFinset with hb
    have b1 : ∀ s ∈ k ++ l, s.1.1 ∈ b := fun s hs => by rw [hb, Finset.mem_union]; left; simp only [List.mem_toFinset, List.mem_map]; exact ⟨s, hs, rfl⟩
    have b2 : ∀ s ∈ k ++ l, s.2.1 ∈ b := fun s hs => by rw [hb, Finset.mem_union]; right; simp only [List.mem_toFinset, List.mem_map]; exact ⟨s, hs, rfl⟩
    clear_value b
    suffices H : ∀ n : ℕ, ∀ x y : ℚ, (b.filter (· ≤ x)).card = n → total (leaves · (x, y) (1, 0)) k = total (leaves · (x, y) (1, 0)) l from fun p => H _ p.1 p.2 rfl
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hn
      rcases (b.filter (· ≤ x)).eq_empty_or_nonempty with z | z
      · have no : ∀ s ∈ k ++ l, leaves s (x, y) (1, 0) = 0 := fun s hs => by
          have a1 : ¬ s.1.1 ≤ x := fun u => by have : s.1.1 ∈ b.filter (· ≤ x) := Finset.mem_filter.2 ⟨b1 s hs, u⟩; rw [z] at this; simp at this
          have a2 : ¬ s.2.1 ≤ x := fun u => by have : s.2.1 ∈ b.filter (· ≤ x) := Finset.mem_filter.2 ⟨b2 s hs, u⟩; rw [z] at this; simp at this
          unfold leaves far; simp [a1, a2]
        rw [total_same (g := fun _ => 0) fun s hs => no s (by simp [hs]), total_same (g := fun _ => 0) fun s hs => no s (by simp [hs])]; simp [total]
      · obtain ⟨c, hc, top⟩ := Finset.exists_max_image _ id z
        simp only [id, Finset.mem_filter] at hc top
        have same : ∀ s ∈ k ++ l, leaves s (x, y) (1, 0) = leaves s (c, y) (1, 0) := fun s hs => by
          by_cases v : s.2.2 - s.1.2 = 0
          · have u1 : s.1.1 ≤ x ↔ s.1.1 ≤ c := ⟨fun u => top _ ⟨b1 s hs, u⟩, fun u => u.trans hc.2⟩
            have u2 : s.2.1 ≤ x ↔ s.2.1 ≤ c := ⟨fun u => top _ ⟨b2 s hs, u⟩, fun u => u.trans hc.2⟩
            have u3 : x < s.1.1 ↔ c < s.1.1 := by rw [← not_le, u1, not_le]
            have u4 : x < s.2.1 ↔ c < s.2.1 := by rw [← not_le, u2, not_le]
            unfold leaves far left; simp only [v, if_true, one_mul, u1, u2, u3, u4, zero_mul]
          · have n : ∀ q, leaves s q (1, 0) = 0 := fun q => if_neg fun x => v (by have := x.2; simp only [mul_zero, mul_one] at this; exact this.symm)
            rw [n, n]
        obtain ⟨e, e0, he⟩ := (Soon.all (l := k ++ l) fun s _ => west_east s (c, y)).one
        have less : (b.filter (· ≤ c - e)).card < n := by
          rw [← hn]; refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨c, by simp [hc], by simp [e0]⟩)
          intro t ht; simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, by linarith [ht.2, hc.2]⟩
        have i := ih _ less (c - e) y rfl
        have w : total (leaves · (c, y) (-1, 0)) k = total (leaves · (c, y) (-1, 0)) l := by
          rw [total_same fun s hs => he s (by simp [hs]), total_same (l := l) fun s hs => he s (by simp [hs]), total_neg, total_neg, i]
        rw [total_same fun s hs => same s (by simp [hs]), total_same (l := l) fun s hs => same s (by simp [hs])]
        have := both (c, y); linarith
  exact ⟨r, fun p => by have := both p; have := r p; linarith⟩

/-- In each direction the same. -/
theorem same_leaves {k l g : List Seg} (h : ∀ p, (∀ s ∈ g, ¬ On s p) → (∀ s ∈ k, ¬ On s p) → (∀ s ∈ l, ¬ On s p) → total (turn · p) k = total (turn · p) l)
    (hk : ∀ p, total (ends · p) k = 0) (hl : ∀ p, total (ends · p) l = 0) (p d : Pt) (d0 : d ≠ 0) : total (leaves · p d) k = total (leaves · p d) l := by
  by_cases v : d.2 = 0
  · have e := east (slanted h) hk hl
    rcases lt_trichotomy d.1 0 with u | u | u
    · have c : ∀ s : Seg, leaves s p d = leaves s p (-1, 0) := fun s => by
        unfold leaves far; simp only [v, if_true, mul_zero, mul_le_mul_left_of_neg u, mul_lt_mul_left_of_neg u, neg_one_mul, neg_le_neg_iff, neg_lt_neg_iff, zero_eq_mul, u.ne, or_false, show (-1 : ℚ) ≠ 0 by norm_num]
      simp only [c, e.2]
    · exact absurd (Prod.ext u v) d0
    · have c : ∀ s : Seg, leaves s p d = leaves s p (1, 0) := fun s => by
        unfold leaves far; simp only [v, if_true, mul_zero, mul_le_mul_iff_right₀ u, mul_lt_mul_iff_right₀ u, one_mul, zero_eq_mul, u.ne', or_false, one_ne_zero]
      simp only [c, e.1]
  · exact slanted h p d v

end Plane
