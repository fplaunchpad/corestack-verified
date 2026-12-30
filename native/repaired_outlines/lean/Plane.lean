import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat

/-! Segments in the plane of the fractions, and what a list of them does near a point. A segment goes from its first point to its second. -/
set_option linter.all false
namespace Plane

abbrev Pt := ℚ × ℚ
abbrev Seg := Pt × Pt

/-! ## Near 0 -/

/-- True for each number above 0 that is small enough. -/
def Soon (P : ℚ → Prop) : Prop := ∃ r > 0, ∀ e, 0 < e → e < r → P e
theorem Soon.and {P Q : ℚ → Prop} (h : Soon P) (g : Soon Q) : Soon fun e => P e ∧ Q e := by
  obtain ⟨r, r0, h⟩ := h; obtain ⟨t, t0, g⟩ := g
  exact ⟨min r t, lt_min r0 t0, fun e e0 e1 => ⟨h e e0 (e1.trans_le (min_le_left _ _)), g e e0 (e1.trans_le (min_le_right _ _))⟩⟩
theorem Soon.mono {P Q : ℚ → Prop} (h : Soon P) (g : ∀ e, 0 < e → P e → Q e) : Soon Q := by
  obtain ⟨r, r0, h⟩ := h; exact ⟨r, r0, fun e e0 e1 => g e e0 (h e e0 e1)⟩
theorem Soon.all {α : Type} {P : α → ℚ → Prop} : ∀ {l : List α}, (∀ s ∈ l, Soon (P s)) → Soon fun e => ∀ s ∈ l, P s e
  | [], _ => ⟨1, one_pos, fun _ _ _ s h => by simp at h⟩
  | a :: l, h => ((h a (by simp)).and (Soon.all fun s hs => h s (List.mem_cons_of_mem _ hs))).mono fun e _ g s hs => by
      rcases List.mem_cons.1 hs with rfl | hs; exacts [g.1, g.2 s hs]
theorem Soon.one {P : ℚ → Prop} (h : Soon P) : ∃ e > 0, P e := by obtain ⟨r, r0, h⟩ := h; exact ⟨r / 2, by linarith, h _ (by linarith) (by linarith)⟩
/-- What the sign of a sum is, when its second part is small. -/
theorem soon_pos (a b : ℚ) : Soon fun e => 0 < a + e * b ↔ 0 < a ∨ (a = 0 ∧ 0 < b) := by
  rcases lt_trichotomy a 0 with h | h | h
  · refine ⟨-a / (|b| + 1), div_pos (by linarith) (by positivity), fun e e0 e1 => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at e1; have := mul_le_mul_of_nonneg_left (le_abs_self b) e0.le
    constructor
    · intro; nlinarith
    · rintro (h' | h'); exacts [by linarith, by linarith [h'.1]]
  · subst h; refine ⟨1, one_pos, fun e e0 _ => ?_⟩; simp [e0]
  · refine ⟨a / (|b| + 1), div_pos h (by positivity), fun e e0 e1 => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at e1; have := mul_le_mul_of_nonneg_left (neg_abs_le b) e0.le
    constructor
    · intro; exact Or.inl h
    · intro; nlinarith
theorem soon_zero (a b : ℚ) : Soon fun e => a + e * b = 0 ↔ a = 0 ∧ b = 0 :=
  ((soon_pos a b).and (soon_pos (-a) (-b))).mono fun e e0 ⟨h, g⟩ => by
    constructor
    · intro z
      have h1 : ¬ (0 < a ∨ (a = 0 ∧ 0 < b)) := fun x => by have := h.2 x; linarith
      have h2 : ¬ (0 < -a ∨ (-a = 0 ∧ 0 < -b)) := fun x => by have := g.2 x; linarith
      push Not at h1 h2
      have a0 : a = 0 := by linarith [h1.1, h2.1]
      exact ⟨a0, by linarith [h1.2 a0, h2.2 (by linarith)]⟩
    · rintro ⟨rfl, rfl⟩; ring

/-! ## The words -/

/-- Above 0 when the point is to the left of the line, and 0 when it is on the line. -/
def left (s : Seg) (p : Pt) : ℚ := (s.2.1 - s.1.1) * (p.2 - s.1.2) - (s.2.2 - s.1.2) * (p.1 - s.1.1)
def On (s : Seg) (p : Pt) : Prop :=
  left s p = 0 ∧ ((s.1.1 ≤ p.1 ∧ p.1 ≤ s.2.1) ∨ (s.2.1 ≤ p.1 ∧ p.1 ≤ s.1.1)) ∧ ((s.1.2 ≤ p.2 ∧ p.2 ≤ s.2.2) ∨ (s.2.2 ≤ p.2 ∧ p.2 ≤ s.1.2))
/-- 1 for a segment that goes north and passes east of the point, -1 for one that goes south there, else 0. -/
def turn (s : Seg) (p : Pt) : ℤ :=
  if s.1.2 ≤ p.2 ∧ p.2 < s.2.2 ∧ 0 < left s p then 1 else if s.2.2 ≤ p.2 ∧ p.2 < s.1.2 ∧ left s p < 0 then -1 else 0
/-- The same for one that passes through the point. -/
def jump (s : Seg) (p : Pt) : ℤ :=
  if s.1.2 ≤ p.2 ∧ p.2 < s.2.2 ∧ left s p = 0 then 1 else if s.2.2 ≤ p.2 ∧ p.2 < s.1.2 ∧ left s p = 0 then -1 else 0
/-- How far a point is in the direction `d`: by its height, and by its width when `d` is level. -/
def far (d p : Pt) : ℚ := if d.2 = 0 then d.1 * p.1 else d.2 * p.2
/-- 1 when the segment leaves the point in the direction `d`, -1 when it comes in from there, else 0. -/
def leaves (s : Seg) (p d : Pt) : ℤ :=
  if left s p = 0 ∧ (s.2.1 - s.1.1) * d.2 = (s.2.2 - s.1.2) * d.1 then
    if far d s.1 ≤ far d p ∧ far d p < far d s.2 then 1 else if far d s.2 ≤ far d p ∧ far d p < far d s.1 then -1 else 0
  else 0
def total (f : Seg → ℤ) (l : List Seg) : ℤ := (l.map f).sum
theorem total_same {f g : Seg → ℤ} : ∀ {l : List Seg}, (∀ s ∈ l, f s = g s) → total f l = total g l := by
  intro l h; unfold total; rw [List.map_congr_left h]
theorem total_minus (f g : Seg → ℤ) : ∀ l : List Seg, total (fun s => f s - g s) l = total f l - total g l
  | [] => by simp [total]
  | a :: l => by have := total_minus f g l; simp only [total, List.map_cons, List.sum_cons] at this ⊢; rw [this]; ring
theorem total_neg (f : Seg → ℤ) : ∀ l : List Seg, total (fun s => - f s) l = - total f l
  | [] => by simp [total]
  | a :: l => by have := total_neg f l; simp only [total, List.map_cons, List.sum_cons] at this ⊢; rw [this]; ring

/-! ## Edges that are not level -/

/-- Between a point just west and one just east of `q` the turns change by the segments through `q`. -/
theorem turn_jump (s : Seg) (q : Pt) (h : ¬ (s.1.2 = s.2.2 ∧ s.1.2 = q.2)) :
    Soon fun e => turn s (q.1 - e, q.2) - turn s (q.1 + e, q.2) = jump s q ∧ ¬ On s (q.1 - e, q.2) ∧ ¬ On s (q.1 + e, q.2) := by
  refine ((soon_pos (left s q) (s.2.2 - s.1.2)).and ((soon_pos (left s q) (-(s.2.2 - s.1.2))).and ((soon_zero (left s q) (s.2.2 - s.1.2)).and (soon_zero (left s q) (-(s.2.2 - s.1.2)))))).mono ?_
  rintro e e0 ⟨h1, h2, h3, h4⟩
  have w : left s (q.1 - e, q.2) = left s q + e * (s.2.2 - s.1.2) := by simp only [left]; ring
  have r : left s (q.1 + e, q.2) = left s q + e * (-(s.2.2 - s.1.2)) := by simp only [left]; ring
  have n1 : left s q + e * (s.2.2 - s.1.2) < 0 ↔ ¬ (0 < left s q + e * (s.2.2 - s.1.2)) ∧ ¬ (left s q + e * (s.2.2 - s.1.2) = 0) := by
    constructor
    · intro x; exact ⟨by linarith, by linarith⟩
    · rintro ⟨x, y⟩; exact lt_of_le_of_ne (not_lt.1 x) y
  have n2 : left s q + e * (-(s.2.2 - s.1.2)) < 0 ↔ ¬ (0 < left s q + e * (-(s.2.2 - s.1.2))) ∧ ¬ (left s q + e * (-(s.2.2 - s.1.2)) = 0) := by
    constructor
    · intro x; exact ⟨by linarith, by linarith⟩
    · rintro ⟨x, y⟩; exact lt_of_le_of_ne (not_lt.1 x) y
  unfold turn jump On; simp only [w, r, n1, n2, h1, h2, h3, h4]
  generalize left s q = z at *
  clear h1 h2 h3 h4 n1 n2 w r
  rcases lt_trichotomy s.1.2 s.2.2 with u | u | u
  · have a1 : 0 < s.2.2 - s.1.2 := by linarith
    have a2 : ¬ (0 < -(s.2.2 - s.1.2)) := by linarith
    have a3 : ¬ (s.2.2 - s.1.2 = 0) := by linarith
    have a4 : ¬ (-(s.2.2 - s.1.2) = 0) := by linarith
    have a5 : ¬ (s.2.2 ≤ q.2 ∧ q.2 < s.1.2) := by rintro ⟨_, _⟩; linarith
    refine ⟨?_, by tauto, by tauto⟩
    simp only [a1, a2, a3, a4, and_true, and_false, or_false]
    rcases lt_trichotomy z 0 with t | t | t
    · have : ¬ (0 < z) := by linarith
      simp [this, t.ne, fun x y => a5 ⟨x, y⟩]
    · subst t; simp [a5]
    · simp [t, t.ne', fun x y => a5 ⟨x, y⟩]
  · have a5 : ¬ (s.2.2 ≤ q.2 ∧ q.2 < s.1.2) := by rintro ⟨_, _⟩; linarith
    have a6 : ¬ (s.1.2 ≤ q.2 ∧ q.2 < s.2.2) := by rintro ⟨_, _⟩; linarith
    have b : ¬ ((s.1.2 ≤ q.2 ∧ q.2 ≤ s.2.2) ∨ (s.2.2 ≤ q.2 ∧ q.2 ≤ s.1.2)) := by
      rintro (⟨x, y⟩ | ⟨x, y⟩) <;> exact h ⟨u, by linarith⟩
    refine ⟨?_, by tauto, by tauto⟩
    simp only [← and_assoc, a5, a6, false_and, if_false, sub_zero]
  · have a1 : ¬ (0 < s.2.2 - s.1.2) := by linarith
    have a2 : 0 < -(s.2.2 - s.1.2) := by linarith
    have a3 : ¬ (s.2.2 - s.1.2 = 0) := by linarith
    have a4 : ¬ (-(s.2.2 - s.1.2) = 0) := by linarith
    have a6 : ¬ (s.1.2 ≤ q.2 ∧ q.2 < s.2.2) := by rintro ⟨_, _⟩; linarith
    refine ⟨?_, by tauto, by tauto⟩
    simp only [← and_assoc, a6, false_and, if_false]
    simp only [a1, a2, a3, a4, and_true, and_false, or_false]
    rcases lt_trichotomy z 0 with t | t | t
    · have : ¬ (0 < z) := by linarith
      simp [this, t.ne]
    · subst t; simp
    · simp [t, t.ne']

/-- A little further in a direction that is not level, the segments through that point are those that leave `p` in that direction. -/
theorem jump_leaves (s : Seg) (p d : Pt) (h : d.2 ≠ 0) :
    Soon fun e => jump s (p.1 + e * d.1, p.2 + e * d.2) = (if 0 < d.2 then leaves s p d else - leaves s p d) ∧ s.1.2 ≠ p.2 + e * d.2 := by
  refine ((soon_zero (left s p) ((s.2.1 - s.1.1) * d.2 - (s.2.2 - s.1.2) * d.1)).and ((soon_pos (s.1.2 - p.2) (-d.2)).and ((soon_pos (s.2.2 - p.2) (-d.2)).and (soon_zero (s.1.2 - p.2) (-d.2))))).mono ?_
  rintro e e0 ⟨h1, h2, h3, h4⟩
  have w : left s (p.1 + e * d.1, p.2 + e * d.2) = left s p + e * ((s.2.1 - s.1.1) * d.2 - (s.2.2 - s.1.2) * d.1) := by simp only [left]; ring
  have b1 : p.2 + e * d.2 < s.1.2 ↔ 0 < s.1.2 - p.2 + e * -d.2 := by constructor <;> intro <;> linarith
  have b2 : p.2 + e * d.2 < s.2.2 ↔ 0 < s.2.2 - p.2 + e * -d.2 := by constructor <;> intro <;> linarith
  have c1 : s.1.2 ≤ p.2 + e * d.2 ↔ ¬ (p.2 + e * d.2 < s.1.2) := not_lt.symm
  have c2 : s.2.2 ≤ p.2 + e * d.2 ↔ ¬ (p.2 + e * d.2 < s.2.2) := not_lt.symm
  refine ⟨?_, fun x => ?_⟩
  · unfold jump leaves; simp only [w, c1, c2, b1, b2, h1, h2, h3, far, h, if_false, sub_eq_zero]
    by_cases on : left s p = 0 ∧ (s.2.1 - s.1.1) * d.2 = (s.2.2 - s.1.2) * d.1
    · simp only [on, and_true, if_true, and_self]
      rcases lt_or_gt_of_ne h with u | u
      · have k : ∀ a b : ℚ, (d.2 * a ≤ d.2 * b ↔ b ≤ a) := fun a b => mul_le_mul_left_of_neg u
        have k' : ∀ a b : ℚ, (d.2 * a < d.2 * b ↔ b < a) := fun a b => mul_lt_mul_left_of_neg u
        have u1 : 0 < -d.2 := by linarith
        have u2 : ¬ (0 < d.2) := by linarith
        have m : ∀ a : ℚ, (0 < a - p.2 ∨ a = p.2 ∧ 0 < -d.2) ↔ p.2 ≤ a := fun a => by
          rw [le_iff_lt_or_eq, sub_pos]; simp only [u1, and_true, eq_comm]
        simp only [m, k, k', u2, if_false, not_le]
        split_ifs <;> simp_all <;> linarith
      · have k : ∀ a b : ℚ, (d.2 * a ≤ d.2 * b ↔ a ≤ b) := fun a b => mul_le_mul_iff_right₀ u
        have k' : ∀ a b : ℚ, (d.2 * a < d.2 * b ↔ a < b) := fun a b => mul_lt_mul_iff_right₀ u
        have u1 : ¬ (0 < -d.2) := by linarith
        simp only [k, k', u, u1, and_false, or_false, sub_pos, if_true, not_lt]
    · simp only [on, and_false, if_false, neg_zero, ite_self]
  · exact h (by have := h4.1 (by linarith); linarith [this.2])

/-- Two lists whose turns are the same at the points off all lines have the same segments leaving a point in a direction that is not level. -/
theorem slanted {k l g : List Seg} (h : ∀ p, (∀ s ∈ g, ¬ On s p) → (∀ s ∈ k, ¬ On s p) → (∀ s ∈ l, ¬ On s p) → total (turn · p) k = total (turn · p) l)
    (p d : Pt) (d0 : d.2 ≠ 0) : total (leaves · p d) k = total (leaves · p d) l := by
  obtain ⟨e, e0, he⟩ := (Soon.all (l := g ++ (k ++ l)) fun s _ => jump_leaves s p d d0).one
  obtain ⟨c, c0, hc⟩ := (Soon.all (l := g ++ (k ++ l)) fun s hs => turn_jump s (p.1 + e * d.1, p.2 + e * d.2) fun x => (he s hs).2 x.2).one
  have mk : ∀ s ∈ k, s ∈ g ++ (k ++ l) := fun s hs => by simp [hs]
  have ml : ∀ s ∈ l, s ∈ g ++ (k ++ l) := fun s hs => by simp [hs]
  have mg : ∀ s ∈ g, s ∈ g ++ (k ++ l) := fun s hs => by simp [hs]
  have w := h _ (fun s hs => (hc s (mg s hs)).2.1) (fun s hs => (hc s (mk s hs)).2.1) (fun s hs => (hc s (ml s hs)).2.1)
  have r := h _ (fun s hs => (hc s (mg s hs)).2.2) (fun s hs => (hc s (mk s hs)).2.2) (fun s hs => (hc s (ml s hs)).2.2)
  have j : total (jump · (p.1 + e * d.1, p.2 + e * d.2)) k = total (jump · (p.1 + e * d.1, p.2 + e * d.2)) l := by
    rw [← total_same fun s hs => (hc s (mk s hs)).1, ← total_same fun s hs => (hc s (ml s hs)).1, total_minus, total_minus, w, r]
  rw [total_same fun s hs => (he s (mk s hs)).1, total_same fun s hs => (he s (ml s hs)).1] at j
  split_ifs at j
  · exact j
  · rw [total_neg, total_neg] at j; linarith

end Plane
