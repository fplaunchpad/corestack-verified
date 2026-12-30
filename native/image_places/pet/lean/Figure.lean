import Column

/-! The line between four cells and the sums of ../line_plain.ml, over the real numbers. -/
namespace Pet
open Vox Real
open scoped Classical

/-! ### One image -/
noncomputable def wt (t d : ℝ) (s : Share) : ℝ := Asked.weight (Asked.cells t d s)
noncomputable def dr (t d : ℝ) (s : Share) : ℝ := Asked.drawn (Asked.cells t d s)
def full (t d : ℝ) (s : Share) : Prop := Asked.complete (Asked.cells t d s)
def has (leave : Bool) (t d : ℝ) (s : Share) : Prop := Asked.has_value leave (Asked.cells t d s)
noncomputable def term (t d : ℝ) (s : Share) : ℝ := dr t d s / wt t d s * s.days / s.span
/-- A way whose numbers are a place in the cell. -/
structure Sound (w : Way) (t d : ℝ) : Prop where
  whole : (0 : ℝ) < w.whole
  tall : (0 : ℝ) < w.tall
  right : (w.right : ℝ) / w.whole = t
  down : (w.down : ℝ) / w.tall = d
  t0 : 0 ≤ t
  t1 : t < 1
  d0 : 0 ≤ d
  d1 : d < 1
theorem parts (w : Way) (t d : ℝ) (h : Sound w t d) :
    (((w.whole - w.right) * w.down : ℤ) : ℝ) = w.whole * w.tall * ((1 - t) * d) ∧ ((w.right * w.down : ℤ) : ℝ) = w.whole * w.tall * (t * d) ∧
    (((w.whole - w.right) * (w.tall - w.down) : ℤ) : ℝ) = w.whole * w.tall * ((1 - t) * (1 - d)) ∧ ((w.right * (w.tall - w.down) : ℤ) : ℝ) = w.whole * w.tall * (t * (1 - d)) := by
  have a := h.whole.ne'; have b := h.tall.ne'
  rw [← h.right, ← h.down]; push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
theorem counted_real (w : Way) (t d : ℝ) (h : Sound w t d) (s : Share) : (counted (cells w s) : ℝ) = w.whole * w.tall * wt t d s := by
  obtain ⟨p1, p2, p3, p4⟩ := parts w t d h
  obtain ⟨a, b, c, e, _, _⟩ := s
  unfold wt Asked.weight Asked.cells cells
  cases a <;> cases b <;> cases c <;> cases e <;> simp only [counted, List.map, List.sum_cons, List.sum_nil, Int.cast_add, p1, p2, p3, p4, Int.cast_zero] <;> ring
theorem drawn_real (w : Way) (t d : ℝ) (h : Sound w t d) (s : Share) : (drawn (cells w s) : ℝ) = w.whole * w.tall * dr t d s := by
  obtain ⟨p1, p2, p3, p4⟩ := parts w t d h
  obtain ⟨a, b, c, e, _, _⟩ := s
  unfold dr Asked.drawn Asked.cells cells
  cases a <;> cases b <;> cases c <;> cases e <;> simp only [drawn, List.map, List.sum_cons, List.sum_nil, Int.cast_add, Int.cast_mul (_ * _) _, p1, p2, p3, p4, Int.cast_zero] <;> ring
theorem gap_step (k : Cell) (r : List Cell) : some_gap (k :: r) = false ↔ (k.counts ≠ 0 → k.number ≠ none) ∧ some_gap r = false := by
  obtain ⟨c, n⟩ := k
  rw [some_gap]; cases n <;> cases some_gap r <;> simp
theorem gap_real (w : Way) (t d : ℝ) (h : Sound w t d) (s : Share) : some_gap (cells w s) = false ↔ full t d s := by
  obtain ⟨p1, p2, p3, p4⟩ := parts w t d h
  have m : (w.whole : ℝ) * w.tall ≠ 0 := (mul_pos h.whole h.tall).ne'
  have z (i : ℤ) (r : ℝ) (e : (i : ℝ) = w.whole * w.tall * r) : i ≠ 0 ↔ r ≠ 0 := by
    rw [ne_eq, ← Int.cast_eq_zero (α := ℝ), e, mul_eq_zero]; exact not_congr (or_iff_right m)
  have n : some_gap [] = false := by rw [some_gap]
  unfold full Asked.complete Asked.cells cells
  rw [gap_step, gap_step, gap_step, gap_step]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, z _ _ p1, z _ _ p2, z _ _ p3, z _ _ p4, n, and_true]
theorem weights_up (t d : ℝ) (t0 : 0 ≤ t) (t1 : t < 1) (d0 : 0 ≤ d) (d1 : d < 1) : 0 ≤ (1 - t) * d ∧ 0 ≤ t * d ∧ 0 < (1 - t) * (1 - d) ∧ 0 ≤ t * (1 - d) :=
  ⟨mul_nonneg (by linarith) d0, mul_nonneg t0 d0, mul_pos (by linarith) (by linarith), mul_nonneg t0 (by linarith)⟩
theorem wt_up (t d : ℝ) (t0 : 0 ≤ t) (t1 : t < 1) (d0 : 0 ≤ d) (d1 : d < 1) (s : Share) : 0 ≤ wt t d s := by
  obtain ⟨w1, w2, w3, w4⟩ := weights_up t d t0 t1 d0 d1
  obtain ⟨a, b, c, e, _, _⟩ := s
  unfold wt Asked.weight Asked.cells
  cases a <;> cases b <;> cases c <;> cases e <;> simp only [List.map, List.sum_cons, List.sum_nil] <;> linarith
/-- With all its cells an image has the weight 1. -/
theorem full_one (t d : ℝ) (s : Share) (f : full t d s) : wt t d s = 1 := by
  obtain ⟨a, b, c, e, _, _⟩ := s
  unfold full Asked.complete Asked.cells at f; unfold wt Asked.weight Asked.cells
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨f1, f2, f3, f4⟩ := f
  have g1 : a = none → (1 - t) * d = 0 := fun z => by by_contra n; exact f1 n z
  have g2 : b = none → t * d = 0 := fun z => by by_contra n; exact f2 n z
  have g3 : c = none → (1 - t) * (1 - d) = 0 := fun z => by by_contra n; exact f3 n z
  have g4 : e = none → t * (1 - d) = 0 := fun z => by by_contra n; exact f4 n z
  cases a <;> cases b <;> cases c <;> cases e <;> simp only [forall_const, reduceCtorEq, IsEmpty.forall_iff] at g1 g2 g3 g4 <;> simp only [List.map, List.sum_cons, List.sum_nil] <;> linarith
theorem full_has (leave : Bool) (t d : ℝ) (s : Share) (f : full t d s) : has leave t d s := ⟨by have := full_one t d s f; unfold wt at this; rw [this]; norm_num, Or.inr f⟩
/-- Two places that are on the left side both or not at all need the same cells. -/
theorem same_full (t u d : ℝ) (t1 : t < 1) (u1 : u < 1) (z : t = 0 ↔ u = 0) (s : Share) : full t d s ↔ full u d s := by
  have a : (1 - t) ≠ 0 := by linarith
  have b : (1 - u) ≠ 0 := by linarith
  unfold full Asked.complete Asked.cells
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mul_ne_zero_iff, ne_eq, a, b, z, not_false_eq_true, true_and]
theorem same_has (leave : Bool) (t u d : ℝ) (t0 : 0 ≤ t) (u0 : 0 ≤ u) (t1 : t < 1) (u1 : u < 1) (d0 : 0 ≤ d) (d1 : d < 1) (z : t = 0 ↔ u = 0) (s : Share) : has leave t d s ↔ has leave u d s := by
  have k : wt t d s = 0 ↔ wt u d s = 0 := by
    have a : (1 - t) ≠ 0 := by linarith
    have b : (1 - u) ≠ 0 := by linarith
    obtain ⟨w1, w2, w3, w4⟩ := weights_up t d t0 t1 d0 d1; obtain ⟨v1, v2, v3, v4⟩ := weights_up u d u0 u1 d0 d1
    have e1 : (1 - t) * d = 0 ↔ (1 - u) * d = 0 := by simp only [mul_eq_zero, a, b, false_or]
    have e2 : t * d = 0 ↔ u * d = 0 := by simp only [mul_eq_zero, z]
    have e4 : t * (1 - d) = 0 ↔ u * (1 - d) = 0 := by simp only [mul_eq_zero, z]
    obtain ⟨p, q, r, e, _, _⟩ := s
    unfold wt Asked.weight Asked.cells
    generalize (1 - t) * d = x1 at *; generalize t * d = x2 at *; generalize (1 - t) * (1 - d) = x3 at *; generalize t * (1 - d) = x4 at *
    generalize (1 - u) * d = y1 at *; generalize u * d = y2 at *; generalize (1 - u) * (1 - d) = y3 at *; generalize u * (1 - d) = y4 at *
    have n (x y v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x + y = 0 ↔ x = 0 ∧ y = 0 := add_eq_zero_iff_of_nonneg hx hy
    cases p <;> cases q <;> cases r <;> cases e <;> simp only [List.map, List.sum_cons, List.sum_nil, zero_add, add_zero] <;>
      constructor <;> intro h <;> first
        | exact h
        | (exfalso; linarith)
        | (first
            | exact e1.1 h | exact e1.2 h | exact e2.1 h | exact e2.2 h | exact e4.1 h | exact e4.2 h
            | (have h1 := e1.1 (by linarith); have h2 := e2.1 (by linarith); have h4 := e4.1 (by linarith); linarith)
            | (have h1 := e1.2 (by linarith); have h2 := e2.2 (by linarith); have h4 := e4.2 (by linarith); linarith)
            | (have h1 := e1.1 (by linarith); have h2 := e2.1 (by linarith); linarith)
            | (have h1 := e1.2 (by linarith); have h2 := e2.2 (by linarith); linarith)
            | (have h1 := e1.1 (by linarith); have h4 := e4.1 (by linarith); linarith)
            | (have h1 := e1.2 (by linarith); have h4 := e4.2 (by linarith); linarith)
            | (have h2 := e2.1 (by linarith); have h4 := e4.1 (by linarith); linarith)
            | (have h2 := e2.2 (by linarith); have h4 := e4.2 (by linarith); linarith))
  have f := same_full t u d t1 u1 z s
  exact and_congr (not_congr k) (or_congr Iff.rfl f)
theorem has_real (leave : Bool) (w : Way) (t d : ℝ) (h : Sound w t d) (s : Share) : has_value leave w s = true ↔ has leave t d s := by
  have m := mul_pos h.whole h.tall
  have c : counted (cells w s) = 0 ↔ wt t d s = 0 := by rw [← Int.cast_eq_zero (α := ℝ), counted_real w t d h, mul_eq_zero]; exact or_iff_right m.ne'
  have g := gap_real w t d h s
  unfold has_value has Asked.has_value
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, c, g]; rfl
theorem is_whole_real (w : Way) (t d : ℝ) (h : Sound w t d) (s : Share) : is_whole w s = true ↔ full t d s := by
  unfold is_whole; rw [Bool.not_eq_true']; exact gap_real w t d h s

/-! ### Fractions -/
noncomputable def R (r : Ratio) : ℝ := (r.top : ℝ) / r.low
theorem value_real (w : Way) (t d : ℝ) (h : Sound w t d) (s : Share) (k : wt t d s ≠ 0) : 0 < (value_at w s).low ∧ R (value_at w s) = dr t d s / wt t d s := by
  have m := mul_pos h.whole h.tall
  have p := lt_of_le_of_ne (wt_up t d h.t0 h.t1 h.d0 h.d1 s) (Ne.symm k)
  have c := counted_real w t d h s
  refine ⟨by have : (0 : ℝ) < (counted (cells w s) : ℝ) := by rw [c]; exact mul_pos m p
             exact_mod_cast this, ?_⟩
  unfold R value_at; rw [drawn_real w t d h, c, mul_div_mul_left _ _ m.ne']
theorem at_most_real (r s : Ratio) (hr : 0 < r.low) (hs : 0 < s.low) : at_most r s = true ↔ R r ≤ R s := by
  unfold at_most R; rw [decide_eq_true_iff, div_le_div_iff₀ (by exact_mod_cast hr) (by exact_mod_cast hs)]; norm_cast
theorem smaller_real (r s : Ratio) (hr : 0 < r.low) (hs : 0 < s.low) : 0 < (smaller r s).low ∧ R (smaller r s) = min (R r) (R s) := by
  have a := at_most_real r s hr hs
  unfold smaller; by_cases h : at_most r s = true
  · rw [if_pos h, min_eq_left (a.1 h)]; exact ⟨hr, rfl⟩
  · rw [if_neg h, min_eq_right (not_le.1 fun n => h (a.2 n)).le]; exact ⟨hs, rfl⟩
theorem larger_real (r s : Ratio) (hr : 0 < r.low) (hs : 0 < s.low) : 0 < (larger r s).low ∧ R (larger r s) = max (R r) (R s) := by
  have a := at_most_real r s hr hs
  unfold larger; by_cases h : at_most r s = true
  · rw [if_pos h, max_eq_right (a.1 h)]; exact ⟨hs, rfl⟩
  · rw [if_neg h, max_eq_left (not_le.1 fun n => h (a.2 n)).le]; exact ⟨hr, rfl⟩
theorem plus_real (f v : Ratio) (s : Share) (hf : 0 < f.low) (hv : 0 < v.low) (hs : 1 ≤ s.span) : 0 < (plus f v s).low ∧ R (plus f v s) = R f + R v * s.days / s.span := by
  have a : (0 : ℝ) < f.low := by exact_mod_cast hf
  have b : (0 : ℝ) < v.low := by exact_mod_cast hv
  have c : (0 : ℝ) < s.span := by exact_mod_cast (by omega : 0 < s.span)
  have z : 0 < s.span := by omega
  refine ⟨by unfold plus; positivity, ?_⟩
  unfold R plus; push_cast; field_simp
theorem both_real (r s : Ratio) (hr : 0 < r.low) (hs : 0 < s.low) : 0 < (both r s).low ∧ R (both r s) = R r + R s := by
  have a : (0 : ℝ) < r.low := by exact_mod_cast hr
  have b : (0 : ℝ) < s.low := by exact_mod_cast hs
  refine ⟨by unfold both; positivity, ?_⟩
  unfold R both; push_cast; field_simp

/-! ### The sums -/
def spans (l : List Share) : Prop := ∀ s ∈ l, 0 ≤ s.days ∧ 1 ≤ s.span
noncomputable def S (t d : ℝ) (l : List Share) : ℝ := (l.map fun s => if full t d s then term t d s else 0).sum
theorem whole_sum_real (w : Way) (t d : ℝ) (h : Sound w t d) (l : List Share) (k : spans l) : 0 < (Vox.whole_sum w l).low ∧ R (Vox.whole_sum w l) = S t d l := by
  induction l with
  | nil => simp [Vox.whole_sum, R, S]
  | cons s r ih =>
    obtain ⟨i1, i2⟩ := ih fun x m => k x (List.mem_cons_of_mem _ m)
    have g := is_whole_real w t d h s
    rw [Vox.whole_sum]; unfold S at i2 ⊢; rw [List.map_cons, List.sum_cons, ← i2]
    by_cases f : full t d s
    · have v := value_real w t d h s (by rw [full_one t d s f]; norm_num)
      have p := plus_real _ _ s i1 v.1 (k s List.mem_cons_self).2
      rw [if_pos (g.2 f), if_pos f]; refine ⟨p.1, ?_⟩; rw [p.2, v.2, term]; ring
    · rw [if_neg (fun n => f (g.1 n)), if_neg f, zero_add]; exact ⟨i1, rfl⟩
/-- An image that has a gap and a value. -/
def part (leave : Bool) (t d : ℝ) (s : Share) : Prop := has leave t d s ∧ ¬ full t d s
theorem has_part_real (leave : Bool) (w : Way) (t d : ℝ) (h : Sound w t d) (s : Share) : has_part leave w s = true ↔ part leave t d s := by
  unfold has_part part; rw [Bool.and_eq_true, has_real leave w t d h, Bool.not_eq_true', ← Bool.not_eq_true, is_whole_real w t d h]
/-- Two bounds of one place: both on the left side of the cell, or none. -/
structure Pair (a b : Way) (t u d : ℝ) : Prop where
  low : Sound a t d
  high : Sound b u d
  same : t = 0 ↔ u = 0
theorem part_values (leave : Bool) (a b : Way) (t u d : ℝ) (h : Pair a b t u d) (s : Share) (p : part leave t d s) :
    (0 < (value_at a s).low ∧ R (value_at a s) = dr t d s / wt t d s) ∧ (0 < (value_at b s).low ∧ R (value_at b s) = dr u d s / wt u d s) :=
  ⟨value_real a t d h.low s p.1.1, value_real b u d h.high s ((same_has leave t u d h.low.t0 h.high.t0 h.low.t1 h.high.t1 h.low.d0 h.low.d1 h.same s).1 p.1).1⟩
theorem scaled_min (x y : ℝ) (s : Share) (k : 0 ≤ s.days ∧ 1 ≤ s.span) : min x y * s.days / s.span = min (x * s.days / s.span) (y * s.days / s.span) := by
  have a : (0 : ℝ) ≤ s.days := by exact_mod_cast k.1
  have b : (0 : ℝ) ≤ s.span := by exact_mod_cast (by omega : 0 ≤ s.span)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, min_mul_of_nonneg _ _ (div_nonneg a b)]
theorem scaled_max (x y : ℝ) (s : Share) (k : 0 ≤ s.days ∧ 1 ≤ s.span) : max x y * s.days / s.span = max (x * s.days / s.span) (y * s.days / s.span) := by
  have a : (0 : ℝ) ≤ s.days := by exact_mod_cast k.1
  have b : (0 : ℝ) ≤ s.span := by exact_mod_cast (by omega : 0 ≤ s.span)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, max_mul_of_nonneg _ _ (div_nonneg a b)]
noncomputable def Gmin (leave : Bool) (t u d : ℝ) (l : List Share) : ℝ := (l.map fun s => if part leave t d s then min (term t d s) (term u d s) else 0).sum
noncomputable def Gmax (leave : Bool) (t u d : ℝ) (l : List Share) : ℝ := (l.map fun s => if part leave t d s then max (term t d s) (term u d s) else 0).sum
theorem small_sum_real (leave : Bool) (a b : Way) (t u d : ℝ) (h : Pair a b t u d) (l : List Share) (k : spans l) :
    0 < (Vox.small_sum leave a b l).low ∧ R (Vox.small_sum leave a b l) = Gmin leave t u d l := by
  induction l with
  | nil => simp [Vox.small_sum, R, Gmin]
  | cons s r ih =>
    obtain ⟨i1, i2⟩ := ih fun x m => k x (List.mem_cons_of_mem _ m)
    have g := has_part_real leave a t d h.low s
    have ks := k s List.mem_cons_self
    rw [Vox.small_sum]; unfold Gmin at i2 ⊢; rw [List.map_cons, List.sum_cons, ← i2]
    by_cases f : part leave t d s
    · have v := part_values leave a b t u d h s f
      have q := smaller_real _ _ v.1.1 v.2.1
      have p := plus_real _ _ s i1 q.1 ks.2
      rw [if_pos (g.2 f), if_pos f]; refine ⟨p.1, ?_⟩; rw [p.2, q.2, v.1.2, v.2.2, scaled_min _ _ s ks, term, term]; ring
    · rw [if_neg (fun n => f (g.1 n)), if_neg f, zero_add]; exact ⟨i1, rfl⟩
theorem large_sum_real (leave : Bool) (a b : Way) (t u d : ℝ) (h : Pair a b t u d) (l : List Share) (k : spans l) :
    0 < (Vox.large_sum leave a b l).low ∧ R (Vox.large_sum leave a b l) = Gmax leave t u d l := by
  induction l with
  | nil => simp [Vox.large_sum, R, Gmax]
  | cons s r ih =>
    obtain ⟨i1, i2⟩ := ih fun x m => k x (List.mem_cons_of_mem _ m)
    have g := has_part_real leave a t d h.low s
    have ks := k s List.mem_cons_self
    rw [Vox.large_sum]; unfold Gmax at i2 ⊢; rw [List.map_cons, List.sum_cons, ← i2]
    by_cases f : part leave t d s
    · have v := part_values leave a b t u d h s f
      have q := larger_real _ _ v.1.1 v.2.1
      have p := plus_real _ _ s i1 q.1 ks.2
      rw [if_pos (g.2 f), if_pos f]; refine ⟨p.1, ?_⟩; rw [p.2, q.2, v.1.2, v.2.2, scaled_max _ _ s ks, term, term]; ring
    · rw [if_neg (fun n => f (g.1 n)), if_neg f, zero_add]; exact ⟨i1, rfl⟩
theorem ends_real (leave : Bool) (a b : Way) (t u d : ℝ) (h : Pair a b t u d) (l : List Share) (k : spans l) :
    (0 < (least_sum leave a b l).low ∧ R (least_sum leave a b l) = min (S t d l) (S u d l) + Gmin leave t u d l) ∧
    (0 < (most_sum leave a b l).low ∧ R (most_sum leave a b l) = max (S t d l) (S u d l) + Gmax leave t u d l) := by
  have x := whole_sum_real a t d h.low l k; have y := whole_sum_real b u d h.high l k
  have s := small_sum_real leave a b t u d h l k; have g := large_sum_real leave a b t u d h l k
  have p := smaller_real _ _ x.1 y.1; have q := larger_real _ _ x.1 y.1
  have m := both_real _ _ p.1 s.1; have n := both_real _ _ q.1 g.1
  exact ⟨⟨m.1, by unfold least_sum; rw [m.2, p.2, s.2, x.2, y.2]⟩, ⟨n.1, by unfold most_sum; rw [n.2, q.2, g.2, x.2, y.2]⟩⟩

/-! ### From bound to bound -/
theorem affine (a b h d : ℝ) (s : Share) : wt ((1 - h) * a + h * b) d s = (1 - h) * wt a d s + h * wt b d s ∧ dr ((1 - h) * a + h * b) d s = (1 - h) * dr a d s + h * dr b d s := by
  obtain ⟨p, q, r, e, _, _⟩ := s
  unfold wt dr Asked.weight Asked.drawn Asked.cells
  cases p <;> cases q <;> cases r <;> cases e <;> simp only [List.map, List.sum_cons, List.sum_nil] <;> constructor <;> ring
theorem mixed (a b c : ℝ) (h1 : a ≤ c) (h2 : c ≤ b) : ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ c = (1 - h) * a + h * b := by
  rcases eq_or_lt_of_le (h1.trans h2) with e | e
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have p : 0 < b - a := by linarith
    exact ⟨(c - a) / (b - a), div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith), by field_simp; ring⟩
/-- The value of an image goes one way only from bound to bound. -/
theorem value_between (a b c d : ℝ) (h1 : a ≤ c) (h2 : c ≤ b) (s : Share) (pa : 0 < wt a d s) (pb : 0 < wt b d s) :
    min (dr a d s / wt a d s) (dr b d s / wt b d s) ≤ dr c d s / wt c d s ∧ dr c d s / wt c d s ≤ max (dr a d s / wt a d s) (dr b d s / wt b d s) := by
  obtain ⟨h, h0, h1', e⟩ := mixed a b c h1 h2
  obtain ⟨w, x⟩ := affine a b h d s
  rw [← e] at w x
  have pc : 0 < wt c d s := by
    rw [w]; rcases eq_or_lt_of_le h0 with z | z
    · rw [← z]; linarith
    · have := mul_pos z pb; have := mul_nonneg (by linarith : 0 ≤ 1 - h) pa.le; linarith
  set m := min (dr a d s / wt a d s) (dr b d s / wt b d s) with hm
  set n := max (dr a d s / wt a d s) (dr b d s / wt b d s) with hn
  have m1 := (le_div_iff₀ pa).1 (min_le_left _ _ : m ≤ _); have m2 := (le_div_iff₀ pb).1 (min_le_right _ _ : m ≤ _)
  have n1 := (div_le_iff₀ pa).1 (le_max_left _ _ : _ ≤ n); have n2 := (div_le_iff₀ pb).1 (le_max_right _ _ : _ ≤ n)
  have k : 0 ≤ 1 - h := by linarith
  constructor
  · rw [le_div_iff₀ pc, w, x]; have := mul_le_mul_of_nonneg_left m1 k; have := mul_le_mul_of_nonneg_left m2 h0; linarith
  · rw [div_le_iff₀ pc, w, x]; have := mul_le_mul_of_nonneg_left n1 k; have := mul_le_mul_of_nonneg_left n2 h0; linarith
/-- The sum over the images with all their cells, for places that need the same cells, is a line. -/
theorem S_affine (a b h d : ℝ) (l : List Share) (x : ∀ s ∈ l, full a d s ↔ full b d s) (y : ∀ s ∈ l, full a d s ↔ full ((1 - h) * a + h * b) d s) :
    S ((1 - h) * a + h * b) d l = (1 - h) * S a d l + h * S b d l := by
  induction l with
  | nil => simp [S]
  | cons s r ih =>
    have i := ih (fun z m => x z (List.mem_cons_of_mem _ m)) (fun z m => y z (List.mem_cons_of_mem _ m))
    have x' := x s List.mem_cons_self; have y' := y s List.mem_cons_self
    unfold S at i ⊢; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, i]
    by_cases f : full a d s
    · rw [if_pos (y'.1 f), if_pos f, if_pos (x'.1 f)]; unfold term
      rw [full_one _ _ _ (y'.1 f), full_one _ _ _ f, full_one _ _ _ (x'.1 f), (affine a b h d s).2]; ring
    · rw [if_neg (fun n => f (y'.2 n)), if_neg f, if_neg (fun n => f (x'.2 n))]; ring
theorem between_line (x y h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : min x y ≤ (1 - h) * x + h * y ∧ (1 - h) * x + h * y ≤ max x y := by
  have k : 0 ≤ 1 - h := by linarith
  have a := mul_le_mul_of_nonneg_left (min_le_left x y) k; have b := mul_le_mul_of_nonneg_left (min_le_right x y) h0
  have c := mul_le_mul_of_nonneg_left (le_max_left x y) k; have e := mul_le_mul_of_nonneg_left (le_max_right x y) h0
  constructor <;> linarith
/-- The sum of the rule in two parts: the images with all their cells, and those with a gap. -/
theorem total_is (leave : Bool) (r : Share → ℝ) (d : ℝ) (l : List Share) :
    Asked.total leave r d l = (l.map fun s => if full (r s) d s then term (r s) d s else 0).sum + (l.map fun s => if part leave (r s) d s then term (r s) d s else 0).sum := by
  rw [← List.sum_map_add]; unfold Asked.total; congr 1; refine List.map_congr_left fun s _ => ?_
  by_cases f : full (r s) d s
  · have p : ¬ part leave (r s) d s := fun n => n.2 f
    rw [if_pos f, if_neg p, add_zero]; exact if_pos (full_has leave _ _ _ f)
  · rw [if_neg f, zero_add]
    by_cases h : has leave (r s) d s
    · have p : part leave (r s) d s := ⟨h, f⟩
      rw [if_pos p]; exact if_pos h
    · have p : ¬ part leave (r s) d s := fun n => h n.1
      rw [if_neg p]; exact if_neg h
/-- The real sum lies between the two sums of the program. -/
theorem total_between (leave : Bool) (t u c d : ℝ) (l : List Share) (k : spans l) (t0 : 0 ≤ t) (h1 : t ≤ c) (h2 : c ≤ u) (u1 : u < 1) (d0 : 0 ≤ d) (d1 : d < 1) (z : t = u ∨ 0 < t) :
    min (S t d l) (S u d l) + Gmin leave t u d l ≤ Asked.total leave (fun _ => c) d l ∧ Asked.total leave (fun _ => c) d l ≤ max (S t d l) (S u d l) + Gmax leave t u d l := by
  have z1 : t = 0 ↔ u = 0 := by rcases z with z | z; rw [z]; constructor <;> intro e <;> linarith
  have z2 : t = 0 ↔ c = 0 := by
    rcases z with z | z
    · have : t = c := by linarith
      rw [this]
    · constructor <;> intro e <;> linarith
  have t1 : t < 1 := by linarith
  have c1 : c < 1 := by linarith
  rw [total_is]
  obtain ⟨h, h0, h1', e⟩ := mixed t u c h1 h2
  have a : (l.map fun s => if full c d s then term c d s else 0).sum = (1 - h) * S t d l + h * S u d l := by
    have := S_affine t u h d l (fun s _ => same_full t u d t1 u1 z1 s) (fun s _ => by rw [← e]; exact same_full t c d t1 c1 z2 s)
    rw [← e] at this; exact this
  rw [a]
  have b := between_line (S t d l) (S u d l) h h0 h1'
  have g : ∀ s ∈ l, (if part leave t d s then min (term t d s) (term u d s) else 0) ≤ (if part leave c d s then term c d s else 0) ∧
      (if part leave c d s then term c d s else 0) ≤ (if part leave t d s then max (term t d s) (term u d s) else 0) := by
    intro s m
    have ks := k s m
    have p1 : part leave t d s ↔ part leave c d s := and_congr (same_has leave t c d t0 (by linarith) t1 c1 d0 d1 z2 s) (not_congr (same_full t c d t1 c1 z2 s))
    by_cases f : part leave t d s
    · rw [if_pos f, if_pos (p1.1 f), if_pos f]
      have n1 := lt_of_le_of_ne (wt_up t d t0 t1 d0 d1 s) (Ne.symm f.1.1)
      have n2 := lt_of_le_of_ne (wt_up u d (by linarith) u1 d0 d1 s) (Ne.symm ((same_has leave t u d t0 (by linarith) t1 u1 d0 d1 z1 s).1 f.1).1)
      have v := value_between t u c d h1 h2 s n1 n2
      have q : (0 : ℝ) ≤ s.days / s.span := div_nonneg (by exact_mod_cast ks.1) (by exact_mod_cast (by omega : 0 ≤ s.span))
      have v1 := mul_le_mul_of_nonneg_right v.1 q; have v2 := mul_le_mul_of_nonneg_right v.2 q
      unfold term; rw [← scaled_min _ _ s ks, ← scaled_max _ _ s ks]
      constructor <;> simp only [mul_div_assoc] at * <;> assumption
    · rw [if_neg f, if_neg (fun n => f (p1.2 n)), if_neg f]; exact ⟨le_rfl, le_rfl⟩
  exact ⟨add_le_add b.1 (List.sum_le_sum fun s m => (g s m).1), add_le_add b.2 (List.sum_le_sum fun s m => (g s m).2)⟩
end Pet
