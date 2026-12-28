import Points

/-! Between two neighbouring heights: the scan gives the length of the line that is inside at each height, that length
changes evenly with the height, and so the slab has the length at the middle times the height as its area. -/
set_option linter.all false
noncomputable section
open Classical MeasureTheory Set
namespace Shapes
open Vox

/-! ## The list of odd parts -/

/-- `odd` has the parts whose number of edges, `s`, is odd. -/
structure State (odd : List ℤ) (s : ℤ → ℕ) : Prop where
  once : odd.Nodup
  mem : ∀ k, k ∈ odd ↔ Odd (s k)

theorem toggled_mem (p : ℤ) : ∀ odd : List ℤ, odd.Nodup →
    (toggled p odd).Nodup ∧ ∀ k, k ∈ toggled p odd ↔ if k = p then p ∉ odd else k ∈ odd
  | [], _ => by simp [toggled]
  | q :: l, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    obtain ⟨i1, i2⟩ := toggled_mem p l h2
    unfold toggled
    by_cases hq : q = p
    · subst hq; simp only [decide_true, if_true]
      refine ⟨h2, fun k => ?_⟩
      by_cases hk : k = q
      · subst hk; simp [h1]
      · simp [hk]
    · simp only [hq, decide_false, Bool.false_eq_true, if_false, List.nodup_cons, List.mem_cons, i1, and_true]
      refine ⟨by rw [i2, if_neg hq]; exact h1, fun k => ?_⟩
      rw [i2]; by_cases hk : k = p
      · subst hk; simp [Ne.symm hq]
      · simp [hk]

theorem State.next {odd : List ℤ} {s : ℤ → ℕ} (h : State odd s) (p : ℤ) :
    State (toggled p odd) (fun k => s k + if p = k then 1 else 0) := by
  obtain ⟨h1, h2⟩ := toggled_mem p odd h.once
  refine ⟨h1, fun k => ?_⟩
  rw [h2]; by_cases hk : k = p
  · subst hk; simp [h.mem, Nat.odd_add_one]
  · simp [hk, Ne.symm hk, h.mem]

theorem in_first_iff : ∀ l : List ℤ, in_first l = true ↔ ∃ k, 0 ≤ k ∧ k ∈ l
  | [] => by simp [in_first]
  | p :: l => by
    simp only [in_first, Bool.or_eq_true, decide_eq_true_iff, in_first_iff l, List.mem_cons]
    constructor
    · rintro (h | ⟨k, h1, h2⟩); exacts [⟨p, h, Or.inl rfl⟩, ⟨k, h1, Or.inr h2⟩]
    · rintro ⟨k, h1, rfl | h2⟩; exacts [Or.inl h1, Or.inr ⟨k, h1, h2⟩]

theorem in_second_iff : ∀ l : List ℤ, in_second l = true ↔ ∃ k, k < 0 ∧ k ∈ l
  | [] => by simp [in_second]
  | p :: l => by
    simp only [in_second, Bool.or_eq_true, decide_eq_true_iff, in_second_iff l, List.mem_cons]
    constructor
    · rintro (h | ⟨k, h1, h2⟩); exacts [⟨p, h, Or.inl rfl⟩, ⟨k, h1, Or.inr h2⟩]
    · rintro ⟨k, h1, rfl | h2⟩; exacts [Or.inl h1, Or.inr ⟨k, h1, h2⟩]

theorem inside_iff {alone : Bool} {odd : List ℤ} {s : ℤ → ℕ} (h : State odd s) : inside alone odd = true ↔ Two alone s := by
  simp only [inside, Bool.and_eq_true, Bool.or_eq_true, in_first_iff, in_second_iff, h.mem, Two]

/-! ## One line -/

/-- `length_inside` over the real numbers. The list has the part and the x of each edge. -/
def rlen (alone : Bool) : Bool → List ℤ → List (ℤ × ℝ) → ℝ
  | _, _, [] => 0
  | was, odd, (k, x) :: l =>
    if inside alone (toggled k odd) = true then
      (if was = true then rlen alone (inside alone (toggled k odd)) (toggled k odd) l else x + rlen alone (inside alone (toggled k odd)) (toggled k odd) l)
    else if was = true then -x + rlen alone (inside alone (toggled k odd)) (toggled k odd) l
    else rlen alone (inside alone (toggled k odd)) (toggled k odd) l

theorem length_val (alone : Bool) : ∀ (l : List Place) (was : Bool) (odd : List ℤ), Fine l →
    Good (length_inside alone was odd l) ∧
      val (length_inside alone was odd l) = rlen alone was odd (l.map fun p => (p.of_part, -pos p))
  | [], _, _, _ => by simp [length_inside, rlen, zero_good]
  | p :: l, was, odd, h => by
    obtain ⟨h1, h2⟩ := length_val alone l (inside alone (toggled p.of_part odd)) (toggled p.of_part odd) (fun q hq => h q (by simp [hq]))
    have hp := h p (by simp)
    have g1 : Good { n := 0 - p.above, d := p.below } := hp
    have g2 : Good { n := p.above, d := p.below } := hp
    have v1 : val { n := 0 - p.above, d := p.below } = -pos p := by simp [val, pos, neg_div]
    have v2 : val { n := p.above, d := p.below } = - -pos p := by simp [val, pos]
    simp only [length_inside, List.map_cons, rlen]
    split
    · split
      · exact ⟨h1, h2⟩
      · obtain ⟨p1, p2⟩ := plus_ok g1 h1; exact ⟨p1, by rw [p2, h2, v1]⟩
    · split
      · obtain ⟨p1, p2⟩ := plus_ok g2 h1; exact ⟨p1, by rw [p2, h2, v2]⟩
      · exact ⟨h1, h2⟩

theorem rlen_scale (alone : Bool) (r : ℝ) : ∀ (l : List (ℤ × ℝ)) (was : Bool) (odd : List ℤ),
    rlen alone was odd (l.map fun q => (q.1, r * q.2)) = r * rlen alone was odd l
  | [], _, _ => by simp [rlen]
  | (k, x) :: l, was, odd => by simp only [List.map_cons, rlen, rlen_scale alone r l]; split <;> split <;> ring

/-- With x that change evenly with the height, the length does too. -/
theorem rlen_even (alone : Bool) : ∀ (l : List Edge) (was : Bool) (odd : List ℤ),
    ∃ A B : ℝ, ∀ y, rlen alone was odd (l.map fun e => (e.part, ex e y)) = A + B * y
  | [], _, _ => ⟨0, 0, by simp [rlen]⟩
  | e :: l, was, odd => by
    obtain ⟨A, B, h⟩ := rlen_even alone l (inside alone (toggled e.part odd)) (toggled e.part odd)
    have hx : ∀ y, ex e y = e.cut / e.rise + e.lean / e.rise * y := fun y => by unfold ex; ring
    simp only [List.map_cons, rlen, h, hx]
    split
    · split
      · exact ⟨A, B, fun y => rfl⟩
      · exact ⟨e.cut / e.rise + A, e.lean / e.rise + B, fun y => by ring⟩
    · split
      · exact ⟨-(e.cut / e.rise) + A, -(e.lean / e.rise) + B, fun y => by ring⟩
      · exact ⟨A, B, fun y => rfl⟩

/-- How many edges of the part `k` are to the east of `x`. -/
def east (l : List (ℤ × ℝ)) (x : ℝ) (k : ℤ) : ℕ := l.countP (fun q => q.1 = k ∧ x < q.2)

theorem line_measure (alone : Bool) : ∀ (l : List (ℤ × ℝ)) (odd : List ℤ) (s : ℤ → ℕ) (X : ℝ), State odd s →
    l.Pairwise (fun p q => q.2 ≤ p.2) → (∀ q ∈ l, q.2 ≤ X) → ¬ Two alone (fun k => s k + l.countP (fun q => q.1 = k)) →
    volume {x | x < X ∧ Two alone (fun k => s k + east l x k)} =
        ENNReal.ofReal (rlen alone (inside alone odd) odd l + if inside alone odd = true then X else 0) ∧
      0 ≤ rlen alone (inside alone odd) odd l + if inside alone odd = true then X else 0
  | [], odd, s, X, h, _, _, hn => by
    simp only [List.countP_nil, add_zero] at hn
    have hi : ¬ inside alone odd = true := fun hi => hn ((inside_iff h).1 hi)
    simp [east, hn, rlen, hi]
  | (k, x) :: l, odd, s, X, h, ho, hX, hn => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 ho
    have hx : x ≤ X := hX (k, x) (by simp)
    have hn' : ¬ Two alone (fun j => (s j + if k = j then 1 else 0) + l.countP (fun q => q.1 = j)) := by
      convert hn using 3 with j; simp only [List.countP_cons, decide_eq_true_iff]; ring
    obtain ⟨i1, i2⟩ := line_measure alone l (toggled k odd) _ x (h.next k) o2 o1 hn'
    set now := inside alone (toggled k odd)
    set was := inside alone odd with hwas
    have hw : was = true ↔ Two alone s := inside_iff h
    have split1 : {y | y < X ∧ Two alone (fun j => s j + east ((k, x) :: l) y j)} =
        (if was = true then Ico x X else ∅) ∪ {y | y < x ∧ Two alone (fun j => (s j + if k = j then 1 else 0) + east l y j)} := by
      ext y
      rcases lt_or_ge y x with hy | hy
      · have he : ∀ j, s j + east ((k, x) :: l) y j = (s j + if k = j then 1 else 0) + east l y j := by
          intro j; unfold east; simp only [List.countP_cons, hy, and_true, decide_eq_true_iff]; ring
        simp only [mem_setOf_eq, mem_union, he, hy, hy.trans_le hx, true_and]
        constructor
        · exact Or.inr
        · rintro (h1 | h1)
          · split at h1; exacts [absurd h1.1 (not_le.2 hy), h1.elim]
          · exact h1
      · have he : ∀ j, east ((k, x) :: l) y j = 0 := by
          intro j; unfold east; rw [List.countP_eq_zero]
          intro q hq; simp only [decide_eq_true_iff, not_and, not_lt]
          intro _; rcases List.mem_cons.1 hq with rfl | hq
          · exact hy
          · exact (o1 q hq).trans hy
        simp only [mem_setOf_eq, mem_union, he, add_zero, not_lt.2 hy, false_and, or_false, ← hw]
        by_cases h1 : was = true <;> simp [h1, hy]
    have dis : Disjoint (if was = true then Ico x X else ∅) {y | y < x ∧ Two alone (fun j => (s j + if k = j then 1 else 0) + east l y j)} := by
      rw [Set.disjoint_left]; intro y h1 h2; split at h1; exacts [absurd h1.1 (not_le.2 h2.1), h1.elim]
    have msb : MeasurableSet (if was = true then Ico x X else (∅ : Set ℝ)) := by split; exacts [measurableSet_Ico, MeasurableSet.empty]
    rw [split1, measure_union' dis msb, i1]
    have v : volume (if was = true then Ico x X else (∅ : Set ℝ)) = ENNReal.ofReal (if was = true then X - x else 0) := by split <;> simp
    have v0 : 0 ≤ (if was = true then X - x else 0) := by split <;> linarith
    rw [v, ← ENNReal.ofReal_add v0 i2]
    have sum : (if was = true then X - x else 0) + (rlen alone now (toggled k odd) l + if now = true then x else 0) =
        rlen alone was odd ((k, x) :: l) + if was = true then X else 0 := by
      set R := rlen alone now (toggled k odd) l
      have hR : rlen alone was odd ((k, x) :: l) = if now = true then (if was = true then R else x + R) else if was = true then -x + R else R := rfl
      rw [hR]
      rcases Bool.eq_false_or_eq_true was with h1 | h1 <;> rcases Bool.eq_false_or_eq_true now with h2 | h2 <;>
        simp only [h1, h2, if_true, if_false, Bool.false_eq_true] <;> ring
    rw [sum]
    exact ⟨rfl, by rw [← sum]; exact add_nonneg v0 i2⟩

/-- The length of the line that is inside, when each part has an even number of edges. -/
theorem line_length (alone : Bool) (l : List (ℤ × ℝ)) (ho : l.Pairwise (fun p q => q.2 ≤ p.2))
    (he : ∀ k, Even (l.countP (fun q => q.1 = k))) :
    volume {x | Two alone (east l x)} = ENNReal.ofReal (rlen alone false [] l) ∧ 0 ≤ rlen alone false [] l := by
  have h0 : State [] (fun _ => 0) := ⟨by simp, by simp⟩
  have hi : inside alone [] = false := by simp [inside, in_first]
  have hn : ¬ Two alone (fun k => 0 + l.countP (fun q => q.1 = k)) := by
    rintro ⟨⟨k, _, h⟩, _⟩; simp only [zero_add] at h; exact (Nat.not_odd_iff_even.2 (he k)) h
  obtain ⟨X, hX⟩ : ∃ X, ∀ q ∈ l, q.2 ≤ X := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih => 
      clear ih; refine ⟨a.2, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact le_rfl
      · exact (List.pairwise_cons.1 ho).1 q hq
  have := line_measure alone l [] _ X h0 ho hX hn
  rw [hi] at this; simp only [Bool.false_eq_true, if_false, add_zero, zero_add] at this
  have hs : {x | x < X ∧ Two alone (east l x)} = {x | Two alone (east l x)} := by
    ext x; simp only [mem_setOf_eq, and_iff_right_iff_imp]
    rintro ⟨⟨k, _, h⟩, _⟩; by_contra hx
    have : east l x k = 0 := by
      unfold east; rw [List.countP_eq_zero]; intro q hq; simp only [decide_eq_true_iff, not_and, not_lt]
      exact fun _ => (hX q hq).trans (not_lt.1 hx)
    rw [this] at h; simp at h
  have he' : (fun x => Two alone (fun k => east l x k)) = fun x => Two alone (east l x) := rfl
  rw [← hs]; exact this

/-! ## The edges at one height -/

/-- What `at_height` makes of an edge. -/
def placed (m d : ℤ) (e : Edge) : Place := { above := 0 - (e.cut * d + m * e.lean), below := e.rise, of_part := e.part }

theorem at_height_eq {m d : ℤ} (hd : 0 < d) : ∀ l : List Edge,
    at_height m d l = (l.filter fun e => Act ((m : ℝ) / d) e).map (placed m d)
  | [] => rfl
  | e :: l => by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : (e.low * d ≤ m ∧ m < e.high * d) ↔ Act ((m : ℝ) / d) e := by
      unfold Act; rw [le_div_iff₀ hd', div_lt_iff₀ hd']; exact_mod_cast Iff.rfl
    unfold at_height; rw [at_height_eq hd l]
    by_cases h : Act ((m : ℝ) / d) e
    · have := h1.2 h; simp [this.1, this.2, h, placed]
    · have h2 := mt h1.1 h
      have : (decide (e.low * d ≤ m) && decide (m < e.high * d)) = false := by
        rw [Bool.eq_false_iff]; simpa using h2
      simp [this, h]

theorem perm_of_map {α β : Type} (f : α → β) : ∀ (l : List α) (l' : List β), l'.Perm (l.map f) → ∃ l'' : List α, l''.Perm l ∧ l''.map f = l'
  | [], l', h => ⟨[], by simp, by simpa using h.symm⟩
  | a :: l, l', h => by
    have ha : f a ∈ l' := h.mem_iff.2 (by simp)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have h2 : (s ++ t).Perm (l.map f) := (List.perm_middle.symm.trans h).cons_inv
    obtain ⟨l2, p, e⟩ := perm_of_map f l _ h2
    obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
    exact ⟨u ++ a :: v, List.perm_middle.trans (p.cons a), by simp⟩

theorem pos_placed {m d : ℤ} (hd : 0 < d) {e : Edge} (he : 0 < e.rise) : -pos (placed m d e) = d * ex e ((m : ℝ) / d) := by
  have h1 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (e.rise : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  unfold pos placed ex; push_cast; field_simp; ring

/-! ## A slab -/

/-- The length of the line at the height `y` that is inside. -/
def slice (alone : Bool) (l : List Edge) (y : ℝ) : ENNReal := volume {x | In alone l (x, y)}

/-- The integral of a length that changes evenly. -/
theorem even_integral {a b A B : ℝ} (hab : a ≤ b) (h : ∀ y ∈ Ioo a b, 0 ≤ A + B * y) :
    ∫⁻ y in Ioo a b, ENNReal.ofReal (A + B * y) = ENNReal.ofReal ((b - a) * (A + B * ((a + b) / 2))) := by
  have hi : IntegrableOn (fun y : ℝ => A + B * y) (Ioo a b) :=
    ((by fun_prop : Continuous fun y : ℝ => A + B * y).integrableOn_Icc (a := a) (b := b)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall h))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]; ring

/-- No edge begins, ends or crosses another one between the heights `a` and `b`. -/
structure Quiet (l : List Edge) (a b : ℝ) : Prop where
  low : ∀ e ∈ l, (e.low : ℝ) ≤ a ∨ b ≤ e.low
  high : ∀ e ∈ l, (e.high : ℝ) ≤ a ∨ b ≤ e.high
  cross : ∀ e ∈ l, ∀ f ∈ l, ∀ y, a < y → y < b → Act y e → Act y f → ex e y = ex f y → ∀ z, ex e z = ex f z

theorem slab_ok (alone : Bool) {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) {a b : Place} (ha : 0 < a.below)
    (hb : 0 < b.below) (hc : ∀ k y, pos a < y → y < pos b → Even (cnt (Act y) k l)) (hab : pos a ≤ pos b) (q : Quiet l (pos a) (pos b)) :
    Good (slab alone l a b) ∧ 0 ≤ val (slab alone l a b) ∧
      ∫⁻ y in Ico (pos a) (pos b), slice alone l y = ENNReal.ofReal (val (slab alone l a b)) := by
  have ha' : (0 : ℝ) < a.below := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.below := by exact_mod_cast hb
  have hh : ((b.above * a.below - a.above * b.below : ℤ) : ℝ) = (pos b - pos a) * (a.below * b.below) := by
    unfold pos; push_cast; field_simp
  unfold slab
  set high := b.above * a.below - a.above * b.below with hhigh
  by_cases h0 : high ≤ 0
  · have : pos b ≤ pos a := by
      have h1 : (high : ℝ) ≤ 0 := by exact_mod_cast h0
      rw [hh] at h1; have := mul_pos ha' hb'
      by_contra h2; push Not at h2; nlinarith
    simp [h0, zero_good, Ico_eq_empty (not_lt.2 this)]
  simp only [h0, decide_false, Bool.false_eq_true, if_false]
  have hlt : pos a < pos b := by
    have h1 : (0 : ℝ) < high := by exact_mod_cast not_le.1 h0
    rw [hh] at h1; have := mul_pos ha' hb'
    by_contra h2; push Not at h2; nlinarith
  set m := a.above * b.below + b.above * a.below with hm
  set d := 2 * (a.below * b.below) with hd
  have d0 : 0 < d := by positivity
  have d1 : (0 : ℝ) < d := by exact_mod_cast d0
  have hmid : (m : ℝ) / d = (pos a + pos b) / 2 := by rw [hm, hd]; unfold pos; push_cast; field_simp
  set mid := (pos a + pos b) / 2 with hmid'
  have m1 : pos a < mid := by linarith
  have m2 : mid < pos b := by linarith
  set act := l.filter fun e => Act mid e with hact
  have fine : Fine (at_height m d l) := by
    rw [at_height_eq d0]; intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact hr e (List.mem_filter.1 he).1
  obtain ⟨o1, o2⟩ := sorted_ok fine
  have o2 : (sorted (at_height m d l)).Perm (act.map (placed m d)) := by
    have h := at_height_eq (m := m) d0 l; rw [hmid] at h; rw [← h]; exact o2
  obtain ⟨E, p, e⟩ := perm_of_map _ _ _ o2
  have mE : ∀ e ∈ E, e ∈ l ∧ Act mid e := fun e he => by simpa using List.mem_filter.1 (p.mem_iff.1 he)
  have fine' : Fine (sorted (at_height m d l)) := by
    rw [← e]; intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hr e (mE e he).1
  obtain ⟨g1, g2⟩ := length_val alone _ false [] fine'
  -- The edges that are there are the same at every height of the slab, and so is their order.
  have same : ∀ y, pos a < y → y < pos b → ∀ e ∈ l, (Act y e ↔ Act mid e) := by
    intro y y1 y2 e he
    unfold Act; constructor <;> rintro ⟨h1, h2⟩ <;> constructor
    all_goals (rcases q.low e he with h3 | h3 <;> rcases q.high e he with h4 | h4 <;> linarith)
  have order : E.Pairwise (fun e f => ex f mid ≤ ex e mid) := by
    unfold InOrder at o1; rw [← e, List.pairwise_map] at o1
    refine o1.imp_of_mem fun {e f} he hf h => ?_
    have h1 := pos_placed (m := m) d0 (hr e (mE e he).1)
    have h2 := pos_placed (m := m) d0 (hr f (mE f hf).1)
    rw [hmid] at h1 h2
    have : (d : ℝ) * ex f mid ≤ d * ex e mid := by linarith
    exact le_of_mul_le_mul_left this d1
  have order' : ∀ y, pos a < y → y < pos b → E.Pairwise (fun e f => ex f y ≤ ex e y) := by
    intro y y1 y2
    refine order.imp_of_mem fun {e f} he hf h => ?_
    by_contra hn; push Not at hn
    -- The two lines would cross in between.
    set g : ℝ → ℝ := fun z => ex f z - ex e z with hg
    have gc : Continuous g := by simp only [hg]; unfold ex; fun_prop
    have g1 : g mid ≤ 0 := by simp only [hg]; linarith
    have g2 : 0 < g y := by simp only [hg]; linarith
    obtain ⟨z, hz, h0⟩ : ∃ z ∈ uIcc mid y, g z = 0 :=
      intermediate_value_uIcc gc.continuousOn (mem_uIcc.2 (Or.inl ⟨g1, g2.le⟩))
    have z1 : pos a < z := lt_of_lt_of_le (lt_min m1 y1) hz.1
    have z2 : z < pos b := lt_of_le_of_lt hz.2 (max_lt m2 y2)
    have hs := q.cross f (mE f hf).1 e (mE e he).1 z z1 z2 ((same z z1 z2 f (mE f hf).1).2 (mE f hf).2)
      ((same z z1 z2 e (mE e he).1).2 (mE e he).2) (by simp only [hg] at h0; linarith) y
    simp only [hg] at g2; linarith
  -- The scan gives the length at each height.
  have count : ∀ y, pos a < y → y < pos b → ∀ C : Edge → Prop, ∀ k, cnt (fun e => Act y e ∧ C e) k l = E.countP (fun e => e.part = k ∧ C e) := by
    intro y y1 y2 C k
    rw [p.countP_eq, hact, List.countP_filter]; unfold cnt
    refine List.countP_congr fun e he => ?_
    simp only [decide_eq_true_iff, Bool.and_eq_true, same y y1 y2 e he]; tauto
  have line : ∀ y, pos a < y → y < pos b →
      slice alone l y = ENNReal.ofReal (rlen alone false [] (E.map fun e => (e.part, ex e y))) ∧
        0 ≤ rlen alone false [] (E.map fun e => (e.part, ex e y)) := by
    intro y y1 y2
    have := line_length alone (E.map fun e => (e.part, ex e y)) (by rw [List.pairwise_map]; exact order' y y1 y2) (by
      intro k; have h1 := hc k y y1 y2; have h2 := count y y1 y2 (fun _ => True) k
      simp only [and_true] at h2; rw [List.countP_map]; have h3 : cnt (Act y) k l = List.countP (fun e => decide (e.part = k)) E := by
        rw [← h2]
      rw [h3] at h1; exact h1)
    rw [← this.1]; refine ⟨?_, this.2⟩
    unfold slice; congr 1; ext x; simp only [mem_setOf_eq, In]
    have : (fun k => cnt (Hit (x, y)) k l) = east (E.map fun e => (e.part, ex e y)) x := by
      funext k; have := count y y1 y2 (fun e => x < ex e y) k
      unfold east; rw [List.countP_map]; exact this
    rw [this]
  obtain ⟨A, B, hAB⟩ := rlen_even alone E false []
  have value : val (reduced ⟨(length_inside alone false [] (sorted (at_height m d l))).n * high, (length_inside alone false [] (sorted (at_height m d l))).d * d * (a.below * b.below)⟩) = (pos b - pos a) * (A + B * mid) := by
    set L := length_inside alone false [] (sorted (at_height m d l))
    have g : Good ⟨L.n * high, L.d * d * (a.below * b.below)⟩ := mul_pos (mul_pos g1 d0) (mul_pos ha hb)
    rw [(reduced_ok g).2]
    have h1 : val L = d * (A + B * mid) := by
      rw [g2, ← hAB, ← rlen_scale, ← e, List.map_map, List.map_map]; congr 1
      refine List.map_congr_left fun x hx => ?_
      have := pos_placed (m := m) d0 (hr x (mE x hx).1); rw [hmid] at this
      simp only [Function.comp, this]; rfl
    have hL : (0 : ℝ) < L.d := by exact_mod_cast g1
    have h2 : (L.n : ℝ) = d * (A + B * mid) * L.d := by rw [← h1]; unfold val; field_simp
    unfold val; simp only [Int.cast_mul]; rw [hh, h2]; field_simp
  have good : Good (reduced ⟨(length_inside alone false [] (sorted (at_height m d l))).n * high, (length_inside alone false [] (sorted (at_height m d l))).d * d * (a.below * b.below)⟩) :=
    (reduced_ok (show Good ⟨(length_inside alone false [] (sorted (at_height m d l))).n * high, (length_inside alone false [] (sorted (at_height m d l))).d * d * (a.below * b.below)⟩ from mul_pos (mul_pos g1 d0) (mul_pos ha hb))).1
  refine ⟨good, ?_, ?_⟩
  · rw [value, ← hAB]; exact mul_nonneg (by linarith) (line mid m1 m2).2
  · rw [value, setLIntegral_congr Ioo_ae_eq_Ico.symm, ← even_integral hlt.le (fun y hy => by rw [← hAB]; exact (line y hy.1 hy.2).2)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun y hy => by rw [(line y hy.1 hy.2).1, hAB]

end Shapes
