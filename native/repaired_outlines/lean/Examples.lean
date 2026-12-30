import Same

/-! The conditions can be met, and each is needed: the lists of Asked.lean, whose corners are whole numbers. -/
set_option linter.all false
namespace Examples
open Plane Same

/-- An edge from (a, b) to (c, d). -/
abbrev Four := ℤ × ℤ × ℤ × ℤ
def edge : Four → Edge_spec.arrow := fun (a, b, c, d) => Asked.edge a b c d
def line : Four → Seg := fun (a, b, c, d) => (((a : ℚ), (b : ℚ)), ((c : ℚ), (d : ℚ)))
theorem seg_edge (f : Four) : seg (edge f) = line f := by
  obtain ⟨a, b, c, d⟩ := f; simp [seg, edge, Asked.edge, line, pt, Edge_plain.spot_of, Edge_plain.whole_of]
theorem map_edge (l : List Four) : (l.map edge).map seg = l.map line := by rw [List.map_map]; exact List.map_congr_left fun f _ => seg_edge f

/-! ## What is counted for a list -/

theorem edge_at_some : ∀ {l : List Edge_spec.arrow} {i : ℤ} {a : Edge_spec.arrow}, Edge_plain.edge_at l i = some a → ∃ n : ℕ, i = n ∧ l[n]? = some a
  | [], i, a, h => by simp [Edge_plain.edge_at] at h
  | b :: l, i, a, h => by
    unfold Edge_plain.edge_at at h; split_ifs at h with z
    · exact ⟨0, by simpa using z, by simpa using h⟩
    · obtain ⟨n, e, g⟩ := edge_at_some h; exact ⟨n + 1, by push_cast; omega, by simpa using g⟩
def starts (l : List Four) : List (ℤ × ℤ) := l.map fun (a, b, _, _) => (a, b)
def stops (l : List Four) : List (ℤ × ℤ) := l.map fun (_, _, c, d) => (c, d)
theorem count_starts (p : ℤ × ℤ) (l : List Four) : (l.map line).countP (fun s => s.1 = ((p.1 : ℚ), (p.2 : ℚ))) = (starts l).count p := by
  unfold starts List.count; rw [List.countP_map, List.countP_map]; refine List.countP_congr fun ⟨a, b, c, d⟩ _ => ?_; simp [line, Prod.ext_iff]
theorem count_stops (p : ℤ × ℤ) (l : List Four) : (l.map line).countP (fun s => s.2 = ((p.1 : ℚ), (p.2 : ℚ))) = (stops l).count p := by
  unfold stops List.count; rw [List.countP_map, List.countP_map]; refine List.countP_congr fun ⟨a, b, c, d⟩ _ => ?_; simp [line, Prod.ext_iff]

theorem ends_met {l : List Four} (h : (starts l).Perm (stops l)) : Asked.begin_and_end (l.map edge) := by
  intro w hw; have n := right_pos hw; rw [begins_word n, ends_word n, map_edge]
  have a : (l.map line).countP (fun s => s.1 = pt w) = (starts l).countP fun q => ((q.1 : ℚ), (q.2 : ℚ)) = pt w := by unfold starts; rw [List.countP_map, List.countP_map]; rfl
  have b : (l.map line).countP (fun s => s.2 = pt w) = (stops l).countP fun q => ((q.1 : ℚ), (q.2 : ℚ)) = pt w := by unfold stops; rw [List.countP_map, List.countP_map]; rfl
  rw [a, b, h.countP_eq]
theorem long_met {l : List Four} (h : ∀ f ∈ l, (f.1, f.2.1) ≠ f.2.2) : Asked.has_length (l.map edge) := by
  intro w hw i a ha e; have n := right_pos hw; obtain ⟨m, _, g⟩ := edge_at_some ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? g)
  rw [Bool.and_eq_true, begin_word _ n, end_word _ n, seg_edge] at e
  obtain ⟨a, b, c, d⟩ := f; have := e.1.trans e.2.symm; apply h _ hf; simpa [line] using this

/-- The line `u x + v y = w` parts the two edges, but for one end of each. -/
def parted (e f : Four) : ℤ × ℤ → Bool := fun (u, v) =>
  let a := u * e.1 + v * e.2.1; let b := u * e.2.2.1 + v * e.2.2.2; let c := u * f.1 + v * f.2.1; let d := u * f.2.2.1 + v * f.2.2.2; let w := max a b
  decide (w ≤ c) && decide (w ≤ d) && decide (a ≠ b ∨ a < w) && (decide (c ≠ d))
def ways : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1), (1, 2), (1, -2), (-1, 2), (-1, -2), (2, 1), (2, -1), (-2, 1), (-2, -1)]
theorem parted_ends {e f : Four} {q : ℤ × ℤ} (h : parted e f q = true) {p : Pt} (he : On (line e) p) (hf : On (line f) p) : End (line e) p ∧ End (line f) p := by
  obtain ⟨u, v⟩ := q; obtain ⟨a, b, c, d⟩ := e; obtain ⟨a', b', c', d'⟩ := f
  simp only [parted, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨m, m0, m1, rfl⟩ := on_go he; obtain ⟨n, n0, n1, hn⟩ := on_go hf
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h3 : u * a + v * b ≠ u * c + v * d := by rcases h3 with x | x; exacts [x, fun y => by rw [y, max_self] at x; exact lt_irrefl _ x]
  have q1 := (le_max_left _ _).trans h1; have q2 := (le_max_right _ _).trans h1; have q3 := (le_max_left _ _).trans h2; have q4 := (le_max_right _ _).trans h2
  simp only [line, go, Prod.mk.injEq] at hn
  have key : (u : ℚ) * (a + m * (c - a)) + v * (b + m * (d - b)) = u * (a' + n * (c' - a')) + v * (b' + n * (d' - b')) := by rw [hn.1, hn.2]
  have r1 : (u * a + v * b : ℚ) ≤ u * a' + v * b' := by exact_mod_cast q1
  have r2 : (u * c + v * d : ℚ) ≤ u * a' + v * b' := by exact_mod_cast q2
  have r3 : (u * a + v * b : ℚ) ≤ u * c' + v * d' := by exact_mod_cast q3
  have r4 : (u * c + v * d : ℚ) ≤ u * c' + v * d' := by exact_mod_cast q4
  have r5 : (u * a + v * b : ℚ) ≠ u * c + v * d := by exact_mod_cast h3
  have r6 : (u * a' + v * b' : ℚ) ≠ u * c' + v * d' := by exact_mod_cast h4
  generalize hA : (u * a + v * b : ℚ) = A at *; generalize hB : (u * c + v * d : ℚ) = B at *
  generalize hC : (u * a' + v * b' : ℚ) = C at *; generalize hD : (u * c' + v * d' : ℚ) = D at *
  have key : A + m * (B - A) = C + n * (D - C) := by rw [← hA, ← hB, ← hC, ← hD]; linarith
  have em : m = 0 ∨ m = 1 := by
    by_contra x; push Not at x
    have m0 := lt_of_le_of_ne m0 x.1.symm; have m1 := lt_of_le_of_ne m1 x.2
    rcases lt_or_gt_of_ne r5 with y | y
    · nlinarith [mul_pos (sub_pos.2 m1) (sub_pos.2 y), mul_nonneg n0 (sub_nonneg.2 r4), mul_nonneg (sub_nonneg.2 n1) (sub_nonneg.2 r2)]
    · nlinarith [mul_pos m0 (sub_pos.2 y), mul_nonneg n0 (sub_nonneg.2 r3), mul_nonneg (sub_nonneg.2 n1) (sub_nonneg.2 r1)]
  have en : n = 0 ∨ n = 1 := by
    by_contra x; push Not at x
    have n0 := lt_of_le_of_ne n0 x.1.symm; have n1 := lt_of_le_of_ne n1 x.2
    rcases lt_or_gt_of_ne r6 with y | y
    · nlinarith [mul_pos n0 (sub_pos.2 y), mul_nonneg m0 (sub_nonneg.2 r2), mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 r1)]
    · nlinarith [mul_pos (sub_pos.2 n1) (sub_pos.2 y), mul_nonneg m0 (sub_nonneg.2 r4), mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 r3)]
  constructor
  · rcases em with rfl | rfl
    · left; simp [line, go]
    · right; simp [line, go]
  · rcases en with rfl | rfl
    · left; simp only [line, go, Prod.mk.injEq]; constructor <;> linarith [hn.1, hn.2]
    · right; simp only [line, go, Prod.mk.injEq]; constructor <;> linarith [hn.1, hn.2]
theorem apart_met {l : List Four} (h : l.Pairwise fun e f => ways.any (parted e f) = true) : Asked.two_apart (l.map edge) := by
  intro w hw i j a b ij ha hb pa pb; have n := right_pos hw
  obtain ⟨i, rfl, gi⟩ := edge_at_some ha; obtain ⟨j, rfl, gj⟩ := edge_at_some hb
  rw [List.getElem?_map, Option.map_eq_some_iff] at gi gj; obtain ⟨e, he, rfl⟩ := gi; obtain ⟨f, hf, rfl⟩ := gj
  rw [on_word _ n, seg_edge] at pa pb
  simp only [Bool.and_eq_true, Bool.or_eq_true, begin_word _ n, end_word _ n, seg_edge]
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 he; obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne (fun x => ij (by rw [x]) : i ≠ j) with x | x
  · obtain ⟨q, _, hq⟩ := List.any_eq_true.1 (h i j li lj x); exact parted_ends hq pa pb
  · obtain ⟨q, _, hq⟩ := List.any_eq_true.1 (h j i lj li x); exact (parted_ends hq pb pa).symm

theorem bent_met {l : List Four} (h : ∀ e ∈ l, ∀ f ∈ l, e.2.2 = (f.1, f.2.1) → (starts l).count e.2.2 = 1 → (stops l).count e.2.2 = 1 →
    (e.2.2.1 - e.1) * (f.2.2.2 - f.2.1) ≠ (e.2.2.2 - e.2.1) * (f.2.2.1 - f.1)) : Asked.bent (l.map edge) := by
  intro w hw i j a b ha hb ea bb c1 c2; have n := right_pos hw
  obtain ⟨i, rfl, gi⟩ := edge_at_some ha; obtain ⟨j, rfl, gj⟩ := edge_at_some hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? gi); obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? gj)
  rw [end_word _ n, seg_edge] at ea; rw [begin_word _ n, seg_edge] at bb
  rw [begins_word n, map_edge] at c1; rw [ends_word n, map_edge] at c2
  have at_ : pt w = ((e.2.2.1 : ℚ), (e.2.2.2 : ℚ)) := ea.symm
  rw [at_, count_starts e.2.2] at c1; rw [at_, count_stops e.2.2] at c2
  rw [direction_word, seg_edge, seg_edge]; intro x
  have m : e.2.2 = (f.1, f.2.1) := by have := ea.trans bb.symm; simp only [line, Prod.mk.injEq, Int.cast_inj] at this; exact Prod.ext this.1 this.2
  apply h e he f hf m (by exact_mod_cast c1) (by exact_mod_cast c2); simp only [line] at x; exact_mod_cast x

/-! ## Turns -/

/-- The turns of an edge whose longitude grows `m` times as fast as its latitude. -/
theorem turn_up {a b c d u v : ℚ} (m : ℚ) (h : b < d) (e : c - a = m * (d - b)) : turn ((a, b), (c, d)) (u, v) = if (b ≤ v ∧ ¬ d ≤ v) ∧ u - a < m * (v - b) then 1 else 0 := by
  have l : left ((a, b), (c, d)) (u, v) = (d - b) * (m * (v - b) - (u - a)) := by simp only [left]; rw [e]; ring
  have p : 0 < left ((a, b), (c, d)) (u, v) ↔ u - a < m * (v - b) := by rw [l, mul_pos_iff_of_pos_left (by linarith)]; exact sub_pos
  unfold turn; simp only [p, ← not_le (a := d), and_assoc]
  split_ifs with x y <;> first | rfl | (exfalso; linarith [y.1, y.2.1])
theorem turn_down {a b c d u v : ℚ} (m : ℚ) (h : d < b) (e : c - a = m * (d - b)) : turn ((a, b), (c, d)) (u, v) = if (d ≤ v ∧ ¬ b ≤ v) ∧ u - a < m * (v - b) then -1 else 0 := by
  have l : left ((a, b), (c, d)) (u, v) = -((b - d) * (m * (v - b) - (u - a))) := by simp only [left]; rw [e]; ring
  have p : left ((a, b), (c, d)) (u, v) < 0 ↔ u - a < m * (v - b) := by rw [l, neg_lt_zero, mul_pos_iff_of_pos_left (by linarith)]; exact sub_pos
  have n : ¬ (b ≤ v ∧ v < d ∧ 0 < left ((a, b), (c, d)) (u, v)) := fun x => by linarith [x.1, x.2.1]
  unfold turn; simp only [n, if_false, p, ← not_le (a := b), and_assoc]
theorem turn_level (a b c : ℚ) (p : Pt) : turn ((a, b), (c, b)) p = 0 := by
  unfold turn; split_ifs with x y <;> first | rfl | (exfalso; linarith [x.1, x.2.1]) | (exfalso; linarith [y.1, y.2.1])
theorem turns_side {w : Edge_plain.location} (hw : 0 < w.n_) : ∀ l : List Shape_spec.edge, Shape_spec.turns (l.map (edge_times w.n_)) w.x_ w.y_ = total (turn · (pt w)) (l.map side)
  | [] => rfl
  | e :: l => by rw [List.map_cons]; unfold Shape_spec.turns; rw [turns_side hw l, (times_side e hw).turn]; simp only [total, List.map_cons, List.sum_cons]; ring
theorem odd_side {w : Edge_plain.location} (hw : 0 < w.n_) (l : List Shape_spec.edge) :
    Shape_spec.odd_crossed (l.map (edge_times w.n_)) w.x_ w.y_ = decide (total (turn · (pt w)) (l.map side) % 2 = 1) := by
  rw [← turns_side hw]
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons]; unfold Shape_spec.odd_crossed Shape_spec.turns Shape_spec.differ Shape_spec.climb; rw [ih]
    generalize Shape_spec.turns (l.map (edge_times w.n_)) w.x_ w.y_ = t
    cases Shape_spec.crosses (edge_times w.n_ e) w.x_ w.y_
    · simp
    · simp only [if_true]; rw [← decide_not, decide_eq_decide]; split_ifs <;> omega

/-- The turns of the ring of a square from (a, a) to (b, b), and those of the edges of one. -/
theorem square_turn {a b : ℚ} (h : a < b) (u v : ℚ) : turn ((b, a), (b, b)) (u, v) + turn ((a, b), (a, a)) (u, v) = if (a ≤ v ∧ ¬ b ≤ v) ∧ a ≤ u ∧ ¬ b ≤ u then 1 else 0 := by
  rw [turn_up 0 h (by ring), turn_down 0 h (by ring)]
  have e1 : u - b < 0 * (v - a) ↔ ¬ b ≤ u := by rw [zero_mul, sub_neg, not_le]
  have e2 : u - a < 0 * (v - b) ↔ ¬ a ≤ u := by rw [zero_mul, sub_neg, not_le]
  rw [show (0 : ℚ) * (v - a) = 0 * (v - b) by ring] at *
  simp only [e1, e2]
  by_cases x : a ≤ v ∧ ¬ b ≤ v
  · by_cases y : a ≤ u <;> by_cases z : b ≤ u
    · simp only [x, y, z, not_true_eq_false, not_false_eq_true, and_self, and_false, if_true, if_false, add_zero]
    · simp only [x, y, z, not_true_eq_false, not_false_eq_true, and_self, and_false, if_true, if_false, add_zero]
    · exact absurd (h.le.trans z) y
    · simp only [x, y, z, not_true_eq_false, not_false_eq_true, and_self, false_and, and_false, if_true, if_false]; rfl
  · simp only [x, false_and, if_false, add_zero]
/-- The other way round it turns the other way. -/
theorem turn_back (p q r : Pt) : turn (q, p) r = - turn (p, q) r := by
  have l : left (q, p) r = - left (p, q) r := by simp only [left]; ring
  unfold turn; simp only [l, Left.neg_pos_iff, Left.neg_neg_iff]
  split_ifs with a b c <;> first | rfl | (exfalso; linarith [a.1, a.2.1, b.1, b.2.1])

/-! ## The lists -/

def nothing_four : List Four := []
def square_four : List Four := [(0, 0, 2, 0), (2, 0, 2, 2), (0, 2, 0, 0), (2, 2, 0, 2)]
def hole_four : List Four := [(0, 0, 3, 0), (3, 0, 3, 3), (1, 1, 1, 2), (2, 1, 1, 1), (1, 2, 2, 2), (2, 2, 2, 1), (0, 3, 0, 0), (3, 3, 0, 3)]
def eight_four : List Four := [(0, 0, 1, 1), (2, 0, 2, 2), (1, 1, 2, 0), (1, 1, 0, 2), (0, 2, 0, 0), (2, 2, 1, 1)]

theorem inside_square {w : Edge_plain.location} (hw : 0 < w.n_) :
    Edge_plain.is_in_shape .Odd Asked.square w = decide ((0 ≤ (pt w).2 ∧ ¬ 2 ≤ (pt w).2) ∧ 0 ≤ (pt w).1 ∧ ¬ 2 ≤ (pt w).1) := by
  unfold Edge_plain.is_in_shape Shape_spec.is_filled Asked.square
  simp only [Shape_spec.outline_times, Shape_spec.part_times, Shape_spec.in_outline, Shape_spec.in_part, Shape_spec.differ, ring_edges_times, odd_side hw]
  simp only [Shape_spec.ring_edges, Shape_spec.path, List.map, total, List.sum_cons, List.sum_nil, side, Int.cast_zero, Int.cast_ofNat, turn_level]
  have := square_turn (a := 0) (b := 2) (by norm_num) (pt w).1 (pt w).2; simp only [Prod.mk.eta] at this ⊢
  simp only [turn_level, zero_add, add_zero, this]
  by_cases x : (0 ≤ (pt w).2 ∧ ¬ 2 ≤ (pt w).2) ∧ 0 ≤ (pt w).1 ∧ ¬ 2 ≤ (pt w).1
  · rw [if_pos x, decide_eq_true x]; rfl
  · rw [if_neg x, decide_eq_false x]; rfl
theorem square_told {l : List Four} (h : ∀ p, total (turn · p) (l.map line) = turn ((2, 0), (2, 2)) p + turn ((0, 2), (0, 0)) p) : Asked.turns_told .Odd Asked.square (l.map edge) := by
  intro w hw _ _; have n := right_pos hw; rw [turns_word n, map_edge, h, inside_square n]
  have := square_turn (a := 0) (b := 2) (by norm_num) (pt w).1 (pt w).2; simp only [Prod.mk.eta] at this
  rw [this]; unfold Edge_plain.counted_if; simp only [decide_eq_true_eq]
theorem nothing_told {l : List Four} (h : ∀ p, total (turn · p) (l.map line) = 0) : Asked.turns_told .Odd [] (l.map edge) := by
  intro w hw _ _; rw [turns_word (right_pos hw), map_edge, h]; rfl

theorem square_total (p : Pt) : total (turn · p) (square_four.map line) = turn ((2, 0), (2, 2)) p + turn ((0, 2), (0, 0)) p := by
  simp only [total, square_four, line, List.map, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_ofNat, turn_level, zero_add, add_zero]

theorem square_written : Asked.written Asked.square_edges := by
  constructor <;> simp [Asked.square_edges, Asked.edge, Edge_plain.all_lowest, Edge_plain.is_lowest, Area_spec.divisor, Edge_plain.all_in_order, Edge_spec.not_after, Edge_spec.is_less]
theorem square_meets : Asked.square_meets :=
  ⟨⟨square_told (l := square_four) square_total, ends_met (l := square_four) (by decide), apart_met (l := square_four) (by decide +kernel),
    long_met (l := square_four) (by decide), bent_met (l := square_four) (by decide)⟩, square_written⟩
theorem nothing_meets : Asked.nothing_meets :=
  ⟨⟨nothing_told (l := []) fun p => rfl, ends_met (l := []) (by decide), apart_met (l := []) (by decide), long_met (l := []) (by decide), bent_met (l := []) (by decide)⟩, rfl, rfl⟩
theorem point_inside : Asked.point_inside := by
  intro fill o l h full
  by_contra none
  have empty : Asked.meets fill o [] := by
    refine ⟨fun w right off _ => ?_, nothing_meets.1.2⟩
    have out : Edge_plain.is_in_shape fill o w = false := by
      cases c : Edge_plain.is_in_shape fill o w with
      | false => rfl
      | true => exact absurd ⟨w, right, off, c⟩ none
    rw [out]; rfl
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l full
  obtain ⟨b, hb, _⟩ := (Same.one_set fill o l [] h empty).1 a ha
  exact absurd hb (List.not_mem_nil)

theorem hole_total (p : Pt) : total (turn · p) (hole_four.map line) =
    (if (0 ≤ p.2 ∧ ¬ 3 ≤ p.2) ∧ 0 ≤ p.1 ∧ ¬ 3 ≤ p.1 then 1 else 0) - (if (1 ≤ p.2 ∧ ¬ 2 ≤ p.2) ∧ 1 ≤ p.1 ∧ ¬ 2 ≤ p.1 then 1 else 0) := by
  have a := square_turn (a := 0) (b := 3) (by norm_num) p.1 p.2; have b := square_turn (a := 1) (b := 2) (by norm_num) p.1 p.2; simp only [Prod.mk.eta] at a b
  have c := turn_back (1, 1) (1, 2) p; have d := turn_back (2, 1) (2, 2) p
  rw [← a, ← b, c]
  simp only [total, hole_four, line, List.map, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_one, Int.cast_ofNat, turn_level]; rw [d]; ring
theorem direction_square {n : ℤ} (hn : 0 < n) (a b : ℤ) (h : a < b) : Shape_spec.direction (Shape_spec.ring_times n [⟨a, a⟩, ⟨b, a⟩, ⟨b, b⟩, ⟨a, b⟩]) = 1 := by
  have : 0 < (n * (b - a)) * (n * (b - a)) := by have := mul_pos hn (sub_pos.2 h); positivity
  unfold Shape_spec.direction; rw [if_pos]
  simp only [Shape_spec.ring_times, Shape_spec.corner_times, Shape_spec.ring_edges, Shape_spec.path, Shape_spec.circling, decide_eq_true_eq]; nlinarith
theorem hole_told (fill : Shape_spec.fill) : Asked.turns_told fill Asked.with_hole (hole_four.map edge) := by
  intro w hw _ _; have n := right_pos hw; rw [turns_word n, map_edge, hole_total]
  have a := square_turn (a := 0) (b := 3) (by norm_num) (pt w).1 (pt w).2; have b := square_turn (a := 1) (b := 2) (by norm_num) (pt w).1 (pt w).2; simp only [Prod.mk.eta] at a b
  have r1 : total (turn · (pt w)) ((Shape_spec.ring_edges [⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 3⟩, ⟨0, 3⟩]).map side) = turn ((3, 0), (3, 3)) (pt w) + turn ((0, 3), (0, 0)) (pt w) := by
    simp only [Shape_spec.ring_edges, Shape_spec.path, List.map, total, List.sum_cons, List.sum_nil, side, Int.cast_zero, Int.cast_ofNat, turn_level, zero_add, add_zero]
  have r2 : total (turn · (pt w)) ((Shape_spec.ring_edges [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨1, 2⟩]).map side) = turn ((2, 1), (2, 2)) (pt w) + turn ((1, 2), (1, 1)) (pt w) := by
    simp only [Shape_spec.ring_edges, Shape_spec.path, List.map, total, List.sum_cons, List.sum_nil, side, Int.cast_one, Int.cast_ofNat, turn_level, zero_add, add_zero]
  rw [a] at r1; rw [b] at r2
  have inner : (1 ≤ (pt w).2 ∧ ¬ 2 ≤ (pt w).2) ∧ 1 ≤ (pt w).1 ∧ ¬ 2 ≤ (pt w).1 → (0 ≤ (pt w).2 ∧ ¬ 3 ≤ (pt w).2) ∧ 0 ≤ (pt w).1 ∧ ¬ 3 ≤ (pt w).1 := by
    rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, fun x => b (by linarith)⟩, by linarith, fun x => d (by linarith)⟩
  unfold Edge_plain.is_in_shape Shape_spec.is_filled Asked.with_hole
  simp only [Shape_spec.outline_times, Shape_spec.part_times]
  cases fill <;> simp only [Shape_spec.in_outline, Shape_spec.in_part, Shape_spec.in_round, Shape_spec.still, Shape_spec.side_sum, Shape_spec.holes_sum, direction_square n 0 3 (by norm_num), direction_square n 1 2 (by norm_num),
    ring_edges_times, odd_side n, turns_side n, r1, r2, Shape_spec.differ] <;> clear a b r1 r2 <;>
    by_cases y : (1 ≤ (pt w).2 ∧ ¬ 2 ≤ (pt w).2) ∧ 1 ≤ (pt w).1 ∧ ¬ 2 ≤ (pt w).1 <;>
    first
    | (have x := inner y; simp only [x, y]; rfl)
    | (by_cases x : (0 ≤ (pt w).2 ∧ ¬ 3 ≤ (pt w).2) ∧ 0 ≤ (pt w).1 ∧ ¬ 3 ≤ (pt w).1 <;> simp only [x, y] <;> rfl)
theorem hole_meets : Asked.hole_meets := fun fill =>
  ⟨⟨hole_told fill, ends_met (l := hole_four) (by decide), apart_met (l := hole_four) (by decide +kernel), long_met (l := hole_four) (by decide), bent_met (l := hole_four) (by decide)⟩, by
    constructor <;> simp [Asked.hole_edges, Asked.edge, Edge_plain.all_lowest, Edge_plain.is_lowest, Area_spec.divisor, Edge_plain.all_in_order, Edge_spec.not_after, Edge_spec.is_less]⟩

theorem eight_told : Asked.turns_told .Odd Asked.eight (eight_four.map edge) := by
  intro w hw _ _; have n := right_pos hw; rw [turns_word n, map_edge]
  unfold Edge_plain.is_in_shape Shape_spec.is_filled Asked.eight
  simp only [Shape_spec.outline_times, Shape_spec.part_times, Shape_spec.in_outline, Shape_spec.in_part, Shape_spec.differ, ring_edges_times, odd_side n]
  simp only [Shape_spec.ring_edges, Shape_spec.path, eight_four, line, List.map, total, List.sum_cons, List.sum_nil, side, Int.cast_zero, Int.cast_one, Int.cast_ofNat]
  obtain ⟨u, v⟩ := pt w
  rw [turn_up (a := 0) (b := 0) (c := 2) (d := 2) 1 (by norm_num) (by norm_num), turn_down (a := 2) (b := 2) (c := 2) (d := 0) 0 (by norm_num) (by norm_num),
    turn_up (a := 2) (b := 0) (c := 0) (d := 2) (-1) (by norm_num) (by norm_num), turn_down (a := 0) (b := 2) (c := 0) (d := 0) 0 (by norm_num) (by norm_num),
    turn_up (a := 0) (b := 0) (c := 1) (d := 1) 1 (by norm_num) (by norm_num), turn_up (a := 2) (b := 0) (c := 2) (d := 2) 0 (by norm_num) (by norm_num),
    turn_down (a := 1) (b := 1) (c := 2) (d := 0) (-1) (by norm_num) (by norm_num), turn_up (a := 1) (b := 1) (c := 0) (d := 2) (-1) (by norm_num) (by norm_num),
    turn_down (a := 2) (b := 2) (c := 1) (d := 1) 1 (by norm_num) (by norm_num)]
  have e1 : u - 0 < 1 * (v - 0) ↔ u < v := by constructor <;> intro <;> linarith
  have e2 : u - 2 < 0 * (v - 2) ↔ u < 2 := by constructor <;> intro <;> linarith
  have e3 : u - 2 < -1 * (v - 0) ↔ u < 2 - v := by constructor <;> intro <;> linarith
  have e4 : u - 0 < 0 * (v - 2) ↔ u < 0 := by constructor <;> intro <;> linarith
  have e5 : u - 2 < 0 * (v - 0) ↔ u < 2 := by constructor <;> intro <;> linarith
  have e6 : u - 1 < -1 * (v - 1) ↔ u < 2 - v := by constructor <;> intro <;> linarith
  have e7 : u - 2 < 1 * (v - 2) ↔ u < v := by constructor <;> intro <;> linarith
  simp only [e1, e2, e3, e4, e5, e6, e7]; clear e1 e2 e3 e4 e5 e6 e7
  by_cases v0 : 0 ≤ v <;> by_cases v1 : 1 ≤ v <;> by_cases v2 : 2 ≤ v <;> first
    | (exfalso; linarith)
    | (by_cases a : u < v <;> by_cases b : u < 2 - v <;> by_cases c : u < 2 <;> by_cases d : u < 0 <;> first
        | (exfalso; linarith)
        | (simp only [v0, v1, v2, a, b, c, d]; rfl))
theorem eight_meets : Asked.eight_meets :=
  ⟨⟨eight_told, ends_met (l := eight_four) (by decide), apart_met (l := eight_four) (by decide +kernel), long_met (l := eight_four) (by decide), bent_met (l := eight_four) (by decide)⟩, by
    constructor <;> simp [Asked.eight_edges, Asked.edge, Edge_plain.all_lowest, Edge_plain.is_lowest, Area_spec.divisor, Edge_plain.all_in_order, Edge_spec.not_after, Edge_spec.is_less]⟩

/-! ## Each condition is needed -/

theorem not_same {k l : List Four} (h : ∃ f ∈ k, f ∉ l) : ¬ Asked.same_edges (k.map edge) (l.map edge) := by
  rintro ⟨a, _⟩; obtain ⟨f, hf, n⟩ := h; obtain ⟨b, hb, e⟩ := a _ (List.mem_map_of_mem hf); obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
  rw [same_edge_iff, seg_edge, seg_edge] at e; apply n
  have : f = g := by obtain ⟨_, _, _, _⟩ := f; obtain ⟨_, _, _, _⟩ := g; simp only [line, Prod.mk.injEq, Int.cast_inj] at e ⊢; tauto
  rw [this]; exact hg
theorem not_same' {k l : List Four} (h : ∃ f ∈ l, f ∉ k) : ¬ Asked.same_edges (k.map edge) (l.map edge) := by
  rintro ⟨_, a⟩; obtain ⟨f, hf, n⟩ := h; obtain ⟨b, hb, e⟩ := a _ (List.mem_map_of_mem hf); obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
  rw [same_edge_iff, seg_edge, seg_edge] at e; apply n
  have : g = f := by obtain ⟨_, _, _, _⟩ := f; obtain ⟨_, _, _, _⟩ := g; simp only [line, Prod.mk.injEq, Int.cast_inj] at e ⊢; tauto
  rw [← this]; exact hg

theorem needs_turns : Asked.needs_turns := by
  obtain ⟨⟨_, a, b, c, d⟩, e⟩ := nothing_meets; exact ⟨[], a, b, c, d, e, not_same (k := square_four) (l := []) ⟨(0, 0, 2, 0), by decide, by decide⟩⟩
def upright : List Four := [(2, 0, 2, 2), (0, 2, 0, 0)]
theorem needs_ends : Asked.needs_ends :=
  ⟨upright.map edge, square_told fun p => by simp only [total, upright, line, List.map, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_ofNat, add_zero],
    apart_met (by decide +kernel), long_met (by decide), bent_met (by decide), by
      constructor <;> simp [upright, edge, Asked.edge, Edge_plain.all_lowest, Edge_plain.is_lowest, Area_spec.divisor, Edge_plain.all_in_order, Edge_spec.not_after, Edge_spec.is_less],
    not_same (k := square_four) ⟨(0, 0, 2, 0), by decide, by decide⟩⟩
def there_and_back : List Four := [(0, 0, 1, 0), (0, 0, 1, 0), (1, 0, 0, 0), (1, 0, 0, 0)]
theorem needs_apart : Asked.needs_apart :=
  ⟨there_and_back.map edge, nothing_told fun p => by simp only [total, there_and_back, line, List.map, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_one, turn_level, add_zero],
    ends_met (by decide), long_met (by decide), bent_met (by decide), by
      constructor <;> simp [there_and_back, edge, Asked.edge, Edge_plain.all_lowest, Edge_plain.is_lowest, Area_spec.divisor, Edge_plain.all_in_order, Edge_spec.not_after, Edge_spec.is_less],
    not_same' (k := []) ⟨(0, 0, 1, 0), by decide, by decide⟩⟩
def one_point : List Four := [(0, 0, 0, 0), (0, 0, 0, 0)]
theorem point_apart : Asked.two_apart (one_point.map edge) := by
  intro w hw i j a b _ ha hb pa pb; have n := right_pos hw
  have all : ∀ i a, Edge_plain.edge_at (one_point.map edge) i = some a → Edge_plain.has_point a w = true → Edge_plain.begins_at a w = true := by
    intro i a h p; obtain ⟨m, _, g⟩ := edge_at_some h; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? g)
    have : f = (0, 0, 0, 0) := by simpa [one_point] using hf
    subst this; rw [on_word _ n, seg_edge] at p; rw [begin_word _ n, seg_edge]
    obtain ⟨m, _, _, q⟩ := on_go p; rw [q]; simp [line, go]
  rw [all i a ha pa, all j b hb pb]; rfl
theorem needs_length : Asked.needs_length :=
  ⟨one_point.map edge, nothing_told fun p => by simp only [total, one_point, line, List.map, List.sum_cons, List.sum_nil, Int.cast_zero, turn_level, add_zero],
    ends_met (by decide), point_apart, bent_met (by decide), by
      constructor <;> simp [one_point, edge, Asked.edge, Edge_plain.all_lowest, Edge_plain.is_lowest, Area_spec.divisor, Edge_plain.all_in_order, Edge_spec.not_after, Edge_spec.is_less],
    not_same' (k := []) ⟨(0, 0, 0, 0), by decide, by decide⟩⟩
def cut : List Four := [(0, 0, 1, 0), (1, 0, 2, 0), (2, 0, 2, 2), (0, 2, 0, 0), (2, 2, 0, 2)]
theorem needs_bent : Asked.needs_bent :=
  ⟨cut.map edge, square_told fun p => by
      simp only [total, cut, line, List.map, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_one, Int.cast_ofNat, turn_level, zero_add, add_zero],
    ends_met (by decide), apart_met (by decide +kernel), long_met (by decide), by
      constructor <;> simp [cut, edge, Asked.edge, Edge_plain.all_lowest, Edge_plain.is_lowest, Area_spec.divisor, Edge_plain.all_in_order, Edge_spec.not_after, Edge_spec.is_less],
    not_same (k := square_four) ⟨(0, 0, 2, 0), by decide, by decide⟩⟩

end Examples
