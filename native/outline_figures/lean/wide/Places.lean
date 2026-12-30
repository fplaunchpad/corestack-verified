import Margin
import Asked
import Mathlib.Topology.Order.IntermediateValue

/-! Places: a place is in the wide outline exactly when `Vox.place_in` says so. -/
noncomputable section
open Classical
namespace Shapes
open Vox

/-! ## The corners of the margin -/

theorem near_whole_eq (a : ℤ) {b : ℤ} (hb : 0 < b) : near_whole a b = Asked.nearest ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold near_whole Asked.nearest; symm; rw [Int.floor_eq_iff]
  have e := Int.emod_add_mul_ediv (2 * a + b) (2 * b); have h1 := Int.emod_nonneg (2 * a + b) (by omega : 2 * b ≠ 0); have h2 := Int.emod_lt_of_pos (2 * a + b) (by omega : 0 < 2 * b)
  set q := (2 * a + b) / (2 * b); set r := (2 * a + b) % (2 * b)
  have e' : (r : ℝ) + 2 * b * q = 2 * a + b := by exact_mod_cast e
  have h1' : (0 : ℝ) ≤ r := by exact_mod_cast h1
  have h2' : (r : ℝ) < 2 * b := by exact_mod_cast h2
  have f : (a : ℝ) / b + 1 / 2 = q + r / (2 * b) := by field_simp; linarith
  rw [f]; have := div_nonneg h1' (by linarith : (0 : ℝ) ≤ 2 * b); have : (r : ℝ) / (2 * b) < 1 := (div_lt_one (by linarith)).2 h2'
  constructor <;> linarith

theorem arc_eq {m n j : ℤ} (hn : 0 < n) : cast (arc_corner m n j) = Asked.arc m n j := by
  have h : 0 < n * n + j * j := by nlinarith [mul_self_nonneg j]
  unfold arc_corner Asked.arc cast; simp only [near_whole_eq _ h]; push_cast; congr 4 <;> ring
theorem turn_eq (c : Corner) : cast (turned c) = Asked.turn (cast c) := by simp [cast, turned, Asked.turn]
theorem arc_mem {m n : ℤ} (d : Corner) : ∀ (k : ℕ) (j : ℤ), (n - j).toNat ≤ k →
    (d ∈ arc_corners m n j ↔ ∃ i, j ≤ i ∧ i < n ∧ (d = arc_corner m n i ∨ d = turned (arc_corner m n i) ∨ d = turned (turned (arc_corner m n i)) ∨ d = turned (turned (turned (arc_corner m n i))))) := by
  intro k; induction k with
  | zero => intro j h; unfold arc_corners; have : ¬ j < n := by omega
            simp only [this, decide_false, Bool.false_eq_true, if_false, List.not_mem_nil, false_iff]; rintro ⟨i, h1, h2, -⟩; omega
  | succ k ih =>
    intro j h; unfold arc_corners
    by_cases hj : j < n
    · simp only [hj, decide_true, if_true, List.mem_cons, ih (j + 1) (by omega)]
      constructor
      · rintro (h | h | h | h | ⟨i, h1, h2, h⟩)
        · exact ⟨j, le_rfl, hj, Or.inl h⟩
        · exact ⟨j, le_rfl, hj, Or.inr (Or.inl h)⟩
        · exact ⟨j, le_rfl, hj, Or.inr (Or.inr (Or.inl h))⟩
        · exact ⟨j, le_rfl, hj, Or.inr (Or.inr (Or.inr h))⟩
        · exact ⟨i, by omega, h2, h⟩
      · rintro ⟨i, h1, h2, h⟩
        rcases h1.eq_or_lt with rfl | h1
        · tauto
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, h2, h⟩)))
    · simp only [hj, decide_false, Bool.false_eq_true, if_false, List.not_mem_nil, false_iff]; rintro ⟨i, h1, h2, -⟩; omega
theorem margin_eq {m n : ℤ} (hn : 0 < n) : Asked.Margin m n = hull (arc_corners m n 0) := by
  unfold Asked.Margin hull; congr 1; ext p; simp only [Set.mem_setOf_eq, arc_mem _ _ 0 le_rfl]
  constructor
  · rintro ⟨j, h1, h2, h⟩; simp only [← arc_eq hn, ← turn_eq] at h
    rcases h with h | h | h | h
    · exact ⟨_, ⟨j, h1, h2, Or.inl rfl⟩, h⟩
    · exact ⟨_, ⟨j, h1, h2, Or.inr (Or.inl rfl)⟩, h⟩
    · exact ⟨_, ⟨j, h1, h2, Or.inr (Or.inr (Or.inl rfl))⟩, h⟩
    · exact ⟨_, ⟨j, h1, h2, Or.inr (Or.inr (Or.inr rfl))⟩, h⟩
  · rintro ⟨c, ⟨j, h1, h2, h⟩, rfl⟩; refine ⟨j, h1, h2, ?_⟩; simp only [← arc_eq hn, ← turn_eq]
    rcases h with h | h | h | h <;> simp [h]

theorem arc_zero {m n : ℤ} (hn : 0 < n) : arc_corner m n 0 = ⟨m, 0⟩ := by
  unfold arc_corner near_whole
  have h : 0 < n * n := by positivity
  have a : (2 * (m * (n * n - 0 * 0)) + (n * n + 0 * 0)) / (2 * (n * n + 0 * 0)) = m := by
    rw [show 2 * (m * (n * n - 0 * 0)) + (n * n + 0 * 0) = n * n + m * (2 * (n * n + 0 * 0)) by ring, Int.add_mul_ediv_right _ _ (by simp; omega), Int.ediv_eq_zero_of_lt h.le (by simp; omega)]; simp
  have b : (2 * (2 * m * n * 0) + (n * n + 0 * 0)) / (2 * (n * n + 0 * 0)) = 0 := by
    rw [show 2 * (2 * m * n * 0) + (n * n + 0 * 0) = n * n by ring]; exact Int.ediv_eq_zero_of_lt h.le (by simp; omega)
  rw [a, b]
/-- The four corners on the axes. -/
theorem axes {m n : ℤ} (hn : 0 < n) : (⟨m, 0⟩ : Corner) ∈ arc_corners m n 0 ∧ (⟨0, m⟩ : Corner) ∈ arc_corners m n 0 ∧ (⟨-m, 0⟩ : Corner) ∈ arc_corners m n 0 ∧ (⟨0, -m⟩ : Corner) ∈ arc_corners m n 0 := by
  have t := arc_zero (m := m) hn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [arc_mem _ _ 0 le_rfl] <;> refine ⟨0, le_rfl, hn, ?_⟩ <;> rw [t] <;> simp [turned]

theorem rim_ok {m n : ℤ} (hm : 0 < m) (hn : 0 < n) :
    Sorted (rim m n) ∧ hull (rim m n) = Asked.Margin m n ∧ (∀ c ∈ rim m n, c ∈ arc_corners m n 0) ∧ ∃ c ∈ rim m n, ∃ d ∈ rim m n, c.y < d.y := by
  obtain ⟨-, h1, -, h2⟩ := axes (m := m) hn
  obtain ⟨a, b, c, ⟨x, hx, x1⟩, ⟨y, hy, y1⟩⟩ := around_ok (by_height_sorted (arc_corners m n 0)) ((by_height_mem _ _).2 h2) ((by_height_mem _ _).2 h1) (by simp only; omega)
  refine ⟨a, ?_, fun c hc => (by_height_mem _ _).1 (b c hc), x, hx, y, hy, by simp only at x1 y1; omega⟩
  rw [margin_eq hn]; unfold rim; rw [c]
  exact Set.Subset.antisymm (hull_mono fun c hc => hull_mem ((by_height_mem _ _).1 hc)) (hull_mono fun c hc => hull_mem ((by_height_mem _ _).2 hc))

/-- No corner of the margin is farther than `m` in any direction. -/
theorem arc_within {m n j : ℤ} (hm : 0 ≤ m) (h0 : 0 ≤ j) (h1 : j < n) : let c := arc_corner m n j; 0 ≤ c.x ∧ c.x ≤ m ∧ 0 ≤ c.y ∧ c.y ≤ m := by
  have hn : 0 < n := by omega
  have h : 0 < n * n + j * j := by nlinarith [mul_self_nonneg j]
  have up : ∀ a : ℤ, 0 ≤ a → a ≤ m * (n * n + j * j) → 0 ≤ near_whole a (n * n + j * j) ∧ near_whole a (n * n + j * j) ≤ m := by
    intro a a0 a1; unfold near_whole; refine ⟨Int.ediv_nonneg (by omega) (by omega), ?_⟩
    have : (2 * a + (n * n + j * j)) / (2 * (n * n + j * j)) < m + 1 := Int.ediv_lt_of_lt_mul (by omega) (by nlinarith)
    omega
  have j2 : j * j ≤ n * n := by nlinarith
  have a := up (m * (n * n - j * j)) (mul_nonneg hm (by omega)) (mul_le_mul_of_nonneg_left (by nlinarith [mul_self_nonneg j]) hm)
  have b := up (2 * m * n * j) (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (n - j)] : 2 * n * j ≤ n * n + j * j) hm])
  exact ⟨a.1, a.2, b.1, b.2⟩

/-! ## A larger margin -/

theorem near_whole_mono {a b d : ℤ} (hd : 0 < d) (h : a ≤ b) : near_whole a d ≤ near_whole b d := Int.ediv_le_ediv (by omega) (by omega)
theorem turn_convex {S : Set Pt} (h : Convex ℝ S) : Convex ℝ (Asked.turn ⁻¹' S) := by
  intro p hp q hq a b ha hb hab
  have : Asked.turn (a • p + b • q) = a • Asked.turn p + b • Asked.turn q := by ext <;> simp [Asked.turn]; ring
  simp only [Set.mem_preimage] at hp hq ⊢; rw [this]; exact h hp hq ha hb hab
/-- With the corner of a rectangle and the two ends of its axes, all of the rectangle is there. -/
theorem box_in {S : Set Pt} (h : Convex ℝ S) {a b m : ℝ} (hm : 0 < m) (h1 : (m, 0) ∈ S) (h2 : (0, m) ∈ S) (h3 : (-m, 0) ∈ S) (h4 : (a, b) ∈ S) (am : a ≤ m) (bm : b ≤ m)
    {x y : ℝ} (x0 : 0 ≤ x) (xa : x ≤ a) (y0 : 0 ≤ y) (yb : y ≤ b) : (x, y) ∈ S := by
  have o : ((0 : ℝ), (0 : ℝ)) ∈ S := by
    have := h h1 h3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); convert this using 1; ext <;> simp
  have seg : ∀ {p q : Pt} {t : ℝ}, p ∈ S → q ∈ S → 0 ≤ t → t ≤ 1 → (1 - t) • p + t • q ∈ S := fun hp hq t0 t1 => h hp hq (by linarith) t0 (by ring)
  have ax : (a, 0) ∈ S := by have := seg o h1 (t := a / m) (div_nonneg (x0.trans xa) hm.le) ((div_le_one hm).2 am); convert this using 1; ext <;> simp; field_simp
  have by_ : (0, b) ∈ S := by have := seg o h2 (t := b / m) (div_nonneg (y0.trans yb) hm.le) ((div_le_one hm).2 bm); convert this using 1; ext <;> simp; field_simp
  have part : ∀ {z c : ℝ}, 0 ≤ z → z ≤ c → 0 ≤ z / c ∧ z / c ≤ 1 ∧ z / c * c = z := by
    intro z c h0 h1; rcases (h0.trans h1).eq_or_lt with h | h
    · have : z = 0 := by linarith
      subst this; simp
    · exact ⟨div_nonneg h0 h.le, (div_le_one h).2 h1, div_mul_cancel₀ _ h.ne'⟩
  obtain ⟨s0, s1, s2⟩ := part x0 xa; obtain ⟨t0, t1, t2⟩ := part y0 yb
  have low : (x, 0) ∈ S := by have := seg o ax s0 s1; convert this using 1; ext <;> simp [s2]
  have top : (x, b) ∈ S := by have := seg by_ h4 s0 s1; convert this using 1; ext <;> simp [s2]; ring
  have := seg low top t0 t1; convert this using 1; ext <;> simp [t2]; ring

theorem margin_mono {m k n : ℤ} (hm : 0 < m) (hn : 0 < n) (h : m ≤ k) : Asked.Margin m n ⊆ Asked.Margin k n := by
  rw [margin_eq hn, margin_eq hn]
  obtain ⟨a1, a2, a3, a4⟩ := axes (m := k) hn
  have hk : (0 : ℝ) < k := by exact_mod_cast hm.trans_le h
  have c1 : ((k : ℝ), (0 : ℝ)) ∈ hull (arc_corners k n 0) := by simpa [cast] using hull_mem a1
  have c2 : ((0 : ℝ), (k : ℝ)) ∈ hull (arc_corners k n 0) := by simpa [cast] using hull_mem a2
  have c3 : (-(k : ℝ), (0 : ℝ)) ∈ hull (arc_corners k n 0) := by simpa [cast] using hull_mem a3
  have c4 : ((0 : ℝ), -(k : ℝ)) ∈ hull (arc_corners k n 0) := by simpa [cast] using hull_mem a4
  refine hull_mono fun c hc => ?_
  rw [arc_mem _ _ 0 le_rfl] at hc; obtain ⟨j, h0, h1, hc⟩ := hc
  have less : (arc_corner m n j).x ≤ (arc_corner k n j).x ∧ (arc_corner m n j).y ≤ (arc_corner k n j).y := by
    have d : 0 < n * n + j * j := by nlinarith [mul_self_nonneg j]
    exact ⟨near_whole_mono d (mul_le_mul_of_nonneg_right h (by nlinarith)), near_whole_mono d (by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) hn.le) h0])⟩
  obtain ⟨p0, -, p2, -⟩ := arc_within hm.le h0 h1; obtain ⟨-, q1, -, q3⟩ := arc_within (hm.le.trans h) h0 h1
  set c' := arc_corner m n j; set d := arc_corner k n j with hd
  have mem : ∀ e, (e = d ∨ e = turned d ∨ e = turned (turned d) ∨ e = turned (turned (turned d))) → cast e ∈ hull (arc_corners k n 0) :=
    fun e he => hull_mem ((arc_mem _ _ 0 le_rfl).2 ⟨j, h0, h1, he⟩)
  have use : ∀ S : Set Pt, Convex ℝ S → ((k : ℝ), (0 : ℝ)) ∈ S → ((0 : ℝ), (k : ℝ)) ∈ S → (-(k : ℝ), (0 : ℝ)) ∈ S → cast d ∈ S → cast c' ∈ S := fun S hS s1 s2 s3 s4 =>
    box_in hS hk s1 s2 s3 s4 (by exact_mod_cast q1) (by exact_mod_cast q3) (by exact_mod_cast p0) (by exact_mod_cast less.1) (by exact_mod_cast p2) (by exact_mod_cast less.2)
  have H := hull_convex (arc_corners k n 0)
  have H1 := turn_convex H; have H2 := turn_convex H1; have H3 := turn_convex H2
  rcases hc with rfl | rfl | rfl | rfl
  · exact use _ H c1 c2 c3 (mem _ (Or.inl rfl))
  · have := use _ H1 (by simpa [Asked.turn] using c2) (by simpa [Asked.turn] using c3) (by simpa [Asked.turn] using c4) (by have := mem (turned d) (by simp); rw [turn_eq] at this; exact this)
    rw [turn_eq]; exact this
  · have := use _ H2 (by simpa [Asked.turn] using c3) (by simpa [Asked.turn] using c4) (by simpa [Asked.turn] using c1) (by have := mem (turned (turned d)) (by simp); rw [turn_eq, turn_eq] at this; exact this)
    rw [turn_eq, turn_eq]; exact this
  · have := use _ H3 (by simpa [Asked.turn] using c4) (by simpa [Asked.turn] using c1) (by simpa [Asked.turn] using c2) (by have := mem (turned (turned (turned d))) (by simp); rw [turn_eq, turn_eq, turn_eq] at this; exact this)
    rw [turn_eq, turn_eq, turn_eq]; exact this

end Shapes
