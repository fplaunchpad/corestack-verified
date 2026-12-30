import Figure
import Mathlib.NumberTheory.Real.Irrational

/-! The figure of a decided place, when there is none, and which bounds are close enough. -/
namespace Pet
open Vox Real
open scoped Classical

/-- The two bounds of a decided place, with the real one between them. -/
theorem ways (p : Site) (f : Fine p) (o : is_open p = false) : ∃ t u : ℝ, Pair (low_way p) (high_way p) t u (Int.fract (Asked.row p)) ∧
    t ≤ Int.fract (Asked.column p) ∧ Int.fract (Asked.column p) ≤ u ∧ u - t ≤ 1 / 10 ^ 30 ∧ (t = u ∨ 0 < t) ∧ (Asked.exact p → t = u) := by
  obtain ⟨_, a0, a1, a2, a3, a4, a5⟩ := decided p f o
  have w : (0 : ℝ) < column_whole p := by exact_mod_cast whole_pos p f
  have h : (0 : ℝ) < row_whole p := by exact_mod_cast tall_pos p f
  have r := (row_is p f).2
  have e : column_low p = column_high p → (right_low p : ℝ) / column_whole p = (right_high p : ℝ) / column_whole p := fun e => by unfold right_low right_high; rw [e]
  have z : (right_low p : ℝ) / column_whole p = (right_high p : ℝ) / column_whole p ∨ 0 < (right_low p : ℝ) / column_whole p := a5.imp e id
  refine ⟨_, _, ⟨⟨w, h, rfl, r, a0, (a1.trans a2).trans_lt a3, Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨w, h, rfl, r, (a0.trans a1).trans a2, a3, Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩, a1, a2, a4, z,
    fun x => e ((between p f).2.2.2 x)⟩
  show (right_low p : ℝ) / column_whole p = 0 ↔ (right_high p : ℝ) / column_whole p = 0
  rcases z with z | z
  · rw [z]
  · constructor <;> intro n <;> linarith

/-! ### Rounding -/
/-- A sum over `ov`, times the scale. -/
noncomputable def scaled (x : ℝ) (ov a b : ℤ) : ℝ := x / ov * a / b
theorem scaled_real (r : Ratio) (ov a b : ℤ) (hr : 0 < r.low) (h1 : 1 ≤ ov) (h3 : 1 ≤ b) :
    0 < r.low * (ov * b) ∧ ((r.top * a : ℤ) : ℝ) / ((r.low * (ov * b) : ℤ) : ℝ) = scaled (R r) ov a b := by
  have x : 0 < ov := by omega
  have y : 0 < b := by omega
  refine ⟨by positivity, ?_⟩
  have x' : (ov : ℝ) ≠ 0 := by exact_mod_cast x.ne'
  have y' : (b : ℝ) ≠ 0 := by exact_mod_cast y.ne'
  have z' : (r.low : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold scaled R; push_cast; field_simp
theorem nearest_real (p q g : ℤ) (h : 0 < q) (n : nearest_to p q g = true) : g = ⌊(p : ℝ) / q + 1 / 2⌋ := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast h
  unfold nearest_to at n; rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at n
  have a : (2 : ℝ) * p - q < 2 * (g * q) := by exact_mod_cast n.1
  have b : (2 : ℝ) * (g * q) ≤ 2 * p + q := by exact_mod_cast n.2
  have e : (p : ℝ) = p / q * q := by field_simp
  refine (Int.floor_eq_iff.2 ⟨?_, ?_⟩).symm
  · by_contra c; have := mul_lt_mul_of_pos_right (not_le.1 c) q0; linarith
  · by_contra c; have := mul_le_mul_of_nonneg_right (not_lt.1 c) q0.le; linarith
theorem figure_from_real (r : Ratio) (ov a b : ℤ) (hr : 0 < r.low) (h1 : 1 ≤ ov) (h3 : 1 ≤ b) : figure_from r ov a b = ⌊scaled (R r) ov a b + 1 / 2⌋ := by
  obtain ⟨m, e⟩ := scaled_real r ov a b hr h1 h3
  have q0 : (0 : ℝ) < ((r.low * (ov * b) : ℤ) : ℝ) := by exact_mod_cast m
  have fl := floor_is (2 * (r.top * a) + r.low * (ov * b)) (2 * (r.low * (ov * b))) (by omega)
  have k : ((2 * (r.top * a) + r.low * (ov * b) : ℤ) : ℝ) / ((2 * (r.low * (ov * b)) : ℤ) : ℝ) = scaled (R r) ov a b + 1 / 2 := by
    rw [← e, Int.cast_add, Int.cast_mul 2, Int.cast_mul 2]; push_cast at q0 ⊢; field_simp
  rw [k] at fl; exact (Int.floor_eq_iff.2 fl).symm
theorem scaled_mono (x y : ℝ) (ov a b : ℤ) (h1 : 1 ≤ ov) (h2 : 1 ≤ a) (h3 : 1 ≤ b) (h : x ≤ y) : ⌊scaled x ov a b + 1 / 2⌋ ≤ ⌊scaled y ov a b + 1 / 2⌋ := by
  have x1 : (0 : ℝ) ≤ ov := by exact_mod_cast (by omega : 0 ≤ ov)
  have x2 : (0 : ℝ) ≤ a := by exact_mod_cast (by omega : 0 ≤ a)
  have x3 : (0 : ℝ) ≤ b := by exact_mod_cast (by omega : 0 ≤ b)
  refine Int.floor_le_floor ?_; unfold scaled
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h x1) x2) x3
  linarith
theorem figure_is (leave : Bool) (r : Share → ℝ) (d : ℝ) (l : List Share) (ov a b : ℤ) : Asked.figure leave r d l ov a b = ⌊scaled (Asked.total leave r d l) ov a b + 1 / 2⌋ := rfl

/-! ### The place -/
theorem cosine_between : Asked.cosine_between := fun p g => by
  have f := fine p g
  obtain ⟨a, b, c, _⟩ := cosine_is p.y p.under f.up f.lat
  exact ⟨a, b, c.trans (by norm_num)⟩
theorem column_between : Asked.column_between := fun p g => ⟨whole_pos p (fine p g), between p (fine p g)⟩
theorem row_right : Asked.row_right := fun p g => row_is p (fine p g)
theorem column_right : Asked.column_right := fun p g o => (decided p (fine p g) o).1
theorem column_open : Asked.column_open := fun p g o => open_near p (fine p g) o
theorem no_fraction : Asked.no_fraction := fun p g n q => column_no_fraction p (fine p g) n q
theorem closer_column : Asked.closer_column := fun p g n => closer p (fine p g) n

/-! ### The figure -/
theorem same_zero (t c u : ℝ) (h1 : t ≤ c) (h2 : c ≤ u) (z : t = u ∨ 0 < t) : t = 0 ↔ c = 0 := by
  rcases z with z | z
  · have : t = c := by linarith
    rw [this]
  · constructor <;> intro e <;> linarith
theorem value_right : Asked.value_right := fun p leave s g o => by
  obtain ⟨t, u, h, h1, h2, _, z, _⟩ := ways p (fine p g) o
  have c0 := Int.fract_nonneg (Asked.column p); have c1 := Int.fract_lt_one (Asked.column p)
  have a := same_zero _ _ _ h1 h2 z
  exact ⟨(has_real leave _ _ _ h.low s).trans (same_has leave _ _ _ h.low.t0 c0 h.low.t1 c1 h.low.d0 h.low.d1 a s),
    (has_real leave _ _ _ h.high s).trans (same_has leave _ _ _ h.high.t0 c0 h.high.t1 c1 h.low.d0 h.low.d1 (h.same.symm.trans a) s)⟩
theorem figure_right : Asked.figure_right := fun p leave l ov a b g gp o k i => by
  obtain ⟨t, u, h, h1, h2, _, z, _⟩ := ways p (fine p gp) o
  obtain ⟨k1, k2, k3, k4⟩ := k
  obtain ⟨⟨m1, m2⟩, ⟨n1, n2⟩⟩ := ends_real leave _ _ t u _ h l k1
  have b' := total_between leave t u _ _ l k1 h.low.t0 h1 h2 h.high.t1 h.low.d0 h.low.d1 z
  rw [← m2, ← n2] at b'
  unfold gives_both at i; simp only [Bool.and_eq_true] at i
  have s1 := scaled_real _ ov a b m1 k2 k4; have s2 := scaled_real _ ov a b n1 k2 k4
  have e1 := nearest_real _ _ g s1.1 i.1; have e2 := nearest_real _ _ g s2.1 i.2
  rw [s1.2] at e1; rw [s2.2] at e2
  rw [figure_is]
  exact le_antisymm (e1.le.trans (scaled_mono _ _ ov a b k2 k3 k4 b'.1)) ((scaled_mono _ _ ov a b k2 k3 k4 b'.2).trans e2.ge)
/-- The place for each image that gives the smaller sum, or the larger one with `up`. -/
noncomputable def pick (up : Bool) (t u c d : ℝ) (l : List Share) (s : Share) : ℝ :=
  if full c d s then (if (S t d l ≤ S u d l) = (up = false) then t else u) else (if (term t d s ≤ term u d s) = (up = false) then t else u)
theorem pick_or (up : Bool) (t u c d : ℝ) (l : List Share) (s : Share) : pick up t u c d l s = t ∨ pick up t u c d l s = u := by
  unfold pick; split_ifs <;> simp
theorem picked (leave up : Bool) (t u c d : ℝ) (l : List Share) (t0 : 0 ≤ t) (h1 : t ≤ c) (h2 : c ≤ u) (u1 : u < 1) (d0 : 0 ≤ d) (d1 : d < 1) (z : t = u ∨ 0 < t) :
    Asked.total leave (pick up t u c d l) d l = if up then max (S t d l) (S u d l) + Gmax leave t u d l else min (S t d l) (S u d l) + Gmin leave t u d l := by
  have z2 := same_zero _ _ _ h1 h2 z
  have z1 : t = 0 ↔ u = 0 := same_zero _ _ _ (h1.trans h2) le_rfl z
  have t1 : t < 1 := by linarith
  have c1 : c < 1 := by linarith
  have u0 : 0 ≤ u := by linarith
  have ft (s : Share) := same_full t c d t1 c1 z2 s
  have fu (s : Share) := same_full t u d t1 u1 z1 s
  have fp (s : Share) : full (pick up t u c d l s) d s ↔ full t d s := by
    rcases pick_or up t u c d l s with e | e <;> rw [e]; exact (fu s).symm
  have pp (s : Share) : part leave (pick up t u c d l s) d s ↔ part leave t d s := by
    rcases pick_or up t u c d l s with e | e <;> rw [e]
    exact and_congr (same_has leave u t d u0 t0 u1 t1 d0 d1 z1.symm s) (not_congr (fu s).symm)
  rw [total_is]
  have a : (l.map fun s => if full (pick up t u c d l s) d s then term (pick up t u c d l s) d s else 0).sum = if up then max (S t d l) (S u d l) else min (S t d l) (S u d l) := by
    have q (v : ℝ) (hv : v = t ∨ v = u) (hp : ∀ s, full c d s → pick up t u c d l s = v) :
        (l.map fun s => if full (pick up t u c d l s) d s then term (pick up t u c d l s) d s else 0).sum = S v d l := by
      unfold S; congr 1; refine List.map_congr_left fun s _ => ?_
      by_cases f : full t d s
      · rw [if_pos ((fp s).2 f), hp s ((ft s).1 f), if_pos (by rcases hv with e | e <;> rw [e]; exacts [f, (fu s).1 f])]
      · rw [if_neg (fun n => f ((fp s).1 n)), if_neg (by rcases hv with e | e <;> rw [e]; exacts [f, fun n => f ((fu s).2 n)])]
    by_cases o : S t d l ≤ S u d l <;> cases up
    · rw [q t (Or.inl rfl) (fun s f => by unfold pick; rw [if_pos f, if_pos (by simp [o])])]; simp [min_eq_left o]
    · rw [q u (Or.inr rfl) (fun s f => by unfold pick; rw [if_pos f, if_neg (by simp [o])])]; simp [max_eq_right o]
    · rw [q u (Or.inr rfl) (fun s f => by unfold pick; rw [if_pos f, if_neg (by simp [o])])]; simp [min_eq_right (not_le.1 o).le]
    · rw [q t (Or.inl rfl) (fun s f => by unfold pick; rw [if_pos f, if_pos (by simp [o])])]; simp [max_eq_left (not_le.1 o).le]
  have g : (l.map fun s => if part leave (pick up t u c d l s) d s then term (pick up t u c d l s) d s else 0).sum = if up then Gmax leave t u d l else Gmin leave t u d l := by
    have q (s : Share) (n : ¬ full t d s) : term (pick up t u c d l s) d s = if up then max (term t d s) (term u d s) else min (term t d s) (term u d s) := by
      have n' : ¬ full c d s := fun m => n ((ft s).2 m)
      by_cases o : term t d s ≤ term u d s <;> cases up
      · unfold pick; rw [if_neg n', if_pos (by simp [o])]; simp [min_eq_left o]
      · unfold pick; rw [if_neg n', if_neg (by simp [o])]; simp [max_eq_right o]
      · unfold pick; rw [if_neg n', if_neg (by simp [o])]; simp [min_eq_right (not_le.1 o).le]
      · unfold pick; rw [if_neg n', if_pos (by simp [o])]; simp [max_eq_left (not_le.1 o).le]
    cases up
    · rw [if_neg (by simp)]; unfold Gmin; congr 1; refine List.map_congr_left fun s _ => ?_
      by_cases f : part leave t d s
      · rw [if_pos ((pp s).2 f), if_pos f, q s f.2]; simp
      · rw [if_neg (fun n => f ((pp s).1 n)), if_neg f]
    · rw [if_pos rfl]; unfold Gmax; congr 1; refine List.map_congr_left fun s _ => ?_
      by_cases f : part leave t d s
      · rw [if_pos ((pp s).2 f), if_pos f, q s f.2]; simp
      · rw [if_neg (fun n => f ((pp s).1 n)), if_neg f]
  rw [a, g]; cases up <;> simp
theorem figure_open : Asked.figure_open := fun p leave l ov a b gp o k i => by
  have f := fine p gp
  obtain ⟨t, u, h, h1, h2, w, z, ex⟩ := ways p f o
  obtain ⟨k1, k2, k3, k4⟩ := k
  obtain ⟨⟨m1, m2⟩, ⟨n1, n2⟩⟩ := ends_real leave _ _ t u _ h l k1
  unfold is_split at i; rw [Bool.not_eq_true', decide_eq_false_iff_not, figure_from_real _ ov a b m1 k2 k4, figure_from_real _ ov a b n1 k2 k4, m2, n2] at i
  have q (up : Bool) := picked leave up t u _ _ l h.low.t0 h1 h2 h.high.t1 h.low.d0 h.low.d1 z
  have c := Int.floor_add_fract (Asked.column p)
  refine ⟨fun e => i ?_, pick false t u (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) l, pick true t u (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) l, ?_, ?_⟩
  · have e' := ex e
    have : Gmin leave t u (Int.fract (Asked.row p)) l = Gmax leave t u (Int.fract (Asked.row p)) l := by unfold Gmin Gmax; rw [e']; simp
    rw [this, e', min_self, max_self]
  · have r (up : Bool) : (∀ s, 0 ≤ pick up t u (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) l s ∧ pick up t u (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) l s < 1 ∧
        |(⌊Asked.column p⌋ : ℝ) + pick up t u (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) l s - Asked.column p| ≤ 1 / 10 ^ 30) ∧
        ∃ v : ℝ, ∀ s, Asked.complete (Asked.cells (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) s) → pick up t u (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) l s = v := by
      refine ⟨fun s => ?_, _, fun s m => if_pos m⟩
      rcases pick_or up t u (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) l s with e | e <;> rw [e]
      · exact ⟨h.low.t0, h.low.t1, by rw [abs_le]; constructor <;> linarith⟩
      · exact ⟨h.high.t0, h.high.t1, by rw [abs_le]; constructor <;> linarith⟩
    intro x m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m <;> rw [m]
    · exact r false
    · exact r true
  · rw [figure_is, figure_is, q false, q true]; simpa using i

/-! ### No missing cell -/
/-- Between the sides of a cell the sum ov complete images is a line with fractions. -/
theorem S_line (D : ℚ) (l : List Share) (c : ℝ) (c0 : 0 < c) (c1 : c < 1) (f : ∀ s ∈ l, full c (D : ℝ) s) : ∃ A B : ℚ, ∀ t : ℝ, 0 < t → t < 1 → S t D l = A + B * t := by
  induction l with
  | nil => exact ⟨0, 0, fun t _ _ => by simp [S]⟩
  | cons s r ih =>
    obtain ⟨A, B, h⟩ := ih fun x m => f x (List.mem_cons_of_mem _ m)
    let v (o : Option ℤ) : ℚ := match o with | none => 0 | some n => n
    refine ⟨A + (D * v s.lower_left + (1 - D) * v s.upper_left) * s.days / s.span, B + (D * (v s.lower_right - v s.lower_left) + (1 - D) * (v s.upper_right - v s.upper_left)) * s.days / s.span, fun t t0 t1 => ?_⟩
    have g : full t (D : ℝ) s := (same_full c t D c1 t1 ⟨fun e => absurd e c0.ne', fun e => absurd e t0.ne'⟩ s).1 (f s List.mem_cons_self)
    have i := h t t0 t1
    unfold S at i ⊢; rw [List.map_cons, List.sum_cons, i, if_pos g]; unfold term; rw [full_one _ _ _ g]
    have e : dr t D s = D * v s.lower_left + (1 - D) * v s.upper_left + (D * (v s.lower_right - v s.lower_left) + (1 - D) * (v s.upper_right - v s.upper_left)) * t := by
      obtain ⟨p, q, x, y, _, _⟩ := s
      unfold dr Asked.drawn Asked.cells
      cases p <;> cases q <;> cases x <;> cases y <;> simp only [v, List.map, List.sum_cons, List.sum_nil] <;> push_cast <;> ring
    rw [e]; push_cast; ring
/-- Near a number that is not whole, the whole number below stays the same. -/
theorem floor_stays (A B c : ℝ) (n : ∀ m : ℤ, A + B * c ≠ m) : ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t - c| < d → ⌊A + B * t⌋ = ⌊A + B * c⌋ := by
  have a := Int.floor_le (A + B * c); have b := Int.lt_floor_add_one (A + B * c)
  have a' : 0 < A + B * c - ⌊A + B * c⌋ := by have := lt_of_le_of_ne a (Ne.symm (n _)); linarith
  set e := min (A + B * c - ⌊A + B * c⌋) (⌊A + B * c⌋ + 1 - (A + B * c)) with he
  have e0 : 0 < e := lt_min a' (by linarith)
  have k : 0 < |B| + 1 := by positivity
  refine ⟨e / (|B| + 1), div_pos e0 k, fun t h => ?_⟩
  have x : |B * (t - c)| < e := by
    rw [abs_mul]; have := (lt_div_iff₀ k).1 h; nlinarith [abs_nonneg (t - c), abs_nonneg B]
  have y := abs_lt.1 x
  have e1 := min_le_left (A + B * c - ⌊A + B * c⌋) (⌊A + B * c⌋ + 1 - (A + B * c)); have e2 := min_le_right (A + B * c - ⌊A + B * c⌋) (⌊A + B * c⌋ + 1 - (A + B * c))
  rw [← he] at e1 e2
  refine Int.floor_eq_iff.2 ⟨?_, ?_⟩ <;> nlinarith [y.1, y.2]
theorem closer_figure : Asked.closer_figure := fun p leave l ov a b gp n k m => by
  have f := fine p gp
  obtain ⟨k1, k2, k3, k4⟩ := k
  have c0 := rest_inside p f n; have c1 := Int.fract_lt_one (Asked.column p)
  have r0 := Int.fract_nonneg (Asked.row p); have r1 := Int.fract_lt_one (Asked.row p)
  obtain ⟨D, hD⟩ : ∃ D : ℚ, Int.fract (Asked.row p) = D := ⟨(down_part p : ℚ) / row_whole p, by rw [← (row_is p f).2]; push_cast; rfl⟩
  have m' : ∀ s ∈ l, full (Int.fract (Asked.column p)) (Int.fract (Asked.row p)) s := m
  rw [hD] at m' r0 r1 ⊢
  obtain ⟨A, B, h⟩ := S_line D l _ c0 c1 m'
  set c := Int.fract (Asked.column p) with hc
  have near : ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < 1 → |t - c| < d → ⌊scaled (S t D l) ov a b + 1 / 2⌋ = ⌊scaled (S c D l) ov a b + 1 / 2⌋ := by
    by_cases z : B = 0
    · exact ⟨1, one_pos, fun t t0 t1 _ => by rw [h t t0 t1, h c c0 c1, z]; simp⟩
    · have o0 : (ov : ℝ) ≠ 0 := by exact_mod_cast (by omega : ov ≠ 0)
      have a0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      have b0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have o0' : (ov : ℚ) ≠ 0 := by exact_mod_cast (by omega : ov ≠ 0)
      have e (t : ℝ) : scaled (A + B * t) ov a b + 1 / 2 = ((A / ov * a / b + 1 / 2 : ℚ) : ℝ) + ((B / ov * a / b : ℚ) : ℝ) * t := by unfold scaled; push_cast; ring
      have z' : (B / ov * a / b : ℚ) ≠ 0 := div_ne_zero (mul_ne_zero (div_ne_zero z o0') a0) b0
      obtain ⟨d, d0, hd⟩ := floor_stays ((A / ov * a / b + 1 / 2 : ℚ) : ℝ) ((B / ov * a / b : ℚ) : ℝ) c (fun i q => by
        refine rest_no_fraction p f n ((i - (A / ov * a / b + 1 / 2)) / (B / ov * a / b)) ?_
        rw [Rat.cast_div, eq_div_iff (by exact_mod_cast z')]; rw [Rat.cast_sub, Rat.cast_intCast]; rw [← hc]; linarith)
      exact ⟨d, d0, fun t t0 t1 x => by rw [h t t0 t1, h c c0 c1, e, e]; exact hd t x⟩
  obtain ⟨d, d0, hd⟩ := near
  refine ⟨min d (min c (1 - c)), lt_min d0 (lt_min c0 (by linarith)), fun low high w => ?_⟩
  have g (v : Way) (q : v ∈ [low, high]) : ∃ t : ℝ, Sound v t D ∧ 0 < t ∧ ⌊scaled (S t D l) ov a b + 1 / 2⌋ = ⌊scaled (S c D l) ov a b + 1 / 2⌋ := by
    obtain ⟨w1, w2, w3, w4⟩ := w v q
    have x := lt_min_iff.1 w4; have y := lt_min_iff.1 x.2
    have y1 := abs_lt.1 y.1; have y2 := abs_lt.1 y.2
    have t0 : 0 < (v.right : ℝ) / v.whole := by linarith [y1.1]
    have t1 : (v.right : ℝ) / v.whole < 1 := by linarith [y2.2]
    exact ⟨_, ⟨by exact_mod_cast w1, by exact_mod_cast w2, rfl, w3, t0.le, t1, r0, r1⟩, t0, hd _ t0 t1 x.1⟩
  obtain ⟨t, ht, t0, et⟩ := g low (by simp); obtain ⟨u, hu, u0, eu⟩ := g high (by simp)
  have pr : Pair low high t u D := ⟨ht, hu, ⟨fun e => absurd e t0.ne', fun e => absurd e u0.ne'⟩⟩
  obtain ⟨⟨m1, m2⟩, ⟨n1, n2⟩⟩ := ends_real leave _ _ t u _ pr l k1
  have no : ∀ s ∈ l, ¬ part leave t D s := fun s q x => x.2 ((same_full c t D c1 ht.t1 ⟨fun e => absurd e c0.ne', fun e => absurd e t0.ne'⟩ s).1 (m' s q))
  have g1 : Gmin leave t u D l = 0 := by unfold Gmin; rw [List.map_congr_left (fun s q => if_neg (no s q))]; simp
  have g2 : Gmax leave t u D l = 0 := by unfold Gmax; rw [List.map_congr_left (fun s q => if_neg (no s q))]; simp
  unfold is_split; rw [Bool.not_eq_false', decide_eq_true_iff, figure_from_real _ ov a b m1 k2 k4, figure_from_real _ ov a b n1 k2 k4, m2, n2, g1, g2, add_zero, add_zero]
  rcases le_total (S t D l) (S u D l) with q | q
  · rw [min_eq_left q, max_eq_right q, et, eu]
  · rw [min_eq_right q, max_eq_left q, et, eu]

/-! ### A missing cell -/
/-- The place and the two images of the example. -/
def far : Site := { x := 1, y := 5400, under := 120 }
def whole8 : Share := { lower_left := some 8, lower_right := some 0, upper_left := some 8, upper_right := some 0, days := 8, span := 8 }
def gap7 : Share := { lower_left := none, lower_right := some 0, upper_left := some 7, upper_right := some 0, days := 8, span := 8 }
theorem far_is : Asked.good far ∧ ¬ Asked.exact far ∧ Asked.longitude far = 1 / 120 ∧ Asked.latitude far = 45 ∧ Int.fract (Asked.column far) = √2 - 1 / 2 ∧ Int.fract (Asked.row far) = 1 / 2 := by
  have a : Asked.longitude far = 1 / 120 := by unfold Asked.longitude far; norm_num
  have b : Asked.latitude far = 45 := by unfold Asked.latitude far; norm_num
  have s0 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s1 : 1.4 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : √2 < 1.5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have c : Asked.column far = ((43200 : ℤ) : ℝ) + (√2 - 1 / 2) := by
    unfold Asked.column; rw [a, b, show (45 : ℝ) * (π / 180) = π / 4 by ring, cos_pi_div_four]; push_cast; ring
  have r : Asked.row far = ((10799 : ℤ) : ℝ) + 1 / 2 := by unfold Asked.row; rw [b]; push_cast; norm_num
  refine ⟨⟨by unfold far; norm_num, ?_, ?_, ?_, ?_⟩, ?_, a, b, ?_, ?_⟩
  · rw [a]; norm_num
  · rw [a]; norm_num
  · rw [b]; norm_num
  · rw [b]; norm_num
  · unfold Asked.exact; rw [a, b]; norm_num
  · rw [c, Int.fract_intCast_add]; exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  · rw [r, Int.fract_intCast_add]; exact Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
theorem sums_far (t : ℝ) (t0 : 0 < t) (t1 : t < 1) : full t (1 / 2) whole8 ∧ part true t (1 / 2) gap7 ∧ term t (1 / 2) whole8 = 8 * (1 - t) ∧ term t (1 / 2) gap7 = 7 * (1 - t) / (1 + t) := by
  have f : full t (1 / 2) whole8 := by unfold full Asked.complete Asked.cells whole8; simp
  have w : wt t (1 / 2) gap7 = (1 + t) / 2 := by unfold wt Asked.weight Asked.cells gap7; simp only [List.map, List.sum_cons, List.sum_nil]; ring
  have d : dr t (1 / 2) gap7 = 7 * (1 - t) / 2 := by unfold dr Asked.drawn Asked.cells gap7; simp only [List.map, List.sum_cons, List.sum_nil]; push_cast; ring
  have e : dr t (1 / 2) whole8 = 8 * (1 - t) := by unfold dr Asked.drawn Asked.cells whole8; simp only [List.map, List.sum_cons, List.sum_nil]; push_cast; ring
  have g : ((gap7.days : ℤ) : ℝ) = 8 ∧ ((gap7.span : ℤ) : ℝ) = 8 ∧ ((whole8.days : ℤ) : ℝ) = 8 ∧ ((whole8.span : ℤ) : ℝ) = 8 := by unfold gap7 whole8; norm_num
  refine ⟨f, ⟨⟨?_, Or.inl rfl⟩, fun h => ?_⟩, ?_, ?_⟩
  · have : wt t (1 / 2) gap7 ≠ 0 := by rw [w]; linarith
    exact this
  · have := h ((1 - t) * (1 / 2), none) (by unfold Asked.cells gap7; simp) (by simp only; intro z; linarith)
    exact this rfl
  · unfold term; rw [full_one _ _ _ f, e, g.2.2.1, g.2.2.2]; ring
  · have : 1 + t ≠ 0 := by linarith
    unfold term; rw [w, d, g.1, g.2.1]; field_simp
theorem gap_open : Asked.gap_open := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := far_is
  have k : Asked.sound [whole8, gap7] 1 1 2 := by
    refine ⟨fun s m => ?_, le_rfl, le_rfl, by norm_num⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with m | m <;> rw [m] <;> simp [whole8, gap7]
  refine ⟨far, [whole8, gap7], g1, g2, k, g3, g4, rfl, fun low high w h1 h2 => ?_⟩
  rw [g5] at h1 h2; rw [g6] at w
  have s0 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s1 : 1.4 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have sound (v : Way) (q : v ∈ [low, high]) : Sound v ((v.right : ℝ) / v.whole) (1 / 2) ∧ 0 < (v.right : ℝ) / v.whole := by
    obtain ⟨w1, w2, w3, w4⟩ := w v q
    have a : (0 : ℝ) < v.whole := by exact_mod_cast w1.trans w2
    have b : (0 : ℝ) < v.right := by exact_mod_cast w1
    exact ⟨⟨a, by exact_mod_cast w3, rfl, w4, (div_pos b a).le, (div_lt_one a).2 (by exact_mod_cast w2), by norm_num, by norm_num⟩, div_pos b a⟩
  obtain ⟨a, a0⟩ := sound low (by simp); obtain ⟨b, b0⟩ := sound high (by simp)
  set t := (low.right : ℝ) / low.whole
  have strict : √2 - 1 / 2 < (high.right : ℝ) / high.whole := lt_of_le_of_ne h2 fun e =>
    irrational_sqrt_two ⟨(high.right : ℚ) / high.whole + 1 / 2, by push_cast; linarith⟩
  set u := (high.right : ℝ) / high.whole
  have pr : Pair low high t u (1 / 2) := ⟨a, b, ⟨fun e => absurd e a0.ne', fun e => absurd e b0.ne'⟩⟩
  obtain ⟨⟨m1, m2⟩, ⟨n1, n2⟩⟩ := ends_real true _ _ t u _ pr _ k.1
  obtain ⟨x1, x2, x3, x4⟩ := sums_far t a0 a.t1; obtain ⟨y1, y2, y3, y4⟩ := sums_far u b0 b.t1
  have eS (v : ℝ) (z1 : full v (1 / 2) whole8) (z2 : part true v (1 / 2) gap7) : S v (1 / 2) [whole8, gap7] = term v (1 / 2) whole8 := by
    unfold S; simp only [List.map, List.sum_cons, List.sum_nil]; rw [if_pos z1, if_neg z2.2]; ring
  have no : ¬ part true t (1 / 2) whole8 := fun h => h.2 x1
  have eG : Gmin true t u (1 / 2) [whole8, gap7] = min (term t (1 / 2) gap7) (term u (1 / 2) gap7) ∧ Gmax true t u (1 / 2) [whole8, gap7] = max (term t (1 / 2) gap7) (term u (1 / 2) gap7) := by
    unfold Gmin Gmax; simp only [List.map, List.sum_cons, List.sum_nil]; rw [if_neg no, if_pos x2, if_neg no, if_pos x2]; constructor <;> ring
  rw [eS t x1 x2, eS u y1 y2] at m2 n2; rw [eG.1] at m2; rw [eG.2] at n2
  have lo : R (least_sum true low high [whole8, gap7]) < 1 := by
    rw [m2]; refine lt_of_le_of_lt (add_le_add (min_le_right _ _) (min_le_right _ _)) ?_
    rw [y3, y4]; have p : 0 < 1 + u := by linarith
    have : 7 * (1 - u) / (1 + u) < 1 - 8 * (1 - u) := by rw [div_lt_iff₀ p]; nlinarith
    linarith
  have hi : 1 ≤ R (most_sum true low high [whole8, gap7]) := by
    rw [n2]; refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
    rw [x3, x4]; have p : 0 < 1 + t := by linarith
    have : 1 - 8 * (1 - t) ≤ 7 * (1 - t) / (1 + t) := by rw [le_div_iff₀ p]; nlinarith
    linarith
  unfold is_split; rw [Bool.not_eq_true', decide_eq_false_iff_not, figure_from_real _ 1 1 2 m1 le_rfl (by norm_num), figure_from_real _ 1 1 2 n1 le_rfl (by norm_num)]
  intro e
  have l1 : ⌊scaled (R (least_sum true low high [whole8, gap7])) 1 1 2 + 1 / 2⌋ < 1 := by rw [Int.floor_lt]; unfold scaled; push_cast; linarith
  have l2 : 1 ≤ ⌊scaled (R (most_sum true low high [whole8, gap7])) 1 1 2 + 1 / 2⌋ := by rw [Int.le_floor]; unfold scaled; push_cast; linarith
  omega
theorem zero_over (a b : ℝ) (h : 0 < b) : a / b = 0 ↔ a = 0 := by
  rw [div_eq_zero_iff]; exact or_iff_left h.ne'
theorem cells_counted (p : Site) (g : Asked.good p) (o : is_open p = false) :
    (right_high p ≠ 0 ↔ Int.fract (Asked.column p) ≠ 0) ∧ (down_part p ≠ 0 ↔ Int.fract (Asked.row p) ≠ 0) := by
  have f := fine p g
  have w : (0 : ℝ) < column_whole p := by exact_mod_cast Pet.whole_pos p f
  have h : (0 : ℝ) < row_whole p := by exact_mod_cast Pet.tall_pos p f
  obtain ⟨_, a0, a1, a2, a3, a4, a5⟩ := Pet.decided p f o
  have e : column_low p = column_high p → (right_low p : ℝ) / column_whole p = (right_high p : ℝ) / column_whole p :=
    fun e => by unfold right_low right_high; rw [e]
  have r := (Pet.row_is p f).2
  constructor
  · rw [not_iff_not, ← Int.cast_eq_zero (α := ℝ), ← zero_over _ _ w]
    rcases a5 with z | z
    · have := e z; constructor <;> intro n <;> linarith
    · constructor <;> intro n <;> linarith
  · rw [not_iff_not, ← r, zero_over _ _ h, Int.cast_eq_zero]
end Pet
