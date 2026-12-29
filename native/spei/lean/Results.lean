import Asked
import Curve
import Table

/-! The statements of Asked.lean are proved. Look.lean of native/sites looks at each of these in the compiled files. -/
theorem Results.lambda_same : Asked.lambda = Spei.L := rfl
theorem Results.t_same (m l2 l3 : ℤ) (hm : 3 ≤ m) (h : 0 < l2) : Asked.t m l2 l3 = Spei.tR m l2 l3 := by
  have a : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have b : (0 : ℝ) < l2 := by exact_mod_cast h
  have c : (m : ℝ) - 1 ≠ 0 := by linarith
  have d : (m : ℝ) - 2 ≠ 0 := by linarith
  have e : (m : ℝ) ≠ 0 := by linarith
  unfold Asked.t Asked.third Asked.second Spei.tR; field_simp
theorem Results.y_same (m s b0 l2 : ℤ) (hm : 3 ≤ m) (h : 0 < l2) : Asked.y m s b0 l2 = Spei.yR m s b0 l2 := by
  have a : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have b : (0 : ℝ) < l2 := by exact_mod_cast h
  have c : (m : ℝ) - 1 ≠ 0 := by linarith
  have e : (m : ℝ) ≠ 0 := by linarith
  unfold Asked.y Asked.mean Asked.second Spei.yR; field_simp
theorem Results.exponent_same (m s b0 l2 l3 : ℤ) (hm : 3 ≤ m) (h : 0 < l2) : Asked.exponent m s b0 l2 l3 = Spei.E (Spei.tR m l2 l3) (Spei.yR m s b0 l2) := by
  unfold Asked.exponent Asked.r Spei.E; rw [Results.t_same m l2 l3 hm h, Results.y_same m s b0 l2 hm h]
theorem Results.size_same (v : ℤ) : Spei.Vox.size_of v = |v| := by
  unfold Spei.Vox.size_of; split_ifs with s
  · rw [abs_of_neg s]; ring
  · rw [abs_of_nonneg (not_lt.1 s)]
theorem Results.good (m s b0 l2 l3 : ℤ) (h : Asked.month m s b0 l2 l3) : Spei.Good m s b0 l2 l3 :=
  ⟨h.1, h.2.1, by have := h.2.2.1; norm_num; exact this, by have := h.2.2.2.1; unfold Spei.Vox.under; norm_num; exact this,
    by rw [Results.size_same]; exact h.2.2.2.2.1, by rw [Results.size_same]; have := h.2.2.2.2.2; unfold Spei.Vox.ahead; exact this.trans (by norm_num)⟩
theorem Results.r_same (m s b0 l2 l3 : ℤ) (h : Asked.month m s b0 l2 l3) : 0 < Asked.r m s b0 l2 l3 ↔ 0 < Spei.Vox.r_top m s b0 l2 l3 := by
  obtain ⟨a, b⟩ := Spei.r_real m s b0 l2 l3 h.1 h.2.1
  have b' : (0 : ℝ) < Spei.Vox.r_low m l2 := by exact_mod_cast b
  unfold Asked.r; rw [Results.t_same m l2 l3 h.1 h.2.1, Results.y_same m s b0 l2 h.1 h.2.1, ← a]
  constructor
  · intro p; have := (div_pos_iff_of_pos_right b').1 p; exact_mod_cast this
  · intro p; exact div_pos (by exact_mod_cast p) b'

/-- Each edge that the program has is near the real one. -/
theorem Results.above_near (a b far k g : ℤ) (h : Asked.scale a b far) (k2 : k ≤ far + 1) (e : Asked.edge_above a b k g) :
    |(g : ℝ) / Spei.W - Asked.lambda (Asked.edge a b k)| ≤ 3 / 10 ^ 16 := by
  obtain ⟨a1, b1, f1, fb⟩ := h; obtain ⟨k1, e⟩ := e; rw [Results.lambda_same]
  have a' : (0 : ℝ) < a := by exact_mod_cast a1
  have b' : (0 : ℝ) < b := by exact_mod_cast b1
  rcases e with e | ⟨e, v, l, u⟩
  · have b8 : b ≤ 8 * a := by nlinarith
    have t : (2 * k - 1) * b ≤ 12 * (2 * a) := by
      have : (2 * k - 1) * b ≤ (2 * far + 1) * b := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have : (2 * far + 1) * b = 2 * (far * b) + b := by ring
      omega
    have n := Spei.edge_near ((2 * k - 1) * b) (2 * a) (mul_pos (by omega) (by omega)) (by omega) t
    have c : (((2 * k - 1) * b : ℤ) : ℝ) / ((2 * a : ℤ) : ℝ) = Asked.edge a b k := by unfold Asked.edge; push_cast; rfl
    rw [c, ← e] at n; refine n.trans (by norm_num)
  · have n := Spei.table_right _ _ l
    have c : ((2 * ((k - 1).toNat : ℝ) + 1) / 200 : ℝ) = Asked.edge a b k := by
      have : (((k - 1).toNat : ℤ) : ℝ) = (k : ℝ) - 1 := by rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have this : ((k - 1).toNat : ℝ) = (k : ℝ) - 1 := by exact_mod_cast this
      unfold Asked.edge; rw [this, e]; push_cast; field_simp; ring
    rw [c] at n; rw [u]; have : (10000000000000000 : ℤ) = 10 ^ 16 := by norm_num
    rw [this]; exact n
theorem Results.edge_turned (a b k : ℤ) : Asked.edge a b k = - Asked.edge a b (1 - k) := by unfold Asked.edge; push_cast; ring
theorem Results.edge_close (a b far k g : ℤ) (h : Asked.scale a b far) (k1 : -far ≤ k) (k2 : k ≤ far + 1) (e : Asked.edge_given a b k g) :
    |(g : ℝ) / Spei.W - Asked.lambda (Asked.edge a b k)| ≤ 3 / 10 ^ 16 := by
  rcases e with e | ⟨u, e, f⟩
  · exact Results.above_near a b far k g h k2 e
  · have n := Results.above_near a b far (1 - k) u h (by omega) e
    rw [Results.edge_turned, Results.lambda_same, Spei.L_odd, f]; rw [Results.lambda_same] at n; push_cast
    rw [abs_le] at *; rw [zero_sub, neg_div]; constructor <;> linarith [n.1, n.2]
theorem Results.given_close (m s b0 l2 l3 : ℤ) (h : Asked.month m s b0 l2 l3) (r : 0 < Asked.r m s b0 l2 l3) :
    |(Asked.given m s b0 l2 l3 : ℝ) / Spei.W - Asked.exponent m s b0 l2 l3| ≤ 65 / 10 ^ 17 := by
  rw [Results.exponent_same m s b0 l2 l3 h.1 h.2.1]; exact Spei.exponent_near m s b0 l2 l3 (Results.good m s b0 l2 l3 h) ((Results.r_same m s b0 l2 l3 h).1 r)
theorem Results.margin_is : (Spei.Vox.margin : ℝ) / Spei.W = 1 / 10 ^ 15 := by unfold Spei.Vox.margin Spei.W; norm_num

theorem Results.normal_right : Asked.normal_right := by
  refine ⟨Spei.N_cdf, fun v w h => Spei.L_grows h, fun e => ?_⟩
  obtain ⟨z, h⟩ := Spei.L_onto e
  exact ⟨z, h, fun w k => Spei.L_grows.injective (k.trans h.symm)⟩
theorem Results.curve_right : Asked.curve_right := by
  intro m s b0 l2 l3 h
  have a : (0 : ℝ) < ((m : ℝ) - 2) * l2 := by
    have : 0 < (m - 2) * l2 := mul_pos (by have := h.1; omega) h.2.1
    exact_mod_cast this
  have c : |(l3 : ℝ)| < ((m : ℝ) - 2) * l2 := by exact_mod_cast h.2.2.2.2.1
  rw [abs_lt] at c
  rw [Results.t_same m l2 l3 h.1 h.2.1]; unfold Spei.tR
  refine ⟨by rw [lt_div_iff₀ a]; linarith [c.1], by rw [div_lt_iff₀ a]; linarith [c.2], Results.r_same m s b0 l2 l3 h, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right a]; exact_mod_cast Iff.rfl
  · rw [div_eq_zero_iff]; constructor
    · rintro (p | p)
      · exact_mod_cast p
      · exact absurd p a.ne'
    · intro p; left; exact_mod_cast p
/-- A reached edge is below E, and a missed one above. -/
theorem Results.compared (m s b0 l2 l3 a b far k g : ℤ) (h : Asked.month m s b0 l2 l3) (r : 0 < Asked.r m s b0 l2 l3) (c : Asked.scale a b far) (k1 : -far ≤ k)
    (k2 : k ≤ far + 1) (e : Asked.edge_given a b k g) :
    (Spei.Vox.is_reached g (Asked.given m s b0 l2 l3) = true → Asked.lambda (Asked.edge a b k) ≤ Asked.exponent m s b0 l2 l3) ∧
    (Spei.Vox.is_missed g (Asked.given m s b0 l2 l3) = true → Asked.exponent m s b0 l2 l3 < Asked.lambda (Asked.edge a b k)) ∧
    (Spei.Vox.is_reached g (Asked.given m s b0 l2 l3) = false → Spei.Vox.is_missed g (Asked.given m s b0 l2 l3) = false →
      |Asked.lambda (Asked.edge a b k) - Asked.exponent m s b0 l2 l3| ≤ 1 / 100000000000000) := by
  have p := Results.edge_close a b far k g c k1 k2 e; have q := Results.given_close m s b0 l2 l3 h r; have w := Spei.W_pos; have mm := Results.margin_is
  generalize Asked.given m s b0 l2 l3 = x at *; generalize Asked.exponent m s b0 l2 l3 = E at *; generalize Asked.lambda (Asked.edge a b k) = L at *
  rw [abs_le] at p q; unfold Spei.Vox.is_reached Spei.Vox.is_missed; simp only [decide_eq_true_iff, decide_eq_false_iff_not, not_le]
  have up : ∀ u v : ℤ, u ≤ v → (u : ℝ) / Spei.W ≤ (v : ℝ) / Spei.W := fun u v i => div_le_div_of_nonneg_right (by exact_mod_cast i) w.le
  have n : (1 : ℝ) / 10 ^ 15 = 10 / 10 ^ 16 := by norm_num
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · have := up _ _ i; push_cast at this; rw [add_div, mm, n] at this; linarith [p.1, p.2, q.1, q.2]
  · have := up _ _ i; push_cast at this; rw [add_div, mm, n] at this; linarith [p.1, p.2, q.1, q.2]
  · have i := up _ _ i.le; have j := up _ _ j.le; push_cast at i j; rw [add_div, mm, n] at i j
    have o : (20 : ℝ) / 10 ^ 16 ≤ 1 / 100000000000000 := by norm_num
    rw [abs_le]; constructor <;> linarith [p.1, p.2, q.1, q.2]

theorem Results.reached_right : Asked.reached_right := by
  intro m s b0 l2 l3 a b far k g z h r c k1 k2 e l i
  have x := (Results.compared m s b0 l2 l3 a b far k g h r c k1 k2 e).1 i
  rw [← l, Results.lambda_same] at x; exact Spei.L_grows.le_iff_le.1 x
theorem Results.missed_right : Asked.missed_right := by
  intro m s b0 l2 l3 a b far k g z h r c k1 k2 e l i
  have x := (Results.compared m s b0 l2 l3 a b far k g h r c k1 k2 e).2.1 i
  rw [← l, Results.lambda_same] at x; exact Spei.L_grows.lt_iff_lt.1 x
theorem Results.open_right : Asked.open_right := fun m s b0 l2 l3 a b far k g h r c k1 k2 e => (Results.compared m s b0 l2 l3 a b far k g h r c k1 k2 e).2.2
/-- z is at least the edge of k exactly when z a / b is at least k - 1/2. -/
theorem Results.edge_scaled (a b k : ℤ) (z : ℝ) (ha : 0 < a) (hb : 0 < b) : Asked.edge a b k ≤ z ↔ (k : ℝ) ≤ z * a / b + 1 / 2 := by
  have a' : (0 : ℝ) < a := by exact_mod_cast ha
  have b' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold Asked.edge; rw [div_le_iff₀ (by positivity), ← sub_le_iff_le_add, le_div_iff₀ b']
  constructor <;> intro x <;> linarith
theorem Results.index_right : Asked.index_right := by
  intro m s b0 l2 l3 a b far k g h z q r c k1 k2 e f l i j
  have x := Results.reached_right m s b0 l2 l3 a b far k g z q r c k1 (by omega) e l i
  have y := Results.missed_right m s b0 l2 l3 a b far (k + 1) h z q r c (by omega) (by omega) f l j
  have ha : 0 < a := by have := c.1; omega
  have hb : 0 < b := by have := c.2.1; omega
  rw [Results.edge_scaled a b k z ha hb] at x
  rw [← not_le, Results.edge_scaled a b (k + 1) z ha hb, not_le] at y; push_cast at y
  unfold Asked.nearest; symm; exact Int.floor_eq_iff.2 ⟨x, y⟩
theorem Results.cut_right : Asked.cut_right := by
  intro m s b0 l2 l3 a b far g z q r c l
  have ha : 0 < a := by have := c.1; omega
  have hb : 0 < b := by have := c.2.1; omega
  have hf := c.2.2.1
  constructor <;> intro e i
  · have y := Results.missed_right m s b0 l2 l3 a b far (-far) g z q r c (by omega) (by omega) e l i
    rw [← not_le, Results.edge_scaled a b (-far) z ha hb, not_le] at y
    unfold Asked.nearest; exact Int.floor_lt.2 y
  · have x := Results.reached_right m s b0 l2 l3 a b far (far + 1) g z q r c (by omega) (by omega) e l i
    rw [Results.edge_scaled a b (far + 1) z ha hb] at x
    unfold Asked.nearest; exact Int.lt_iff_add_one_le.2 (Int.le_floor.2 x)
