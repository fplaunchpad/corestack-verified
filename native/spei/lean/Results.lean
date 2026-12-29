import Asked
import Curve
import Table

/-! The statements of Asked.lean are proved. Look.lean of native/sites looks at each of these in the compiled files. First everything is said and proved for the
five whole numbers of a list: m, the sum s, the total b0, and the pairs and threes l2 and l3. The names of this part begin with `Flat`. -/
/-- The three means of m sums, t, y and r. The total of the sums is b0, l2 is m (m - 1) L2, and l3 is m (m - 1) (m - 2) L3; s is the sum of the month. -/
noncomputable def Flat.mean (m b0 : ℤ) : ℝ := (b0 : ℝ) / (m : ℝ)
noncomputable def Flat.second (m l2 : ℤ) : ℝ := (l2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
noncomputable def Flat.third (m l3 : ℤ) : ℝ := (l3 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2))
noncomputable def Flat.t (m l2 l3 : ℤ) : ℝ := Flat.third m l3 / Flat.second m l2
noncomputable def Flat.y (m s b0 l2 : ℤ) : ℝ := ((s : ℝ) - Flat.mean m b0) / Flat.second m l2
noncomputable def Flat.r (m s b0 l2 l3 : ℤ) : ℝ := 1 + Flat.t m l2 l3 * Flat.y m s b0 l2
/-- E of the rule, for r above 0. -/
noncomputable def Flat.exponent (m s b0 l2 l3 : ℤ) : ℝ :=
  if Flat.t m l2 l3 = 0 then Flat.y m s b0 l2
  else (Real.log (Real.pi * Flat.t m l2 l3 / Real.sin (Real.pi * Flat.t m l2 l3)) + Real.log (Flat.r m s b0 l2 l3)) / Flat.t m l2 l3
/-- What the program gives for it. -/
def Flat.given (m s b0 l2 l3 : ℤ) : ℤ := Spei.Vox.exponent m s b0 l2 l3 (Spei.Vox.sine_for m l2 l3)
/-- The premise on the numbers of a month. It is is_spread and is_near of ../plain_month.ml. -/
def Flat.month (m s b0 l2 l3 : ℤ) : Prop := 3 ≤ m ∧ 0 < l2 ∧ l2 ≤ 1000000000000000 ∧ (m - 2) * l2 ≤ 100000000000000000 ∧ |l3| < (m - 2) * l2 ∧
  |(m * s - b0) * (m - 1)| ≤ 10000000000000000

/-- The scale and the largest index. -/
def Flat.scale (a b far : ℤ) : Prop := 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ far ∧ far * b ≤ 8 * a
/-- `g` is what the program has for the edge k above 0: by the two sums, or from the table when a is 100 b. -/
def Flat.edge_above (a b k g : ℤ) : Prop := 1 ≤ k ∧ (g = Spei.Vox.edge_by_sums ((2 * k - 1) * b) (2 * a) ∨
  (a = 100 * b ∧ ∃ v : ℤ, Spei.Vox.known_edges[(k - 1).toNat]? = some v ∧ g = v * 10000000000000000))
/-- For any k. The edge of k is that of 1 - k with the other sign. -/
def Flat.edge_given (a b k g : ℤ) : Prop := Flat.edge_above a b k g ∨ ∃ u : ℤ, Flat.edge_above a b (1 - k) u ∧ g = 0 - u

/-- t, y and r from the whole numbers: t is between -1 and 1, and r and t have the signs of r_top and l3. -/
def Flat.curve_right : Prop := ∀ m s b0 l2 l3 : ℤ, Flat.month m s b0 l2 l3 →
  -1 < Flat.t m l2 l3 ∧ Flat.t m l2 l3 < 1 ∧ (0 < Flat.r m s b0 l2 l3 ↔ 0 < Spei.Vox.r_top m s b0 l2 l3) ∧
  (0 < Flat.t m l2 l3 ↔ 0 < l3) ∧ (Flat.t m l2 l3 = 0 ↔ l3 = 0)
/-- An edge that is reached is at most z, -/
def Flat.reached_right : Prop := ∀ (m s b0 l2 l3 a b far k g : ℤ) (z : ℝ), Flat.month m s b0 l2 l3 → 0 < Flat.r m s b0 l2 l3 → Flat.scale a b far →
  -far ≤ k → k ≤ far + 1 → Flat.edge_given a b k g → Asked.lambda z = Flat.exponent m s b0 l2 l3 →
  Spei.Vox.is_reached g (Flat.given m s b0 l2 l3) = true → Asked.edge a b k ≤ z
/-- one that is missed is above z, -/
def Flat.missed_right : Prop := ∀ (m s b0 l2 l3 a b far k g : ℤ) (z : ℝ), Flat.month m s b0 l2 l3 → 0 < Flat.r m s b0 l2 l3 → Flat.scale a b far →
  -far ≤ k → k ≤ far + 1 → Flat.edge_given a b k g → Asked.lambda z = Flat.exponent m s b0 l2 l3 →
  Spei.Vox.is_missed g (Flat.given m s b0 l2 l3) = true → z < Asked.edge a b k
/-- and one that is neither is far closer to E than the 10^-12 of the rule. -/
def Flat.open_right : Prop := ∀ m s b0 l2 l3 a b far k g : ℤ, Flat.month m s b0 l2 l3 → 0 < Flat.r m s b0 l2 l3 → Flat.scale a b far →
  -far ≤ k → k ≤ far + 1 → Flat.edge_given a b k g →
  Spei.Vox.is_reached g (Flat.given m s b0 l2 l3) = false → Spei.Vox.is_missed g (Flat.given m s b0 l2 l3) = false →
  |Asked.lambda (Asked.edge a b k) - Flat.exponent m s b0 l2 l3| ≤ 1 / 100000000000000
/-- So the index is right: when the edge of k is reached and that of k + 1 is missed, k is the nearest whole number to z a / b. -/
def Flat.index_right : Prop := ∀ (m s b0 l2 l3 a b far k g h : ℤ) (z : ℝ), Flat.month m s b0 l2 l3 → 0 < Flat.r m s b0 l2 l3 → Flat.scale a b far →
  -far ≤ k → k ≤ far → Flat.edge_given a b k g → Flat.edge_given a b (k + 1) h → Asked.lambda z = Flat.exponent m s b0 l2 l3 →
  Spei.Vox.is_reached g (Flat.given m s b0 l2 l3) = true → Spei.Vox.is_missed h (Flat.given m s b0 l2 l3) = true → k = Asked.nearest (z * (a : ℝ) / (b : ℝ))
/-- When the lowest edge is missed that number is below -far, and when the highest is reached it is above far. -/
def Flat.cut_right : Prop := ∀ (m s b0 l2 l3 a b far g : ℤ) (z : ℝ), Flat.month m s b0 l2 l3 → 0 < Flat.r m s b0 l2 l3 → Flat.scale a b far →
  Asked.lambda z = Flat.exponent m s b0 l2 l3 →
  (Flat.edge_given a b (-far) g → Spei.Vox.is_missed g (Flat.given m s b0 l2 l3) = true → Asked.nearest (z * (a : ℝ) / (b : ℝ)) < -far) ∧
  (Flat.edge_given a b (far + 1) g → Spei.Vox.is_reached g (Flat.given m s b0 l2 l3) = true → far < Asked.nearest (z * (a : ℝ) / (b : ℝ)))

theorem Flat.lambda_same : Asked.lambda = Spei.L := rfl
theorem Flat.t_same (m l2 l3 : ℤ) (hm : 3 ≤ m) (h : 0 < l2) : Flat.t m l2 l3 = Spei.tR m l2 l3 := by
  have a : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have b : (0 : ℝ) < l2 := by exact_mod_cast h
  have c : (m : ℝ) - 1 ≠ 0 := by linarith
  have d : (m : ℝ) - 2 ≠ 0 := by linarith
  have e : (m : ℝ) ≠ 0 := by linarith
  unfold Flat.t Flat.third Flat.second Spei.tR; field_simp
theorem Flat.y_same (m s b0 l2 : ℤ) (hm : 3 ≤ m) (h : 0 < l2) : Flat.y m s b0 l2 = Spei.yR m s b0 l2 := by
  have a : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have b : (0 : ℝ) < l2 := by exact_mod_cast h
  have c : (m : ℝ) - 1 ≠ 0 := by linarith
  have e : (m : ℝ) ≠ 0 := by linarith
  unfold Flat.y Flat.mean Flat.second Spei.yR; field_simp
theorem Flat.exponent_same (m s b0 l2 l3 : ℤ) (hm : 3 ≤ m) (h : 0 < l2) : Flat.exponent m s b0 l2 l3 = Spei.E (Spei.tR m l2 l3) (Spei.yR m s b0 l2) := by
  unfold Flat.exponent Flat.r Spei.E; rw [Flat.t_same m l2 l3 hm h, Flat.y_same m s b0 l2 hm h]
theorem Flat.size_same (v : ℤ) : Spei.Vox.size_of v = |v| := by
  unfold Spei.Vox.size_of; split_ifs with s
  · rw [abs_of_neg s]; ring
  · rw [abs_of_nonneg (not_lt.1 s)]
theorem Flat.good (m s b0 l2 l3 : ℤ) (h : Flat.month m s b0 l2 l3) : Spei.Good m s b0 l2 l3 :=
  ⟨h.1, h.2.1, by have := h.2.2.1; norm_num; exact this, by have := h.2.2.2.1; unfold Spei.Vox.under; norm_num; exact this,
    by rw [Flat.size_same]; exact h.2.2.2.2.1, by rw [Flat.size_same]; have := h.2.2.2.2.2; unfold Spei.Vox.ahead; exact this.trans (by norm_num)⟩
theorem Flat.r_same (m s b0 l2 l3 : ℤ) (h : Flat.month m s b0 l2 l3) : 0 < Flat.r m s b0 l2 l3 ↔ 0 < Spei.Vox.r_top m s b0 l2 l3 := by
  obtain ⟨a, b⟩ := Spei.r_real m s b0 l2 l3 h.1 h.2.1
  have b' : (0 : ℝ) < Spei.Vox.r_low m l2 := by exact_mod_cast b
  unfold Flat.r; rw [Flat.t_same m l2 l3 h.1 h.2.1, Flat.y_same m s b0 l2 h.1 h.2.1, ← a]
  constructor
  · intro p; have := (div_pos_iff_of_pos_right b').1 p; exact_mod_cast this
  · intro p; exact div_pos (by exact_mod_cast p) b'

/-- Each edge that the program has is near the real one. -/
theorem Flat.above_near (a b far k g : ℤ) (h : Flat.scale a b far) (k2 : k ≤ far + 1) (e : Flat.edge_above a b k g) :
    |(g : ℝ) / Spei.W - Asked.lambda (Asked.edge a b k)| ≤ 3 / 10 ^ 16 := by
  obtain ⟨a1, b1, f1, fb⟩ := h; obtain ⟨k1, e⟩ := e; rw [Flat.lambda_same]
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
theorem Flat.edge_turned (a b k : ℤ) : Asked.edge a b k = - Asked.edge a b (1 - k) := by unfold Asked.edge; push_cast; ring
theorem Flat.edge_close (a b far k g : ℤ) (h : Flat.scale a b far) (k1 : -far ≤ k) (k2 : k ≤ far + 1) (e : Flat.edge_given a b k g) :
    |(g : ℝ) / Spei.W - Asked.lambda (Asked.edge a b k)| ≤ 3 / 10 ^ 16 := by
  rcases e with e | ⟨u, e, f⟩
  · exact Flat.above_near a b far k g h k2 e
  · have n := Flat.above_near a b far (1 - k) u h (by omega) e
    rw [Flat.edge_turned, Flat.lambda_same, Spei.L_odd, f]; rw [Flat.lambda_same] at n; push_cast
    rw [abs_le] at *; rw [zero_sub, neg_div]; constructor <;> linarith [n.1, n.2]
theorem Flat.given_close (m s b0 l2 l3 : ℤ) (h : Flat.month m s b0 l2 l3) (r : 0 < Flat.r m s b0 l2 l3) :
    |(Flat.given m s b0 l2 l3 : ℝ) / Spei.W - Flat.exponent m s b0 l2 l3| ≤ 65 / 10 ^ 17 := by
  rw [Flat.exponent_same m s b0 l2 l3 h.1 h.2.1]; exact Spei.exponent_near m s b0 l2 l3 (Flat.good m s b0 l2 l3 h) ((Flat.r_same m s b0 l2 l3 h).1 r)
theorem Flat.margin_is : (Spei.Vox.margin : ℝ) / Spei.W = 1 / 10 ^ 15 := by unfold Spei.Vox.margin Spei.W; norm_num

theorem Results.normal_right : Asked.normal_right := by
  refine ⟨Spei.N_cdf, fun v w h => Spei.L_grows h, fun e => ?_⟩
  obtain ⟨z, h⟩ := Spei.L_onto e
  exact ⟨z, h, fun w k => Spei.L_grows.injective (k.trans h.symm)⟩
theorem Flat.curve_right_is : Flat.curve_right := by
  intro m s b0 l2 l3 h
  have a : (0 : ℝ) < ((m : ℝ) - 2) * l2 := by
    have : 0 < (m - 2) * l2 := mul_pos (by have := h.1; omega) h.2.1
    exact_mod_cast this
  have c : |(l3 : ℝ)| < ((m : ℝ) - 2) * l2 := by exact_mod_cast h.2.2.2.2.1
  rw [abs_lt] at c
  rw [Flat.t_same m l2 l3 h.1 h.2.1]; unfold Spei.tR
  refine ⟨by rw [lt_div_iff₀ a]; linarith [c.1], by rw [div_lt_iff₀ a]; linarith [c.2], Flat.r_same m s b0 l2 l3 h, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right a]; exact_mod_cast Iff.rfl
  · rw [div_eq_zero_iff]; constructor
    · rintro (p | p)
      · exact_mod_cast p
      · exact absurd p a.ne'
    · intro p; left; exact_mod_cast p
/-- A reached edge is below E, and a missed one above. -/
theorem Flat.compared (m s b0 l2 l3 a b far k g : ℤ) (h : Flat.month m s b0 l2 l3) (r : 0 < Flat.r m s b0 l2 l3) (c : Flat.scale a b far) (k1 : -far ≤ k)
    (k2 : k ≤ far + 1) (e : Flat.edge_given a b k g) :
    (Spei.Vox.is_reached g (Flat.given m s b0 l2 l3) = true → Asked.lambda (Asked.edge a b k) ≤ Flat.exponent m s b0 l2 l3) ∧
    (Spei.Vox.is_missed g (Flat.given m s b0 l2 l3) = true → Flat.exponent m s b0 l2 l3 < Asked.lambda (Asked.edge a b k)) ∧
    (Spei.Vox.is_reached g (Flat.given m s b0 l2 l3) = false → Spei.Vox.is_missed g (Flat.given m s b0 l2 l3) = false →
      |Asked.lambda (Asked.edge a b k) - Flat.exponent m s b0 l2 l3| ≤ 1 / 100000000000000) := by
  have p := Flat.edge_close a b far k g c k1 k2 e; have q := Flat.given_close m s b0 l2 l3 h r; have w := Spei.W_pos; have mm := Flat.margin_is
  generalize Flat.given m s b0 l2 l3 = x at *; generalize Flat.exponent m s b0 l2 l3 = E at *; generalize Asked.lambda (Asked.edge a b k) = L at *
  rw [abs_le] at p q; unfold Spei.Vox.is_reached Spei.Vox.is_missed; simp only [decide_eq_true_iff, decide_eq_false_iff_not, not_le]
  have up : ∀ u v : ℤ, u ≤ v → (u : ℝ) / Spei.W ≤ (v : ℝ) / Spei.W := fun u v i => div_le_div_of_nonneg_right (by exact_mod_cast i) w.le
  have n : (1 : ℝ) / 10 ^ 15 = 10 / 10 ^ 16 := by norm_num
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · have := up _ _ i; push_cast at this; rw [add_div, mm, n] at this; linarith [p.1, p.2, q.1, q.2]
  · have := up _ _ i; push_cast at this; rw [add_div, mm, n] at this; linarith [p.1, p.2, q.1, q.2]
  · have i := up _ _ i.le; have j := up _ _ j.le; push_cast at i j; rw [add_div, mm, n] at i j
    have o : (20 : ℝ) / 10 ^ 16 ≤ 1 / 100000000000000 := by norm_num
    rw [abs_le]; constructor <;> linarith [p.1, p.2, q.1, q.2]

theorem Flat.reached_right_is : Flat.reached_right := by
  intro m s b0 l2 l3 a b far k g z h r c k1 k2 e l i
  have x := (Flat.compared m s b0 l2 l3 a b far k g h r c k1 k2 e).1 i
  rw [← l, Flat.lambda_same] at x; exact Spei.L_grows.le_iff_le.1 x
theorem Flat.missed_right_is : Flat.missed_right := by
  intro m s b0 l2 l3 a b far k g z h r c k1 k2 e l i
  have x := (Flat.compared m s b0 l2 l3 a b far k g h r c k1 k2 e).2.1 i
  rw [← l, Flat.lambda_same] at x; exact Spei.L_grows.lt_iff_lt.1 x
theorem Flat.open_right_is : Flat.open_right := fun m s b0 l2 l3 a b far k g h r c k1 k2 e => (Flat.compared m s b0 l2 l3 a b far k g h r c k1 k2 e).2.2
/-- z is at least the edge of k exactly when z a / b is at least k - 1/2. -/
theorem Flat.edge_scaled (a b k : ℤ) (z : ℝ) (ha : 0 < a) (hb : 0 < b) : Asked.edge a b k ≤ z ↔ (k : ℝ) ≤ z * a / b + 1 / 2 := by
  have a' : (0 : ℝ) < a := by exact_mod_cast ha
  have b' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold Asked.edge; rw [div_le_iff₀ (by positivity), ← sub_le_iff_le_add, le_div_iff₀ b']
  constructor <;> intro x <;> linarith
theorem Flat.index_right_is : Flat.index_right := by
  intro m s b0 l2 l3 a b far k g h z q r c k1 k2 e f l i j
  have x := Flat.reached_right_is m s b0 l2 l3 a b far k g z q r c k1 (by omega) e l i
  have y := Flat.missed_right_is m s b0 l2 l3 a b far (k + 1) h z q r c (by omega) (by omega) f l j
  have ha : 0 < a := by have := c.1; omega
  have hb : 0 < b := by have := c.2.1; omega
  rw [Flat.edge_scaled a b k z ha hb] at x
  rw [← not_le, Flat.edge_scaled a b (k + 1) z ha hb, not_le] at y; push_cast at y
  unfold Asked.nearest; symm; exact Int.floor_eq_iff.2 ⟨x, y⟩
theorem Flat.cut_right_is : Flat.cut_right := by
  intro m s b0 l2 l3 a b far g z q r c l
  have ha : 0 < a := by have := c.1; omega
  have hb : 0 < b := by have := c.2.1; omega
  have hf := c.2.2.1
  constructor <;> intro e i
  · have y := Flat.missed_right_is m s b0 l2 l3 a b far (-far) g z q r c (by omega) (by omega) e l i
    rw [← not_le, Flat.edge_scaled a b (-far) z ha hb, not_le] at y
    unfold Asked.nearest; exact Int.floor_lt.2 y
  · have x := Flat.reached_right_is m s b0 l2 l3 a b far (far + 1) g z q r c (by omega) (by omega) e l i
    rw [Flat.edge_scaled a b (far + 1) z ha hb] at x
    unfold Asked.nearest; exact Int.lt_iff_add_one_le.2 (Int.le_floor.2 x)

/-! The five numbers of a list. -/
theorem List_sum (l : List ℤ) : Spei.Vox.sum_all l = l.sum := by
  induction l with
  | nil => simp [Spei.Vox.sum_all]
  | cons x r h => simp [Spei.Vox.sum_all, h]
theorem List_count (l : List ℤ) : Spei.Vox.count_of l = (l.length : ℤ) := by
  induction l with
  | nil => simp [Spei.Vox.count_of]
  | cons x r h => simp [Spei.Vox.count_of, h]
theorem List_apart (x y : ℤ) : Spei.Vox.between x y = Asked.apart [x, y] := by
  simp only [Spei.Vox.between, Spei.Vox.larger, Spei.Vox.smaller, Asked.apart]; split_ifs <;> omega
theorem List_bend (x y z : ℤ) : Spei.Vox.bend x y z = Asked.bent [x, y, z] := by
  simp only [Spei.Vox.bend, Spei.Vox.larger, Spei.Vox.smaller, Asked.bent]; split_ifs <;> omega
theorem List_one (l : List ℤ) (f : List ℤ → ℤ) : ((l.sublistsLen 1).map f).sum = (l.map fun x => f [x]).sum := by
  rw [List.sublistsLen_one, List.map_map, List.map_reverse, List.sum_reverse]; rfl
theorem List_pairs_with (x : ℤ) (l : List ℤ) : Spei.Vox.pairs_with x l = (l.map fun y => Asked.apart [x, y]).sum := by
  induction l with
  | nil => simp [Spei.Vox.pairs_with]
  | cons y r h => simp [Spei.Vox.pairs_with, h, List_apart]
theorem List_pairs (l : List ℤ) : Spei.Vox.pairs l = ((l.sublistsLen 2).map Asked.apart).sum := by
  induction l with
  | nil => simp [Spei.Vox.pairs]
  | cons x r h =>
    rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, ← h, List.map_map, List_one r (Asked.apart ∘ List.cons x)]
    simp only [Spei.Vox.pairs, List_pairs_with, Function.comp]; ring
theorem List_threes_with (x y : ℤ) (l : List ℤ) : Spei.Vox.threes_with x y l = (l.map fun z => Asked.bent [x, y, z]).sum := by
  induction l with
  | nil => simp [Spei.Vox.threes_with]
  | cons z r h => simp [Spei.Vox.threes_with, h, List_bend]
theorem List_threes_from (x : ℤ) (l : List ℤ) : Spei.Vox.threes_from x l = ((l.sublistsLen 2).map (Asked.bent ∘ List.cons x)).sum := by
  induction l with
  | nil => simp [Spei.Vox.threes_from]
  | cons y r h =>
    rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, ← h, List.map_map, List_one r ((Asked.bent ∘ List.cons x) ∘ List.cons y)]
    simp only [Spei.Vox.threes_from, List_threes_with, Function.comp]; ring
theorem List_threes (l : List ℤ) : Spei.Vox.threes l = ((l.sublistsLen 3).map Asked.bent).sum := by
  induction l with
  | nil => simp [Spei.Vox.threes]
  | cons x r h =>
    rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, ← h, List.map_map, ← List_threes_from]
    simp only [Spei.Vox.threes]; ring
theorem List_two (n : ℕ) : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
theorem List_three (n : ℕ) : ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n h => rw [Nat.choose_succ_succ' n 2, Nat.cast_add, h, List_two]; push_cast; ring
/-- The means of the rule are those of the five numbers. -/
theorem List_mean (l : List ℤ) : Asked.mean l = Flat.mean (Spei.Vox.count_of l) (Spei.Vox.sum_all l) := by
  unfold Asked.mean Flat.mean; rw [List_count, List_sum]; push_cast; rfl
theorem List_second (l : List ℤ) : Asked.second l = Flat.second (Spei.Vox.count_of l) (Spei.Vox.pairs l) := by
  unfold Asked.second Asked.mean Flat.second
  rw [List.length_map, List.length_sublistsLen, List_two, ← List_pairs, List_count]; push_cast
  rw [div_div_eq_mul_div, ← mul_div_assoc]; congr 1; ring
theorem List_third (l : List ℤ) : Asked.third l = Flat.third (Spei.Vox.count_of l) (2 * Spei.Vox.threes l) := by
  unfold Asked.third Asked.mean Flat.third
  rw [List.length_map, List.length_sublistsLen, List_three, ← List_threes, List_count]; push_cast
  rw [div_div_eq_mul_div, ← mul_div_assoc]; congr 1; ring

/-! From the five numbers to the list. -/
theorem List_month (l : List ℤ) (s : ℤ) (h : Spei.Vox.has_curve l s = true) :
    Flat.month (Spei.Vox.count_of l) s (Spei.Vox.sum_all l) (Spei.Vox.pairs l) (2 * Spei.Vox.threes l) := by
  simp only [Spei.Vox.has_curve, Spei.Vox.is_spread, Spei.Vox.is_near, decide_eq_true_iff] at h
  obtain ⟨⟨⟨a, b, c⟩, d, e, f⟩, g, i⟩ := h
  exact ⟨a, b, c, d, abs_lt.2 ⟨by linarith, f⟩, abs_le.2 ⟨by linarith, i⟩⟩
theorem List_scale (a b far : ℤ) (h : Spei.Vox.is_scale a b far = true) : Flat.scale a b far := by
  simp only [Spei.Vox.is_scale, decide_eq_true_iff] at h; exact h
theorem List_t (l : List ℤ) : Asked.t l = Flat.t (Spei.Vox.count_of l) (Spei.Vox.pairs l) (2 * Spei.Vox.threes l) := by
  unfold Asked.t Flat.t; rw [List_second, List_third]
theorem List_y (l : List ℤ) (s : ℤ) : Asked.y l s = Flat.y (Spei.Vox.count_of l) s (Spei.Vox.sum_all l) (Spei.Vox.pairs l) := by
  unfold Asked.y Flat.y; rw [List_second, List_mean]
theorem List_r (l : List ℤ) (s : ℤ) : Asked.r l s = Flat.r (Spei.Vox.count_of l) s (Spei.Vox.sum_all l) (Spei.Vox.pairs l) (2 * Spei.Vox.threes l) := by
  unfold Asked.r Flat.r; rw [List_t, List_y]
theorem List_exponent (l : List ℤ) (s : ℤ) :
    Asked.exponent l s = Flat.exponent (Spei.Vox.count_of l) s (Spei.Vox.sum_all l) (Spei.Vox.pairs l) (2 * Spei.Vox.threes l) := by
  unfold Asked.exponent Flat.exponent; rw [List_t, List_y, List_r]
theorem List_height (l : List ℤ) (s : ℤ) :
    Spei.Vox.height l s = Flat.given (Spei.Vox.count_of l) s (Spei.Vox.sum_all l) (Spei.Vox.pairs l) (2 * Spei.Vox.threes l) := rfl
theorem List_entry (l : List ℤ) (i : ℤ) (v : ℤ) (h : Spei.Vox.entry_in l i = some v) : l[i.toNat]? = some v := by
  induction l generalizing i with
  | nil => simp [Spei.Vox.entry_in] at h
  | cons x r ih =>
    rw [Spei.Vox.entry_in] at h; split_ifs at h with c
    · have : i.toNat = 0 := by omega
      rw [this]; simpa using h
    · have : i.toNat = (i - 1).toNat + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact ih _ h
theorem List_above (a b k : ℤ) (h : 1 ≤ k) : Flat.edge_above a b k (Spei.Vox.edge_above a b k) := by
  refine ⟨h, ?_⟩; unfold Spei.Vox.edge_above; split
  · rename_i v e; split_ifs at e with c
    exact Or.inr ⟨c, v, List_entry _ _ _ e, rfl⟩
  · exact Or.inl rfl
theorem List_edge (a b k : ℤ) : Flat.edge_given a b k (Spei.Vox.edge a b k) := by
  unfold Spei.Vox.edge; split_ifs with h
  · exact Or.inl (List_above a b k h)
  · exact Or.inr ⟨_, List_above a b (1 - k) (by omega), rfl⟩
/-- The last of the edges that are reached is reached. -/
theorem List_last (a b e j k : ℤ) (h : j ≤ k) (r : Spei.Vox.all_reached a b e j k = true) : Spei.Vox.is_reached (Spei.Vox.edge a b k) e = true := by
  rw [Spei.Vox.all_reached, dif_neg (not_lt.2 h)] at r; exact (of_decide_eq_true r).1

theorem Results.curve_right : Asked.curve_right := by
  intro l s h
  have c := Flat.curve_right_is _ _ _ _ _ (List_month l s h)
  rw [List_t, List_r]; refine ⟨c.1, c.2.1, ?_⟩
  rw [← not_lt, c.2.2.1, not_lt]; simp only [Spei.Vox.beyond, decide_eq_true_iff]
theorem Results.index_right : Asked.index_right := by
  intro a b far l s x cut hs h i
  have m := List_month l s h; have q := List_scale a b far hs; have c := Flat.curve_right_is _ _ _ _ _ m; have w := (Results.curve_right l s h).2.2
  have f1 := q.2.2.1
  simp only [Spei.Vox.is_index, decide_eq_true_iff] at i
  by_cases o : Spei.Vox.beyond l s = true
  · rw [if_pos o] at i; right
    have r0 := w.1 o
    simp only [Spei.Vox.is_beyond, decide_eq_true_iff] at i; obtain ⟨i, j⟩ := i
    -- With t = 0, r is 1.
    have t0 : Asked.t l ≠ 0 := by intro z; unfold Asked.r at r0; rw [z] at r0; norm_num at r0
    rw [List_t] at t0 ⊢
    split_ifs at j with p
    · left; exact ⟨r0, c.2.2.2.1.2 (by omega), by omega, i⟩
    · right; refine ⟨r0, ?_, j, i⟩
      rcases lt_or_gt_of_ne t0 with u | u
      · exact u
      · exact absurd (c.2.2.2.1.1 u) (by omega)
  · rw [if_neg o] at i; left
    have r0 : 0 < Asked.r l s := by rw [← not_le]; exact fun u => o (w.2 u)
    refine ⟨r0, ?_⟩
    obtain ⟨z, hz, -⟩ := Results.normal_right.2.2 (Asked.exponent l s)
    refine ⟨z, hz, ?_⟩
    rw [List_r] at r0; rw [List_exponent] at hz; rw [List_height] at i
    have k := Flat.cut_right_is (Spei.Vox.count_of l) s (Spei.Vox.sum_all l) (Spei.Vox.pairs l) (2 * Spei.Vox.threes l) a b far
    rcases i with i | i | i
    · simp only [Spei.Vox.is_within, decide_eq_true_iff] at i; obtain ⟨i, lo, hi, u, v⟩ := i
      have n := Flat.index_right_is _ _ _ _ _ a b far x _ _ z m r0 q (by omega) hi (List_edge a b x) (List_edge a b (x + 1)) hz (List_last a b _ _ x lo u) v
      left; rw [← n]; exact ⟨by omega, hi, rfl, i⟩
    · simp only [Spei.Vox.is_below, decide_eq_true_iff, zero_sub] at i; obtain ⟨i, j, v⟩ := i
      right; left; exact ⟨(k _ z m r0 q hz).1 (List_edge a b (-far)) v, j, i⟩
    · simp only [Spei.Vox.is_above, decide_eq_true_iff] at i; obtain ⟨i, j, u⟩ := i
      right; right; exact ⟨(k _ z m r0 q hz).2 (List_edge a b (far + 1)) (List_last a b _ _ (far + 1) (by omega) u), j, i⟩
/-- An edge at which the bounds do not decide. -/
theorem List_open (a b far e : ℤ) (n : ℕ) : ∀ j : ℤ, (far + 2 - j).toNat ≤ n → Spei.Vox.some_open a b far e j = true → ∃ k : ℤ, j ≤ k ∧ k ≤ far + 1 ∧ Spei.Vox.is_open a b e k = true := by
  induction n with
  | zero => intro j h i; rw [Spei.Vox.some_open, dif_neg (by omega)] at i; exact absurd i (by simp)
  | succ n ih =>
    intro j h i; rw [Spei.Vox.some_open] at i; split_ifs at i with c
    rcases of_decide_eq_true i with p | p
    · exact ⟨j, le_refl j, c, p.2⟩
    · obtain ⟨k, u, v, w⟩ := ih (j + 1) (by omega) p; exact ⟨k, by omega, v, w⟩
theorem Results.open_right : Asked.open_right := by
  intro a b far l s hs h i
  have m := List_month l s h; have q := List_scale a b far hs; have w := (Results.curve_right l s h).2.2
  simp only [Spei.Vox.is_undecided, decide_eq_true_iff] at i; obtain ⟨o, i⟩ := i
  have r0 : 0 < Asked.r l s := by rw [← not_le]; exact fun u => o (w.2 u)
  refine ⟨r0, ?_⟩
  obtain ⟨k, u, v, p⟩ := List_open a b far _ _ _ (le_refl _) i
  simp only [Spei.Vox.is_open, decide_eq_true_iff, Bool.not_eq_true] at p
  rw [List_r] at r0; rw [List_height] at p; rw [List_exponent]
  exact ⟨k, by omega, v, Flat.open_right_is _ _ _ _ _ a b far k _ m r0 q (by omega) v (List_edge a b k) p.1 p.2⟩
