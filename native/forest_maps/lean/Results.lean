import Bounds

/-! What check.py asks for, word for word: the definitions of the real lengths and angles are written out again here, and each theorem in terms
of them. A theorem of the same name that says less does not fit. -/
open Real Forest
noncomputable section

/-- Section 3 of the rule: a, f, e² and k, with lengths in mm. -/
example : axis = 6378137000 := by norm_num [axis, Ground.radius]
example : e2 = 1 / 298.257223563 * (2 - 1 / 298.257223563) := rfl
example : shrink = cos (π / 6) / √(1 - e2 * sin (π / 6) ^ 2) := rfl
example : ∀ φ : ℝ, north φ = axis * (1 - e2) / (2 * shrink) * (sin φ / (1 - e2 * sin φ ^ 2) + artanh (√e2 * sin φ) / √e2) := fun _ => rfl
example : ∀ y0 dy n : ℤ, down y0 dy n = north ((y0 : ℝ) / 10 ^ 15 * (π / 180)) - north (((y0 - n * dy : ℤ) : ℝ) / 10 ^ 15 * (π / 180)) := fun _ _ _ => rfl
example : ∀ dx n : ℤ, across dx n = n * (axis * shrink * (π / 180) * dx / 10 ^ 15) := fun _ _ => by unfold across Forest.angle; push_cast; ring
example : ∀ v : ℤ, globe v ↔ -90000000000000000 ≤ v ∧ v ≤ 90000000000000000 := fun _ => by unfold globe; norm_num
/-- Section 8: the angle in thousandths of a degree. -/
example : ∀ n d : ℤ, slope n d = arctan √((n : ℝ) / d) * (180 / π) * 1000 := fun _ _ => rfl

/-- The bounds of the lengths. -/
example : ∀ {y0 dy n : ℤ}, globe y0 → globe (y0 - n * dy) → (Vox.down_low y0 dy n : ℝ) / Vox.down_parts ≤ down y0 dy n ∧
    down y0 dy n ≤ (Vox.down_high y0 dy n : ℝ) / Vox.down_parts ∧
    (Vox.down_high y0 dy n : ℝ) / Vox.down_parts - (Vox.down_low y0 dy n : ℝ) / Vox.down_parts ≤ 1 / 10 ^ 9 := down_between
example : ∀ {dx n : ℤ}, 0 ≤ dx → 0 ≤ n → n * dx ≤ 360 * 10 ^ 15 → (Vox.across_low dx n : ℝ) / Vox.across_parts ≤ across dx n ∧
    across dx n ≤ (Vox.across_high dx n : ℝ) / Vox.across_parts ∧
    (Vox.across_high dx n : ℝ) / Vox.across_parts - (Vox.across_low dx n : ℝ) / Vox.across_parts ≤ 1 / 10 ^ 7 := across_between
/-- Section 3 for the new grid: the middle of a new row or column, and the source one that it lies in. -/
example : ∀ k : ℤ, mid k = 25000 * k + 12500 := fun _ => rfl
example : ∀ (side : ℤ → ℝ) (last : ℤ) (p : ℝ) (v : ℤ), source side last p v ↔
    (v = -1 ∧ side last ≤ p) ∨ (0 ≤ v ∧ v < last ∧ side v ≤ p ∧ p < side (v + 1)) := fun _ _ _ _ => Iff.rfl
/-- The row that is given lies there, or is off by at most 1 / 10^9 mm. It is only given when the middle is before the end of the source. When it is
sure it is the source and nothing else is, and else the middle is that close to a side. One number only fits, in all cases. -/
example : ∀ {y0 dy last k v : ℤ}, Vox.rows_lie y0 dy last → Vox.row_is y0 dy last k v → (v = -1 ∧ down y0 dy last ≤ mid k + 1 / 10 ^ 9) ∨
    (0 ≤ v ∧ v < last ∧ mid k < down y0 dy last ∧ down y0 dy v ≤ mid k ∧ mid k < down y0 dy (v + 1) + 1 / 10 ^ 9) := row_near
example : ∀ {y0 dy last k v : ℤ}, Vox.rows_lie y0 dy last → Vox.row_is y0 dy last k v → Vox.row_sure y0 dy last k v →
    ∀ w : ℤ, source (down y0 dy) last (mid k) w ↔ w = v := row_right
example : ∀ {y0 dy last k v : ℤ}, Vox.rows_lie y0 dy last → Vox.row_is y0 dy last k v → ¬ Vox.row_sure y0 dy last k v →
    |mid k - down y0 dy (if v = -1 then last else v + 1)| ≤ 1 / 10 ^ 9 := row_doubt
example : ∀ {y0 dy last k v w : ℤ}, Vox.rows_lie y0 dy last → Vox.row_is y0 dy last k v → Vox.row_is y0 dy last k w → v = w := row_one
/-- The number of new rows: never too many, enough but for 1 / 10^9 mm, right when it is sure, and one number only. -/
example : ∀ {y0 dy last n : ℤ}, Vox.rows_lie y0 dy last → Vox.rows_are y0 dy last n →
    n ≤ ⌈down y0 dy last / 25000⌉ ∧ down y0 dy last ≤ 25000 * n + 1 / 10 ^ 9 ∧ (Vox.rows_sure y0 dy last n → n = ⌈down y0 dy last / 25000⌉) ∧
      (¬ Vox.rows_sure y0 dy last n → |down y0 dy last - 25000 * n| ≤ 1 / 10 ^ 9) := rows_count
example : ∀ {y0 dy last n m : ℤ}, Vox.rows_lie y0 dy last → Vox.rows_are y0 dy last n → Vox.rows_are y0 dy last m → n = m := rows_one
/-- The same for the columns, with 1 / 10^7 mm. -/
example : ∀ {dx last k v : ℤ}, Vox.columns_lie dx last → Vox.column_is dx last k v → (v = -1 ∧ across dx last ≤ mid k + 1 / 10 ^ 7) ∨
    (0 ≤ v ∧ v < last ∧ mid k < across dx last ∧ across dx v ≤ mid k ∧ mid k < across dx (v + 1) + 1 / 10 ^ 7) := column_near
example : ∀ {dx last k v : ℤ}, Vox.columns_lie dx last → Vox.column_is dx last k v → Vox.column_sure dx last k v →
    ∀ w : ℤ, source (across dx) last (mid k) w ↔ w = v := column_right
example : ∀ {dx last k v : ℤ}, Vox.columns_lie dx last → Vox.column_is dx last k v → ¬ Vox.column_sure dx last k v →
    |mid k - across dx (if v = -1 then last else v + 1)| ≤ 1 / 10 ^ 7 := column_doubt
example : ∀ {dx last k v w : ℤ}, Vox.columns_lie dx last → Vox.column_is dx last k v → Vox.column_is dx last k w → v = w := column_one
example : ∀ {dx last v : ℤ} {q : ℝ}, 0 < dx → 0 ≤ v → source (across dx) last q v → v = ⌊q / across dx 1⌋ := column_floor
example : ∀ {dx last n : ℤ}, Vox.columns_lie dx last → Vox.columns_are dx last n →
    n ≤ ⌈across dx last / 25000⌉ ∧ across dx last ≤ 25000 * n + 1 / 10 ^ 7 ∧ (Vox.columns_sure dx last n → n = ⌈across dx last / 25000⌉) ∧
      (¬ Vox.columns_sure dx last n → |across dx last - 25000 * n| ≤ 1 / 10 ^ 7) := columns_count
example : ∀ {dx last n m : ℤ}, Vox.columns_lie dx last → Vox.columns_are dx last n → Vox.columns_are dx last m → n = m := columns_one
/-- The slope: never more than 1 / 10^9 of a degree beyond half a step, right when it is sure, else that close to the half step, and one number
only. -/
example : ∀ {s n d : ℤ}, Vox.slope_fits n d → Vox.slope_is s n d →
    (s : ℝ) - 1 / 2 ≤ slope n d ∧ slope n d < s + 1 / 2 + 1 / 10 ^ 6 ∧ (Vox.slope_sure s n d → slope n d < s + 1 / 2) ∧
      (¬ Vox.slope_sure s n d → |slope n d - (s + 1 / 2)| ≤ 1 / 10 ^ 6) := slope_right
example : ∀ {s t n d : ℤ}, Vox.slope_fits n d → Vox.slope_is s n d → Vox.slope_is t n d → s = t := slope_one
example : ∀ {s m n d : ℤ}, (s : ℝ) - 1 / 2 ≤ slope n d ∧ slope n d < s + 1 / 2 → (m : ℝ) - 1 / 2 ≤ slope n d ∧ slope n d < m + 1 / 2 → m = s := slope_only
example : ∀ {a e g f : ℤ}, 0 < e → 0 < f →
    (((a * f) * (a * f) + (g * e) * (g * e) : ℤ) : ℝ) / (((e * f) * (e * f) : ℤ) : ℝ) = (a / e : ℝ) ^ 2 + (g / f : ℝ) ^ 2 := two_gradients
/-- The limits of the classes. -/
example : ∀ {v V n c : ℕ}, 0 < V → v ≤ V → 1 ≤ c → c ≤ n →
    ((2 * V - v : ℤ) ^ n ≤ 2 ^ (n + 1 - c) * (V : ℤ) ^ n ↔ (3 : ℝ) - 2 ^ (((n : ℝ) + 1 - c) / n) ≤ 1 + v / V) ∧
    (2 ^ (n - c) * (V : ℤ) ^ n < (2 * V - v : ℤ) ^ n ↔ 1 + (v : ℝ) / V < 3 - 2 ^ (((n : ℝ) - c) / n)) := class_limits
#print axioms down_between
#print axioms across_between
#print axioms row_near
#print axioms row_right
#print axioms row_doubt
#print axioms row_one
#print axioms rows_count
#print axioms rows_one
#print axioms column_near
#print axioms column_right
#print axioms column_doubt
#print axioms column_one
#print axioms column_floor
#print axioms columns_count
#print axioms columns_one
#print axioms slope_right
#print axioms slope_one
#print axioms slope_only
#print axioms two_gradients
#print axioms class_limits
