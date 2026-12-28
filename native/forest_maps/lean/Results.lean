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
/-- The choice of a row: right and the only one when it is sure, and else at most 1 / 10^9 mm from it. -/
example : ∀ {y0 dy H v p : ℤ}, 0 < dy → globe y0 → globe (y0 - H * dy) → 0 ≤ v → v < H → Vox.down_high y0 dy v ≤ p * Vox.down_parts →
    p * Vox.down_parts < Vox.down_low y0 dy (v + 1) → (down y0 dy v ≤ p ∧ (p : ℝ) < down y0 dy (v + 1)) ∧
    ∀ w : ℤ, 0 ≤ w → w < H → down y0 dy w ≤ p → (p : ℝ) < down y0 dy (w + 1) → w = v := row_right
example : ∀ {y0 dy v p : ℤ}, globe y0 → globe (y0 - v * dy) → globe (y0 - (v + 1) * dy) → Vox.down_high y0 dy v ≤ p * Vox.down_parts →
    p * Vox.down_parts < Vox.down_high y0 dy (v + 1) → down y0 dy v ≤ p ∧ (p : ℝ) < down y0 dy (v + 1) + 1 / 10 ^ 9 := row_close
example : ∀ {y0 dy H p : ℤ}, globe y0 → globe (y0 - H * dy) → (Vox.down_high y0 dy H ≤ p * Vox.down_parts → down y0 dy H ≤ p) ∧
    (Vox.down_low y0 dy H ≤ p * Vox.down_parts → down y0 dy H ≤ p + 1 / 10 ^ 9) := row_none
example : ∀ {y0 dy H n : ℤ}, 0 < dy → 0 < H → globe y0 → globe (y0 - H * dy) → (n = 1 ∨ (n - 1) * (25000 * Vox.down_parts) < Vox.down_low y0 dy H) →
    Vox.down_high y0 dy H ≤ n * (25000 * Vox.down_parts) → n = ⌈down y0 dy H / 25000⌉ := rows_right
/-- And of a column. -/
example : ∀ {dx v q : ℤ}, 0 < dx → 0 ≤ v → (v + 1) * dx ≤ 360 * 10 ^ 15 → Vox.across_high dx v ≤ q * Vox.across_parts →
    q * Vox.across_parts < Vox.across_low dx (v + 1) → v = ⌊(q : ℝ) / across dx 1⌋ := column_right
example : ∀ {dx v q : ℤ}, 0 < dx → 0 ≤ v → (v + 1) * dx ≤ 360 * 10 ^ 15 → Vox.across_high dx v ≤ q * Vox.across_parts →
    q * Vox.across_parts < Vox.across_high dx (v + 1) → across dx v ≤ q ∧ (q : ℝ) < across dx (v + 1) + 1 / 10 ^ 7 := column_close
example : ∀ {dx W q : ℤ}, 0 < dx → 0 ≤ W → W * dx ≤ 360 * 10 ^ 15 → (Vox.across_high dx W ≤ q * Vox.across_parts → across dx W ≤ q) ∧
    (Vox.across_low dx W ≤ q * Vox.across_parts → across dx W ≤ q + 1 / 10 ^ 7) := column_none
example : ∀ {dx W n : ℤ}, 0 < dx → 0 < W → W * dx ≤ 360 * 10 ^ 15 → (n = 1 ∨ (n - 1) * (25000 * Vox.across_parts) < Vox.across_low dx W) →
    Vox.across_high dx W ≤ n * (25000 * Vox.across_parts) → n = ⌈across dx W / 25000⌉ := columns_right
/-- The slope: never more than 1 / 10^9 of a degree beyond half a step, and right when it is sure. -/
example : ∀ {s n d : ℤ}, 0 ≤ n → 0 < d → n ≤ 300000000 * d → 0 ≤ s → s ≤ 89999 → (s = 0 ∨ Vox.reaches (s - 1) n d) → (s = 89999 ∨ ¬ Vox.reaches s n d) →
    (s : ℝ) - 1 / 2 ≤ slope n d ∧ slope n d < s + 1 / 2 + 1 / 10 ^ 6 ∧ (Vox.misses s n d → slope n d < s + 1 / 2) := slope_right
example : ∀ {s n d : ℤ}, 0 ≤ s → s ≤ 89999 → 0 ≤ n → 0 < d → ¬ Vox.misses s n d → (s : ℝ) + 1 / 2 - 1 / 10 ^ 6 < slope n d := not_misses
example : ∀ {s m n d : ℤ}, (s : ℝ) - 1 / 2 ≤ slope n d ∧ slope n d < s + 1 / 2 → (m : ℝ) - 1 / 2 ≤ slope n d ∧ slope n d < m + 1 / 2 → m = s := slope_only
example : ∀ {a e g f : ℤ}, 0 < e → 0 < f →
    (((a * f) * (a * f) + (g * e) * (g * e) : ℤ) : ℝ) / (((e * f) * (e * f) : ℤ) : ℝ) = (a / e : ℝ) ^ 2 + (g / f : ℝ) ^ 2 := two_gradients
/-- The limits of the classes. -/
example : ∀ {v V n c : ℕ}, 0 < V → v ≤ V → 1 ≤ c → c ≤ n →
    ((2 * V - v : ℤ) ^ n ≤ 2 ^ (n + 1 - c) * (V : ℤ) ^ n ↔ (3 : ℝ) - 2 ^ (((n : ℝ) + 1 - c) / n) ≤ 1 + v / V) ∧
    (2 ^ (n - c) * (V : ℤ) ^ n < (2 * V - v : ℤ) ^ n ↔ 1 + (v : ℝ) / V < 3 - 2 ^ (((n : ℝ) - c) / n)) := class_limits
#print axioms down_between
#print axioms across_between
#print axioms row_right
#print axioms row_close
#print axioms row_none
#print axioms rows_right
#print axioms column_right
#print axioms column_close
#print axioms column_none
#print axioms columns_right
#print axioms slope_right
#print axioms slope_only
#print axioms not_misses
#print axioms two_gradients
#print axioms class_limits
