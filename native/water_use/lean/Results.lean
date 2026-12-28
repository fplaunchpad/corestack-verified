import Air
/-! What check.py asks for, word for word. A theorem of the same name that says less does not fit here. The definitions of
the rule are written out: `Vox.` is what translate.py makes of air.ml, and `Real.exp` is the exponential of Mathlib. -/
noncomputable def cut (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The rule in one line for each factor. `e` is in thousandths, `tl` and `th` in hundredths of a degree. -/
noncomputable def growth (sun ndvi warm cold damp press e tl th vl vh : ℝ) : ℝ :=
  10 ^ 6 * (max sun 0 / 1000 * 0.0864 * 0.45) * cut (1.24 * (ndvi / 10 ^ 6) - 0.168) * (e / 1000)
    * cut (((cold / 1000 - 273.15) - tl / 100) / (th / 100 - tl / 100))
    * cut ((vh - max (611.2 * Real.exp (17.67 * (warm / 1000 - 273.15) / ((warm / 1000 - 273.15) + 243.5))
        - press * (damp / 10 ^ 8) / (0.622 + 0.378 * (damp / 10 ^ 8))) 0) / (vh - vl))

lemma cut_same (x : ℝ) : cut x = Air.clamp x := by
  unfold cut Air.clamp
  split_ifs with a b
  · exact max_eq_left ((min_le_right _ _).trans a.le)
  · rw [min_eq_left b.le]; norm_num
  · rw [min_eq_right (not_lt.1 b)]; exact max_eq_right (not_lt.1 a)

lemma growth_same (sun ndvi warm cold damp press e tl th vl vh : ℝ) :
    growth sun ndvi warm cold damp press e tl th vl vh = Air.G sun ndvi warm cold damp press e tl th vl vh := by
  unfold growth Air.G Air.Gat Air.light Air.leaf Air.fT Air.fV Air.es Air.ea
  simp only [cut_same, mul_div_assoc]

theorem saturated : ∀ w : ℤ, 180000 ≤ w → w ≤ 340000 →
    |(Vox.saturation w : ℝ) / 10 ^ 9 - 611.2 * Real.exp (17.67 * ((w : ℝ) / 1000 - 273.15) / (((w : ℝ) / 1000 - 273.15) + 243.5))| ≤ 2 / 10 ^ 9 := by
  intro w a b
  have := Air.saturation_near w a b
  unfold Air.es at this; simp only [] at this
  rw [abs_le] at *; constructor <;> linarith [this.1, this.2]

theorem close_is_right : ∀ sun ndvi warm cold damp press e tl th vl vh g : ℤ, 180000 ≤ warm → warm ≤ 340000 → 0 ≤ damp → 0 ≤ e → tl < th → vl < vh →
    Vox.close sun ndvi warm cold damp press e tl th vl vh g →
    |(g : ℝ) - growth sun ndvi warm cold damp press e tl th vl vh| ≤ 1 ∧ (growth sun ndvi warm cold damp press e tl th vl vh = 0 → g = 0) := by
  intro sun ndvi warm cold damp press e tl th vl vh g a b c d f h k
  rw [growth_same]; exact Air.close_is_right ⟨a, b, c, d, f, h⟩ g k

/-- `growth` a second time, without a division and without `cut`: a factor is told by the number that solves its equation,
and by its two ends. 38.88 is 10⁶ / 1000 · 0.0864 · 0.45, `p` the exponent and `v` the dryness of the air, both in the units of the rule. -/
theorem growth_told : ∀ sun ndvi warm cold damp press e tl th vl vh s l t d p a v : ℝ, tl < th → vl < vh → 29650 < warm → 0 ≤ damp →
    (sun ≤ 0 ∧ s = 0 ∨ 0 ≤ sun ∧ s = sun) →
    (31 * ndvi ≤ 4200000 ∧ l = 0 ∨ 4200000 ≤ 31 * ndvi ∧ 31 * ndvi ≤ 29200000 ∧ 25000000 * l = 31 * ndvi - 4200000 ∨ 29200000 ≤ 31 * ndvi ∧ l = 1) →
    (cold - 273150 ≤ 10 * tl ∧ t = 0 ∨ 10 * tl ≤ cold - 273150 ∧ cold - 273150 ≤ 10 * th ∧ 10 * (th - tl) * t = cold - 273150 - 10 * tl ∨ 10 * th ≤ cold - 273150 ∧ t = 1) →
    100 * (warm - 29650) * p = 1767 * (warm - 273150) → (62200000 + 0.378 * damp) * a = press * damp →
    (611.2 * Real.exp p ≤ a ∧ v = 0 ∨ a ≤ 611.2 * Real.exp p ∧ v = 611.2 * Real.exp p - a) →
    (vh ≤ v ∧ d = 0 ∨ vl ≤ v ∧ v ≤ vh ∧ (vh - vl) * d = vh - v ∨ v ≤ vl ∧ d = 1) →
    growth sun ndvi warm cold damp press e tl th vl vh = 38.88 * s * l * e / 1000 * t * d := by
  intro sun ndvi warm cold damp press e tl th vl vh s l t d p a v htl hv hw hq hs hl ht hp ha hv' hd
  have none (x : ℝ) (h : x ≤ 0) : cut x = 0 := max_eq_left ((min_le_right _ _).trans h)
  have all (x : ℝ) (h : 1 ≤ x) : cut x = 1 := by unfold cut; rw [min_eq_left h]; norm_num
  have some (x : ℝ) (h : 0 ≤ x) (k : x ≤ 1) : cut x = x := by unfold cut; rw [min_eq_right k, max_eq_right h]
  have c1 : 0 < th - tl := by linarith
  have c2 : 0 < vh - vl := by linarith
  have c3 : 0 < warm - 29650 := by linarith
  have e1 : max sun 0 = s := by rcases hs with ⟨h, k⟩ | ⟨h, k⟩ <;> simp [h, k]
  have e2 : cut (1.24 * (ndvi / 10 ^ 6) - 0.168) = l := by
    rcases hl with ⟨h, k⟩ | ⟨h, h', k⟩ | ⟨h, k⟩
    · rw [none _ (by linarith), k]
    · rw [some _ (by linarith) (by linarith)]; linarith
    · rw [all _ (by linarith), k]
  have e3 : cut (((cold / 1000 - 273.15) - tl / 100) / (th / 100 - tl / 100)) = t := by
    have r : ((cold / 1000 - 273.15) - tl / 100) / (th / 100 - tl / 100) = (cold - 273150 - 10 * tl) / (10 * (th - tl)) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [r]; rcases ht with ⟨h, k⟩ | ⟨h, h', k⟩ | ⟨h, k⟩
    · rw [none _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), k]
    · rw [some _ (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith)), div_eq_iff (by linarith)]; linarith
    · rw [all _ ((one_le_div (by linarith)).2 (by linarith)), k]
  have e4 : 17.67 * (warm / 1000 - 273.15) / ((warm / 1000 - 273.15) + 243.5) = p := by
    rw [div_eq_iff (by linarith)]; linarith
  have e5 : press * (damp / 10 ^ 8) / (0.622 + 0.378 * (damp / 10 ^ 8)) = a := by
    rw [div_eq_iff (by positivity)]; linarith
  have e6 : max (611.2 * Real.exp p - a) 0 = v := by
    rcases hv' with ⟨h, k⟩ | ⟨h, k⟩
    · rw [max_eq_right (by linarith), k]
    · rw [max_eq_left (by linarith), k]
  have e7 : cut ((vh - v) / (vh - vl)) = d := by
    rcases hd with ⟨h, k⟩ | ⟨h, h', k⟩ | ⟨h, k⟩
    · rw [none _ (div_nonpos_of_nonpos_of_nonneg (by linarith) c2.le), k]
    · rw [some _ (div_nonneg (by linarith) c2.le) ((div_le_one c2).2 (by linarith)), div_eq_iff c2.ne']; linarith
    · rw [all _ ((one_le_div c2).2 (by linarith)), k]
  unfold growth; rw [e1, e2, e3, e4, e5, e6, e7]; ring

/-- Worked example 8: at 0 °C saturated vapour has the pressure 611.2 Pa. -/
theorem freezing : Air.es 273150 = 611.2 := by unfold Air.es; norm_num

#print axioms saturated
#print axioms close_is_right
#print axioms growth_told
#print axioms freezing
