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

/-- Worked example 8: at 0 °C saturated vapour has the pressure 611.2 Pa. -/
theorem freezing : Air.es 273150 = 611.2 := by unfold Air.es; norm_num

#print axioms saturated
#print axioms close_is_right
#print axioms freezing
