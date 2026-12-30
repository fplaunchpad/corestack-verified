import Results

/-! Which cells are asked for: the right ones exactly when the real pixel is off the column of the left centres, and the lower ones when it is off the row of the upper centres.
`Pet_plain.lacks_cell` and `Pet_spec.has_all` in Vox ask `right_high` and `down_part`. -/
theorem More.zero_over (a b : ℝ) (h : 0 < b) : a / b = 0 ↔ a = 0 := by
  rw [div_eq_zero_iff]; exact or_iff_left h.ne'
theorem More.cells_counted (p : Pet.Vox.Site) (g : Asked.good p) (o : Pet.Vox.is_open p = false) :
    (Pet.Vox.right_high p ≠ 0 ↔ Int.fract (Asked.column p) ≠ 0) ∧ (Pet.Vox.down_part p ≠ 0 ↔ Int.fract (Asked.row p) ≠ 0) := by
  have f := Pet.fine p g
  have w : (0 : ℝ) < Pet.Vox.column_whole p := by exact_mod_cast Pet.whole_pos p f
  have h : (0 : ℝ) < Pet.Vox.row_whole p := by exact_mod_cast Pet.tall_pos p f
  obtain ⟨_, a0, a1, a2, a3, a4, a5⟩ := Pet.decided p f o
  have e : Pet.Vox.column_low p = Pet.Vox.column_high p → (Pet.Vox.right_low p : ℝ) / Pet.Vox.column_whole p = (Pet.Vox.right_high p : ℝ) / Pet.Vox.column_whole p :=
    fun e => by unfold Pet.Vox.right_low Pet.Vox.right_high; rw [e]
  have r := (Pet.row_is p f).2
  constructor
  · rw [not_iff_not, ← Int.cast_eq_zero (α := ℝ), ← More.zero_over _ _ w]
    rcases a5 with z | z
    · have := e z; constructor <;> intro n <;> linarith
    · constructor <;> intro n <;> linarith
  · rw [not_iff_not, ← r, More.zero_over _ _ h, Int.cast_eq_zero]
#print axioms More.cells_counted
