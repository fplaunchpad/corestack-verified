import Asked
import Cosine

/-! The statements of Asked.lean are proved. Look.lean of native/sites looks at each of these in the compiled files. -/
theorem Results.steep_right : Asked.steep_right := by
  intro n m x y per degree top under g e
  obtain ⟨h0, h, h', h1, h2, _, h4⟩ := g
  have p := Values.parts_near n m h0 h h'
  have d := (Values.decided_is n m x y per degree top under h0 h h' h1 h4).1 e
  exact (Values.slope_is _ _ _ _ _ (Values.lat_pos n m h0 h h') (Values.span_pos per degree h1 h2)).2 (Values.both_reach _ _ _ _ _ p.2.2.1 p.2.2.2.1 d.1 d.2)
theorem Results.flat_right : Asked.flat_right := by
  intro n m x y per degree top under g e
  obtain ⟨h0, h, h', h1, h2, _, h4⟩ := g
  have p := Values.parts_near n m h0 h h'
  have d := (Values.decided_is n m x y per degree top under h0 h h' h1 h4).2.1 e
  exact not_le.1 fun z => absurd ((Values.slope_is _ _ _ _ _ (Values.lat_pos n m h0 h h') (Values.span_pos per degree h1 h2)).1 z)
    (not_le.2 (Values.none_reach _ _ _ _ _ p.2.2.1 p.2.2.2.1 d.1 d.2))
theorem Results.open_near : Asked.open_near := by
  intro n m x y per degree top under g e e'
  obtain ⟨h0, h, h', h1, h2, _, h4⟩ := g
  have p := Values.parts_near n m h0 h h'
  have d := (Values.decided_is n m x y per degree top under h0 h h' h1 h4).2.2 e e'
  have o := Values.one_reaches _ _ _ _ _ p.2.1 (sq_nonneg (x : ℝ)) p.2.2.1 p.2.2.2.1 d
  exact ⟨o.1, o.2.trans p.2.2.2.2⟩
theorem Results.never_there : Asked.never_there := by
  intro per edge row _ s
  unfold Asked.listed at s
  have e : 2 * per * edge = 2 * (per * edge) := by ring
  omega
theorem Results.no_fraction : Asked.no_fraction := fun n m h0 h h' s q => Values.square_no_fraction n m h0 h h' s q
theorem Results.closer_decides : Asked.closer_decides := fun n m x y per degree top under g s => Values.closer n m x y per degree top under g.1 g.2.1 g.2.2.1 s
theorem Results.never_equal : Asked.never_equal := by
  intro n m x y per degree top under g s x0 e
  obtain ⟨h0, h, h', h1, h2, _, h4⟩ := g
  have c := Values.lat_pos n m h0 h h'
  have w := Values.span_pos per degree h1 h2
  refine x0 (Values.sides_differ n m x y per degree top under h0 h h' s ?_).2
  have k : (top : ℝ) / (under : ℝ) = ((x : ℝ) / (Values.span per degree * Real.cos (Values.lat n m))) ^ 2 + ((y : ℝ) / Values.span per degree) ^ 2 := e.symm
  unfold Values.space; rw [k]; field_simp; ring
theorem Results.cells_good : Asked.cells_good := by
  intro per edge row degree top under a _ c d e f g h
  exact ⟨⟨by omega, by nlinarith, by nlinarith, a, f, g, h⟩, Results.never_there per edge row a⟩
theorem Results.at_centre : Asked.at_centre := by
  intro per edge row a
  have k : (per : ℝ) ≠ 0 := by exact_mod_cast (by omega : per ≠ 0)
  unfold Asked.angle; push_cast; field_simp
theorem Results.cell_right : Asked.cell_right := by
  intro per edge row x y degree top under a b c d e f g h z
  have w := (Results.cells_good per edge row degree top under a b c d e f g h).1
  rw [← Results.at_centre per edge row a]
  constructor
  · exact Results.steep_right _ _ x y per degree top under w
  · intro s
    rcases z with z | z
    · exact z
    · exact absurd s (not_le.2 (Results.flat_right _ _ x y per degree top under w z))
