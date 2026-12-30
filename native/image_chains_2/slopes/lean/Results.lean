import Asked
import Cosine

/-! The statements of Asked.lean are proved. Look.lean of native/sites looks at each of these in the compiled files. -/
theorem Results.steep_right : Asked.steep_right := by
  intro f x y per degree top under g e
  obtain ⟨h, h', h1, h2, _, h4⟩ := g
  have p := Values.parts_near f h h'
  have d := (Values.decided_is f x y per degree top under h h' h1 h4).1 e
  exact (Values.slope_is _ _ _ _ _ (Values.lat_pos f h h') (Values.span_pos per degree h1 h2)).2 (Values.both_reach _ _ _ _ _ p.2.2.1 p.2.2.2.1 d.1 d.2)
theorem Results.flat_right : Asked.flat_right := by
  intro f x y per degree top under g e
  obtain ⟨h, h', h1, h2, _, h4⟩ := g
  have p := Values.parts_near f h h'
  have d := (Values.decided_is f x y per degree top under h h' h1 h4).2.1 e
  exact not_le.1 fun z => absurd ((Values.slope_is _ _ _ _ _ (Values.lat_pos f h h') (Values.span_pos per degree h1 h2)).1 z)
    (not_le.2 (Values.none_reach _ _ _ _ _ p.2.2.1 p.2.2.2.1 d.1 d.2))
theorem Results.open_near : Asked.open_near := by
  intro f x y per degree top under g e e'
  obtain ⟨h, h', h1, h2, _, h4⟩ := g
  have p := Values.parts_near f h h'
  have d := (Values.decided_is f x y per degree top under h h' h1 h4).2.2 e e'
  have o := Values.one_reaches _ _ _ _ _ p.2.1 (sq_nonneg (x : ℝ)) p.2.2.1 p.2.2.2.1 d
  exact ⟨fun s => d (by rw [p.2.2.2.2.2 s]), o.1, o.2.trans p.2.2.2.2.1⟩
theorem Results.no_fraction : Asked.no_fraction := fun f h h' s q => Values.square_no_fraction f h h' s q
theorem Results.closer_decides : Asked.closer_decides := fun f x y per degree top under g s => Values.closer f x y per degree top under g.1 g.2.1 s
theorem Results.never_equal : Asked.never_equal := by
  intro f x y per degree top under g s x0 e
  obtain ⟨h, h', h1, h2, _, h4⟩ := g
  have c := Values.lat_pos f h h'
  have w := Values.span_pos per degree h1 h2
  refine x0 (Values.sides_differ f x y per degree top under h h' s ?_).2
  have k : (top : ℝ) / (under : ℝ) = ((x : ℝ) / (Values.span per degree * Real.cos (Values.lat f))) ^ 2 + ((y : ℝ) / Values.span per degree) ^ 2 := e.symm
  unfold Values.space; rw [k]; field_simp; ring
